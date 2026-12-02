module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open Finset
open scoped BigOperators

namespace MathResearch.ModularSubsetSums

def residue {n : ℕ} (N : ℕ) (a : Fin n → ℕ) (s : Finset (Fin n)) : ZMod N :=
  ∑ i ∈ s, (a i : ZMod N)

def DistinctMod {n : ℕ} (N : ℕ) (a : Fin n → ℕ) : Prop :=
  Function.Injective (residue N a)

/-- Cambie–Gao–Kim–Liu, Conjecture 1.1, with the empty subset included. -/
def ExactThird : Prop :=
  ∀ t : ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ a : Fin n → ℕ,
    (∀ i, 0 < a i) → DistinctMod (2 ^ n + t) a → ∃ i, 2 ^ n + t ≤ 3 * a i

noncomputable def holes {n : ℕ} (N : ℕ) [NeZero N] (a : Fin n → ℕ) : Finset (ZMod N) :=
  (univ.image (residue N a))ᶜ

theorem card_holes {n t : ℕ} [NeZero (2 ^ n + t)] {a : Fin n → ℕ}
    (ha : DistinctMod (2 ^ n + t) a) : (holes (2 ^ n + t) a).card = t := by
  classical
  rw [holes, card_compl, card_image_of_injOn ha.injOn]
  simp [ZMod.card]

theorem fourier_holes {n N : ℕ} [NeZero N] {a : Fin n → ℕ}
    (ha : DistinctMod N a) (ψ : AddChar (ZMod N) ℂ) (hψ : ψ ≠ 1) :
    (∏ i, (1 + ψ (a i : ZMod N))) + ∑ h ∈ holes N a, ψ h = 0 := by
  classical
  have mapSubset (s : Finset (Fin n)) :
      ψ (residue N a s) = ∏ i ∈ s, ψ (a i : ZMod N) := by
    induction s using Finset.induction_on with
    | empty => simp [residue]
    | insert i s hi ih =>
      simp only [residue, sum_insert hi, AddChar.map_add_eq_mul, prod_insert hi] at *
      rw [ih]
  rw [Finset.prod_one_add, Finset.powerset_univ]
  simp_rw [← mapSubset]
  rw [← Finset.sum_image ha.injOn]
  exact (Finset.sum_add_sum_compl (univ.image (residue N a)) ψ).trans
    (AddChar.sum_eq_zero_of_ne_one hψ)

private theorem halfAngle_norm (v : ℝ) :
    ‖1 + Complex.exp ((2*v : ℝ) * Complex.I)‖ = |2*Real.cos v| := by
  have he : (1 : ℂ) + Complex.exp ((2*v : ℝ) * Complex.I) =
      Complex.exp ((v : ℂ)*Complex.I) * (2 * (Real.cos v : ℂ)) := by
    rw [Complex.ofReal_cos, Complex.two_cos, mul_add, ← Complex.exp_add, ← Complex.exp_add]
    push_cast
    rw [show (v : ℂ)*Complex.I + -(v : ℂ)*Complex.I = 0 by ring, Complex.exp_zero]
    rw [show (v : ℂ)*Complex.I + (v : ℂ)*Complex.I = 2*(v : ℂ)*Complex.I by ring, add_comm]
  rw [he, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact_mod_cast (Real.norm_eq_abs (2*Real.cos v))

/-- The finite Fourier estimate, including frequencies that are nonunits modulo N. -/
theorem harmonic_bound {n t : ℕ} [NeZero (2^n+t)] {a : Fin n → ℕ}
    (ha : DistinctMod (2^n+t) a) {k : ℕ} (hk : (k : ZMod (2^n+t)) ≠ 0) :
    (∏ i, |2*Real.cos (Real.pi * k * a i / (2^n+t : ℕ))|) ≤ t := by
  classical
  let N := 2^n+t
  let ψ : AddChar (ZMod N) ℂ := ZMod.stdAddChar.mulShift (k : ZMod N)
  have hn : ψ ≠ 1 := ZMod.isPrimitive_stdAddChar N hk
  have hid := fourier_holes ha ψ hn
  have hfactor (i : Fin n) : ‖1+ψ (a i : ZMod N)‖ =
      |2*Real.cos (Real.pi*k*a i/N)| := by
    change ‖1+ZMod.stdAddChar ((k : ZMod N)*(a i : ZMod N))‖ = _
    rw [← Nat.cast_mul, ZMod.stdAddChar_apply, ZMod.toCircle_natCast]
    have he : 2*(Real.pi : ℂ)*Complex.I*(↑(k*a i) : ℂ)/N =
        ((2*(Real.pi*k*a i/N) : ℝ) : ℂ)*Complex.I := by push_cast; ring
    rw [he]
    exact halfAngle_norm _
  calc
    _ = ∏ i, ‖1+ψ (a i : ZMod N)‖ := Finset.prod_congr rfl fun i _ ↦ (hfactor i).symm
    _ = ‖∏ i, (1+ψ (a i : ZMod N))‖ := (norm_prod ..).symm
    _ = ‖∑ h ∈ holes N a, ψ h‖ := by rw [eq_neg_of_add_eq_zero_left hid, norm_neg]
    _ ≤ ∑ h ∈ holes N a, ‖ψ h‖ := norm_sum_le _ _
    _ = t := by simp [ψ, AddChar.mulShift_apply, ZMod.stdAddChar_apply, N, card_holes ha]

theorem log_chord {x : ℝ} (hx : 0 ≤ x) (hmax : x ≤ 1/3) :
    (1-3*x)*Real.log 2 ≤ Real.log (2*Real.cos (Real.pi*x)) := by
  have hπ := Real.pi_pos
  have c := strictConcaveOn_cos_Icc.concaveOn.2
    (show (0:ℝ) ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) by constructor <;> linarith)
    (show Real.pi/3 ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) by constructor <;> linarith)
    (show 0 ≤ 1-3*x by linarith) (show 0 ≤ 3*x by linarith) (by ring)
  simp only [smul_eq_mul, Real.cos_zero, Real.cos_pi_div_three, mul_zero, zero_add, mul_one] at c
  rw [show 3*x*(Real.pi/3) = Real.pi*x by ring] at c
  have h := strictConcaveOn_log_Ioi.concaveOn.2
    (show (2:ℝ) ∈ Set.Ioi 0 by norm_num) (show (1:ℝ) ∈ Set.Ioi 0 by norm_num)
    (show 0 ≤ 1-3*x by linarith) (show 0 ≤ 3*x by linarith) (by ring)
  simp only [smul_eq_mul, Real.log_one, mul_zero, add_zero, mul_one] at h
  exact h.trans (Real.log_le_log (by linarith) (by linarith))

/-- A counterexample must have bounded total deviation below one third. -/
theorem total_deficit {n t : ℕ} [NeZero (2^n+t)] {a : Fin n → ℕ}
    (ha : DistinctMod (2^n+t) a) (hk : (1 : ZMod (2^n+t)) ≠ 0)
    (hx : ∀ i, (a i : ℝ)/(2^n+t : ℕ) ≤ 1/3) :
    (∑ i, (1-3*((a i : ℝ)/(2^n+t : ℕ)))*Real.log 2) ≤ Real.log t := by
  let x (i : Fin n) : ℝ := (a i : ℝ)/(2^n+t : ℕ)
  have xpos (i) : 0 ≤ x i := by dsimp [x]; positivity
  have fpos (i) : 0 < 2*Real.cos (Real.pi*x i) := by
    apply mul_pos (by norm_num)
    apply Real.cos_pos_of_mem_Ioo
    constructor
    · exact lt_of_lt_of_le (by linarith [Real.pi_pos] : -(Real.pi/2) < 0)
        (mul_nonneg Real.pi_pos.le (xpos i))
    · have hu := mul_le_mul_of_nonneg_left (hx i) Real.pi_pos.le
      change Real.pi*x i ≤ _ at hu
      linarith [Real.pi_pos]
  have four := harmonic_bound ha (k := 1) (by simpa using hk)
  simp only [Nat.cast_one, mul_one, mul_div_assoc] at four
  change (∏ i, |2*Real.cos (Real.pi*x i)|) ≤ t at four
  simp_rw [fun i => abs_of_pos (fpos i)] at four
  calc
    _ ≤ ∑ i, Real.log (2*Real.cos (Real.pi*x i)) :=
      Finset.sum_le_sum fun i _ => log_chord (xpos i) (hx i)
    _ = Real.log (∏ i, (2*Real.cos (Real.pi*x i))) :=
      (Real.log_prod fun i _ => (fpos i).ne').symm
    _ ≤ Real.log t := Real.log_le_log (Finset.prod_pos fun i _ => fpos i) four

/-- The projected first and second Fourier coefficients of any finite collection of angles. -/
theorem cosine_moment {ι : Type*} (s : Finset ι) (θ : ι → ℝ) :
    2 * (∑ i ∈ s, Real.cos (θ i)) ^ 2 ≤
      (s.card : ℝ) * (s.card + ∑ i ∈ s, Real.cos (2 * θ i)) := by
  have cs := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun i => Real.cos (θ i))
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at cs
  simp only [Real.cos_two_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_const, nsmul_eq_mul, mul_one]
  linarith

/-- The common chord for the last five selected frequencies. -/
theorem dyadic_chord {b : ℝ} (hb : 0 ≤ b) (hmax : b ≤ 1 / 4) :
    1 + (33 / 20 : ℝ) * b ≤ 2 * Real.cos (Real.pi * (1 - b) / 3) := by
  have hπ := Real.pi_pos
  have h := strictConcaveOn_cos_Icc.concaveOn.2
    (show Real.pi/3 ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) by constructor <;> linarith)
    (show Real.pi/4 ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) by constructor <;> linarith)
    (show 0 ≤ 1-4*b by linarith) (show 0 ≤ 4*b by linarith) (by ring)
  simp only [smul_eq_mul, Real.cos_pi_div_three, Real.cos_pi_div_four] at h
  rw [show (1 - 4*b)*(Real.pi/3) + 4*b*(Real.pi/4) = Real.pi*(1-b)/3 by ring] at h
  have hs : (113 / 80 : ℝ) ≤ Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  nlinarith [mul_nonneg hb (sub_nonneg.mpr hs)]

def tailBound : ℚ :=
  ∏ j ∈ Finset.range 5, (1 + 33 / (20 * (2 : ℚ) ^ (j+3)))

theorem tailBound_lower : (29 / 20 : ℚ) < tailBound := by
  norm_num [tailBound, Finset.prod_range_succ]

/-- Both alternatives for the zero of the sixth harmonic are inconsistent at mass at most five. -/
theorem exclude_moment_branches {p d t u v q : ℝ}
    (hp : 0 ≤ p) (hd : 0 ≤ d) (ht : 0 ≤ t) (ht₅ : t ≤ 5)
    (hbound : p ≤ t) (hm : 2*p^2 ≤ t*(t+d)) (hq : 29/20 ≤ q)
    (hu : 0 ≤ u) (hu₂ : u^2 = 3)
    (hbranch : (0 ≤ v ∧ v^2 = 2 ∧ u*v*q ≤ p ∧ d = 0) ∨
      (19/10 ≤ v ∧ u*v*q ≤ p ∧ d ≤ (3/5)*p)) : False := by
  rcases hbranch with ⟨hv, hv₂, hb, rfl⟩ | ⟨hv, hb, hr⟩
  · have huv : (u*v)^2 = 6 := by rw [mul_pow, hu₂, hv₂]; norm_num
    have huv₀ := mul_nonneg hu hv
    have hl : u*v*(29/20) ≤ p := (mul_le_mul_of_nonneg_left hq huv₀).trans hb
    have hs := sq_le_sq' (by linarith [mul_nonneg huv₀ (by norm_num : (0:ℝ) ≤ 29/20)] :
      -p ≤ u*v*(29/20)) hl
    rw [mul_pow, huv] at hs
    nlinarith [mul_nonneg (sub_nonneg.mpr ht₅) (show 0 ≤ 5+t by linarith)]
  · have hs : (17/10 : ℝ) ≤ u := by nlinarith
    have hlow := mul_le_mul_of_nonneg_right
      (mul_le_mul hs hv (by norm_num) hu) (show (0:ℝ) ≤ 29/20 by norm_num)
    have hlow' := mul_le_mul_of_nonneg_left hq (mul_nonneg hu (by linarith : 0 ≤ v))
    have h45 : 9/2 ≤ p := by linarith
    have hprod := mul_le_mul ht₅ (show t+d ≤ 8 by linarith) (by linarith : 0 ≤ t+d) (by norm_num : (0:ℝ) ≤ 5)
    nlinarith [mul_nonneg (sub_nonneg.mpr h45) (show 0 ≤ p+9/2 by linarith)]

/-- The lower bound for a product with at most 768 exceptional factors,
after squaring the factors to avoid square roots. -/
theorem seven_frequency_product {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset ι) (f : ι → ℝ) (hn : 24000 ≤ Fintype.card ι) (hs : s.card ≤ 768)
    (hbad : ∀ i ∈ s, (1/2 : ℝ)^30 ≤ f i)
    (hgood : ∀ i ∈ sᶜ, 2 ≤ f i) : 25 < ∏ i, f i := by
  have hrest : 23232 ≤ sᶜ.card := by rw [card_compl]; omega
  have left : ((1/2 : ℝ)^30)^768 ≤ ∏ i ∈ s, f i := calc
    _ ≤ ((1/2 : ℝ)^30)^s.card := pow_le_pow_of_le_one (by positivity) (by norm_num) hs
    _ = ∏ _i ∈ s, ((1/2 : ℝ)^30) := (prod_const _).symm
    _ ≤ _ := prod_le_prod₀ (fun _ _ => by positivity) hbad
  have right : (2:ℝ)^23232 ≤ ∏ i ∈ sᶜ, f i := calc
    _ ≤ (2:ℝ)^sᶜ.card := pow_le_pow_right₀ (by norm_num) hrest
    _ = ∏ _i ∈ sᶜ, (2:ℝ) := (prod_const _).symm
    _ ≤ _ := prod_le_prod₀ (fun _ _ => by norm_num) hgood
  have combine := mul_le_mul left right (by positivity) (le_trans (by positivity) left)
  rw [prod_mul_prod_compl] at combine
  have cancel : ((1/2 : ℝ)^30)^768 * 2^23232 = 2^192 := by
    rw [← pow_mul, one_div_pow, show 23232 = 30*768+192 by decide, pow_add]
    field_simp
  rw [cancel] at combine
  exact lt_of_lt_of_le (by norm_num) combine

/-- Exact arithmetic margins for the explicit version with n ≥ 24000. -/
theorem effective_margins :
    let u : ℚ := 1/100000
    let L := 1-64*u
    let V := 1/((1-16*u)*(1-8*u))
    (5/(1-8*u))^2 < 32 ∧ (1/2 : ℚ)^15 < 4*u ∧ 2*u < 1/384 ∧
    5*(5+5*V*16*u/(1-8*u)) < 12*L^2*(29/20)^2 ∧
    5*V*(1+16*u)/(17/10-8*u) < 3 ∧
    9/2 < L*(17/10)*(19/10)*(29/20) := by norm_num

/-- Logarithmic contribution of a coordinate carrying weight at most min (2w) (1/2). -/
theorem extra_log_factor {w c : ℝ} (hw : w ≤ 1) (hc : 0 ≤ c)
    (hcw : c ≤ 2*w) (hhalf : c ≤ 1/2) :
    c * Real.log 2 ≤ Real.log (2 * Real.cos (Real.pi * (1-w) / 3)) := by
  have hπ := Real.pi_pos
  have hroot : 1 ≤ Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hleft : 0 ≤ 1-2*c := by linarith
  have hright : 0 ≤ 2*c := by linarith
  have hs := strictConcaveOn_cos_Icc.concaveOn.2
    (show Real.pi/3 ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) by constructor <;> linarith)
    (show Real.pi/4 ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) by constructor <;> linarith)
    hleft hright (by ring)
  simp only [smul_eq_mul, Real.cos_pi_div_three, Real.cos_pi_div_four] at hs
  rw [show (1-2*c)*(Real.pi/3) + 2*c*(Real.pi/4) = Real.pi*(1-c/2)/3 by ring] at hs
  have hmono := Real.cos_le_cos_of_nonneg_of_le_pi
    (show 0 ≤ Real.pi*(1-w)/3 by positivity [sub_nonneg.mpr hw])
    (show Real.pi*(1-c/2)/3 ≤ Real.pi by nlinarith [mul_nonneg hπ.le hc])
    (show Real.pi*(1-w)/3 ≤ Real.pi*(1-c/2)/3 by
      nlinarith [mul_nonneg hπ.le (sub_nonneg.mpr hcw)])
  have hpos : 0 < 1-2*c + 2*c*Real.sqrt 2 := by
    nlinarith [mul_nonneg hc (sub_nonneg.mpr hroot)]
  have hl := strictConcaveOn_log_Ioi.concaveOn.2
    (show (1:ℝ) ∈ Set.Ioi 0 by norm_num)
    (show Real.sqrt 2 ∈ Set.Ioi 0 by exact lt_of_lt_of_le zero_lt_one hroot)
    hleft hright (by ring)
  simp only [smul_eq_mul, Real.log_one, Real.log_sqrt (by norm_num : (0:ℝ) ≤ 2),
    mul_zero, zero_add, mul_one] at hl
  calc
    _ = (2*c)*(Real.log 2/2) := by ring
    _ ≤ Real.log (1-2*c + 2*c*Real.sqrt 2) := hl
    _ ≤ _ := Real.log_le_log hpos (by linarith)

/-- The extra factor of two allows the same two moment branches to exclude ten holes. -/
theorem exclude_ten_moment_branches {p d t u v q : ℝ}
    (hp : 0 ≤ p) (hd : 0 ≤ d) (ht : 0 ≤ t) (ht₁₀ : t ≤ 10)
    (hbound : p ≤ t) (hm : 2*p^2 ≤ t*(t+d)) (hq : 29/20 ≤ q)
    (hu : 0 ≤ u) (hu₂ : u^2 = 3)
    (hbranch : (0 ≤ v ∧ v^2 = 2 ∧ 2*(u*v*q) ≤ p ∧ d = 0) ∨
      (19/10 ≤ v ∧ 2*(u*v*q) ≤ p ∧ d ≤ (3/5)*p)) : False := by
  apply exclude_moment_branches (p := p/2) (d := d/2) (t := t/2)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by nlinarith) hq hu hu₂
  rcases hbranch with ⟨hv, hv₂, hb, hzero⟩ | ⟨hv, hb, hr⟩
  · exact Or.inl ⟨hv, hv₂, by linarith, by linarith⟩
  · exact Or.inr ⟨hv, by linarith, by linarith⟩

/-- Multiplication by a finite sum changes an irrational mask into a single power.
The identity does not involve division, including at its possible zeros. -/
theorem clear_mask (phase z : ℂ) (L : ℕ) :
    (1 + phase*z) * (∑ j ∈ range L, (-phase*z)^j) = 1 - (-phase)^L*z^L := by
  have h := geom_sum_mul_neg (-phase*z) L
  rw [mul_comm, ← mul_pow]
  convert h using 2
  ring

/-- Passing from positive total excess to an individual element above the threshold. -/
theorem excess_forces_member {n : ℕ} {x : Fin n → ℝ} {η : ℝ}
    (hn : 0 < n) (hη : 0 < η) (hsum : η ≤ ∑ i, max (x i - 1/3) 0) :
    ∃ i, 1/3 + η/n ≤ x i := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hdiv := div_pos hη hn'
  by_contra! h
  have hterm (i : Fin n) : max (x i - 1/3) 0 < η/n := by
    exact max_lt (by linarith [h i]) hdiv
  have hlt := Finset.sum_lt_sum_of_nonempty
    (show (Finset.univ : Finset (Fin n)).Nonempty from ⟨⟨0, hn⟩, mem_univ _⟩)
    (fun i _ => hterm i)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
  rw [show (n : ℝ) * (η/n) = η by field_simp [hn'.ne']] at hlt
  exact hlt.not_ge hsum

section Winding
open Filter Topology

/-- A continuous argument tending to minus infinity hits both signs of the cosine on every ray. -/
theorem winding_no_cos_limit {θ : ℝ → ℝ}
    (hθ : ContinuousOn θ (Set.Ici 0)) (hwind : Tendsto θ atTop atBot) (u : ℝ) :
    ¬ Tendsto (fun y => Real.cos (2 * Real.pi * θ y)) atTop (𝓝 u) := by
  intro h
  obtain ⟨A, hA⟩ := Metric.tendsto_atTop.1 h (1/2) (by norm_num)
  let B := max A 0
  have hB : 0 ≤ B := le_max_right _ _
  have hBA : A ≤ B := le_max_left _ _
  have image := intermediate_value_Ici' (a := B)
    (hθ.mono (Set.Ici_subset_Ici.mpr hB)) hwind
  obtain ⟨m, hm⟩ := exists_int_le (θ B - 1)
  obtain ⟨a, ha, hfa⟩ := image (show (m : ℝ) ∈ Set.Iic (θ B) by
    exact le_trans hm (by linarith))
  obtain ⟨b, hb, hfb⟩ := image (show (m : ℝ) + 1/2 ∈ Set.Iic (θ B) by
    change (m : ℝ) + 1/2 ≤ θ B
    linarith)
  have h₁ := hA a (hBA.trans ha)
  have h₂ := hA b (hBA.trans hb)
  change dist (Real.cos (2 * Real.pi * θ a)) u < 1/2 at h₁
  change dist (Real.cos (2 * Real.pi * θ b)) u < 1/2 at h₂
  rw [hfa, mul_comm (2 * Real.pi), Real.cos_int_mul_two_pi] at h₁
  rw [hfb, show 2 * Real.pi * ((m : ℝ) + 1/2) = m * (2 * Real.pi) + Real.pi by ring,
    Real.cos_int_mul_two_pi_add_pi, dist_comm] at h₂
  have ht := dist_triangle (1:ℝ) u (-1)
  norm_num [Real.dist_eq] at ht h₁ h₂
  linarith

/-- The terminal contradiction on the negative imaginary axis, with argument measured in turns. -/
theorem winding_excludes_nonzero_limit {f : ℝ → ℂ} {θ : ℝ → ℝ} {z : ℂ}
    (hθ : ContinuousOn θ (Set.Ici 0)) (hwind : Tendsto θ atTop atBot)
    (hang : ∀ᶠ y in atTop, (f y).re / ‖f y‖ = Real.cos (2 * Real.pi * θ y))
    (hz : z ≠ 0) : ¬ Tendsto f atTop (𝓝 z) := by
  intro hf
  have h₁ := Complex.continuous_re.continuousAt.tendsto.comp hf
  have hquot := h₁.div hf.norm (norm_ne_zero_iff.mpr hz)
  exact winding_no_cos_limit hθ hwind _ (hquot.congr' hang)

end Winding

#print axioms card_holes
#print axioms fourier_holes
#print axioms harmonic_bound
#print axioms total_deficit
#print axioms cosine_moment
#print axioms dyadic_chord
#print axioms tailBound_lower
#print axioms exclude_moment_branches
#print axioms seven_frequency_product
#print axioms effective_margins
#print axioms extra_log_factor
#print axioms exclude_ten_moment_branches
#print axioms clear_mask
#print axioms excess_forces_member
#print axioms winding_no_cos_limit
#print axioms winding_excludes_nonzero_limit

end MathResearch.ModularSubsetSums
