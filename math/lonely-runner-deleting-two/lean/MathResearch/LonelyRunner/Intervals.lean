module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace MathResearch.LonelyRunner

/-- A point of a circle of circumference `n` is strictly between two bad bands. -/
def Clear (n margin x : ℝ) : Prop :=
  ∃ j : ℤ, n * j + margin < x ∧ x < n * ((j : ℝ) + 1) - margin

theorem window {n g l b : ℝ} (hn : 0 < n) (hg₀ : 0 ≤ g) (hg : 2*g < n) (hl : 2*g < b-l) :
    ∃ x, l < x ∧ x < b ∧ Clear n g x := by
  let j : ℤ := ⌊(l+g)/n⌋
  have hlo : (j : ℝ)*n ≤ l+g := (le_div_iff₀ hn).mp (Int.floor_le _)
  have hhi : l+g < ((j : ℝ)+1)*n := (div_lt_iff₀ hn).mp (Int.lt_floor_add_one _)
  have overlap : max l (n*j+g) < min b (n*((j : ℝ)+1)-g) := by
    apply lt_min <;> apply max_lt <;> nlinarith
  obtain ⟨x, hx, hy⟩ := exists_between overlap
  exact ⟨x, (max_lt_iff.mp hx).1, (lt_min_iff.mp hy).1,
    j, (max_lt_iff.mp hx).2, (lt_min_iff.mp hy).2⟩

theorem time_window {n g w a b : ℝ} (hn : 0 < n) (hg₀ : 0 ≤ g) (hg : 2*g < n)
    (hw : 0 < w) (hl : 2*g < w*(b-a)) :
    ∃ t, a < t ∧ t < b ∧ Clear n g (w*t) := by
  obtain ⟨x, hx, hy, hz⟩ := window (l := w*a) (b := w*b) hn hg₀ hg (by linarith)
  refine ⟨x/w, (lt_div_iff₀ hw).mpr (by linarith), (div_lt_iff₀ hw).mpr (by linarith), ?_⟩
  rwa [mul_div_cancel₀ _ hw.ne']

/-- Two arbitrary ordered speeds have a simultaneous strict witness in a long interval. -/
theorem two_speeds {n u v a b : ℝ} (hn : 5 ≤ n) (hu : 0 < u) (huv : u ≤ v)
    (hl : 7 < u*(b-a)) :
    ∃ t, a < t ∧ t < b ∧ Clear n 1 (u*t) ∧ Clear n 1 (v*t) := by
  let h := 5 / (4*u)
  have hh : 0 < h := by dsimp [h]; positivity
  have huh : u*h = 5/4 := by dsimp [h]; field_simp
  have hvh : u*h ≤ v*h := mul_le_mul_of_nonneg_right huv hh.le
  obtain ⟨s, hs₁, hs₂, j, hj₁, hj₂⟩ :=
    time_window (g := 9/4) (a := a+h) (b := b-h) (by linarith : 0 < n)
      (by norm_num) (by linarith) hu (by nlinarith)
  obtain ⟨t, ht₁, ht₂, ht⟩ :=
    time_window (g := 1) (a := s-h) (b := s+h) (by linarith : 0 < n)
      (by norm_num) (by linarith) (lt_of_lt_of_le hu huv) (by nlinarith)
  refine ⟨t, by linarith, by linarith, ⟨j, ?_, ?_⟩, ht⟩
  · nlinarith [mul_lt_mul_of_pos_left ht₁ hu]
  · nlinarith [mul_lt_mul_of_pos_left ht₂ hu]

def speeds (n r u v : ℕ) (w : ℕ) : Prop :=
  (0 < w ∧ w < n ∧ w ≠ 2 ∧ w ≠ r) ∨ w = u ∨ w = v

def HasStrict (n r u v : ℕ) : Prop :=
  ∃ x : ℝ, ∀ w, speeds n r u v w → Clear n 1 (w*x)

/-- The common interval around half a period for all old speeds except 2. -/
theorem half_period {n w : ℕ} (hn : 5 ≤ n) (hw : 0 < w) (hwn : w < n) (hw₂ : w ≠ 2)
    {x : ℝ} (h₁ : (n : ℝ)/2 + 1/4 < x)
    (h₂ : x < (n : ℝ)/2 + (n-2)/(2*(n-1))) : Clear n 1 (w*x) := by
  let y := x - (n : ℝ)/2
  have hn' : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hwy : (w : ℝ)*y ≤ (n-1)*y := by
    apply mul_le_mul_of_nonneg_right
    · have : (w : ℝ)+1 ≤ n := by exact_mod_cast hwn
      linarith
    · dsimp [y]; linarith
  have hy : 1/4 < y := by dsimp [y]; linarith
  have hu := (lt_div_iff₀ (show 0 < 2*((n : ℝ)-1) by linarith)).mp
    (show y < ((n : ℝ)-2)/(2*(n-1)) by dsimp [y]; linarith)
  let j : ℕ := w / 2
  have wpos : (0 : ℝ) < w := by exact_mod_cast hw
  have low := mul_lt_mul_of_pos_left hy wpos
  have prod : (w : ℝ)*x = w*y + w*n/2 := by dsimp [y]; ring
  refine ⟨(j : ℤ), ?_⟩
  push_cast
  have cases' : w = 2*j ∨ w = 2*j+1 := by dsimp [j]; omega
  rcases cases' with he | ho
  · have four : (4 : ℝ) ≤ w := by exact_mod_cast (show 4 ≤ w by omega)
    have eq : (w : ℝ) = 2*j := by exact_mod_cast he
    constructor <;> nlinarith [congrArg (fun z : ℝ => z * n) eq]
  · have eq : (w : ℝ) = 2*j+1 := by exact_mod_cast ho
    constructor <;> nlinarith [congrArg (fun z : ℝ => z * n) eq]

theorem large_speeds {n r u v : ℕ} (hn : 5 ≤ n) (hnu : n ≤ u) (huv : u < v)
    (hlarge : 28*(n-1) < u*(n-3)) : HasStrict n r u v := by
  have hn' : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hu : (0 : ℝ) < u := by exact_mod_cast (show 0 < u by omega)
  have h : 28*((n : ℝ)-1) < u*((n : ℝ)-3) := by
    have hc : ((28*(n-1) : ℕ) : ℝ) < (u*(n-3) : ℕ) := by exact_mod_cast hlarge
    push_cast [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_sub (show 3 ≤ n by omega)] at hc
    exact hc
  let a : ℝ := n/2 + 1/4
  let b : ℝ := n/2 + (n-2)/(2*(n-1))
  have len : b-a = ((n : ℝ)-3)/(4*(n-1)) := by
    dsimp [a,b]; field_simp [show (n : ℝ)-1 ≠ 0 by linarith]; ring
  have hlen : 7 < (u : ℝ)*(b-a) := by
    rw [len, ← mul_div_assoc]
    apply (lt_div_iff₀ (by linarith : 0 < 4*((n : ℝ)-1))).mpr
    linarith
  obtain ⟨x, hx₁, hx₂, h₁, h₂⟩ := two_speeds (v := (v:ℝ)) hn' hu (by exact_mod_cast huv.le) hlen
  refine ⟨x, fun w hw => ?_⟩
  rcases hw with ⟨hw, hwn, hh, _⟩ | rfl | rfl
  · exact half_period hn hw hwn hh hx₁ hx₂
  · exact h₁
  · exact h₂

end MathResearch.LonelyRunner
