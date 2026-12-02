module

public import MathResearch.ModularSubsetSums
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Embedding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

@[expose] public section

open Finset
open scoped BigOperators

namespace MathResearch.ModularSubsetSums

/-- Ordinary integer subset sums, including the empty sum, for positive natural inputs. -/
def integerSum {n : ℕ} (a : Fin n → ℕ) (s : Finset (Fin n)) : ℕ :=
  ∑ i ∈ s, a i

def DistinctInteger {n : ℕ} (a : Fin n → ℕ) : Prop :=
  Function.Injective (integerSum a)

private theorem sum_subset_le_total {n : ℕ} (a : Fin n → ℕ) (s : Finset (Fin n)) :
    integerSum a s ≤ ∑ i, a i :=
  sum_le_sum_of_subset (subset_univ s)

private theorem distinct_mod_of_total_lt {n M : ℕ} {a : Fin n → ℕ}
    (hd : DistinctInteger a) (htotal : ∑ i, a i < M) : DistinctMod M a := by
  intro s u heq
  apply hd
  have hs (v : Finset (Fin n)) : ((integerSum a v : ℕ) : ZMod M) = residue M a v := by
    simp [integerSum, residue]
  have h := congrArg ZMod.val ((hs s).trans (heq.trans (hs u).symm))
  rwa [ZMod.val_natCast_of_lt ((sum_subset_le_total a s).trans_lt htotal),
    ZMod.val_natCast_of_lt ((sum_subset_le_total a u).trans_lt htotal)] at h

private theorem sum_count {n : ℕ} {a : Fin n → ℕ} (hd : DistinctInteger a) :
    2^n ≤ (∑ i, a i) + 1 := by
  let f (s : Finset (Fin n)) : Fin ((∑ i, a i)+1) :=
    ⟨integerSum a s, Nat.lt_succ_of_le (sum_subset_le_total a s)⟩
  have inj : Function.Injective f := fun _ _ h => hd (congrArg Fin.val h)
  simpa using Fintype.card_le_of_injective f inj

private theorem prefix_distinct {n : ℕ} {a : Fin (n+1) → ℕ} (hd : DistinctInteger a) :
    DistinctInteger (fun i : Fin n => a i.castSucc) := by
  intro s u h
  apply map_injective (Fin.castSuccEmb (n := n))
  apply hd
  simpa [integerSum] using h

private theorem prefix_no_shift {n : ℕ} {a : Fin (n+1) → ℕ} (hd : DistinctInteger a)
    (s u : Finset (Fin n)) :
    integerSum (fun i : Fin n => a i.castSucc) s ≠
      integerSum (fun i : Fin n => a i.castSucc) u + a (Fin.last n) := by
  intro h
  let emb : Fin n ↪ Fin (n+1) := Fin.castSuccEmb
  have lastAbsent (v : Finset (Fin n)) : Fin.last n ∉ v.map emb := by
    intro hv
    obtain ⟨i, _, hi⟩ := mem_map.mp hv
    exact i.castSucc_lt_last.ne hi
  have sums : integerSum a (s.map emb) =
      integerSum a (insert (Fin.last n) (u.map emb)) := by
    rw [integerSum, integerSum, sum_insert (lastAbsent u)]
    simpa [integerSum, emb, add_comm] using h
  have same := hd sums
  exact lastAbsent s (same ▸ mem_insert_self _ _)

private theorem count_pairs {ι : Type*} [Fintype ι] (s : ι → ℕ) (a : ℕ)
    (hd : Function.Injective s) (hb : ∀ i, s i < 2*a)
    (hn : ∀ i j, s i ≠ s j + a) : Fintype.card ι ≤ a := by
  let f (i : ι) : Fin a :=
    ⟨if s i < a then s i else s i-a, by split <;> have := hb i <;> omega⟩
  have inj : Function.Injective f := by
    intro i j hij
    have h := congrArg Fin.val hij
    change (if s i < a then s i else s i-a) = (if s j < a then s j else s j-a) at h
    split_ifs at h with hi hj
    · exact hd h
    · exact (hn j i (by omega)).elim
    · exact (hn i j (by omega)).elim
    · exact hd (by omega)
  simpa using Fintype.card_le_of_injective f inj

private theorem last_above_third {n t : ℕ} {a : Fin (n+1) → ℕ}
    (hd : DistinctInteger a) (hinc : Monotone a)
    (htotal : ∑ i, a i < 2^(n+1)+t) (hcap : 8*t ≤ 2^(n+1)) :
    2^(n+1)+t < 3*a (Fin.last n) := by
  let M := 2^(n+1)+t
  have hM : 1 < M := by
    dsimp [M]
    rw [pow_succ]
    have h : 0 < 2^n := pow_pos (by decide) _
    omega
  have hMpos : 0 < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  let _ : NeZero (2^(n+1)+t) := ⟨by change M ≠ 0; omega⟩
  have hone : (1 : ZMod (2^(n+1)+t)) ≠ 0 :=
    fun h => (by omega : M ≠ 1) (ZMod.one_eq_zero_iff.mp h)
  have hmod := distinct_mod_of_total_lt hd htotal
  by_contra! hsmall
  have hx (i : Fin (n+1)) : (a i : ℝ)/M ≤ 1/3 := by
    have hh : 3*a i ≤ M := by
      have := hinc (Fin.le_last i)
      change 3*a (Fin.last n) ≤ M at hsmall
      omega
    have hh' : 3*(a i : ℝ) ≤ M := by exact_mod_cast hh
    apply (div_le_iff₀ hMpos).2
    linarith
  have hfour := harmonic_bound hmod (k := 1) (by simpa using hone)
  simp only [Nat.cast_one, mul_one, mul_div_assoc] at hfour
  change (∏ i, |2*Real.cos (Real.pi*((a i : ℝ)/M))|) ≤ (t:ℝ) at hfour
  have htpos : 0 < (t:ℝ) := lt_of_lt_of_le (Finset.prod_pos (fun i _ => by
    apply abs_pos.mpr
    apply ne_of_gt
    apply mul_pos (by norm_num)
    apply Real.cos_pos_of_mem_Ioo
    have hx₀ : 0 ≤ (a i : ℝ)/M := by positivity
    constructor
    · linarith [Real.pi_pos, mul_nonneg Real.pi_pos.le hx₀]
    · linarith [Real.pi_pos, mul_le_mul_of_nonneg_left (hx i) Real.pi_pos.le])) hfour
  have deficit := total_deficit hmod hone hx
  change (∑ i, (1-3*((a i : ℝ)/M))*Real.log 2) ≤ Real.log t at deficit
  simp only [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    ← Finset.mul_sum, ← Finset.sum_div] at deficit
  have hfrac : (∑ i, (a i : ℝ))/(M:ℝ) < 1 := by
    apply (div_lt_one hMpos).2
    exact_mod_cast htotal
  have hstrict := mul_lt_mul_of_pos_right
    (show ((n+1:ℕ):ℝ)-3 < ((n+1:ℕ):ℝ)-3*((∑ i,(a i:ℝ))/M) by linarith)
    (Real.log_pos (by norm_num : (1:ℝ) < 2))
  have hcap' : 8*(t:ℝ) ≤ 2^(n+1) := by exact_mod_cast hcap
  have hu := Real.log_le_log (mul_pos (by norm_num : (0:ℝ) < 8) htpos) hcap'
  rw [Real.log_mul (by norm_num) htpos.ne', Real.log_pow] at hu
  have logEight : Real.log 8 = 3*Real.log 2 := by
    rw [show (8:ℝ) = 2^3 by norm_num, Real.log_pow]
    norm_num
  rw [logEight] at hu
  linarith

private theorem last_bounds {n t : ℕ} {a : Fin (n+1) → ℕ} (hd : DistinctInteger a)
    (hinc : Monotone a) (htotal : ∑ i, a i < 2^(n+1)+t) (hcap : 8*t ≤ 2^(n+1)) :
    (2^n ≤ a (Fin.last n) ∧ a (Fin.last n) ≤ 2^n+t) ∧
      (∑ i : Fin n, a i.castSucc) < 2^n+t := by
  let b (i : Fin n) := a i.castSucc
  have hsum : (∑ i, a i) = (∑ i, b i)+a (Fin.last n) := Fin.sum_univ_castSucc a
  have big := last_above_third hd hinc htotal hcap
  have hpair : ∀ s, integerSum b s < 2*a (Fin.last n) := by
    intro s
    have h := sum_subset_le_total b s
    omega
  have hlow := count_pairs (integerSum b) (a (Fin.last n))
    (prefix_distinct hd) hpair (prefix_no_shift hd)
  have hcount := sum_count (prefix_distinct hd)
  change 2^n ≤ (∑ i, b i)+1 at hcount
  simp only [Fintype.card_finset, Fintype.card_fin] at hlow
  change (_ ≤ _ ∧ _ ≤ _) ∧ (∑ i, b i) < _
  rw [pow_succ] at htotal
  omega

/-- Corollary 6.1, with zero-based indices: if 8t ≤ 2^(i+1), the i-th element is
between 2^i and 2^i+t. Distinctness of ordinary subset sums forces positive inputs. -/
theorem integer_prefix_bounds {n t : ℕ} {a : Fin n → ℕ}
    (hd : DistinctInteger a) (hinc : Monotone a) (htotal : ∑ i, a i < 2^n+t)
    (i : Fin n) (hcap : 8*t ≤ 2^(i.val+1)) :
    2^i.val ≤ a i ∧ a i ≤ 2^i.val+t := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    have hlast : 8*t ≤ 2^(n+1) := hcap.trans
      (pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) (by omega : i.val+1 ≤ n+1))
    obtain ⟨hb, hprefix⟩ := last_bounds hd hinc htotal hlast
    by_cases h : i.val = n
    · have heq : i = Fin.last n := Fin.ext h
      subst i
      exact hb
    · have hi : i.val < n := by omega
      let j : Fin n := ⟨i.val, hi⟩
      have hmono : Monotone (fun u : Fin n => a u.castSucc) := fun _ _ hle => hinc hle
      exact ih (prefix_distinct hd) hmono hprefix j hcap

#print axioms integer_prefix_bounds

end MathResearch.ModularSubsetSums
