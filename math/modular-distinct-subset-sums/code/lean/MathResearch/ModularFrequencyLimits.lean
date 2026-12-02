module

public import MathResearch.ModularSubsetSums
public import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum

@[expose] public section

open Finset Filter Topology
open scoped BigOperators

namespace MathResearch.ModularSubsetSums

/-- A finite exponential sum with unit bases which is nonzero at zero cannot decay.
Inversion of the bases gives the identical assertion on the negative half-line. -/
theorem finite_exponential_sum_no_decay {ι : Type*} [Fintype ι]
    (z : ι → Circle) (c : ι → ℂ) (hne : (∑ i, c i) ≠ 0) :
    ¬ Tendsto (fun n : ℕ => ∑ i, c i * (z i : ℂ)^n) atTop (𝓝 0) := by
  let f (x : ι → Circle) : ℂ := ∑ i, c i * (x i : ℂ)
  have hc : Continuous f := by dsimp [f]; fun_prop
  have hcluster : MapClusterPt (∑ i, c i) atTop
      (fun n : ℕ => ∑ i, c i * (z i : ℂ)^n) := by
    simpa [f, Function.comp_def] using
      (mapClusterPt_one_atTop_pow z).continuousAt_comp hc.continuousAt
  intro h
  exact hne (eq_of_nhds_neBot (ClusterPt.mono hcluster h).neBot)

/-- A positive integral multiple of an irrational frequency has a representative
in any prescribed positive arc of the unit circle. -/
theorem small_positive_multiple {α ε : ℝ} (hα : Irrational α) (hε : 0 < ε) :
    ∃ (L : ℕ) (β : ℝ), 0 < L ∧ 0 < β ∧ β < ε ∧
      (β : AddCircle (1:ℝ)) = L • (α : AddCircle (1:ℝ)) := by
  let a : AddCircle (1:ℝ) := α
  have hdZ : DenseRange (fun n : ℤ => n • a) :=
    AddCircle.denseRange_zsmul_coe_iff.mpr (by simpa using hα)
  have hd : DenseRange (fun n : ℕ => n • a) := denseRange_zsmul_iff_nsmul.mp hdZ
  let s := Set.Ioo 0 (min ε 1)
  have hs : s.Nonempty := Set.nonempty_Ioo.mpr (lt_min hε zero_lt_one)
  have ho : IsOpenMap (fun x : ℝ => (x : AddCircle (1:ℝ))) := QuotientAddGroup.isOpenMap_coe
  obtain ⟨L, β, hβ, heq⟩ := hd.exists_mem_open (ho s isOpen_Ioo) (hs.image _)
  have hβ₀ := hβ.1
  have hβ₁ := hβ.2.trans_le (min_le_right _ _)
  have hL : 0 < L := by
    by_contra! h
    have hz : L = 0 := Nat.eq_zero_of_le_zero h
    subst L
    rw [zero_smul] at heq
    have hzero := (AddCircle.coe_eq_zero_iff_of_mem_Ico (p := (1:ℝ)) ⟨hβ₀.le, hβ₁⟩).mp heq
    exact hβ₀.ne' hzero
  exact ⟨L, β, hL, hβ₀, hβ.2.trans_le (min_le_left _ _), heq⟩

/-- The shortened frequency gives exactly the same cleared factor at every integer
sample. No division by the original factor is required. -/
theorem shorten_sampled_mask {α ε : ℝ} (hα : Irrational α) (hε : 0 < ε)
    (phase : ℂ) (χ : AddChar (AddCircle (1:ℝ)) ℂ) :
    ∃ (L : ℕ) (β : ℝ), 0 < L ∧ 0 < β ∧ β < ε ∧
      ∀ m : ℤ,
        let z := χ ((-m) • (α : AddCircle (1:ℝ)))
        (1 + phase*z) * (∑ j ∈ range L, (-phase*z)^j) =
          1 - (-phase)^L * χ ((-m) • (β : AddCircle (1:ℝ))) := by
  obtain ⟨L, β, hL, hβ, hεβ, heq⟩ := small_positive_multiple hα hε
  refine ⟨L, β, hL, hβ, hεβ, ?_⟩
  intro m
  dsimp only
  rw [clear_mask, heq, smul_comm (-m) L, AddChar.map_nsmul_eq_pow]

#print axioms finite_exponential_sum_no_decay
#print axioms small_positive_multiple
#print axioms shorten_sampled_mask

end MathResearch.ModularSubsetSums
