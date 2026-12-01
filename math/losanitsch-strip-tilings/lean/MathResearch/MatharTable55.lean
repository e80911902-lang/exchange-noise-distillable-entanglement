module

public import MathResearch.Mathar28.Columns

/-! Mathar's Table 55, all weights: the geometric symmetry classes of legal
columns are equivalent to fixed-weight binary words modulo reversal. -/

@[expose] public section

namespace MathResearch.MatharTable55

open MathResearch.Mathar28

/-- With `s + 1` blocks the board has `s` internal block boundaries. -/
abbrev Boards (s t : ℕ) :=
  {xs : List Column // xs.length = 6 * (s + 1) ∧ Legal xs ∧ junctions xs = t}

abbrev Flags (s t : ℕ) := {v : List Bool // v.length = s ∧ v.count true = t}

/-- The possible lengths of legal column lists, including the empty board. -/
theorem legal_length_iff (n : ℕ) :
    (∃ xs : List Column, Legal xs ∧ xs.length = n) ↔ 6 ∣ n := by
  constructor
  · rintro ⟨xs, hx, rfl⟩
    refine ⟨(readBlocks xs).length, ?_⟩
    simpa only [length_raster] using (congrArg List.length (raster_read xs hx)).symm
  · rintro ⟨m, rfl⟩
    exact ⟨raster (List.replicate m false), legal_raster _, by simp⟩

theorem no_board_of_not_dvd {n : ℕ} (t : ℕ) (hn : ¬ 6 ∣ n) :
    IsEmpty {xs : List Column // xs.length = n ∧ Legal xs ∧ junctions xs = t} :=
  ⟨fun xs => hn ((legal_length_iff n).mp ⟨xs.val, xs.property.2.1, xs.property.1⟩)⟩

theorem zero_length_iff (xs : List Column) (t : ℕ) :
    (xs.length = 0 ∧ Legal xs ∧ junctions xs = t) ↔ xs = [] ∧ t = 0 := by
  cases xs with
  | nil => simp [Legal, junctions, eq_comm]
  | cons p qs => simp

def reversal (s t : ℕ) : Setoid (Flags s t) where
  r u v := u.val = v.val ∨ u.val = v.val.reverse
  iseqv := {
    refl := fun _ => Or.inl rfl
    symm := by
      rintro u v (h | h) <;> simp [h]
    trans := by
      rintro u v w (h | h) (j | j) <;> simp [h, j]
  }

private theorem blocks_length {s t : ℕ} (u : Boards s t) :
    (readBlocks u.val).length = s + 1 := by
  have h := congrArg List.length (raster_read _ u.property.2.1)
  simpa [u.property.1] using h

def toFlags {s t : ℕ} (u : Boards s t) : Flags s t :=
  ⟨marks (readBlocks u.val), by
    constructor
    · rw [length_marks, blocks_length]; omega
    · rw [← junctions_raster, raster_read _ u.property.2.1, u.property.2.2]⟩

def fromFlags {s t : ℕ} (v : Flags s t) : Boards s t :=
  ⟨raster (false :: rebuild false v.val), by simp [v.property.1, v.property.2]⟩

@[simp] theorem to_from {s t : ℕ} (v : Flags s t) : toFlags (fromFlags v) = v := by
  apply Subtype.ext
  simp [toFlags, fromFlags]

theorem congruence_iff {s t : ℕ} (u v : Boards s t) :
    BoardCongruent u.val v.val ↔ (reversal s t).r (toFlags u) (toFlags v) := by
  have ne (w : Boards s t) : readBlocks w.val ≠ [] := by
    intro h
    have len := blocks_length w
    simp [h] at len
  change _ ↔ marks (readBlocks u.val) = marks (readBlocks v.val) ∨
    marks (readBlocks u.val) = (marks (readBlocks v.val)).reverse
  rw [← congruent_iff_marks (ne u) (ne v), ← boardCongruent_raster,
    raster_read _ u.property.2.1, raster_read _ v.property.2.1]

/-- The quotient on the board side uses actual reflections of column coordinates. -/
def symmetries (s t : ℕ) : Setoid (Boards s t) where
  r u v := BoardCongruent u.val v.val
  iseqv := {
    refl := fun _ => Or.inl rfl
    symm := fun {u v} h =>
      (congruence_iff v u).mpr ((reversal s t).symm ((congruence_iff u v).mp h))
    trans := fun {u v w} h j => (congruence_iff u w).mpr
      ((reversal s t).trans ((congruence_iff u v).mp h) ((congruence_iff v w).mp j))
  }

/-- A weight-preserving bijection for every positive number of blocks and every weight,
including weights greater than the number of available boundaries. -/
def orbitEquiv (s t : ℕ) : Quotient (symmetries s t) ≃ Quotient (reversal s t) where
  toFun := Quotient.map toFlags (fun u v => (congruence_iff u v).mp)
  invFun := Quotient.map fromFlags (fun u v h =>
    (congruence_iff _ _).mpr (by simpa only [to_from] using h))
  left_inv := by
    intro q
    induction q using Quotient.inductionOn with
    | _ u =>
      apply Quotient.sound
      apply (congruence_iff _ _).mpr
      rw [to_from]
  right_inv := by
    intro q
    induction q using Quotient.inductionOn with
    | _ v => exact congrArg (Quotient.mk (reversal s t)) (to_from v)

/-- At weight two this quotient is the board quotient used in Conjecture 28. -/
def twoMeetingEquiv (s : ℕ) : Quotient (symmetries s 2) ≃ BoardClasses (6 * (s + 1)) :=
  Equiv.refl _

#print axioms legal_length_iff
#print axioms no_board_of_not_dvd
#print axioms zero_length_iff
#print axioms orbitEquiv
#print axioms twoMeetingEquiv

end MathResearch.MatharTable55
