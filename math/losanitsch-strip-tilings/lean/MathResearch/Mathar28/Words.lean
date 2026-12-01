module

public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Card

/-! The two-junction block words in Mathar's Conjecture 28. -/

@[expose] public section

namespace MathResearch.Mathar28

/-- Mark each boundary whose two neighbouring blocks have the same orientation. -/
def marks : List Bool → List Bool
  | a :: b :: rest => (a == b) :: marks (b :: rest)
  | _ => []

/-- Reconstruct the remaining block orientations given the first one and all marks. -/
def rebuild (first : Bool) : List Bool → List Bool
  | [] => []
  | s :: ss =>
    let next := if s then first else !first
    next :: rebuild next ss

@[simp] theorem length_rebuild (b : Bool) (s : List Bool) :
    (rebuild b s).length = s.length := by
  induction s generalizing b with
  | nil => rfl
  | cons x xs ih => simp [rebuild, ih]

@[simp] theorem marks_rebuild (b : Bool) (s : List Bool) :
    marks (b :: rebuild b s) = s := by
  induction s generalizing b with
  | nil => rfl
  | cons x xs ih => cases x <;> cases b <;> simp [rebuild, marks, ih]

theorem rebuild_marks (b : Bool) (w : List Bool) :
    rebuild b (marks (b :: w)) = w := by
  induction w generalizing b with
  | nil => rfl
  | cons x xs ih => cases x <;> cases b <;> simp [marks, rebuild, ih]

theorem rebuild_flip (b : Bool) (s : List Bool) :
    rebuild (!b) s = (rebuild b s).map Bool.not := by
  induction s generalizing b with
  | nil => rfl
  | cons x xs ih => cases x <;> cases b <;> simp [rebuild, ← ih]

theorem marks_flip : ∀ w : List Bool, marks (w.map Bool.not) = marks w
  | [] => rfl
  | [_] => rfl
  | a :: b :: xs => by
    have ih := marks_flip (b :: xs)
    cases a <;> cases b <;> simpa [marks] using ih

private theorem marks_snoc (xs : List Bool) (a b : Bool) :
    marks (xs ++ [a, b]) = marks (xs ++ [a]) ++ [a == b] := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys => simpa [marks] using ih

theorem marks_reverse : ∀ w : List Bool, marks w.reverse = (marks w).reverse
  | [] => rfl
  | [_] => rfl
  | a :: b :: xs => by
    have ih := marks_reverse (b :: xs)
    conv_rhs => rw [marks, List.reverse_cons, ← ih]
    have hba : (b == a) = (a == b) := by cases b <;> cases a <;> rfl
    simpa [List.reverse_cons, List.append_assoc, hba] using marks_snoc xs.reverse b a

private theorem same_marks {u v : List Bool} (hu : u ≠ []) (hv : v ≠ [])
    (h : marks u = marks v) : u = v ∨ u = v.map Bool.not := by
  obtain ⟨a, as, rfl⟩ := List.exists_cons_of_ne_nil hu
  obtain ⟨b, bs, rfl⟩ := List.exists_cons_of_ne_nil hv
  by_cases hab : a = b
  · subst b
    exact Or.inl (congrArg (a :: ·) (by rw [← rebuild_marks a as, h, rebuild_marks]))
  · have hab' : a = !b := by cases a <;> cases b <;> simp_all
    right
    have htail : as = bs.map Bool.not := by
      calc
        as = rebuild a (marks (b :: bs)) := by rw [← h, rebuild_marks]
        _ = bs.map Bool.not := by rw [hab', rebuild_flip, rebuild_marks]
    simp [hab', htail]

/-- The four symmetries of a nonsquare rectangle on block words. -/
def Congruent (u v : List Bool) : Prop :=
  u = v ∨ u = v.map Bool.not ∨ u = v.reverse ∨ u = v.reverse.map Bool.not

theorem congruent_iff_marks {u v : List Bool} (hu : u ≠ []) (hv : v ≠ []) :
    Congruent u v ↔ marks u = marks v ∨ marks u = (marks v).reverse := by
  constructor
  · rintro (rfl | rfl | rfl | rfl) <;> simp [marks_flip, marks_reverse]
  · rintro (h | h)
    · rcases same_marks hu hv h with h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inl h')
    · rw [← marks_reverse] at h
      rcases same_marks hu (by simpa using hv) h with h' | h'
      · exact Or.inr (Or.inr (Or.inl h'))
      · exact Or.inr (Or.inr (Or.inr h'))

/-- Three runs of unmarked seams separated by the two marked seams. -/
def gapWord (a b c : ℕ) : List Bool :=
  List.replicate a false ++ true :: (List.replicate b false ++ true :: List.replicate c false)

@[simp] theorem length_gapWord (a b c : ℕ) : (gapWord a b c).length = a + b + c + 2 := by
  simp [gapWord]
  omega

@[simp] theorem count_gapWord (a b c : ℕ) : (gapWord a b c).count true = 2 := by
  simp [gapWord, List.count_replicate]

@[simp] theorem reverse_gapWord (a b c : ℕ) : (gapWord a b c).reverse = gapWord c b a := by
  simp [gapWord, List.reverse_append, List.append_assoc]

private theorem split_first {w : List Bool} (h : 0 < w.count true) :
    ∃ a v, w = List.replicate a false ++ true :: v := by
  induction w with
  | nil => simp at h
  | cons x xs ih =>
    cases x with
    | true => exact ⟨0, xs, rfl⟩
    | false =>
      obtain ⟨a, v, rfl⟩ := ih (by simpa using h)
      exact ⟨a + 1, v, rfl⟩

private theorem count_zero {w : List Bool} (h : w.count true = 0) :
    w = List.replicate w.length false := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | true => simp at h
    | false => exact congrArg (false :: ·) (ih (by simpa using h))

theorem two_marks_iff (w : List Bool) :
    w.count true = 2 ↔ ∃ a b c, w = gapWord a b c := by
  constructor
  · intro h
    obtain ⟨a, u, rfl⟩ := split_first (w := w) (by omega)
    simp [List.count_replicate] at h
    obtain ⟨b, v, rfl⟩ := split_first (w := u) (by omega)
    simp [List.count_replicate] at h
    exact ⟨a, b, v.length, congrArg
      (fun t => List.replicate a false ++ true :: (List.replicate b false ++ true :: t))
      (count_zero h)⟩
  · rintro ⟨a, b, c, rfl⟩
    exact count_gapWord ..

private theorem first_unique {a b : ℕ} {u v : List Bool}
    (h : List.replicate a false ++ true :: u = List.replicate b false ++ true :: v) :
    a = b ∧ u = v := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => exact ⟨rfl, List.cons.inj h |>.2⟩
    | succ b => simp [List.replicate_succ] at h
  | succ a ih =>
    cases b with
    | zero => simp [List.replicate_succ] at h
    | succ b =>
      have := ih (by simpa [List.replicate_succ] using h :
        List.replicate a false ++ true :: u = List.replicate b false ++ true :: v)
      exact ⟨congrArg Nat.succ this.1, this.2⟩

theorem gapWord_inj {a b c d e f : ℕ} (h : gapWord a b c = gapWord d e f) :
    a = d ∧ b = e ∧ c = f := by
  obtain ⟨ha, rest⟩ := first_unique h
  obtain ⟨hb, tailEq⟩ := first_unique rest
  exact ⟨ha, hb, by simpa using congrArg List.length tailEq⟩

@[simp] theorem length_marks : ∀ w : List Bool, (marks w).length = w.length - 1
  | [] => rfl
  | [_] => rfl
  | a :: b :: xs => by simp [marks, length_marks (b :: xs)]

/-- A board with `n + 1` blocks has `n` internal block boundaries. -/
abbrev TwoWords (n : ℕ) :=
  {w : List Bool // w.length = n + 1 ∧ (marks w).count true = 2}

def wordSetoid (n : ℕ) : Setoid (TwoWords n) where
  r u v := marks u.val = marks v.val ∨ marks u.val = (marks v.val).reverse
  iseqv := {
    refl := fun _ => Or.inl rfl
    symm := by
      rintro u v (h | h)
      · exact Or.inl h.symm
      · exact Or.inr (by rw [h, List.reverse_reverse])
    trans := by
      rintro u v w (h | h) (j | j) <;> simp [h, j]
  }

theorem wordSetoid_iff (n : ℕ) (u v : TwoWords n) :
    (wordSetoid n).r u v ↔ Congruent u.val v.val := by
  apply Iff.symm
  apply congruent_iff_marks <;> intro h
  · have := u.property.1
    simp [h] at this
  · have := v.property.1
    simp [h] at this

abbrev Classes (n : ℕ) := Quotient (wordSetoid n)

/-- A canonical mark word has outer gaps `a ≤ c`; its length determines `c`. -/
abbrev Parameters (n : ℕ) := {p : ℕ × ℕ // 2 * p.1 + p.2 + 2 ≤ n}

def representative {n : ℕ} (p : Parameters n) : TwoWords n :=
  let a := p.val.1
  let b := p.val.2
  let s := gapWord a b (n - (a + b + 2))
  ⟨false :: rebuild false s, by
    have hp := p.property
    constructor
    · simp [s, a, b]
      omega
    · simp [s]⟩

def toClass {n : ℕ} (p : Parameters n) : Classes n :=
  Quotient.mk (wordSetoid n) (representative p)

theorem toClass_bijective (n : ℕ) : Function.Bijective (toClass (n := n)) := by
  constructor
  · rintro ⟨⟨a, b⟩, hab⟩ ⟨⟨d, e⟩, hde⟩ eqv
    have rel := Quotient.exact eqv
    change marks (false :: _) = marks (false :: _) ∨
      marks (false :: _) = (marks (false :: _)).reverse at rel
    simp only [marks_rebuild, reverse_gapWord] at rel
    rcases rel with h | h <;> obtain ⟨h₁, h₂, h₃⟩ := gapWord_inj h <;>
      apply Subtype.ext <;> apply Prod.ext <;> dsimp at * <;> omega
  · intro q
    induction q using Quotient.inductionOn with
    | _ w =>
      obtain ⟨a, b, c, hs⟩ := (two_marks_iff _).mp w.property.2
      have hn := congrArg List.length hs
      simp [w.property.1] at hn
      by_cases hac : a ≤ c
      · refine ⟨⟨(a, b), by dsimp; omega⟩, Quotient.sound (Or.inl ?_)⟩
        simp [representative, hs, show n - (a + b + 2) = c by omega]
      · refine ⟨⟨(c, b), by dsimp; omega⟩, Quotient.sound (Or.inr ?_)⟩
        simp [representative, hs, show n - (c + b + 2) = a by omega]

/-- Parametrize a rectangle by successive bottom and left edges of its nested rectangles. -/
def rectangleEquiv (n : ℕ) :
    Parameters n ≃ Fin (n / 2) × Fin ((n + 1) / 2) where
  toFun := fun ⟨⟨a, b⟩, h⟩ => by
    change 2 * a + b + 2 ≤ n at h
    exact if small : a + b < n / 2 then
      (⟨a + b, small⟩, ⟨a, by omega⟩)
    else (⟨a, by omega⟩, ⟨2 * a + b + 1 - n / 2, by omega⟩)
  invFun := fun (⟨u, hu⟩, ⟨v, hv⟩) =>
    if h : v ≤ u then ⟨(v, u - v), by dsimp; omega⟩
    else ⟨(u, n / 2 + v - (2 * u + 1)), by dsimp; omega⟩
  left_inv := by
    rintro ⟨⟨a, b⟩, h⟩
    dsimp at h ⊢
    split <;> dsimp <;> split <;> apply Subtype.ext <;> apply Prod.ext <;> dsimp <;> omega
  right_inv := by
    rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
    dsimp
    split <;> dsimp <;> split <;> apply Prod.ext <;> apply Fin.ext <;> dsimp <;> omega

noncomputable def classEquiv (n : ℕ) :
    Classes n ≃ Fin (n / 2) × Fin ((n + 1) / 2) :=
  (Equiv.ofBijective _ (toClass_bijective n)).symm.trans (rectangleEquiv n)

noncomputable instance (n : ℕ) : Fintype (Classes n) :=
  Fintype.ofEquiv _ (classEquiv n).symm

theorem class_count (n : ℕ) :
    Fintype.card (Classes n) = (n / 2) * ((n + 1) / 2) := by
  rw [Fintype.card_congr (classEquiv n), Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

#print axioms wordSetoid_iff
#print axioms class_count

end MathResearch.Mathar28
