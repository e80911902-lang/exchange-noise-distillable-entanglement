module

public import MathResearch.Mathar28.Words
public import Mathlib.SetTheory.Cardinal.Finite

/-! Local descriptions of the unit columns of an exact cover of a height-five strip. -/

@[expose] public section

namespace MathResearch.Mathar28

/-- Each column meets one tile of height two and one of height three.
The offsets are the horizontal distances from their respective left edges. -/
structure Column where
  lowThin : Bool
  thin : Fin 3
  thick : Fin 2
  deriving DecidableEq

def Starts (p : Column) : Prop := p.thin = 0 ∧ p.thick = 0
def Ends (p : Column) : Prop := p.thin = 2 ∧ p.thick = 1

/-- An unfinished tile continues with the same vertical interval. A tile at its
last column is followed by a tile at offset zero in the band of the same height. -/
def Fits (p q : Column) : Prop :=
  q.thin.val = (p.thin.val + 1) % 3 ∧ q.thick.val = (p.thick.val + 1) % 2 ∧
    (p.thin.val < 2 ∨ p.thick.val < 1 → q.lowThin = p.lowThin)

def Extends (p : Column) : List Column → Prop
  | [] => Ends p
  | q :: qs => Fits p q ∧ Extends q qs

def Legal : List Column → Prop
  | [] => True
  | q :: qs => Starts q ∧ Extends q qs

def phase (b : Bool) (j : ℕ) : Column :=
  ⟨b, ⟨j % 3, Nat.mod_lt _ (by decide)⟩, ⟨j % 2, Nat.mod_lt _ (by decide)⟩⟩

def block (b : Bool) : List Column :=
  [phase b 0, phase b 1, phase b 2, phase b 3, phase b 4, phase b 5]

def raster (w : List Bool) : List Column := w.flatMap block

@[simp] theorem length_raster (w : List Bool) : (raster w).length = 6 * w.length := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
    change (block b ++ raster bs).length = 6 * (bs.length + 1)
    rw [List.length_append, ih]
    change 6 + 6 * bs.length = _
    omega

private theorem initial (b : Bool) (i : Fin 3) (j : Fin 2) :
    Starts ⟨b, i, j⟩ → (⟨b, i, j⟩ : Column) = phase b 0 := by
  rintro ⟨rfl, rfl⟩
  rfl

private theorem forced_step : ∀ (i : Fin 5) (b o : Bool) (u : Fin 3) (v : Fin 2),
    Fits (phase b i.val) ⟨o, u, v⟩ ↔ (⟨o, u, v⟩ : Column) = phase b (i.val + 1) := by
  unfold Fits phase
  decide

private theorem unfinished : ∀ (i : Fin 5) (b : Bool), ¬ Ends (phase b i.val) := by
  unfold Ends phase
  decide

private theorem next_column (b : Bool) (i : Fin 5) (xs : List Column)
    (h : Extends (phase b i.val) xs) :
    ∃ ys, xs = phase b (i.val + 1) :: ys ∧ Extends (phase b (i.val + 1)) ys := by
  cases xs with
  | nil => exact (unfinished i b h).elim
  | cons p ps =>
    rcases p with ⟨o, u, v⟩
    have he := (forced_step i b o u v).mp h.1
    exact ⟨ps, by rw [he], he ▸ h.2⟩

private theorem clean_end (b : Bool) (xs : List Column) :
    Extends (phase b 5) xs ↔ Legal xs := by
  cases xs with
  | nil => exact ⟨fun _ => trivial, fun _ => ⟨rfl, rfl⟩⟩
  | cons p ps =>
    rcases p with ⟨o, u, v⟩
    have step : ∀ (s t : Bool) (i : Fin 3) (j : Fin 2),
        Fits (phase s 5) ⟨t, i, j⟩ ↔ Starts ⟨t, i, j⟩ := by
      unfold Fits Starts phase
      decide
    exact and_congr (step b o u v) Iff.rfl

private theorem first_block {p : Column} {xs : List Column} (h : Legal (p :: xs)) :
    ∃ b rest, p :: xs = block b ++ rest ∧ Legal rest := by
  rcases p with ⟨b, u, v⟩
  have he := initial b u v h.1
  have h0 : Extends (phase b 0) xs := he ▸ h.2
  obtain ⟨t1, rfl, h1⟩ := next_column b (0 : Fin 5) _ h0
  obtain ⟨t2, rfl, h2⟩ := next_column b (1 : Fin 5) _ h1
  obtain ⟨t3, rfl, h3⟩ := next_column b (2 : Fin 5) _ h2
  obtain ⟨t4, rfl, h4⟩ := next_column b (3 : Fin 5) _ h3
  obtain ⟨rest, rfl, h5⟩ := next_column b (4 : Fin 5) _ h4
  exact ⟨b, rest, by rw [he]; rfl, (clean_end b rest).mp h5⟩

def readBlocks (xs : List Column) : List Bool :=
  (xs.filter (fun p => p.thin == 0 && p.thick == 0)).map Column.lowThin

@[simp] theorem read_raster (w : List Bool) : readBlocks (raster w) = w := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
    change readBlocks (block b ++ raster bs) = _
    simpa [readBlocks, block, phase] using ih

private theorem legal_prepend (b : Bool) {xs : List Column} (h : Legal xs) :
    Legal (block b ++ xs) := by
  have h5 := (clean_end b xs).mpr h
  exact ⟨⟨rfl, rfl⟩, (forced_step 0 b ..).mpr rfl, (forced_step 1 b ..).mpr rfl,
    (forced_step 2 b ..).mpr rfl, (forced_step 3 b ..).mpr rfl,
    (forced_step 4 b ..).mpr rfl, h5⟩

@[simp] theorem legal_raster (w : List Bool) : Legal (raster w) := by
  induction w with
  | nil => trivial
  | cons b bs ih => exact legal_prepend b ih

/-- Every legal strip can be reconstructed from its block orientations. -/
theorem raster_read (xs : List Column) (h : Legal xs) : raster (readBlocks xs) = xs := by
  match xs with
  | [] => rfl
  | p :: ps =>
    obtain ⟨b, rest, he, hr⟩ := first_block h
    have ih := raster_read rest hr
    have eqv : p :: ps = raster (b :: readBlocks rest) := by
      change _ = block b ++ raster (readBlocks rest)
      rw [ih, he]
    rw [eqv, read_raster]
termination_by xs.length
decreasing_by
  have := congrArg List.length he
  simp [block] at this
  simp
  omega

/-- Two columns have a four-corner meet at their common edge precisely when all
four touching rectangles end/start there and the two horizontal cuts have equal height. -/
def four (p q : Column) : Bool :=
  p.thin == 2 && p.thick == 1 && q.thin == 0 && q.thick == 0 && p.lowThin == q.lowThin

def junctions : List Column → ℕ
  | p :: q :: qs => (four p q).toNat + junctions (q :: qs)
  | _ => 0

private theorem block_junctions (a b : Bool) (qs : List Column) :
    junctions (block a ++ phase b 0 :: qs) =
      (a == b).toNat + junctions (phase b 0 :: qs) := by
  cases a <;> cases b <;> simp [block, junctions, four, phase]

@[simp] theorem junctions_raster : ∀ w : List Bool,
    junctions (raster w) = (marks w).count true
  | [] => rfl
  | [b] => by cases b <;> rfl
  | a :: b :: bs => by
    have ih := junctions_raster (b :: bs)
    calc
      junctions (raster (a :: b :: bs)) =
          (a == b).toNat + junctions (raster (b :: bs)) := block_junctions a b _
      _ = _ := by rw [ih, marks, List.count_cons]; cases a <;> cases b <;> simp [Nat.add_comm]

/-- The two reflections, acting on actual column data including horizontal offsets. -/
def vertical (p : Column) : Column := { p with lowThin := !p.lowThin }

def horizontal (p : Column) : Column :=
  ⟨p.lowThin, ⟨2 - p.thin.val, by omega⟩, ⟨1 - p.thick.val, by omega⟩⟩

def flipUp (xs : List Column) := xs.map vertical
def flipEnds (xs : List Column) := xs.reverse.map horizontal

@[simp] theorem flipUp_raster (w : List Bool) :
    flipUp (raster w) = raster (w.map Bool.not) := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
    change (block b ++ raster bs).map vertical = block (!b) ++ _
    rw [List.map_append]
    exact congrArg₂ List.append rfl ih

@[simp] theorem flipEnds_raster (w : List Bool) :
    flipEnds (raster w) = raster w.reverse := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
    change ((block b ++ raster bs).reverse.map horizontal) = _
    simp only [List.reverse_append, List.map_append, List.reverse_cons, raster, List.flatMap_append]
    exact congrArg₂ List.append ih (by cases b <;> decide)

def BoardCongruent (u v : List Column) : Prop :=
  u = v ∨ u = flipUp v ∨ u = flipEnds v ∨ u = flipUp (flipEnds v)

theorem boardCongruent_raster (u v : List Bool) :
    BoardCongruent (raster u) (raster v) ↔ Congruent u v := by
  have inj : Function.Injective raster := fun _ _ h => by
    simpa only [read_raster] using congrArg readBlocks h
  simp only [BoardCongruent, Congruent, flipUp_raster, flipEnds_raster, inj.eq_iff]

abbrev TwoBoards (n : ℕ) :=
  {xs : List Column // xs.length = n ∧ Legal xs ∧ junctions xs = 2}

private theorem board_word_nonempty {n : ℕ} (u : TwoBoards n) : readBlocks u.val ≠ [] := by
  intro h
  have e := raster_read _ u.property.2.1
  rw [h] at e
  have j := u.property.2.2
  rw [← e] at j
  contradiction

theorem board_congruence_iff {n : ℕ} (u v : TwoBoards n) :
    BoardCongruent u.val v.val ↔
      marks (readBlocks u.val) = marks (readBlocks v.val) ∨
      marks (readBlocks u.val) = (marks (readBlocks v.val)).reverse := by
  rw [← congruent_iff_marks (board_word_nonempty u) (board_word_nonempty v),
    ← boardCongruent_raster, raster_read _ u.property.2.1, raster_read _ v.property.2.1]

def boardSetoid (n : ℕ) : Setoid (TwoBoards n) where
  r u v := BoardCongruent u.val v.val
  iseqv := {
    refl := fun _ => Or.inl rfl
    symm := by
      intro u v h
      rcases (board_congruence_iff u v).mp h with h | h <;>
        apply (board_congruence_iff v u).mpr <;> simp [h]
    trans := by
      intro u v w h j
      rcases (board_congruence_iff u v).mp h with h | h <;>
        rcases (board_congruence_iff v w).mp j with j | j <;>
        apply (board_congruence_iff u w).mpr <;> simp [h, j]
  }

abbrev BoardClasses (n : ℕ) := Quotient (boardSetoid n)

def wordBoardEquiv (n : ℕ) : TwoWords n ≃ TwoBoards (6 * (n + 1)) where
  toFun w := ⟨raster w.val, by simp [w.property.1, w.property.2]⟩
  invFun u := ⟨readBlocks u.val, by
    have e := raster_read _ u.property.2.1
    have len := congrArg List.length e
    have cnt := congrArg junctions e
    simp [u.property.1] at len
    simpa [u.property.2.2, len] using cnt⟩
  left_inv w := Subtype.ext (read_raster w.val)
  right_inv u := Subtype.ext (raster_read _ u.property.2.1)

def boardClassEquiv (n : ℕ) : Classes n ≃ BoardClasses (6 * (n + 1)) :=
  Quotient.congr (wordBoardEquiv n) (fun u v =>
    (wordSetoid_iff n u v).trans (boardCongruent_raster u.val v.val).symm)

noncomputable def boardCount (n : ℕ) := Nat.card (BoardClasses n)

theorem boardCount_blocks (n : ℕ) :
    boardCount (6 * (n + 1)) = (n / 2) * ((n + 1) / 2) := by
  rw [boardCount, Nat.card_congr (boardClassEquiv n).symm, Nat.card_eq_fintype_card, class_count]

theorem boardCount_impossible {n : ℕ} (h : n = 0 ∨ n % 6 ≠ 0) : boardCount n = 0 := by
  have : IsEmpty (TwoBoards n) := ⟨fun u => by
    have he := congrArg List.length (raster_read _ u.property.2.1)
    simp only [length_raster, u.property.1] at he
    have hp : 0 < (readBlocks u.val).length := List.length_pos_iff.mpr (board_word_nonempty u)
    omega⟩
  exact Nat.card_of_isEmpty

#print axioms raster_read
#print axioms boardCount_blocks

end MathResearch.Mathar28
