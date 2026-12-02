module

public import MathResearch.LonelyRunner.Data
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Zhang's Question 8.1 with the speed 2 deleted, for n ≥ 5. -/

@[expose] public section

namespace MathResearch.LonelyRunner

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked {n : ℕ} (hl : 5 ≤ n) (hh : n ≤ 30) : blockValid n (rows n) = true := by
  interval_cases n <;> decide

theorem scaled_classification {n r u v : ℕ} (hn : 5 ≤ n) (hr : 0 < r) (hrn : r < n)
    (hr₂ : r ≠ 2) (hu : n ≤ u) (hv : u < v) (he : except n r u v = false) :
    HasStrict n r u v := by
  by_cases h : 28*(n-1) < u*(n-3)
  · exact large_speeds hn hu hv h
  have hm : u ≤ maxFirst n :=
    (Nat.le_div_iff_mul_le (by omega : 0 < n-3)).mpr (by omega)
  have hh : n ≤ 30 := by
    by_contra! hh
    have ma := Nat.mul_le_mul hu (show 28 ≤ n-3 by omega)
    have extra : 28*(n-1) < n*28 := by omega
    omega
  let k := u-n
  have hk : k < maxFirst n+1-n := by dsimp [k]; omega
  have e : n+k = u := by dsimp [k]; omega
  have cert := List.all_eq_true.mp (checked hn hh) k (List.mem_range.mpr hk)
  rw [e] at cert
  exact row_sound hn hr hrn hr₂ hu hv he cert

/-- Distances are expressed against every integer, in the original unit-circle time. -/
theorem strict_witness {n r u v : ℕ} (hn : 5 ≤ n) (hr : 0 < r) (hrn : r < n)
    (hr₂ : r ≠ 2) (hu : n ≤ u) (hv : u < v)
    (he : ¬(n = 8 ∧ r = 3 ∧ u = 11 ∧ v = 13)) :
    ∃ t : ℝ, ∀ w, speeds n r u v w → ∀ z : ℤ, 1/(n : ℝ) < |(w:ℝ)*t-z| := by
  obtain ⟨x, hx⟩ := scaled_classification hn hr hrn hr₂ hu hv (decide_eq_false he)
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  refine ⟨x/n, fun w hw z => ?_⟩
  obtain ⟨j, hj₁, hj₂⟩ := hx w hw
  rw [show (w:ℝ)*(x/n)-z = (w*x-n*z)/n by field_simp,
    abs_div, abs_of_pos hn', div_lt_div_iff_of_pos_right hn']
  by_cases h : z ≤ j
  · have hz : (z:ℝ) ≤ j := by exact_mod_cast h
    have hm := mul_le_mul_of_nonneg_left hz hn'.le
    exact lt_of_lt_of_le (by linarith : 1 < (w:ℝ)*x-n*z) (le_abs_self _)
  · have hz : (j:ℝ)+1 ≤ z := by exact_mod_cast (show j+1 ≤ z by omega)
    have hm := mul_le_mul_of_nonneg_left hz hn'.le
    exact lt_of_lt_of_le (by linarith : 1 < -((w:ℝ)*x-n*z)) (neg_le_abs _)

private theorem exceptional_unit {y : ℝ} (left : 0 ≤ y) (upper : y ≤ 1) :
    ∃ w : ℕ, speeds 8 3 11 13 w ∧ ∃ k : ℤ, |(w:ℝ)*y-k| ≤ 1/8 := by
  rcases le_or_gt y (1/8) with right | left
  · exact ⟨1, by norm_num [speeds], 0, abs_le.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩⟩
  rcases le_or_gt y (9/56) with right | left
  · exact ⟨7, by norm_num [speeds], 1, abs_le.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩⟩
  rcases le_or_gt y (3/16) with right | left
  · exact ⟨6, by norm_num [speeds], 1, abs_le.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩⟩
  rcases le_or_gt y (9/40) with right | left
  · exact ⟨5, by norm_num [speeds], 1, abs_le.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩⟩
  rcases le_or_gt y (9/32) with right | left
  · exact ⟨4, by norm_num [speeds], 1, abs_le.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩⟩
  rcases le_or_gt y (17/56) with right | left
  · exact ⟨7, by norm_num [speeds], 2, abs_le.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩⟩
  rcases le_or_gt y (33/104) with right | left
  · exact ⟨13, by norm_num [speeds], 4, abs_le.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩⟩
  rcases le_or_gt y (17/48) with right | left
  · exact ⟨6, by norm_num [speeds], 2, abs_le.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩⟩
  rcases le_or_gt y (3/8) with right | left
  · exact ⟨11, by norm_num [speeds], 4, abs_le.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩⟩
  rcases le_or_gt y (17/40) with right | left
  · exact ⟨5, by norm_num [speeds], 2, abs_le.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩⟩
  rcases le_or_gt y (25/56) with right | left
  · exact ⟨7, by norm_num [speeds], 3, abs_le.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩⟩
  rcases le_or_gt y (41/88) with right | left
  · exact ⟨11, by norm_num [speeds], 5, abs_le.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩⟩
  rcases le_or_gt y (49/104) with right | left
  · exact ⟨13, by norm_num [speeds], 6, abs_le.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩⟩
  rcases le_or_gt y (17/32) with right | left
  · exact ⟨4, by norm_num [speeds], 2, abs_le.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩⟩
  rcases le_or_gt y (57/104) with right | left
  · exact ⟨13, by norm_num [speeds], 7, abs_le.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩⟩
  rcases le_or_gt y (49/88) with right | left
  · exact ⟨11, by norm_num [speeds], 6, abs_le.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩⟩
  rcases le_or_gt y (33/56) with right | left
  · exact ⟨7, by norm_num [speeds], 4, abs_le.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩⟩
  rcases le_or_gt y (5/8) with right | left
  · exact ⟨5, by norm_num [speeds], 3, abs_le.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩⟩
  rcases le_or_gt y (57/88) with right | left
  · exact ⟨11, by norm_num [speeds], 7, abs_le.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩⟩
  rcases le_or_gt y (11/16) with right | left
  · exact ⟨6, by norm_num [speeds], 4, abs_le.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩⟩
  rcases le_or_gt y (73/104) with right | left
  · exact ⟨13, by norm_num [speeds], 9, abs_le.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩⟩
  rcases le_or_gt y (41/56) with right | left
  · exact ⟨7, by norm_num [speeds], 5, abs_le.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩⟩
  rcases le_or_gt y (25/32) with right | left
  · exact ⟨4, by norm_num [speeds], 3, abs_le.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩⟩
  rcases le_or_gt y (33/40) with right | left
  · exact ⟨5, by norm_num [speeds], 4, abs_le.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩⟩
  rcases le_or_gt y (41/48) with right | left
  · exact ⟨6, by norm_num [speeds], 5, abs_le.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩⟩
  rcases le_or_gt y (7/8) with right | left
  · exact ⟨7, by norm_num [speeds], 6, abs_le.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩⟩
  exact ⟨1, by norm_num [speeds], 1, abs_le.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩⟩

/-- No time gives a strict improvement for the exceptional speeds. -/
theorem exceptional_upper (t : ℝ) :
    ∃ w : ℕ, speeds 8 3 11 13 w ∧ ∃ z : ℤ, |(w:ℝ)*t-z| ≤ 1/8 := by
  obtain ⟨w, hw, k, hk⟩ := exceptional_unit (y := t-⌊t⌋)
    (by linarith [Int.floor_le t]) (by linarith [Int.lt_floor_add_one t])
  refine ⟨w, hw, (w:ℤ)*⌊t⌋+k, ?_⟩
  push_cast
  convert hk using 2
  ring

/-- The rational time 1/8 attains the bound for the exceptional speeds. -/
theorem exceptional_lower (w : ℕ) (hw : speeds 8 3 11 13 w) (z : ℤ) :
    (1:ℝ)/8 ≤ |(w:ℝ)*(1/8)-z| := by
  have lower (k : ℤ) (a : (k:ℝ)+1/8 ≤ (w:ℝ)*(1/8))
      (b : (w:ℝ)*(1/8) ≤ (k:ℝ)+1-1/8) : (1:ℝ)/8 ≤ |(w:ℝ)*(1/8)-z| := by
    by_cases h : z ≤ k
    · have hz : (z:ℝ) ≤ k := by exact_mod_cast h
      exact le_trans (by linarith : (1:ℝ)/8 ≤ w*(1/8)-z) (le_abs_self _)
    · have hz : (k:ℝ)+1 ≤ z := by exact_mod_cast (show k+1 ≤ z by omega)
      exact le_trans (by linarith : (1:ℝ)/8 ≤ -(w*(1/8)-z)) (neg_le_abs _)
  rcases hw with ⟨ha,hb,_,_⟩ | rfl | rfl
  · have ha' : (1:ℝ) ≤ w := by exact_mod_cast ha
    have hb' : (w:ℝ) ≤ 7 := by exact_mod_cast (show w ≤ 7 by omega)
    apply lower 0 <;> push_cast <;> linarith
  · apply lower 1 <;> norm_num
  · apply lower 1 <;> norm_num

/-- An upper bound of 1/n on maximum loneliness characterizes the single exception. -/
theorem classification {n r u v : ℕ} (hn : 5 ≤ n) (hr : 0 < r) (hrn : r < n)
    (hr₂ : r ≠ 2) (hu : n ≤ u) (hv : u < v) :
    (∀ t : ℝ, ∃ w : ℕ, speeds n r u v w ∧ ∃ z : ℤ, |(w:ℝ)*t-z| ≤ 1/(n:ℝ)) ↔
      n = 8 ∧ r = 3 ∧ u = 11 ∧ v = 13 := by
  constructor
  · intro bound
    by_contra h
    obtain ⟨t, ht⟩ := strict_witness hn hr hrn hr₂ hu hv h
    obtain ⟨w, hw, z, hz⟩ := bound t
    exact (not_lt_of_ge hz) (ht w hw z)
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    exact exceptional_upper

/-- Distance to the nearer of the two integers on either side of a point. -/
noncomputable def integerDistance (x : ℝ) : ℝ :=
  min (x-⌊x⌋) ((⌊x⌋:ℝ)+1-x)

theorem integerDistance_spec (x : ℝ) :
    (∃ k : ℤ, |x-k| = integerDistance x) ∧ ∀ k : ℤ, integerDistance x ≤ |x-k| := by
  have lo := Int.floor_le x
  have hi := Int.lt_floor_add_one x
  constructor
  · by_cases h : x-⌊x⌋ ≤ (⌊x⌋:ℝ)+1-x
    · exact ⟨⌊x⌋, by rw [integerDistance, min_eq_left h, abs_of_nonneg (by linarith)]⟩
    · refine ⟨⌊x⌋+1, ?_⟩
      push_cast
      rw [integerDistance, min_eq_right (le_of_not_ge h), abs_of_nonpos (by linarith)]
      ring
  · intro k
    by_cases h : k ≤ ⌊x⌋
    · have hk : (k:ℝ) ≤ ⌊x⌋ := by exact_mod_cast h
      exact le_trans (min_le_left _ _) (le_trans (by linarith) (le_abs_self (x-k)))
    · have hk : (⌊x⌋:ℝ)+1 ≤ k := by exact_mod_cast (show ⌊x⌋+1 ≤ k by omega)
      exact le_trans (min_le_right _ _) (le_trans (by linarith) (neg_le_abs (x-k)))

private theorem integerDistance_le_half (x : ℝ) : integerDistance x ≤ 1/2 := by
  unfold integerDistance
  linarith [min_le_left (x-⌊x⌋) ((⌊x⌋:ℝ)+1-x), min_le_right (x-⌊x⌋) ((⌊x⌋:ℝ)+1-x)]

def roster (n r u v : ℕ) : List ℕ :=
  ((List.range n).filter fun w => decide (0 < w ∧ w ≠ 2 ∧ w ≠ r)) ++ [u,v]

private theorem mem_roster {n r u v w : ℕ} :
    w ∈ roster n r u v ↔ speeds n r u v w := by
  simp [roster, speeds]
  tauto

/-- Minimum over the moving speeds. The empty roster has the circle diameter. -/
noncomputable def separation (ws : List ℕ) (t : ℝ) : ℝ :=
  ws.foldr (fun w y => min (integerDistance (w*t)) y) (1/2)

private theorem separation_le_half (ws : List ℕ) (t : ℝ) : separation ws t ≤ 1/2 := by
  induction ws with
  | nil => exact le_rfl
  | cons w ws ih => exact le_trans (min_le_right _ _) ih

private theorem separation_le_entry {ws : List ℕ} {w : ℕ} (t : ℝ) (h : w ∈ ws) :
    separation ws t ≤ integerDistance (w*t) := by
  induction ws with
  | nil => simp at h
  | cons a ws ih =>
    rcases List.mem_cons.mp h with rfl | hm
    · exact min_le_left _ _
    · exact le_trans (min_le_right _ _) (ih hm)

/-- On a nonempty list the minimum is realized by one of its speeds. -/
theorem separation_attained (ws : List ℕ) (t : ℝ) (hne : ws ≠ []) :
    ∃ w ∈ ws, separation ws t = integerDistance (w*t) := by
  induction ws with
  | nil => exact False.elim (hne rfl)
  | cons w ws ih =>
    change ∃ a ∈ w :: ws, min (integerDistance (w*t)) (separation ws t) = _
    by_cases h : integerDistance (w*t) ≤ separation ws t
    · exact ⟨w, List.mem_cons_self, min_eq_left h⟩
    · have ht : ws ≠ [] := by
        rintro rfl
        exact h (integerDistance_le_half _)
      obtain ⟨a, ha, he⟩ := ih ht
      exact ⟨a, List.mem_cons_of_mem _ ha, (min_eq_right (le_of_not_ge h)).trans he⟩

private theorem lift_lower {ws : List ℕ} {t d : ℝ} (hd : d ≤ 1/2)
    (h : ∀ w ∈ ws, d ≤ integerDistance (w*t)) : d ≤ separation ws t := by
  induction ws with
  | nil => exact hd
  | cons w ws ih =>
    exact le_min (h w (by simp)) (ih fun a ha => h a (List.mem_cons_of_mem _ ha))

private theorem lift_strict {ws : List ℕ} {t d : ℝ} (hd : d < 1/2)
    (h : ∀ w ∈ ws, d < integerDistance (w*t)) : d < separation ws t := by
  induction ws with
  | nil => exact hd
  | cons w ws ih =>
    exact lt_min (h w (by simp)) (ih fun a ha => h a (List.mem_cons_of_mem _ ha))

/-- The supremum over real times of the minimum circle distance. -/
noncomputable def maximumLoneliness (n r u v : ℕ) : ℝ :=
  sSup (Set.range (separation (roster n r u v)))

private theorem le_maximum {n r u v : ℕ} (t : ℝ) :
    separation (roster n r u v) t ≤ maximumLoneliness n r u v :=
  le_csSup ⟨1/2, fun _ ⟨s, hs⟩ => hs ▸ separation_le_half _ s⟩ ⟨t,rfl⟩

theorem strict_value {n r u v : ℕ} (hn : 5 ≤ n) (hr : 0 < r) (hrn : r < n)
    (hr₂ : r ≠ 2) (hu : n ≤ u) (hv : u < v)
    (he : ¬(n = 8 ∧ r = 3 ∧ u = 11 ∧ v = 13)) :
    1/(n:ℝ) < maximumLoneliness n r u v := by
  obtain ⟨t, ht⟩ := strict_witness hn hr hrn hr₂ hu hv he
  have hn' : (5:ℝ) ≤ n := by exact_mod_cast hn
  apply lt_of_lt_of_le (b := separation (roster n r u v) t) _ (le_maximum t)
  apply lift_strict ((div_lt_iff₀ (by linarith : (0:ℝ) < n)).mpr (by linarith))
  intro w hw
  obtain ⟨k, hk⟩ := (integerDistance_spec (w*t)).1
  rw [← hk]
  exact ht w (mem_roster.mp hw) k

theorem exceptional_value : maximumLoneliness 8 3 11 13 = 1/8 := by
  apply le_antisymm
  · apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨t, rfl⟩
    obtain ⟨w, hw, k, hk⟩ := exceptional_upper t
    exact (separation_le_entry t (mem_roster.mpr hw)).trans (((integerDistance_spec _).2 k).trans hk)
  · apply le_trans (b := separation (roster 8 3 11 13) (1/8)) _ (le_maximum _)
    apply lift_lower (by norm_num)
    intro w hw
    obtain ⟨k, hk⟩ := (integerDistance_spec ((w:ℝ)*(1/8))).1
    rw [← hk]
    exact exceptional_lower w (mem_roster.mp hw) k

theorem tight_iff {n r u v : ℕ} (hn : 5 ≤ n) (hr : 0 < r) (hrn : r < n)
    (hr₂ : r ≠ 2) (hu : n ≤ u) (hv : u < v) :
    maximumLoneliness n r u v = 1/(n:ℝ) ↔ n = 8 ∧ r = 3 ∧ u = 11 ∧ v = 13 := by
  constructor
  · intro h
    by_contra he
    exact (ne_of_gt (strict_value hn hr hrn hr₂ hu hv he)) h
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    exact exceptional_value

#print axioms two_speeds
#print axioms half_period
#print axioms row_sound
#print axioms strict_witness
#print axioms exceptional_upper
#print axioms exceptional_lower
#print axioms classification
#print axioms integerDistance_spec
#print axioms separation_attained
#print axioms strict_value
#print axioms exceptional_value
#print axioms tight_iff

end MathResearch.LonelyRunner
