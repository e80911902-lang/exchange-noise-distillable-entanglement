module

public import MathResearch.LonelyRunner.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

@[expose] public section

namespace MathResearch.LonelyRunner

/-- The open interval (a/d,b/d) in scaled time; skip = 0 permits any deletion. -/
structure Band where
  skip : ℕ
  a : ℕ
  b : ℕ
  d : ℕ
  deriving Inhabited

structure Row where
  cut : ℕ
  bands : List Band
  deriving Inhabited

def Band.inside (I : Band) (n w : ℕ) : Bool :=
  let j := w*I.a / (n*I.d)
  decide (I.d*(n*j+1) ≤ w*I.a ∧ w*I.b + I.d ≤ I.d*(n*(j+1)))

def Band.supported (I : Band) (n u : ℕ) : Bool :=
  decide (0 < I.d ∧ I.a < I.b) && I.inside n u &&
    (List.range n).all fun w =>
      decide (w = 0 ∨ w = 2 ∨ w = I.skip) || I.inside n w

def Band.hit (I : Band) (n v : ℕ) : Bool :=
  let j := (v*I.a + I.d) / (n*I.d)
  decide (I.d*(n*j + 1) < v*I.b)

def Band.allows (I : Band) (r : ℕ) : Bool := decide (I.skip = 0 ∨ I.skip = r)

def except (n r u v : ℕ) : Bool := decide (n = 8 ∧ r = 3 ∧ u = 11 ∧ v = 13)

def Row.valid (row : Row) (n u : ℕ) : Bool :=
  row.bands.all (fun I => I.supported n u) &&
  (List.range n).all fun r => decide (r = 0 ∨ r = 2) ||
    (row.bands.any (fun I => I.allows r && decide (2*I.d + row.cut*I.a < row.cut*I.b)) &&
     (List.range (row.cut - (u+1))).all fun k =>
       let v := u+1+k
       except n r u v || row.bands.any (fun I => I.allows r && I.hit n v))

def maxFirst (n : ℕ) : ℕ := 28*(n-1)/(n-3)

def blockValid (n : ℕ) (rows : List Row) : Bool :=
  (List.range (maxFirst n + 1 - n)).all fun k => ((rows.getD k default).valid n (n+k))

private theorem inside_sound {I : Band} {n w : ℕ} (hd : 0 < I.d) (hw : 0 < w)
    (h : I.inside n w = true) {x : ℝ} (ha : (I.a : ℝ)/I.d < x)
    (hb : x < (I.b : ℝ)/I.d) : Clear n 1 (w*x) := by
  let j := w*I.a/(n*I.d)
  have hc : I.d*(n*j+1) ≤ w*I.a ∧ w*I.b + I.d ≤ I.d*(n*(j+1)) := of_decide_eq_true h
  have h₁ : (I.d:ℝ)*(n*(j:ℝ)+1) ≤ w*(I.a:ℝ) := by exact_mod_cast hc.1
  have h₂ : (w:ℝ)*I.b + I.d ≤ I.d*(n*((j:ℝ)+1)) := by exact_mod_cast hc.2
  have hd' : (0:ℝ) < I.d := by exact_mod_cast hd
  have hw' : (0:ℝ) < w := by exact_mod_cast hw
  have l := mul_lt_mul_of_pos_left ((div_lt_iff₀ hd').mp ha) hw'
  have b := mul_lt_mul_of_pos_left ((lt_div_iff₀ hd').mp hb) hw'
  refine ⟨(j:ℤ), ?_⟩
  push_cast
  constructor <;> apply lt_of_mul_lt_mul_right (a := (I.d : ℝ)) <;> nlinarith

private theorem hit_sound {I : Band} {n v : ℕ} (hn : 5 ≤ n) (hv : 0 < v)
    (hd : 0 < I.d) (hab : I.a < I.b) (h : I.hit n v = true) :
    ∃ x : ℝ, (I.a:ℝ)/I.d < x ∧ x < (I.b:ℝ)/I.d ∧ Clear n 1 (v*x) := by
  let j := (v*I.a+I.d)/(n*I.d)
  have h₁ : I.d*(n*j+1) < v*I.b := of_decide_eq_true h
  have hmod := Nat.mod_lt (v*I.a+I.d) (show 0 < n*I.d by positivity)
  have hsum := Nat.mod_add_div (v*I.a+I.d) (n*I.d)
  have h₂ : v*I.a+I.d < (n*I.d)*(j+1) := by
    dsimp [j]; rw [Nat.mul_add, Nat.mul_one]; omega
  have l : (I.d:ℝ)*(n*(j:ℝ)+1) < v*(I.b:ℝ) := by exact_mod_cast h₁
  have b : (v:ℝ)*I.a+I.d < (n:ℝ)*I.d*((j:ℝ)+1) := by exact_mod_cast h₂
  have hd' : (0:ℝ) < I.d := by exact_mod_cast hd
  have hv' : (0:ℝ) < v := by exact_mod_cast hv
  have hn' : (5:ℝ) ≤ n := by exact_mod_cast hn
  have ltAB : (I.a:ℝ) < I.b := by exact_mod_cast hab
  have lo : (n:ℝ)*j+1 < v*((I.b:ℝ)/I.d) := by
    rw [← mul_div_assoc]; apply (lt_div_iff₀ hd').mpr; linarith
  have hi : (v:ℝ)*((I.a:ℝ)/I.d) < n*((j:ℝ)+1) - 1 := by
    rw [← mul_div_assoc]; apply (div_lt_iff₀ hd').mpr; linarith
  have overlap : max ((v:ℝ)*(I.a/I.d : ℝ)) (n*(j:ℝ)+1) <
      min ((v:ℝ)*(I.b/I.d : ℝ)) (n*((j:ℝ)+1)-1) := by
    apply lt_min <;> apply max_lt
    · exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_right ltAB hd') hv'
    · exact lo
    · exact hi
    · nlinarith
  obtain ⟨y, hlow, hupp⟩ := exists_between overlap
  obtain ⟨hy₁, hy₂⟩ := max_lt_iff.mp hlow
  obtain ⟨hy₃, hy₄⟩ := lt_min_iff.mp hupp
  refine ⟨y/v, (lt_div_iff₀ hv').mpr (by linarith), (div_lt_iff₀ hv').mpr (by linarith),
    (j:ℤ), ?_⟩
  rw [mul_div_cancel₀ _ hv'.ne']; push_cast; exact ⟨hy₂, hy₄⟩

theorem row_sound {row : Row} {n r u v : ℕ} (hn : 5 ≤ n) (hr : 0 < r) (hrn : r < n)
    (hr₂ : r ≠ 2) (hnu : n ≤ u) (huv : u < v) (he : except n r u v = false)
    (hrow : row.valid n u = true) : HasStrict n r u v := by
  obtain ⟨hsup, hall⟩ := Bool.and_eq_true_iff.mp hrow
  have hrules := List.all_eq_true.mp hall r (List.mem_range.mpr hrn)
  simp only [decide_eq_false (show ¬(r = 0 ∨ r = 2) by omega), Bool.false_or] at hrules
  obtain ⟨tail, finite⟩ := Bool.and_eq_true_iff.mp hrules
  have hn' : (5:ℝ) ≤ n := by exact_mod_cast hn
  have hv : 0 < v := by omega
  have find : ∃ I ∈ row.bands, I.allows r = true ∧
      (∃ x : ℝ, (I.a:ℝ)/I.d < x ∧ x < (I.b:ℝ)/I.d ∧ Clear n 1 (v*x)) := by
    by_cases ht : row.cut ≤ v
    · obtain ⟨I, hI, h⟩ := List.any_eq_true.mp tail
      obtain ⟨ha, hlong⟩ := Bool.and_eq_true_iff.mp h
      have hnat : 2*I.d + row.cut*I.a < row.cut*I.b := of_decide_eq_true hlong
      have hreal : 2*(I.d:ℝ) + row.cut*(I.a:ℝ) < row.cut*(I.b:ℝ) := by exact_mod_cast hnat
      have sup := List.all_eq_true.mp hsup I hI
      have dims : 0 < I.d ∧ I.a < I.b :=
        of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp sup).1).1
      have hd' : (0:ℝ) < I.d := by exact_mod_cast dims.1
      have hab : (0:ℝ) ≤ (I.b:ℝ)-I.a := sub_nonneg.mpr (by exact_mod_cast dims.2.le)
      have htv : (row.cut:ℝ) ≤ v := by exact_mod_cast ht
      refine ⟨I, hI, ha, time_window (g := 1) (by linarith) (by norm_num) (by linarith)
        (by exact_mod_cast hv) ?_⟩
      rw [← sub_div, ← mul_div_assoc]
      apply (lt_div_iff₀ hd').mpr
      nlinarith [mul_le_mul_of_nonneg_right htv hab]
    · let k := v-(u+1)
      have hk : k < row.cut-(u+1) := by dsimp [k]; omega
      have heq : u+1+k = v := by dsimp [k]; omega
      have found := List.all_eq_true.mp finite k (List.mem_range.mpr hk)
      simp only [heq, he, Bool.false_or] at found
      obtain ⟨I, hI, h⟩ := List.any_eq_true.mp found
      obtain ⟨ha, hit⟩ := Bool.and_eq_true_iff.mp h
      have sup := List.all_eq_true.mp hsup I hI
      have dims : 0 < I.d ∧ I.a < I.b :=
        of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp sup).1).1
      exact ⟨I, hI, ha, hit_sound hn hv dims.1 dims.2 hit⟩
  obtain ⟨I, hI, ha, x, hx₁, hx₂, hxv⟩ := find
  have sup := List.all_eq_true.mp hsup I hI
  obtain ⟨left, base⟩ := Bool.and_eq_true_iff.mp sup
  obtain ⟨dims, iu⟩ := Bool.and_eq_true_iff.mp left
  have hd : 0 < I.d ∧ I.a < I.b := of_decide_eq_true dims
  have skip : I.skip = 0 ∨ I.skip = r := of_decide_eq_true ha
  refine ⟨x, fun w hw => ?_⟩
  rcases hw with ⟨hw, hwn, hw₂, hwr⟩ | rfl | rfl
  · have bw := List.all_eq_true.mp base w (List.mem_range.mpr hwn)
    have hskip : ¬(w = 0 ∨ w = 2 ∨ w = I.skip) := by omega
    simp only [decide_eq_false hskip, Bool.false_or] at bw
    exact inside_sound hd.1 hw bw hx₁ hx₂
  · exact inside_sound hd.1 (by omega) iu hx₁ hx₂
  · exact hxv

end MathResearch.LonelyRunner
