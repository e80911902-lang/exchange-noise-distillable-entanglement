module

public import MathResearch.Mathar28.Columns
public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.Ring

/-! Mathar, arXiv:1311.6135v1, Conjecture 28, equation (54). -/

@[expose] public section

namespace MathResearch.Mathar28

theorem quarter_square (s : ℕ) :
    boardCount (6 * (s + 1)) = s ^ 2 / 4 := by
  rw [boardCount_blocks]
  let k := s / 2
  have h : s = 2 * k ∨ s = 2 * k + 1 := by dsimp [k]; omega
  rcases h with h | h
  · have e : s ^ 2 = (k * k) * 4 := by rw [h]; ring
    have h₁ : s / 2 = k := by omega
    have h₂ : (s + 1) / 2 = k := by omega
    simp [e, h₁, h₂]
  · have e : s ^ 2 = 1 + (k * (k + 1)) * 4 := by rw [h]; ring
    have h₁ : s / 2 = k := by omega
    have h₂ : (s + 1) / 2 = k + 1 := by omega
    rw [e, h₁, h₂]
    omega

private def blockTerm (m : ℕ) : ℤ := ((m - 1) / 2 : ℕ) * (m / 2 : ℕ)

private def term (n : ℕ) : ℤ := if n % 6 = 0 then blockTerm (n / 6) else 0

private theorem coeff_count (n : ℕ) : (boardCount n : ℤ) = term n := by
  by_cases h : n % 6 = 0
  · cases hq : n / 6 with
    | zero =>
      have hn : n = 0 := by omega
      rw [boardCount_impossible (Or.inl hn), hn]
      rfl
    | succ k =>
      have hn : n = 6 * (k + 1) := by omega
      rw [term, ite_eq_left h, hq, hn, boardCount_blocks]
      simp [blockTerm]
  · rw [boardCount_impossible (Or.inr h), term, ite_eq_right h]
    rfl

private theorem block_rec (k : ℕ) :
    blockTerm (k + 4) - (blockTerm (k + 3) + blockTerm (k + 3)) +
      (blockTerm (k + 1) + blockTerm (k + 1)) - blockTerm k = 0 := by
  cases k with
  | zero => decide
  | succ k =>
    dsimp [blockTerm]
    have h₂ : (k + 2) / 2 = k / 2 + 1 := by omega
    have h₃ : (k + 3) / 2 = (k + 1) / 2 + 1 := by omega
    have h₄ : (k + 4) / 2 = k / 2 + 2 := by omega
    have h₅ : (k + 5) / 2 = (k + 1) / 2 + 2 := by omega
    change (↑((k + 4) / 2) * ↑((k + 5) / 2) : ℤ) -
      (↑((k + 3) / 2) * ↑((k + 4) / 2) + ↑((k + 3) / 2) * ↑((k + 4) / 2)) +
      (↑((k + 1) / 2) * ↑((k + 2) / 2) + ↑((k + 1) / 2) * ↑((k + 2) / 2)) -
      ↑(k / 2) * ↑((k + 1) / 2) = 0
    rw [h₂, h₃, h₄, h₅]
    push_cast
    ring

private theorem tail_rec (n : ℕ) :
    term (n + 24) - (term (n + 18) + term (n + 18)) +
      (term (n + 6) + term (n + 6)) - term n = 0 := by
  simp only [term, show (n + 24) % 6 = n % 6 by omega,
    show (n + 18) % 6 = n % 6 by omega, show (n + 6) % 6 = n % 6 by omega,
    show (n + 24) / 6 = n / 6 + 4 by omega, show (n + 18) / 6 = n / 6 + 3 by omega,
    show (n + 6) / 6 = n / 6 + 1 by omega]
  by_cases h : n % 6 = 0 <;> simp [h, block_rec]

private def shift (d n : ℕ) : ℤ := if d ≤ n then term (n - d) else 0

private theorem denominator_coeff (n : ℕ) :
    term n - (shift 6 n + shift 6 n) + (shift 18 n + shift 18 n) - shift 24 n =
      if n = 18 then 1 else 0 := by
  by_cases h : n < 24
  · have initial : ∀ i : Fin 24,
        term i - (shift 6 i + shift 6 i) + (shift 18 i + shift 18 i) - shift 24 i =
          if i.val = 18 then 1 else 0 := by decide
    exact initial ⟨n, h⟩
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 24 := ⟨n - 24, by omega⟩
    simpa [shift, show 6 ≤ k + 24 by omega, show 18 ≤ k + 24 by omega,
      show k + 24 ≠ 18 by omega] using tail_rec k

/-- Ordinary generating series by actual board length, including the empty board. -/
noncomputable def tilingSeries : PowerSeries ℤ := PowerSeries.mk (fun n => (boardCount n : ℤ))

/-- Equation (54), with the denominator (whose constant coefficient is one) cleared. -/
theorem conjecture28 :
    tilingSeries * (1 + PowerSeries.X ^ 6) * (1 - PowerSeries.X ^ 6) ^ 3 =
      PowerSeries.X ^ 18 := by
  let z : PowerSeries ℤ := PowerSeries.X
  have expand_den : tilingSeries * (1 + z ^ 6) * (1 - z ^ 6) ^ 3 =
      tilingSeries - (tilingSeries * z ^ 6 + tilingSeries * z ^ 6) +
        (tilingSeries * z ^ 18 + tilingSeries * z ^ 18) - tilingSeries * z ^ 24 := by ring
  rw [expand_den]
  apply PowerSeries.ext
  intro n
  simpa only [z, map_add, map_sub, PowerSeries.coeff_mul_X_pow', tilingSeries,
    PowerSeries.coeff_mk, coeff_count, PowerSeries.coeff_X_pow, shift] using denominator_coeff n

#print axioms quarter_square
#print axioms conjecture28

end MathResearch.Mathar28
