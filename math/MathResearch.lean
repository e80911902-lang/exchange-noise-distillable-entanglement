module

public import MathResearch.Mathar28
public import MathResearch.MatharTable55
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace MathResearch

/-- 前 `n` 个正奇数之和是 `n` 的平方。 -/
public theorem sum_first_odds (n : ℕ) :
    (∑ k ∈ Finset.range n, (2 * k + 1)) = n ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      ring

end MathResearch
