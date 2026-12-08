import Mathlib

open scoped BigOperators

/-- Strong pseudoperfection in McCormack and Zelinsky, Sections 2 and 4. -/
def q41StronglyPseudoperfect (n : ℕ) : Prop :=
  0 < n ∧
    (∃ S₀ : Finset ℕ, S₀ ⊆ n.properDivisors ∧ ∑ d ∈ S₀, d = n) ∧
    ∃ S₁ : Finset ℕ, S₁ ⊆ n.divisors ∧
      (∀ d ∈ n.divisors, d ∈ S₁ ↔ n / d ∈ S₁) ∧
      ∑ d ∈ S₁, d = 2 * n

/-- Question 41 of arXiv:2312.11661v4. -/
def wishpool_target_prop : Prop :=
  {n : ℕ | IsSquare n ∧ q41StronglyPseudoperfect n}.Infinite
