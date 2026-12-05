import FormalConjectures.ErdosProblems.«414»

namespace OMA.R_Erdos414_erdos_414_R2

/-- Orbit coalescence under `h n = n + τ(n)` is an equivalence relation; by strong-induction
descent and the prime-factorization divisor formula `τ(x) = ∏_{p ∣ x} (v_p(x) + 1)`, pairwise
coalescence of all `m, n > 0` reduces to showing that every `n ≥ 2` coalesces with at least one
strictly smaller positive integer `1 ≤ m < n`. -/
def H1 : Prop :=
  (∀ n : ℕ, 2 ≤ n → ∃ m : ℕ, 1 ≤ m ∧ m < n ∧ ∃ i j : ℕ,
      (fun x : ℕ => x + ∏ p ∈ x.primeFactors, (x.factorization p + 1))^[i] n =
      (fun x : ℕ => x + ∏ p ∈ x.primeFactors, (x.factorization p + 1))^[j] m) →
  ∀ᵉ (m > 0) (n > 0), ∃ i j, Erdos414.h^[i] m = Erdos414.h^[j] n

/-- Every integer `n ≥ 2` coalesces under iterates of `x ↦ x + ∏_{p ∈ x.primeFactors} (v_p(x) + 1)`
with some strictly smaller positive integer `1 ≤ m < n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∃ m : ℕ, 1 ≤ m ∧ m < n ∧ ∃ i j : ℕ,
    (fun x : ℕ => x + ∏ p ∈ x.primeFactors, (x.factorization p + 1))^[i] n =
    (fun x : ℕ => x + ∏ p ∈ x.primeFactors, (x.factorization p + 1))^[j] m

theorem main : H1 → H2 → type_of% @Erdos414.erdos_414 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos414_erdos_414_R2
