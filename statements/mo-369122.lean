import Mathlib

/-!
# Polynomials that arise from sums of first `n` `k`-th powers

Source: https://mathoverflow.net/questions/369122
Credit: @marcusbuffett

Question (MathOverflow 369122, 2020). Let `P_k(n) = ∑_{m=1}^{n} m^k`, which is a polynomial in
`n`. Then `P_3 = P_1^2` is a perfect power. The asker notes that this is the only time `P_k` is a
perfect power: if `P_k = Q^s` with `s ≥ 2` and `k ≥ 4`, then `1 + 2^k = P_k(2) = Q(2)^s`, which
contradicts Catalan's conjecture (Mihăilescu's theorem). The asker asks for a simpler proof of
this fact. (The question then asks two further density questions, about how often
`P_k(x) / (x(x+1))` is reducible over `ℚ` and how often `P_k` is square-free; those are not
formalized here.)

Conventions:
* `IsPowerSum k P` says that the polynomial `P ∈ ℚ[X]` satisfies `P(n) = ∑_{m=1}^{n} m^k` for
  every natural number `n`; such a polynomial exists and is unique, and it is `P_k`.
* "Perfect power" means `P_k = Q^s` for a polynomial `Q ∈ ℚ[X]` and an integer `s ≥ 2`.
* `main` asserts that `P_k` exists for every `k`, that `P_3` is the square of a polynomial, and
  that `P_k = Q^s` with `s ≥ 2` forces `k = 3`.
-/

namespace OMA.S_mo_369122

/-- `P` is the power-sum polynomial `P_k`: `P(n) = 1^k + 2^k + ... + n^k` for every `n`. -/
def IsPowerSum (k : ℕ) (P : Polynomial ℚ) : Prop :=
  ∀ n : ℕ, P.eval (n : ℚ) = ∑ m ∈ Finset.Icc 1 n, (m : ℚ) ^ k

/-- `P_k` exists for every `k`, `P_3` is a square, and `P_3` is the only perfect power among
the `P_k`. -/
theorem main :
    (∀ k : ℕ, ∃ P : Polynomial ℚ, IsPowerSum k P) ∧
    (∀ P : Polynomial ℚ, IsPowerSum 3 P → ∃ Q : Polynomial ℚ, P = Q ^ 2) ∧
    ∀ k s : ℕ, 2 ≤ s → ∀ P Q : Polynomial ℚ, IsPowerSum k P → P = Q ^ s → k = 3 := by
  sorry

end OMA.S_mo_369122
