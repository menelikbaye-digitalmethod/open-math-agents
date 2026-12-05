import Mathlib

/-!
# Analog of Cramer's conjecture for primes in a residue class

Source: https://math.stackexchange.com/questions/2269073

Formalisation notes.
The question states the naive generalization of Cramer's conjecture to primes
in a residue class (PrimePuzzles Conjecture 77, A. Kourbatov): for coprime
integers 1 <= r < q, and primes p < p' with p and p' both congruent to r mod q
and no prime congruent to r mod q strictly between them,
p' - p < phi(q) (ln p')^2, where phi is Euler's totient function and ln is the
natural logarithm. Question 1 asks for a counterexample to this inequality; we
formalise the conjecture itself as the universal claim below (so a disproof
answers Question 1). Questions 2, 3 and 4, which ask for counterexamples with
extra properties, are left out.
-/

namespace OMA.S_mse_2269073

theorem main : ∀ q r p p' : ℕ, 1 ≤ r → r < q → Nat.Coprime q r →
    p.Prime → p'.Prime → p < p' → p % q = r → p' % q = r →
    (∀ x : ℕ, p < x → x < p' → x % q = r → ¬ x.Prime) →
    ((p' : ℝ) - p) < (Nat.totient q : ℝ) * (Real.log p') ^ 2 := by
  sorry

end OMA.S_mse_2269073
