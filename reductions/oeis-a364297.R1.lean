import OMAStatements.S_oeis_a364297
import Mathlib

namespace OMA.R_oeis_a364297_R1
open OMA.S_oeis_a364297

/-- The remaining odd inputs, excluding primes and nontrivial powers of odd primes. -/
def H1 : Prop := ∀ k : ℕ, Odd k → ¬ k.Prime →
  (¬ ∃ p e : ℕ, p.Prime ∧ Odd p ∧ 2 ≤ e ∧ k = p^e) → a k ≠ b k

/-- The conjectured classification on primes and on composite odd prime powers. -/
def H2 : Prop := (∀ p : ℕ, p.Prime → (a p = b p ↔ ∃ m : ℕ, p = 2^m-1)) ∧
  (∀ p e : ℕ, p.Prime → Odd p → 2 ≤ e → a (p^e) ≠ b (p^e))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a364297.main := by
  intro residual primePowers k hk
  by_cases prime : k.Prime
  · simpa [prime] using primePowers.1 k prime
  · have ne : a k ≠ b k := by
      by_cases power : ∃ p e : ℕ, p.Prime ∧ Odd p ∧ 2 ≤ e ∧ k = p^e
      · obtain ⟨p,e,hp,ho,he,rfl⟩ := power
        exact primePowers.2 p e hp ho he
      · exact residual k hk prime power
    simp [ne,prime]

end OMA.R_oeis_a364297_R1
