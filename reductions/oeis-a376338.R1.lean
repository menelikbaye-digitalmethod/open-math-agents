import OMAStatements.S_oeis_a376338

/-!
# Reduction of A376338 (the listed numbers are terms)

`49` is a term: `φ(49)/2 - 1 = 20 = φ(50)`. If `p` is an odd prime and `q = 4p - 1` is prime,
then `φ(q)/2 - 1 = 2p - 2` and `φ(q + 1) = φ(4) φ(p) = 2(p - 1)`, so `q` is a term. So the
inclusion `⊇` holds. What is left is `⊆`, split into prime terms (they have the form `4p - 1`)
and composite terms (only `49`).
-/

namespace OMA.R_oeis_a376338_R1

open OMA.S_oeis_a376338

/-- Prime terms are `4p - 1` with `p` an odd prime. -/
def H1 : Prop := ∀ k : ℕ, k.Prime → IsTerm k → ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ k = 4 * p - 1

/-- The only non-prime term is `49`. -/
def H2 : Prop := ∀ k : ℕ, ¬ k.Prime → IsTerm k → k = 49

theorem term_49 : IsTerm 49 := by
  refine ⟨by norm_num, ?_⟩
  have h1 : Nat.totient 49 = 42 := by decide
  have h2 : Nat.totient (49 + 1) = 20 := by decide
  rw [h1, h2]
  norm_num

theorem term_prime (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hq : (4 * p - 1).Prime) :
    IsTerm (4 * p - 1) := by
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  refine ⟨by omega, ?_⟩
  have hc : Nat.Coprime 4 p := by
    have h : Nat.Coprime p 2 := (Nat.coprime_primes hp Nat.prime_two).mpr hp2
    exact (h.pow_right 2).symm
  have h1 : Nat.totient (4 * p - 1) = 4 * p - 2 := by
    rw [Nat.totient_prime hq]; omega
  have h2 : Nat.totient (4 * p - 1 + 1) = 2 * (p - 1) := by
    rw [show 4 * p - 1 + 1 = 4 * p by omega, Nat.totient_mul hc, Nat.totient_prime hp]
    rw [show Nat.totient 4 = 2 by decide]
  rw [h1, h2]
  obtain ⟨s, rfl⟩ : ∃ s, p = s + 1 := ⟨p - 1, by omega⟩
  rw [show 4 * (s + 1) - 2 = 4 * s + 2 by omega, show s + 1 - 1 = s by omega]
  push_cast
  ring

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a376338.main := by
  intro h1 h2
  ext k
  simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff]
  constructor
  · intro hk
    by_cases hp : k.Prime
    · exact Or.inr ⟨hp, h1 k hp hk⟩
    · exact Or.inl (h2 k hp hk)
  · rintro (rfl | ⟨hq, p, hp, hp2, rfl⟩)
    · exact term_49
    · exact term_prime p hp hp2 hq

end OMA.R_oeis_a376338_R1
