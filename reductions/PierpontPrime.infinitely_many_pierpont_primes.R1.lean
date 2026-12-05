import FormalConjectures.Wikipedia.PierpontPrime

-- Credit: @PetrouilFan

open Set

/-!
# A stronger open core for the Pierpont prime conjecture

The target asks that the set of Pierpont primes is infinite. H1 asserts the
strictly stronger open conjecture that infinitely many primes have the shape
six raised to a natural power plus one. Every such prime is a Pierpont prime,
because six to the a equals two to the a times three to the a. H2 is therefore
a completely proved inclusion bridge, with no new mathematical input.
-/

namespace OMA.R_PierpontPrime_infinitely_many_pierpont_primes_R1

def H1 : Prop := Set.Infinite {p : ℕ | p.Prime ∧ ∃ a : ℕ, p = 6 ^ a + 1}

def H2 : Prop :=
  Set.Infinite {p : ℕ | p.Prime ∧ ∃ a : ℕ, p = 6 ^ a + 1} →
    Set.Infinite {p : ℕ | PierpontPrime.IsPierpontPrime p}

lemma transfer_is_proved : H2 := by
  intro h
  exact h.mono (by
    intro p hp
    rcases hp with ⟨hpprime, a, rfl⟩
    refine ⟨hpprime, a, a, ?_⟩
    rw [← mul_pow]
    norm_num)

theorem main : H1 → H2 → type_of% @PierpontPrime.infinitely_many_pierpont_primes := by
  intro h1 h2
  exact h2 h1

end OMA.R_PierpontPrime_infinitely_many_pierpont_primes_R1
