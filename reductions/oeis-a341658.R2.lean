import OMAStatements.S_oeis_a341658

/-!
# A squarefree sieve for the prime triple (4k+1, 6k+1, 24k+5)

OEIS A341658 records a factorization branch with p−1 = 4q and p+1 = 6r.
The forms q = 6k+1, r = 4k+1 and p = 24k+5 give this branch. We count the
allowed classes modulo every squarefree modulus. The pairwise determinants
have absolute values 2, 4 and 6, hence the forms forbid distinct residues
at every prime at least 5. Infinitude for this admissible triple is the
remaining case of the prime-tuples conjecture.

Source: https://oeis.org/A341658
-/

namespace OMA.R_oeis_a341658_R2

/-- Simultaneous prime values give a prime whose squared predecessor has 32 divisors. -/
def H1 : Prop := ∀ k : ℕ, 0 < k →
  (24*k+5).Prime → (6*k+1).Prime → (4*k+1).Prime →
  ((24*k+5)^2-1).divisors.card = 32

/-- Exact number of residue classes where the product of the three forms is a unit. -/
def H2 : Prop := ∀ M : ℕ, Squarefree M →
  Nat.card {x : ZMod M // IsUnit ((24*x+5)*(6*x+1)*(4*x+1))} =
    ∏ p ∈ M.primeFactors, (if p = 2 ∨ p = 3 then 2 else p-3)

/-- The prime-tuples conjecture restricted to this admissible triple. -/
def H3 : Prop :=
  (∀ p : ℕ, p.Prime → ∃ x : ZMod p, IsUnit ((24*x+5)*(6*x+1)*(4*x+1))) →
  Set.Infinite {k : ℕ | 0 < k ∧ (24*k+5).Prime ∧ (6*k+1).Prime ∧ (4*k+1).Prime}

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a341658.main := by
  intro forms sieve tuples
  have admissible (p : ℕ) (hp : p.Prime) :
      ∃ x : ZMod p, IsUnit ((24*x+5)*(6*x+1)*(4*x+1)) := by
    have c := sieve p hp.squarefree
    rw [hp.primeFactors, Finset.prod_singleton] at c
    have positive : 0 < Nat.card {x : ZMod p // IsUnit ((24*x+5)*(6*x+1)*(4*x+1))} := by
      rw [c]
      split_ifs with h
      · decide
      · have := hp.two_le
        omega
    obtain ⟨⟨x,hx⟩⟩ := (Nat.card_pos_iff.mp positive).1
    exact ⟨x,hx⟩
  have injective : Function.Injective (fun k : ℕ => 24*k+5) := by
    intro i j h; change 24*i+5 = 24*j+5 at h; omega
  apply ((tuples admissible).image injective.injOn).mono
  rintro _ ⟨k, ⟨hk, hp, hq, hr⟩, rfl⟩
  exact ⟨hp, forms k hk hp hq hr⟩

end OMA.R_oeis_a341658_R2
