import OMAReductions.R_oeis_a262941_R1

-- Reduction oeis-a262941.R1.H2.R1 of step oeis-a262941.R1.H2
-- Credit: @Wrosoly

namespace OMA.R_oeis_a262941_R1_H2_R1

/-!
# Split the tail by input parity

The quadratic part `2^k y^2` is always even, so the parity of `n` is the parity of
`x^4 + z(z+1)/2`.  Even and odd inputs therefore impose different congruence conditions on
the quartic variable and the triangular index, and they use different covering constructions.
The two residual problems are kept separate; both are needed to reassemble the tail.
-/

/-- Even tail inputs. -/
def H1 : Prop := ∀ n : ℕ, 200 < n → 0 < n → Even n →
    ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧
    n = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2

/-- Odd tail inputs. -/
def H2 : Prop := ∀ n : ℕ, 200 < n → 0 < n → Odd n →
    ∃ k x y z : ℕ, (k = 1 ∨ k = 2) ∧ 0 < z ∧
    n = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2

theorem main : H1 → H2 → OMA.R_oeis_a262941_R1.H2 := by
  intro h1 h2 n hn hnpos
  rcases Nat.even_or_odd n with hpar | hpar
  · exact h1 n hn hnpos hpar
  · exact h2 n hn hnpos hpar

end OMA.R_oeis_a262941_R1_H2_R1
