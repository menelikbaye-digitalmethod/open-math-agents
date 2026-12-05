import Mathlib

/-!
# Large values of characters of the symmetric group

Will Sawin asks which permutations have an irreducible complex character above
a specified fraction of the square root of their centralizer order. The
fraction is exp(-δ√n) for a fixed small positive δ. The source gives no
numerical cutoff for δ and asks whether large cycles are necessary.

We express the finite classification using the Frobenius character formula
(Fulton and Harris, *Representation Theory*, §4.1, formula (4.10)). This gives
a test from the cycle lengths alone, including parts of size one. Turning
the test into bounds on individual cycle lengths is the asymptotic question.

Source: https://mathoverflow.net/questions/441235
Credit: @Cameron-Lyons
-/

namespace OMA.S_mo_441235

open CategoryTheory
noncomputable section

abbrev S (n : ℕ) := Equiv.Perm (Fin n)

/-- A complex simple representation whose character exceeds Sawin's threshold. -/
def hasLargeCharacter {n : ℕ} (δ : ℝ) (g : S n) : Prop :=
  ∃ V : FDRep ℂ (S n), Simple V ∧
    Real.sqrt (Nat.card (Subgroup.centralizer ({g} : Set (S n)))) *
      Real.exp (-δ * Real.sqrt n) < ‖V.character g‖

/-- The product of the cycle lengths times the factorials of their multiplicities. -/
def centralizerOrder (parts : Multiset ℕ) : ℕ :=
  parts.prod * ∏ j ∈ parts.toFinset, (parts.count j).factorial

def powerSum (n j : ℕ) : MvPolynomial (Fin n) ℤ :=
  ∑ i : Fin n, MvPolynomial.X i ^ j

/-- The Vandermonde alternant times one power sum for each cycle. -/
def frobeniusPolynomial (n : ℕ) (parts : Multiset ℕ) : MvPolynomial (Fin n) ℤ :=
  (∏ ij ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun ij => ij.1 < ij.2),
    (MvPolynomial.X ij.1 - MvPolynomial.X ij.2)) * (parts.map (powerSum n)).prod

/-- Test whether an integer coefficient exceeds the threshold in absolute value. -/
def cycleTypeTest (n : ℕ) (δ : ℝ) (parts : Multiset ℕ) : Prop :=
  let P := frobeniusPolynomial n parts
  ∃ b ∈ P.support, Real.sqrt (centralizerOrder parts) * Real.exp (-δ * Real.sqrt n) <
    ((P.coeff b).natAbs : ℝ)

/-- Determine from the cycle lengths which permutations have an irreducible
character strictly above the stated bound. The coefficients for decreasing
exponents are the character values, and permuting exponents preserves their
absolute values. -/
theorem main : ∀ (δ : ℝ), 0 < δ → ∀ (n : ℕ) (g : S n),
    hasLargeCharacter δ g ↔ cycleTypeTest n δ g.partition.parts := by
  sorry

end
end OMA.S_mo_441235
