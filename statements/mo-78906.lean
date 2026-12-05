import Mathlib

/-!
# Counting equal-size, equal-sum partitions
Source: https://mathoverflow.net/questions/78906

For each possible block B of b elements with the prescribed sum,
include a factor 1 + y ∏(i ∈ B) xᵢ. The desired count is the
coefficient of yᵃ x₁⋯xₐᵦ in the product. The marker y counts
blocks and each xᵢ enforces exactly one occurrence of i. No
ordering of the blocks is introduced.
-/

namespace OMA.S_mo_78906

open MvPolynomial

noncomputable def blockDegree {n : ℕ} (B : Finset (Fin n)) : Option (Fin n) →₀ ℕ :=
  Finsupp.single none 1 + ∑ i ∈ B, Finsupp.single (some i) 1

noncomputable def targetDegree (a n : ℕ) : Option (Fin n) →₀ ℕ :=
  Finsupp.single none a + ∑ i : Fin n, Finsupp.single (some i) 1

def admissibleBlocks (b n : ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.filter fun B => B.card = b ∧ 2 * (∑ i ∈ B, (i.val + 1)) = b * (n + 1)

def partitions (a b : ℕ) : Finset (Finset (Finset (Fin (a * b)))) :=
  (admissibleBlocks b (a * b)).powerset.filter fun P =>
    P.card = a ∧ ∀ i, (P.filter (fun B => i ∈ B)).card = 1

noncomputable def generatingPolynomial (b n : ℕ) : MvPolynomial (Option (Fin n)) ℕ :=
  ∏ B ∈ admissibleBlocks b n, (1 + monomial (blockDegree B) 1)

theorem main : ∀ a b : ℕ, 0 < a → 0 < b →
    (generatingPolynomial b (a * b)).coeff (targetDegree a (a * b)) =
      (partitions a b).card := by
  sorry

end OMA.S_mo_78906
