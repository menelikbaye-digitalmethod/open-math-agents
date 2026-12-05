import Mathlib

/-!
# Give a combinatorial interpretation of the Kronecker coefficients

Source: https://en.wikipedia.org/wiki/Kronecker_coefficient
Credit: @flash631

Stanley's Problem 10 asks for objects counted by each Kronecker coefficient.
We use Pak's computational definition of a positive combinatorial interpretation:
one polynomial-time rule recognizes the objects for all triples of Young diagrams.
The parts are in unary, as in the ExactKron problem of Bravyi et al. The word
“natural” in informal accounts has no additional formal condition here.

The target value is defined independently of the counted objects. Frobenius's
formula reads the irreducible character for each cycle type from a polynomial.
Averaging the triple product of characters over permutations gives the
Kronecker coefficient. Grouping by cycle type gives the sum below.

* R. Stanley, Problem 10: https://math.mit.edu/~rstan/pubs/pubfiles/116.pdf
* I. Pak, §§1.3, 3.1: https://www.samuelfhopkins.com/OPAC/files/proceedings/pak.pdf
* S. Bravyi et al., Problem 1 and its input convention: https://arxiv.org/abs/2302.11454
* T. Krämer, Representation Theory, Corollary 5.8 (Frobenius character formula):
  https://www.math.uni-hamburg.de/en/forschung/bereiche/ad/komplex-alg-geo/personen/kraemer-thomas/lecture-notes/reptheory.pdf
-/

namespace OMA.S_wp_give_a_combinatorial_interpretation_of_the_kronecker_coefficients

open scoped BigOperators

/-- The exponent vector `λ + δ` in the Frobenius character formula.
The parts of `λ` are sorted in decreasing order and padded with zeros. -/
noncomputable def shiftedExponents {n : ℕ} (lam : Nat.Partition n) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i =>
    ((lam.parts.sort (· ≥ ·))[i.val]?.getD 0) + (n - 1 - i.val)

/-- The Vandermonde factor with coefficient `1` on the staircase monomial. -/
noncomputable def vandermonde (n : ℕ) : MvPolynomial (Fin n) ℤ :=
  ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·), (MvPolynomial.X i - MvPolynomial.X j)

/-- The product of power sums of degrees given by all parts of `ρ`, with multiplicity. -/
noncomputable def powerSumProduct {n : ℕ} (ρ : Nat.Partition n) : MvPolynomial (Fin n) ℤ :=
  (ρ.parts.map fun r => ∑ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) ℤ) ^ r).prod

/-- The value of the irreducible symmetric-group character indexed by `λ` at cycle type `ρ`,
using the Frobenius coefficient formula. Cycle type here includes cycles of length one. -/
noncomputable def characterValue {n : ℕ} (lam ρ : Nat.Partition n) : ℤ :=
  MvPolynomial.coeff (shiftedExponents lam) (vandermonde n * powerSumProduct ρ)

/-- The centralizer size for cycle type `ρ`, where `m` counts cycles of length `r`. -/
def centralizerSize {n : ℕ} (ρ : Nat.Partition n) : ℕ :=
  ∏ r ∈ ρ.parts.toFinset, r ^ ρ.parts.count r * (ρ.parts.count r).factorial

/-- The Kronecker coefficient, written as the character inner product grouped by cycle type. -/
noncomputable def kronecker {n : ℕ} (lam μ ν : Nat.Partition n) : ℚ :=
  ∑ ρ : Nat.Partition n,
    (↑(characterValue lam ρ * characterValue μ ρ * characterValue ν ρ) : ℚ) /
      (centralizerSize ρ : ℚ)

/-- Prefix each payload bit with `true` and end the block with `false`. -/
def delimit (bits : List Bool) : List Bool :=
  (bits.flatMap fun bit => [true, bit]) ++ [false]

/-- Encode the parts in their canonical order in unary with a row separator. -/
def encodePartition (rows : List ℕ) : List Bool :=
  rows.flatMap fun row => List.replicate row true ++ [false]

/-- Encode three unary partitions. Each partition has its own self-delimiting block. -/
def encodePartitions (left middle right : List ℕ) : List Bool :=
  delimit (encodePartition left) ++ delimit (encodePartition middle) ++
    delimit (encodePartition right)

/-- A single deterministic machine checks instance and certificate pairs in polynomial time.
The alphabets are finite, and tags distinguish the instance bits from the certificate bits. -/
def IsPolyTimeVerifier (verify : (List Bool × List Bool) → Bool) : Prop :=
  ∃ machine : Turing.TM2ComputableInPolyTime
      (Computability.encodingProd
        (Computability.encodingList Bool) (Computability.encodingList Bool)).encode
      Computability.encodeBool verify,
    ∀ k : machine.tm.K, Finite (machine.tm.Γ k)

/-- The number of accepted certificates of the prescribed polynomial length.
Every string of that length occurs exactly once. -/
def acceptedCertificateCount (bound : Polynomial ℕ) (verify : (List Bool × List Bool) → Bool)
    (input : List Bool) : ℕ :=
  (Finset.univ.filter fun w : Fin (bound.eval input.length) → Bool =>
    verify (input, List.ofFn w) = true).card

/-- A uniform positive counting rule for Kronecker coefficients on Young diagrams.
The objects for an input are the bit strings of the prescribed length that the verifier accepts. -/
theorem main :
    ∃ (bound : Polynomial ℕ) (verify : (List Bool × List Bool) → Bool),
      IsPolyTimeVerifier verify ∧
      ∀ (n : ℕ) (lam μ ν : Nat.Partition n),
        let input := encodePartitions (lam.parts.sort (· ≥ ·))
          (μ.parts.sort (· ≥ ·)) (ν.parts.sort (· ≥ ·))
        (acceptedCertificateCount bound verify input : ℚ) = kronecker lam μ ν := by
  sorry

end OMA.S_wp_give_a_combinatorial_interpretation_of_the_kronecker_coefficients

