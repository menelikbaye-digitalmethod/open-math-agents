import Mathlib

/-!
# Nonvanishing of double Schubert structure constants

Source: Chen, Fan, Xiong, and Yao, *Non-vanishing of Single, Double,
and Triple Schubert Structure Constants*, Conjecture A,
https://arxiv.org/abs/2608.17378.

We use the localization in §3 at torus fixed points. Billey's formula
(Theorem 2 of https://doi.org/10.1073/pnas.94.1.29) computes each
localized class from reduced subwords. For permutations in a fixed
symmetric group, the localization equations are triangular in
Bruhat order and determine the stable coefficients with indices in
that group. Giving the statement for every size thus covers the
finitary symmetric group in the conjecture.
-/

namespace OMA.S_arxiv_2608_17378

abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)
abbrev Coeff (n : ℕ) := MvPolynomial (Fin n) ℚ

def adjacentPositions {n : ℕ} (i : Fin (n - 1)) : Fin n × Fin n :=
  (⟨i.val, by have h := i.isLt; omega⟩, ⟨i.val + 1, by have h := i.isLt; omega⟩)

def wordProduct {n : ℕ} (word : List (Fin (n - 1))) : Perm n :=
  (word.map fun i =>
    let (a, b) := adjacentPositions i
    Equiv.swap a b).prod

def inversionLength {n : ℕ} (w : Perm n) : ℕ :=
  ((Finset.univ : Finset (Fin n × Fin n)).filter fun (a, b) => a < b ∧ w b < w a).card

def IsReducedWordFor {n : ℕ} (word : List (Fin (n - 1))) (w : Perm n) : Prop :=
  wordProduct word = w ∧ word.length = inversionLength w

def selectedWord {n : ℕ} (word : List (Fin (n - 1)))
    (S : Finset (Fin word.length)) : List (Fin (n - 1)) :=
  (List.ofFn fun j : Fin word.length => j).filterMap fun j =>
    if j ∈ S then some (word.get j) else none

/-- Weight at one position, obtained by applying the preceding simple
transpositions to the difference of the two variables being swapped. -/
noncomputable def rootWeight {n : ℕ} (word : List (Fin (n - 1)))
    (j : Fin word.length) : Coeff n :=
  let initialProduct := wordProduct (word.take j.val)
  let (a, b) := adjacentPositions (word.get j)
  MvPolynomial.X (initialProduct b) - MvPolynomial.X (initialProduct a)

/-- The double Schubert polynomial indexed by `w`, evaluated at the
fixed point given by the reduced word `word`. -/
noncomputable def localization {n : ℕ} (w : Perm n)
    (word : List (Fin (n - 1))) : Coeff n := by
  classical
  exact ∑ S ∈ (Finset.univ : Finset (Fin word.length)).powerset,
    if IsReducedWordFor (selectedWord word S) w then ∏ j ∈ S, rootWeight word j else 0

def IsProductExpansion {n : ℕ} (u v : Perm n) (c : Perm n → Coeff n) : Prop :=
  ∀ (p : Perm n) (word : List (Fin (n - 1))), IsReducedWordFor word p →
    localization u word * localization v word = ∑ w : Perm n, c w * localization w word

def doubleSupport {n : ℕ} (u v w : Perm n) : Prop :=
  ∃ c, IsProductExpansion u v c ∧ c w ≠ 0

/-- Ordinary coefficients are obtained by setting all equivariant
parameters to zero in the coefficient polynomials. -/
def singleSupport {n : ℕ} (u v w : Perm n) : Prop :=
  ∃ c, IsProductExpansion u v c ∧ MvPolynomial.constantCoeff (c w) ≠ 0

def IsReducedProduct {n : ℕ} (a b w : Perm n) : Prop :=
  a * b = w ∧ inversionLength a + inversionLength b = inversionLength w

theorem main :
    ∀ (n : ℕ) (u v w : Perm n),
      doubleSupport u v w ↔
        ∃ a b c d : Perm n,
          IsReducedProduct a b u ∧ IsReducedProduct c d v ∧
            singleSupport u d w ∧ singleSupport b v w := by
  sorry

end OMA.S_arxiv_2608_17378
