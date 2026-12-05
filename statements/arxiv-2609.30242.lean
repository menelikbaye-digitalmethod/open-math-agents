import Mathlib

/-!
# A unit in the localized Schubert presentation

Changzheng Li, Konstanze Rietsch, and Mingzhi Yang, *A Peterson program for
general Schubert varieties and mirror symmetry*, Claim 12.6.
https://arxiv.org/abs/2609.30242

In the quotient in equation (12.13), the diagonal quantum elementary
symmetric polynomial E of order n − 2 is a unit. The Laurent polynomial
ring in the q variables is presented by adjoining their formal inverses.
-/

namespace OMA.S_arxiv_2609_30242

inductive Variable (n : ℕ)
  | z : Fin (n + 1) → Variable n
  | q : Fin n → Variable n
  | qInv : Fin n → Variable n
  | y : Variable n

abbrev Coeff (n : ℕ) := MvPolynomial (Variable n) ℂ

noncomputable def coord {n m : ℕ} (v : Fin m → Variable n) (k : ℕ) : Coeff n :=
  if h : k < m then MvPolynomial.X (v ⟨k, h⟩) else 0

def quantumE {R : Type*} [CommRing R] (z q : ℕ → R) : ℕ → ℤ → R
  | 0, i => if i = 0 then 1 else 0
  | 1, i => if i = 0 then 1 else if i = 1 then z 0 else 0
  | k + 2, i =>
      if (k + 2 : ℤ) < i then 0 else
        quantumE z q (k + 1) i + z (k + 1) * quantumE z q (k + 1) (i - 1) +
          q k * quantumE z q k (i - 2)

noncomputable def E (n k : ℕ) (i : ℤ) : Coeff n :=
  quantumE (coord Variable.z) (coord Variable.q) k i

noncomputable def F (n i : ℕ) : Coeff n :=
  (-1) ^ i * Matrix.det (Matrix.of fun a b : Fin i =>
    E n (n + 1 - i + (b.val + 1)) ((b.val : ℤ) - (a.val : ℤ) + 1))

noncomputable def relations (n : ℕ) : Ideal (Coeff n) :=
  Ideal.span ({E n n n, F n 1, MvPolynomial.X Variable.y + F n 2 + coord Variable.q (n - 1),
    F n 3 - coord Variable.q (n - 2) * coord Variable.q (n - 1)} ∪
    {f | ∃ i : ℕ, 4 ≤ i ∧ i ≤ n + 1 ∧ f = F n i} ∪
    Set.range fun i : Fin n => MvPolynomial.X (Variable.q i) *
      MvPolynomial.X (Variable.qInv i) - 1)

theorem main : ∀ (n : ℕ) (_ : 2 ≤ n),
    IsUnit (Ideal.Quotient.mk (relations n) (E n (n - 1) ((n - 1 : ℕ) : ℤ))) := by
  sorry

end OMA.S_arxiv_2609_30242
