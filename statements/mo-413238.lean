import Mathlib

/-!
# Counting connected unlabeled 4-regular multigraphs

Source: https://mathoverflow.net/questions/413238
Credit: @romechenko

A loop contributes twice to the degree. For each vertex permutation, a
product over its unordered-edge orbits counts invariant multigraphs by
their degree vectors. The multiset of connected components accounts for
the disconnected graphs and gives a recurrence for OEIS A085549.
-/

namespace OMA.S_mo_413238

open scoped BigOperators

abbrev Edge (n : ℕ) := Sym2 (Fin n)

abbrev Multiplicity (n : ℕ) := Edge n → Fin 5

noncomputable def incidence {n : ℕ} (v : Fin n) (e : Edge n) : ℕ := by
  classical
  exact if e = s(v, v) then 2 else if v ∈ e then 1 else 0

noncomputable def degree {n : ℕ} (m : Multiplicity n) (v : Fin n) : ℕ :=
  ∑ e : Edge n, (m e : ℕ) * incidence v e

def IsConnected {n : ℕ} (m : Multiplicity n) : Prop :=
  ∀ u v : Fin n, Relation.ReflTransGen
    (fun i j => i ≠ j ∧ 0 < (m s(i, j) : ℕ)) u v

noncomputable def connectedCount (n : ℕ) : ℕ := by
  classical
  let graphs := (Finset.univ : Finset (Multiplicity n)).filter
    (fun m => (∀ v, degree m v = 4) ∧ IsConnected m)
  exact (graphs.image fun m =>
    (Finset.univ : Finset (Equiv.Perm (Fin n))).image fun σ e =>
      m (Sym2.map σ.symm e)).card

noncomputable def edgeCycles {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Finset (Finset (Edge n)) := by
  classical
  exact (Finset.univ : Finset (Edge n)).image fun e =>
    (Finset.range (orderOf σ)).image fun j => Sym2.map (⇑(σ ^ j)) e

noncomputable def cyclePolynomial {n : ℕ} (A : Finset (Edge n)) :
    MvPolynomial (Fin n) ℕ :=
  ∑ m ∈ Finset.range 5,
    MvPolynomial.monomial
      (Finsupp.equivFunOnFinite.symm fun v => m * ∑ e ∈ A, incidence v e) 1

noncomputable def fixedCount {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm fun _ : Fin n => 4)
    (∏ A ∈ edgeCycles σ, cyclePolynomial A)

noncomputable def smallerComponents (c : ℕ → ℕ) (n : ℕ) : Polynomial ℕ :=
  ∏ j ∈ Finset.Ico 1 n, ∑ i ∈ Finset.range (n / j + 1),
    Polynomial.monomial (i * j) ((c j).multichoose i)

theorem main :
    ∀ n : ℕ, 1 ≤ n →
      n.factorial * (connectedCount n + (smallerComponents connectedCount n).coeff n) =
        ∑ σ : Equiv.Perm (Fin n), fixedCount σ := by
  sorry

end OMA.S_mo_413238
