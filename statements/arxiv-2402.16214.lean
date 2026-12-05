import Mathlib

/-!
Question 1.1 on recognizing principal symmetric ideals,
https://arxiv.org/abs/2402.16214. The paper assumes the orbit generator
is homogeneous. The input generators below need not be homogeneous or minimal.

Choose a finite set of scalars containing more than n! elements, or take the
whole field when it is smaller. For each input degree up to the maximum, form
linear combinations of the corresponding homogeneous components using these
scalars. A finite list of ideal equality tests recognizes precisely the
principal symmetric ideals. Walker gives a representation-theoretic criterion
for infinite fields of characteristic zero or greater than n
(https://arxiv.org/abs/2505.21802, Section 2). The finite search here also
covers modular characteristic and finite fields.
-/

namespace OMA.S_arxiv_2402_16214

open MvPolynomial

noncomputable def orbitIdeal {K : Type} [Field K] {n : ℕ} (f : MvPolynomial (Fin n) K) :=
  Ideal.span (Set.range fun s : Equiv.Perm (Fin n) => rename s f)

theorem main : ∀ (K : Type) [Field K] (n m : ℕ) (g : Fin m → MvPolynomial (Fin n) K)
    (S : Finset K), ((∀ a, a ∈ S) ∨ n.factorial < S.card) →
    ((∃ (d : ℕ) (f : MvPolynomial (Fin n) K), f.IsHomogeneous d ∧
        Ideal.span (Set.range g) = orbitIdeal f) ↔
      ∃ d ≤ Finset.univ.sup (fun i => (g i).totalDegree), ∃ a : Fin m → K,
        (∀ i, a i ∈ S) ∧ Ideal.span (Set.range g) =
          orbitIdeal (∑ i, a i • homogeneousComponent d (g i))) := by
  sorry

end OMA.S_arxiv_2402_16214
