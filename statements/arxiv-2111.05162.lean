import Mathlib

/-!
# Irreducibility of a multiaffine polynomial from its missing pairs

Erez Lapid and Alberto Mínguez, *A binary operation on irreducible components
of Lusztig's nilpotent varieties II: applications and conjectures for
representations of GL_n over a non-archimedean local field*, Lemma 6.6.
https://arxiv.org/abs/2111.05162

A primitive multiaffine polynomial over an integral domain is irreducible
if every variable occurs and the graph of pairs absent from its monomials
is connected. The nonzero coefficients generate the same ideal as all
coefficients indexed by subsets of the variables.
-/

namespace OMA.S_arxiv_2111_05162

open MvPolynomial

def missingPairs {ι R : Type*} [CommRing R] (f : MvPolynomial ι R) : SimpleGraph ι where
  Adj i j := i ≠ j ∧ ∀ d ∈ f.support, d i = 0 ∨ d j = 0
  symm := ⟨by
    intro i j h
    exact ⟨h.1.symm, fun d hd => (h.2 d hd).symm⟩⟩
  loopless := ⟨fun i h => h.1 rfl⟩

theorem main : ∀ (ι R : Type) [Fintype ι] [CommRing R] [IsDomain R]
    (f : MvPolynomial ι R),
    (∀ d ∈ f.support, ∀ i, d i ≤ 1) →
    (∀ i, ∃ d ∈ f.support, d i ≠ 0) →
    (missingPairs f).Connected →
    Ideal.span (Set.range fun d => f.coeff d) = ⊤ →
    Irreducible f := by
  sorry

end OMA.S_arxiv_2111_05162
