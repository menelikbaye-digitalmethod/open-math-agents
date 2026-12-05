import Mathlib

/-!
Source: https://mathoverflow.net/questions/428478
Credit: @joaonevess

Question: I am wondering is there any criteria of $C$ so that $D(C)$ is a matroid?
Or at least, are there interesting examples of some simplicial complex $C$ such
that $D(C)$ is a matroid?

The answer gives a criterion for each matroid M on V: D(C) is the independence
complex of M if and only if the facets of C are the hyperplanes of the dual
matroid of M. Since the criterion is general, it answers the first request.
V is a finite type, so its full set is the ground set. A simplicial complex C
is the downward closed family of subsets from the question. The Alexander dual
consists of the subsets whose complements are not in C. A facet is a maximal
face and a hyperplane is a maximal nonspanning subset of the ground set. We use
Mathlib's matroid dual, independence and spanning predicates. There are no
numerical data in the question.
-/
namespace OMA.S_mo_428478

open Set

def AlexanderDual {V : Type*} (C : Set (Set V)) : Set (Set V) :=
  {s | sᶜ ∉ C}

def Facet {V : Type*} (C : Set (Set V)) (s : Set V) : Prop :=
  Maximal (· ∈ C) s

def Hyperplane {V : Type*} (M : Matroid V) (s : Set V) : Prop :=
  Maximal (fun t => t ⊆ M.E ∧ ¬ M.Spanning t) s

theorem main :
    ∀ (V : Type*) [Finite V] (C : Set (Set V)),
      (∀ ⦃s t⦄, s ∈ C → t ⊆ s → t ∈ C) →
      ∀ (M : Matroid V) (_ : M.E = univ),
        (∀ s, s ∈ AlexanderDual C ↔ M.Indep s) ↔
        (∀ s, Facet C s ↔ Hyperplane M✶ s) := by
  sorry

end OMA.S_mo_428478
