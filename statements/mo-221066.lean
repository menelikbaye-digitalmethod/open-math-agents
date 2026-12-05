import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.Perm
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Edit distance vs. canonical adjacency matrix distance

Source: https://mathoverflow.net/questions/221066

The isomorphism-invariant edit distance counts edge insertions and deletions,
minimized over vertex relabelings. Allowing relabeling on both sides gives the
same minimum by invariance under simultaneous relabeling. Half the entrywise
`ℓ¹` distance between the canonical adjacency matrices counts the unordered
edges on which they differ.
The theorem applies to every canonical labeling, including Nauty's, with any
joint law on pairs of simple graphs on the same finite vertex set.

The expected gap is twice the probability-weighted improvement in edge overlap
achieved by optimal relabeling. It is always nonnegative. At every size of at
least four vertices there is no distribution-independent value, even for
independent draws from a common law.
-/

namespace OMA.S_mo_221066

noncomputable section

abbrev Graph (n : ℕ) := SimpleGraph (Fin n)

open Classical in
def edges {n : ℕ} (G : Graph n) : Finset (Sym2 (Fin n)) :=
  G.edgeFinset

def relabel {n : ℕ} (p : Equiv.Perm (Fin n)) (G : Graph n) : Graph n :=
  G.map p.toEmbedding

def IsCanonical {n : ℕ} (C : Graph n → Graph n) : Prop :=
  (∀ G, ∃ p, C G = relabel p G) ∧ ∀ G p, C (relabel p G) = C G

def edgeDifference {n : ℕ} (G H : Graph n) : ℕ :=
  ((edges G \ edges H) ∪ (edges H \ edges G)).card

def matrixDistance {n : ℕ} (C : Graph n → Graph n) (G H : Graph n) : ℕ :=
  edgeDifference (C G) (C H)

def editDistance {n : ℕ} (G H : Graph n) : ℕ :=
  Finset.univ.inf' Finset.univ_nonempty
    (fun p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) =>
      edgeDifference (relabel p.1 G) (relabel p.2 H))

def overlap {n : ℕ} (G H : Graph n) : ℕ :=
  (edges G ∩ edges H).card

def bestOverlap {n : ℕ} (G H : Graph n) : ℕ :=
  Finset.univ.sup (fun p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) =>
    overlap (relabel p.1 G) (relabel p.2 H))

def expectedGap {n : ℕ} (C : Graph n → Graph n)
    (law : PMF (Graph n × Graph n)) : ℝ :=
  ∑ pair, (law pair).toReal *
    ((matrixDistance C pair.1 pair.2 : ℝ) - (editDistance pair.1 pair.2 : ℝ))

def iidLaw {n : ℕ} (law : PMF (Graph n)) : PMF (Graph n × Graph n) :=
  law.bind (fun G => law.map (Prod.mk G))

theorem main :
    ∀ (n : ℕ) (C : Graph n → Graph n), IsCanonical C →
      (∀ law : PMF (Graph n × Graph n),
        0 ≤ expectedGap C law ∧
        expectedGap C law = 2 * ∑ pair, (law pair).toReal *
          ((bestOverlap pair.1 pair.2 : ℝ) - (overlap (C pair.1) (C pair.2) : ℝ))) ∧
      (4 ≤ n → ∃ law₀ law₁ : PMF (Graph n),
        expectedGap C (iidLaw law₀) = 0 ∧ 0 < expectedGap C (iidLaw law₁)) := by sorry

end

end OMA.S_mo_221066
