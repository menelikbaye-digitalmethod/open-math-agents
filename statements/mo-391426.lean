import Mathlib

/-!
# Computing bipartite matching of size k?

Source: https://mathoverflow.net/questions/391426
Credit: @marcusbuffett
-/

namespace OMA.S_mo_391426

/-- All size-k edge subsets with distinct endpoints on each side. -/
def enumerate {n : ℕ} (k : ℕ) (E : Finset (Fin n × Fin n)) :
    Finset (Finset (Fin n × Fin n)) :=
  (E.powersetCard k).filter fun S =>
    (S.image Prod.fst).card = k ∧ (S.image Prod.snd).card = k

/-- Enumerate the k-edge subsets of the bipartite graph, retaining precisely those with k distinct left and k distinct right endpoints. For fixed k, at most n to the power 2k candidates are needed. -/
theorem main : ∀ (n k : ℕ) (E : Finset (Fin n × Fin n)),
    (∀ S : Finset (Fin n × Fin n), S ∈ enumerate k E ↔
      S ⊆ E ∧ S.card = k ∧ Set.InjOn Prod.fst (S : Set (Fin n × Fin n)) ∧
        Set.InjOn Prod.snd (S : Set (Fin n × Fin n))) ∧
    (E.powersetCard k).card = E.card.choose k ∧
    (E.powersetCard k).card ≤ n ^ (2 * k) := by sorry

end OMA.S_mo_391426
