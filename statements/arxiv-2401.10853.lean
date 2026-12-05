import Mathlib

/-!
# The Kővári–Sós–Turán conjecture for hereditary families

Source: https://arxiv.org/html/2401.10853, Conjecture 1.1.
The edge bound applies to every graph that omits both a non-induced
copy of K_{s,s} and an induced copy of the connected bipartite graph H.
The comparison is with the ordinary extremal number of H.
-/

namespace OMA.S_arxiv_2401_10853

open SimpleGraph

theorem main :
    ∀ (h : ℕ) (H : SimpleGraph (Fin h)), H.Connected → H.Colorable 2 →
      ∀ s : ℕ, 0 < s → ∃ C : ℝ, 0 < C ∧
        ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
          (completeBipartiteGraph (Fin s) (Fin s)).Free G →
          (¬ Nonempty (H ↪g G)) →
          (G.edgeSet.ncard : ℝ) ≤ C * extremalNumber n H := by
  sorry

end OMA.S_arxiv_2401_10853
