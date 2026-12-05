import Mathlib

/-!
# A bipartite member of the decomposition family

Longfei Fang, Sergey Goryainov, Denis Krotov, Huiqiu Lin, and Mingqing Zhai,
*The spectral Turán problem: Characterizing spectral-consistent graphs*,
Proposition 1.3. https://arxiv.org/abs/2508.12070

Use a common finite vertex type for the forbidden family and for the
decomposition members, padding with isolated vertices as needed. A slot
assignment describes the embedding into a join of p independent parts
and one part carrying the decomposition member. If one forbidden graph
admits p + 2 colors, some edge-minimal decomposition member is bipartite.
-/

namespace OMA.S_arxiv_2508_12070

def AdmitsDecomposition {V : Type} (family : Set (SimpleGraph V)) (p : ℕ)
    (M : SimpleGraph V) : Prop :=
  ∃ H ∈ family, ∃ c : V → Fin (p + 1),
    ∀ ⦃x y⦄, H.Adj x y → c x = c y → (c x).val = p ∧ M.Adj x y

theorem main : ∀ (V : Type) [Finite V], ∀ (family : Set (SimpleGraph V)) (p : ℕ),
    (∃ H ∈ family, H.Colorable (p + 2)) →
    ∃ M : SimpleGraph V, Minimal (AdmitsDecomposition family p) M ∧ M.IsBipartite := by
  sorry

end OMA.S_arxiv_2508_12070
