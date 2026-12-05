import Mathlib

/-!
# Vertex colorings inherited from perfect matchings

Source: https://mathoverflow.net/questions/323897
Credit: @romechenko

For a prescribed vertex coloring, keep only edges whose color agrees
with both endpoints. A perfect matching inducing the coloring is
equivalent to a choice of a perfect matching in each color class,
using only the kept edges. This identifies the set of possible
inherited colorings and gives the multiplicity of each one by a product.
-/

namespace OMA.S_mo_323897

def Realizes {V C : Type*} {G : SimpleGraph V}
    (color : V → V → C) (wanted : V → C) (M : G.Subgraph) : Prop :=
  M.IsPerfectMatching ∧ ∀ u v, M.Adj u v → color u v = wanted u

def colorGraph {V C : Type*} (G : SimpleGraph V)
    (color : V → V → C) (wanted : V → C) (a : C) :
    SimpleGraph {v : V // wanted v = a} where
  Adj u v := G.Adj u.val v.val ∧ color u.val v.val = a ∧ color v.val u.val = a
  symm.symm _ _ h := ⟨G.adj_symm h.1, h.2.2, h.2.1⟩
  loopless.irrefl _ h := G.loopless.irrefl _ h.1

theorem main :
    ∀ (n k : ℕ) (G : SimpleGraph (Fin n)) (color : Fin n → Fin n → Fin k)
      (wanted : Fin n → Fin k),
      (∀ u v, G.Adj u v → color u v = color v u) →
      Nonempty
        ({M : G.Subgraph // Realizes color wanted M} ≃
          ((a : Fin k) → {M : (colorGraph G color wanted a).Subgraph // M.IsPerfectMatching})) := by
  sorry

end OMA.S_mo_323897
