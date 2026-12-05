import Mathlib
/-! # Weierstrass points of discrete Riemann surfaces
Source: https://mathoverflow.net/questions/150567

For a finite connected simple graph, the Baker–Norine notion is that g[v]
has rank at least one: for each w, g[v]-[w] is equivalent to an effective
divisor. Equivalence is addition of a principal (chip-firing) divisor.
The theorem shows this notion is intrinsic, independent of vertex labels.
-/
namespace OMA.S_mo_150567
noncomputable def lap {V : Type*} [Fintype V] (G : SimpleGraph V)
    (f : V → ℤ) (x : V) : ℤ := by
  classical
  exact ∑ y, if G.Adj x y then f x - f y else 0
noncomputable def genus {V : Type*} [Fintype V] (G : SimpleGraph V) : ℤ := by
  classical
  exact (∑ x, ∑ y, if G.Adj x y then (1 : ℤ) else 0) / 2 - Fintype.card V + 1
noncomputable def pointDiv {V : Type*} (n : ℤ) (v w x : V) : ℤ := by
  classical
  exact (if x = v then n else 0) - (if x = w then 1 else 0)
def Weierstrass {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) : Prop :=
  ∀ w, ∃ f : V → ℤ, ∀ x, 0 ≤ pointDiv (genus G) v w x + lap G f x

theorem main : ∀ {V W : Type} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W), G.Connected → H.Connected →
    ∀ (e : G ≃g H) (v : V), Weierstrass G v ↔ Weierstrass H (e v) := by
  sorry
end OMA.S_mo_150567
