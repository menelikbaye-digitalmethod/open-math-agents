import Mathlib

/-!
# A binary flow criterion for planarity

Source: https://mathoverflow.net/questions/120211
Reference: S. Mac Lane, A combinatorial condition for planar graphs,
https://doi.org/10.4064/fm-28-1-22-32.

The binary circulations are the cycle space. Mac Lane's criterion
says that a finite graph is planar exactly when this space admits
a basis using each edge in at most two basis vectors.
-/

namespace OMA.S_mo_120211

open Set

abbrev Point := ℝ × ℝ
abbrev Edge {n : ℕ} (G : SimpleGraph (Fin n)) :=
  {uv : Fin n × Fin n // uv.1 < uv.2 ∧ G.Adj uv.1 uv.2}

def Planar {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ (v : Fin n → Point) (p : Edge G → ℝ → Point),
    Function.Injective v ∧
    (∀ e, ContinuousOn (p e) (Icc 0 1) ∧ InjOn (p e) (Icc 0 1) ∧
      p e 0 = v e.val.1 ∧ p e 1 = v e.val.2 ∧
      Disjoint (p e '' Ioo 0 1) (range v)) ∧
    ∀ e f, e ≠ f → Disjoint (p e '' Ioo 0 1) (p f '' Ioo 0 1)

def IsFlow {n : ℕ} {G : SimpleGraph (Fin n)} (x : Edge G → ZMod 2) : Prop := by
  classical
  letI := Fintype.ofFinite (Edge G)
  exact ∀ v : Fin n, (∑ e : Edge G, (if v = e.val.1 ∨ v = e.val.2 then x e else 0)) = 0

theorem main :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), Planar G ↔
      ∃ (k : ℕ) (b : Fin k → Edge G → ZMod 2),
        (∀ i, IsFlow (b i)) ∧
        (∀ x : Edge G → ZMod 2, IsFlow x →
          ∃! c : Fin k → ZMod 2, ∀ e, x e = ∑ i, c i * b i e) ∧
        ∀ e, Nat.card {i : Fin k // b i e ≠ 0} ≤ 2 := by
  sorry

end OMA.S_mo_120211
