import Mathlib

/-!
# Is a space homeomorphic to $[0,1)$ a closed retract of this metric space?

Source: https://mathoverflow.net/questions/495339 (Tri, 28 May 2025)
Credit: @sobrien032

> Why should $[a,\infty]\setminus\{\infty\}$ be a closed retract of $X$?

`main` states that the specified punctured arc is closed in `X` and is a retract of `X`.
Pierre PC proved this in https://mathoverflow.net/a/495380.

An arc is the range of a topological embedding of the real interval `Set.Icc 0 1`,
which is a homeomorphism onto its image with the subspace topology. The arcs
are indexed by `ℕ`, starting at zero. Arc `n` runs from `p n` to `p (n + 1)`.
Local finiteness is for the indexed family and uses neighborhoods in the
ambient metric space.

The union has its subspace topology. Its one-point compactification is
Mathlib's `OnePoint`, whose point `OnePoint.infty` is separate from every
included point. The given arc is an embedding into this compactification
with endpoints `↑a` and `OnePoint.infty`. The set `R` consists of the points
of its range that come from the union, viewed as points of `X`.
A retraction is a continuous map from the whole space to `R` that fixes
every point of `R`.

The remarks about Connell, Borsuk, and a possible translation concern
sources for a proof, so the theorem states the closed-retract claim.
-/

namespace OMA.S_mo_495339

open Set Topology

theorem main :
    ∀ (X : Type*) [MetricSpace X] (arcs : ℕ → Set X) (p : ℕ → X),
      LocallyFinite arcs →
      (∀ n, ∃ f : Icc (0 : ℝ) 1 → X, IsEmbedding f ∧ range f = arcs n ∧
        f ⟨0, by norm_num⟩ = p n ∧ f ⟨1, by norm_num⟩ = p (n + 1)) →
      ∀ (a : (⋃ n, arcs n : Set X))
        (e : Icc (0 : ℝ) 1 → OnePoint (⋃ n, arcs n : Set X)),
        IsEmbedding e →
        e ⟨0, by norm_num⟩ = ↑a →
        e ⟨1, by norm_num⟩ = OnePoint.infty →
        let R : Set X := Subtype.val '' (((↑) : (⋃ n, arcs n : Set X) → OnePoint _) ⁻¹' range e)
        IsClosed R ∧ ∃ r : C(X, R), ∀ x : R, r x.val = x := by
  sorry

end OMA.S_mo_495339
