import Mathlib

/-!
# Can a non-compact manifold become compact by cutting it?

Source: https://mathoverflow.net/questions/349727

A non-compact manifold `V` contains a closed, two-sided, non-separating surface `Σ` (called trapped
in the source). Cutting `V` along `Σ` gives a manifold `Ṽ`, still connected, with two boundary
components, each diffeomorphic to `Σ`, and `ℤ` copies of `Ṽ` are glued end to end. The asker wonders
why `ℤ` copies are needed instead of two, and asks (MathOverflow question 349727):
'Can it happen that Ṽ turns out to be compact, although V wasn't?'

Only this yes/no question is a precise claim, and it is what is formalised. The part about the `ℤ`
copies is a request for an explanation (two copies would leave two boundary copies of `Σ`), not a
claim, and it is not formalised.

`main` is the affirmative reading, that it can happen: there are a connected non-compact manifold
`V` and a closed, two-sided, non-separating hypersurface `Σ ⊆ V` such that the manifold `Ṽ` obtained
by cutting `V` along `Σ` is compact. The expected answer is no, so a solution is a disproof.

## Conventions

* **The cut.** Mathlib has no cutting of manifolds, so it is built below by the standard
  construction: `Ṽ` is `V ∖ Σ` with a closed half collar glued on each side of `Σ` (see `CutSpace`).
  Its boundary is two copies of `Σ`, and `V` is the quotient of `Ṽ` that identifies them.
* **Dimension.** `V` has dimension `n + 1` and `Σ` has dimension `n`, with `n` an arbitrary natural
  number. The question is the case `n = 2` (a surface in a 3-manifold). A witness for `n = 2` is a
  witness of `main`, so refuting `main` settles the asked case, and every other dimension as well.
* **Topological category.** Manifolds are topological manifolds: Hausdorff, second countable, with
  an atlas modelled on `EuclideanSpace ℝ (Fin d)` (so without boundary). The source is smooth. A
  smooth setup is a setup here, because a smooth two-sided closed hypersurface has a tubular
  neighbourhood, which is a bicollar, and the smooth cut has the same underlying space. Trapped is a
  condition on the geometry of `Σ`; it plays no role in this topological question and is omitted,
  which only enlarges the class of examples that `main` allows.
* **Closed surface.** `Σ` is the image of `s ↦ τ (s, 0)`, where `S` is a nonempty compact Hausdorff
  `n`-manifold without boundary (not required to be connected).
* **Two-sided.** `Σ` has a bicollar: `τ : S × ℝ → V` is an open embedding. A collar parameter in
  `ℝ` is the same as one in `(-1, 1)`. The bicollar is part of the data; up to homeomorphism the
  cut does not depend on it.
* **Non-separating.** `V ∖ Σ` is connected, and `V` is connected.
* **Compactness.** `CompactSpace`, where `Ṽ` carries the quotient topology.
-/

namespace OMA.S_mo_349727

/-- The hypersurface `Σ ⊆ V` of a bicollar `τ : S × ℝ → V`: the image of `S × {0}`. -/
def hypersurface {V S : Type} (τ : S × ℝ → V) : Set V :=
  Set.range fun s : S => τ (s, 0)

/-- The points of the cut before gluing: `V ∖ Σ`, the closed left collar `S × (-∞, 0]` and the
closed right collar `S × [0, ∞)`, as a disjoint union. -/
abbrev CutPre {V S : Type} (τ : S × ℝ → V) : Type :=
  {v : V // v ∉ hypersurface τ} ⊕ (S × Set.Iic (0 : ℝ)) ⊕ (S × Set.Ici (0 : ℝ))

/-- The gluing relation: a collar point `(s, t)`, in the left collar (`t ≤ 0`) or in the right
collar (`t ≥ 0`), is glued to the point `τ (s, t)` of `V ∖ Σ`. No point of `V ∖ Σ` has the form
`τ (s, 0)`, so the boundary points `(s, 0)` of the two collars are glued to nothing: they are the
two copies of `Σ` in the boundary of the cut. -/
def CutRel {V S : Type} (τ : S × ℝ → V) : CutPre τ → CutPre τ → Prop
  | Sum.inr (Sum.inl (s, t)), Sum.inl v => v.1 = τ (s, t.1)
  | Sum.inr (Sum.inr (s, t)), Sum.inl v => v.1 = τ (s, t.1)
  | _, _ => False

/-- The cut `Ṽ` of `V` along `Σ`: the quotient of `CutPre τ` by the gluing relation `CutRel τ`.
Its topology is the quotient topology of the disjoint union topology on `CutPre τ`. -/
abbrev CutSpace {V S : Type} (τ : S × ℝ → V) : Type :=
  Quot (CutRel τ)

/-- Can it happen that the cut `Ṽ` is compact although `V` is not? This is the affirmative reading
of the question. -/
theorem main :
    ∃ (n : ℕ) (V : Type) (_ : TopologicalSpace V)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) V)
      (S : Type) (_ : TopologicalSpace S)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) S)
      (τ : S × ℝ → V),
      -- `V` is a connected, non-compact manifold of dimension `n + 1`
      (T2Space V ∧ SecondCountableTopology V ∧ ConnectedSpace V ∧ ¬ CompactSpace V) ∧
      -- `S` is a nonempty closed manifold of dimension `n`, which `τ` embeds in `V` as `Σ`
      (T2Space S ∧ CompactSpace S ∧ Nonempty S) ∧
      -- `Σ` is two-sided (`τ` is a bicollar) and non-separating
      Topology.IsOpenEmbedding τ ∧ IsConnected ((hypersurface τ)ᶜ) ∧
      -- the cut `Ṽ` of `V` along `Σ` is compact
      CompactSpace (CutSpace τ) := by
  sorry

end OMA.S_mo_349727
