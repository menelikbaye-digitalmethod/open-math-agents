import Mathlib

/-!
# Monge–Ampère comparison with discontinuous boundary data

Source: https://mathoverflow.net/questions/500073 (Annemarie Kästner, 2025-09-07; CC BY-SA).
Credit: @Toolbloxindex

Let $u$, $v$ be convex functions on an open and bounded set $\Omega$ such that their lower
semi-continuous envelopes satisfy $u_*\le v_*$ on the boundary and their Monge–Ampère
measures satisfy $\mu_u\ge \mu_v$ in $\Omega$. Does it imply that $u\le v$?

Conventions: The ambient space is Mathlib's real Euclidean space indexed by `Fin n` for
an arbitrary positive natural number `n`. The real-valued functions are represented
on the ambient space and are used only on `Ω`. Mathlib's `ConvexOn` uses the usual
convex-domain convention. The boundary is the topological frontier. The lower
semi-continuous envelope there is the extended-real limit inferior along `Ω`, with
infinite values allowed. The Alexandrov Monge–Ampère mass of a Borel subset of
`Ω` is the Lebesgue volume of its subgradient image, using supporting affine
functions tested on all of `Ω`. Measure dominance is tested on all such subsets,
with masses in the extended nonnegative reals. The conclusion is pointwise on `Ω`.

Not stated here: The question's remark on inclusion of subgradient images under equal
boundary envelopes and interior ordering, and its suggested comparison argument under
finite total mass.
-/

namespace OMA.S_mo_500073

open Filter MeasureTheory Set
open scoped ENNReal Topology

variable {n : ℕ}

/-- The extended-real lower limit obtained by approaching a point through the domain. -/
noncomputable def lowerEnvelope (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : EReal :=
  Filter.liminf (fun y => (u y : EReal)) (𝓝[Ω] x)

/-- The Lebesgue volume of the subgradients at points in the indicated subset of the domain. -/
noncomputable def mongeAmpereMass (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (s : Set (EuclideanSpace ℝ (Fin n))) : ℝ≥0∞ :=
  volume {p : EuclideanSpace ℝ (Fin n) |
    ∃ x ∈ s ∩ Ω, ∀ y ∈ Ω, u x + inner ℝ p (y - x) ≤ u y}

theorem main :
    ∀ (n : ℕ) (_ : 0 < n) (Ω : Set (EuclideanSpace ℝ (Fin n)))
      (u v : EuclideanSpace ℝ (Fin n) → ℝ),
      (IsOpen Ω → Bornology.IsBounded Ω → ConvexOn ℝ Ω u → ConvexOn ℝ Ω v →
        (∀ x ∈ frontier Ω, lowerEnvelope Ω u x ≤ lowerEnvelope Ω v x) →
        (∀ s : Set (EuclideanSpace ℝ (Fin n)), (MeasurableSet s → s ⊆ Ω →
          mongeAmpereMass Ω v s ≤ mongeAmpereMass Ω u s)) →
        (∀ x ∈ Ω, u x ≤ v x)) := by sorry

end OMA.S_mo_500073
