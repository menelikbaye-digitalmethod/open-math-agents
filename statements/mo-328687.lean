import Mathlib

/-!
Source: https://mathoverflow.net/questions/328687
Credit: @joaonevess

Given $m$ convex polytopes with $v$ vertices and $h$ hyperplane
inequalities each in $\mathbb R^t$, the question asks:
“are there operations on these polytopes that combine then to give
an $v^{\Omega(m)}$ vertex convex polytope describable by $O(hvm)$
hyperplane inequalities in $T=\mathbb R^{O(tm)}$ such that a point in
$T=\mathbb R^{O(tm)}$ is in the new polytope implies its decomposition
was in each of the $m$ polytopes?”

Real coordinate vectors are indexed by Fin. A convex polytope is the
nonempty convex hull of a finite set, and its vertices are its extreme
points. Hyperplane inequalities are closed affine halfspace conditions.
A decomposition means the coordinate blocks of the injective linear
realization of the direct sum of m copies of the input space. The
asymptotic bounds give uniform constants and a threshold for m.

The posted answer proposes the hull of orthogonal copies, which gives
an additive count. The Cartesian product gives the requested bounds:
it has exactly v to the power m vertices and uses m times h
inequalities in dimension m times t. Each point uses its input blocks.
-/

namespace OMA.S_mo_328687

open Set Topology

abbrev Vec (d : ℕ) := Fin d → ℝ

def Polytope {d : ℕ} (S : Set (Vec d)) : Prop :=
  S.Nonempty ∧ ∃ V : Finset (Vec d), S = convexHull ℝ (V : Set (Vec d))

def HalfspaceDescription {d : ℕ} (S : Set (Vec d)) (h : ℕ) : Prop :=
  ∃ a : Fin h → (Vec d →ₗ[ℝ] ℝ), ∃ b : Fin h → ℝ,
    S = {x | ∀ j, a j x ≤ b j}

theorem main :
    ∃ (c : ℝ) (A B m₀ : ℕ), 0 < c ∧ 0 < A ∧ 0 < B ∧
      ∀ (m t v h : ℕ), m₀ ≤ m → 0 < v →
        ∀ P : Fin m → Set (Vec t),
          (∀ i, Polytope (P i) ∧ ((P i).extremePoints ℝ).encard = v ∧
            HalfspaceDescription (P i) h) →
          ∃ (d q : ℕ) (Q : Set (Vec d))
            (assemble : (Fin m → Vec t) →ₗ[ℝ] Vec d),
            d ≤ B * t * m ∧ q ≤ A * h * v * m ∧
            Polytope Q ∧ HalfspaceDescription Q q ∧
            (v : ℝ) ^ (c * (m : ℝ)) ≤ ((Q.extremePoints ℝ).ncard : ℝ) ∧
            Function.Injective assemble ∧
            ∀ x ∈ Q, ∃ y : Fin m → Vec t, assemble y = x ∧ ∀ i, y i ∈ P i
    := by
  sorry

end OMA.S_mo_328687
