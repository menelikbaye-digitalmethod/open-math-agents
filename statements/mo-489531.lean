import Mathlib

open Set Filter
open scoped Topology

namespace OMA.S_mo_489531

universe u

/-- Time differentiation on the nonnegative half-line, in the topology of the
space of smooth forms (the difference quotient does not require a norm). -/
def TimeDeriv {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (u : ℝ → V) (t : ℝ) (v : V) : Prop :=
  Tendsto (fun s : ℝ => (s - t)⁻¹ • (u s - u t))
    (𝓝[Set.Ici 0 \ {t}] t) (𝓝 v)

/-- The Hodge Laplacian `dδ + δd`; the term through degree −1 is zero. -/
def lap {E : ℕ → Type*} [∀ k, AddCommGroup (E k)] [∀ k, Module ℝ (E k)]
    [∀ k, TopologicalSpace (E k)] [∀ k, IsTopologicalAddGroup (E k)]
    (d : ∀ k, E k →L[ℝ] E (k+1)) (δ : ∀ k, E (k+1) →L[ℝ] E k) :
    ∀ k, E k →L[ℝ] E k
  | 0 => (δ 0).comp (d 0)
  | k+1 => (d k).comp (δ k) + (δ (k+1)).comp (d (k+1))

/-- A solution of the heat equation with a specified initial form. -/
def Solves {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (D : V →L[ℝ] V) (a : V) (u : ℝ → V) : Prop :=
  u 0 = a ∧ ∀ t ≥ 0, TimeDeriv u t (-D (u t))

/-- Hodge Theorem via heat flow (commutation lemma),
https://mathoverflow.net/questions/489531.

The lemma is stated on the graded spaces of smooth forms via their operator
interface: `d` is exterior differentiation, `δ` is its codifferential, and
`lap d δ` is the Hodge Laplacian. In the smooth topology these are continuous
linear operators. As in the question, existence and uniqueness for the heat
initial value problem are inputs, not conclusions of the lemma. Values of
trajectories at negative times are ignored. -/
theorem main : ∀ (E : ℕ → Type u) [∀ k, AddCommGroup (E k)] [∀ k, Module ℝ (E k)]
    [∀ k, TopologicalSpace (E k)] [∀ k, IsTopologicalAddGroup (E k)]
    (d : ∀ k, E k →L[ℝ] E (k+1)) (δ : ∀ k, E (k+1) →L[ℝ] E k),
    (∀ k x, d (k+1) (d k x) = 0) →
    ∀ (H : ∀ k, ℝ → E k → E k),
    (∀ k a, Solves (lap d δ k) a (fun t => H k t a)) →
    (∀ k (a : E k) u v,
      Solves (lap d δ k) a u → Solves (lap d δ k) a v → Set.EqOn u v (Set.Ici 0)) →
    ∀ k (a : E k) (t : ℝ), 0 ≤ t →
      d k (H k t a) = H (k+1) t (d k a) ∧
      lap d δ k (H k t a) = H k t (lap d δ k a) := by sorry

end OMA.S_mo_489531
