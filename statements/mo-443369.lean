import Mathlib.Data.Nat.Prime.Defs
import Mathlib.GroupTheory.PGroup
import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology

/-!
# Just-infinite quotients of pro-p groups that are linear over a complete Noetherian local ring

Source: https://mathoverflow.net/questions/443369

Let G be an infinite (topologically) finitely generated pro-p group which is linear over some
complete Noetherian local ring R (meaning G embeds continuously into GL_n(R) for some n, where R
carries its m-adic topology), and let H be a just-infinite quotient of G. The question asks
whether H is also linear over R.
-/

namespace OMA.S_mo_443369

/-- A topological group G is a pro-p group if it is profinite (compact, Hausdorff, totally
disconnected topological group) and every quotient by an open normal subgroup is a p-group. -/
def IsProPGroup (p : ℕ) (G : Type*) [Group G] [TopologicalSpace G] : Prop :=
  IsTopologicalGroup G ∧ CompactSpace G ∧ T2Space G ∧ TotallyDisconnectedSpace G ∧
    ∀ (N : Subgroup G) [N.Normal], IsOpen (N : Set G) → IsPGroup p (G ⧸ N)

/-- A topological group G is topologically finitely generated if it has a dense finitely generated
subgroup. -/
def IsTopFinitelyGenerated (G : Type*) [Group G] [TopologicalSpace G] : Prop :=
  ∃ S : Finset G, Dense (Subgroup.closure (S : Set G) : Set G)

/-- A topological group H is just-infinite if it is infinite and every proper continuous quotient
(quotient by a nontrivial closed normal subgroup) is finite. -/
def IsJustInfinite (H : Type*) [Group H] [TopologicalSpace H] : Prop :=
  Infinite H ∧ ∀ (N : Subgroup H) [N.Normal], IsClosed (N : Set H) → N ≠ ⊥ → Finite (H ⧸ N)

/-- A topological group G is linear over a local ring R if there exists n and a continuous
injective group homomorphism from G into GL_n(R), where R is equipped with its maximal-ideal
adic topology. -/
def IsLinearOver (G : Type*) [Group G] [TopologicalSpace G]
    (R : Type*) [CommRing R] [IsLocalRing R] : Prop :=
  letI : TopologicalSpace R := (IsLocalRing.maximalIdeal R).adicTopology
  ∃ (n : ℕ) (f : G →ₜ* Matrix.GeneralLinearGroup (Fin n) R), Function.Injective f

theorem main :
    ∀ (p : ℕ), p.Prime →
    ∀ (G : Type) [Group G] [TopologicalSpace G],
      IsProPGroup p G →
      Infinite G →
      IsTopFinitelyGenerated G →
      ∀ (R : Type) [CommRing R] [IsNoetherianRing R] [IsLocalRing R],
        IsAdicComplete (IsLocalRing.maximalIdeal R) R →
        IsLinearOver G R →
        ∀ (K : Subgroup G) [K.Normal],
          IsClosed (K : Set G) →
          IsJustInfinite (G ⧸ K) →
          IsLinearOver (G ⧸ K) R := by
  sorry

end OMA.S_mo_443369
