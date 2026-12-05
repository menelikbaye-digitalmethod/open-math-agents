import Mathlib
/-! # Equivalence of Hirsch and Wall strong topologies
https://mathoverflow.net/questions/409220

Atlas formulation: `J` is the total jet space, `jet` the jet extension, and `c` the jet coordinate charts (with the product metric on all coordinate entries). Restricting a source chart to `U` restricts its jet chart by the base projection. -/
namespace OMA.S_mo_409220
open Set
universe u
structure Estimates (M J E : Type u) [TopologicalSpace M] [TopologicalSpace J] [MetricSpace E] (C : Set (OpenPartialHomeomorph J E)) (s : M → J) where
  I : Type u
  U : I → Set M
  K : I → Set M
  c : I → OpenPartialHomeomorph J E
  e : I → ℝ
  chart : ∀ i, c i ∈ C
  pos : ∀ i, 0 < e i
  op : ∀ i, IsOpen (U i)
  lf : LocallyFinite U
  comp : ∀ i, IsCompact (K i)
  sub : ∀ i, K i ⊆ U i
  src : ∀ i x, x ∈ K i → s x ∈ (c i).source

def Estimates.test {M J E : Type u} [TopologicalSpace M] [TopologicalSpace J] [MetricSpace E] {C : Set (OpenPartialHomeomorph J E)} {s : M → J} (a : Estimates M J E C s) (t : M → J) : Prop := ∀ i x, x ∈ a.K i → t x ∈ (a.c i).source ∧ dist (a.c i (t x)) (a.c i (s x)) < a.e i

theorem main : ∀ {M J E F : Type u} [TopologicalSpace M] [T2Space M] [LocallyCompactSpace M] [ParacompactSpace M] [TopologicalSpace J] [MetricSpace E] (C : Set (OpenPartialHomeomorph J E)) (_ : ∀ z : J, ∃ c ∈ C, z ∈ c.source) (jet : F → M → J) (_ : ∀ f, Continuous (jet f)) (S : Set F),
 (∀ f ∈ S, ∃ a : Estimates M J E C (jet f), ∀ g, a.test (jet g) → g ∈ S) ↔
 (∀ f ∈ S, ∃ W : Set (M × J), IsOpen W ∧ (∀ x, (x, jet f x) ∈ W) ∧ ∀ g, (∀ x, (x, jet g x) ∈ W) → g ∈ S) := by sorry
end OMA.S_mo_409220
