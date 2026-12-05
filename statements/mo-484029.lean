import Mathlib

/-! Given a metric space X, is there a natural way to view the quasi-isometry group QI(X) as a topological group?
https://mathoverflow.net/questions/484029 -/

namespace OMA.S_mo_484029

universe u

def BoundedDist {X : Type u} [MetricSpace X] (f g : X → X) : Prop :=
  ∃ C : ℝ, ∀ x, dist (f x) (g x) ≤ C

structure CoarseMap (X : Type u) [MetricSpace X] where
  toFun : X → X
  bound : ∃ A B : ℝ, 0 ≤ A ∧ ∀ x y, dist (toFun x) (toFun y) ≤ A * dist x y + B

instance {X : Type u} [MetricSpace X] : Monoid (CoarseMap X) where
  one := ⟨id, 1, 0, by norm_num, by simp⟩
  mul f g := ⟨f.toFun ∘ g.toFun, by
    obtain ⟨A, B, hA, hf⟩ := f.bound
    obtain ⟨D, E, hD, hg⟩ := g.bound
    refine ⟨A * D, A * E + B, mul_nonneg hA hD, fun x y => ?_⟩
    calc
      dist (f.toFun (g.toFun x)) (f.toFun (g.toFun y)) ≤ A * dist (g.toFun x) (g.toFun y) + B := hf _ _
      _ ≤ A * (D * dist x y + E) + B := add_le_add (mul_le_mul_of_nonneg_left (hg x y) hA) le_rfl
      _ = A * D * dist x y + (A * E + B) := by ring⟩
  one_mul := by intro f; cases f; rfl
  mul_one := by intro f; cases f; rfl
  mul_assoc := by intros; rfl

def coarseCon (X : Type u) [MetricSpace X] : Con (CoarseMap X) where
  r f g := BoundedDist f.toFun g.toFun
  iseqv := ⟨fun f => ⟨0, by simp⟩,
    fun ⟨C, h⟩ => ⟨C, fun x => (dist_comm _ _).trans_le (h x)⟩,
    fun ⟨C, h⟩ ⟨D, k⟩ => ⟨C + D, fun x => (dist_triangle _ _ _).trans (add_le_add (h x) (k x))⟩⟩
  mul' := by
    intro f g p q h k
    obtain ⟨C, h⟩ := h
    obtain ⟨D, k⟩ := k
    obtain ⟨A, B, hA, hf⟩ := f.bound
    refine ⟨(A * D + B) + C, fun x => ?_⟩
    change dist (f.toFun (p.toFun x)) (g.toFun (q.toFun x)) ≤ _
    exact (dist_triangle _ (f.toFun (q.toFun x)) _).trans
      (add_le_add ((hf _ _).trans (add_le_add (mul_le_mul_of_nonneg_left (k x) hA) le_rfl)) (h _))

/-- Quasi-isometries modulo bounded distance, realized as the invertible classes
of large-scale Lipschitz maps. Invertibility is existence of a large-scale Lipschitz
coarse inverse, with both composites at bounded distance from the identity. -/
abbrev QI (X : Type u) [MetricSpace X] := ((coarseCon X).Quotient)ˣ

structure FiniteTarget (G : Type u) [Group G] where
  H : Type u
  instGroup : Group H
  finite : Finite H
  hom : @MonoidHom G H inferInstance instGroup.toMulOneClass.toMulOne

def profinite (G : Type u) [Group G] : TopologicalSpace G :=
  ⨅ (q : FiniteTarget G), TopologicalSpace.induced q.hom (⊥ : TopologicalSpace q.H)

/-- The finite-quotient topology gives a canonical topological group structure:
it is initial for all maps to discrete finite groups and is preserved by group
isomorphisms, in particular the identifications of quasi-isometry groups. -/
theorem main :
    (∀ (X : Type u) [MetricSpace X], @IsTopologicalGroup (QI X) (profinite (QI X)) inferInstance) ∧
    (∀ (G H : Type u) [Group G] [Group H] (f : G →* H),
      @Continuous G H (profinite G) (profinite H) f) := by sorry

end OMA.S_mo_484029
