import Mathlib.GroupTheory.Coset.Defs
import Mathlib.RepresentationTheory.Intertwining

namespace OMA.S_arxiv_2009_14400

variable {R G V W : Type*} [CommRing R] [Group G]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

/-- Equivariant maps from V tensored with the coset permutation module, specified
on the permutation basis. Each coset indexes one copy of V. -/
def CosetMaps (H : Subgroup G) (ρ : Representation R G V)
    (σ : Representation R G W) : Submodule R (G ⧸ H → (V →ₗ[R] W)) where
  carrier := {f | ∀ (g t : G) (x : V),
    f (QuotientGroup.mk (g * t)) (ρ g x) = σ g (f (QuotientGroup.mk t) x)}
  zero_mem' := by simp
  add_mem' := by
    intro f k hf hk g t x
    change f _ _ + k _ _ = σ g (f _ _ + k _ _)
    rw [map_add, hf, hk]
  smul_mem' := by
    intro c f hf g t x
    change c • f _ _ = σ g (c • f _ _)
    rw [map_smul, hf]

/-- Proposition 6.3(1), in its representation-theoretic form. Restriction to
the identity coset recovers the map for the subgroup. -/
theorem main : ∀ {R G V W : Type*} [CommRing R] [Group G]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (H : Subgroup G) (ρ : Representation R G V) (σ : Representation R G W),
    ∃ e : (Representation.IntertwiningMap (ρ.comp H.subtype) (σ.comp H.subtype)) ≃ₗ[R] CosetMaps H ρ σ,
      ∀ f x, (e f).1 (QuotientGroup.mk (1 : G)) x = f x := by sorry

end OMA.S_arxiv_2009_14400
