import Mathlib

/-!
# Open subgroups of the etale fundamental group of `P^1_ℚ ∖ {0, ∞}`

Source: https://mathoverflow.net/questions/158896

Let `G` be the etale fundamental group of `P^1_ℚ ∖ {0, ∞} = 𝔾_{m,ℚ}`. As recalled in the question,
`G` is the semidirect product `Ẑ(1) ⋊ Gal_ℚ`, where `Gal_ℚ` acts on `Ẑ(1)` in the natural
(cyclotomic) way. The question asks whether every open subgroup `H` of `G` splits as a semidirect
product of `Ẑ(1)` by `Gal_K` for some finite extension `K` of `ℚ`. The answer on MathOverflow
sketches why it does: the image of `H` in `Gal_ℚ` is some `Gal_K`, and `H` turns out to be
isomorphic to `π_1^et(𝔾_{m,K}) = Ẑ(1) ⋊ Gal_K`. The question is a yes/no question, so `main`
states the claim itself.

Conventions.
* `Qbar` is `AlgebraicClosure ℚ`, and `Gal_ℚ` is the group `Qbar ≃ₐ[ℚ] Qbar` with its Krull
  topology (Mathlib instance).
* `Ẑ(1) = lim μ_n(Qbar)` is modelled as the group `Hom(ℚ/ℤ, Qbarˣ)`. A homomorphism `f` matches
  the compatible system of roots of unity `ζ_n = f (1/n)`. The topology is pointwise convergence,
  with `Qbar` discrete; this is the inverse limit topology. `Gal_ℚ` acts by `σ • f = σ ∘ f`, which
  is the cyclotomic action.
* `G = Ẑ(1) ⋊ Gal_ℚ` is the Mathlib `SemidirectProduct`, with the product topology on the
  underlying pairs `(left, right)`.
* A finite extension `K` of `ℚ` is an intermediate field `ℚ ⊆ K ⊆ Qbar` of finite degree, and
  `Gal_K` is its fixing subgroup, with the action of `Gal_ℚ` restricted to it.
* For `H` to split as a semidirect product of `Ẑ(1)` by `Gal_K` we ask for an isomorphism of
  topological groups `Ẑ(1) ⋊ Gal_K ≃ₜ* H` that respects the projections to `Gal_ℚ`. So
  `H → Gal_ℚ` has image `Gal_K`, and the extension `1 → H ∩ Ẑ(1) → H → Gal_K → 1` is the split
  extension `Ẑ(1) ⋊ Gal_K` with its natural action.
-/

namespace OMA.S_mo_158896

/-- An algebraic closure of `ℚ`. -/
abbrev Qbar : Type := AlgebraicClosure ℚ

/-- `ℚ / ℤ`. -/
abbrev QmodZ : Type := ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)

/-- `Ẑ(1) = Hom(ℚ/ℤ, Qbarˣ)`, i.e. compatible systems of roots of unity in `Qbar`. -/
abbrev Zhat1 : Type := Multiplicative QmodZ →* Qbarˣ

/-- Topology of pointwise convergence on `Ẑ(1)`, with `Qbar` discrete. -/
noncomputable instance : TopologicalSpace Zhat1 :=
  TopologicalSpace.induced (fun f x => ((f x : Qbarˣ) : Qbar))
    (@Pi.topologicalSpace (Multiplicative QmodZ) (fun _ => Qbar) (fun _ => ⊥))

/-- The natural action of `Gal_ℚ` on `Ẑ(1)`: `σ • f = σ ∘ f`. -/
noncomputable def galAct : (Qbar ≃ₐ[ℚ] Qbar) →* MulAut Zhat1 where
  toFun σ :=
    { toFun := fun f => (Units.map (σ : Qbar →* Qbar)).comp f
      invFun := fun f => (Units.map (σ.symm : Qbar →* Qbar)).comp f
      left_inv := fun f => by ext x; simp
      right_inv := fun f => by ext x; simp
      map_mul' := fun f g => by ext x; simp }
  map_one' := by ext f x; simp
  map_mul' := fun σ τ => by ext f x; simp

/-- Product topology on a semidirect product, through the pairs `(left, right)`. -/
instance {N H : Type} [Group N] [Group H] [TopologicalSpace N] [TopologicalSpace H]
    (φ : H →* MulAut N) : TopologicalSpace (N ⋊[φ] H) :=
  TopologicalSpace.induced (fun x => (x.left, x.right)) inferInstance

/-- `G = π_1^et(𝔾_{m,ℚ}) = Ẑ(1) ⋊ Gal_ℚ`. -/
abbrev G : Type := Zhat1 ⋊[galAct] (Qbar ≃ₐ[ℚ] Qbar)

/-- The action of `Gal_K` on `Ẑ(1)`, restricted from `Gal_ℚ`. -/
noncomputable abbrev galActK (K : IntermediateField ℚ Qbar) : K.fixingSubgroup →* MulAut Zhat1 :=
  galAct.comp K.fixingSubgroup.subtype

/-- Every open subgroup `H` of `G` is isomorphic, as a topological group and compatibly with the
projections to `Gal_ℚ`, to `Ẑ(1) ⋊ Gal_K` for some finite extension `K` of `ℚ`. -/
theorem main : ∀ H : Subgroup G, IsOpen (H : Set G) →
    ∃ K : IntermediateField ℚ Qbar, FiniteDimensional ℚ K ∧
      ∃ e : (Zhat1 ⋊[galActK K] K.fixingSubgroup) ≃ₜ* H,
        ∀ x, ((e x : G)).right = (x.right : Qbar ≃ₐ[ℚ] Qbar) := by
  sorry

end OMA.S_mo_158896
