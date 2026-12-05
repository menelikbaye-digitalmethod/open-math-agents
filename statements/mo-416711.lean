import Mathlib

namespace OMA.S_mo_416711

open scoped RestrictedProduct WithZero NumberField

noncomputable section

variable (K : Type) [Field K]

/-- Over a finite constant field the places are precisely the normalized discrete valuations. -/
abbrev Place := {v : Valuation K ℤᵐ⁰ // Function.Surjective v}

variable {K}

/-- The inclusion of global units into the multiplicative group of a completion. -/
def localMap (v : Place K) : Kˣ →* v.val.Completionˣ :=
  Units.map (UniformSpace.Completion.coeRingHom.comp
    (WithVal.equiv v.val).symm.toRingHom).toMonoidHom

/-- The local units are the elements of valuation one. -/
def localUnits (v : Place K) : Subgroup v.val.Completionˣ where
  carrier := {x | Valued.v (x.val) = (1 : ℤᵐ⁰)}
  one_mem' := by simp
  mul_mem' := by
    rintro a b ha hb
    change Valued.v (a.val * b.val) = 1
    rw [map_mul, ha, hb, one_mul]
  inv_mem' := by
    rintro a ha
    change Valued.v (↑a⁻¹ : v.val.Completion) = 1
    rw [Units.val_inv_eq_inv_val, map_inv₀, ha, inv_one]

instance (K : Type) [Field K] : Fact (∀ v : Place K, IsOpen (localUnits v : Set v.val.Completionˣ)) where
  out v := by
    apply IsOpen.preimage (f := fun x : v.val.Completionˣ => x.val) Units.continuous_val
      (t := {y : v.val.Completion | Valued.v y = (1 : ℤᵐ⁰)})
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    change Valued.v x = (1 : ℤᵐ⁰) at hx
    simpa only [hx] using Valued.locally_const (hx.trans_ne one_ne_zero)

variable (K)

/-- The restricted product of the local multiplicative groups over all function-field places. -/
def Ideles := Πʳ v : Place K, [v.val.Completionˣ, localUnits v]
deriving CommGroup, TopologicalSpace, IsTopologicalGroup

/-- An idèle is principal if its coordinates are all the images of the same global unit. -/
def principal : Subgroup (Ideles K) :=
  ((MonoidHom.pi (fun v : Place K => localMap v)).range).comap
    (RestrictedProduct.coeMonoidHom ..)

/-- The quotient map exhibits the quotient by the identity component as the topological
profinite completion when the quotient is profinite and has the universal property for
continuous homomorphisms into finite discrete groups. -/
def componentQuotientIsCompletion (C : Type) [CommGroup C] [TopologicalSpace C]
    [IsTopologicalGroup C] : Prop :=
  let N := Subgroup.connectedComponentOfOne C
  CompactSpace (C ⧸ N) ∧ T2Space (C ⧸ N) ∧ TotallyDisconnectedSpace (C ⧸ N) ∧
    ∀ (D : Type) [Group D] [Finite D] [TopologicalSpace D] [DiscreteTopology D]
      (f : C →ₜ* D), ∃! g : (C ⧸ N) →ₜ* D, ∀ c, g (QuotientGroup.mk c) = f c

/-- MathOverflow 416711 asks whether the profinite completion of the idèle class group
is canonically its quotient by the identity component. The two clauses cover number fields
and finite extensions of rational function fields over finite fields. The question's
surjectivity premise for the uncompleted Artin map fails in the function-field case. -/
theorem main :
    (∀ (K : Type) [Field K] [NumberField K],
      componentQuotientIsCompletion ((NumberField.AdeleRing (𝓞 K) K)ˣ ⧸
        (Units.map (algebraMap K (NumberField.AdeleRing (𝓞 K) K)).toMonoidHom).range)) ∧
    (∀ (F K : Type) [Field F] [Finite F] [Field K] [Algebra (RatFunc F) K]
      [FunctionField F K], componentQuotientIsCompletion (Ideles K ⧸ principal K)) := by
  sorry

end

end OMA.S_mo_416711
