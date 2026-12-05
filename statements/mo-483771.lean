import Mathlib

namespace OMA.S_mo_483771

open TensorProduct

section

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- A symmetric multilinear map descends to Mathlib's symmetric tensor power. -/
noncomputable def liftSymmetric {n : ℕ}
    (f : MultilinearMap ℂ (fun _ : Fin n => V) W)
    (hf : ∀ (e : Equiv.Perm (Fin n)) (v : Fin n → V), f (v ∘ e) = f v) :
    SymmetricPower ℂ (Fin n) V →ₗ[ℂ] W := by
  let l := PiTensorProduct.lift f
  let l' := AddCon.lift (addConGen (SymmetricPower.Rel ℂ (Fin n) V)) l.toAddMonoidHom (by
    intro x y h
    induction h with
    | of x y h =>
      cases h with
      | perm e v =>
        change l (PiTensorProduct.tprod ℂ v) = l (PiTensorProduct.tprod ℂ (v ∘ e))
        simpa [l, PiTensorProduct.lift.tprod] using (hf e v).symm
    | refl => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    | @add x₁ y₁ x₂ y₂ _ _ ih₁ ih₂ =>
      change l (x₁ + x₂) = l (y₁ + y₂)
      change l x₁ = l y₁ at ih₁
      change l x₂ = l y₂ at ih₂
      rw [map_add, map_add, ih₁, ih₂])
  refine { __ := l', map_smul' := ?_ }
  intro r x
  induction x using AddCon.induction_on with
  | _ z => exact l.map_smul r z

/-- The action on the symmetric power applies the representation to each tensor factor. -/
noncomputable def symmetricPower {G : Type*} [Group G] (ρ : Representation ℂ G V) (n : ℕ) :
    Representation ℂ G (SymmetricPower ℂ (Fin n) V) := by
  let action (g : G) := liftSymmetric
    ((SymmetricPower.tprod ℂ).compLinearMap (fun _ : Fin n => ρ g))
    (fun e v => SymmetricPower.tprod_equiv e (fun i => ρ g (v i)))
  have haction (g : G) (v : Fin n → V) :
      action g (SymmetricPower.tprod ℂ v) = SymmetricPower.tprod ℂ (fun i => ρ g (v i)) := by
    exact PiTensorProduct.lift.tprod (φ :=
      (SymmetricPower.tprod ℂ).compLinearMap (fun _ : Fin n => ρ g)) v
  have extPower (f h : SymmetricPower ℂ (Fin n) V →ₗ[ℂ] SymmetricPower ℂ (Fin n) V)
      (he : ∀ v, f (SymmetricPower.tprod ℂ v) = h (SymmetricPower.tprod ℂ v)) : f = h := by
    have hh : f.comp (SymmetricPower.mk ℂ (Fin n) V) =
        h.comp (SymmetricPower.mk ℂ (Fin n) V) :=
      PiTensorProduct.ext (MultilinearMap.ext he)
    ext x
    obtain ⟨y, rfl⟩ := LinearMap.range_eq_top.mp (SymmetricPower.range_mk ℂ (Fin n) V) x
    exact LinearMap.congr_fun hh y
  refine { toFun := action, map_one' := ?_, map_mul' := ?_ }
  · apply extPower
    intro v
    rw [haction]
    simp
  · intro g h
    apply extPower
    intro v
    change action (g * h) (SymmetricPower.tprod ℂ v) =
      action g (action h (SymmetricPower.tprod ℂ v))
    rw [haction, haction, haction, map_mul]
    rfl

end

/-- The identified claim of MathOverflow question 483771. For every finite group, each
irreducible complex representation embeds equivariantly into some symmetric power of any
faithful complex representation. The action is induced on the symmetric tensor quotient,
and degree zero is included. -/
theorem main :
    ∀ {G V W : Type*} [Group G] [Finite G]
      [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
      (ρ : Representation ℂ G V), Function.Injective ρ →
      ∀ (σ : Representation ℂ G W) [Representation.IsIrreducible σ],
      ∃ (n : ℕ) (f : Representation.IntertwiningMap σ (symmetricPower ρ n)),
        Function.Injective f := by
  sorry

end OMA.S_mo_483771
