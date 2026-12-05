import OMAStatements.S_mo_321713

/-!
Take `H = ℂ[G]`, the group algebra of the group with two elements. It is not `ℂ`, since the basis
element of the non-trivial group element is not a scalar.

Let `d` be a coderivation and `y = d g` for a basis element `g`. Since `Δ g = g ⊗ g`, the
coderivation identity reads `Δ y = y ⊗ g + g ⊗ y`. Evaluating the functional `a ⊗ b ↦ a_h b_h`
(product of the coefficients at `h`), whose composite with `Δ` is the coefficient at `h`, gives
`y_h = 2 [g = h] y_h`, hence `y_h = 0` for every `h`. So `d` vanishes on the basis.
-/

namespace MO321713

open OMA.S_mo_321713 TensorProduct

/-- The group with two elements. -/
abbrev G := Multiplicative (ZMod 2)

/-- Its complex group algebra. -/
abbrev H := MonoidAlgebra ℂ G

/-- The coefficient at `h`, as a linear functional. -/
noncomputable def cf (h : G) : H →ₗ[ℂ] ℂ :=
  (Finsupp.lapply h) ∘ₗ (MonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap

theorem cf_apply (h : G) (x : H) : cf h x = x.coeff h := rfl

theorem cf_single (h m : G) (r : ℂ) :
    cf h (MonoidAlgebra.single m r) = if m = h then r else 0 := by
  rw [cf_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply]

/-- The functional `a ⊗ b ↦ a_h * b_h`. -/
noncomputable def psi (h : G) : H ⊗[ℂ] H →ₗ[ℂ] ℂ :=
  TensorProduct.lift ((LinearMap.mul ℂ ℂ).compl₁₂ (cf h) (cf h))

theorem psi_tmul (h : G) (a b : H) : psi h (a ⊗ₜ[ℂ] b) = cf h a * cf h b := rfl

theorem comul_single (m : G) (r : ℂ) :
    Coalgebra.comul (R := ℂ) (MonoidAlgebra.single m r : H)
      = (MonoidAlgebra.single m 1 : H) ⊗ₜ[ℂ] (MonoidAlgebra.single m r : H) := by
  rw [MonoidAlgebra.comul_single, CommSemiring.comul_apply, TensorProduct.map_tmul,
    MonoidAlgebra.lsingle_apply, MonoidAlgebra.lsingle_apply]

theorem psi_comul (h : G) (x : H) : psi h (Coalgebra.comul (R := ℂ) x) = cf h x := by
  have e : psi h ∘ₗ Coalgebra.comul (R := ℂ) (A := H) = cf h := by
    apply MonoidAlgebra.lhom_ext'
    intro m
    ext
    show psi h (Coalgebra.comul (R := ℂ) (MonoidAlgebra.single m 1 : H))
      = cf h (MonoidAlgebra.single m 1)
    rw [comul_single, psi_tmul, cf_single]
    split_ifs <;> simp
  exact LinearMap.congr_fun e x

theorem coder_zero (d : H →ₗ[ℂ] H) (hd : IsCoderivation d) : d = 0 := by
  apply MonoidAlgebra.lhom_ext'
  intro g
  refine LinearMap.ext_ring ?_
  show d (MonoidAlgebra.single g 1) = 0
  have key := LinearMap.congr_fun hd (MonoidAlgebra.single g (1 : ℂ))
  have key' : Coalgebra.comul (R := ℂ) (d (MonoidAlgebra.single g 1))
      = d (MonoidAlgebra.single g 1) ⊗ₜ[ℂ] (MonoidAlgebra.single g 1 : H)
        + (MonoidAlgebra.single g 1 : H) ⊗ₜ[ℂ] d (MonoidAlgebra.single g 1) := by
    have k2 : Coalgebra.comul (R := ℂ) (d (MonoidAlgebra.single g 1))
        = (TensorProduct.map d LinearMap.id + TensorProduct.map LinearMap.id d :
            H ⊗[ℂ] H →ₗ[ℂ] H ⊗[ℂ] H)
          (Coalgebra.comul (R := ℂ) (MonoidAlgebra.single g (1 : ℂ) : H)) := key
    rw [k2, comul_single, LinearMap.add_apply, TensorProduct.map_tmul, TensorProduct.map_tmul,
      LinearMap.id_apply]
  apply MonoidAlgebra.coeff_injective
  ext h
  have h1 := congrArg (psi h) key'
  rw [psi_comul, map_add, psi_tmul, psi_tmul, cf_single] at h1
  have hz : cf h (d (MonoidAlgebra.single g 1)) = 0 := by
    split_ifs at h1
    · linear_combination -h1
    · linear_combination h1
  rw [cf_apply] at hz
  simpa using hz

theorem not_surj : ¬ Function.Surjective (algebraMap ℂ H) := by
  intro hs
  obtain ⟨c, hc⟩ := hs (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) 1)
  have hne : (1 : G) ≠ Multiplicative.ofAdd (1 : ZMod 2) := by decide
  have h1 := congrArg (cf (Multiplicative.ofAdd (1 : ZMod 2))) hc
  rw [MonoidAlgebra.coe_algebraMap, Function.comp_apply, cf_single, cf_single, if_neg hne,
    if_pos rfl] at h1
  exact zero_ne_one h1

end MO321713

theorem OMA.solution : type_of% @OMA.S_mo_321713.main :=
  ⟨MO321713.H, inferInstance, inferInstance, MO321713.not_surj, MO321713.coder_zero⟩
