import OMAStatements.S_mo_313039

open TensorProduct Cardinal
open scoped TensorProduct

namespace OMA.P_mo_313039

private abbrev Space (k ι : Type) [Field k] := Option ι →₀ k

private noncomputable def basisElem (k : Type) [Field k] {ι : Type}
    (i : Option ι) : Space k ι := Finsupp.single i 1

private theorem maps_ext {k ι M : Type} [Field k] [AddCommGroup M] [Module k M]
    {f g : Space k ι →ₗ[k] M}
    (h : ∀ i, f (basisElem k i) = g (basisElem k i)) : f = g := by
  exact (Finsupp.basisSingleOne (R := k) (ι := Option ι)).ext h

private noncomputable def comult (k ι : Type) [Field k] :
    Space k ι →ₗ[k] Space k ι ⊗[k] Space k ι :=
  Finsupp.linearCombination k fun i =>
    match i with
    | none => basisElem k none ⊗ₜ[k] basisElem k none
    | some j => basisElem k none ⊗ₜ[k] basisElem k (some j) +
        basisElem k (some j) ⊗ₜ[k] basisElem k none

private noncomputable def count (k ι : Type) [Field k] : Space k ι →ₗ[k] k :=
  Finsupp.linearCombination k (fun | none => 1 | some _ => 0)

@[simp] private theorem comult_none (k ι : Type) [Field k] :
    comult k ι (basisElem k none) = basisElem k none ⊗ₜ[k] basisElem k none := by
  simp [comult, basisElem]

@[simp] private theorem comult_some (k : Type) [Field k] {ι : Type} (i : ι) :
    comult k ι (basisElem k (some i)) =
      basisElem k none ⊗ₜ[k] basisElem k (some i) +
      basisElem k (some i) ⊗ₜ[k] basisElem k none := by
  simp [comult, basisElem]

@[simp] private theorem count_none (k ι : Type) [Field k] :
    count k ι (basisElem k none) = 1 := by
  simp [count, basisElem]

@[simp] private theorem count_some (k : Type) [Field k] {ι : Type} (i : ι) :
    count k ι (basisElem k (some i)) = 0 := by
  simp [count, basisElem]

private theorem scalar_tmul_basis (k : Type) [Field k] {ι : Type} (a : k) (i : Option ι) :
    a ⊗ₜ[k] basisElem k i = (1 : k) ⊗ₜ[k] Finsupp.single i a := by
  calc
    _ = (a • (1 : k)) ⊗ₜ[k] basisElem k i := by simp
    _ = (1 : k) ⊗ₜ[k] (a • basisElem k i) := smul_tmul a (1 : k) (basisElem k i)
    _ = _ := by simp [basisElem, Finsupp.smul_single]

noncomputable local instance (priority := 2000) primitiveCoalgebra (k ι : Type) [Field k] :
    Coalgebra k (Space k ι) where
  comul := comult k ι
  counit := count k ι
  coassoc := by
    apply Finsupp.lhom_ext
    intro i a
    cases i <;> simp [comult, basisElem, add_tmul, tmul_add, add_assoc]
  rTensor_counit_comp_comul := by
    apply Finsupp.lhom_ext
    intro i a
    cases i <;> simpa [comult, count, basisElem, smul_tmul'] using scalar_tmul_basis k a _
  lTensor_counit_comp_comul := by
    apply Finsupp.lhom_ext
    intro i a
    cases i <;> simp [comult, count, basisElem, smul_tmul']

noncomputable local instance (priority := 2000) (k ι : Type) [Field k] : CoalgebraStruct k (Space k ι) :=
  (primitiveCoalgebra k ι).toCoalgebraStruct

@[simp] private theorem coalgebra_comul_none (k ι : Type) [Field k] :
    Coalgebra.comul (R := k) (basisElem (ι := ι) k none) =
      basisElem k none ⊗ₜ[k] basisElem k none := comult_none k ι

@[simp] private theorem coalgebra_comul_some (k : Type) [Field k] {ι : Type} (i : ι) :
    Coalgebra.comul (R := k) (basisElem k (some i)) =
      basisElem k none ⊗ₜ[k] basisElem k (some i) +
      basisElem k (some i) ⊗ₜ[k] basisElem k none := comult_some k i

@[simp] private theorem coalgebra_counit_none (k ι : Type) [Field k] :
    Coalgebra.counit (R := k) (basisElem (ι := ι) k none) = 1 := count_none k ι

@[simp] private theorem coalgebra_counit_some (k : Type) [Field k] {ι : Type} (i : ι) :
    Coalgebra.counit (R := k) (basisElem k (some i)) = 0 := count_some k i

private noncomputable def toSquareZero (k ι : Type) [Field k] :
    WithConv (Module.Dual k (Space k ι)) ≃ₐ[k] TrivSqZeroExt k (ι → k) where
  toFun f := ⟨f (basisElem k none), fun i => f (basisElem k (some i))⟩
  invFun a := WithConv.toConv (Finsupp.linearCombination k fun
    | none => a.fst
    | some i => a.snd i)
  left_inv f := by
    apply WithConv.ofConv_injective
    apply maps_ext (k := k) (ι := ι)
    intro i
    cases i <;> simp [basisElem]
  right_inv a := by
    ext i <;> simp [basisElem]
  map_mul' f g := by
    ext i
    · change (f * g) (basisElem k none) = f (basisElem k none) * g (basisElem k none)
      simp
    · change (f * g) (basisElem k (some i)) =
        f (basisElem k none) * g (basisElem k (some i)) +
          f (basisElem k (some i)) * g (basisElem k none)
      simp
  map_add' f g := by
    ext i <;> rfl
  commutes' a := by
    ext i <;> simp [LinearMap.convAlgebraMap_apply, TrivSqZeroExt.algebraMap_eq_inl]

private abbrev K := FractionRing (MvPolynomial (Set (Set ℕ)) ℚ)

private theorem field_card : #K = 2 ^ 𝔠 := by
  rw [FractionRing.cardinalMk, MvPolynomial.cardinalMk_eq_max, mk_set, mk_set_nat]
  have h : ℵ₀ ≤ (2 : Cardinal.{0}) ^ 𝔠 := aleph0_le_continuum.trans (cantor _).le
  simp [sup_eq_right.mpr h, sup_eq_left.mpr h]

private theorem function_rank (ι : Type) [Infinite ι] (hι : #ι ≤ 𝔠) :
    Module.rank K (ι → K) = 2 ^ 𝔠 := by
  rw [rank_fun_infinite, mk_arrow, field_card]
  simp only [lift_id]
  rw [← power_mul, mul_eq_left aleph0_le_continuum hι (mk_ne_zero ι)]

private noncomputable def functionEquiv : (ℕ → K) ≃ₗ[K] (Set ℕ → K) :=
  (Module.nonempty_linearEquiv_iff_rank_eq.mpr
    ((function_rank ℕ (by simpa using aleph0_le_continuum)).trans
      (function_rank (Set ℕ) (by rw [mk_set_nat])).symm)).some

private noncomputable def sqZeroEquiv :
    TrivSqZeroExt K (ℕ → K) ≃ₐ[K] TrivSqZeroExt K (Set ℕ → K) :=
  { TrivSqZeroExt.map functionEquiv.toLinearMap with
    invFun := TrivSqZeroExt.map functionEquiv.symm.toLinearMap
    left_inv := by intro x; ext <;> simp
    right_inv := by intro x; ext <;> simp }

private theorem ranks_differ :
    Module.rank K (Option ℕ →₀ K) ≠ Module.rank K (Option (Set ℕ) →₀ K) := by
  rw [rank_finsupp_self', rank_finsupp_self', mk_option, mk_option, mk_nat, mk_set_nat,
    add_one_eq le_rfl, add_one_eq aleph0_le_continuum]
  exact aleph0_lt_continuum.ne



private theorem solve : type_of% @OMA.S_mo_313039.main := by
  refine ⟨K, inferInstance, ModuleCat.of K (Space K ℕ), ModuleCat.of K (Space K (Set ℕ)),
    primitiveCoalgebra K ℕ, primitiveCoalgebra K (Set ℕ), ?_, ?_⟩
  · exact ⟨(toSquareZero K ℕ).trans (sqZeroEquiv.trans (toSquareZero K (Set ℕ)).symm)⟩
  · exact ⟨fun e => ranks_differ e.toLinearEquiv.rank_eq⟩

end OMA.P_mo_313039

theorem OMA.solution : type_of% @OMA.S_mo_313039.main := OMA.P_mo_313039.solve
