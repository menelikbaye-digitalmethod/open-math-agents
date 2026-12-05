import OMAStatements.S_mo_247134

open scoped TensorProduct
namespace OMA.S_mo_247134

private theorem fixedTensor {k A L : Type*} [Field k] [CommRing A] [Algebra k A]
    [Field L] [Algebra k L] [IsGalois k L] (x : A ⊗[k] L)
    (h : ∀ g : L ≃ₐ[k] L, Algebra.TensorProduct.map (AlgHom.id k A) g.toAlgHom x = x) :
    ∃ a : A, x = algebraMap A (A ⊗[k] L) a := by
  classical
  let b := Module.Free.chooseBasis k A
  let E := TensorProduct.equivFinsuppOfBasisLeft (N := L) b
  let c := E x
  have act (g : L ≃ₐ[k] L) (y : A ⊗[k] L) (i) :
      E (Algebra.TensorProduct.map (AlgHom.id k A) g.toAlgHom y) i = g (E y i) := by
    induction y with
    | zero => simp
    | tmul a l => simp [E]
    | add u v hu hv => simp [hu, hv]
  have hc (i) : c i ∈ Set.range (algebraMap k L) :=
    (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr fun g ↦
      (act g x i).symm.trans (congrArg (fun w ↦ E w i) (h g))
  choose r hr using hc
  refine ⟨∑ i ∈ c.support, r i • b i, ?_⟩
  calc
    x = E.symm c := (E.symm_apply_apply x).symm
    _ = ∑ i ∈ c.support, b i ⊗ₜ[k] c i :=
      TensorProduct.equivFinsuppOfBasisLeft_symm_apply b c
    _ = _ := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i hi
      change b i ⊗ₜ[k] c i = (r i • b i) ⊗ₜ[k] (1 : L)
      rw [← hr i, TensorProduct.smul_tmul, Algebra.smul_def, mul_one]

end OMA.S_mo_247134

theorem OMA.solution : type_of% @OMA.S_mo_247134.main := by
  intro k _ _ A _ _ _ _ p q hq
  classical
  let B := A ⊗[k] AlgebraicClosure k
  let T := fun g : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k =>
    Algebra.TensorProduct.map (AlgHom.id k A) g.toAlgHom
  let j := algebraMap A B
  have hj (g) (a : A) : T g (j a) = j a := by
    change Algebra.TensorProduct.map (AlgHom.id k A) _ (a ⊗ₜ[k] (1 : AlgebraicClosure k)) = _
    simp [j, B, Algebra.TensorProduct.algebraMap_apply]
  constructor
  · intro hinv
    obtain ⟨b, hb, t, ht⟩ :=
      (Algebra.IsIntegral.isIntegral (R := A) q).isAlgebraic.exists_nonzero_dvd hq
    change j b = q*t at ht
    have hfixed (g) : T g (p*t) = p*t := by
      apply (mul_cancel_right_mem_nonZeroDivisors hq).mp
      calc
        T g (p*t) * q = (T g p * q) * T g t := by rw [map_mul]; ring
        _ = (p * T g q) * T g t := by rw [hinv g]
        _ = p * T g (q*t) := by rw [map_mul]; ring
        _ = (p*t)*q := by rw [← ht, hj, ht]; ring
    obtain ⟨a, ha⟩ := OMA.S_mo_247134.fixedTensor (p*t) hfixed
    exact ⟨a, b, hb, by change p * j b = q * j a; change p*t = j a at ha; rw [← ha, ht]; ring⟩
  · rintro ⟨a,b,hb,e⟩ g
    change p * j b = q * j a at e
    have e' := congrArg (T g) e
    simp only [map_mul, hj] at e'
    change T g p * q = p * T g q
    apply smul_right_injective (M := B) hb
    simp only [Algebra.smul_def]
    change j b * (T g p * q) = j b * (p * T g q)
    calc
      _ = (T g p * j b)*q := by ring
      _ = (T g q * j a)*q := by rw [e']
      _ = (q*j a)*T g q := by ring
      _ = _ := by rw [← e]; ring
