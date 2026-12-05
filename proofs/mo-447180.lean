import OMAStatements.S_mo_447180

namespace SolPB447180

open scoped Matrix

lemma eigenspace_det {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (f : V →ₗ[K] V) (hf : Function.Involutive f) :
    f.det = (-1 : K) ^ Module.finrank K (Module.End.eigenspace f (-1)) ∧
      Module.finrank K (Module.End.eigenspace f 1) +
        Module.finrank K (Module.End.eigenspace f (-1)) = Module.finrank K V := by
  let F := Module.End.eigenspace f (1 : K)
  let A := Module.End.eigenspace f (-1 : K)
  let join : F × A →ₗ[K] V := F.subtype.coprod A.subtype
  have Ffix (v : F) : f (v : V) = (v : V) := by
    simpa using Module.End.mem_eigenspace_iff.mp v.property
  have Aneg (v : A) : f (v : V) = -(v : V) := by
    simpa using Module.End.mem_eigenspace_iff.mp v.property
  have hjoin : Function.Bijective join := by
    constructor
    · apply (injective_iff_map_eq_zero join).mpr
      intro p hp
      change ((p.1 : F) : V) + ((p.2 : A) : V) = 0 at hp
      have h := congrArg f hp
      rw [map_add, map_zero, Ffix, Aneg] at h
      have hsum : (2 : K) • ((p.1 : F) : V) = 0 := by
        rw [two_smul]
        calc
          _ = (((p.1 : F) : V) + ((p.2 : A) : V)) +
            (((p.1 : F) : V) - ((p.2 : A) : V)) := by abel
          _ = 0 := by rw [hp, sub_eq_add_neg, h, add_zero]
      have hp₁ : ((p.1 : F) : V) = 0 := (smul_eq_zero.mp hsum).resolve_left two_ne_zero
      have hp₂ : ((p.2 : A) : V) = 0 := by simpa [hp₁] using hp
      exact Prod.ext (Subtype.ext hp₁) (Subtype.ext hp₂)
    · intro v
      let vp := (2 : K)⁻¹ • (v + f v)
      let vn := (2 : K)⁻¹ • (v - f v)
      have hp : vp ∈ F := by
        apply Module.End.mem_eigenspace_iff.mpr
        simp [vp, hf v, add_comm]
      have hn : vn ∈ A := by
        apply Module.End.mem_eigenspace_iff.mpr
        simp only [vn, map_smul, map_sub, hf v, neg_smul, one_smul]
        module
      refine ⟨(⟨vp, hp⟩, ⟨vn, hn⟩), ?_⟩
      change vp + vn = v
      calc
        _ = (2 : K)⁻¹ • ((2 : K) • v) := by
          dsimp [vp, vn]
          module
        _ = _ := by rw [smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  let e := LinearEquiv.ofBijective join hjoin
  let d : F × A →ₗ[K] F × A :=
    LinearMap.prodMap LinearMap.id (-LinearMap.id)
  have hc : (e.symm : V →ₗ[K] F × A) ∘ₗ f ∘ₗ (e : F × A →ₗ[K] V) = d := by
    apply LinearMap.ext
    intro w
    apply e.injective
    change e (e.symm (f (e w))) = e (d w)
    rw [e.apply_symm_apply]
    change f (((w.1 : F) : V) + ((w.2 : A) : V)) =
      ((w.1 : F) : V) + -((w.2 : A) : V)
    rw [map_add, Ffix, Aneg]
  have hdim := e.finrank_eq
  rw [Module.finrank_prod] at hdim
  refine ⟨?_, hdim⟩
  have hd := LinearMap.det_conj f e.symm
  rw [LinearEquiv.symm_symm, hc] at hd
  rw [← hd]
  change (LinearMap.prodMap (LinearMap.id : F →ₗ[K] F)
     (-LinearMap.id : A →ₗ[K] A)).det = _
  rw [LinearMap.det_prodMap]
  rw [← neg_one_smul K (LinearMap.id : A →ₗ[K] A), LinearMap.det_smul,
    LinearMap.det_id, LinearMap.det_id, mul_one, one_mul]

lemma sign_in_degree {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (f : V →ₗ[K] V) (r : ℕ)
    (hf : Function.Involutive f) (hV : Module.finrank K V = (2 * r) ^ 2)
    (hF : Module.finrank K (Module.End.eigenspace f 1) = r * (2 * r - 1) ∨
      Module.finrank K (Module.End.eigenspace f 1) = r * (2 * r + 1)) :
    f.det = (-1 : K) ^ r := by
  obtain ⟨hdet, hdim⟩ := eigenspace_det f hf
  have hFmod : Module.finrank K (Module.End.eigenspace f 1) % 2 = r % 2 := by
    rcases hF with h | h
    · cases r with
      | zero => simp [h]
      | succ r =>
        rw [h, Nat.mul_mod]
        have hodd : (2 * (r + 1) - 1) % 2 = 1 := by omega
        simp [hodd]
    · rw [h, Nat.mul_mod]
      have hodd : (2 * r + 1) % 2 = 1 := by omega
      simp [hodd]
  have hVmod : Module.finrank K V % 2 = 0 := by
    rw [hV, Nat.pow_mod, Nat.mul_mod]
    simp
  have hodd := congrArg (fun a : ℕ => a % 2) hdim
  rw [Nat.add_mod, hFmod, hVmod] at hodd
  have hAmod : Module.finrank K (Module.End.eigenspace f (-1)) % 2 = r % 2 := by omega
  rw [hdet, neg_one_pow_eq_pow_mod_two, hAmod, ← neg_one_pow_eq_pow_mod_two]

lemma transpose_six_fixed_rank :
    Module.finrank ℚ (Module.End.eigenspace
      (Matrix.transposeLinearEquiv (Fin 6) (Fin 6) ℚ ℚ).toLinearMap 1) = 21 := by
  let f := (Matrix.transposeLinearEquiv (Fin 6) (Fin 6) ℚ ℚ).toLinearMap
  let F := Module.End.eigenspace f (1 : ℚ)
  let U := {p : Fin 6 × Fin 6 // p.1 ≤ p.2}
  let upper : F →ₗ[ℚ] (U → ℚ) :=
    { toFun := fun M p => (M : Matrix (Fin 6) (Fin 6) ℚ) p.1.1 p.1.2
      map_add' := by intro X Y; rfl
      map_smul' := by intro a X; rfl }
  have symm (M : F) (i j : Fin 6) :
      (M : Matrix (Fin 6) (Fin 6) ℚ) i j = (M : Matrix (Fin 6) (Fin 6) ℚ) j i := by
    have h : (M : Matrix (Fin 6) (Fin 6) ℚ)ᵀ = (M : Matrix (Fin 6) (Fin 6) ℚ) := by
      simpa [f] using Module.End.mem_eigenspace_iff.mp M.property
    exact (congrFun (congrFun h i) j).symm
  have hBij : Function.Bijective upper := by
    constructor
    · intro X Y h
      apply Subtype.ext
      ext i j
      by_cases hij : i ≤ j
      · exact congrFun h ⟨(i, j), hij⟩
      · rw [symm X i j, symm Y i j]
        exact congrFun h ⟨(j, i), (lt_of_not_ge hij).le⟩
    · intro a
      let M : Matrix (Fin 6) (Fin 6) ℚ := Matrix.of fun i j =>
        if hij : i ≤ j then a ⟨(i, j), hij⟩ else a ⟨(j, i), (lt_of_not_ge hij).le⟩
      have hM : Mᵀ = M := by
        ext i j
        simp only [Matrix.transpose_apply, M, Matrix.of_apply]
        by_cases hij : i ≤ j <;> by_cases hji : j ≤ i
        · have he := le_antisymm hij hji
          subst j
          rfl
        · simp [hij, hji]
        · simp [hij, hji]
        · exact (hij ((lt_of_not_ge hji).le)).elim
      have hMem : M ∈ F := by
        apply Module.End.mem_eigenspace_iff.mpr
        simpa [f] using hM
      refine ⟨⟨M, hMem⟩, ?_⟩
      funext i
      change M i.1.1 i.1.2 = a i
      simp [M, i.property]
  let e := LinearEquiv.ofBijective upper hBij
  change Module.finrank ℚ F = 21
  rw [e.finrank_eq]
  have hU : Fintype.card U = 21 := by decide +kernel
  simpa using hU

end SolPB447180

open scoped Matrix

theorem OMA.solution : type_of% @OMA.S_mo_447180.main := by
  constructor
  · intro K V _ _ _ _ _ f r hf hV hF
    have h := SolPB447180.sign_in_degree f r hf hV hF
    refine ⟨h, ?_⟩
    intro hr
    rw [h]
    exact hr.neg_one_pow
  · dsimp only
    let t := (Matrix.transposeLinearEquiv (Fin 6) (Fin 6) ℚ ℚ).toLinearMap
    have ht : Function.Involutive t := by
      intro M
      exact Matrix.transpose_transpose M
    refine ⟨ht, ?_, ?_⟩
    · intro X Y
      exact Matrix.transpose_mul X Y
    · have hdim : Module.finrank ℚ (Matrix (Fin 6) (Fin 6) ℚ) = (2 * 3) ^ 2 := by
        norm_num [Module.finrank_matrix]
      have hfix := SolPB447180.transpose_six_fixed_rank
      have h := SolPB447180.sign_in_degree t 3 ht hdim (Or.inr (by exact hfix))
      change t.det = -1
      norm_num at h
      exact h
