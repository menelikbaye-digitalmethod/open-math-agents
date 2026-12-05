import OMAStatements.S_mo_326914

open OMA.S_mo_326914

private lemma exists_basis_with_one {K : Type} [Field K] [NumberField K]
    (R : Subring K) (hR : Nonempty (R ≃+ (Fin 3 → ℤ))) :
    ∃ b : Module.Basis (Fin 3) ℤ R, b 0 = 1 := by
  rcases hR with ⟨e⟩
  let eLin : R ≃ₗ[ℤ] (Fin 3 → ℤ) := AddEquiv.toIntLinearEquiv e
  have : Module.Free ℤ R := Module.Free.of_equiv eLin.symm
  have : Module.Finite ℤ R := Module.Finite.equiv eLin.symm
  have hfin : Module.finrank ℤ R = 3 := by
    rw [eLin.finrank_eq, Module.finrank_pi, Fintype.card_fin]
  let S₁ : Submodule ℤ R := Submodule.span ℤ {(1 : R)}
  let Q := R ⧸ S₁
  have hQ_tf : Module.IsTorsionFree ℤ Q := by
    refine ⟨fun k hk x y hxy => ?_⟩
    dsimp only at hxy
    have hk0 : k ≠ 0 := hk.ne_zero
    have hsub : k • (x - y) = 0 := by rw [smul_sub, hxy, sub_self]
    rw [← sub_eq_zero]
    obtain ⟨r, hr⟩ := Submodule.Quotient.mk_surjective S₁ (x - y)
    rw [← hr] at hsub ⊢
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hsub
    rw [Submodule.mem_span_singleton] at hsub
    obtain ⟨m, hm⟩ := hsub
    have hmK : (k : K) * (r : K) = (m : K) := by
      have := congr_arg (fun z : R => (z : K)) hm
      simpa [zsmul_eq_mul] using this.symm
    have hkK : (k : K) ≠ 0 := Int.cast_ne_zero.mpr hk0
    have hrK : (r : K) = algebraMap ℚ K ((m : ℚ) / k) := by
      rw [map_div₀, map_intCast, map_intCast, eq_div_iff hkK]
      simpa [mul_comm] using hmK
    have : Algebra.IsIntegral ℤ R := Algebra.IsIntegral.of_finite ℤ R
    have hintR : IsIntegral ℤ r := Algebra.IsIntegral.isIntegral r
    let fAlg : R →ₐ[ℤ] K :=
      { toFun := (↑)
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl
        commutes' := fun z => by simp }
    have hintK : IsIntegral ℤ (r : K) := hintR.map fAlg
    rw [hrK] at hintK
    have hintQ : IsIntegral ℤ ((m : ℚ) / k) :=
      (isIntegral_algebraMap_iff (algebraMap ℚ K).injective).mp hintK
    obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hintQ
    have hzK : (r : K) = (z : K) := by
      rw [hrK, ← hz]
      simp
    have hrz : r = z • (1 : R) := by
      ext
      simpa [zsmul_eq_mul] using hzK
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton]
    exact ⟨z, hrz.symm⟩
  have : Module.Finite ℤ Q := inferInstance
  have : Module.Free ℤ Q := Module.free_of_finite_type_torsion_free'
  have h1_ind : LinearIndependent ℤ (fun _ : Fin 1 => (1 : R)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h0 : g 0 • (1 : R) = 0 := by simpa using hg
    have h0K : (g 0 : K) = 0 := by
      have := congr_arg (fun x : R => (x : K)) h0
      simpa [zsmul_eq_mul] using this
    have hg0 : g 0 = 0 := by simpa using h0K
    fin_cases i
    exact hg0
  have hS1_fin : Module.finrank ℤ S₁ = 1 := by
    have hsp : Submodule.span ℤ (Set.range (fun _ : Fin 1 => (1 : R))) = S₁ := by
      simp [S₁]
    rw [← hsp, Module.finrank_eq_card_basis (Module.Basis.span h1_ind), Fintype.card_fin]
  have hQ_fin : Module.finrank ℤ Q = 2 := by
    have hadd := Submodule.finrank_quotient_add_finrank S₁
    change Module.finrank ℤ Q + Module.finrank ℤ S₁ = Module.finrank ℤ R at hadd
    omega
  let bQ0 := Module.Free.chooseBasis ℤ Q
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ Q) = 2 := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, hQ_fin]
  let bQ : Module.Basis (Fin 2) ℤ Q := bQ0.reindex (Fintype.equivFinOfCardEq hcard)
  obtain ⟨e1, he1⟩ := Submodule.Quotient.mk_surjective S₁ (bQ 0)
  obtain ⟨e2, he2⟩ := Submodule.Quotient.mk_surjective S₁ (bQ 1)
  let v : Fin 3 → R := ![1, e1, e2]
  have hv_ind : LinearIndependent ℤ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hq : Submodule.Quotient.mk (∑ j : Fin 3, c j • v j) = (0 : Q) := by
      rw [hc, Submodule.Quotient.mk_zero]
    rw [Fin.sum_univ_three] at hq
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hq
    have hmk1 : (Submodule.Quotient.mk (1 : R) : Q) = 0 :=
      (Submodule.Quotient.mk_eq_zero S₁).mpr (Submodule.subset_span (Set.mem_singleton 1))
    rw [Submodule.Quotient.mk_add, Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul,
      Submodule.Quotient.mk_smul, Submodule.Quotient.mk_smul, hmk1, smul_zero, zero_add, he1, he2] at hq
    have hc12 : c 1 = 0 ∧ c 2 = 0 := by
      have hli := Fintype.linearIndependent_iff.mp bQ.linearIndependent ![c 1, c 2]
        (by simpa [Fin.sum_univ_two] using hq)
      exact ⟨hli 0, hli 1⟩
    rcases hc12 with ⟨hc1, hc2⟩
    rw [Fin.sum_univ_three, hc1, hc2] at hc
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_smul, add_zero] at hc
    have hc0 : c 0 = 0 := by
      have h0K : (c 0 : K) = 0 := by
        have := congr_arg (fun x : R => (x : K)) hc
        simpa [zsmul_eq_mul] using this
      simpa using h0K
    fin_cases i <;> assumption
  have hv_span : ⊤ ≤ Submodule.span ℤ (Set.range v) := by
    intro r _
    let q : Q := Submodule.Quotient.mk r
    let c1 : ℤ := bQ.repr q 0
    let c2 : ℤ := bQ.repr q 1
    have hq_eq : q = c1 • bQ 0 + c2 • bQ 1 := by
      have := bQ.sum_repr q
      rw [Fin.sum_univ_two] at this
      exact this.symm
    have hdiff : r - (c1 • e1 + c2 • e2) ∈ S₁ := by
      rw [← Submodule.Quotient.mk_eq_zero]
      rw [Submodule.Quotient.mk_sub, Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul,
        Submodule.Quotient.mk_smul, he1, he2]
      exact sub_eq_zero.mpr hq_eq
    rw [Submodule.mem_span_singleton] at hdiff
    obtain ⟨c0, hc0⟩ := hdiff
    have hr_eq : r = c0 • v 0 + c1 • v 1 + c2 • v 2 := by
      simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [hc0]
      abel
    rw [hr_eq]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩)
  exact ⟨Module.Basis.mk hv_ind hv_span, by simp [v]⟩

private lemma exists_normalBasis {K : Type} [Field K] [NumberField K]
    (R : Subring K) (hR : Nonempty (R ≃+ (Fin 3 → ℤ))) :
    Nonempty (NormalBasis R) := by
  obtain ⟨b, hb0⟩ := exists_basis_with_one R hR
  let u0 : ℤ := b.repr (b 1 * b 2) 0
  let u1 : ℤ := b.repr (b 1 * b 2) 1
  let u2 : ℤ := b.repr (b 1 * b 2) 2
  have hprod : b 1 * b 2 = u0 • 1 + u1 • b 1 + u2 • b 2 := by
    have := b.sum_repr (b 1 * b 2)
    rw [Fin.sum_univ_three, hb0] at this
    exact this.symm.trans (by abel)
  let w1 : R := b 1 - u2 • 1
  let w2 : R := b 2 - u1 • 1
  let v : Fin 3 → R := ![1, w1, w2]
  have hv_ind : LinearIndependent ℤ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hc' : (c 0 - c 1 * u2 - c 2 * u1) • b 0 + c 1 • b 1 + c 2 • b 2 = 0 := by
      rw [Fin.sum_univ_three] at hc
      simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, w1, w2, hb0] at hc ⊢
      rw [← hc]
      simp only [smul_sub, sub_smul, mul_smul]
      abel
    have h0 := b.linearIndependent
    rw [Fintype.linearIndependent_iff] at h0
    let c' : Fin 3 → ℤ := ![c 0 - c 1 * u2 - c 2 * u1, c 1, c 2]
    have hc'' : ∑ j : Fin 3, c' j • b j = 0 := by
      rw [Fin.sum_univ_three]
      exact hc'
    have hc1 : c 1 = 0 := h0 c' hc'' 1
    have hc2 : c 2 = 0 := h0 c' hc'' 2
    have hc0 : c 0 - c 1 * u2 - c 2 * u1 = 0 := h0 c' hc'' 0
    rw [hc1, hc2, zero_mul, zero_mul, sub_zero, sub_zero] at hc0
    fin_cases i
    · exact hc0
    · exact hc1
    · exact hc2
  have hv_span : ⊤ ≤ Submodule.span ℤ (Set.range v) := by
    intro r _
    have hr := b.sum_repr r
    rw [Fin.sum_univ_three, hb0] at hr
    set r0 := b.repr r 0
    set r1 := b.repr r 1
    set r2 := b.repr r 2
    have hr_eq : r = (r0 + r1 * u2 + r2 * u1) • v 0 + r1 • v 1 + r2 • v 2 := by
      simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, w1, w2]
      rw [← hr]
      simp only [add_smul, smul_sub, mul_smul]
      abel
    rw [hr_eq]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩)
  refine ⟨⟨Module.Basis.mk hv_ind hv_span, by simp [v], ⟨u0 + u1 * u2, ?_⟩⟩⟩
  simp only [Module.Basis.coe_mk, v, Matrix.cons_val_one, Matrix.cons_val]
  dsimp [w1, w2]
  rw [sub_mul, mul_sub, mul_sub, hprod]
  simp only [zsmul_eq_mul, Int.cast_add, Int.cast_mul]
  ring

private lemma nb_mul_rules {R : Type*} [CommRing R] (nb : NormalBasis R) :
    let a : ℤ := -(nb.basis.repr (nb.basis 1 ^ 2) 2)
    let b : ℤ := nb.basis.repr (nb.basis 1 ^ 2) 1
    let c : ℤ := -(nb.basis.repr (nb.basis 2 ^ 2) 2)
    let d : ℤ := nb.basis.repr (nb.basis 2 ^ 2) 1
    nb.basis 1 ^ 2 = ((-a * c : ℤ) : R) + (b : R) * nb.basis 1 - (a : R) * nb.basis 2 ∧
    nb.basis 2 ^ 2 = ((-b * d : ℤ) : R) + (d : R) * nb.basis 1 - (c : R) * nb.basis 2 ∧
    nb.basis 1 * nb.basis 2 = ((-a * d : ℤ) : R) := by
  intro a b c d
  set m1 : ℤ := nb.basis.repr (nb.basis 1 ^ 2) 0
  set m2 : ℤ := nb.basis.repr (nb.basis 2 ^ 2) 0
  obtain ⟨n, hn⟩ := nb.prod_mem_Z
  have hw1 : nb.basis 1 ^ 2 = (m1 : R) + (b : R) * nb.basis 1 - (a : R) * nb.basis 2 := by
    have h := nb.basis.sum_repr (nb.basis 1 ^ 2)
    rw [Fin.sum_univ_three, nb.zero_eq_one] at h
    rw [← h]
    simp only [zsmul_eq_mul, mul_one]
    dsimp [a, b, m1]
    push_cast
    ring
  have hw2 : nb.basis 2 ^ 2 = (m2 : R) + (d : R) * nb.basis 1 - (c : R) * nb.basis 2 := by
    have h := nb.basis.sum_repr (nb.basis 2 ^ 2)
    rw [Fin.sum_univ_three, nb.zero_eq_one] at h
    rw [← h]
    simp only [zsmul_eq_mul, mul_one]
    dsimp [c, d, m2]
    push_cast
    ring
  have hassoc1 : nb.basis 1 ^ 2 * nb.basis 2 = nb.basis 1 * (nb.basis 1 * nb.basis 2) := by ring
  rw [hw1, hn] at hassoc1
  have hl1 : ((m1 : R) + (b : R) * nb.basis 1 - (a : R) * nb.basis 2) * nb.basis 2 =
      (b * n - a * m2) • nb.basis 0 + (-a * d) • nb.basis 1 + (m1 + a * c) • nb.basis 2 := by
    rw [zsmul_eq_mul, zsmul_eq_mul, zsmul_eq_mul, nb.zero_eq_one, mul_one]
    calc
      ((m1 : R) + (b : R) * nb.basis 1 - (a : R) * nb.basis 2) * nb.basis 2
          = (m1 : R) * nb.basis 2 + (b : R) * (nb.basis 1 * nb.basis 2) - (a : R) * nb.basis 2 ^ 2 := by ring
      _ = (m1 : R) * nb.basis 2 + (b : R) * (n : R) -
            (a : R) * ((m2 : R) + (d : R) * nb.basis 1 - (c : R) * nb.basis 2) := by rw [hn, hw2]
      _ = _ := by push_cast; ring
  have hr1 : nb.basis 1 * (n : R) = n • nb.basis 1 := by rw [zsmul_eq_mul, mul_comm]
  rw [hl1, hr1] at hassoc1
  have h1_0 : b * n - a * m2 = 0 := by
    have h := congr_arg (fun x => nb.basis.repr x 0) hassoc1
    simp only [map_add, map_zsmul, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Module.Basis.repr_self, Finsupp.single_apply] at h
    simpa using h
  have h1_1 : -a * d = n := by
    have h := congr_arg (fun x => nb.basis.repr x 1) hassoc1
    simp only [map_add, map_zsmul, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Module.Basis.repr_self, Finsupp.single_apply] at h
    simpa using h
  have h1_2 : m1 + a * c = 0 := by
    have h := congr_arg (fun x => nb.basis.repr x 2) hassoc1
    simp only [map_add, map_zsmul, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Module.Basis.repr_self, Finsupp.single_apply] at h
    simpa using h
  have hassoc2 : (nb.basis 1 * nb.basis 2) * nb.basis 2 = nb.basis 1 * nb.basis 2 ^ 2 := by ring
  rw [hn, hw2] at hassoc2
  have hl2 : (n : R) * nb.basis 2 = n • nb.basis 2 := by rw [zsmul_eq_mul]
  have hr2 : nb.basis 1 * ((m2 : R) + (d : R) * nb.basis 1 - (c : R) * nb.basis 2) =
      (d * m1 - c * n) • nb.basis 0 + (m2 + b * d) • nb.basis 1 + (-a * d) • nb.basis 2 := by
    rw [zsmul_eq_mul, zsmul_eq_mul, zsmul_eq_mul, nb.zero_eq_one, mul_one]
    calc
      nb.basis 1 * ((m2 : R) + (d : R) * nb.basis 1 - (c : R) * nb.basis 2)
          = (m2 : R) * nb.basis 1 + (d : R) * nb.basis 1 ^ 2 - (c : R) * (nb.basis 1 * nb.basis 2) := by ring
      _ = (m2 : R) * nb.basis 1 + (d : R) * ((m1 : R) + (b : R) * nb.basis 1 - (a : R) * nb.basis 2) - (c : R) * (n : R) := by rw [hw1, hn]
      _ = _ := by push_cast; ring
  rw [hl2, hr2] at hassoc2
  have h2_1' : m2 + b * d = 0 := by
    have h := congr_arg (fun x => nb.basis.repr x 1) hassoc2
    simp only [map_add, map_zsmul, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Module.Basis.repr_self, Finsupp.single_apply] at h
    simpa using h.symm
  have hm1 : m1 = -a * c := by linarith
  have hm2 : m2 = -b * d := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [hw1, hm1]
  · rw [hw2, hm2]
  · rw [hn, ← h1_1]

private lemma beta_cube_mem_span {R : Type*} [CommRing R] (nb : NormalBasis R) (x y : ℤ) :
    let β := x • nb.basis 1 + y • nb.basis 2
    β ^ 3 ∈ Submodule.span ℤ ({(1 : R), β, β ^ 2} : Set R) := by
  intro β
  obtain ⟨hw1, hw2, hw12⟩ := nb_mul_rules nb
  set a : ℤ := -(nb.basis.repr (nb.basis 1 ^ 2) 2)
  set b : ℤ := nb.basis.repr (nb.basis 1 ^ 2) 1
  set c : ℤ := -(nb.basis.repr (nb.basis 2 ^ 2) 2)
  set d : ℤ := nb.basis.repr (nb.basis 2 ^ 2) 1
  let c2 : ℤ := b * x - c * y
  let c1 : ℤ := -(a * c * x ^ 2 + (3 * a * d - b * c) * x * y + b * d * y ^ 2)
  let col1 : ℤ := (-a * c) * x + (-a * d) * y
  let col2 : ℤ := (-a * d) * x + (-b * d) * y
  let c0 : ℤ := -x * (-c * y * col1 + a * x * col2) + y * (d * y * col1 - b * x * col2)
  have hrel : β ^ 3 = c2 • β ^ 2 + c1 • β + c0 • (1 : R) := by
    have hβ : β = (x : R) * nb.basis 1 + (y : R) * nb.basis 2 := by simp [β, zsmul_eq_mul]
    rw [hβ]
    simp only [zsmul_eq_mul]
    have h1 : nb.basis 1 ^ 3 = nb.basis 1 * nb.basis 1 ^ 2 := by ring
    have h2 : nb.basis 2 ^ 3 = nb.basis 2 * nb.basis 2 ^ 2 := by ring
    have h12 : nb.basis 1 ^ 2 * nb.basis 2 = nb.basis 1 * (nb.basis 1 * nb.basis 2) := by ring
    have h21 : nb.basis 1 * nb.basis 2 ^ 2 = (nb.basis 1 * nb.basis 2) * nb.basis 2 := by ring
    have hpow : ∀ (u v : R), (u + v) ^ 3 = u ^ 3 + 3 * u ^ 2 * v + 3 * u * v ^ 2 + v ^ 3 := fun u v => by ring
    rw [hpow]
    calc
      ((x : R) * nb.basis 1) ^ 3 + 3 * ((x : R) * nb.basis 1) ^ 2 * ((y : R) * nb.basis 2) +
          3 * ((x : R) * nb.basis 1) * ((y : R) * nb.basis 2) ^ 2 + ((y : R) * nb.basis 2) ^ 3
          = (x : R) ^ 3 * (nb.basis 1 * nb.basis 1 ^ 2) +
            3 * (x : R) ^ 2 * (y : R) * (nb.basis 1 * (nb.basis 1 * nb.basis 2)) +
            3 * (x : R) * (y : R) ^ 2 * ((nb.basis 1 * nb.basis 2) * nb.basis 2) +
            (y : R) ^ 3 * (nb.basis 2 * nb.basis 2 ^ 2) := by ring
      _ = (x : R) ^ 3 * (nb.basis 1 * (((-a * c : ℤ) : R) + (b : R) * nb.basis 1 - (a : R) * nb.basis 2)) +
            3 * (x : R) ^ 2 * (y : R) * (nb.basis 1 * ((-a * d : ℤ) : R)) +
            3 * (x : R) * (y : R) ^ 2 * (((-a * d : ℤ) : R) * nb.basis 2) +
            (y : R) ^ 3 * (nb.basis 2 * (((-b * d : ℤ) : R) + (d : R) * nb.basis 1 - (c : R) * nb.basis 2)) := by
            rw [hw1, hw2, hw12]
      _ = (x : R) ^ 3 * (((-a * c : ℤ) : R) * nb.basis 1 + (b : R) * nb.basis 1 ^ 2 - (a : R) * (nb.basis 1 * nb.basis 2)) +
            3 * (x : R) ^ 2 * (y : R) * ((-a * d : ℤ) : R) * nb.basis 1 +
            3 * (x : R) * (y : R) ^ 2 * ((-a * d : ℤ) : R) * nb.basis 2 +
            (y : R) ^ 3 * (((-b * d : ℤ) : R) * nb.basis 2 + (d : R) * (nb.basis 1 * nb.basis 2) - (c : R) * nb.basis 2 ^ 2) := by ring
      _ = (x : R) ^ 3 * (((-a * c : ℤ) : R) * nb.basis 1 + (b : R) * (((-a * c : ℤ) : R) + (b : R) * nb.basis 1 - (a : R) * nb.basis 2) - (a : R) * ((-a * d : ℤ) : R)) +
            3 * (x : R) ^ 2 * (y : R) * ((-a * d : ℤ) : R) * nb.basis 1 +
            3 * (x : R) * (y : R) ^ 2 * ((-a * d : ℤ) : R) * nb.basis 2 +
            (y : R) ^ 3 * (((-b * d : ℤ) : R) * nb.basis 2 + (d : R) * ((-a * d : ℤ) : R) - (c : R) * (((-b * d : ℤ) : R) + (d : R) * nb.basis 1 - (c : R) * nb.basis 2)) := by
            rw [hw1, hw2, hw12]
      _ = (c2 : R) * ((x : R) ^ 2 * (((-a * c : ℤ) : R) + (b : R) * nb.basis 1 - (a : R) * nb.basis 2) +
            2 * (x : R) * (y : R) * ((-a * d : ℤ) : R) +
            (y : R) ^ 2 * (((-b * d : ℤ) : R) + (d : R) * nb.basis 1 - (c : R) * nb.basis 2)) +
            (c1 : R) * ((x : R) * nb.basis 1 + (y : R) * nb.basis 2) + (c0 : R) * 1 := by
            dsimp [c2, c1, c0, col1, col2]
            push_cast
            ring
      _ = (c2 : R) * ((x : R) * nb.basis 1 + (y : R) * nb.basis 2) ^ 2 +
            (c1 : R) * ((x : R) * nb.basis 1 + (y : R) * nb.basis 2) + (c0 : R) * 1 := by
            have hsq : ((x : R) * nb.basis 1 + (y : R) * nb.basis 2) ^ 2 =
                (x : R) ^ 2 * nb.basis 1 ^ 2 + 2 * (x : R) * (y : R) * (nb.basis 1 * nb.basis 2) + (y : R) ^ 2 * nb.basis 2 ^ 2 := by ring
            rw [hsq, hw1, hw2, hw12]
  rw [hrel]
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
  · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

private lemma adjoin_eq_span {R : Type*} [CommRing R] (nb : NormalBasis R) (x y : ℤ) :
    let β := x • nb.basis 1 + y • nb.basis 2
    (Algebra.adjoin ℤ ({β} : Set R)).toSubring.toAddSubgroup =
      (Submodule.span ℤ ({(1 : R), β, β ^ 2} : Set R)).toAddSubgroup := by
  intro β
  set S : Submodule ℤ R := Submodule.span ℤ ({(1 : R), β, β ^ 2} : Set R)
  have hβ1 : (1 : R) ∈ S := Submodule.subset_span (by simp)
  have hβ : β ∈ S := Submodule.subset_span (by simp)
  have hβ2 : β ^ 2 ∈ S := Submodule.subset_span (by simp)
  have hβ3 : β ^ 3 ∈ S := beta_cube_mem_span nb x y
  have hmul_β : ∀ s ∈ S, β * s ∈ S := by
    intro s hs
    rw [Submodule.mem_span_insert] at hs
    obtain ⟨a0, s1, hs1, rfl⟩ := hs
    rw [Submodule.mem_span_insert] at hs1
    obtain ⟨a1, s2, hs2, rfl⟩ := hs1
    rw [Submodule.mem_span_singleton] at hs2
    obtain ⟨a2, rfl⟩ := hs2
    have heq : β * (a0 • (1 : R) + (a1 • β + a2 • (β ^ 2))) =
        a0 • β + a1 • β ^ 2 + a2 • β ^ 3 := by
      simp only [zsmul_eq_mul, mul_add]
      ring
    rw [heq]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ hβ)
      (Submodule.smul_mem _ _ hβ2)) (Submodule.smul_mem _ _ hβ3)
  have hmul_S : ∀ r ∈ S, ∀ s ∈ S, r * s ∈ S := by
    intro r hr s hs
    rw [Submodule.mem_span_insert] at hr
    obtain ⟨a0, r1, hr1, rfl⟩ := hr
    rw [Submodule.mem_span_insert] at hr1
    obtain ⟨a1, r2, hr2, rfl⟩ := hr1
    rw [Submodule.mem_span_singleton] at hr2
    obtain ⟨a2, rfl⟩ := hr2
    have hβ2s : β ^ 2 * s ∈ S := by
      rw [sq, mul_assoc]
      exact hmul_β _ (hmul_β s hs)
    have heq : (a0 • (1 : R) + (a1 • β + a2 • β ^ 2)) * s =
        a0 • s + a1 • (β * s) + a2 • (β ^ 2 * s) := by
      simp only [zsmul_eq_mul, add_mul]
      ring
    rw [heq]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ hs)
      (Submodule.smul_mem _ _ (hmul_β s hs))) (Submodule.smul_mem _ _ hβ2s)
  let A : Subalgebra ℤ R :=
    { S with
      one_mem' := hβ1
      mul_mem' := fun {a b} ha hb => hmul_S a ha b hb
      algebraMap_mem' := fun z => by
        simpa [Algebra.algebraMap_eq_smul_one] using Submodule.smul_mem S z hβ1 }
  have hle : Algebra.adjoin ℤ ({β} : Set R) ≤ A :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr hβ)
  have hge : A ≤ Algebra.adjoin ℤ ({β} : Set R) := by
    intro s hs
    change s ∈ S at hs
    rw [Submodule.mem_span_insert] at hs
    obtain ⟨a0, s1, hs1, rfl⟩ := hs
    rw [Submodule.mem_span_insert] at hs1
    obtain ⟨a1, s2, hs2, rfl⟩ := hs1
    rw [Submodule.mem_span_singleton] at hs2
    obtain ⟨a2, rfl⟩ := hs2
    refine Subalgebra.add_mem _ (Subalgebra.smul_mem _ (Subalgebra.one_mem _) a0) ?_
    refine Subalgebra.add_mem _ (Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_singleton β)) a1) ?_
    exact Subalgebra.smul_mem _ (Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton β)) 2) a2
  have heq_alg : Algebra.adjoin ℤ ({β} : Set R) = A := le_antisymm hle hge
  ext s
  simp [heq_alg, A]

private lemma det_eq_neg_dfForm {R : Type*} [CommRing R] (nb : NormalBasis R) (x y : ℤ) :
    let β := x • nb.basis 1 + y • nb.basis 2
    nb.basis.det ![1, β, β ^ 2] = - dfForm nb x y := by
  intro β
  obtain ⟨hw1, hw2, hw12⟩ := nb_mul_rules nb
  set a : ℤ := -(nb.basis.repr (nb.basis 1 ^ 2) 2)
  set b : ℤ := nb.basis.repr (nb.basis 1 ^ 2) 1
  set c : ℤ := -(nb.basis.repr (nb.basis 2 ^ 2) 2)
  set d : ℤ := nb.basis.repr (nb.basis 2 ^ 2) 1
  have hβ_repr : ∀ i, nb.basis.repr β i = ![0, x, y] i := by
    intro i
    dsimp [β]
    simp only [map_add, map_zsmul, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Module.Basis.repr_self]
    fin_cases i <;> simp
  have hβ2_eq : β ^ 2 =
      ((-a * c * x ^ 2 - 2 * a * d * x * y - b * d * y ^ 2 : ℤ) : R) +
      ((b * x ^ 2 + d * y ^ 2 : ℤ) : R) * nb.basis 1 -
      ((a * x ^ 2 + c * y ^ 2 : ℤ) : R) * nb.basis 2 := by
    have hβ : β = (x : R) * nb.basis 1 + (y : R) * nb.basis 2 := by simp [β, zsmul_eq_mul]
    rw [hβ]
    calc
      ((x : R) * nb.basis 1 + (y : R) * nb.basis 2) ^ 2
          = (x : R) ^ 2 * nb.basis 1 ^ 2 + 2 * (x : R) * (y : R) * (nb.basis 1 * nb.basis 2) + (y : R) ^ 2 * nb.basis 2 ^ 2 := by ring
      _ = (x : R) ^ 2 * (((-a * c : ℤ) : R) + (b : R) * nb.basis 1 - (a : R) * nb.basis 2) +
            2 * (x : R) * (y : R) * ((-a * d : ℤ) : R) +
            (y : R) ^ 2 * (((-b * d : ℤ) : R) + (d : R) * nb.basis 1 - (c : R) * nb.basis 2) := by
            rw [hw1, hw2, hw12]
      _ = _ := by push_cast; ring
  have hβ2_repr : ∀ i, nb.basis.repr (β ^ 2) i =
      ![-a * c * x ^ 2 - 2 * a * d * x * y - b * d * y ^ 2,
        b * x ^ 2 + d * y ^ 2, -(a * x ^ 2 + c * y ^ 2)] i := by
    intro i
    have h0 : ((-a * c * x ^ 2 - 2 * a * d * x * y - b * d * y ^ 2 : ℤ) : R) =
        (-a * c * x ^ 2 - 2 * a * d * x * y - b * d * y ^ 2) • nb.basis 0 := by
      rw [nb.zero_eq_one, zsmul_eq_mul, mul_one]
    have h12' : ∀ (z : ℤ) (j : Fin 3), (z : R) * nb.basis j = z • nb.basis j := fun z j => by
      rw [zsmul_eq_mul]
    rw [hβ2_eq, h0, h12', h12']
    simp only [map_sub, map_add, map_zsmul, Finsupp.coe_sub, Finsupp.coe_add, Finsupp.coe_smul,
      Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Module.Basis.repr_self]
    fin_cases i <;> simp
  rw [Module.Basis.det_apply, Matrix.det_fin_three]
  have h1_repr : ∀ i, nb.basis.repr (1 : R) i = ![1, 0, 0] i := by
    intro i
    rw [← nb.zero_eq_one]
    fin_cases i <;> simp
  simp only [Module.Basis.toMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    h1_repr, hβ_repr, hβ2_repr]
  dsimp [dfForm, a, b, c, d]
  ring

private lemma linearIndependent_of_det_ne_zero {R : Type*} [CommRing R] (b : Module.Basis (Fin 3) ℤ R)
    (v : Fin 3 → R) (hdet : b.det v ≠ 0) : LinearIndependent ℤ v := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  let M : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of (fun r s => b.repr (v s) r)
  have hM_det : M.det = b.det v := by
    rw [Module.Basis.det_apply]
    rfl
  have hmul : M.mulVec c = 0 := by
    ext r
    simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, Pi.zero_apply]
    have hr := congr_arg (fun x => b.repr x r) hc
    simp only [map_sum, map_zsmul, Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, map_zero, Finsupp.coe_zero, Pi.zero_apply] at hr
    simpa [mul_comm] using hr
  have hadj : M.det • c = 0 := by
    calc
      M.det • c = (M.adjugate * M).mulVec c := by
        rw [Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
      _ = M.adjugate.mulVec (M.mulVec c) := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hmul, Matrix.mulVec_zero]
  have hi : M.det * c i = 0 := congr_fun hadj i
  rw [hM_det] at hi
  exact (mul_eq_zero.mp hi).resolve_left hdet

private lemma adjoin_shift_eq {R : Type*} [CommRing R] (nb : NormalBasis R) (α : R) :
    let x := nb.basis.repr α 1
    let y := nb.basis.repr α 2
    Algebra.adjoin ℤ ({α} : Set R) = Algebra.adjoin ℤ ({x • nb.basis 1 + y • nb.basis 2} : Set R) := by
  intro x y
  set u0 : ℤ := nb.basis.repr α 0
  set β : R := x • nb.basis 1 + y • nb.basis 2
  have hα : α = algebraMap ℤ R u0 + β := by
    have h := nb.basis.sum_repr α
    rw [Fin.sum_univ_three, nb.zero_eq_one] at h
    rw [← h]
    simp [u0, x, y, β, add_assoc]
  apply le_antisymm
  · refine Algebra.adjoin_le ?_
    rw [Set.singleton_subset_iff, SetLike.mem_coe, hα]
    exact Subalgebra.add_mem _ (algebraMap_mem _ u0) (Algebra.subset_adjoin (Set.mem_singleton β))
  · refine Algebra.adjoin_le ?_
    rw [Set.singleton_subset_iff, SetLike.mem_coe]
    have hβ : β = α - algebraMap ℤ R u0 := by rw [hα]; ring
    rw [hβ]
    exact Subalgebra.sub_mem _ (Algebra.subset_adjoin (Set.mem_singleton α)) (algebraMap_mem _ u0)

private lemma dfForm_neg {R : Type*} [CommRing R] (nb : NormalBasis R) (x y : ℤ) :
    dfForm nb (-x) (-y) = - dfForm nb x y := by
  dsimp [dfForm]
  ring

private lemma index_adjoin_of_det_ne_zero {R : Type*} [CommRing R] (nb : NormalBasis R)
    (x y : ℤ) (hdet : dfForm nb x y ≠ 0) :
    (Algebra.adjoin ℤ ({x • nb.basis 1 + y • nb.basis 2} : Set R)).toSubring.toAddSubgroup.index =
      (dfForm nb x y).natAbs := by
  set β : R := x • nb.basis 1 + y • nb.basis 2
  set H : AddSubgroup R := (Algebra.adjoin ℤ ({β} : Set R)).toSubring.toAddSubgroup
  let v : Fin 3 → R := ![1, β, β ^ 2]
  have hv_det : nb.basis.det v ≠ 0 := by
    rw [det_eq_neg_dfForm]
    exact neg_ne_zero.mpr hdet
  have hv_ind : LinearIndependent ℤ v := linearIndependent_of_det_ne_zero nb.basis v hv_det
  have hv_mem : ∀ i : Fin 3, v i ∈ H := by
    intro i
    change v i ∈ (Algebra.adjoin ℤ ({β} : Set R)).toSubring.toAddSubgroup
    fin_cases i
    · exact Subalgebra.one_mem _
    · exact Algebra.subset_adjoin (Set.mem_singleton β)
    · exact Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton β)) 2
  let vH : Fin 3 → H := fun i => ⟨v i, hv_mem i⟩
  have hvH_ind : LinearIndependent ℤ vH := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hc' : ∑ j : Fin 3, c j • v j = 0 := by
      have := congr_arg (fun z : H => (z : R)) hc
      simpa [AddSubmonoidClass.coe_finsetSum, AddSubgroupClass.coe_zsmul] using this
    exact Fintype.linearIndependent_iff.mp hv_ind c hc' i
  have hvH_span : ⊤ ≤ Submodule.span ℤ (Set.range vH) := by
    intro z _
    have hz : (z : R) ∈ (Algebra.adjoin ℤ ({β} : Set R)).toSubring.toAddSubgroup := z.2
    rw [adjoin_eq_span] at hz
    change (z : R) ∈ Submodule.span ℤ ({(1 : R), β, β ^ 2} : Set R) at hz
    rw [Submodule.mem_span_insert] at hz
    obtain ⟨a0, s1, hs1, hzs1⟩ := hz
    rw [Submodule.mem_span_insert] at hs1
    obtain ⟨a1, s2, hs2, hs1s2⟩ := hs1
    rw [Submodule.mem_span_singleton] at hs2
    obtain ⟨a2, rfl⟩ := hs2
    have hzeq : z = a0 • vH 0 + a1 • vH 1 + a2 • vH 2 := by
      ext
      simp only [AddSubgroup.coe_add, AddSubgroup.coe_zsmul, vH, v,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [hzs1, hs1s2]
      abel
    rw [hzeq]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩)
  let bH : Module.Basis (Fin 3) ℤ H := Module.Basis.mk hvH_ind hvH_span
  rw [AddSubgroup.index_eq_natAbs_det nb.basis H bH]
  have hcoe : (fun i : Fin 3 => (bH i : R)) = v := by
    ext i
    simp [bH, vH]
  rw [hcoe, det_eq_neg_dfForm, Int.natAbs_neg]

private lemma index_adjoin_eq_zero_of_dfForm_zero {R : Type*} [CommRing R] (nb : NormalBasis R)
    (x y : ℤ) (hzero : dfForm nb x y = 0) :
    (Algebra.adjoin ℤ ({x • nb.basis 1 + y • nb.basis 2} : Set R)).toSubring.toAddSubgroup.index = 0 := by
  set β : R := x • nb.basis 1 + y • nb.basis 2
  by_contra hm0
  set H : AddSubgroup R := (Algebra.adjoin ℤ ({β} : Set R)).toSubring.toAddSubgroup
  set m : ℕ := H.index
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
  have hmul_mem : ∀ r : R, (m : ℤ) • r ∈ H := by
    intro r
    have hq : m • (QuotientAddGroup.mk r : R ⧸ H) = 0 := by
      dsimp [m, H]
      rw [AddSubgroup.index]
      exact card_nsmul_eq_zero'
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hq
    simpa [natCast_zsmul] using hq
  let v : Fin 3 → R := ![1, β, β ^ 2]
  have hcoeff : ∀ j : Fin 3, ∃ c : Fin 3 → ℤ, (m : ℤ) • nb.basis j = ∑ i : Fin 3, c i • v i := by
    intro j
    have hj : (m : ℤ) • nb.basis j ∈ H := hmul_mem (nb.basis j)
    dsimp [H] at hj
    rw [adjoin_eq_span] at hj
    change (m : ℤ) • nb.basis j ∈ Submodule.span ℤ ({(1 : R), β, β ^ 2} : Set R) at hj
    rw [Submodule.mem_span_insert] at hj
    obtain ⟨a0, s1, hs1, h1⟩ := hj
    rw [Submodule.mem_span_insert] at hs1
    obtain ⟨a1, s2, hs2, h2⟩ := hs1
    rw [Submodule.mem_span_singleton] at hs2
    obtain ⟨a2, rfl⟩ := hs2
    refine ⟨![a0, a1, a2], ?_⟩
    rw [Fin.sum_univ_three]
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [h1, h2]
    abel
  choose A hA using hcoeff
  let B : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of (fun r s => nb.basis.repr (v s) r)
  let C : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of (fun i j => A j i)
  have hBC : B * C = (m : ℤ) • (1 : Matrix (Fin 3) (Fin 3) ℤ) := by
    ext r j
    simp only [Matrix.mul_apply, B, C, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    have hr := congr_arg (fun z => nb.basis.repr z r) (hA j)
    simp only [map_sum, map_zsmul, Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Module.Basis.repr_self, Finsupp.single_apply] at hr
    rw [Fin.sum_univ_three] at hr ⊢
    rw [mul_comm (nb.basis.repr (v 0) r), mul_comm (nb.basis.repr (v 1) r),
      mul_comm (nb.basis.repr (v 2) r)]
    rw [← hr]
    by_cases hrj : r = j
    · subst hrj; simp
    · simp [hrj, Ne.symm hrj]
  have hdet_eq := congr_arg Matrix.det hBC
  rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, Fintype.card_fin] at hdet_eq
  have hB_det : B.det = 0 := by
    have : B.det = nb.basis.det v := by rw [Module.Basis.det_apply]; rfl
    rw [this, det_eq_neg_dfForm, hzero, neg_zero]
  rw [hB_det, zero_mul] at hdet_eq
  simp only [mul_one] at hdet_eq
  have hm_ne : ((m : ℤ) ^ 3) ≠ 0 := pow_ne_zero 3 (Int.natCast_ne_zero.mpr hm_pos.ne')
  exact hm_ne hdet_eq.symm

theorem OMA.solution : type_of% @OMA.S_mo_326914.main := by
  intro K _ _ _ R hR _
  refine ⟨exists_normalBasis R hR, ?_⟩
  intro nb m hm
  constructor
  · rintro ⟨α, hα⟩
    have hadj := adjoin_shift_eq nb α
    set x := nb.basis.repr α 1
    set y := nb.basis.repr α 2
    set β := x • nb.basis 1 + y • nb.basis 2
    have hidx : (Algebra.adjoin ℤ ({β} : Set R)).toSubring.toAddSubgroup.index = m := by
      rw [← hadj]
      exact hα
    by_cases h0 : dfForm nb x y = 0
    · have hz := index_adjoin_eq_zero_of_dfForm_zero nb x y h0
      rw [hidx] at hz
      omega
    · have hpos := index_adjoin_of_det_ne_zero nb x y h0
      rw [hidx] at hpos
      rcases Int.natAbs_eq (dfForm nb x y) with h1 | h2
      · exact ⟨x, y, by rw [h1, hpos]⟩
      · refine ⟨-x, -y, ?_⟩
        rw [dfForm_neg, h2, hpos]
        simp
  · rintro ⟨x, y, hxy⟩
    have hne : dfForm nb x y ≠ 0 := by
      rw [hxy]
      exact Int.natCast_ne_zero.mpr hm.ne'
    refine ⟨x • nb.basis 1 + y • nb.basis 2, ?_⟩
    rw [index_adjoin_of_det_ne_zero nb x y hne, hxy, Int.natAbs_natCast]
