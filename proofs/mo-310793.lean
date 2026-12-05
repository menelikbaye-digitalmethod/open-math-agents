import OMAStatements.S_mo_310793

/-!
# Counterexample to higher homology vanishing of LSym^k(m) (MathOverflow 310793)

Over `R = ℚ[X₀, X₁, X₂]` and `m = (X₀, X₁, X₂)`, we construct the standard Koszul free
resolution `0 → P₂ → P₁ → P₀ → m → 0` and exhibit the `S₂`-invariant 1-cycle
`S = ∑ i, (f_i ⊗ e_i + e_i ⊗ f_i) ∈ (P₁ ⊗ P₀ ⊕ P₀ ⊗ P₁)^{S₂}`.
Projecting the `(P₁ ⊗ P₀)` component to `(f₀, e₀)` and taking constant term yields `1`, whereas
every boundary `d₂^⊗(w)` has entries in `m` and thus constant term `0`. Hence `H₁(LSym²(m)) ≠ 0`.
-/

namespace OMA.P310793

open OMA.S_mo_310793
open scoped TensorProduct

abbrev R := MvPolynomial (Fin 3) ℚ

abbrev koszulRank : ℕ → ℕ
  | 0 => 3
  | 1 => 3
  | 2 => 1
  | _ + 3 => 0

abbrev koszulP (i : ℕ) : Type := Fin (koszulRank i) → R

noncomputable def x (i : Fin 3) : R := MvPolynomial.X i

lemma x_mem (i : Fin 3) : x i ∈ maxIdeal ℚ 3 :=
  Ideal.subset_span ⟨i, rfl⟩

lemma x_ne_zero (i : Fin 3) : x i ≠ 0 :=
  MvPolynomial.X_ne_zero i

noncomputable def d0Fun (v : Fin 3 → R) : Fin 3 → R
  | 0 => v 1 * x 2 - v 2 * x 1
  | 1 => v 2 * x 0 - v 0 * x 2
  | 2 => v 0 * x 1 - v 1 * x 0

noncomputable def d0 : koszulP 1 →ₗ[R] koszulP 0 where
  toFun := d0Fun
  map_add' u v := by
    funext i
    fin_cases i <;> simp [d0Fun] <;> ring
  map_smul' r v := by
    funext i
    fin_cases i <;> simp [d0Fun, smul_eq_mul] <;> ring

noncomputable def d1Fun (w : Fin 1 → R) : Fin 3 → R
  | 0 => w 0 * x 0
  | 1 => w 0 * x 1
  | 2 => w 0 * x 2

noncomputable def d1 : koszulP 2 →ₗ[R] koszulP 1 where
  toFun := d1Fun
  map_add' a b := by
    funext i
    fin_cases i <;> simp [d1Fun] <;> ring
  map_smul' r a := by
    funext i
    fin_cases i <;> simp [d1Fun, smul_eq_mul] <;> ring

noncomputable def koszulD : ∀ i, koszulP (i + 1) →ₗ[R] koszulP i
  | 0 => d0
  | 1 => d1
  | _ + 2 => 0

noncomputable def koszulAug : koszulP 0 →ₗ[R] maxIdeal ℚ 3 where
  toFun u :=
    ⟨u 0 * x 0 + u 1 * x 1 + u 2 * x 2, by
      refine Ideal.add_mem (maxIdeal ℚ 3) (Ideal.add_mem (maxIdeal ℚ 3) ?_ ?_) ?_ <;>
        exact Ideal.mul_mem_left (maxIdeal ℚ 3) _ (x_mem _)⟩
  map_add' u v := by
    apply Subtype.ext
    simp only [Pi.add_apply, Submodule.coe_add]
    ring
  map_smul' r u := by
    apply Subtype.ext
    simp only [Pi.smul_apply, smul_eq_mul, SetLike.val_smul, RingHom.id_apply]
    ring

lemma koszulAug_surj : Function.Surjective koszulAug := by
  rintro ⟨y, hy⟩
  rw [maxIdeal, Submodule.mem_span_range_iff_exists_fun] at hy
  obtain ⟨c, rfl⟩ := hy
  refine ⟨c, Subtype.ext ?_⟩
  simp [koszulAug, Fin.sum_univ_three, x]

private lemma div_x0_of_coeff0 (p : R)
    (hp : (MvPolynomial.finSuccEquiv ℚ 2 p).coeff 0 = 0) :
    ∃ q : R, p = q * x 0 := by
  let e := MvPolynomial.finSuccEquiv ℚ 2
  have h1 : Polynomial.X * (e p).divX + Polynomial.C ((e p).coeff 0) = e p :=
    Polynomial.X_mul_divX_add (e p)
  rw [hp, map_zero, add_zero] at h1
  refine ⟨e.symm (e p).divX, ?_⟩
  apply e.injective
  rw [map_mul, e.apply_symm_apply, show e (x 0) = Polynomial.X from MvPolynomial.finSuccEquiv_X_zero]
  rw [mul_comm, h1]

private lemma div_x0_of_mul (a b : R) (h : a * x 1 = b * x 0) :
    ∃ q : R, a = q * x 0 := by
  let e := MvPolynomial.finSuccEquiv ℚ 2
  have he := congrArg (fun t => (e t).coeff 0) h
  have hx0 : e (x 0) = Polynomial.X := MvPolynomial.finSuccEquiv_X_zero
  have hx1 : e (x 1) = Polynomial.C (MvPolynomial.X 0) :=
    MvPolynomial.finSuccEquiv_X_succ (j := 0)
  simp only [map_mul, hx0, hx1, Polynomial.coeff_mul_C, Polynomial.coeff_mul_X_zero] at he
  have h0 : (e a).coeff 0 = 0 := mul_right_cancel₀ (MvPolynomial.X_ne_zero 0) he
  exact div_x0_of_coeff0 a h0

lemma koszul_exact_succ_zero (v : koszulP 1) :
    d0 v = 0 ↔ v ∈ Set.range d1 := by
  constructor
  · intro hv
    have h0 : v 1 * x 2 - v 2 * x 1 = 0 := congrFun hv 0
    have h1 : v 2 * x 0 - v 0 * x 2 = 0 := congrFun hv 1
    have h2 : v 0 * x 1 - v 1 * x 0 = 0 := congrFun hv 2
    obtain ⟨w, hw⟩ := div_x0_of_mul (v 0) (v 1) (sub_eq_zero.mp h2)
    refine ⟨fun _ => w, ?_⟩
    funext i
    fin_cases i
    · dsimp [d1, d1Fun]; exact hw.symm
    · have : w * x 1 * x 0 = v 1 * x 0 := by
        calc w * x 1 * x 0 = (w * x 0) * x 1 := by ring
          _ = v 0 * x 1 := by rw [← hw]
          _ = v 1 * x 0 := sub_eq_zero.mp h2
      dsimp [d1, d1Fun]
      exact mul_right_cancel₀ (x_ne_zero 0) this
    · have : w * x 2 * x 0 = v 2 * x 0 := by
        calc w * x 2 * x 0 = (w * x 0) * x 2 := by ring
          _ = v 0 * x 2 := by rw [← hw]
          _ = v 2 * x 0 := (sub_eq_zero.mp h1).symm
      dsimp [d1, d1Fun]
      exact mul_right_cancel₀ (x_ne_zero 0) this
  · rintro ⟨w, rfl⟩
    funext i
    fin_cases i <;> simp [d0, d0Fun, d1, d1Fun] <;> ring

lemma koszul_exact_zero (u : koszulP 0) :
    koszulAug u = 0 ↔ u ∈ Set.range d0 := by
  constructor
  · intro hu
    have hsum : u 0 * x 0 + u 1 * x 1 + u 2 * x 2 = 0 := congrArg Subtype.val hu
    let e := MvPolynomial.finSuccEquiv ℚ 2
    let e1 := MvPolynomial.finSuccEquiv ℚ 1
    have hx0 : e (x 0) = Polynomial.X := MvPolynomial.finSuccEquiv_X_zero
    have hx1 : e (x 1) = Polynomial.C (MvPolynomial.X 0) :=
    MvPolynomial.finSuccEquiv_X_succ (j := 0)
    have hx2 : e (x 2) = Polynomial.C (MvPolynomial.X 1) :=
      MvPolynomial.finSuccEquiv_X_succ (j := 1)
    have hc0 := congrArg (fun t => (e t).coeff 0) hsum
    simp only [map_add, map_mul, Polynomial.coeff_add,
      hx0, hx1, hx2, Polynomial.coeff_mul_X_zero, Polynomial.coeff_mul_C, zero_add] at hc0
    have hc1 := congrArg (fun t => (e1 t).coeff 0) hc0
    have hy0 : e1 (MvPolynomial.X 0) = Polynomial.X := MvPolynomial.finSuccEquiv_X_zero
    have hy1 : e1 (MvPolynomial.X 1) = Polynomial.C (MvPolynomial.X 0) :=
      MvPolynomial.finSuccEquiv_X_succ (j := 0)
    simp only [map_add, map_mul, map_zero, Polynomial.coeff_add, Polynomial.coeff_zero,
      hy0, hy1, Polynomial.coeff_mul_X_zero, Polynomial.coeff_mul_C, zero_add] at hc1
    have hc1z : (e1 ((e (u 2)).coeff 0)).coeff 0 = 0 :=
      mul_right_cancel₀ (MvPolynomial.X_ne_zero 0) hc1
    have hdiv1 : Polynomial.X * (e1 ((e (u 2)).coeff 0)).divX +
        Polynomial.C ((e1 ((e (u 2)).coeff 0)).coeff 0) = e1 ((e (u 2)).coeff 0) :=
      Polynomial.X_mul_divX_add _
    rw [hc1z, map_zero, add_zero] at hdiv1
    let a : MvPolynomial (Fin 2) ℚ := e1.symm (e1 ((e (u 2)).coeff 0)).divX
    have ha2 : (e (u 2)).coeff 0 = a * MvPolynomial.X 0 := by
      apply e1.injective
      rw [map_mul, e1.apply_symm_apply, hy0, mul_comm, hdiv1]
    have ha1 : (e (u 1)).coeff 0 = -(a * MvPolynomial.X 1) := by
      have hmul : ((e (u 1)).coeff 0 + a * MvPolynomial.X 1) * MvPolynomial.X 0 = 0 := by
        calc ((e (u 1)).coeff 0 + a * MvPolynomial.X 1) * MvPolynomial.X 0
            = (e (u 1)).coeff 0 * MvPolynomial.X 0 + (a * MvPolynomial.X 0) * MvPolynomial.X 1 := by
              ring
          _ = (e (u 1)).coeff 0 * MvPolynomial.X 0 + (e (u 2)).coeff 0 * MvPolynomial.X 1 := by
              rw [ha2]
          _ = 0 := hc0
      have hsum0 : (e (u 1)).coeff 0 + a * MvPolynomial.X 1 = 0 :=
        mul_eq_zero.mp hmul |>.resolve_right (MvPolynomial.X_ne_zero 0)
      exact eq_neg_of_add_eq_zero_left hsum0
    let v0 : R := e.symm (Polynomial.C a)
    have hv0_1 : (e (u 1 + v0 * x 2)).coeff 0 = 0 := by
      simp only [map_add, map_mul, Polynomial.coeff_add, hx2, Polynomial.coeff_mul_C,
        e.apply_symm_apply, Polynomial.coeff_C_zero, v0, ha1]
      ring
    have hv0_2 : (e (v0 * x 1 - u 2)).coeff 0 = 0 := by
      simp only [map_sub, map_mul, Polynomial.coeff_sub, hx1, Polynomial.coeff_mul_C,
        e.apply_symm_apply, Polynomial.coeff_C_zero, v0, ha2]
      ring
    obtain ⟨v2, hv2⟩ := div_x0_of_coeff0 (u 1 + v0 * x 2) hv0_1
    obtain ⟨v1, hv1⟩ := div_x0_of_coeff0 (v0 * x 1 - u 2) hv0_2
    let v : Fin 3 → R := fun
      | 0 => v0
      | 1 => v1
      | 2 => v2
    refine ⟨v, ?_⟩
    have hd1 : d0 v 1 = u 1 := by
      change v 2 * x 0 - v 0 * x 2 = u 1
      change v2 * x 0 - v0 * x 2 = u 1
      rw [← hv2]
      ring
    have hd2 : d0 v 2 = u 2 := by
      change v 0 * x 1 - v 1 * x 0 = u 2
      change v0 * x 1 - v1 * x 0 = u 2
      rw [← hv1]
      ring
    have hd0_0 : d0 v 0 = u 0 := by
      have hdiff : (d0 v 0 - u 0) * x 0 = 0 := by
        calc (d0 v 0 - u 0) * x 0
            = (d0 v 0 * x 0 + d0 v 1 * x 1 + d0 v 2 * x 2) -
                (u 0 * x 0 + u 1 * x 1 + u 2 * x 2) := by rw [hd1, hd2]; ring
          _ = 0 - 0 := by
              rw [hsum]
              congr 1
              change (v 1 * x 2 - v 2 * x 1) * x 0 + (v 2 * x 0 - v 0 * x 2) * x 1 +
                (v 0 * x 1 - v 1 * x 0) * x 2 = 0
              ring
          _ = 0 := sub_self 0
      exact sub_eq_zero.mp (mul_eq_zero.mp hdiff |>.resolve_right (x_ne_zero 0))
    funext i
    fin_cases i <;> [exact hd0_0; exact hd1; exact hd2]
  · rintro ⟨v, rfl⟩
    apply Subtype.ext
    simp only [koszulAug, LinearMap.coe_mk, AddHom.coe_mk, d0, d0Fun, ZeroMemClass.coe_zero]
    ring

noncomputable def koszulRes : FreeResolution ℚ 3 koszulP where
  free i := inferInstance
  d := koszulD
  aug := koszulAug
  aug_surjective := koszulAug_surj
  exact_zero := koszul_exact_zero
  exact_succ i :=
    match i with
    | 0 => koszul_exact_succ_zero
    | 1 => fun w => by
      constructor
      · intro hw
        refine ⟨0, ?_⟩
        have h0 : w 0 * x 0 = 0 := congrFun hw 0
        have hw0 : w 0 = 0 := mul_eq_zero.mp h0 |>.resolve_right (x_ne_zero 0)
        have hzw : w = 0 := by funext j; fin_cases j; exact hw0
        rw [hzw, map_zero]
      · rintro ⟨y, rfl⟩
        simp [koszulD]
    | _ + 2 => fun y => by
      constructor
      · intro _
        refine ⟨0, ?_⟩
        rw [map_zero]
        exact (Subsingleton.elim y 0).symm
      · intro _
        simp [koszulD]

noncomputable def basis (i : Fin 3) : Fin 3 → R := Pi.single i 1

noncomputable def S10 : koszulP 1 ⊗[R] koszulP 0 :=
  ∑ i : Fin 3, basis i ⊗ₜ[R] basis i

noncomputable def S01 : koszulP 0 ⊗[R] koszulP 1 :=
  ∑ i : Fin 3, basis i ⊗ₜ[R] basis i

noncomputable def S : (koszulP 1 ⊗[R] koszulP 0) × (koszulP 0 ⊗[R] koszulP 1) :=
  (S10, S01)

lemma S_invariant : swap1 koszulP S = S := by
  ext <;> simp [S, swap1, S10, S01, map_sum, TensorProduct.comm_tmul]

lemma S_cycle : tensorD1 koszulRes S = 0 := by
  simp only [tensorD1, LinearMap.coe_mk, AddHom.coe_mk, S, S10, S01, map_sum,
    TensorProduct.map_tmul, LinearMap.id_coe, id_eq, koszulRes, koszulD]
  have hd : ∀ i : Fin 3, d0 (basis i) =
      match i with
      | 0 => x 1 • basis 2 - x 2 • basis 1
      | 1 => x 2 • basis 0 - x 0 • basis 2
      | 2 => x 0 • basis 1 - x 1 • basis 0 := by
    intro i
    fin_cases i <;>
    · funext j
      fin_cases j <;> simp [d0, d0Fun, basis, Pi.single_apply, Fin.ext_iff]
  simp only [Fin.sum_univ_three, Fin.isValue]
  rw [hd 0, hd 1, hd 2]
  simp only [TensorProduct.sub_tmul, TensorProduct.tmul_sub,
    TensorProduct.smul_tmul, TensorProduct.tmul_smul]
  abel

noncomputable def proj00 : (koszulP 1 ⊗[R] koszulP 0) →ₗ[R] R :=
  TensorProduct.lift
    { toFun := fun u =>
        { toFun := fun v => u 0 * v 0
          map_add' := fun v₁ v₂ => by simp [mul_add]
          map_smul' := fun r v => by simp [smul_eq_mul]; ring }
      map_add' := fun u₁ u₂ => by
        ext v
        simp [add_mul]
      map_smul' := fun r u => by
        ext v
        simp [smul_eq_mul]
        ring }

lemma proj00_S10 : proj00 S10 = 1 := by
  simp [S10, Fin.sum_univ_three, proj00, basis, map_add, TensorProduct.lift.tmul]

lemma constantCoeff_proj00_d1 (t : koszulP 2 ⊗[R] koszulP 0) :
    MvPolynomial.constantCoeff (proj00 (TensorProduct.map d1 LinearMap.id t)) = 0 := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul w u =>
    have hd : d1 w 0 = w 0 * x 0 := rfl
    simp only [TensorProduct.map_tmul, LinearMap.id_coe, id_eq, proj00,
      TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hd]
    simp [x]
  | add a b ha hb => simp [map_add, ha, hb]

lemma constantCoeff_proj00_d0 (t : koszulP 1 ⊗[R] koszulP 1) :
    MvPolynomial.constantCoeff (proj00 (TensorProduct.map LinearMap.id d0 t)) = 0 := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul u v =>
    have hd : d0 v 0 = v 1 * x 2 - v 2 * x 1 := rfl
    simp only [TensorProduct.map_tmul, LinearMap.id_coe, id_eq, proj00,
      TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hd]
    simp [x]
  | add a b ha hb => simp [map_add, ha, hb]

lemma S_not_boundary :
    ∀ w : (koszulP 2 ⊗[R] koszulP 0) × (koszulP 1 ⊗[R] koszulP 1) × (koszulP 0 ⊗[R] koszulP 2),
      tensorD2 koszulRes w ≠ S := by
  intro w hw
  have h1 : (tensorD2 koszulRes w).1 = S10 := congrArg Prod.fst hw
  have hc := congrArg (fun t => MvPolynomial.constantCoeff (proj00 t)) h1
  simp only [tensorD2, LinearMap.coe_mk, AddHom.coe_mk, koszulRes, koszulD] at hc
  rw [map_sub, map_sub, constantCoeff_proj00_d1, constantCoeff_proj00_d0, sub_zero, proj00_S10, map_one] at hc
  exact zero_ne_one hc

end OMA.P310793

open OMA.P310793 OMA.S_mo_310793 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_310793.main) := by
  intro h
  obtain ⟨w, _, hw⟩ := h ℚ 3 (by decide) koszulP koszulRes S S_invariant S_cycle
  exact S_not_boundary w hw
