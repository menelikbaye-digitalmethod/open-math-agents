import OMAStatements.S_mo_346869

namespace BinaryCounterexample

open OMA.S_mo_346869 MvPolynomial

private abbrev Bin := Fin 4 → ℂ
private abbrev Pair := Fin 2 → ℂ
private abbrev Forms3 := OMA.S_mo_346869.Forms 3 3

private noncomputable def exponent (j : Fin 2) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 2 + Finsupp.single j.succ 1

private theorem coeff_prod3 (j : Fin 2) (a b c : Fin 3 → ℂ) :
    coeff (exponent j) (linForm a * linForm b * linForm c) =
      a j.succ * b 0 * c 0 + a 0 * b j.succ * c 0 + a 0 * b 0 * c j.succ := by
  fin_cases j <;>
    simp [exponent, linForm, Fin.sum_univ_three, C_mul_X_eq_monomial, add_mul, mul_add,
      monomial_mul, coeff_monomial, Finsupp.ext_iff, Fin.forall_fin_succ, Finsupp.single_apply]

-- These two coefficient constraints leave all the pure cubes in the kernel.
private noncomputable def cut : Forms3 →ₗ[ℂ] Pair :=
  LinearMap.pi fun j => (lcoeff ℂ (exponent j)).comp (homogeneousSubmodule (Fin 3) ℂ 3).subtype

private theorem cut_apply (F : Forms3) (j : Fin 2) : cut F j = coeff (exponent j) F.val := rfl

private def grad0 (z : Pair) (c : Bin) : ℂ :=
  3 * c 0 * z 0 ^ 2 + 2 * c 1 * z 0 * z 1 + c 2 * z 1 ^ 2

private def grad1 (z : Pair) (c : Bin) : ℂ :=
  c 1 * z 0 ^ 2 + 2 * c 2 * z 0 * z 1 + 3 * c 3 * z 1 ^ 2

private def point (L : Fin 2 → Fin 3 → ℂ) : Pair := fun i => L i 0

private noncomputable def push (L : Fin 2 → Fin 3 → ℂ) : Pair →ₗ[ℂ] Pair :=
  LinearMap.pi fun j => L 0 j.succ • LinearMap.proj 0 + L 1 j.succ • LinearMap.proj 1

private theorem push_apply (L : Fin 2 → Fin 3 → ℂ) (v : Pair) (j : Fin 2) :
    push L v j = L 0 j.succ * v 0 + L 1 j.succ * v 1 := rfl

private noncomputable def constraints (L : Fin 2 → Fin 3 → ℂ) : Bin →ₗ[ℂ] Pair :=
  cut.comp (substitute (d := 3) L)

-- Pulling back the constraints gives two directional derivatives of a binary cubic.
private theorem constraints_apply (L : Fin 2 → Fin 3 → ℂ) (c : Bin) (j : Fin 2) :
    constraints L c j = push L ![grad0 (point L) c, grad1 (point L) c] j := by
  calc
    constraints L c j = ∑ i : Fin 4, c i *
        coeff (exponent j) (linForm (L 0) ^ (3-i.val) * linForm (L 1) ^ i.val) := by
      simp [constraints, substitute, cut_apply, Finset.sum_apply, substitutedTerm, coeff_sum, coeff_smul, smul_eq_mul]
    _ = _ := by
      rw [Fin.sum_univ_four]
      change c 0 * coeff (exponent j) (linForm (L 0) ^ 3 * linForm (L 1) ^ 0) +
        c 1 * coeff (exponent j) (linForm (L 0) ^ 2 * linForm (L 1) ^ 1) +
        c 2 * coeff (exponent j) (linForm (L 0) ^ 1 * linForm (L 1) ^ 2) +
        c 3 * coeff (exponent j) (linForm (L 0) ^ 0 * linForm (L 1) ^ 3) = _
      simp only [pow_zero, pow_succ, one_mul, mul_one, ← mul_assoc, coeff_prod3,
        push_apply, Matrix.cons_val_zero, Matrix.cons_val_one, grad0, grad1, point]
      ring

private theorem constraints_vec (L : Fin 2 → Fin 3 → ℂ) (c : Bin) :
    constraints L c = push L ![grad0 (point L) c, grad1 (point L) c] :=
  funext (constraints_apply L c)

private theorem exponent_inj : Function.Injective exponent := by
  intro i j h
  fin_cases i <;> fin_cases j <;>
    simp [exponent, Finsupp.ext_iff, Fin.forall_fin_succ, Finsupp.single_apply] at h ⊢

private theorem cut_surj : Function.Surjective cut := by
  intro y
  let F : Forms3 := ⟨∑ j : Fin 2, monomial (exponent j) (y j), by
    rw [mem_homogeneousSubmodule]
    apply IsHomogeneous.sum _ _ _
    intro j _
    apply isHomogeneous_monomial
    simp [exponent, Finsupp.degree_single]⟩
  refine ⟨F, funext fun j => ?_⟩
  rw [cut_apply]
  change coeff (exponent j) (∑ j' : Fin 2, monomial (exponent j') (y j')) = y j
  simp only [coeff_sum, coeff_monomial, exponent_inj.eq_iff]
  simp

private theorem exists_evaluating (x : Fin 3 → ℂ) (hx : x ≠ 0) :
    ∃ F ∈ cut.ker, eval x (F : MvPolynomial (Fin 3) ℂ) ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  have hxi : x i ≠ 0 := hi
  let F : Forms3 := ⟨X i ^ 3, by
    rw [mem_homogeneousSubmodule, X_pow_eq_monomial]
    apply isHomogeneous_monomial
    simp [Finsupp.degree_single]⟩
  refine ⟨F, ?_, ?_⟩
  · apply LinearMap.mem_ker.mpr
    ext j
    rw [cut_apply]
    change coeff (exponent j) ((X i : MvPolynomial (Fin 3) ℂ)^3) = 0
    rw [X_pow_eq_monomial]
    fin_cases j <;> fin_cases i <;>
      simp [exponent, coeff_monomial, Finsupp.ext_iff, Fin.forall_fin_succ, Finsupp.single_apply]
  · change eval x ((X i : MvPolynomial (Fin 3) ℂ)^3) ≠ 0
    simpa using pow_ne_zero 3 hxi

private theorem dim_pair : Module.finrank ℂ Pair = 2 := by simp [Pair]
private theorem dim_bin : Module.finrank ℂ Bin = 4 := by simp [Bin]

private theorem dim_ker (A : Bin →ₗ[ℂ] Pair) :
    Module.finrank ℂ A.ker = 2 ↔ Function.Surjective A := by
  have hr := A.finrank_range_add_finrank_ker
  rw [dim_bin] at hr
  constructor
  · intro hk
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    rw [dim_pair]
    omega
  · intro hs
    rw [LinearMap.range_eq_top.mpr hs, finrank_top, dim_pair] at hr
    omega

private theorem comap_ker (L : Fin 2 → Fin 3 → ℂ) :
    cut.ker.comap (substitute (d := 3) L) = (constraints L).ker := by
  rw [constraints, LinearMap.ker_comp]

private def detOther (L : Fin 2 → Fin 3 → ℂ) : ℂ := L 0 1 * L 1 2 - L 1 1 * L 0 2

private theorem push_surj (L : Fin 2 → Fin 3 → ℂ) (hd : detOther L ≠ 0) :
    Function.Surjective (push L) := by
  intro y
  refine ⟨![(L 1 2 * y 0 - L 1 1 * y 1) / detOther L,
    (L 0 1 * y 1 - L 0 2 * y 0) / detOther L], funext fun j => ?_⟩
  fin_cases j <;>
    simp only [push_apply, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    field_simp [hd] <;> simp [detOther] <;> ring

private theorem grad_surj (z : Pair) (hz : z 0 ≠ 0) :
    Function.Surjective (fun c : Bin => (![grad0 z c, grad1 z c] : Pair)) := by
  intro y
  let b := y 1 / z 0 ^ 2
  let a := (y 0 - 2 * b * z 0 * z 1) / (3 * z 0 ^ 2)
  refine ⟨![a, b, 0, 0], funext fun j => ?_⟩
  fin_cases j <;> simp [grad0, grad1, a, b] <;> field_simp [hz] <;> ring

private theorem kernel_generic : Generic (fun L : Fin 2 → Fin 3 → ℂ =>
    Module.finrank ℂ (cut.ker.comap (substitute (d := 3) L)) = 2) := by
  let q : MvPolynomial (Fin 2 × Fin 3) ℂ :=
    X (0, 0) * (X (0, 1) * X (1, 2) - X (1, 1) * X (0, 2))
  have he (L : Fin 2 → Fin 3 → ℂ) :
      eval (Function.uncurry L) q = point L 0 * detOther L := by
    simp [q, Function.uncurry, point, detOther]
  refine ⟨q, ?_, ?_⟩
  · let L : Fin 2 → Fin 3 → ℂ := ![![1, 1, 0], ![0, 0, 1]]
    refine ⟨L, ?_, ?_⟩
    · rw [linearIndependent_fin2]
      constructor
      · intro h
        have h' := congrFun h 2
        change (1 : ℂ) = 0 at h'
        exact one_ne_zero h'
      · intro a h
        have h' := congrFun h 0
        norm_num [L, Pi.smul_apply] at h'
    · rw [he]
      change (1:ℂ) * (1 * 1 - 0 * 0) ≠ 0
      norm_num
  · intro L _ hq
    rw [he] at hq
    rw [comap_ker, dim_ker]
    intro y
    obtain ⟨v, hv⟩ := push_surj L (mul_ne_zero_iff.mp hq).2 y
    obtain ⟨c, hc⟩ := grad_surj (point L) (mul_ne_zero_iff.mp hq).1 v
    change (![grad0 (point L) c, grad1 (point L) c] : Pair) = v at hc
    exact ⟨c, by rw [constraints_vec, hc, hv]⟩

private theorem has_common_zero (L : Fin 2 → Fin 3 → ℂ)
    (hd : Module.finrank ℂ (cut.ker.comap (substitute (d := 3) L)) = 2) :
    ∃ z : Pair, z ≠ 0 ∧ ∀ c ∈ cut.ker.comap (substitute (d := 3) L), binaryValue c z = 0 := by
  have hsur := (dim_ker (constraints L)).mp (comap_ker L ▸ hd)
  have hpt : point L ≠ 0 := by
    intro hz
    obtain ⟨c, hc⟩ := hsur ![1,0]
    rw [constraints_vec, hz] at hc
    have he : (![grad0 (0 : Pair) c, grad1 (0 : Pair) c] : Pair) = 0 := by
      ext j
      fin_cases j <;> simp [grad0, grad1]
    rw [he, map_zero] at hc
    have hw := congrFun hc 0
    change (0:ℂ) = 1 at hw
    exact zero_ne_one hw
  have hpush : Function.Surjective (push L) := by
    intro y
    obtain ⟨c, hc⟩ := hsur y
    exact ⟨![grad0 (point L) c, grad1 (point L) c], (constraints_vec L c).symm.trans hc⟩
  refine ⟨point L, hpt, fun c hc => ?_⟩
  have hc0 : constraints L c = 0 := LinearMap.mem_ker.mp (comap_ker L ▸ hc)
  have hvec : (![grad0 (point L) c, grad1 (point L) c] : Pair) = 0 := by
    apply LinearMap.injective_iff_surjective.mpr hpush
    rw [map_zero, ← constraints_vec]
    exact hc0
  have ha : grad0 (point L) c = 0 := congrFun hvec 0
  have hb : grad1 (point L) c = 0 := congrFun hvec 1
  have hEuler : 3 * binaryValue c (point L) =
      point L 0 * grad0 (point L) c + point L 1 * grad1 (point L) c := by
    simp [binaryValue, Fin.sum_univ_four, grad0, grad1]
    ring
  have hthree : (3 : ℂ) * binaryValue c (point L) = 0 := by simpa [ha, hb] using hEuler
  exact (mul_eq_zero.mp hthree).resolve_left (by norm_num)

end BinaryCounterexample

open BinaryCounterexample in
theorem OMA.solution : type_of% @OMA.S_mo_346869.main := by
  refine ⟨3, 3, by decide, by decide, cut.ker, ?_, exists_evaluating, kernel_generic, fun L _ => has_common_zero L⟩
  have h := (cut.quotKerEquivOfSurjective cut_surj).finrank_eq
  rw [dim_pair] at h
  exact h
