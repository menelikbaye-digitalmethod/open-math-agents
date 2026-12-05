import OMAReductions.R_oeis_a003185_R2
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.MDifferentiable
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Transform

/-!
Proof of `OMA.R_oeis_a003185_R2.H3`: existence of a weight-2 modular form `E` on `Gamma0 96`
with `33 <= (1 - qExpansion 1 E).order`, constructed explicitly as
`E(z) = 2 * E2(96z) - E2(48z) = (1 / 48) * (E2 |[2] diag(96, 1) - E2 |[2] diag(48, 1))`.
-/

namespace OMA.P_oeis_a003185_R2_H3

open Complex UpperHalfPlane Matrix Matrix.SpecialLinearGroup CongruenceSubgroup
open ModularForm EisensteinSeries Filter Manifold
open scoped MatrixGroups ModularForm Topology

noncomputable section

private def M (m : ℕ) (hm : 0 < m) : GL (Fin 2) ℝ :=
  GeneralLinearGroup.mkOfDetNeZero !![(m : ℝ), 0; 0, 1] (by
    rw [Matrix.det_fin_two]
    simp [hm.ne'])

private lemma M_det (m : ℕ) (hm : 0 < m) : (M m hm).det.val = (m : ℝ) := by
  simp [M, Matrix.det_fin_two]

private lemma M_smul (m : ℕ) (hm : 0 < m) (τ : ℍ) :
    ((M m hm • τ : ℍ) : ℂ) = (m : ℂ) * τ := by
  rw [UpperHalfPlane.coe_smul_of_det_pos (by rw [M_det]; exact_mod_cast hm)]
  simp [M, num, denom]

private lemma M_slash (m : ℕ) (hm : 0 < m) (f : ℍ → ℂ) (τ : ℍ) :
    (f ∣[(2 : ℤ)] M m hm) τ = (m : ℂ) * f (M m hm • τ) := by
  have hdet : 0 < (M m hm : Matrix (Fin 2) (Fin 2) ℝ).det := by
    rw [← GeneralLinearGroup.val_det_apply, M_det]
    exact_mod_cast hm
  rw [ModularForm.slash_def]
  have hσ : σ (M m hm) = ContinuousAlgEquiv.refl ℝ ℂ := if_pos hdet
  have hden : denom (M m hm) τ = 1 := by simp [M, denom]
  have habs : |(M m hm).det.val| = (m : ℝ) := by
    rw [M_det, abs_of_nonneg (by positivity)]
  change (σ (M m hm)) (f (M m hm • τ)) * ↑|(M m hm).det.val| ^ ((2 : ℤ) - 1) *
      denom (M m hm) τ ^ (-(2 : ℤ)) = (m : ℂ) * f (M m hm • τ)
  rw [hσ, ContinuousAlgEquiv.refl_apply, hden, _root_.one_zpow, mul_one, habs]
  norm_num [mul_comm]

private lemma slash_smul_pos {k : ℤ} {g : GL (Fin 2) ℝ} (hg : 0 < g.det.val)
    (a : ℂ) (f : ℍ → ℂ) : (a • f) ∣[k] g = a • (f ∣[k] g) := by
  have hg' : 0 < (g : Matrix (Fin 2) (Fin 2) ℝ).det := by
    simpa [GeneralLinearGroup.val_det_apply] using hg
  have hσ : σ g = ContinuousAlgEquiv.refl ℝ ℂ := if_pos hg'
  ext τ
  change (σ g) (a * f (g • τ)) * ↑|g.det.val| ^ (k - 1) * denom g τ ^ (-k) =
    a * ((σ g) (f (g • τ)) * ↑|g.det.val| ^ (k - 1) * denom g τ ^ (-k))
  rw [hσ, ContinuousAlgEquiv.refl_apply, ContinuousAlgEquiv.refl_apply]
  ring

private lemma slash_sub {k : ℤ} (g : GL (Fin 2) ℝ) (f₁ f₂ : ℍ → ℂ) :
    (f₁ - f₂) ∣[k] g = f₁ ∣[k] g - f₂ ∣[k] g := by
  rw [sub_eq_add_neg, SlashAction.add_slash, SlashAction.neg_slash, sub_eq_add_neg]

private lemma D2_M_slash {m : ℕ} (hm : 0 < m) {A : SL(2, ℤ)} (hA : (A 1 0 : ZMod m) = 0) :
    let c' : ℤ := A 1 0 / (m : ℤ)
    let A' : SL(2, ℤ) :=
      ⟨!![A 0 0, (m : ℤ) * A 0 1; c', A 1 1], by
        have hdet : A.1.det = 1 := A.2
        have hdvd : (m : ℤ) ∣ A 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (A 1 0) m).mp hA
        have hc : (m : ℤ) * c' = A 1 0 := Int.mul_ediv_cancel' hdvd
        rw [Matrix.det_fin_two] at hdet ⊢
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        calc A 0 0 * A 1 1 - (m : ℤ) * A 0 1 * c'
            = A 0 0 * A 1 1 - A 0 1 * ((m : ℤ) * c') := by ring
          _ = A 0 0 * A 1 1 - A 0 1 * A 1 0 := by rw [hc]
          _ = 1 := hdet⟩
    (D2 A') ∣[(2 : ℤ)] M m hm = D2 A := by
  intro c' A'
  have hdvd : (m : ℤ) ∣ A 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (A 1 0) m).mp hA
  have hc : (m : ℤ) * c' = A 1 0 := Int.mul_ediv_cancel' hdvd
  ext τ
  rw [M_slash]
  simp only [D2, ModularGroup.denom_apply]
  rw [M_smul]
  have hA'10 : (A' 1 0 : ℂ) = (c' : ℂ) := by simp [A']
  have hA'11 : (A' 1 1 : ℂ) = (A 1 1 : ℂ) := by simp [A']
  have hden_eq : (A' 1 0 : ℂ) * ((m : ℂ) * τ) + A' 1 1 = (A 1 0 : ℂ) * τ + A 1 1 := by
    rw [hA'10, hA'11]
    have hcC : (m : ℂ) * (c' : ℂ) = (A 1 0 : ℂ) := by exact_mod_cast hc
    calc (c' : ℂ) * ((m : ℂ) * (τ : ℂ)) + (A 1 1 : ℂ)
        = ((m : ℂ) * (c' : ℂ)) * (τ : ℂ) + (A 1 1 : ℂ) := by ring
      _ = (A 1 0 : ℂ) * (τ : ℂ) + (A 1 1 : ℂ) := by rw [hcC]
  rw [hden_eq, hA'10]
  have hcC : (m : ℂ) * (c' : ℂ) = (A 1 0 : ℂ) := by exact_mod_cast hc
  calc (m : ℂ) * (2 * ↑Real.pi * Complex.I * (c' : ℂ) / ((A 1 0 : ℂ) * τ + A 1 1))
      = 2 * ↑Real.pi * Complex.I * ((m : ℂ) * (c' : ℂ)) / ((A 1 0 : ℂ) * τ + A 1 1) := by ring
    _ = 2 * ↑Real.pi * Complex.I * (A 1 0 : ℂ) / ((A 1 0 : ℂ) * τ + A 1 1) := by rw [hcC]

private lemma mapGL_apply (X : SL(2, ℤ)) (i j : Fin 2) :
    (mapGL ℝ X : Matrix (Fin 2) (Fin 2) ℝ) i j = (X i j : ℝ) := by
  simp [mapGL_coe_matrix]

private lemma E2_M_slash {m : ℕ} (hm : 0 < m) {A : SL(2, ℤ)} (hA : (A 1 0 : ZMod m) = 0) :
    (E2 ∣[(2 : ℤ)] M m hm) ∣[(2 : ℤ)] mapGL ℝ A =
      E2 ∣[(2 : ℤ)] M m hm - (1 / (2 * riemannZeta 2)) • D2 A := by
  have hdvd : (m : ℤ) ∣ A 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (A 1 0) m).mp hA
  have hc : (m : ℤ) * (A 1 0 / (m : ℤ)) = A 1 0 := Int.mul_ediv_cancel' hdvd
  let c' : ℤ := A 1 0 / (m : ℤ)
  let A' : SL(2, ℤ) :=
    ⟨!![A 0 0, (m : ℤ) * A 0 1; c', A 1 1], by
      have hdet : A.1.det = 1 := A.2
      rw [Matrix.det_fin_two] at hdet ⊢
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      calc A 0 0 * A 1 1 - (m : ℤ) * A 0 1 * c'
          = A 0 0 * A 1 1 - A 0 1 * ((m : ℤ) * c') := by ring
        _ = A 0 0 * A 1 1 - A 0 1 * A 1 0 := by rw [hc]
        _ = 1 := hdet⟩
  have hmat : M m hm * mapGL ℝ A = mapGL ℝ A' * M m hm := by
    ext i j
    simp only [GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, mapGL_apply]
    fin_cases i <;> fin_cases j <;> simp [M, A']
    · ring
    · exact_mod_cast (by linarith [hc] : A 1 0 = c' * (m : ℤ))
  have hdetM : 0 < (M m hm).det.val := by rw [M_det]; exact_mod_cast hm
  rw [← SlashAction.slash_mul, hmat, SlashAction.slash_mul]
  change (E2 ∣[(2 : ℤ)] A') ∣[(2 : ℤ)] M m hm = _
  rw [E2_slash_action A', slash_sub, slash_smul_pos hdetM]
  congr 2
  exact D2_M_slash hm hA

private lemma isBoundedAtImInfty_D2 (γ : SL(2, ℤ)) : IsBoundedAtImInfty (D2 γ) := by
  by_cases hγ : γ 1 0 = 0
  · have hzero : D2 γ = 0 := by ext z; simp [D2, hγ]
    rw [hzero]
    exact Asymptotics.isBigO_zero 1 atImInfty
  · rw [IsBoundedAtImInfty, BoundedAtFilter]
    refine Asymptotics.isBigO_iff.mpr ⟨2 * Real.pi, ?_⟩
    rw [UpperHalfPlane.atImInfty, Filter.eventually_comap, Filter.eventually_atTop]
    refine ⟨1, fun b hb z hzb => ?_⟩
    subst hzb
    simp only [D2, ModularGroup.denom_apply, norm_div, Pi.one_apply, norm_one, mul_one]
    have hnum : ‖2 * (Real.pi : ℂ) * Complex.I * (γ 1 0 : ℂ)‖ = 2 * Real.pi * |(γ 1 0 : ℝ)| := by
      simp [abs_of_pos Real.pi_pos]
    have hden_im : |(γ 1 0 : ℝ)| * z.im ≤ ‖(γ 1 0 : ℂ) * z + γ 1 1‖ := by
      have him : ((γ 1 0 : ℂ) * z + γ 1 1).im = (γ 1 0 : ℝ) * z.im := by
        simp [mul_im]
      have hz0 : 0 ≤ z.im := by linarith
      calc |(γ 1 0 : ℝ)| * z.im = |(γ 1 0 : ℝ)| * |z.im| := by rw [abs_of_nonneg hz0]
        _ = |(γ 1 0 : ℝ) * z.im| := (abs_mul _ _).symm
        _ = |((γ 1 0 : ℂ) * z + γ 1 1).im| := by rw [him]
        _ ≤ ‖(γ 1 0 : ℂ) * z + γ 1 1‖ := Complex.abs_im_le_norm _
    have hpos : 0 < |(γ 1 0 : ℝ)| * z.im := by
      have h1 : (0 : ℝ) < |(γ 1 0 : ℝ)| := abs_pos.mpr (by exact_mod_cast hγ)
      positivity
    rw [hnum, div_le_iff₀ (lt_of_lt_of_le hpos hden_im)]
    calc 2 * Real.pi * |(γ 1 0 : ℝ)|
        = 2 * Real.pi * |(γ 1 0 : ℝ)| * 1 := (mul_one _).symm
      _ ≤ 2 * Real.pi * |(γ 1 0 : ℝ)| * z.im :=
          mul_le_mul_of_nonneg_left hb (by positivity)
      _ = 2 * Real.pi * (|(γ 1 0 : ℝ)| * z.im) := by ring
      _ ≤ 2 * Real.pi * ‖(γ 1 0 : ℂ) * z + γ 1 1‖ := by
          gcongr

private lemma isBoundedAtImInfty_E2_M_SL {m : ℕ} (hm : 0 < m) (γ : SL(2, ℤ)) :
    IsBoundedAtImInfty ((E2 ∣[(2 : ℤ)] M m hm) ∣[(2 : ℤ)] mapGL ℝ γ) := by
  let u : ℤ := (m : ℤ) * γ 0 0
  let v : ℤ := γ 1 0
  have huv_ne : u ≠ 0 ∨ v ≠ 0 := by
    by_contra h
    push Not at h
    have hdet := γ.2
    rw [Matrix.det_fin_two] at hdet
    have hu0 : γ 0 0 = 0 := by
      have : (m : ℤ) * γ 0 0 = 0 := h.1
      exact (mul_eq_zero.mp this).resolve_left (by exact_mod_cast hm.ne')
    have hv0 : γ 1 0 = 0 := h.2
    rw [hu0, hv0] at hdet
    norm_num at hdet
  let d : ℤ := (Int.gcd u v : ℤ)
  have hd_pos : 0 < d := by
    have hg : 0 < Int.gcd u v := by
      rw [Nat.pos_iff_ne_zero, ne_eq, Int.gcd_eq_zero_iff]
      tauto
    exact Int.natCast_pos.mpr hg
  have hdu : d ∣ u := Int.gcd_dvd_left u v
  have hdv : d ∣ v := Int.gcd_dvd_right u v
  let u' : ℤ := u / d
  let v' : ℤ := v / d
  have hu' : d * u' = u := Int.mul_ediv_cancel' hdu
  have hv' : d * v' = v := Int.mul_ediv_cancel' hdv
  have hbez : u * Int.gcdA u v + v * Int.gcdB u v = d := by
    simpa [d, mul_comm] using (Int.gcd_eq_gcd_ab u v).symm
  have hbez' : u' * Int.gcdA u v + v' * Int.gcdB u v = 1 := by
    apply mul_left_cancel₀ hd_pos.ne'
    calc d * (u' * Int.gcdA u v + v' * Int.gcdB u v)
        = (d * u') * Int.gcdA u v + (d * v') * Int.gcdB u v := by ring
      _ = u * Int.gcdA u v + v * Int.gcdB u v := by rw [hu', hv']
      _ = d * 1 := by rw [hbez, mul_one]
  let γ' : SL(2, ℤ) :=
    ⟨!![u', -Int.gcdB u v; v', Int.gcdA u v], by
      rw [Matrix.det_fin_two]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith⟩
  let B : GL (Fin 2) ℝ := (mapGL ℝ γ')⁻¹ * (M m hm * mapGL ℝ γ)
  have hB10 : B 1 0 = 0 := by
    have hinv : ((mapGL ℝ γ')⁻¹ : GL (Fin 2) ℝ) = mapGL ℝ (γ'⁻¹) :=
      (map_inv (mapGL ℝ) γ').symm
    change (↑((mapGL ℝ γ')⁻¹ * (M m hm * mapGL ℝ γ)) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0
    rw [hinv, GeneralLinearGroup.coe_mul, GeneralLinearGroup.coe_mul]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, mapGL_apply, M]
    have h10 : ((γ'⁻¹ : SL(2, ℤ)) 1 0 : ℝ) = -(v' : ℝ) := by
      have h : (γ'⁻¹ : SL(2, ℤ)) 1 0 = -γ' 1 0 := by simp [SL2_inv_expl γ']
      have hv : γ' 1 0 = v' := rfl
      rw [h, hv, Int.cast_neg]
    have h11 : ((γ'⁻¹ : SL(2, ℤ)) 1 1 : ℝ) = (u' : ℝ) := by
      have h : (γ'⁻¹ : SL(2, ℤ)) 1 1 = γ' 0 0 := by simp [SL2_inv_expl γ']
      have hu : γ' 0 0 = u' := rfl
      rw [h, hu]
    rw [h10, h11]
    have h0 : (-v' : ℝ) * u + u' * v = 0 := by
      have : (-v') * u + u' * v = 0 := by
        calc (-v') * u + u' * v = (-v') * (d * u') + u' * (d * v') := by rw [hu', hv']
          _ = 0 := by ring
      exact_mod_cast this
    simpa [u, v, mul_assoc] using h0
  have hdecomp : M m hm * mapGL ℝ γ = mapGL ℝ γ' * B := by simp [B]
  rw [← SlashAction.slash_mul, hdecomp, SlashAction.slash_mul]
  change IsBoundedAtImInfty ((E2 ∣[(2 : ℤ)] γ') ∣[(2 : ℤ)] B)
  rw [E2_slash_action γ']
  refine IsBoundedAtImInfty.slash 2 hB10 ?_
  have hD : IsBoundedAtImInfty ((1 / (2 * riemannZeta 2)) • D2 γ') :=
    (isBoundedAtImInfty_D2 γ').const_smul_left _
  exact isBoundedAtImInfty_E2.sub hD

private lemma MDiff.const_smul_fun {f : ℍ → ℂ} (hf : MDiff f) (c : ℂ) :
    MDiff (c • f) := fun τ => (hf τ).const_smul c

private def E_fn : ℍ → ℂ :=
  (1 / 48 : ℂ) • (E2 ∣[(2 : ℤ)] M 96 (by norm_num) - E2 ∣[(2 : ℤ)] M 48 (by norm_num))

private def E_form : ModularForm (Gamma0 96) 2 where
  toFun := E_fn
  slash_action_eq' g hg := by
    rcases Subgroup.mem_map.mp hg with ⟨A, hA, rfl⟩
    have h96 : (A 1 0 : ZMod 96) = 0 := hA
    have h48 : (A 1 0 : ZMod 48) = 0 := by
      have hdvd96 : (96 : ℤ) ∣ A 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 96).mp h96
      have hdvd48 : (48 : ℤ) ∣ A 1 0 := dvd_trans (by norm_num) hdvd96
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 48).mpr hdvd48
    have hdet1 : 0 < (mapGL ℝ A).det.val := by simp
    dsimp [E_fn]
    rw [slash_smul_pos hdet1, slash_sub, E2_M_slash (by norm_num) h96,
      E2_M_slash (by norm_num) h48]
    congr 1
    ext τ
    simp
  holo' := by
    refine MDiff.const_smul_fun ?_ (1 / 48 : ℂ)
    exact (E2_mdifferentiable.slash 2 (M 96 (by norm_num))).sub
      (E2_mdifferentiable.slash 2 (M 48 (by norm_num)))
  bdd_at_cusps' {c} hc := by
    have hcSL : IsCusp c 𝒮ℒ := hc.mono fun g hg => by
      rcases Subgroup.mem_map.mp hg with ⟨A, _, rfl⟩
      exact ⟨A, rfl⟩
    obtain ⟨γ, hγ⟩ := isCusp_SL2Z_iff'.mp hcSL
    rw [OnePoint.isBoundedAt_iff hγ.symm]
    have hdet1 : 0 < (mapGL ℝ γ).det.val := by simp
    dsimp [E_fn]
    rw [slash_smul_pos hdet1, slash_sub]
    exact ((isBoundedAtImInfty_E2_M_SL (by norm_num) γ).sub
      (isBoundedAtImInfty_E2_M_SL (by norm_num) γ)).const_smul_left _

private def c_coeff (k : ℕ) : ℂ :=
  if k = 0 then 1
  else (if 96 ∣ k then -48 * (ArithmeticFunction.sigma 1 (k / 96) : ℂ) else 0) -
    (if 48 ∣ k then -24 * (ArithmeticFunction.sigma 1 (k / 48) : ℂ) else 0)

private lemma hasSum_E2_M {m : ℕ} (hm : 0 < m) (τ : ℍ) :
    HasSum (fun k : ℕ =>
      (if m ∣ k then
        (if k / m = 0 then 1 else -24 * (ArithmeticFunction.sigma 1 (k / m) : ℂ)) else 0) •
        Function.Periodic.qParam 1 (τ : ℂ) ^ k)
      (E2 (M m hm • τ)) := by
  have hbase := hasSum_qExpansion_E2 (z := M m hm • τ)
  have hq : Complex.exp (2 * ↑Real.pi * Complex.I * ↑(M m hm • τ)) =
      Function.Periodic.qParam 1 (τ : ℂ) ^ m := by
    simp only [Function.Periodic.qParam, ofReal_one, div_one, M_smul]
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  have hinj : Function.Injective (fun n : ℕ => m * n) := mul_right_injective₀ hm.ne'
  refine (hinj.hasSum_iff ?_).mp ?_
  · intro k hk
    have hndvd : ¬ (m ∣ k) := fun ⟨n, hn⟩ => hk ⟨n, hn.symm⟩
    simp [hndvd]
  · refine hbase.congr_fun fun n => ?_
    have hdiv : (m * n) / m = n := Nat.mul_div_right n hm
    have hdvd : m ∣ m * n := dvd_mul_right m n
    simp only [Function.comp_def, hdvd, ↓reduceIte, hdiv, hq, ← pow_mul]

private lemma hasSum_E_form (τ : ℍ) :
    HasSum (fun k : ℕ => c_coeff k • Function.Periodic.qParam 1 (τ : ℂ) ^ k) (E_form τ) := by
  have h96 := (hasSum_E2_M (m := 96) (by norm_num) τ).const_smul (2 : ℂ)
  have h48 := hasSum_E2_M (m := 48) (by norm_num) τ
  have hE : (E_form τ : ℂ) = 2 * E2 (M 96 (by norm_num) • τ) - E2 (M 48 (by norm_num) • τ) := by
    change E_fn τ = _
    dsimp [E_fn]
    simp only [M_slash]
    ring
  rw [hE]
  refine (h96.sub h48).congr_fun fun k => ?_
  by_cases hk : k = 0
  · subst hk
    simp [c_coeff]
    norm_num
  · have hnz96 : k / 96 ≠ 0 → 96 ∣ k → k / 96 ≠ 0 := fun h _ => h
    have hd96 : 96 ∣ k → k / 96 ≠ 0 := fun hd hz => hk (Nat.eq_zero_of_dvd_of_div_eq_zero hd hz)
    have hd48 : 48 ∣ k → k / 48 ≠ 0 := fun hd hz => hk (Nat.eq_zero_of_dvd_of_div_eq_zero hd hz)
    by_cases h96d : 96 ∣ k <;> by_cases h48d : 48 ∣ k
    · simp [c_coeff, hk, h96d, h48d, hd96 h96d, hd48 h48d, smul_eq_mul]; ring
    · exact absurd (dvd_trans (by norm_num) h96d) h48d
    · simp [c_coeff, hk, h96d, h48d, hd48 h48d, smul_eq_mul]
    · simp [c_coeff, hk, h96d, h48d]

theorem proof_main : OMA.R_oeis_a003185_R2.H3 := by
  refine ⟨E_form, ?_⟩
  have hcoeff : ∀ k : ℕ, k < 33 → (1 - qExpansion 1 E_form).coeff k = 0 := by
    intro k hk
    have hk_eq := ModularFormClass.qExpansion_coeff_unique one_pos
      OMA.R_oeis_a003185_R2.level_period (f := E_form) hasSum_E_form k
    rw [map_sub, ← hk_eq]
    rcases eq_or_ne k 0 with rfl | hk0
    · simp [c_coeff]
    · have h96 : ¬ (96 ∣ k) := fun h => by
        have := Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) h
        omega
      have h48 : ¬ (48 ∣ k) := fun h => by
        have := Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) h
        omega
      simp [c_coeff, hk0, h96, h48, PowerSeries.coeff_one]
  exact PowerSeries.le_order (1 - qExpansion 1 E_form) 33 fun i hi =>
    hcoeff i (by exact_mod_cast hi)

end

end OMA.P_oeis_a003185_R2_H3

theorem OMA.solution : OMA.R_oeis_a003185_R2.H3 :=
  OMA.P_oeis_a003185_R2_H3.proof_main
