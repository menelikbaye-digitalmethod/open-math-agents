import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.DirichletCharacter.GaussSum
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.NumberTheory.LSeries.Linearity

-- Credit: @samuelkahessay
/-!
Write Gχ(n) for the Gauss sum of χ with additive frequency n and χ₀ for
its primitive character. For g = gcd(n,q), we prove the coefficient identity
Gχ(n) = χ₀⁻¹(n/g) Gχ(g). Thus each divisor stratum uses an ordinary
multiplicative twist with a fixed Gauss multiplier. For primitive χ the
standard formula gives Gχ(n) = χ⁻¹(n) Gχ(1) on all indices.

At s = 1 + i/(k+1), complex conjugation takes s to 2-s and negates the
additive phase. Since (-D)(-A) = 1 modulo q, the Fourier weights for these
two numerators are conjugates. Purely imaginary values of the normalized
character components therefore give the required minus sign after inversion.
The identity theorem extends the sampled equalities to the plane. Undoing
the normalization contributes exactly (q²)^(1-s).
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R1

open Complex Filter
open scoped ComplexConjugate Topology

/-- Absolute convergence of the original elliptic Dirichlet series. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], ∀ s : ℂ, 3 / 2 < s.re →
    LSeriesSummable (fun n : ℕ ↦ (E.LFunction n : ℂ)) s

/-- Scalar critical-line test for Gauss-weighted multiplicative twists.
Each character is tested independently. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], ∃ N : ℕ, 0 < N ∧
    ∀ (q : ℕ) [NeZero q], N ∣ q → ∀ χ : DirichletCharacter ℂ q,
      ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
        (∀ s : ℂ, 3 / 2 < s.re →
          F s = (((q : ℝ) ^ 2 : ℝ) : ℂ) ^ ((s - 1) / 2) *
            (((2 * Real.pi : ℝ) : ℂ) ^ (-s) * Complex.Gamma s) *
            LSeries (fun n : ℕ ↦ let g := n.gcd q
              (E.LFunction n : ℂ) * (χ.primitiveCharacter⁻¹ ((n / g : ℕ) : ZMod χ.conductor) *
                gaussSum χ (ZMod.stdAddChar.mulShift (g : ZMod q)))) s) ∧
        ∀ k : ℕ, (F (1 + (1 / ((k : ℂ) + 1)) * Complex.I)).re = 0

/-- On the stratum gcd(n,q)=g the Gauss weight is an ordinary primitive
character evaluated at n/g, times a constant depending only on g. If that
constant is nonzero the conductor divides q/g, so the lift used below drops
out of the formula. This includes the principal character and frequency zero. -/
lemma gauss_weight_gcd {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (n : ℕ) :
    gaussSum χ (ZMod.stdAddChar.mulShift (n : ZMod q)) =
      χ.primitiveCharacter⁻¹ ((n / n.gcd q : ℕ) : ZMod χ.conductor) *
        gaussSum χ (ZMod.stdAddChar.mulShift (n.gcd q : ZMod q)) := by
  let g := n.gcd q
  let k := q / g
  let m := n / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ (NeZero.pos q)
  have hgk : g * k = q := Nat.mul_div_cancel' (Nat.gcd_dvd_right n q)
  have hgm : g * m = n := Nat.mul_div_cancel' (Nat.gcd_dvd_left n q)
  have hkq : k ∣ q := ⟨g, by rw [mul_comm, hgk]⟩
  have hm : IsUnit (m : ZMod k) := (ZMod.isUnit_iff_coprime _ _).mpr
    (Nat.coprime_div_gcd_div_gcd hg)
  obtain ⟨u, hu⟩ := ZMod.unitsMap_surjective hkq hm.unit
  have hmod : u.val.val ≡ m [MOD k] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    calc
      (u.val.val : ZMod k) = ZMod.cast (u : ZMod q) := ZMod.natCast_val _
      _ = ((ZMod.unitsMap hkq u : (ZMod k)ˣ) : ZMod k) := rfl
      _ = m := by rw [hu, hm.unit_spec]
  have hshift : (g : ZMod q) * u.val = n := by
    rw [← ZMod.natCast_zmod_val u.val, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff]
    simpa only [hgk, hgm] using hmod.mul_left' g
  let e := ZMod.stdAddChar.mulShift (g : ZMod q)
  have hus : gaussSum χ (ZMod.stdAddChar.mulShift (n : ZMod q)) = χ⁻¹ u.val * gaussSum χ e := by
    rw [← gaussSum_mulShift_eq χ e u]
    simp only [e, AddChar.mulShift_mulShift, hshift]
  rw [hus]
  change _ = χ.primitiveCharacter⁻¹ (m : ZMod χ.conductor) * gaussSum χ e
  by_cases hz : gaussSum χ e = 0
  · simp [hz]
  have henn : e.mulShift (k : ZMod q) = 1 := by
    simp only [e, AddChar.mulShift_mulShift, ← Nat.cast_mul, hgk, ZMod.natCast_self,
      AddChar.mulShift_zero]
  have hcond : χ.conductor ∣ k := χ.conductor_dvd_of_mem_conductorSet
    (factorsThrough_of_gaussSum_ne_zero e hkq henn hz)
  have hval : (u.val.val : ZMod χ.conductor) = m :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hmod.of_dvd hcond)
  have hχ : χ u.val = χ.primitiveCharacter (m : ZMod χ.conductor) := by
    calc
      χ u.val = (DirichletCharacter.changeLevel χ.conductor_dvd_level χ.primitiveCharacter) u.val :=
        by rw [χ.changeLevel_primitiveCharacter]
      _ = χ.primitiveCharacter (ZMod.cast u.val) :=
        DirichletCharacter.changeLevel_eq_cast_of_dvd _ _ u
      _ = χ.primitiveCharacter (m : ZMod χ.conductor) := by
        rw [← ZMod.natCast_zmod_val u.val, ZMod.cast_natCast χ.conductor_dvd_level, hval]
  simp only [MulChar.inv_apply_eq_inv', hχ]

lemma gauss_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (n : ℕ) :
    ‖gaussSum χ (ZMod.stdAddChar.mulShift (n : ZMod q))‖ ≤ (q : ℝ) := by
  rw [gaussSum]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : ZMod q, (1 : ℝ) := Finset.sum_le_sum fun x _ ↦ by
      simpa [AddChar.mulShift_apply, ZMod.stdAddChar_apply, norm_mul, Circle.norm_coe] using χ.norm_le_one x
    _ = _ := by simp

lemma gauss_summable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {a : ℕ → ℂ} {s : ℂ} (ha : LSeriesSummable a s) :
    LSeriesSummable (fun n : ℕ ↦ a n * gaussSum χ (ZMod.stdAddChar.mulShift (n : ZMod q))) s := by
  apply Summable.of_norm_bounded (ha.norm.mul_left (q : ℝ))
  intro n
  simp only [LSeries.norm_term_eq, norm_mul]
  split_ifs
  · simp
  · simpa [mul_div_assoc, mul_left_comm, mul_comm, mul_assoc] using
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (gauss_bound χ n) (norm_nonneg (a n)))
        (Real.rpow_nonneg (Nat.cast_nonneg n) s.re)

/-- Invert the Gauss weights in the numerator variable, including at
nonunit frequencies n. -/
lemma recover_phase {q : ℕ} [NeZero q] {u v : ZMod q} (huv : u * v = 1) (n : ℕ) :
    ∑ χ : DirichletCharacter ℂ q, χ v * gaussSum χ (ZMod.stdAddChar.mulShift (n : ZMod q)) =
      (q.totient : ℂ) * ZMod.stdAddChar ((n : ZMod q) * u) := by
  classical
  have hu : IsUnit u := isUnit_iff_exists_inv.mpr ⟨v, huv⟩
  have hv : u⁻¹ = v := ZMod.inv_eq_of_mul_eq_one q u v huv
  simp only [gaussSum, Finset.mul_sum, AddChar.mulShift_apply, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, ← hv, DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu]
  simp [mul_comm]

lemma recover_series {q : ℕ} [NeZero q] {u v : ZMod q} (huv : u * v = 1)
    {a : ℕ → ℂ} {s : ℂ} (ha : LSeriesSummable a s) :
    ∑ χ : DirichletCharacter ℂ q, χ v * LSeries
      (fun n : ℕ ↦ a n * gaussSum χ (ZMod.stdAddChar.mulShift (n : ZMod q))) s =
      (q.totient : ℂ) * LSeries (fun n : ℕ ↦ a n * ZMod.stdAddChar ((n : ZMod q) * u)) s := by
  let T (χ : DirichletCharacter ℂ q) (n : ℕ) :=
    a n * gaussSum χ (ZMod.stdAddChar.mulShift (n : ZMod q))
  have heq : (∑ χ : DirichletCharacter ℂ q, χ v • T χ) =
      (q.totient : ℂ) • (fun n : ℕ ↦ a n * ZMod.stdAddChar ((n : ZMod q) * u)) := by
    funext n
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, T]
    calc
      _ = a n * ∑ χ : DirichletCharacter ℂ q, χ v *
          gaussSum χ (ZMod.stdAddChar.mulShift (n : ZMod q)) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = _ := by rw [recover_phase huv]; ring
  have hh := congrArg (fun f : ℕ → ℂ ↦ LSeries f s) heq
  rw [LSeries_sum (fun χ _ ↦ (gauss_summable χ ha).smul (χ v)), LSeries_smul] at hh
  simpa only [LSeries_smul, T] using hh

lemma phase_int {q : ℕ} [NeZero q] (b : ℤ) (n : ℕ) :
    ZMod.stdAddChar ((n : ZMod q) * (b : ZMod q)) =
      Complex.exp (2 * Real.pi * Complex.I * n * (((b : ℝ) / (q : ℝ) : ℝ) : ℂ)) := by
  rw [← Int.cast_natCast n, ← Int.cast_mul, ZMod.stdAddChar_coe]
  push_cast
  congr 1
  ring

lemma unique_right {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (h : ∀ s : ℂ, 3 / 2 < s.re → f s = g s) : f = g := by
  apply (hf.differentiableOn.analyticOnNhd isOpen_univ).eq_of_eventuallyEq
    (hg.differentiableOn.analyticOnNhd isOpen_univ) (z₀ := (2 : ℂ))
  exact Filter.eventuallyEq_of_mem ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
    (show 3 / 2 < (2 : ℂ).re by norm_num)) h

lemma unique_samples {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (h : ∀ k : ℕ, f (1 + (1 / ((k : ℂ) + 1)) * I) = g (1 + (1 / ((k : ℂ) + 1)) * I)) :
    f = g := by
  let z (k : ℕ) : ℂ := 1 + (1 / ((k : ℂ) + 1)) * I
  have ht : Tendsto z atTop (𝓝 (1 : ℂ)) := by
    simpa [z] using (tendsto_const_nhds (x := (1 : ℂ))).add
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℂ)).mul_const I)
  have hne (k : ℕ) : z k ≠ 1 := by
    have hn : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero k)
    simp [z, hn, Complex.I_ne_zero]
  have ht' : Tendsto z atTop (𝓝[≠] (1 : ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht, .of_forall hne⟩
  apply (hf.differentiableOn.analyticOnNhd isOpen_univ).eq_of_frequently_eq
    (hg.differentiableOn.analyticOnNhd isOpen_univ)
  exact ht'.frequently (Frequently.of_forall h)

lemma conj_real_power (x : ℝ) (hx : 0 ≤ x) (s : ℂ) :
    conj ((x : ℂ) ^ s) = (x : ℂ) ^ conj s := by
  rw [Complex.cpow_conj _ _ (by rw [Complex.arg_ofReal_of_nonneg hx]; exact Real.pi_ne_zero.symm),
    Complex.conj_ofReal]

lemma conjugate_twist (a : ℕ → ℤ) (r : ℝ) (s : ℂ) :
    conj (LSeries (fun n : ℕ ↦ (a n : ℂ) * exp (2 * Real.pi * I * n * (r : ℂ))) (conj s)) =
      LSeries (fun n : ℕ ↦ (a n : ℂ) * exp (2 * Real.pi * I * n * ((-r : ℝ) : ℂ))) s := by
  rw [LSeries, Complex.conj_tsum, LSeries]
  apply tsum_congr
  intro n
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term]
  simp only [LSeries.term, if_neg hn, map_div₀, map_mul, map_intCast, ← Complex.exp_conj,
    map_ofNat, conj_ofReal, conj_I, map_natCast, Complex.ofReal_neg]
  rw [← Complex.conj_cpow _ _ (by rw [Complex.natCast_arg]; exact Real.pi_ne_zero.symm),
    map_natCast]
  congr 2
  ring

/-- Reconstruct the normalized continuation of one rational twist as a
finite sum of entire character components. -/
lemma reconstruct {q : ℕ} [NeZero q] {a : ℕ → ℂ} {P W L : ℂ → ℂ}
    {F : DirichletCharacter ℂ q → ℂ → ℂ} (v : ZMod q) (b : ℤ)
    (hbv : (b : ZMod q) * v = 1)
    (ha : ∀ s : ℂ, 3 / 2 < s.re → LSeriesSummable a s)
    (hF : ∀ χ, Differentiable ℂ (F χ)) (hW : Differentiable ℂ W) (hL : Differentiable ℂ L)
    (hFS : ∀ χ s, 3 / 2 < s.re → F χ s = W s * P s *
      LSeries (fun n : ℕ ↦ a n * gaussSum χ (ZMod.stdAddChar.mulShift (n : ZMod q))) s)
    (hLS : ∀ s : ℂ, 3 / 2 < s.re → L s = P s * LSeries (fun n : ℕ ↦ a n *
      exp (2 * Real.pi * I * n * (((b : ℝ) / (q : ℝ) : ℝ) : ℂ))) s) (s : ℂ) :
    ∑ χ : DirichletCharacter ℂ q, χ v * F χ s = (q.totient : ℂ) * (W s * L s) := by
  apply congrFun (unique_right (f := fun s ↦ ∑ χ : DirichletCharacter ℂ q, χ v * F χ s)
    (g := fun s ↦ (q.totient : ℂ) * (W s * L s))
    (Differentiable.fun_sum fun χ _ ↦ (hF χ).const_mul _) ((hW.mul hL).const_mul _) ?_) s
  intro z hz
  simp only [hFS _ _ hz, hLS _ hz]
  have h := recover_series hbv (ha z hz)
  simp_rw [phase_int b] at h
  calc
    _ = (W z * P z) * ∑ χ : DirichletCharacter ℂ q, χ v *
        LSeries (fun n : ℕ ↦ a n * gaussSum χ (ZMod.stdAddChar.mulShift (n : ZMod q))) z := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = _ := by rw [h]; ring

lemma char_conj_of_inverse {q : ℕ} [NeZero q] {u v : ZMod q} (huv : u * v = 1)
    (χ : DirichletCharacter ℂ q) : conj (χ u) = χ v := by
  have hχ : χ u * χ v = 1 := by rw [← map_mul, huv, map_one]
  calc
    conj (χ u) = χ⁻¹ u := MulChar.star_apply' χ u
    _ = (χ u)⁻¹ := MulChar.inv_apply_eq_inv' χ u
    _ = χ v := inv_eq_of_mul_eq_one_right hχ

lemma positive_modulus (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (conv : ∀ s : ℂ, 3 / 2 < s.re → LSeriesSummable (fun n : ℕ ↦ (E.LFunction n : ℂ)) s)
    (q : ℕ) [NeZero q] (A D : ℤ) (had : (A : ZMod q) * (D : ZMod q) = 1)
    (F : DirichletCharacter ℂ q → ℂ → ℂ) (hF : ∀ χ, Differentiable ℂ (F χ))
    (hFS : ∀ χ s, 3 / 2 < s.re → F χ s =
      (((q : ℝ) ^ 2 : ℝ) : ℂ) ^ ((s - 1) / 2) *
        (((2 * Real.pi : ℝ) : ℂ) ^ (-s) * Gamma s) *
        LSeries (fun n : ℕ ↦ (E.LFunction n : ℂ) *
          gaussSum χ (ZMod.stdAddChar.mulShift (n : ZMod q))) s)
    (hline : ∀ χ (k : ℕ), (F χ (1 + (1 / ((k : ℂ) + 1)) * I)).re = 0)
    (L₁ L₂ : ℂ → ℂ) (d₁ : Differentiable ℂ L₁) (d₂ : Differentiable ℂ L₂)
    (e₁ : ∀ s : ℂ, 3 / 2 < s.re → L₁ s = ((2 * Real.pi : ℝ) : ℂ) ^ (-s) * Gamma s *
      LSeries (fun n : ℕ ↦ (E.LFunction n : ℂ) *
        exp (2 * Real.pi * I * n * ((-(D : ℝ) / (q : ℝ) : ℝ) : ℂ))) s)
    (e₂ : ∀ s : ℂ, 3 / 2 < s.re → L₂ s = ((2 * Real.pi : ℝ) : ℂ) ^ (-s) * Gamma s *
      LSeries (fun n : ℕ ↦ (E.LFunction n : ℂ) *
        exp (2 * Real.pi * I * n * (((A : ℝ) / (q : ℝ) : ℝ) : ℂ))) s) :
    ∀ s : ℂ, L₁ s = -(((q : ℝ) ^ 2 : ℝ) : ℂ) ^ (1 - s) * L₂ (2 - s) := by
  let Q : ℂ := (((q : ℝ) ^ 2 : ℝ) : ℂ)
  have hQ : Q ≠ 0 := Complex.ofReal_ne_zero.mpr
    (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne q)))
  let W (s : ℂ) := Q ^ ((s - 1) / 2)
  let P (s : ℂ) := ((2 * Real.pi : ℝ) : ℂ) ^ (-s) * Gamma s
  have hW : Differentiable ℂ W :=
    ((differentiable_id.sub_const 1).div_const 2).const_cpow (.inl hQ)
  have Wconj (s : ℂ) : conj (W s) = W (conj s) := by
    dsimp only [W, Q]
    rw [conj_real_power _ (sq_nonneg _)]
    simp only [map_div₀, map_sub, map_one, map_ofNat]
  let u : ZMod q := (-D : ℤ)
  let v : ZMod q := (-A : ℤ)
  have hvu : v * u = 1 := by simpa [u, v] using had
  have huv : u * v = 1 := (mul_comm u v).trans hvu
  have hleft := reconstruct (P := P) (W := W) v (-D) huv conv hF hW d₁ hFS
    (by simpa [P] using e₁)
  let Lbar (s : ℂ) := conj (L₂ (conj s))
  have dbar : Differentiable ℂ Lbar := fun s ↦ differentiableAt_conj_conj_iff.mpr (d₂ _)
  have hright := reconstruct (P := P) (W := W) (L := Lbar) u (-A) hvu conv hF hW dbar hFS (by
    intro s hs
    dsimp [Lbar, P]
    rw [e₂ (conj s) (by simpa using hs), map_mul, map_mul, ← Gamma_conj, conj_conj,
      conjugate_twist E.LFunction]
    rw [conj_real_power _ (by positivity)]
    simp [neg_div])
  have hφ : (q.totient : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr
    (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  have hn : (fun s ↦ W s * L₁ s) = (fun s ↦ -(W (2 - s) * L₂ (2 - s))) := by
    apply unique_samples (hW.mul d₁) (((hW.mul d₂).comp (differentiable_const 2 |>.sub
      differentiable_id)).neg)
    intro k
    let z : ℂ := 1 + (1 / ((k : ℂ) + 1)) * I
    have hz : conj z = 2 - z := by simp [z]; ring
    have hneg (χ : DirichletCharacter ℂ q) : F χ z = -conj (F χ z) := by
      apply Complex.ext
      · simp only [Complex.neg_re, Complex.conj_re, show (F χ z).re = 0 from hline χ k, neg_zero]
      · simp
    have hc := congrArg (fun w : ℂ ↦ -conj w) (hright z)
    change -(conj (∑ χ : DirichletCharacter ℂ q, χ u * F χ z)) =
      -(conj ((q.totient : ℂ) * (W z * Lbar z))) at hc
    simp only [map_sum, map_mul, map_natCast, Lbar, conj_conj, Wconj, hz] at hc
    change W z * L₁ z = -(W (2 - z) * L₂ (2 - z))
    apply mul_left_cancel₀ hφ
    rw [← hleft, mul_neg, ← hc, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun χ _ ↦ by
      rw [char_conj_of_inverse huv, ← mul_neg, ← hneg χ]
  intro s
  have h := congrFun hn s
  have hw : W (2 - s) = W s * Q ^ (1 - s) := by
    dsimp only [W]
    rw [← Complex.cpow_add _ _ hQ]
    congr 1
    ring
  apply mul_left_cancel₀ (show W s ≠ 0 from Complex.cpow_ne_zero_iff.mpr (.inl hQ))
  change W s * L₁ s = W s * (-(Q ^ (1 - s)) * L₂ (2 - s))
  calc
    _ = -(W (2 - s) * L₂ (2 - s)) := h
    _ = _ := by rw [hw]; ring

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1.H2 := by
  intro conv spectral E _
  obtain ⟨N, hN, components⟩ := spectral E
  refine ⟨N, hN, ?_⟩
  intro A B C D hdet hdiv hc
  wlog hp : 0 < C generalizing A B C D
  · have h := this (-A) (-B) (-C) (-D) (by simpa using hdet)
        (dvd_neg.mpr hdiv) (neg_ne_zero.mpr hc) (by omega)
    simpa only [Int.cast_neg, neg_neg, div_neg, neg_div, neg_sq] using h
  lift C to ℕ using hp.le
  have hC : 0 < C := by exact_mod_cast hp
  let : NeZero C := ⟨hC.ne'⟩
  have hd : N ∣ C := by exact_mod_cast hdiv
  have had : (A : ZMod C) * (D : ZMod C) = 1 := by
    have h := congrArg (fun z : ℤ ↦ (z : ZMod C)) hdet
    simpa using h
  choose F dF series line using components C hd
  apply positive_modulus E (conv E) C A D had F dF _ line
  intro χ s hs
  have hcoeff := funext fun n : ℕ ↦ congrArg (fun w : ℂ ↦ (E.LFunction n : ℂ) * w)
    (gauss_weight_gcd χ n)
  rw [hcoeff]
  exact series χ s hs

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R1
