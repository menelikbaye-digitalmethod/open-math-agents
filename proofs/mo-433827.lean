import OMAStatements.S_mo_433827

open OMA.S_mo_433827 MeasureTheory

namespace MO433827Proof

private lemma restrict_pi_Icc (m : ℕ) :
    (volume : Measure (Fin m → ℝ)).restrict
      (Set.pi Set.univ (fun _ => Set.Icc 0 (2 * Real.pi))) =
    Measure.pi (fun _ : Fin m => volume.restrict (Set.Icc 0 (2 * Real.pi))) := by
  symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.restrict_apply (MeasurableSet.univ_pi hs)]
  have hinter : Set.pi Set.univ s ∩ Set.pi Set.univ (fun _ : Fin m => Set.Icc 0 (2 * Real.pi)) =
      Set.pi Set.univ (fun i => s i ∩ Set.Icc 0 (2 * Real.pi)) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_pi, Set.mem_univ, forall_true_left, forall_and]
  rw [hinter]
  change (Measure.pi (fun _ : Fin m => volume))
    (Set.pi Set.univ (fun i => s i ∩ Set.Icc 0 (2 * Real.pi))) = _
  rw [Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Measure.restrict_apply (hs i)]

private lemma integral_exp_int_Icc (k : ℤ) :
    ∫ θ in Set.Icc 0 (2 * Real.pi), Complex.exp (Complex.I * (k : ℂ) * θ) =
      if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by positivity)]
  by_cases hk : k = 0
  · subst hk
    simp [intervalIntegral.integral_const]
  · rw [if_neg hk]
    have hne : Complex.I * (k : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hk)
    let f : ℝ → ℂ := fun θ => (Complex.I * (k : ℂ))⁻¹ * Complex.exp (Complex.I * (k : ℂ) * θ)
    have hderiv : ∀ θ ∈ Set.uIcc 0 (2 * Real.pi),
        HasDerivAt f (Complex.exp (Complex.I * (k : ℂ) * θ)) θ := by
      intro θ _
      have h1 : HasDerivAt (fun t : ℝ => Complex.I * (k : ℂ) * (t : ℂ))
          (Complex.I * (k : ℂ) * 1) θ :=
        (hasDerivAt_id θ).ofReal_comp.const_mul (Complex.I * (k : ℂ))
      have h2 : HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)))
          (Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) * (Complex.I * (k : ℂ) * 1)) θ :=
        h1.cexp
      have h3 : HasDerivAt f
          ((Complex.I * (k : ℂ))⁻¹ *
            (Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) * (Complex.I * (k : ℂ) * 1))) θ :=
        h2.const_mul (Complex.I * (k : ℂ))⁻¹
      have hval : (Complex.I * (k : ℂ))⁻¹ *
          (Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) * (Complex.I * (k : ℂ) * 1)) =
          Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) := by
        rw [mul_one, mul_left_comm, inv_mul_cancel₀ hne, mul_one]
      rwa [hval] at h3
    have hint : IntervalIntegrable (fun θ : ℝ => Complex.exp (Complex.I * (k : ℂ) * θ))
        volume 0 (2 * Real.pi) :=
      (by continuity : Continuous fun θ : ℝ =>
        Complex.exp (Complex.I * (k : ℂ) * θ)).intervalIntegrable 0 (2 * Real.pi)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hexp : Complex.exp (Complex.I * (k : ℂ) * ↑(2 * Real.pi)) = 1 := by
      have harg : Complex.I * (k : ℂ) * ↑(2 * Real.pi) =
          (k : ℂ) * (2 * ↑Real.pi * Complex.I) := by
        push_cast
        ring
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I k
    dsimp [f]
    rw [mul_zero, Complex.exp_zero, hexp, mul_one, sub_self]

private lemma prod_tsum_fin (n : ℕ) : ∀ (f : Fin n → ℕ → ℂ),
    (∀ i, Summable (fun k => ‖f i k‖)) →
    (∏ i : Fin n, ∑' k : ℕ, f i k) = (∑' x : Fin n → ℕ, ∏ i : Fin n, f i (x i)) ∧
      Summable (fun x : Fin n → ℕ => ∏ i : Fin n, ‖f i (x i)‖) := by
  induction n with
  | zero =>
    intro f _
    have hs : HasSum (fun x : Fin 0 → ℕ => ∏ i : Fin 0, ‖f i (x i)‖) 1 := by
      have h1 : (fun x : Fin 0 → ℕ => ∏ i : Fin 0, ‖f i (x i)‖) = fun _ => (1 : ℝ) := by
        ext x; exact Fin.prod_univ_zero _
      rw [h1]
      exact hasSum_single default fun x hx => absurd (Subsingleton.elim x default) hx
    refine ⟨?_, hs.summable⟩
    have h0 : HasSum (fun x : Fin 0 → ℕ => ∏ i : Fin 0, f i (x i)) 1 := by
      have h1 : (fun x : Fin 0 → ℕ => ∏ i : Fin 0, f i (x i)) = fun _ => (1 : ℂ) := by
        ext x; exact Fin.prod_univ_zero _
      rw [h1]
      exact hasSum_single default fun x hx => absurd (Subsingleton.elim x default) hx
    rw [Fin.prod_univ_zero, h0.tsum_eq]
  | succ n ih =>
    intro f hf
    have ih' := ih (fun i => f i.succ) (fun i => hf i.succ)
    have h0 : Summable (f 0) := (hf 0).of_norm
    have htail_norm : Summable (fun y : Fin n → ℕ => ∏ i : Fin n, ‖f i.succ (y i)‖) := ih'.2
    have htail : Summable (fun y : Fin n → ℕ => ∏ i : Fin n, f i.succ (y i)) := by
      refine Summable.of_norm ?_
      have hfun : (fun y : Fin n → ℕ => ‖∏ i : Fin n, f i.succ (y i)‖) =
          fun y : Fin n → ℕ => ∏ i : Fin n, ‖f i.succ (y i)‖ := by
        ext y; exact norm_prod _ _
      rwa [hfun]
    have hprod_norm : Summable (fun p : ℕ × (Fin n → ℕ) =>
        ‖f 0 p.1‖ * ∏ i : Fin n, ‖f i.succ (p.2 i)‖) :=
      Summable.mul_of_nonneg (f := fun k => ‖f 0 k‖)
        (g := fun y : Fin n → ℕ => ∏ i : Fin n, ‖f i.succ (y i)‖)
        (hf 0) htail_norm (fun _ => norm_nonneg _)
        (fun _ => Finset.prod_nonneg fun _ _ => norm_nonneg _)
    have hprod : Summable (fun p : ℕ × (Fin n → ℕ) =>
        f 0 p.1 * ∏ i : Fin n, f i.succ (p.2 i)) := by
      refine Summable.of_norm ?_
      have hfun : (fun p : ℕ × (Fin n → ℕ) => ‖f 0 p.1 * ∏ i : Fin n, f i.succ (p.2 i)‖) =
          fun p => ‖f 0 p.1‖ * ∏ i : Fin n, ‖f i.succ (p.2 i)‖ := by
        ext p; rw [norm_mul, norm_prod]
      rwa [hfun]
    let e : (Fin (n + 1) → ℕ) ≃ ℕ × (Fin n → ℕ) :=
      { toFun := fun x => (x 0, fun i => x i.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun x => Fin.cons_self_tail x
        right_inv := fun ⟨a, b⟩ => Prod.ext rfl (funext fun i => by simp) }
    constructor
    · rw [Fin.prod_univ_succ, ih'.1, h0.tsum_mul_tsum htail hprod]
      rw [← Equiv.tsum_eq e (fun p : ℕ × (Fin n → ℕ) => f 0 p.1 * ∏ i : Fin n, f i.succ (p.2 i))]
      refine tsum_congr fun x => ?_
      rw [Fin.prod_univ_succ]
      rfl
    · have hcomp : (fun x : Fin (n + 1) → ℕ => ∏ i : Fin (n + 1), ‖f i (x i)‖) =
          (fun p : ℕ × (Fin n → ℕ) => ‖f 0 p.1‖ * ∏ i : Fin n, ‖f i.succ (p.2 i)‖) ∘ e := by
        ext x
        rw [Fin.prod_univ_succ]
        rfl
      rw [hcomp]
      exact (e.summable_iff).mpr hprod_norm

private lemma cexp_eq_tsum (z : ℂ) :
    Complex.exp z = ∑' k : ℕ, z ^ k / (k.factorial : ℂ) := by
  rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]

private lemma fourier_repr :
    ∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℕ),
      (∀ i : Fin n, ∃ j : Fin m, 0 < M j i) →
      ∀ (b : Fin m → ℕ) (a : Fin n → ℂ),
        (∑' x : {x : Fin n → ℕ // M.mulVec x = b},
          ∏ i : Fin n, a i ^ x.1 i / ((x.1 i).factorial : ℂ)) =
        (2 * Real.pi : ℂ) ^ (-(m : ℤ)) *
          ∫ θ in Set.pi Set.univ (fun _ : Fin m => Set.Icc 0 (2 * Real.pi)),
            Complex.exp
              (∑ i : Fin n, a i * Complex.exp (Complex.I * ∑ j : Fin m, (M j i : ℂ) * θ j) -
                Complex.I * ∑ j : Fin m, (b j : ℂ) * θ j) := by
  intro m n M _ b a
  let D : Set (Fin m → ℝ) := Set.pi Set.univ (fun _ => Set.Icc 0 (2 * Real.pi))
  let c : (Fin n → ℕ) → ℂ := fun x => ∏ i : Fin n, a i ^ x i / ((x i).factorial : ℂ)
  let g : (Fin n → ℕ) → (Fin m → ℝ) → ℂ := fun x θ =>
    c x * ∏ j : Fin m, Complex.exp (Complex.I * (((M.mulVec x) j : ℤ) - (b j : ℤ)) * θ j)
  have hnorm_phase : ∀ (x : Fin n → ℕ) (θ : Fin m → ℝ),
      ‖∏ j : Fin m, Complex.exp (Complex.I * (((M.mulVec x) j : ℤ) - (b j : ℤ)) * θ j)‖ = 1 := by
    intro x θ
    rw [norm_prod]
    refine Finset.prod_eq_one fun j _ => ?_
    have harg : Complex.I * (((M.mulVec x) j : ℤ) - (b j : ℤ)) * (θ j : ℂ) =
        (((((M.mulVec x) j : ℤ) - (b j : ℤ) : ℝ) * θ j : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  have hnorm_g : ∀ (x : Fin n → ℕ) (θ : Fin m → ℝ),
      ‖g x θ‖ = ∏ i : Fin n, ‖a i‖ ^ x i / ((x i).factorial : ℝ) := by
    intro x θ
    dsimp [g, c]
    rw [norm_mul, hnorm_phase, mul_one, norm_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [norm_div, norm_pow, Complex.norm_natCast]
  have hf_norm_sum : ∀ i : Fin n, Summable (fun k : ℕ => ‖a i‖ ^ k / (k.factorial : ℝ)) :=
    fun i => Real.summable_pow_div_factorial ‖a i‖
  have htsum_eq : ∀ θ : Fin m → ℝ,
      Complex.exp (∑ i : Fin n, a i * Complex.exp (Complex.I * ∑ j : Fin m, (M j i : ℂ) * θ j) -
        Complex.I * ∑ j : Fin m, (b j : ℂ) * θ j) = ∑' x : Fin n → ℕ, g x θ := by
    intro θ
    let term : Fin n → ℕ → ℂ := fun i k =>
      (a i * Complex.exp (Complex.I * ∑ j : Fin m, (M j i : ℂ) * θ j)) ^ k / (k.factorial : ℂ)
    have hterm_norm : ∀ i : Fin n, Summable (fun k : ℕ => ‖term i k‖) := by
      intro i
      refine (hf_norm_sum i).congr fun k => ?_
      dsimp [term]
      have harg : Complex.I * ∑ j : Fin m, (M j i : ℂ) * (θ j : ℂ) =
          ((∑ j : Fin m, (M j i : ℝ) * θ j : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [norm_div, norm_pow, norm_mul, harg, Complex.norm_exp_ofReal_mul_I, mul_one,
        Complex.norm_natCast]
    have hpt := (prod_tsum_fin n term hterm_norm).1
    rw [sub_eq_add_neg, Complex.exp_add, Complex.exp_sum]
    have hprod_exp : (∏ i : Fin n,
        Complex.exp (a i * Complex.exp (Complex.I * ∑ j : Fin m, (M j i : ℂ) * θ j))) =
        ∑' x : Fin n → ℕ, ∏ i : Fin n, term i (x i) := by
      rw [← hpt]
      refine Finset.prod_congr rfl fun i _ => ?_
      exact cexp_eq_tsum _
    rw [hprod_exp, ← tsum_mul_right]
    refine tsum_congr fun x => ?_
    dsimp [g, c, term]
    have h1 : (∏ i : Fin n,
        (a i * Complex.exp (Complex.I * ∑ j : Fin m, (M j i : ℂ) * θ j)) ^ x i /
          ((x i).factorial : ℂ)) =
        (∏ i : Fin n, a i ^ x i / ((x i).factorial : ℂ)) *
          ∏ i : Fin n, Complex.exp (Complex.I * ∑ j : Fin m, (M j i : ℂ) * θ j) ^ x i := by
      simp_rw [mul_pow, mul_div_right_comm, Finset.prod_mul_distrib]
    rw [h1, mul_assoc]
    congr 1
    have h2 : (∏ i : Fin n, Complex.exp (Complex.I * ∑ j : Fin m, (M j i : ℂ) * θ j) ^ x i) =
        Complex.exp (Complex.I * ∑ j : Fin m, ((M.mulVec x j : ℕ) : ℂ) * θ j) := by
      simp_rw [← Complex.exp_nat_mul, ← Complex.exp_sum]
      congr 1
      simp only [Matrix.mulVec, dotProduct, Nat.cast_sum, Nat.cast_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [h2, ← Complex.exp_add, ← Complex.exp_sum]
    congr 1
    simp only [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring
  simp_rw [htsum_eq]
  have hmeas_g : ∀ x : Fin n → ℕ, AEStronglyMeasurable (g x) (volume.restrict D) := by
    intro x
    exact (by continuity : Continuous (g x)).aestronglyMeasurable
  have hvol_D : volume D = ENNReal.ofReal ((2 * Real.pi) ^ m) := by
    change (Measure.pi (fun _ : Fin m => volume))
      (Set.pi Set.univ fun _ : Fin m => Set.Icc 0 (2 * Real.pi)) = _
    rw [Measure.pi_pi (fun _ : Fin m => volume)]
    simp_rw [Real.volume_Icc, sub_zero]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow (by positivity)]
  have hsum_norm : ∑' x : Fin n → ℕ, ∫⁻ θ in D, ‖g x θ‖ₑ ≠ ⊤ := by
    have hterm : ∀ x : Fin n → ℕ,
        ∫⁻ θ in D, ‖g x θ‖ₑ =
          ENNReal.ofReal ((2 * Real.pi) ^ m) *
            ENNReal.ofReal (∏ i : Fin n, ‖a i‖ ^ x i / ((x i).factorial : ℝ)) := by
      intro x
      have heq : (fun θ => (‖g x θ‖ₑ : ENNReal)) =
          fun _ => ENNReal.ofReal (∏ i : Fin n, ‖a i‖ ^ x i / ((x i).factorial : ℝ)) := by
        ext θ
        rw [← ofReal_norm, hnorm_g]
      rw [heq, lintegral_const, Measure.restrict_apply_univ, hvol_D, mul_comm]
    simp_rw [hterm, ENNReal.tsum_mul_left]
    have hfin_sum : Summable (fun x : Fin n → ℕ =>
        ∏ i : Fin n, ‖a i‖ ^ x i / ((x i).factorial : ℝ)) := by
      have h := (prod_tsum_fin n (fun i k => ((‖a i‖ ^ k / (k.factorial : ℝ) : ℝ) : ℂ))
        (fun i => by
          refine (hf_norm_sum i).congr fun k => ?_
          rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)])).2
      refine h.congr fun x => ?_
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_sum.tsum_ofReal_lt_top.ne
  rw [MeasureTheory.integral_tsum hmeas_g hsum_norm]
  have hint_g : ∀ x : Fin n → ℕ,
      ∫ θ in D, g x θ = if M.mulVec x = b then (2 * Real.pi : ℂ) ^ m * c x else 0 := by
    intro x
    dsimp [g]
    rw [integral_const_mul]
    have hprod_int : ∫ θ in D,
        (∏ j : Fin m, Complex.exp (Complex.I * (((M.mulVec x) j : ℤ) - (b j : ℤ)) * θ j)) =
        ∏ j : Fin m, if (M.mulVec x) j = b j then (2 * Real.pi : ℂ) else 0 := by
      dsimp [D]
      rw [restrict_pi_Icc]
      rw [MeasureTheory.integral_fintype_prod_eq_prod
        (fun j (t : ℝ) => Complex.exp (Complex.I * (((M.mulVec x) j : ℤ) - (b j : ℤ)) * t))]
      refine Finset.prod_congr rfl fun j _ => ?_
      have hint_j := integral_exp_int_Icc (((M.mulVec x) j : ℤ) - (b j : ℤ))
      have hcond : (((M.mulVec x) j : ℤ) - (b j : ℤ) = 0) ↔ (M.mulVec x) j = b j := by omega
      simp only [hcond] at hint_j
      have heq : (fun θ : ℝ => Complex.exp (Complex.I * (((M.mulVec x) j : ℤ) - (b j : ℤ)) * θ)) =
          fun θ : ℝ => Complex.exp (Complex.I * ↑(((M.mulVec x) j : ℤ) - (b j : ℤ)) * θ) := by
        ext θ
        push_cast
        rfl
      rw [heq, hint_j]
    rw [hprod_int]
    by_cases hx : M.mulVec x = b
    · rw [if_pos hx]
      have hall : ∀ j : Fin m, (M.mulVec x) j = b j := fun j => congrFun hx j
      simp [hall, mul_comm]
    · rw [if_neg hx]
      have hex : ∃ j : Fin m, (M.mulVec x) j ≠ b j := by
        by_contra h
        push Not at h
        exact hx (funext h)
      rcases hex with ⟨j₀, hj₀⟩
      have hzero : (∏ j : Fin m, if (M.mulVec x) j = b j then (2 * Real.pi : ℂ) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])
      rw [hzero, mul_zero]
  simp_rw [hint_g]
  have hsub : (∑' x : Fin n → ℕ, if M.mulVec x = b then (2 * Real.pi : ℂ) ^ m * c x else 0) =
      (2 * Real.pi : ℂ) ^ m * ∑' x : {x : Fin n → ℕ // M.mulVec x = b}, c x.1 := by
    change _ = (2 * Real.pi : ℂ) ^ m * ∑' x : ↑{x : Fin n → ℕ | M.mulVec x = b}, c x.1
    rw [tsum_subtype {x : Fin n → ℕ | M.mulVec x = b} c, ← tsum_mul_left]
    refine tsum_congr fun x => ?_
    by_cases hx : M.mulVec x = b <;> simp [Set.indicator, hx]
  rw [hsub]
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by
    norm_num [Real.pi_ne_zero]
  rw [← mul_assoc, ← zpow_natCast (2 * Real.pi : ℂ) m, ← zpow_add₀ h2pi]
  simp [c]

private lemma multinomial_spec :
    ∀ (n k : ℕ) (a : Fin n → ℂ),
      (∑' x : {x : Fin n → ℕ // (∑ i : Fin n, x i) = k},
        ∏ i : Fin n, a i ^ x.1 i / ((x.1 i).factorial : ℂ)) =
      (∑ i : Fin n, a i) ^ k / (k.factorial : ℂ) := by
  intro n k a
  let M : Matrix (Fin 1) (Fin n) ℕ := fun _ _ => 1
  let M1 : Matrix (Fin 1) (Fin 1) ℕ := fun _ _ => 1
  let b : Fin 1 → ℕ := fun _ => k
  let a1 : Fin 1 → ℂ := fun _ => ∑ i : Fin n, a i
  have hM : ∀ i : Fin n, ∃ j : Fin 1, 0 < M j i := fun _ => ⟨0, one_pos⟩
  have hM1 : ∀ i : Fin 1, ∃ j : Fin 1, 0 < M1 j i := fun _ => ⟨0, one_pos⟩
  have h1 := fourier_repr 1 n M hM b a
  have h2 := fourier_repr 1 1 M1 hM1 b a1
  have hint_eq :
      (∫ θ in Set.pi Set.univ (fun _ : Fin 1 => Set.Icc 0 (2 * Real.pi)),
        Complex.exp (∑ i : Fin n, a i * Complex.exp (Complex.I * ∑ j : Fin 1, (M j i : ℂ) * θ j) -
          Complex.I * ∑ j : Fin 1, (b j : ℂ) * θ j)) =
      (∫ θ in Set.pi Set.univ (fun _ : Fin 1 => Set.Icc 0 (2 * Real.pi)),
        Complex.exp (∑ i : Fin 1, a1 i * Complex.exp (Complex.I * ∑ j : Fin 1, (M1 j i : ℂ) * θ j) -
          Complex.I * ∑ j : Fin 1, (b j : ℂ) * θ j)) := by
    congr 1
    ext θ
    simp only [M, M1, a1, Nat.cast_one, one_mul, Fin.sum_univ_one]
    rw [Finset.sum_mul]
  let eqv : {x : Fin n → ℕ // (∑ i : Fin n, x i) = k} ≃ {x : Fin n → ℕ // M.mulVec x = b} :=
    { toFun := fun x => ⟨x.1, by ext j; fin_cases j; simp [M, b, Matrix.mulVec, dotProduct, x.2]⟩
      invFun := fun x => ⟨x.1, by
        have h := congrFun x.2 0
        simpa [M, b, Matrix.mulVec, dotProduct] using h⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hLHS :
      (∑' x : {x : Fin n → ℕ // (∑ i : Fin n, x i) = k},
        ∏ i : Fin n, a i ^ x.1 i / ((x.1 i).factorial : ℂ)) =
      (∑' x : {x : Fin n → ℕ // M.mulVec x = b},
        ∏ i : Fin n, a i ^ x.1 i / ((x.1 i).factorial : ℂ)) :=
    Equiv.tsum_eq eqv (fun x => ∏ i : Fin n, a i ^ x.1 i / ((x.1 i).factorial : ℂ))
  have hRHS :
      (∑' x : {x : Fin 1 → ℕ // M1.mulVec x = b},
        ∏ i : Fin 1, a1 i ^ x.1 i / ((x.1 i).factorial : ℂ)) =
      (∑ i : Fin n, a i) ^ k / (k.factorial : ℂ) := by
    let u₀ : {x : Fin 1 → ℕ // M1.mulVec x = b} :=
      ⟨fun _ => k, by ext j; fin_cases j; simp [M1, b, Matrix.mulVec, dotProduct]⟩
    have hu : ∀ x : {x : Fin 1 → ℕ // M1.mulVec x = b}, x = u₀ := by
      intro x
      ext i
      fin_cases i
      have h := congrFun x.2 0
      simpa [M1, b, Matrix.mulVec, dotProduct, u₀] using h
    have hs : HasSum (fun x : {x : Fin 1 → ℕ // M1.mulVec x = b} =>
        ∏ i : Fin 1, a1 i ^ x.1 i / ((x.1 i).factorial : ℂ))
        ((∑ i : Fin n, a i) ^ k / (k.factorial : ℂ)) := by
      have h0 : ∏ i : Fin 1, a1 i ^ u₀.1 i / ((u₀.1 i).factorial : ℂ) =
          (∑ i : Fin n, a i) ^ k / (k.factorial : ℂ) := by
        simp [u₀, a1]
      rw [← h0]
      exact hasSum_single u₀ fun x hx => absurd (hu x) hx
    exact hs.tsum_eq
  rw [hLHS, h1, hint_eq, ← h2, hRHS]

theorem main_proof : type_of% @OMA.S_mo_433827.main :=
  ⟨fourier_repr, multinomial_spec⟩

end MO433827Proof

theorem OMA.solution : type_of% @OMA.S_mo_433827.main := MO433827Proof.main_proof
