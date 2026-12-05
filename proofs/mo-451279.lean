import OMAStatements.S_mo_451279
import Mathlib

namespace OMA.MO451279

open MeasureTheory OMA.S_mo_451279

abbrev T2 := UnitAddTorus (Fin 2)

lemma int_fourier (n : ℤ) : ∫ t : UnitAddCircle, fourier n t = if n = 0 then 1 else 0 := by
  rw [← UnitAddCircle.intervalIntegral_preimage 0]
  split_ifs with h
  · subst h; simp
  · have hc : (2 * Real.pi * Complex.I * n : ℂ) ≠ 0 := by
      simp [h, Real.pi_ne_zero, Complex.I_ne_zero]
    have h1 : ∀ x : ℝ, fourier n (x : UnitAddCircle)
        = Complex.exp ((2 * Real.pi * Complex.I * n) * x) := by
      intro x; rw [fourier_coe_apply]; simp
    simp_rw [h1]
    rw [integral_exp_mul_complex hc]
    have h2 : Complex.exp (2 * Real.pi * Complex.I * n * ((0 + 1 : ℝ) : ℂ)) = 1 := by
      rw [show (2 * Real.pi * Complex.I * n * ((0 + 1 : ℝ) : ℂ))
        = n * (2 * Real.pi * Complex.I) by push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I n
    rw [h2]; simp

lemma int_e (j : Fin 2 → ℤ) :
    ∫ x : T2, UnitAddTorus.mFourier j x = if j = 0 then 1 else 0 := by
  have h0 : ∀ x : T2, UnitAddTorus.mFourier j x = ∏ i, fourier (j i) (x i) := fun x => rfl
  simp_rw [h0]
  rw [integral_fintype_prod_volume_eq_prod (fun i (t : UnitAddCircle) => fourier (j i) t)]
  simp_rw [int_fourier]
  split_ifs with h
  · subst h; simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simpa using hi)

lemma cont_int (F : T2 → ℂ) (hF : Continuous F) : Integrable F :=
  hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace F)

lemma e_cont (k : Fin 2 → ℤ) : Continuous (fun x : T2 => UnitAddTorus.mFourier k x) :=
  (UnitAddTorus.mFourier k).continuous

lemma e_norm_le (k : Fin 2 → ℤ) (x : T2) : ‖UnitAddTorus.mFourier k x‖ ≤ 1 := by
  have := (UnitAddTorus.mFourier k).norm_coe_le_norm x
  rwa [UnitAddTorus.mFourier_norm] at this

lemma coeff_sum {ι : Type} (I : Finset ι) (κ : ι → Fin 2 → ℤ) (c : ι → ℂ) (n : Fin 2 → ℤ) :
    coeff (fun x => ∑ i ∈ I, c i * UnitAddTorus.mFourier (κ i) x) n
      = ∑ i ∈ I, if κ i = n then c i else 0 := by
  unfold coeff
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : ∀ x : T2, UnitAddTorus.mFourier (-n) x * (c i * UnitAddTorus.mFourier (κ i) x)
        = c i * UnitAddTorus.mFourier (κ i - n) x := by
      intro x; rw [sub_eq_add_neg, UnitAddTorus.mFourier_add]; ring
    simp_rw [h1]
    rw [integral_const_mul, int_e]
    simp [sub_eq_zero]
  · intro i _
    apply cont_int
    exact (e_cont _).mul (continuous_const.mul (e_cont _))

/-- The frequency vector `(m, 0)`. -/
def av (m : ℤ) : Fin 2 → ℤ := ![m, 0]

/-- `±(m, 0)`. -/
def al (m : ℤ) (s : Bool) : Fin 2 → ℤ := if s then av m else -av m

lemma al_zero (m : ℤ) (s : Bool) : al m s 0 = if s then m else -m := by
  cases s <;> simp [al, av]

lemma al_one (m : ℤ) (s : Bool) : al m s 1 = 0 := by
  cases s <;> simp [al, av]

/-- The test function `2 cos(2π m x₀)`. -/
noncomputable def F (m : ℤ) : T2 → ℝ := fun x => 2 * (UnitAddTorus.mFourier (av m) x).re

lemma F_cast (m : ℤ) (x : T2) :
    ((F m x : ℝ) : ℂ) = ∑ s : Bool, 1 * UnitAddTorus.mFourier (al m s) x := by
  rw [Fintype.sum_bool]
  simp only [al, if_true, Bool.false_eq_true, if_false, one_mul]
  rw [UnitAddTorus.mFourier_neg, Complex.add_conj]
  rfl

lemma F_cont (m : ℤ) : Continuous (F m) := by
  unfold F
  exact continuous_const.mul (Complex.continuous_re.comp (e_cont _))

lemma F_memLp (m : ℤ) : MemLp (F m) 2 volume := by
  refine MemLp.of_bound (F_cont m).aestronglyMeasurable 2 (Filter.Eventually.of_forall fun x => ?_)
  unfold F
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have := (Complex.abs_re_le_norm _).trans (e_norm_le (av m) x)
  linarith

lemma al_ne_zero (m : ℤ) (hm : m ≠ 0) (s : Bool) : al m s ≠ 0 := by
  intro h
  have := congrFun h 0
  rw [al_zero] at this
  cases s <;> simp at this <;> omega

lemma F_int (m : ℤ) (hm : m ≠ 0) : ∫ x, F m x = 0 := by
  have h : ((∫ x, F m x : ℝ) : ℂ) = 0 := by
    rw [← integral_complex_ofReal]
    simp_rw [F_cast]
    rw [integral_finsetSum]
    · apply Finset.sum_eq_zero
      intro s _
      rw [integral_const_mul, int_e, if_neg (al_ne_zero m hm s), mul_zero]
    · intro s _
      exact cont_int _ (continuous_const.mul (e_cont _))
  exact_mod_cast h

lemma coeff_F (m : ℤ) (n : Fin 2 → ℤ) :
    coeff (fun x => ((F m x : ℝ) : ℂ)) n = ∑ s : Bool, if al m s = n then 1 else 0 := by
  simp_rw [F_cast]
  exact coeff_sum Finset.univ (al m) (fun _ => 1) n

lemma lam_al (m : ℤ) (s : Bool) : lam (al m s) = 4 * Real.pi ^ 2 * (m : ℝ) ^ 2 := by
  unfold lam
  rw [al_zero, al_one]
  cases s <;> simp

lemma norm_F (j : ℕ) (m : ℤ) (hm : 0 < m) :
    normInvLap j (F m) = Real.sqrt 2 / (4 * Real.pi ^ 2 * (m : ℝ) ^ 2) ^ j := by
  unfold normInvLap
  have hne : al m true ≠ al m false := by
    intro h
    have := congrFun h 0
    rw [al_zero, al_zero] at this
    simp at this; omega
  have hpos : (0:ℝ) < 4 * Real.pi ^ 2 * (m : ℝ) ^ 2 := by
    have : (0:ℝ) < m := by exact_mod_cast hm
    positivity
  rw [tsum_eq_sum (s := {al m true, al m false})]
  · rw [Finset.sum_pair hne, if_neg (al_ne_zero m hm.ne' _), if_neg (al_ne_zero m hm.ne' _),
      coeff_F, coeff_F, lam_al, lam_al]
    simp only [Fintype.sum_bool, if_true, if_neg hne, if_neg hne.symm]
    simp only [add_zero, zero_add, norm_one, one_pow]
    rw [← add_div, mul_comm 2 j, pow_mul, Real.sqrt_div' _ (by positivity), Real.sqrt_sq (by positivity)]
    norm_num
  · intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    split_ifs with h0
    · rfl
    · rw [coeff_F, Fintype.sum_bool, if_neg (Ne.symm hk.1), if_neg (Ne.symm hk.2)]
      simp

/-- Frequencies of the product `F m * F (m+1)`. -/
def kap (m : ℤ) (p : Bool × Bool) : Fin 2 → ℤ := al m p.1 + al (m + 1) p.2

lemma kap_zero (m : ℤ) (p : Bool × Bool) :
    kap m p 0 = (if p.1 then m else -m) + (if p.2 then m + 1 else -(m + 1)) := by
  simp [kap, al_zero]

lemma prod_cast (m : ℤ) (x : T2) :
    ((F m x : ℝ) : ℂ) * ((F (m + 1) x : ℝ) : ℂ)
      = ∑ p : Bool × Bool, 1 * UnitAddTorus.mFourier (kap m p) x := by
  rw [F_cast, F_cast, Fintype.sum_mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  simp only [kap, UnitAddTorus.mFourier_add, one_mul]

lemma kap_ne_zero (m : ℤ) (hm : 0 < m) (p : Bool × Bool) : kap m p ≠ 0 := by
  intro h
  have := congrFun h 0
  rw [kap_zero] at this
  obtain ⟨s, t⟩ := p
  cases s <;> cases t <;> simp at this <;> omega

lemma prod_int (m : ℤ) (hm : 0 < m) : ∫ x, F m x * F (m + 1) x = 0 := by
  have h : ((∫ x, F m x * F (m + 1) x : ℝ) : ℂ) = 0 := by
    rw [← integral_complex_ofReal]
    simp_rw [Complex.ofReal_mul, prod_cast]
    rw [integral_finsetSum]
    · apply Finset.sum_eq_zero
      intro s _
      rw [integral_const_mul, int_e, if_neg (kap_ne_zero m hm s), mul_zero]
    · intro s _
      exact cont_int _ (continuous_const.mul (e_cont _))
  exact_mod_cast h

/-- The frequency `(1, 0)`. -/
def q : Fin 2 → ℤ := ![1, 0]

lemma count_q (m : ℤ) (hm : 0 < m) :
    (∑ p : Bool × Bool, if kap m p = q then (1:ℂ) else 0) = 1 := by
  have h1 : kap m (false, true) = q := by
    funext i
    fin_cases i
    · simp [kap, al, av, q]
    · simp [kap, al, av, q]
  have h2 : ∀ p : Bool × Bool, p ≠ (false, true) → kap m p ≠ q := by
    intro p hp h
    have := congrFun h 0
    rw [kap_zero] at this
    obtain ⟨s, t⟩ := p
    cases s <;> cases t <;> simp [q] at this hp <;> omega
  rw [Finset.sum_eq_single (false, true)]
  · rw [if_pos h1]
  · intro p _ hp
    rw [if_neg (h2 p hp)]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma lam_q : lam q = 4 * Real.pi ^ 2 := by
  unfold lam q; simp

lemma lhs_bound (m : ℤ) (hm : 0 < m) :
    1 / (4 * Real.pi ^ 2) ^ 3
      ≤ ∫ x, ‖invLap3 (fun y => ((F m y * F (m + 1) y - ∫ t, F m t * F (m + 1) t : ℝ) : ℂ)) x‖ := by
  set h : T2 → ℂ := fun y => ((F m y * F (m + 1) y - ∫ t, F m t * F (m + 1) t : ℝ) : ℂ) with hh
  have hh' : h = fun y => ∑ p : Bool × Bool, 1 * UnitAddTorus.mFourier (kap m p) y := by
    funext y
    rw [hh]
    simp only
    rw [prod_int m hm, sub_zero, Complex.ofReal_mul, prod_cast]
  have hcoeff : ∀ n, coeff h n = ∑ p : Bool × Bool, if kap m p = n then 1 else 0 := by
    intro n
    rw [hh']
    exact coeff_sum Finset.univ (kap m) (fun _ => 1) n
  set S : Finset (Fin 2 → ℤ) := Finset.image (kap m) Finset.univ with hS
  set c' : (Fin 2 → ℤ) → ℂ := fun k => if k = 0 then 0 else coeff h k / ((lam k : ℝ) : ℂ) ^ 3
    with hc'
  have hu : invLap3 h = fun x => ∑ k ∈ S, c' k * UnitAddTorus.mFourier k x := by
    funext x
    unfold invLap3
    rw [tsum_eq_sum (s := S)]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [hc']
      simp only
      split_ifs <;> simp
    · intro k hk
      split_ifs with h0
      · rfl
      · rw [hcoeff, Finset.sum_eq_zero]
        · simp
        · intro p _
          rw [if_neg]
          intro hp
          exact hk (hS ▸ Finset.mem_image.mpr ⟨p, Finset.mem_univ _, hp⟩)
  have hqS : q ∈ S := by
    rw [hS]
    refine Finset.mem_image.mpr ⟨(false, true), Finset.mem_univ _, ?_⟩
    funext i
    fin_cases i
    · simp [kap, al, av, q]
    · simp [kap, al, av, q]
  have hq0 : q ≠ 0 := by
    intro h0
    have := congrFun h0 0
    simp [q] at this
  have hcq : coeff (invLap3 h) q = 1 / ((4 * Real.pi ^ 2 : ℝ) : ℂ) ^ 3 := by
    rw [hu, show (fun x : T2 => ∑ k ∈ S, c' k * UnitAddTorus.mFourier k x)
      = (fun x : T2 => ∑ k ∈ S, c' k * UnitAddTorus.mFourier (id k) x) from rfl, coeff_sum S id c' q]
    simp only [id]
    rw [Finset.sum_ite_eq' S q c', if_pos hqS, hc']
    simp only
    rw [if_neg hq0, hcoeff, count_q m hm, lam_q]
  have hucont : Continuous (invLap3 h) := by
    rw [hu]
    exact continuous_finsetSum _ fun k _ => continuous_const.mul (e_cont k)
  have h1 : ‖coeff (invLap3 h) q‖ ≤ ∫ x, ‖invLap3 h x‖ := by
    unfold coeff
    refine norm_integral_le_of_norm_le (cont_int _ hucont).norm
      (Filter.Eventually.of_forall fun x => ?_)
    rw [norm_mul]
    have := e_norm_le (-q) x
    nlinarith [norm_nonneg (invLap3 h x)]
  rw [hcq] at h1
  have h2 : ‖(1 : ℂ) / ((4 * Real.pi ^ 2 : ℝ) : ℂ) ^ 3‖ = 1 / (4 * Real.pi ^ 2) ^ 3 := by
    rw [norm_div, norm_one, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
  rw [h2] at h1
  exact h1

end OMA.MO451279

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_451279.main) := by
  open MeasureTheory OMA.S_mo_451279 OMA.MO451279 in
  rintro ⟨C, hC, hmain⟩
  set Ctot : ℝ := ∑ i : Fin 4, C i with hCtot
  have hCtot_pos : 0 < Ctot := Finset.sum_pos (fun i _ => hC i) Finset.univ_nonempty
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * Ctot)
  have hNpos : (0:ℝ) < N := lt_trans (by positivity) hN
  have hN1 : (1:ℝ) ≤ N := by
    have : 0 < N := by exact_mod_cast hNpos
    exact_mod_cast this
  set m : ℤ := (N : ℤ) with hm
  have hNnat : 0 < N := by exact_mod_cast hNpos
  have hm0 : 0 < m := by rw [hm]; exact_mod_cast hNnat
  have hmR : ((m : ℤ) : ℝ) = (N : ℝ) := by simp [hm]
  have key := hmain (F m) (F (m + 1)) (F_memLp m) (F_memLp (m + 1)) (F_int m hm0.ne')
    (F_int (m + 1) (by omega))
  have hl := lhs_bound m hm0
  set L : ℝ := 4 * Real.pi ^ 2 with hL
  have hLpos : 0 < L := by positivity
  have hrhs : ∑ i : Fin 4, C i * normInvLap (3 - (i : ℕ)) (F m) * normInvLap (i : ℕ) (F (m + 1))
      ≤ Ctot * (2 / (L * (N : ℝ) ^ 2) ^ 3) := by
    rw [hCtot, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [norm_F _ m hm0, norm_F _ (m + 1) (by omega), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (hC i).le
    have hcast : (((m + 1 : ℤ)) : ℝ) = (N : ℝ) + 1 := by push_cast; rw [hmR]
    rw [hcast, hmR, ← hL]
    have ha : 0 < L * (N : ℝ) ^ 2 := by positivity
    have hb : L * (N : ℝ) ^ 2 ≤ L * ((N : ℝ) + 1) ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ hLpos.le
      nlinarith
    have hi : (i : ℕ) ≤ 3 := by omega
    have h3 : (L * (N : ℝ) ^ 2) ^ 3 = (L * (N : ℝ) ^ 2) ^ (3 - (i : ℕ)) * (L * (N : ℝ) ^ 2) ^ (i : ℕ) := by
      rw [← pow_add]; congr 1; omega
    have h4 : (L * (N : ℝ) ^ 2) ^ (i : ℕ) ≤ (L * ((N : ℝ) + 1) ^ 2) ^ (i : ℕ) :=
      pow_le_pow_left₀ ha.le hb _
    rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num), h3]
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    exact mul_le_mul_of_nonneg_left h4 (by positivity)
  have hfin := hl.trans (key.trans hrhs)
  -- 1 / L^3 ≤ Ctot * 2 / (L^3 N^6)
  have hN6 : (N : ℝ) ≤ (N : ℝ) ^ 6 := by
    calc (N : ℝ) = (N : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (N : ℝ) ^ 6 := pow_le_pow_right₀ hN1 (by norm_num)
  have h5 : (L * (N : ℝ) ^ 2) ^ 3 = L ^ 3 * (N : ℝ) ^ 6 := by ring
  rw [h5, div_le_iff₀ (by positivity)] at hfin
  have h6 : Ctot * (2 / (L ^ 3 * (N : ℝ) ^ 6)) * L ^ 3 = 2 * Ctot / (N : ℝ) ^ 6 := by
    field_simp
  rw [h6, le_div_iff₀ (by positivity)] at hfin
  linarith
