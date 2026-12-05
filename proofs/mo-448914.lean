import OMAStatements.S_mo_448914
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

private lemma cos_nonneg_of_abs_le_one (x : ℝ) (hx : |x| ≤ 1) : 0 ≤ Real.cos x := by
  have hpi := Real.pi_gt_three
  have h1 : -(Real.pi / 2) ≤ x := by linarith [abs_le.1 hx]
  have h2 : x ≤ Real.pi / 2 := by linarith [abs_le.1 hx]
  exact Real.cos_nonneg_of_mem_Icc ⟨h1, h2⟩

private lemma cos_le_exp_neg_sq_div_two (x : ℝ) (hx : |x| ≤ 1) :
    Real.cos x ≤ Real.exp (-x ^ 2 / 2) := by
  suffices h : ∀ y ∈ Set.Icc (0 : ℝ) 1, Real.cos y ≤ Real.exp (-y ^ 2 / 2) by
    simpa [Real.cos_abs, sq_abs] using h |x| ⟨abs_nonneg x, hx⟩
  intro y hy
  have h1 : ∀ z ∈ Set.Icc (0 : ℝ) 1, z * Real.cos z ≤ Real.sin z := by
    let g₁ : ℝ → ℝ := fun z => Real.sin z - z * Real.cos z
    have hg₁ : MonotoneOn g₁ (Set.Icc 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (by fun_prop)
        (fun z _ => (Real.differentiableAt_sin.fun_sub
          (differentiableAt_id.fun_mul Real.differentiableAt_cos)).differentiableWithinAt)
        fun z hz => ?_
      have hz' : z ∈ Set.Icc (0 : ℝ) 1 := interior_subset hz
      have hd : HasDerivAt g₁ (z * Real.sin z) z := by
        have hsin := Real.hasDerivAt_sin z
        have hmul := (hasDerivAt_id z).fun_mul (Real.hasDerivAt_cos z)
        exact (hsin.fun_sub hmul).congr_deriv (by dsimp; ring)
      rw [hd.deriv]
      exact mul_nonneg hz'.1
        (Real.sin_nonneg_of_nonneg_of_le_pi hz'.1 (by linarith [hz'.2, Real.pi_gt_three]))
    intro z hz
    have h0 := hg₁ ⟨le_rfl, zero_le_one⟩ hz hz.1
    dsimp [g₁] at h0
    simp only [Real.sin_zero, zero_mul, sub_zero] at h0
    linarith
  let g₂ : ℝ → ℝ := fun z => Real.exp (z ^ 2 / 2) * Real.cos z
  have hg₂ : AntitoneOn g₂ (Set.Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) (by fun_prop)
      (fun z _ => (((differentiableAt_id.pow 2).div_const 2).exp.fun_mul
        Real.differentiableAt_cos).differentiableWithinAt)
      fun z hz => ?_
    have hz' : z ∈ Set.Icc (0 : ℝ) 1 := interior_subset hz
    have hexp : HasDerivAt (fun z : ℝ => Real.exp (z ^ 2 / 2)) (Real.exp (z ^ 2 / 2) * z) z := by
      have hpow : HasDerivAt (fun z : ℝ => z ^ 2 / 2) z z :=
        ((hasDerivAt_pow 2 z).div_const 2).congr_deriv (by ring)
      simpa using hpow.exp
    have hd : HasDerivAt g₂ (Real.exp (z ^ 2 / 2) * (z * Real.cos z - Real.sin z)) z :=
      (hexp.fun_mul (Real.hasDerivAt_cos z)).congr_deriv (by ring)
    rw [hd.deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr (h1 z hz'))
  have hle : g₂ y ≤ g₂ 0 := hg₂ ⟨le_rfl, zero_le_one⟩ hy hy.1
  dsimp [g₂] at hle
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, Real.exp_zero,
    Real.cos_zero, mul_one] at hle
  calc Real.cos y = Real.exp (-y ^ 2 / 2) * (Real.exp (y ^ 2 / 2) * Real.cos y) := by
        rw [← mul_assoc, ← Real.exp_add]
        simp [neg_div]
    _ ≤ Real.exp (-y ^ 2 / 2) * 1 := mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
    _ = Real.exp (-y ^ 2 / 2) := mul_one _

private lemma one_sub_sq_div_two_le_cos (x : ℝ) : 1 - x ^ 2 / 2 ≤ Real.cos x := by
  suffices h : ∀ y : ℝ, 0 ≤ y → 1 - y ^ 2 / 2 ≤ Real.cos y by
    simpa [Real.cos_abs, sq_abs] using h |x| (abs_nonneg x)
  let g₄ : ℝ → ℝ := fun y => Real.cos y - (1 - y ^ 2 / 2)
  have hg₄ : MonotoneOn g₄ (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop)
      (fun y _ => (Real.differentiableAt_cos.fun_sub
        ((differentiableAt_const 1).fun_sub ((differentiableAt_id.pow 2).div_const 2))).differentiableWithinAt)
      fun y hy => ?_
    have hy' : 0 ≤ y := Set.mem_Ici.mp (interior_subset hy)
    have hd : HasDerivAt g₄ (y - Real.sin y) y := by
      have h2 : HasDerivAt (fun y : ℝ => 1 - y ^ 2 / 2) (-y) y :=
        ((hasDerivAt_const y 1).fun_sub ((hasDerivAt_pow 2 y).div_const 2)).congr_deriv (by ring)
      exact ((Real.hasDerivAt_cos y).fun_sub h2).congr_deriv (by ring)
    rw [hd.deriv]
    exact sub_nonneg.mpr (Real.sin_le hy')
  intro y hy
  have h0 := hg₄ (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hy) hy
  dsimp [g₄] at h0
  norm_num at h0
  linarith

private lemma exp_neg_sq_div_two_sub_cos_le (x : ℝ) :
    Real.exp (-x ^ 2 / 2) - Real.cos x ≤ x ^ 4 / 8 := by
  have hexp : ∀ u : ℝ, 0 ≤ u → Real.exp (-u) ≤ 1 - u + u ^ 2 / 2 := by
    let g₃ : ℝ → ℝ := fun u => 1 - u + u ^ 2 / 2 - Real.exp (-u)
    have hg₃ : MonotoneOn g₃ (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop)
        (fun u _ => ((((differentiableAt_const 1).fun_sub differentiableAt_id).fun_add
          ((differentiableAt_id.pow 2).div_const 2)).fun_sub
          (differentiableAt_id.neg.exp)).differentiableWithinAt)
        fun u _ => ?_
      have hd : HasDerivAt g₃ (-1 + u + Real.exp (-u)) u := by
        have h1 : HasDerivAt (fun u : ℝ => 1 - u + u ^ 2 / 2) (-1 + u) u :=
          (((hasDerivAt_const u 1).fun_sub (hasDerivAt_id u)).fun_add
            ((hasDerivAt_pow 2 u).div_const 2)).congr_deriv (by ring)
        have h2 : HasDerivAt (fun u : ℝ => Real.exp (-u)) (-Real.exp (-u)) u := by
          simpa using (hasDerivAt_id u).neg.exp
        exact (h1.fun_sub h2).congr_deriv (by ring)
      rw [hd.deriv]
      linarith [Real.add_one_le_exp (-u)]
    intro u hu
    have h0 := hg₃ (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu) hu
    dsimp [g₃] at h0
    norm_num at h0
    linarith
  have h1 : Real.exp (-x ^ 2 / 2) ≤ 1 - x ^ 2 / 2 + (x ^ 2 / 2) ^ 2 / 2 := by
    simpa only [neg_div] using hexp (x ^ 2 / 2) (by positivity)
  have h2 := one_sub_sq_div_two_le_cos x
  linarith [show (x ^ 2 / 2) ^ 2 / 2 = x ^ 4 / 8 by ring]

private lemma finset_prod_sub_le (s : Finset ℕ) (c e : ℕ → ℝ)
    (hce : ∀ i ∈ s, 0 ≤ c i ∧ c i ≤ e i) :
    0 ≤ (∏ i ∈ s, e i) - (∏ i ∈ s, c i) ∧
      (∏ i ∈ s, e i) - (∏ i ∈ s, c i) ≤ ∑ j ∈ s, (e j - c j) * ∏ k ∈ s.erase j, e k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hce_s : ∀ i ∈ s, 0 ≤ c i ∧ c i ≤ e i := fun i hi => hce i (Finset.mem_insert_of_mem hi)
    obtain ⟨hdiff_nonneg, hdiff_le⟩ := ih hce_s
    obtain ⟨hca_nonneg, hcae⟩ := hce a (Finset.mem_insert_self a s)
    have hPe_nonneg : 0 ≤ ∏ i ∈ s, e i :=
      Finset.prod_nonneg fun i hi => (hce_s i hi).1.trans (hce_s i hi).2
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hident : e a * (∏ i ∈ s, e i) - c a * (∏ i ∈ s, c i) =
        (e a - c a) * (∏ i ∈ s, e i) + c a * ((∏ i ∈ s, e i) - (∏ i ∈ s, c i)) := by ring
    refine ⟨?_, ?_⟩
    · rw [hident]
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr hcae) hPe_nonneg) (mul_nonneg hca_nonneg hdiff_nonneg)
    · rw [hident]
      have h1 : c a * ((∏ i ∈ s, e i) - (∏ i ∈ s, c i)) ≤
          e a * ∑ j ∈ s, (e j - c j) * ∏ k ∈ s.erase j, e k := by
        calc c a * ((∏ i ∈ s, e i) - (∏ i ∈ s, c i))
            ≤ e a * ((∏ i ∈ s, e i) - (∏ i ∈ s, c i)) := mul_le_mul_of_nonneg_right hcae hdiff_nonneg
          _ ≤ e a * ∑ j ∈ s, (e j - c j) * ∏ k ∈ s.erase j, e k :=
              mul_le_mul_of_nonneg_left hdiff_le (hca_nonneg.trans hcae)
      have h2 : ∑ j ∈ insert a s, (e j - c j) * ∏ k ∈ (insert a s).erase j, e k =
          (e a - c a) * (∏ i ∈ s, e i) + e a * ∑ j ∈ s, (e j - c j) * ∏ k ∈ s.erase j, e k := by
        rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j hj => ?_
        have hja : j ≠ a := fun h => ha (h ▸ hj)
        rw [Finset.erase_insert_of_ne hja.symm, Finset.prod_insert (by simp [ha])]
        ring
      linarith

private lemma finset_rademacher_bound (s : Finset ℕ) (a : ℕ → ℝ) (t : ℝ)
    (ht : ∀ i ∈ s, |a i * t| ≤ 1) :
    |∏ i ∈ s, Real.cos (a i * t) - Real.exp (-(∑ i ∈ s, a i ^ 2) * t ^ 2 / 2)| ≤
      (∑ i ∈ s, a i ^ 4) / (∑ i ∈ s, a i ^ 2) ^ 2 := by
  let c : ℕ → ℝ := fun i => Real.cos (a i * t)
  let e : ℕ → ℝ := fun i => Real.exp (-(a i * t) ^ 2 / 2)
  have hce : ∀ i ∈ s, 0 ≤ c i ∧ c i ≤ e i := fun i hi =>
    ⟨cos_nonneg_of_abs_le_one _ (ht i hi), cos_le_exp_neg_sq_div_two _ (ht i hi)⟩
  obtain ⟨hnonneg, hle⟩ := finset_prod_sub_le s c e hce
  have he_prod : ∏ i ∈ s, e i = Real.exp (-(∑ i ∈ s, a i ^ 2) * t ^ 2 / 2) := by
    dsimp [e]
    rw [← Real.exp_sum]
    congr 1
    simp only [mul_pow, div_eq_mul_inv, Finset.sum_neg_distrib, ← Finset.sum_mul]
    ring
  rw [he_prod] at hnonneg hle
  rw [abs_sub_comm, abs_of_nonneg hnonneg]
  set S2 : ℝ := ∑ i ∈ s, a i ^ 2
  set S4 : ℝ := ∑ i ∈ s, a i ^ 4
  have hS2_nonneg : 0 ≤ S2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  rcases hS2_nonneg.eq_or_lt with hS2_zero | hS2_pos
  · have hzero : ∀ i ∈ s, a i = 0 := fun i hi => by
      have hsq : a i ^ 2 ≤ 0 := hS2_zero ▸ Finset.single_le_sum (fun j _ => sq_nonneg (a j)) hi
      exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
    have hc1 : ∏ i ∈ s, c i = 1 :=
      Finset.prod_eq_one fun i hi => by simp [c, hzero i hi]
    simp [← hS2_zero, hc1]
  · have hterm : ∀ j ∈ s,
        (e j - c j) * ∏ k ∈ s.erase j, e k ≤
          (Real.exp (1 / 2) / 8) * (a j ^ 4 * t ^ 4 * Real.exp (-S2 * t ^ 2 / 2)) := by
      intro j hj
      have hdiff : e j - c j ≤ (a j * t) ^ 4 / 8 := exp_neg_sq_div_two_sub_cos_le (a j * t)
      have hprod_erase : ∏ k ∈ s.erase j, e k =
          Real.exp ((a j * t) ^ 2 / 2) * Real.exp (-S2 * t ^ 2 / 2) := by
        dsimp [e]
        rw [← Real.exp_sum, ← Real.exp_add]
        congr 1
        have hsum : ∑ k ∈ s.erase j, -(a k * t) ^ 2 / 2 =
            (a j * t) ^ 2 / 2 + ∑ k ∈ s, -(a k * t) ^ 2 / 2 := by
          have := Finset.add_sum_erase s (fun k => -(a k * t) ^ 2 / 2) hj
          linarith
        rw [hsum]
        congr 1
        simp only [div_eq_mul_inv, Finset.sum_neg_distrib, mul_pow, ← Finset.sum_mul]
        ring
      have hexp_le : Real.exp ((a j * t) ^ 2 / 2) ≤ Real.exp (1 / 2) := by
        refine Real.exp_le_exp.mpr ?_
        have hsq : (a j * t) ^ 2 ≤ 1 := by
          simpa [sq_abs] using sq_le_sq' (abs_le.1 (ht j hj)).1 (abs_le.1 (ht j hj)).2
        linarith
      have hprod_le : ∏ k ∈ s.erase j, e k ≤ Real.exp (1 / 2) * Real.exp (-S2 * t ^ 2 / 2) := by
        rw [hprod_erase]
        exact mul_le_mul_of_nonneg_right hexp_le (Real.exp_pos _).le
      have hprod_nonneg : 0 ≤ ∏ k ∈ s.erase j, e k :=
        Finset.prod_nonneg fun k _ => (Real.exp_pos _).le
      calc (e j - c j) * ∏ k ∈ s.erase j, e k
          ≤ ((a j * t) ^ 4 / 8) * (Real.exp (1 / 2) * Real.exp (-S2 * t ^ 2 / 2)) :=
            mul_le_mul hdiff hprod_le hprod_nonneg (by positivity)
        _ = (Real.exp (1 / 2) / 8) * (a j ^ 4 * t ^ 4 * Real.exp (-S2 * t ^ 2 / 2)) := by ring
    have hsum_le : ∑ j ∈ s, (e j - c j) * ∏ k ∈ s.erase j, e k ≤
        (Real.exp (1 / 2) / 8) * S4 * (t ^ 4 * Real.exp (-S2 * t ^ 2 / 2)) := by
      calc ∑ j ∈ s, (e j - c j) * ∏ k ∈ s.erase j, e k
          ≤ ∑ j ∈ s, (Real.exp (1 / 2) / 8) * (a j ^ 4 * t ^ 4 * Real.exp (-S2 * t ^ 2 / 2)) :=
            Finset.sum_le_sum hterm
        _ = (Real.exp (1 / 2) / 8) * S4 * (t ^ 4 * Real.exp (-S2 * t ^ 2 / 2)) := by
            simp only [← Finset.mul_sum, ← Finset.sum_mul]
            ring
    set u : ℝ := S2 * t ^ 2 / 2
    have hu_nonneg : 0 ≤ u := by positivity
    have hu_bound : u ^ 2 * Real.exp (-u) ≤ 4 / Real.exp 2 := by
      have h1 : u / 2 ≤ Real.exp (u / 2 - 1) := by linarith [Real.add_one_le_exp (u / 2 - 1)]
      have h2 : u ^ 2 / 4 ≤ Real.exp u / Real.exp 2 := by
        calc u ^ 2 / 4 = (u / 2) ^ 2 := by ring
          _ ≤ Real.exp (u / 2 - 1) ^ 2 := sq_le_sq' (by linarith) h1
          _ = (Real.exp (u / 2) / Real.exp 1) ^ 2 := by rw [Real.exp_sub]
          _ = Real.exp (u / 2) ^ 2 / Real.exp 1 ^ 2 := by rw [div_pow]
          _ = Real.exp u / Real.exp 2 := by
              rw [sq, ← Real.exp_add, add_halves, sq, ← Real.exp_add, one_add_one_eq_two]
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (Real.exp_pos _)]
      have h2' := (div_le_div_iff₀ (by positivity : (0 : ℝ) < 4) (Real.exp_pos 2)).1 h2
      linarith
    have ht4_bound : t ^ 4 * Real.exp (-S2 * t ^ 2 / 2) ≤ 16 / (S2 ^ 2 * Real.exp 2) := by
      have hu_eq : t ^ 4 * Real.exp (-S2 * t ^ 2 / 2) = (4 / S2 ^ 2) * (u ^ 2 * Real.exp (-u)) := by
        dsimp [u]
        field_simp [hS2_pos.ne']
        ring
      rw [hu_eq]
      calc (4 / S2 ^ 2) * (u ^ 2 * Real.exp (-u))
          ≤ (4 / S2 ^ 2) * (4 / Real.exp 2) := mul_le_mul_of_nonneg_left hu_bound (by positivity)
        _ = 16 / (S2 ^ 2 * Real.exp 2) := by ring
    have hexp_const : 2 * Real.exp (1 / 2) ≤ Real.exp 2 := by
      have he1_gt : 2 < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
      have he1_lt : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
      have hhalf : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
        rw [sq, ← Real.exp_add]; norm_num
      have hhalf_lt : Real.exp (1 / 2) < 2 := by nlinarith [Real.exp_pos (1 / 2)]
      have he2 : Real.exp 2 = Real.exp 1 ^ 2 := by
        rw [sq, ← Real.exp_add]; norm_num
      nlinarith
    have hS4_nonneg : 0 ≤ S4 := Finset.sum_nonneg fun i _ => by positivity
    calc Real.exp (-S2 * t ^ 2 / 2) - ∏ i ∈ s, c i
        ≤ (Real.exp (1 / 2) / 8) * S4 * (t ^ 4 * Real.exp (-S2 * t ^ 2 / 2)) := hle.trans hsum_le
      _ ≤ (Real.exp (1 / 2) / 8) * S4 * (16 / (S2 ^ 2 * Real.exp 2)) :=
          mul_le_mul_of_nonneg_left ht4_bound (by positivity)
      _ = (2 * Real.exp (1 / 2) / Real.exp 2) * (S4 / S2 ^ 2) := by ring
      _ ≤ 1 * (S4 / S2 ^ 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact (div_le_one (Real.exp_pos 2)).2 hexp_const
      _ = S4 / S2 ^ 2 := one_mul _

theorem OMA.solution : type_of% @OMA.S_mo_448914.main := by
  intro a t ha2 ht
  have hsum_a4 : Summable (fun i => a i ^ 4) := by
    have hlim : Filter.Tendsto (fun i => a i ^ 2) Filter.atTop (nhds 0) :=
      ha2.tendsto_atTop_zero
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hlim.eventually (ge_mem_nhds one_pos))
    rw [← summable_nat_add_iff N]
    refine Summable.of_nonneg_of_le (fun i => by positivity) (fun i => ?_)
      ((summable_nat_add_iff N).2 ha2)
    have hi := hN (i + N) (Nat.le_add_left N i)
    calc a (i + N) ^ 4 = a (i + N) ^ 2 * a (i + N) ^ 2 := by ring
      _ ≤ a (i + N) ^ 2 * 1 := mul_le_mul_of_nonneg_left hi (sq_nonneg _)
      _ = a (i + N) ^ 2 := mul_one _
  have hc0 : 0 < Real.cos 1 :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  have hc_ge : ∀ i, Real.cos 1 ≤ Real.cos (a i * t) := fun i => by
    rw [← Real.cos_abs (a i * t)]
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨abs_nonneg _, by linarith [ht i, Real.pi_gt_three]⟩
      ⟨zero_le_one, by linarith [Real.pi_gt_three]⟩ (ht i)
  have hsum_log : Summable (fun i => Real.log (Real.cos (a i * t))) := by
    have hle_norm : ∀ i, ‖Real.log (Real.cos (a i * t))‖ ≤ (t ^ 2 / (2 * Real.cos 1)) * a i ^ 2 := by
      intro i
      have hci_pos : 0 < Real.cos (a i * t) := lt_of_lt_of_le hc0 (hc_ge i)
      have hci_le1 : Real.cos (a i * t) ≤ 1 := Real.cos_le_one _
      have hlog_nonpos : Real.log (Real.cos (a i * t)) ≤ 0 := Real.log_nonpos hci_pos.le hci_le1
      rw [Real.norm_of_nonpos hlog_nonpos]
      have h1 : -Real.log (Real.cos (a i * t)) ≤ (Real.cos (a i * t))⁻¹ - 1 := by
        rw [← Real.log_inv]
        exact Real.log_le_sub_one_of_pos (inv_pos.mpr hci_pos)
      have h2 : (Real.cos (a i * t))⁻¹ - 1 = (1 - Real.cos (a i * t)) / Real.cos (a i * t) := by
        field_simp [hci_pos.ne']
      have h3 : 1 - Real.cos (a i * t) ≤ (a i * t) ^ 2 / 2 := by
        linarith [one_sub_sq_div_two_le_cos (a i * t)]
      have h4 : (1 - Real.cos (a i * t)) / Real.cos (a i * t) ≤ ((a i * t) ^ 2 / 2) / Real.cos 1 :=
        div_le_div₀ (by positivity) h3 hc0 (hc_ge i)
      calc -Real.log (Real.cos (a i * t))
          ≤ ((a i * t) ^ 2 / 2) / Real.cos 1 := h1.trans (h2 ▸ h4)
        _ = (t ^ 2 / (2 * Real.cos 1)) * a i ^ 2 := by ring
    exact Summable.of_norm_bounded (ha2.mul_left _) hle_norm
  have hprod_cos : HasProd (fun i => Real.cos (a i * t))
      (Real.exp (∑' i, Real.log (Real.cos (a i * t)))) := by
    have hsum : Filter.Tendsto (fun s : Finset ℕ => ∑ i ∈ s, Real.log (Real.cos (a i * t)))
        Filter.atTop (nhds (∑' i, Real.log (Real.cos (a i * t)))) := hsum_log.hasSum
    have hexp := (Real.continuous_exp.tendsto _).comp hsum
    refine hexp.congr fun s => ?_
    simp only [Function.comp_apply, Real.exp_sum]
    exact Finset.prod_congr rfl fun i _ =>
      Real.exp_log (lt_of_lt_of_le hc0 (hc_ge i))
  have htend_prod : Filter.Tendsto (fun N => ∏ i ∈ Finset.range N, Real.cos (a i * t))
      Filter.atTop (nhds (∏' i, Real.cos (a i * t))) := by
    rw [hprod_cos.tprod_eq]
    exact hprod_cos.tendsto_prod_nat
  have htend_s2 : Filter.Tendsto (fun N => ∑ i ∈ Finset.range N, a i ^ 2)
      Filter.atTop (nhds (∑' i, a i ^ 2)) := ha2.hasSum.tendsto_sum_nat
  have htend_s4 : Filter.Tendsto (fun N => ∑ i ∈ Finset.range N, a i ^ 4)
      Filter.atTop (nhds (∑' i, a i ^ 4)) := hsum_a4.hasSum.tendsto_sum_nat
  have htend_lhs : Filter.Tendsto
      (fun N => |∏ i ∈ Finset.range N, Real.cos (a i * t) -
        Real.exp (-(∑ i ∈ Finset.range N, a i ^ 2) * t ^ 2 / 2)|)
      Filter.atTop
      (nhds |∏' i, Real.cos (a i * t) - Real.exp (-(∑' i, a i ^ 2) * t ^ 2 / 2)|) := by
    refine Filter.Tendsto.abs (htend_prod.sub ?_)
    exact (Real.continuous_exp.tendsto _).comp (((htend_s2.neg).mul_const (t ^ 2)).div_const 2)
  have hS2_nonneg : 0 ≤ ∑' i, a i ^ 2 := tsum_nonneg fun i => sq_nonneg _
  rcases hS2_nonneg.eq_or_lt with hS2_zero | hS2_pos
  · have ha0 : ∀ i, a i = 0 := fun i => by
      have hsq : a i ^ 2 ≤ ∑' j, a j ^ 2 := ha2.le_tsum i fun j _ => sq_nonneg _
      exact sq_eq_zero_iff.mp (le_antisymm (hsq.trans hS2_zero.symm.le) (sq_nonneg _))
    simp [ha0]
  · have htend_rhs : Filter.Tendsto
        (fun N => (∑ i ∈ Finset.range N, a i ^ 4) / (∑ i ∈ Finset.range N, a i ^ 2) ^ 2)
        Filter.atTop
        (nhds ((∑' i, a i ^ 4) / (∑' i, a i ^ 2) ^ 2)) :=
      htend_s4.div (htend_s2.pow 2) (pow_ne_zero 2 hS2_pos.ne')
    refine le_of_tendsto_of_tendsto htend_lhs htend_rhs ?_
    exact Filter.Eventually.of_forall fun N => finset_rademacher_bound (Finset.range N) a t fun i _ => ht i
