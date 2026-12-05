import OMAStatements.S_mo_436512
open Real Polynomial

namespace OMA.S_mo_436512

open scoped BigOperators

/-! ### Part 1: Chebyshev polynomials of the second kind and the closed-form sum identity -/

private noncomputable def chebU : ℕ → Polynomial ℝ
  | 0 => 1
  | 1 => Polynomial.C 2 * Polynomial.X
  | m + 2 => Polynomial.C 2 * Polynomial.X * chebU (m + 1) - chebU m

private lemma chebU_eval_cos (m : ℕ) (θ : ℝ) :
    (chebU m).eval (cos θ) * sin θ = sin ((m + 1 : ℕ) * θ) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 => simp [chebU]
    | 1 =>
      simp only [chebU, eval_mul, eval_C, eval_X]
      have h2 : ((1 + 1 : ℕ) : ℝ) * θ = θ + θ := by push_cast; ring
      rw [h2, sin_add]
      ring
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h0 := ih m (by omega)
      simp only [chebU, eval_sub, eval_mul, eval_C,
        eval_X]
      have hsplit : (2 * cos θ * (chebU (m + 1)).eval (cos θ) -
          (chebU m).eval (cos θ)) * sin θ =
          2 * cos θ * ((chebU (m + 1)).eval (cos θ) * sin θ) -
          (chebU m).eval (cos θ) * sin θ := by ring
      rw [hsplit, h1, h0]
      have ha : ((m + 2 + 1 : ℕ) : ℝ) * θ = ((m + 1 + 1 : ℕ) : ℝ) * θ + θ := by
        push_cast; ring
      have hb : ((m + 1 : ℕ) : ℝ) * θ = ((m + 1 + 1 : ℕ) : ℝ) * θ - θ := by
        push_cast; ring
      rw [ha, hb, sin_add, sin_sub]
      ring

private lemma chebU_deg_lc (m : ℕ) :
    (chebU m).natDegree = m ∧ (chebU m).leadingCoeff = (2 : ℝ) ^ m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 =>
      simp [chebU]
    | 1 =>
      have h1 : chebU 1 = Polynomial.C 2 * Polynomial.X := rfl
      rw [h1]
      constructor
      · rw [natDegree_C_mul (by norm_num : (2 : ℝ) ≠ 0), natDegree_X]
      · rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X]; ring
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h0 := ih m (by omega)
      have hne1 : chebU (m + 1) ≠ 0 := by
        intro hz
        have hlc := h1.2
        rw [hz, leadingCoeff_zero] at hlc
        have : (2 : ℝ) ^ (m + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
        exact this hlc.symm
      set P := Polynomial.C (2 : ℝ) * Polynomial.X * chebU (m + 1)
      have hP_deg : P.natDegree = m + 2 := by
        have hCX_ne : Polynomial.C (2 : ℝ) * Polynomial.X ≠ 0 :=
          mul_ne_zero (Polynomial.C_ne_zero.mpr (by norm_num)) Polynomial.X_ne_zero
        have hCX_deg : (Polynomial.C (2 : ℝ) * Polynomial.X).natDegree = 1 := by
          rw [natDegree_C_mul (by norm_num : (2 : ℝ) ≠ 0), natDegree_X]
        dsimp only [P]
        rw [natDegree_mul hCX_ne hne1, hCX_deg, h1.1]
        omega
      have hP_lc : P.leadingCoeff = (2 : ℝ) ^ (m + 2) := by
        dsimp only [P]
        rw [leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_C,
          leadingCoeff_X, h1.2]
        ring
      have hlt : (chebU m).natDegree < P.natDegree := by rw [h0.1, hP_deg]; omega
      have hdef : chebU (m + 2) = P - chebU m := rfl
      rw [hdef, sub_eq_add_neg]
      have hlt_neg : (-chebU m).natDegree < P.natDegree := by
        rw [natDegree_neg]; exact hlt
      constructor
      · rw [natDegree_add_eq_left_of_natDegree_lt hlt_neg, hP_deg]
      · rw [add_comm, leadingCoeff_add_of_degree_lt
            (degree_lt_degree hlt_neg), hP_lc]

private lemma prod_X_sub_C_dvd_of_roots (s : Finset ℝ) (p : Polynomial ℝ)
    (hroots : ∀ r ∈ s, p.eval r = 0) :
    (∏ r ∈ s, (Polynomial.X - Polynomial.C r)) ∣ p := by
  classical
  induction s using Finset.induction_on generalizing p with
  | empty => simp
  | @insert a s ha ih =>
    have ha_root : p.IsRoot a := hroots a (Finset.mem_insert_self a s)
    obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr ha_root
    have hq_roots : ∀ r ∈ s, q.eval r = 0 := by
      intro r hr
      have hpr := hroots r (Finset.mem_insert_of_mem hr)
      rw [hq, eval_mul, eval_sub, eval_X, eval_C] at hpr
      have hne : r - a ≠ 0 := sub_ne_zero.mpr (fun h => ha (h ▸ hr))
      exact (mul_eq_zero.mp hpr).resolve_left hne
    obtain ⟨k, hk⟩ := ih q hq_roots
    refine ⟨k, ?_⟩
    rw [Finset.prod_insert ha, hq, hk]
    ring

private noncomputable def uNode (n j : ℕ) : ℝ :=
  Real.cos (Real.pi * (j : ℝ) / (n : ℝ))

private lemma uNode_injOn {n : ℕ} (hn : 2 ≤ n) :
    Set.InjOn (uNode n) (Finset.Icc 1 (n - 1) : Set ℕ) := by
  intro j1 hj1 j2 hj2 heq
  simp only [Finset.mem_coe, Finset.mem_Icc] at hj1 hj2
  have hn0 : (0 : ℝ) < n := by positivity
  have h1 : Real.pi * (j1 : ℝ) / (n : ℝ) ∈ Set.Icc 0 Real.pi := by
    constructor
    · positivity
    · rw [div_le_iff₀ hn0]
      have : (j1 : ℝ) ≤ n := by exact_mod_cast (show j1 ≤ n by omega)
      nlinarith [Real.pi_pos]
  have h2 : Real.pi * (j2 : ℝ) / (n : ℝ) ∈ Set.Icc 0 Real.pi := by
    constructor
    · positivity
    · rw [div_le_iff₀ hn0]
      have : (j2 : ℝ) ≤ n := by exact_mod_cast (show j2 ≤ n by omega)
      nlinarith [Real.pi_pos]
  have harg := injOn_cos h1 h2 heq
  have hcast : (j1 : ℝ) = (j2 : ℝ) := by
    have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    have hn' : (n : ℝ) ≠ 0 := ne_of_gt hn0
    field_simp at harg
    linarith
  exact_mod_cast hcast

private lemma chebU_eq_prod {n : ℕ} (hn : 2 ≤ n) :
    chebU (n - 1) =
      Polynomial.C ((2 : ℝ) ^ (n - 1)) *
        ∏ j ∈ Finset.Icc 1 (n - 1), (Polynomial.X - Polynomial.C (uNode n j)) := by
  set S : Finset ℝ := (Finset.Icc 1 (n - 1)).image (uNode n)
  have hroots : ∀ r ∈ S, (chebU (n - 1)).eval r = 0 := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨j, hj, rfl⟩
    rw [Finset.mem_Icc] at hj
    have hn0 : (0 : ℝ) < n := by positivity
    have harg_pos : 0 < Real.pi * (j : ℝ) / (n : ℝ) := by
      have : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
      positivity
    have harg_lt : Real.pi * (j : ℝ) / (n : ℝ) < Real.pi := by
      rw [div_lt_iff₀ hn0]
      have : (j : ℝ) < n := by exact_mod_cast (show j < n by omega)
      nlinarith [Real.pi_pos]
    have hsin_ne : Real.sin (Real.pi * (j : ℝ) / (n : ℝ)) ≠ 0 :=
      ne_of_gt (sin_pos_of_pos_of_lt_pi harg_pos harg_lt)
    have hev := chebU_eval_cos (n - 1) (Real.pi * (j : ℝ) / (n : ℝ))
    have hmul : (((n - 1 + 1 : ℕ) : ℝ) * (Real.pi * (j : ℝ) / (n : ℝ))) = (j : ℝ) * Real.pi := by
      have h1 : ((n - 1 + 1 : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast (show n - 1 + 1 = n by omega)
      rw [h1]
      field_simp
    rw [hmul, sin_nat_mul_pi] at hev
    exact (mul_eq_zero.mp hev).resolve_right hsin_ne
  obtain ⟨R, hR⟩ := prod_X_sub_C_dvd_of_roots S (chebU (n - 1)) hroots
  have hprod_eq :
      ∏ r ∈ S, (Polynomial.X - Polynomial.C r) =
        ∏ j ∈ Finset.Icc 1 (n - 1), (Polynomial.X - Polynomial.C (uNode n j)) := by
    exact Finset.prod_image (fun x hx y hy h => uNode_injOn hn hx hy h)
  rw [hprod_eq] at hR
  set Q := ∏ j ∈ Finset.Icc 1 (n - 1), (Polynomial.X - Polynomial.C (uNode n j))
  have hQ_monic : Q.Monic :=
    monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)
  have hQ_deg : Q.natDegree = n - 1 := by
    rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
    simp
  have hU := chebU_deg_lc (n - 1)
  have hU_ne : chebU (n - 1) ≠ 0 := by
    intro hz
    have := hU.2
    rw [hz, leadingCoeff_zero] at this
    exact (pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0)) this.symm
  have hR_ne : R ≠ 0 := by
    intro hz; rw [hz, mul_zero] at hR; exact hU_ne hR
  have hR_deg : R.natDegree = 0 := by
    have hdeg := congrArg natDegree hR
    rw [hU.1, natDegree_mul hQ_monic.ne_zero hR_ne, hQ_deg] at hdeg
    omega
  have hR_eq_C : R = Polynomial.C R.leadingCoeff := by
    rw [leadingCoeff, hR_deg]
    exact eq_C_of_natDegree_eq_zero hR_deg
  have hR_lc : R.leadingCoeff = (2 : ℝ) ^ (n - 1) := by
    have hlc := congrArg leadingCoeff hR
    rw [hU.2, leadingCoeff_mul, hQ_monic.leadingCoeff, one_mul] at hlc
    exact hlc.symm
  rw [hR, hR_eq_C, hR_lc, mul_comm]

private lemma deriv_finset_prod_X_sub_C {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ) :
    derivative (∏ j ∈ s, (Polynomial.X - Polynomial.C (f j))) =
      ∑ j ∈ s, ∏ i ∈ s.erase j, (Polynomial.X - Polynomial.C (f i)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, derivative_mul, ih, Finset.sum_insert ha,
      Finset.erase_insert ha]
    have hd : derivative (Polynomial.X - Polynomial.C (f a)) = 1 := by
      simp [derivative_X, derivative_C]
    rw [hd, one_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hne : j ≠ a := fun h => ha (h ▸ hj)
    rw [Finset.erase_insert_of_ne hne.symm, Finset.prod_insert (by simp [ha])]

private lemma sum_inv_sub_uNode {n : ℕ} (hn : 2 ≤ n) (c : ℝ)
    (hc : ∀ j ∈ Finset.Icc 1 (n - 1), c - uNode n j ≠ 0) :
    (derivative (chebU (n - 1))).eval c / (chebU (n - 1)).eval c =
      ∑ j ∈ Finset.Icc 1 (n - 1), (c - uNode n j)⁻¹ := by
  have hfact := chebU_eq_prod hn
  set s := Finset.Icc 1 (n - 1)
  have hderiv : derivative (chebU (n - 1)) =
      Polynomial.C ((2 : ℝ) ^ (n - 1)) *
        ∑ j ∈ s, ∏ i ∈ s.erase j, (Polynomial.X - Polynomial.C (uNode n i)) := by
    rw [hfact, derivative_C_mul, deriv_finset_prod_X_sub_C]
  have hprod_ne : (∏ j ∈ s, (c - uNode n j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr hc
  have hpow_ne : (2 : ℝ) ^ (n - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hU_eval : (chebU (n - 1)).eval c = (2 : ℝ) ^ (n - 1) * ∏ j ∈ s, (c - uNode n j) := by
    rw [hfact, eval_mul, eval_C, eval_prod]
    simp [eval_sub, eval_X, eval_C]
  have hdU_eval : (derivative (chebU (n - 1))).eval c =
      (2 : ℝ) ^ (n - 1) * ∑ j ∈ s, ∏ i ∈ s.erase j, (c - uNode n i) := by
    rw [hderiv, eval_mul, eval_C, eval_finsetSum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [eval_prod]
    simp [eval_sub, eval_X, eval_C]
  rw [hdU_eval, hU_eval, mul_div_mul_left _ _ hpow_ne, Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hmul := Finset.mul_prod_erase s (fun i => c - uNode n i) hj
  rw [← hmul]
  have hne_j : c - uNode n j ≠ 0 := hc j hj
  have hne_er : (∏ i ∈ s.erase j, (c - uNode n i)) ≠ 0 := by
    intro hz; rw [hz, mul_zero] at hmul; exact hprod_ne hmul.symm
  field_simp

private lemma chebU_deriv_cos {n : ℕ} (hn : 2 ≤ n) (φ : ℝ) :
    -(derivative (chebU (n - 1))).eval (cos φ) * sin φ ^ 2 +
      (chebU (n - 1)).eval (cos φ) * cos φ =
      (n : ℝ) * cos ((n : ℝ) * φ) := by
  have hfun : (fun θ : ℝ => (chebU (n - 1)).eval (cos θ) * sin θ) =
      (fun θ : ℝ => sin ((n : ℝ) * θ)) := by
    funext θ
    have h := chebU_eval_cos (n - 1) θ
    have hn1 : ((n - 1 + 1 : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast (show n - 1 + 1 = n by omega)
    rw [hn1] at h
    exact h
  have hL : HasDerivAt (fun θ : ℝ => (chebU (n - 1)).eval (cos θ) * sin θ)
      (((derivative (chebU (n - 1))).eval (cos φ) * (-sin φ)) * sin φ +
        (chebU (n - 1)).eval (cos φ) * cos φ) φ := by
    have hc : HasDerivAt (fun θ : ℝ => (chebU (n - 1)).eval (cos θ))
        ((derivative (chebU (n - 1))).eval (cos φ) * (-sin φ)) φ :=
      (chebU (n - 1)).hasDerivAt (cos φ) |>.comp φ (hasDerivAt_cos φ)
    exact hc.mul (hasDerivAt_sin φ)
  have hR : HasDerivAt (fun θ : ℝ => sin ((n : ℝ) * θ))
      (cos ((n : ℝ) * φ) * (n : ℝ)) φ := by
    have hmul : HasDerivAt (fun θ : ℝ => (n : ℝ) * θ) (n : ℝ) φ := by
      simpa using (hasDerivAt_id φ).const_mul (n : ℝ)
    exact (hasDerivAt_sin ((n : ℝ) * φ)).comp φ hmul
  rw [hfun] at hL
  have heq := hL.unique hR
  linarith

private lemma sum_uNode_eq_zero {n : ℕ} (hn : 2 ≤ n) :
    ∑ j ∈ Finset.Icc 1 (n - 1), uNode n j = 0 := by
  have hrev : ∑ j ∈ Finset.Icc 1 (n - 1), uNode n j =
      ∑ j ∈ Finset.Icc 1 (n - 1), (-uNode n j) := by
    refine Finset.sum_nbij (fun j => n - j) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_Icc] at hj ⊢; omega
    · intro j1 hj1 j2 hj2 heq
      dsimp only at heq
      simp only [Finset.mem_coe, Finset.mem_Icc] at hj1 hj2; omega
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_Icc] at hj
      exact ⟨n - j, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), by dsimp; omega⟩
    · intro j hj
      rw [Finset.mem_Icc] at hj
      unfold uNode
      have hcast : ((n - j : ℕ) : ℝ) = (n : ℝ) - (j : ℝ) := by
        exact Nat.cast_sub (by omega)
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      have harg : Real.pi * ((n - j : ℕ) : ℝ) / (n : ℝ) =
          Real.pi - Real.pi * (j : ℝ) / (n : ℝ) := by
        rw [hcast]; field_simp
      rw [harg, cos_pi_sub, neg_neg]
  rw [Finset.sum_neg_distrib] at hrev
  linarith

private lemma sum_F_closed {n : ℕ} (hn : 2 ≤ n) (φ : ℝ)
    (hsin_pos : 0 < sin φ) (hsin_n : sin ((n : ℝ) * φ) ≠ 0)
    (hc : ∀ j ∈ Finset.Icc 1 (n - 1), cos φ - uNode n j ≠ 0) :
    ∑ j ∈ Finset.Icc 1 (n - 1), (1 - uNode n j ^ 2) / (cos φ - uNode n j) =
      (n : ℝ) * (cos φ - sin φ * cos ((n : ℝ) * φ) / sin ((n : ℝ) * φ)) := by
  have hsplit : ∀ j ∈ Finset.Icc 1 (n - 1),
      (1 - uNode n j ^ 2) / (cos φ - uNode n j) =
        sin φ ^ 2 * (cos φ - uNode n j)⁻¹ + cos φ + uNode n j := by
    intro j hj
    have hne := hc j hj
    have hsc := sin_sq_add_cos_sq φ
    field_simp
    nlinarith [hsc]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, sum_uNode_eq_zero hn, add_zero, Finset.sum_const, Nat.card_Icc]
  have hcard : ((n - 1 + 1 - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    have h1 : n - 1 + 1 - 1 = n - 1 := by omega
    rw [h1, Nat.cast_sub (by omega), Nat.cast_one]
  rw [nsmul_eq_mul, hcard, ← sum_inv_sub_uNode hn (cos φ) hc]
  have hU_val : (chebU (n - 1)).eval (cos φ) = sin ((n : ℝ) * φ) / sin φ := by
    have h := chebU_eval_cos (n - 1) φ
    have hn1 : ((n - 1 + 1 : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast (show n - 1 + 1 = n by omega)
    rw [hn1] at h
    have hsin_ne : sin φ ≠ 0 := ne_of_gt hsin_pos
    field_simp
    linarith
  have hdU := chebU_deriv_cos hn φ
  have hU_ne : (chebU (n - 1)).eval (cos φ) ≠ 0 := by
    rw [hU_val]
    exact div_ne_zero hsin_n (ne_of_gt hsin_pos)
  have hterm : sin φ ^ 2 *
      ((derivative (chebU (n - 1))).eval (cos φ) / (chebU (n - 1)).eval (cos φ)) =
      cos φ - (n : ℝ) * (sin φ * cos ((n : ℝ) * φ) / sin ((n : ℝ) * φ)) := by
    have hnum : (derivative (chebU (n - 1))).eval (cos φ) * sin φ ^ 2 =
        (chebU (n - 1)).eval (cos φ) * cos φ - (n : ℝ) * cos ((n : ℝ) * φ) := by
      linarith
    have h1 : Real.sin φ ^ 2 *
        ((Polynomial.derivative (chebU (n - 1))).eval (Real.cos φ) / (chebU (n - 1)).eval (Real.cos φ)) =
        ((Polynomial.derivative (chebU (n - 1))).eval (Real.cos φ) * Real.sin φ ^ 2) /
          (chebU (n - 1)).eval (Real.cos φ) := by ring
    rw [h1, hnum, sub_div, mul_div_cancel_left₀ _ hU_ne, hU_val]
    have hsin_ne : Real.sin φ ≠ 0 := ne_of_gt hsin_pos
    field_simp
  rw [hterm]
  ring

/-! ### Part 2: Elementary trig inequality and strict antitonicity of `H` -/

private lemma trig_key_ineq {t u : ℝ} (ht0 : 0 < t) (htu : t < u) (hu : u < Real.pi / 2) :
    Real.cos u * Real.sin t * (u - t) < Real.sin u * Real.sin (u - t) := by
  let g : ℝ → ℝ := fun s => Real.sin u * Real.sin (u - s) - Real.cos u * Real.sin s * (u - s)
  have hderiv : ∀ s ∈ Set.Ioo t u,
      HasDerivAt g
        (Real.sin u * (Real.cos (u - s) * (-1)) -
          ((Real.cos u * Real.cos s) * (u - s) + (Real.cos u * Real.sin s) * (-1))) s := by
    intro s _
    have h4 : HasDerivAt (fun x : ℝ => u - x) (-1) s := by
      have h := (hasDerivAt_const s u).sub (hasDerivAt_id' s)
      rw [zero_sub] at h
      exact h
    have h1 : HasDerivAt (fun x : ℝ => Real.sin (u - x)) (Real.cos (u - s) * (-1)) s :=
      (Real.hasDerivAt_sin (u - s)).comp s h4
    have h2 : HasDerivAt (fun x : ℝ => Real.sin u * Real.sin (u - x))
        (Real.sin u * (Real.cos (u - s) * (-1))) s := h1.const_mul (Real.sin u)
    have h3 : HasDerivAt (fun x : ℝ => Real.cos u * Real.sin x) (Real.cos u * Real.cos s) s :=
      (Real.hasDerivAt_sin s).const_mul (Real.cos u)
    exact h2.sub (h3.mul h4)
  have hcont : ContinuousOn g (Set.Icc t u) := by
    have : Continuous g := by fun_prop
    exact this.continuousOn
  have hanti : StrictAntiOn g (Set.Icc t u) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc t u) hcont ?_
    intro s hs
    rw [interior_Icc] at hs
    rw [(hderiv s hs).deriv]
    have hs0 : 0 < s := lt_trans ht0 hs.1
    have hsu : s < u := hs.2
    have hsin_lt : Real.sin s < Real.sin u :=
      Real.strictMonoOn_sin ⟨le_of_lt (by linarith), le_of_lt (lt_trans hsu hu)⟩
        ⟨le_of_lt (by linarith), le_of_lt hu⟩ hsu
    have hcos_lt : Real.cos u < Real.cos (u - s) :=
      Real.strictAntiOn_cos ⟨le_of_lt (by linarith), le_of_lt (by linarith [Real.pi_pos])⟩
        ⟨le_of_lt (by linarith), le_of_lt (by linarith [Real.pi_pos])⟩ (by linarith)
    have hsin_s_pos : 0 < Real.sin s :=
      Real.sin_pos_of_pos_of_lt_pi hs0 (by linarith [Real.pi_pos])
    have hcos_u_pos : 0 < Real.cos u :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith, hu⟩
    have hcos_s_pos : 0 < Real.cos s :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith, lt_trans hsu hu⟩
    have hprod : cos u * sin s < sin u * cos (u - s) := by
      nlinarith
    have hpos3 : 0 < Real.cos u * Real.cos s * (u - s) := by
      have : 0 < u - s := sub_pos.mpr hsu
      positivity
    linarith
  have hgt : g u < g t := hanti ⟨le_rfl, le_of_lt htu⟩ ⟨le_of_lt htu, le_rfl⟩ htu
  simp only [g, sub_self, Real.sin_zero, mul_zero] at hgt
  linarith

private noncomputable def phiFn (n : ℕ) (t : ℝ) : ℝ :=
  Real.arccos (Real.cos (Real.pi / (2 * (n : ℝ))) * Real.cos t)

private noncomputable def HFn (n : ℕ) (t : ℝ) : ℝ :=
  Real.cos (phiFn n t) + Real.sin (phiFn n t) * Real.tan ((n : ℝ) * (phiFn n t - t))

private lemma phiFn_bounds {n : ℕ} (hn : 2 ≤ n) {t : ℝ}
    (ht_lo : Real.pi / (2 * (n : ℝ)) ≤ t) (ht_hi : t ≤ Real.pi / 2) :
    t ≤ phiFn n t ∧ phiFn n t ≤ Real.pi / 2 ∧
      phiFn n t - t < Real.pi / (2 * (n : ℝ)) ∧
      (t < Real.pi / 2 → t < phiFn n t ∧ phiFn n t < Real.pi / 2) := by
  have hn0 : (0 : ℝ) < n := by positivity
  have hα_pos : 0 < Real.pi / (2 * (n : ℝ)) := by positivity
  have hα_lt : Real.pi / (2 * (n : ℝ)) < Real.pi / 2 := by
    have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have : Real.pi / (2 * (n : ℝ)) ≤ Real.pi / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [Real.pi_pos]
    linarith [Real.pi_pos]
  set r := Real.cos (Real.pi / (2 * (n : ℝ)))
  have hr_pos : 0 < r := Real.cos_pos_of_mem_Ioo ⟨by linarith, hα_lt⟩
  have hr_lt1 : r < 1 := by
    have := Real.strictAntiOn_cos ⟨le_rfl, le_of_lt (by linarith [Real.pi_pos])⟩
      ⟨le_of_lt hα_pos, le_of_lt (by linarith [Real.pi_pos])⟩ hα_pos
    simpa [r] using this
  have hcost_nn : 0 ≤ Real.cos t :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith, ht_hi⟩
  have hcost_le1 : Real.cos t ≤ 1 := Real.cos_le_one t
  have hrcost_nn : 0 ≤ r * Real.cos t := mul_nonneg (le_of_lt hr_pos) hcost_nn
  have hrcost_le : r * Real.cos t ≤ Real.cos t := by nlinarith
  have hrcost_mem : r * Real.cos t ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hcost_mem : Real.cos t ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, hcost_le1⟩
  have hphi_ge_t : t ≤ phiFn n t := by
    unfold phiFn
    have ht_eq : t = Real.arccos (Real.cos t) :=
      (Real.arccos_cos (by linarith) (by linarith [Real.pi_pos])).symm
    conv_lhs => rw [ht_eq]
    exact Real.strictAntiOn_arccos.antitoneOn hrcost_mem hcost_mem hrcost_le
  have hphi_le_half : phiFn n t ≤ Real.pi / 2 := by
    unfold phiFn
    rw [← Real.arccos_zero]
    exact Real.strictAntiOn_arccos.antitoneOn ⟨by norm_num, by norm_num⟩ hrcost_mem hrcost_nn
  have hphi_lt_add : phiFn n t - t < Real.pi / (2 * (n : ℝ)) := by
    have hlt_pi : t + Real.pi / (2 * (n : ℝ)) ≤ Real.pi := by linarith
    have hsin_t : 0 < Real.sin t :=
      Real.sin_pos_of_pos_of_lt_pi (lt_of_lt_of_le hα_pos ht_lo) (by linarith [Real.pi_pos])
    have hsin_α : 0 < Real.sin (Real.pi / (2 * (n : ℝ))) :=
      Real.sin_pos_of_pos_of_lt_pi hα_pos (by linarith [Real.pi_pos])
    have hcos_lt : Real.cos (t + Real.pi / (2 * (n : ℝ))) < Real.cos (phiFn n t) := by
      rw [Real.cos_add, phiFn, Real.cos_arccos hrcost_mem.1 hrcost_mem.2]
      have : 0 < Real.sin t * Real.sin (Real.pi / (2 * (n : ℝ))) := mul_pos hsin_t hsin_α
      linarith
    have hphi_lt : phiFn n t < t + Real.pi / (2 * (n : ℝ)) := by
      by_contra hge
      push Not at hge
      have h1 := Real.strictAntiOn_cos.antitoneOn
        ⟨by linarith, hlt_pi⟩ ⟨by linarith, by linarith [Real.pi_pos]⟩ hge
      linarith
    linarith
  refine ⟨hphi_ge_t, hphi_le_half, hphi_lt_add, ?_⟩
  intro ht_lt
  have hcost_pos : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith, ht_lt⟩
  have hrcost_lt : r * Real.cos t < Real.cos t := by nlinarith
  have hrcost_pos : 0 < r * Real.cos t := mul_pos hr_pos hcost_pos
  constructor
  · unfold phiFn
    have ht_eq : t = Real.arccos (Real.cos t) :=
      (Real.arccos_cos (by linarith) (by linarith [Real.pi_pos])).symm
    conv_lhs => rw [ht_eq]
    exact Real.strictAntiOn_arccos hrcost_mem hcost_mem hrcost_lt
  · unfold phiFn
    rw [← Real.arccos_zero]
    exact Real.strictAntiOn_arccos ⟨by norm_num, by norm_num⟩ hrcost_mem hrcost_pos

private lemma HFn_strictAntiOn_half {n : ℕ} (hn : 2 ≤ n) :
    StrictAntiOn (HFn n) (Set.Icc (Real.pi / (2 * (n : ℝ))) (Real.pi / 2)) := by
  set a := Real.pi / (2 * (n : ℝ))
  set r := Real.cos a
  have hn0 : (0 : ℝ) < n := by positivity
  have ha_pos : 0 < a := by positivity
  have ha_lt_b : a < Real.pi / 2 := by
    have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have : a ≤ Real.pi / 4 := by
      dsimp only [a]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [Real.pi_pos]
    linarith [Real.pi_pos]
  have hr_pos : 0 < r := Real.cos_pos_of_mem_Ioo ⟨by linarith, ha_lt_b⟩
  have hr_lt1 : r < 1 := by
    have := Real.strictAntiOn_cos ⟨le_rfl, le_of_lt (by linarith [Real.pi_pos])⟩
      ⟨le_of_lt ha_pos, le_of_lt (by linarith [Real.pi_pos])⟩ ha_pos
    simpa [r] using this
  have hcos_nd_pos : ∀ t ∈ Set.Icc a (Real.pi / 2), 0 < Real.cos ((n : ℝ) * (phiFn n t - t)) := by
    intro t ht
    obtain ⟨hge, _, hlt, _⟩ := phiFn_bounds hn ht.1 ht.2
    have h1 : 0 ≤ (n : ℝ) * (phiFn n t - t) := by nlinarith
    have h2 : (n : ℝ) * (phiFn n t - t) < Real.pi / 2 := by
      have : (n : ℝ) * (Real.pi / (2 * (n : ℝ))) = Real.pi / 2 := by field_simp
      nlinarith
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h2⟩
  have hcont : ContinuousOn (HFn n) (Set.Icc a (Real.pi / 2)) := by
    intro t ht
    have hphi_c : ContinuousAt (phiFn n) t := by unfold phiFn; fun_prop
    have h1 : ContinuousAt (fun s => cos (phiFn n s)) t :=
      continuous_cos.continuousAt.comp hphi_c
    have h2 : ContinuousAt (fun s => sin (phiFn n s)) t :=
      continuous_sin.continuousAt.comp hphi_c
    have h3 : ContinuousAt (fun s => (n : ℝ) * (phiFn n s - s)) t :=
      (hphi_c.sub continuousAt_id).const_mul (n : ℝ)
    have h4 : ContinuousAt (fun s => tan ((n : ℝ) * (phiFn n s - s))) t :=
      ContinuousAt.comp (g := tan) (continuousAt_tan.mpr (ne_of_gt (hcos_nd_pos t ht))) h3
    exact (h1.add (h2.mul h4)).continuousWithinAt
  have hderiv : ∀ t ∈ Set.Ioo a (Real.pi / 2),
      let u := phiFn n t
      let δ := u - t
      let u' := r * sin t / sin u
      HasDerivAt (HFn n)
        (-sin u * u' +
          (cos u * u' * tan ((n : ℝ) * δ) +
            Real.sin u * ((n : ℝ) * (u' - 1) / Real.cos ((n : ℝ) * δ) ^ 2))) t := by
    intro t ht
    obtain ⟨hge, hle, hlt, hstrict⟩ := phiFn_bounds hn (le_of_lt ht.1) (le_of_lt ht.2)
    obtain ⟨ht_lt_u, hu_lt_b⟩ := hstrict ht.2
    have ht_pos : 0 < t := lt_trans ha_pos ht.1
    set u := phiFn n t
    have hu_pos : 0 < u := lt_trans ht_pos ht_lt_u
    set δ := u - t
    have hrcost_abs : |r * Real.cos t| < 1 := by
      have hcost_pos : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], ht.2⟩
      have hcost_le1 : cos t ≤ 1 := cos_le_one t
      rw [abs_of_pos (mul_pos hr_pos hcost_pos)]
      nlinarith
    have hrcost_lt1 : r * cos t < 1 := (abs_lt.mp hrcost_abs).2
    have hrcost_gt : -1 < r * Real.cos t := (abs_lt.mp hrcost_abs).1
    have hsin_u_eq : Real.sin u = Real.sqrt (1 - (r * Real.cos t) ^ 2) := by
      dsimp only [u, phiFn]; exact Real.sin_arccos (r * Real.cos t)
    have hsin_u_pos : 0 < Real.sin u :=
      Real.sin_pos_of_pos_of_lt_pi hu_pos (by linarith [Real.pi_pos])
    have hphi_deriv : HasDerivAt (phiFn n) (r * sin t / sin u) t := by
      have hinner : HasDerivAt (fun s => r * cos s) (r * (-sin t)) t :=
        (hasDerivAt_cos t).const_mul r
      have houter := hasDerivAt_arccos (x := r * cos t)
        (ne_of_gt hrcost_gt) (ne_of_lt hrcost_lt1)
      have hcomp : HasDerivAt (fun s => arccos (r * cos s))
          (-(1 / sqrt (1 - (r * cos t) ^ 2)) * (r * (-sin t))) t := by
        simpa [Function.comp_def] using houter.comp t hinner
      have heq_d : -(1 / Real.sqrt (1 - (r * Real.cos t) ^ 2)) * (r * (-Real.sin t)) =
          r * Real.sin t / Real.sin u := by
        rw [← hsin_u_eq]; ring
      rw [heq_d] at hcomp
      exact hcomp
    have hcos_u : HasDerivAt (fun s => cos (phiFn n s))
        (-sin u * (r * sin t / sin u)) t := by
      simpa [mul_comm] using hphi_deriv.cos
    have hsin_u : HasDerivAt (fun s => sin (phiFn n s))
        (cos u * (r * sin t / sin u)) t := by
      simpa [mul_comm] using hphi_deriv.sin
    have hnd : HasDerivAt (fun s => (n : ℝ) * (phiFn n s - s))
        ((n : ℝ) * (r * sin t / sin u - 1)) t :=
      (hphi_deriv.sub (hasDerivAt_id' t)).const_mul (n : ℝ)
    have htan : HasDerivAt (fun s => tan ((n : ℝ) * (phiFn n s - s)))
        (((n : ℝ) * (r * sin t / sin u - 1)) / cos ((n : ℝ) * δ) ^ 2) t := by
      have hcos_ne := ne_of_gt (hcos_nd_pos t ⟨le_of_lt ht.1, le_of_lt ht.2⟩)
      have houter := hasDerivAt_tan hcos_ne
      have hcomp : HasDerivAt (fun s => tan ((n : ℝ) * (phiFn n s - s)))
          ((1 / cos ((n : ℝ) * δ) ^ 2) * ((n : ℝ) * (r * sin t / sin u - 1))) t := by
        simpa [Function.comp_def] using houter.comp t hnd
      have heq_d : (1 / cos ((n : ℝ) * δ) ^ 2) * ((n : ℝ) * (r * sin t / sin u - 1)) =
          ((n : ℝ) * (r * sin t / sin u - 1)) / cos ((n : ℝ) * δ) ^ 2 := by ring
      rw [heq_d] at hcomp
      exact hcomp
    exact hcos_u.add (hsin_u.mul htan)
  refine strictAntiOn_of_deriv_neg (convex_Icc a (Real.pi / 2)) hcont ?_
  intro t ht
  rw [interior_Icc] at ht
  rw [(hderiv t ht).deriv]
  obtain ⟨hge, hle, hlt, hstrict⟩ := phiFn_bounds hn (le_of_lt ht.1) (le_of_lt ht.2)
  obtain ⟨ht_lt_u, hu_lt_b⟩ := hstrict ht.2
  have ht_pos : 0 < t := lt_trans ha_pos ht.1
  set u := phiFn n t
  have hu_pos : 0 < u := lt_trans ht_pos ht_lt_u
  set δ := u - t
  set u' := r * Real.sin t / Real.sin u
  have hcos_nd : 0 < Real.cos ((n : ℝ) * δ) :=
    hcos_nd_pos t ⟨le_of_lt ht.1, le_of_lt ht.2⟩
  have hcos_nd_ne : Real.cos ((n : ℝ) * δ) ≠ 0 := ne_of_gt hcos_nd
  have hsin_u_pos : 0 < Real.sin u :=
    Real.sin_pos_of_pos_of_lt_pi hu_pos (by linarith [Real.pi_pos])
  have hsin_t_pos : 0 < Real.sin t :=
    Real.sin_pos_of_pos_of_lt_pi ht_pos (by linarith [Real.pi_pos])
  have hu'_pos : 0 < u' := by dsimp only [u']; positivity
  have hsin_lt : r * Real.sin t < Real.sin u := by
    have h1 : Real.sin t < Real.sin u :=
      Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], le_of_lt ht.2⟩
        ⟨by linarith [Real.pi_pos], le_of_lt hu_lt_b⟩ ht_lt_u
    nlinarith
  have hu'_lt1 : u' < 1 := by
    dsimp only [u']; rwa [div_lt_one hsin_u_pos]
  -- Clear denominator cos(n*δ)^2 > 0
  have hclear :
      (-sin u * u' +
        (cos u * u' * tan ((n : ℝ) * δ) +
          sin u * ((n : ℝ) * (u' - 1) / cos ((n : ℝ) * δ) ^ 2))) *
        cos ((n : ℝ) * δ) ^ 2 =
      u' * cos ((n : ℝ) * δ) * sin ((n : ℝ) * δ - u) -
        (n : ℝ) * (1 - u') * sin u := by
    rw [tan_eq_sin_div_cos, sin_sub]
    field_simp
    ring
  suffices hnum : u' * cos ((n : ℝ) * δ) * sin ((n : ℝ) * δ - u) <
      (n : ℝ) * (1 - u') * sin u by
    have hsq : 0 < cos ((n : ℝ) * δ) ^ 2 := sq_pos_of_pos hcos_nd
    nlinarith
  by_cases hcase : (n : ℝ) * δ ≤ u
  · have hsin_np : sin ((n : ℝ) * δ - u) ≤ 0 := by
      have h1 : -(Real.pi / 2) < (n : ℝ) * δ - u := by
        have : 0 < (n : ℝ) * δ := by
          have : 0 < δ := sub_pos.mpr ht_lt_u
          positivity
        linarith
      have h2 : (n : ℝ) * δ - u ≤ 0 := by linarith
      exact Real.sin_nonpos_of_nonpos_of_neg_pi_le h2 (by linarith [Real.pi_pos])
    have hLHS : u' * cos ((n : ℝ) * δ) * sin ((n : ℝ) * δ - u) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (le_of_lt hu'_pos) (le_of_lt hcos_nd)) hsin_np
    have hRHS : 0 < (n : ℝ) * (1 - u') * sin u := by
      have : 0 < 1 - u' := sub_pos.mpr hu'_lt1
      positivity
    linarith
  · push Not at hcase
    have hdiff_pos : 0 < (n : ℝ) * δ - u := sub_pos.mpr hcase
    have hsin_lt_arg : sin ((n : ℝ) * δ - u) < (n : ℝ) * δ - u :=
      sin_lt hdiff_pos
    have hcos_le1 : cos ((n : ℝ) * δ) ≤ 1 := cos_le_one _
    have hstep1 : u' * cos ((n : ℝ) * δ) * sin ((n : ℝ) * δ - u) <
        (n : ℝ) * u' * δ := by
      have h1 : sin ((n : ℝ) * δ - u) < (n : ℝ) * δ := by linarith
      have h2 : 0 < Real.sin ((n : ℝ) * δ - u) := by
        have hnd_lt : (n : ℝ) * δ < Real.pi / 2 := by
          have : (n : ℝ) * a = Real.pi / 2 := by dsimp only [a]; field_simp
          nlinarith
        exact Real.sin_pos_of_pos_of_lt_pi hdiff_pos (by linarith [Real.pi_pos])
      have h3 : u' * Real.cos ((n : ℝ) * δ) ≤ u' := by nlinarith
      nlinarith
    have hstep2 : u' * δ < (1 - u') * Real.sin u := by
      have hcost_pos : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], ht.2⟩
      have hcosu_eq : cos u = r * cos t := by
        have hrc_abs : |r * Real.cos t| ≤ 1 := by
          rw [abs_of_pos (mul_pos hr_pos hcost_pos)]
          have := Real.cos_le_one t; nlinarith
        exact Real.cos_arccos (abs_le.mp hrc_abs).1 (abs_le.mp hrc_abs).2
      have hkey := trig_key_ineq (lt_trans ha_pos ht.1) ht_lt_u hu_lt_b
      have hmul_c : (r * sin t * δ) * cos t <
          (sin u * (sin u - r * sin t)) * cos t := by
        have hL : (r * sin t * δ) * cos t = cos u * sin t * (u - t) := by
          rw [hcosu_eq]; ring
        have hR : (sin u * (sin u - r * sin t)) * cos t =
            sin u * sin (u - t) := by
          rw [sin_sub, hcosu_eq]; ring
        rw [hL, hR]; exact hkey
      have hcancel : r * sin t * δ < sin u * (sin u - r * sin t) :=
        lt_of_mul_lt_mul_right hmul_c (le_of_lt hcost_pos)
      have h1 : u' * δ = (r * sin t * δ) / sin u := by
        dsimp only [u']; ring
      have h2 : (1 - u') * Real.sin u = Real.sin u - r * Real.sin t := by
        dsimp only [u']; field_simp
      rw [h1, h2, div_lt_iff₀ hsin_u_pos]
      linarith
    nlinarith

private lemma HFn_pi_sub {n : ℕ} (t : ℝ) : HFn n (Real.pi - t) = -HFn n t := by
  have hphi : phiFn n (Real.pi - t) = Real.pi - phiFn n t := by
    unfold phiFn
    rw [Real.cos_pi_sub, mul_neg, Real.arccos_neg]
  unfold HFn
  rw [hphi, Real.cos_pi_sub, Real.sin_pi_sub]
  have harg : (n : ℝ) * (Real.pi - phiFn n t - (Real.pi - t)) =
      -((n : ℝ) * (phiFn n t - t)) := by ring
  rw [harg, Real.tan_neg]
  ring

private lemma HFn_strictAntiOn {n : ℕ} (hn : 2 ≤ n) :
    StrictAntiOn (HFn n) (Set.Icc (Real.pi / (2 * (n : ℝ))) (Real.pi - Real.pi / (2 * (n : ℝ)))) := by
  set a := Real.pi / (2 * (n : ℝ))
  have hhalf := HFn_strictAntiOn_half hn
  have hHmid : HFn n (Real.pi / 2) = 0 := by
    have h := HFn_pi_sub (n := n) (Real.pi / 2)
    have h1 : Real.pi - Real.pi / 2 = Real.pi / 2 := by ring
    rw [h1] at h
    linarith
  intro t1 ht1 t2 ht2 hlt
  by_cases h1 : t1 ≤ Real.pi / 2
  · by_cases h2 : t2 ≤ Real.pi / 2
    · exact hhalf ⟨ht1.1, h1⟩ ⟨ht2.1, h2⟩ hlt
    · push Not at h2
      have ha1 : HFn n (Real.pi / 2) ≤ HFn n t1 := by
        rcases eq_or_lt_of_le h1 with rfl | h1lt
        · exact le_rfl
        · exact le_of_lt (hhalf ⟨ht1.1, h1⟩ ⟨by linarith [ht1.1, h1], le_rfl⟩ h1lt)
      have h2' : Real.pi - t2 ∈ Set.Icc a (Real.pi / 2) := ⟨by linarith [ht2.2], by linarith⟩
      have hmid_in : Real.pi / 2 ∈ Set.Icc a (Real.pi / 2) := ⟨by linarith [ht1.1, h1], le_rfl⟩
      have ha2 : HFn n (Real.pi / 2) < HFn n (Real.pi - t2) :=
        hhalf h2' hmid_in (by linarith)
      rw [HFn_pi_sub] at ha2
      linarith
  · push Not at h1
    have h1' : Real.pi - t1 ∈ Set.Icc a (Real.pi / 2) := ⟨by linarith [ht1.2], by linarith⟩
    have h2' : Real.pi - t2 ∈ Set.Icc a (Real.pi / 2) := ⟨by linarith [ht2.2], by linarith⟩
    have hgt := hhalf h2' h1' (by linarith)
    rw [HFn_pi_sub, HFn_pi_sub] at hgt
    linarith

/-! ### Part 3: Connect `x`, `y`, `r` to `HFn` and conclude -/

private lemma cot_eq_neg_tan_shift (n m : ℕ) (φ : ℝ) :
    let t := (2 * (m : ℝ) - 1) * Real.pi / (2 * (n : ℝ))
    Real.cos ((n : ℝ) * φ) / Real.sin ((n : ℝ) * φ) = -Real.tan ((n : ℝ) * (φ - t)) := by
  intro t
  by_cases hn0 : (n : ℝ) = 0
  · simp [hn0]
  · set z : ℤ := (m : ℤ) - 1
    have harg : (n : ℝ) * φ =
        (n : ℝ) * (φ - t) + Real.pi / 2 + (z : ℝ) * Real.pi := by
      dsimp only [t, z]; push_cast; field_simp; ring
    rw [harg, Real.cos_add_int_mul_pi, Real.sin_add_int_mul_pi,
      cos_add_pi_div_two, sin_add_pi_div_two, tan_eq_sin_div_cos]
    have hpow : (-1 : ℝ) ^ z ≠ 0 := zpow_ne_zero _ (by norm_num)
    field_simp

private lemma cMid_eq_cos_phi {n m : ℕ} (hn : 2 ≤ n) (_hm1 : 1 ≤ m) (_hmn : m ≤ n) :
    let t := (2 * (m : ℝ) - 1) * Real.pi / (2 * (n : ℝ))
    (Real.cos (Real.pi * ((m : ℝ) - 1) / (n : ℝ)) + Real.cos (Real.pi * (m : ℝ) / (n : ℝ))) / 2 =
      Real.cos (phiFn n t) := by
  intro t
  have hn0 : (0 : ℝ) < n := by positivity
  have hsum : Real.cos (Real.pi * ((m : ℝ) - 1) / (n : ℝ)) +
      Real.cos (Real.pi * (m : ℝ) / (n : ℝ)) =
      2 * Real.cos (Real.pi / (2 * (n : ℝ))) * Real.cos t := by
    have h := Real.cos_add_cos (Real.pi * (m : ℝ) / (n : ℝ))
      (Real.pi * ((m : ℝ) - 1) / (n : ℝ))
    have h1 : (Real.pi * (m : ℝ) / (n : ℝ) + Real.pi * ((m : ℝ) - 1) / (n : ℝ)) / 2 = t := by
      dsimp only [t]; field_simp; ring
    have h2 : (Real.pi * (m : ℝ) / (n : ℝ) - Real.pi * ((m : ℝ) - 1) / (n : ℝ)) / 2 =
        Real.pi / (2 * (n : ℝ)) := by
      field_simp; ring
    rw [h1, h2] at h
    linarith
  rw [hsum, show 2 * Real.cos (Real.pi / (2 * (n : ℝ))) * Real.cos t / 2 =
      Real.cos (Real.pi / (2 * (n : ℝ))) * Real.cos t by ring]
  have hbd : Real.cos (Real.pi / (2 * (n : ℝ))) * Real.cos t ∈ Set.Icc (-1 : ℝ) 1 := by
    have h1 := Real.abs_cos_le_one (Real.pi / (2 * (n : ℝ)))
    have h2 := Real.abs_cos_le_one t
    have h3 : |Real.cos (Real.pi / (2 * (n : ℝ))) * Real.cos t| ≤ 1 := by
      rw [abs_mul]; nlinarith [abs_nonneg (Real.cos (Real.pi / (2 * (n : ℝ)))),
        abs_nonneg (Real.cos t)]
    exact abs_le.mp h3
  unfold phiFn
  rw [Real.cos_arccos hbd.1 hbd.2]

private lemma phi_strict_between {n m : ℕ} (hn : 2 ≤ n) (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    let t := (2 * (m : ℝ) - 1) * Real.pi / (2 * (n : ℝ))
    Real.pi * ((m : ℝ) - 1) / (n : ℝ) < phiFn n t ∧
      phiFn n t < Real.pi * (m : ℝ) / (n : ℝ) := by
  intro t
  have hn0 : (0 : ℝ) < n := by positivity
  set θL := Real.pi * ((m : ℝ) - 1) / (n : ℝ)
  set θR := Real.pi * (m : ℝ) / (n : ℝ)
  have hL_ge : 0 ≤ θL := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    dsimp only [θL]; positivity
  have hR_le : θR ≤ Real.pi := by
    have : (m : ℝ) ≤ n := by exact_mod_cast hmn
    dsimp only [θR]; rw [div_le_iff₀ hn0]; nlinarith [Real.pi_pos]
  have hLR : θL < θR := by
    dsimp only [θL, θR]
    rw [div_lt_div_iff_of_pos_right hn0]
    nlinarith [Real.pi_pos]
  have hcos_gt : Real.cos θR < Real.cos θL :=
    Real.strictAntiOn_cos ⟨hL_ge, le_of_lt (lt_of_lt_of_le hLR hR_le)⟩
      ⟨le_of_lt (lt_of_le_of_lt hL_ge hLR), hR_le⟩ hLR
  have hmid := cMid_eq_cos_phi hn hm1 hmn
  have hcos_phi_lt : cos (phiFn n t) < cos θL := by linarith
  have hcos_phi_gt : cos θR < cos (phiFn n t) := by linarith
  have hphi_in : phiFn n t ∈ Set.Icc 0 Real.pi :=
    ⟨arccos_nonneg _, arccos_le_pi _⟩
  constructor
  · by_contra hle; push Not at hle
    have := strictAntiOn_cos.antitoneOn hphi_in
      ⟨hL_ge, le_of_lt (lt_of_lt_of_le hLR hR_le)⟩ hle
    linarith
  · by_contra hge; push Not at hge
    have := Real.strictAntiOn_cos.antitoneOn
      ⟨le_of_lt (lt_of_le_of_lt hL_ge hLR), hR_le⟩ hphi_in hge
    linarith

end OMA.S_mo_436512

theorem OMA.solution : type_of% @OMA.S_mo_436512.main := by
  intro n k hn hk1 hkn
  open OMA.S_mo_436512 in
  have hn0 : (0 : ℝ) < n := by positivity
  set tk : ℝ := (2 * (k : ℝ) - 1) * Real.pi / (2 * (n : ℝ))
  set tk1 : ℝ := (2 * ((k + 1 : ℕ) : ℝ) - 1) * Real.pi / (2 * (n : ℝ))
  set φk := phiFn n tk
  set φk1 := phiFn n tk1
  set ck := cos φk
  set ck1 := cos φk1
  have hφk_bt := phi_strict_between hn hk1 (by omega)
  have hφk1_bt := phi_strict_between hn (show 1 ≤ k + 1 by omega) (by omega)
  have hφk_lt : φk < φk1 := by
    have hcast : (((k + 1 : ℕ) : ℝ) - 1) = (k : ℝ) := by push_cast; ring
    have h1 := hφk_bt.2
    have h2 := hφk1_bt.1
    rw [hcast] at h2
    exact lt_trans h1 h2
  have hφk_pos : 0 < φk := by
    have : 0 ≤ Real.pi * ((k : ℝ) - 1) / (n : ℝ) := by
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      positivity
    linarith [hφk_bt.1]
  have hφk1_lt_pi : φk1 < Real.pi := by
    have : Real.pi * ((k + 1 : ℕ) : ℝ) / (n : ℝ) ≤ Real.pi := by
      have : ((k + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast (show k + 1 ≤ n by omega)
      rw [div_le_iff₀ hn0]; nlinarith [Real.pi_pos]
    linarith [hφk1_bt.2]
  have hck_lt : ck1 < ck :=
    strictAntiOn_cos ⟨le_of_lt hφk_pos, le_of_lt (lt_trans hφk_lt hφk1_lt_pi)⟩
      ⟨le_of_lt (lt_trans hφk_pos hφk_lt), le_of_lt hφk1_lt_pi⟩ hφk_lt
  have hsin_φk : 0 < sin φk :=
    sin_pos_of_pos_of_lt_pi hφk_pos (lt_trans hφk_lt hφk1_lt_pi)
  have hsin_φk1 : 0 < sin φk1 :=
    sin_pos_of_pos_of_lt_pi (lt_trans hφk_pos hφk_lt) hφk1_lt_pi
  have hsin_n_ne : ∀ m : ℕ, 1 ≤ m → m ≤ n →
      Real.sin ((n : ℝ) * phiFn n ((2 * (m : ℝ) - 1) * Real.pi / (2 * (n : ℝ)))) ≠ 0 := by
    intro m hm1 hmn
    have hbt := phi_strict_between hn hm1 hmn
    dsimp only at hbt
    set φ := phiFn n ((2 * (m : ℝ) - 1) * Real.pi / (2 * (n : ℝ)))
    have hlo : ((m : ℝ) - 1) * Real.pi < (n : ℝ) * φ := by
      have h := mul_lt_mul_of_pos_left hbt.1 hn0
      have : (n : ℝ) * (Real.pi * ((m : ℝ) - 1) / (n : ℝ)) = ((m : ℝ) - 1) * Real.pi := by
        field_simp
      linarith
    have hhi : (n : ℝ) * φ < (m : ℝ) * Real.pi := by
      have h := mul_lt_mul_of_pos_left hbt.2 hn0
      have : (n : ℝ) * (Real.pi * (m : ℝ) / (n : ℝ)) = (m : ℝ) * Real.pi := by field_simp
      linarith
    intro hz
    rw [sin_eq_zero_iff] at hz
    rcases hz with ⟨z, hz⟩
    have hlt1 : ((m : ℤ) - 1 : ℝ) < (z : ℝ) := by
      have : ((m : ℝ) - 1) * Real.pi < (z : ℝ) * Real.pi := by linarith
      have := lt_of_mul_lt_mul_right this (le_of_lt pi_pos)
      push_cast; linarith
    have hlt2 : (z : ℝ) < (m : ℤ) := by
      have : (z : ℝ) * Real.pi < (m : ℝ) * Real.pi := by linarith
      have := lt_of_mul_lt_mul_right this (le_of_lt pi_pos)
      push_cast; linarith
    have hi1 : (m : ℤ) - 1 < z := by exact_mod_cast hlt1
    have hi2 : z < (m : ℤ) := by exact_mod_cast hlt2
    omega
  have hc_ne : ∀ m : ℕ, 1 ≤ m → m ≤ n →
      ∀ j ∈ Finset.Icc 1 (n - 1),
        Real.cos (phiFn n ((2 * (m : ℝ) - 1) * Real.pi / (2 * (n : ℝ)))) - uNode n j ≠ 0 := by
    intro m hm1 hmn j hj
    rw [Finset.mem_Icc] at hj
    have hbt := phi_strict_between hn hm1 hmn
    dsimp only at hbt
    set φ := phiFn n ((2 * (m : ℝ) - 1) * Real.pi / (2 * (n : ℝ)))
    set θj := Real.pi * (j : ℝ) / (n : ℝ)
    have hφ_in : φ ∈ Set.Icc 0 Real.pi := ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
    have hθj_in : θj ∈ Set.Icc 0 Real.pi := by
      constructor
      · positivity
      · dsimp only [θj]; rw [div_le_iff₀ hn0]
        have : (j : ℝ) ≤ n := by exact_mod_cast (show j ≤ n by omega)
        nlinarith [pi_pos]
    intro hz
    have heq : cos φ = cos θj := sub_eq_zero.mp hz
    have harg := Real.injOn_cos hφ_in hθj_in heq
    have hlo := hbt.1
    have hhi := hbt.2
    rw [harg] at hlo hhi
    have h1 : ((m : ℝ) - 1) < (j : ℝ) := by
      have := (div_lt_div_iff_of_pos_right hn0).mp hlo
      nlinarith [Real.pi_pos]
    have h2 : (j : ℝ) < (m : ℝ) := by
      have := (div_lt_div_iff_of_pos_right hn0).mp hhi
      nlinarith [Real.pi_pos]
    have hm_le : m - 1 < j := by
      have : ((m - 1 : ℕ) : ℝ) < (j : ℝ) := by rw [Nat.cast_sub hm1, Nat.cast_one]; exact h1
      exact_mod_cast this
    have hj_lt : j < m := by exact_mod_cast h2
    omega
  have hx_cos : ∀ t : ℝ, x n t = (1 - Real.cos (Real.pi * t / (n : ℝ))) / 2 := by
    intro t
    unfold x
    have h2 : Real.pi * t / (n : ℝ) = 2 * (Real.pi * t / (2 * (n : ℝ))) := by ring
    rw [h2, Real.cos_two_mul']
    linarith [Real.sin_sq_add_cos_sq (Real.pi * t / (2 * (n : ℝ)))]
  have hy_eq : ∀ m j : ℕ, 1 ≤ m → m ≤ n →
      y n m j = Real.cos (phiFn n ((2 * (m : ℝ) - 1) * Real.pi / (2 * (n : ℝ)))) - uNode n j := by
    intro m j hm1 hmn
    unfold y uNode
    rw [hx_cos, hx_cos, hx_cos]
    have hmid := cMid_eq_cos_phi hn hm1 hmn
    linarith
  have hr_eq : ∀ j ∈ Finset.Icc 1 (n - 1),
      r n k j =
        (1 / (ck1 - ck)) *
          ((1 - uNode n j ^ 2) / (ck - uNode n j) - (1 - uNode n j ^ 2) / (ck1 - uNode n j)) := by
    intro j hj
    unfold r
    rw [hy_eq k j hk1 (by omega), hy_eq (k + 1) j (by omega) (by omega)]
    have hnum : x n (2 * (j : ℝ)) = 1 - uNode n j ^ 2 := by
      unfold x uNode
      have harg : Real.pi * (2 * (j : ℝ)) / (2 * (n : ℝ)) = Real.pi * (j : ℝ) / (n : ℝ) := by
        ring
      rw [harg]
      linarith [Real.sin_sq_add_cos_sq (Real.pi * (j : ℝ) / (n : ℝ))]
    rw [hnum]
    have hne1 : ck - uNode n j ≠ 0 := hc_ne k hk1 (by omega) j hj
    have hne2 : ck1 - uNode n j ≠ 0 := hc_ne (k + 1) (by omega) (by omega) j hj
    have hne3 : ck1 - ck ≠ 0 := sub_ne_zero.mpr (ne_of_lt hck_lt)
    change (1 - uNode n j ^ 2) / ((ck - uNode n j) * (ck1 - uNode n j)) = _
    field_simp
    ring
  rw [Finset.sum_congr rfl hr_eq, ← Finset.mul_sum, Finset.sum_sub_distrib,
    sum_F_closed hn φk hsin_φk (hsin_n_ne k hk1 (by omega)) (hc_ne k hk1 (by omega)),
    sum_F_closed hn φk1 hsin_φk1 (hsin_n_ne (k + 1) (by omega) (by omega))
      (hc_ne (k + 1) (by omega) (by omega))]
  have hFk : (n : ℝ) * (cos φk - sin φk * cos ((n : ℝ) * φk) /
      sin ((n : ℝ) * φk)) = (n : ℝ) * HFn n tk := by
    unfold HFn
    have hcot := cot_eq_neg_tan_shift n k φk
    dsimp only at hcot
    have h1 : sin φk * cos ((n : ℝ) * φk) / sin ((n : ℝ) * φk) =
        sin φk * (cos ((n : ℝ) * φk) / sin ((n : ℝ) * φk)) := by ring
    rw [h1, hcot]
    ring
  have hFk1 : (n : ℝ) * (cos φk1 - sin φk1 * cos ((n : ℝ) * φk1) /
      sin ((n : ℝ) * φk1)) = (n : ℝ) * HFn n tk1 := by
    unfold HFn
    have hcot := cot_eq_neg_tan_shift n (k + 1) φk1
    dsimp only at hcot
    have h1 : sin φk1 * cos ((n : ℝ) * φk1) / sin ((n : ℝ) * φk1) =
        sin φk1 * (cos ((n : ℝ) * φk1) / sin ((n : ℝ) * φk1)) := by ring
    rw [h1, hcot]
    ring
  rw [hFk, hFk1]
  have htk_in : tk ∈ Set.Icc (Real.pi / (2 * (n : ℝ)))
      (Real.pi - Real.pi / (2 * (n : ℝ))) := by
    dsimp only [tk]
    have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have hkn' : (k : ℝ) ≤ (n : ℝ) - 1 := by
      have : (k : ℝ) + 1 ≤ n := by exact_mod_cast (show k + 1 ≤ n by omega)
      linarith
    constructor
    · rw [div_le_div_iff_of_pos_right (by positivity)]; nlinarith [Real.pi_pos]
    · have hsub : Real.pi - Real.pi / (2 * (n : ℝ)) =
          (2 * (n : ℝ) - 1) * Real.pi / (2 * (n : ℝ)) := by field_simp
      rw [hsub, div_le_div_iff_of_pos_right (by positivity)]
      nlinarith [Real.pi_pos]
  have htk1_in : tk1 ∈ Set.Icc (Real.pi / (2 * (n : ℝ)))
      (Real.pi - Real.pi / (2 * (n : ℝ))) := by
    dsimp only [tk1]
    have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have hkn' : ((k + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast (show k + 1 ≤ n by omega)
    constructor
    · rw [div_le_div_iff_of_pos_right (by positivity)]
      push_cast; nlinarith [Real.pi_pos]
    · have hsub : Real.pi - Real.pi / (2 * (n : ℝ)) =
          (2 * (n : ℝ) - 1) * Real.pi / (2 * (n : ℝ)) := by field_simp
      rw [hsub, div_le_div_iff_of_pos_right (by positivity)]
      nlinarith [Real.pi_pos]
  have htk_lt : tk < tk1 := by
    dsimp only [tk, tk1]
    rw [div_lt_div_iff_of_pos_right (by positivity)]
    push_cast; nlinarith [pi_pos]
  have hH_gt : HFn n tk1 < HFn n tk := HFn_strictAntiOn hn htk_in htk1_in htk_lt
  have hnum_pos : 0 < (n : ℝ) * HFn n tk - (n : ℝ) * HFn n tk1 := by nlinarith
  have hden_neg : 1 / (ck1 - ck) < 0 := div_neg_of_pos_of_neg one_pos (sub_neg.mpr hck_lt)
  exact mul_neg_of_neg_of_pos hden_neg hnum_pos
