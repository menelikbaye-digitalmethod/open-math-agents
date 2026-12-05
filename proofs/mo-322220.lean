import OMAStatements.S_mo_322220

-- Problem: Weighted distribution of irrational rotation
-- Upstream: formal-conjectures statements/mo-322220.lean:0 (declaration OMA.S_mo_322220.main)
-- Credit: @<your GitHub handle> (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
-- Counterexample: theta = sqrt 2 / 10, p0 = 99/100.
-- With v R = exp(-2 pi i R) H R one has v R = p0 (.. + v (R - theta)) + (1 - p0) (.. + v (R - 1)),
-- and an induction gives Re (v R) >= 1/2 - 3/200 (1 + min R 1 / theta) > 1/4 for all R > 0.

namespace MO322220

open OMA.S_mo_322220

noncomputable def E (x : ℝ) : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))

lemma E_add (x y : ℝ) : E (x + y) = E x * E y := by
  unfold E
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma E_arg (x : ℝ) : (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
  push_cast
  ring

lemma E_re (x : ℝ) : (E x).re = Real.cos (2 * Real.pi * x) := by
  unfold E
  rw [E_arg]
  exact Complex.exp_ofReal_mul_I_re _

lemma E_norm (x : ℝ) : ‖E x‖ = 1 := by
  unfold E
  rw [E_arg]
  exact Complex.norm_exp_ofReal_mul_I _

lemma alpha_nil (θ : ℝ) : alpha θ [] = 0 := by simp [alpha]

lemma alpha_cons (θ : ℝ) (a : Fin 2) (l : List (Fin 2)) :
    alpha θ (a :: l) = (if a = 0 then θ else 1) + alpha θ l := by simp [alpha]

lemma prob_cons (p : ℝ) (a : Fin 2) (l : List (Fin 2)) :
    prob p (a :: l) = (if a = 0 then p else 1 - p) * prob p l := by simp [prob]

lemma alpha_lower (θ : ℝ) (hθ1 : θ ≤ 1) (l : List (Fin 2)) : θ * l.length ≤ alpha θ l := by
  induction l with
  | nil => simp [alpha_nil]
  | cons a l ih =>
    rw [alpha_cons, List.length_cons]
    push_cast
    have : θ ≤ (if a = 0 then θ else 1) := by split_ifs <;> linarith
    linarith

lemma alpha_nonneg (θ : ℝ) (hθ : 0 ≤ θ) (l : List (Fin 2)) : 0 ≤ alpha θ l := by
  induction l with
  | nil => simp [alpha_nil]
  | cons a l ih =>
    rw [alpha_cons]
    have : 0 ≤ (if a = 0 then θ else 1) := by split_ifs <;> linarith
    linarith

lemma T_empty (θ R : ℝ) (hθ : 0 ≤ θ) (hR : R ≤ 0) : T θ R = ∅ := by
  ext I
  simp only [T, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
  intro h
  have := alpha_nonneg θ hθ I.dropLast
  linarith [h.2.2]

lemma T_finite (θ R : ℝ) (hθ : 0 < θ) (hθ1 : θ ≤ 1) : (T θ R).Finite := by
  apply (List.finite_length_le (Fin 2) (⌈R / θ⌉₊ + 1)).subset
  intro I hI
  simp only [T, Set.mem_setOf_eq] at hI
  simp only [Set.mem_setOf_eq]
  have h1 := alpha_lower θ hθ1 I.dropLast
  rw [List.length_dropLast] at h1
  have h2 : ((I.length - 1 : ℕ) : ℝ) < R / θ := by
    rw [lt_div_iff₀ hθ, mul_comm]
    linarith [hI.2.2]
  have h3 : R / θ ≤ ⌈R / θ⌉₊ := Nat.le_ceil _
  have h4 : I.length - 1 < ⌈R / θ⌉₊ := by exact_mod_cast h2.trans_le h3
  omega

lemma fin2 (a : Fin 2) : a = 0 ∨ a = 1 := by fin_cases a <;> simp

lemma T_decomp (θ R : ℝ) (hθ : 0 < θ) (hR : 0 < R) :
    T θ R = ({I | I = [(0 : Fin 2)] ∧ R ≤ θ} ∪ {I | I = [(1 : Fin 2)] ∧ R ≤ 1}) ∪
      (List.cons (0 : Fin 2) '' T θ (R - θ) ∪ List.cons (1 : Fin 2) '' T θ (R - 1)) := by
  ext I
  simp only [T, Set.mem_union, Set.mem_setOf_eq, Set.mem_image]
  constructor
  · rintro ⟨hne, h1, h2⟩
    obtain ⟨a, J, rfl⟩ := List.exists_cons_of_ne_nil hne
    by_cases hJ : J = []
    · subst hJ
      rw [alpha_cons, alpha_nil] at h1
      rcases fin2 a with rfl | rfl
      · left; left; exact ⟨rfl, by simpa using h1⟩
      · left; right; exact ⟨rfl, by simpa using h1⟩
    · rw [alpha_cons] at h1
      rw [List.dropLast_cons_of_ne_nil hJ, alpha_cons] at h2
      rcases fin2 a with rfl | rfl
      · right; left
        refine ⟨J, ⟨hJ, ?_, ?_⟩, rfl⟩
        · simp at h1; linarith
        · simp at h2; linarith
      · right; right
        refine ⟨J, ⟨hJ, ?_, ?_⟩, rfl⟩
        · simp at h1; linarith
        · simp at h2; linarith
  · rintro ((⟨rfl, h⟩ | ⟨rfl, h⟩) | (⟨J, ⟨hJne, hJ1, hJ2⟩, rfl⟩ | ⟨J, ⟨hJne, hJ1, hJ2⟩, rfl⟩))
    · refine ⟨List.cons_ne_nil _ _, ?_, ?_⟩
      · rw [alpha_cons, alpha_nil]; simpa using h
      · simpa [alpha_nil] using hR
    · refine ⟨List.cons_ne_nil _ _, ?_, ?_⟩
      · rw [alpha_cons, alpha_nil]; simpa using h
      · simpa [alpha_nil] using hR
    · refine ⟨List.cons_ne_nil _ _, ?_, ?_⟩
      · rw [alpha_cons]; simp; linarith
      · rw [List.dropLast_cons_of_ne_nil hJne, alpha_cons]; simp; linarith
    · refine ⟨List.cons_ne_nil _ _, ?_, ?_⟩
      · rw [alpha_cons]; simp; linarith
      · rw [List.dropLast_cons_of_ne_nil hJne, alpha_cons]; simp; linarith

noncomputable def Fw (θ p : ℝ) (I : List (Fin 2)) : ℂ :=
  ((prob p I : ℝ) : ℂ) * E (alpha θ I)

lemma H_eq (θ p R : ℝ) : H θ p R = ∑' I : T θ R, Fw θ p I := rfl

lemma tsum_union_fin {s t : Set (List (Fin 2))} (f : List (Fin 2) → ℂ) (hs : s.Finite)
    (ht : t.Finite) (hd : Disjoint s t) :
    ∑' x : ↑(s ∪ t), f x = ∑' x : s, f x + ∑' x : t, f x :=
  Summable.tsum_union_disjoint hd (hs.summable f) (ht.summable f)

lemma c0 (θ p : ℝ) (J : List (Fin 2)) : Fw θ p (0 :: J) = ((p : ℂ) * E θ) * Fw θ p J := by
  unfold Fw
  rw [prob_cons, alpha_cons, E_add]
  push_cast
  ring

lemma c1 (θ p : ℝ) (J : List (Fin 2)) :
    Fw θ p (1 :: J) = (((1 - p : ℝ) : ℂ) * E 1) * Fw θ p J := by
  unfold Fw
  have h : (1 : Fin 2) ≠ 0 := by decide
  rw [prob_cons, alpha_cons, E_add]
  simp only [if_neg h]
  push_cast
  ring

lemma H_nonpos (θ p R : ℝ) (hθ : 0 ≤ θ) (hR : R ≤ 0) : H θ p R = 0 := by
  rw [H_eq, T_empty θ R hθ hR]
  simp

lemma H_rec (θ p R : ℝ) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hR : 0 < R) :
    H θ p R = (if R ≤ θ then (p : ℂ) * E θ else 0) +
      (if R ≤ 1 then ((1 - p : ℝ) : ℂ) * E 1 else 0) +
      ((p : ℂ) * E θ * H θ p (R - θ) + ((1 - p : ℝ) : ℂ) * E 1 * H θ p (R - 1)) := by
  have hfin := fun x => T_finite θ x hθ hθ1
  have fA0 : {I : List (Fin 2) | I = [0] ∧ R ≤ θ}.Finite :=
    (Set.finite_singleton [0]).subset (fun I h => h.1)
  have fA1 : {I : List (Fin 2) | I = [1] ∧ R ≤ 1}.Finite :=
    (Set.finite_singleton [1]).subset (fun I h => h.1)
  have fB0 : (List.cons (0 : Fin 2) '' T θ (R - θ)).Finite := (hfin _).image _
  have fB1 : (List.cons (1 : Fin 2) '' T θ (R - 1)).Finite := (hfin _).image _
  have dA : Disjoint {I : List (Fin 2) | I = [0] ∧ R ≤ θ} {I | I = [1] ∧ R ≤ 1} := by
    rw [Set.disjoint_left]
    rintro I ⟨rfl, -⟩ ⟨h, -⟩
    exact absurd h (by decide)
  have dB : Disjoint (List.cons (0 : Fin 2) '' T θ (R - θ)) (List.cons (1 : Fin 2) '' T θ (R - 1)) := by
    rw [Set.disjoint_left]
    rintro I ⟨J, -, rfl⟩ ⟨K, -, h⟩
    simp only [List.cons.injEq] at h
    exact absurd h.1 (by decide)
  have dAB : Disjoint ({I : List (Fin 2) | I = [0] ∧ R ≤ θ} ∪ {I | I = [1] ∧ R ≤ 1})
      (List.cons (0 : Fin 2) '' T θ (R - θ) ∪ List.cons (1 : Fin 2) '' T θ (R - 1)) := by
    rw [Set.disjoint_left]
    rintro I hA hB
    rcases hB with ⟨J, hJ, rfl⟩ | ⟨J, hJ, rfl⟩ <;> rcases hA with ⟨h, -⟩ | ⟨h, -⟩ <;>
      simp only [List.cons.injEq] at h <;> exact hJ.1 h.2
  have tA0 : ∑' x : ↑{I : List (Fin 2) | I = [0] ∧ R ≤ θ}, Fw θ p x =
      if R ≤ θ then (p : ℂ) * E θ else 0 := by
    split_ifs with h
    · have : {I : List (Fin 2) | I = [0] ∧ R ≤ θ} = {[0]} := by ext I; simp [h]
      rw [this, tsum_singleton]
      simp [Fw, prob, alpha]
    · have : {I : List (Fin 2) | I = [0] ∧ R ≤ θ} = ∅ := by ext I; simp [h]
      rw [this]
      simp
  have tA1 : ∑' x : ↑{I : List (Fin 2) | I = [1] ∧ R ≤ 1}, Fw θ p x =
      if R ≤ 1 then ((1 - p : ℝ) : ℂ) * E 1 else 0 := by
    split_ifs with h
    · have : {I : List (Fin 2) | I = [1] ∧ R ≤ 1} = {[1]} := by ext I; simp [h]
      rw [this, tsum_singleton]
      simp [Fw, prob, alpha]
    · have : {I : List (Fin 2) | I = [1] ∧ R ≤ 1} = ∅ := by ext I; simp [h]
      rw [this]
      simp
  rw [H_eq θ p R, H_eq θ p (R - θ), H_eq θ p (R - 1), T_decomp θ R hθ hR,
    tsum_union_fin _ (fA0.union fA1) (fB0.union fB1) dAB, tsum_union_fin _ fA0 fA1 dA,
    tsum_union_fin _ fB0 fB1 dB, tsum_image _ List.cons_injective.injOn,
    tsum_image _ List.cons_injective.injOn, tA0, tA1]
  simp only [c0, c1, tsum_mul_left]

noncomputable def v (θ p R : ℝ) : ℂ := E (-R) * H θ p R

lemma v_nonpos (θ p R : ℝ) (hθ : 0 ≤ θ) (hR : R ≤ 0) : v θ p R = 0 := by
  unfold v
  rw [H_nonpos θ p R hθ hR, mul_zero]

lemma v_rec (θ p R : ℝ) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hR : 0 < R) :
    v θ p R = (p : ℂ) * ((if R ≤ θ then E (θ - R) else 0) + v θ p (R - θ)) +
      ((1 - p : ℝ) : ℂ) * ((if R ≤ 1 then E (1 - R) else 0) + v θ p (R - 1)) := by
  unfold v
  rw [H_rec θ p R hθ hθ1 hR]
  have e1 : E (θ - R) = E (-R) * E θ := by rw [← E_add]; congr 1; ring
  have e2 : E (1 - R) = E (-R) * E 1 := by rw [← E_add]; congr 1; ring
  have e3 : E (-(R - θ)) = E (-R) * E θ := by rw [← E_add]; congr 1; ring
  have e4 : E (-(R - 1)) = E (-R) * E 1 := by rw [← E_add]; congr 1; ring
  rw [e1, e2, e3, e4]
  split_ifs <;> ring

lemma v_rec_re (θ p R : ℝ) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hR : 0 < R) :
    (v θ p R).re = p * ((if R ≤ θ then (E (θ - R)).re else 0) + (v θ p (R - θ)).re) +
      (1 - p) * ((if R ≤ 1 then (E (1 - R)).re else 0) + (v θ p (R - 1)).re) := by
  rw [v_rec θ p R hθ hθ1 hR]
  split_ifs <;> simp only [Complex.add_re, Complex.re_ofReal_mul, Complex.zero_re]

lemma bound (θ p : ℝ) (hθ : 0 < θ) (hθ1 : θ < 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hc : ∀ y : ℝ, 0 ≤ y → y ≤ θ → 1 / 2 ≤ (E y).re) :
    ∀ n : ℕ, ∀ R : ℝ, 0 < R → R ≤ n * θ →
      1 / 2 - 3 / 2 * (1 - p) * (1 + min R 1 / θ) ≤ (v θ p R).re := by
  have hq : 0 ≤ 1 - p := sub_nonneg.2 hp1
  have hB : ∀ y, -1 ≤ (E y).re := fun y => by rw [E_re]; exact Real.neg_one_le_cos _
  intro n
  induction n with
  | zero =>
    intro R hR hRn
    simp at hRn
    linarith
  | succ n ih =>
    intro R hR hRn
    push_cast at hRn
    rw [v_rec_re θ p R hθ hθ1.le hR]
    by_cases h1 : R ≤ θ
    · have h2 : R ≤ 1 := by linarith
      rw [if_pos h1, if_pos h2, v_nonpos θ p (R - θ) hθ.le (by linarith),
        v_nonpos θ p (R - 1) hθ.le (by linarith), min_eq_left h2]
      have hA := hc (θ - R) (by linarith) (by linarith)
      have hB' := hB (1 - R)
      have hRt : 0 ≤ R / θ := div_nonneg hR.le hθ.le
      simp only [Complex.zero_re, add_zero]
      nlinarith [mul_le_mul_of_nonneg_left hA hp0, mul_le_mul_of_nonneg_left hB' hq,
        mul_nonneg hq hRt]
    · push Not at h1
      by_cases h2 : R ≤ 1
      · rw [if_neg (not_le.2 h1), if_pos h2, v_nonpos θ p (R - 1) hθ.le (by linarith),
          min_eq_left h2]
        have ih1 := ih (R - θ) (by linarith) (by linarith)
        rw [min_eq_left (by linarith : R - θ ≤ 1)] at ih1
        have e1 : (R - θ) / θ = R / θ - 1 := by field_simp
        rw [e1] at ih1
        have hB' := hB (1 - R)
        have hRt : 0 ≤ R / θ := div_nonneg hR.le hθ.le
        simp only [Complex.zero_re, add_zero, zero_add]
        nlinarith [mul_le_mul_of_nonneg_left ih1 hp0, mul_le_mul_of_nonneg_left hB' hq,
          mul_nonneg (mul_nonneg hq hq) hRt]
      · push Not at h2
        rw [if_neg (not_le.2 h1), if_neg (not_le.2 h2), min_eq_right h2.le]
        have ih1 := ih (R - θ) (by linarith) (by linarith)
        have ih2 := ih (R - 1) (by linarith) (by linarith)
        have m1 : min (R - θ) 1 / θ ≤ 1 / θ := div_le_div_of_nonneg_right (min_le_right _ _) hθ.le
        have m2 : min (R - 1) 1 / θ ≤ 1 / θ := div_le_div_of_nonneg_right (min_le_right _ _) hθ.le
        simp only [zero_add]
        have k1 := mul_le_mul_of_nonneg_left ih1 hp0
        have k2 := mul_le_mul_of_nonneg_left ih2 hq
        have k3 := mul_le_mul_of_nonneg_left m1 (mul_nonneg hp0 hq)
        have k4 := mul_le_mul_of_nonneg_left m2 (mul_nonneg hq hq)
        nlinarith

end MO322220

theorem OMA.solution : type_of% @OMA.S_mo_322220.main := by
  intro h
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs_pos : 0 < Real.sqrt 2 := by positivity
  have hs_lo : 1.4 < Real.sqrt 2 := by nlinarith
  have hs_hi : Real.sqrt 2 < 1.5 := by nlinarith
  have hpi : Real.pi < 315 / 100 := by
    have := Real.pi_lt_d2
    norm_num at this ⊢
    linarith
  have hpi0 := Real.pi_pos
  have hθ0 : 0 < Real.sqrt 2 / 10 := by positivity
  have hθ1 : Real.sqrt 2 / 10 < 1 := by linarith
  have hirr : Irrational (Real.sqrt 2 / 10) := by
    exact_mod_cast irrational_sqrt_two.div_natCast (m := 10) (by norm_num)
  have ht := h (Real.sqrt 2 / 10) (99 / 100) ⟨hθ0.le, hθ1.le⟩ hirr (by norm_num) (by norm_num)
  have hc : ∀ y : ℝ, 0 ≤ y → y ≤ Real.sqrt 2 / 10 → 1 / 2 ≤ (MO322220.E y).re := by
    intro y hy0 hy1
    rw [MO322220.E_re]
    have hcos := Real.one_sub_sq_div_two_le_cos (x := 2 * Real.pi * y)
    have a0 : 0 ≤ 2 * Real.pi * y := by positivity
    have a1 : Real.pi * y ≤ Real.pi * (Real.sqrt 2 / 10) := mul_le_mul_of_nonneg_left hy1 hpi0.le
    have a2 : 2 * Real.pi * y ≤ 1 := by nlinarith
    nlinarith
  have hb := MO322220.bound (Real.sqrt 2 / 10) (99 / 100) hθ0 hθ1 (by norm_num) (by norm_num) hc
  have hev := ht.eventually (Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 4))
  obtain ⟨R, hR1, hR0⟩ := (hev.and (Filter.eventually_gt_atTop (0 : ℝ))).exists
  have hn := hb ⌈R / (Real.sqrt 2 / 10)⌉₊ R hR0 (by
    have := Nat.le_ceil (R / (Real.sqrt 2 / 10))
    rwa [div_le_iff₀ hθ0] at this)
  have hnorm : ‖MO322220.v (Real.sqrt 2 / 10) (99 / 100) R‖ < 1 / 4 := by
    unfold MO322220.v
    rw [norm_mul, MO322220.E_norm, one_mul]
    simpa [Metric.mem_ball, dist_zero_right] using hR1
  have hre := (Complex.re_le_norm _).trans_lt hnorm
  have m1 : min R 1 / (Real.sqrt 2 / 10) ≤ 1 / (Real.sqrt 2 / 10) :=
    div_le_div_of_nonneg_right (min_le_right _ _) hθ0.le
  have m2 : 1 / (Real.sqrt 2 / 10) < 8 := by
    rw [div_lt_iff₀ hθ0]
    linarith
  linarith
