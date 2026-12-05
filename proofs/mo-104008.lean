import OMAStatements.S_mo_104008

namespace MO104008

open OMA.S_mo_104008

private lemma poissonPMF_nonneg {α : ℝ} (hα : 0 ≤ α) (k : ℕ) : 0 ≤ poissonPMF α k := by
  unfold poissonPMF
  positivity

private lemma poissonPMF_succ (α : ℝ) (k : ℕ) :
    (k + 1 : ℝ) * poissonPMF α (k + 1) = α * poissonPMF α k := by
  unfold poissonPMF
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  have hfac : (k.factorial : ℝ) ≠ 0 := by positivity
  field_simp

private lemma summable_poissonPMF (α : ℝ) : Summable (poissonPMF α) := by
  have h : poissonPMF α = fun k => Real.exp (-α) * (α ^ k / k.factorial) := by
    ext k; unfold poissonPMF; ring
  rw [h]
  exact (Real.summable_pow_div_factorial α).mul_left (Real.exp (-α))

private lemma summable_norm_poissonPMF {α : ℝ} (hα : 0 ≤ α) :
    Summable (fun k : ℕ => ‖poissonPMF α k‖) := by
  simpa [Real.norm_of_nonneg (poissonPMF_nonneg hα _)] using summable_poissonPMF α

private lemma tsum_poissonPMF (α : ℝ) : ∑' k : ℕ, poissonPMF α k = 1 := by
  have h : poissonPMF α = fun k => Real.exp (-α) * (α ^ k / k.factorial) := by
    ext k; unfold poissonPMF; ring
  rw [h, (Real.summable_pow_div_factorial α).tsum_mul_left]
  have hexp : ∑' k : ℕ, α ^ k / (k.factorial : ℝ) = Real.exp α := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  rw [hexp, Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos α).ne']

private lemma summable_mul_poissonPMF (α : ℝ) :
    Summable (fun k : ℕ => (k : ℝ) * poissonPMF α k) := by
  rw [← summable_nat_add_iff 1]
  have h : (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * poissonPMF α (k + 1)) =
      fun k => α * poissonPMF α k := by
    ext k; push_cast; exact poissonPMF_succ α k
  rw [h]
  exact (summable_poissonPMF α).mul_left α

private lemma summable_norm_mul_poissonPMF {α : ℝ} (hα : 0 ≤ α) :
    Summable (fun k : ℕ => ‖(k : ℝ) * poissonPMF α k‖) := by
  have hnn : ∀ k : ℕ, 0 ≤ (k : ℝ) * poissonPMF α k := fun k =>
    mul_nonneg (Nat.cast_nonneg _) (poissonPMF_nonneg hα _)
  simpa [Real.norm_of_nonneg (hnn _)] using summable_mul_poissonPMF α

private lemma tsum_mul_poissonPMF (α : ℝ) :
    ∑' k : ℕ, (k : ℝ) * poissonPMF α k = α := by
  rw [(summable_mul_poissonPMF α).tsum_eq_zero_add]
  have h0 : ((0 : ℕ) : ℝ) * poissonPMF α 0 = 0 := by simp
  have h1 : (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * poissonPMF α (k + 1)) =
      fun k => α * poissonPMF α k := by
    ext k; push_cast; exact poissonPMF_succ α k
  rw [h0, zero_add, h1, (summable_poissonPMF α).tsum_mul_left, tsum_poissonPMF, mul_one]

private lemma summable_prod_poissonPMF {lam μ : ℝ} (hlam : 0 ≤ lam) (hμ : 0 ≤ μ) :
    Summable (fun p : ℕ × ℕ => poissonPMF lam p.1 * poissonPMF μ p.2) :=
  summable_mul_of_summable_norm (summable_norm_poissonPMF hlam) (summable_norm_poissonPMF hμ)

private lemma summable_prod_fst {lam μ : ℝ} (hlam : 0 ≤ lam) (hμ : 0 ≤ μ) :
    Summable (fun p : ℕ × ℕ => (p.1 : ℝ) * poissonPMF lam p.1 * poissonPMF μ p.2) :=
  summable_mul_of_summable_norm (summable_norm_mul_poissonPMF hlam) (summable_norm_poissonPMF hμ)

private lemma summable_prod_snd {lam μ : ℝ} (hlam : 0 ≤ lam) (hμ : 0 ≤ μ) :
    Summable (fun p : ℕ × ℕ => (p.2 : ℝ) * poissonPMF lam p.1 * poissonPMF μ p.2) := by
  have hs := summable_mul_of_summable_norm (summable_norm_poissonPMF hlam) (summable_norm_mul_poissonPMF hμ)
  exact hs.congr (fun p => by ring)

private lemma summable_prod_bd {lam μ : ℝ} (hlam : 0 ≤ lam) (hμ : 0 ≤ μ)
    {c : ℕ × ℕ → ℝ} (hc : ∀ p, |c p| ≤ 1) :
    Summable (fun p : ℕ × ℕ => c p * poissonPMF lam p.1 * poissonPMF μ p.2) := by
  refine Summable.of_norm_bounded (summable_prod_poissonPMF hlam hμ) (fun p => ?_)
  have hw : 0 ≤ poissonPMF lam p.1 * poissonPMF μ p.2 :=
    mul_nonneg (poissonPMF_nonneg hlam _) (poissonPMF_nonneg hμ _)
  rw [mul_assoc, Real.norm_eq_abs, abs_mul, abs_of_nonneg hw]
  exact mul_le_of_le_one_left hw (hc p)

private lemma summable_prod_absDiff {lam μ : ℝ} (hlam : 0 ≤ lam) (hμ : 0 ≤ μ) :
    Summable (fun p : ℕ × ℕ => |(p.1 : ℝ) - (p.2 : ℝ)| * poissonPMF lam p.1 * poissonPMF μ p.2) := by
  refine Summable.of_norm_bounded ((summable_prod_fst hlam hμ).add (summable_prod_snd hlam hμ))
    (fun p => ?_)
  have hw : 0 ≤ poissonPMF lam p.1 * poissonPMF μ p.2 :=
    mul_nonneg (poissonPMF_nonneg hlam _) (poissonPMF_nonneg hμ _)
  rw [mul_assoc, Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg hw]
  have htri : |(p.1 : ℝ) - (p.2 : ℝ)| ≤ (p.1 : ℝ) + (p.2 : ℝ) := by
    calc |(p.1 : ℝ) - (p.2 : ℝ)| ≤ |(p.1 : ℝ)| + |(p.2 : ℝ)| := abs_sub _ _
      _ = (p.1 : ℝ) + (p.2 : ℝ) := by
          rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
  calc |(p.1 : ℝ) - (p.2 : ℝ)| * (poissonPMF lam p.1 * poissonPMF μ p.2)
      ≤ ((p.1 : ℝ) + (p.2 : ℝ)) * (poissonPMF lam p.1 * poissonPMF μ p.2) :=
        mul_le_mul_of_nonneg_right htri hw
    _ = (p.1 : ℝ) * poissonPMF lam p.1 * poissonPMF μ p.2 +
        (p.2 : ℝ) * poissonPMF lam p.1 * poissonPMF μ p.2 := by ring

private lemma summable_prod_ite_snd {lam μ : ℝ} (hlam : 0 ≤ lam) (hμ : 0 ≤ μ)
    (P : ℕ × ℕ → Prop) [DecidablePred P] :
    Summable (fun p : ℕ × ℕ => (if P p then (p.2 : ℝ) else 0) * poissonPMF lam p.1 * poissonPMF μ p.2) := by
  refine Summable.of_norm_bounded (summable_prod_snd hlam hμ) (fun p => ?_)
  have hw : 0 ≤ poissonPMF lam p.1 * poissonPMF μ p.2 :=
    mul_nonneg (poissonPMF_nonneg hlam _) (poissonPMF_nonneg hμ _)
  rw [mul_assoc, Real.norm_eq_abs, abs_mul, abs_of_nonneg hw]
  split_ifs
  · rw [abs_of_nonneg (Nat.cast_nonneg _), mul_assoc]
  · simp only [abs_zero, zero_mul]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (poissonPMF_nonneg hlam _)) (poissonPMF_nonneg hμ _)

private lemma summable_prod_ite_fst {lam μ : ℝ} (hlam : 0 ≤ lam) (hμ : 0 ≤ μ)
    (P : ℕ × ℕ → Prop) [DecidablePred P] :
    Summable (fun p : ℕ × ℕ => (if P p then (p.1 : ℝ) else 0) * poissonPMF lam p.1 * poissonPMF μ p.2) := by
  refine Summable.of_norm_bounded (summable_prod_fst hlam hμ) (fun p => ?_)
  have hw : 0 ≤ poissonPMF lam p.1 * poissonPMF μ p.2 :=
    mul_nonneg (poissonPMF_nonneg hlam _) (poissonPMF_nonneg hμ _)
  rw [mul_assoc, Real.norm_eq_abs, abs_mul, abs_of_nonneg hw]
  split_ifs
  · rw [abs_of_nonneg (Nat.cast_nonneg _), mul_assoc]
  · simp only [abs_zero, zero_mul]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (poissonPMF_nonneg hlam _)) (poissonPMF_nonneg hμ _)

private noncomputable def evProb (P : ℕ × ℕ → Prop) [DecidablePred P] (lam μ : ℝ) : ℝ :=
  ∑' p : ℕ × ℕ, (if P p then (1 : ℝ) else 0) * poissonPMF lam p.1 * poissonPMF μ p.2

private lemma summable_evProb (P : ℕ × ℕ → Prop) [DecidablePred P] {lam μ : ℝ}
    (hlam : 0 ≤ lam) (hμ : 0 ≤ μ) :
    Summable (fun p : ℕ × ℕ => (if P p then (1 : ℝ) else 0) * poissonPMF lam p.1 * poissonPMF μ p.2) :=
  summable_prod_bd hlam hμ (fun p => by split_ifs <;> norm_num)

private lemma tsum_ylt {lam μ : ℝ} (hlam : 0 ≤ lam) (hμ : 0 ≤ μ) :
    (∑' p : ℕ × ℕ, (if p.1 < p.2 then (p.2 : ℝ) else 0) * poissonPMF lam p.1 * poissonPMF μ p.2) =
      μ * evProb (fun p => p.1 ≤ p.2) lam μ := by
  have hylt := summable_prod_ite_snd hlam hμ (fun p => p.1 < p.2)
  have hle := summable_evProb (fun p => p.1 ≤ p.2) hlam hμ
  rw [hylt.tsum_prod]
  unfold evProb
  rw [hle.tsum_prod]
  have hinner : ∀ x : ℕ,
      (∑' y : ℕ, (if x < y then (y : ℝ) else 0) * poissonPMF lam x * poissonPMF μ y) =
      μ * ∑' y : ℕ, (if x ≤ y then (1 : ℝ) else 0) * poissonPMF lam x * poissonPMF μ y := by
    intro x
    have hyx : Summable (fun y : ℕ => (if x < y then (y : ℝ) else 0) * poissonPMF lam x * poissonPMF μ y) :=
      hylt.comp_injective (i := fun y => (x, y)) (fun _ _ h => (Prod.mk.inj h).2)
    have hlex : Summable (fun y : ℕ => (if x ≤ y then (1 : ℝ) else 0) * poissonPMF lam x * poissonPMF μ y) :=
      hle.comp_injective (i := fun y => (x, y)) (fun _ _ h => (Prod.mk.inj h).2)
    rw [hyx.tsum_eq_zero_add]
    have hz : (if x < 0 then ((0 : ℕ) : ℝ) else 0) * poissonPMF lam x * poissonPMF μ 0 = 0 := by simp
    rw [hz, zero_add]
    have hsub : (fun y : ℕ => (if x < y + 1 then ((y + 1 : ℕ) : ℝ) else 0) *
          poissonPMF lam x * poissonPMF μ (y + 1)) =
        fun y => μ * ((if x ≤ y then (1 : ℝ) else 0) * poissonPMF lam x * poissonPMF μ y) := by
      funext y
      have hs := poissonPMF_succ μ y
      by_cases hxy : x ≤ y
      · have hxy' : x < y + 1 := by omega
        simp only [hxy', hxy, ↓reduceIte, Nat.cast_add, Nat.cast_one, one_mul]
        calc (↑y + 1) * poissonPMF lam x * poissonPMF μ (y + 1)
            = poissonPMF lam x * ((↑y + 1) * poissonPMF μ (y + 1)) := by ring
          _ = poissonPMF lam x * (μ * poissonPMF μ y) := by rw [hs]
          _ = μ * (poissonPMF lam x * poissonPMF μ y) := by ring
      · have hxy' : ¬ x < y + 1 := by omega
        simp [hxy', hxy]
    rw [hsub, hlex.tsum_mul_left]
  simp_rw [hinner]
  exact hle.prod.tsum_mul_left μ

private lemma tsum_comm_prod {f : ℕ × ℕ → ℝ} (hf : Summable f) :
    ∑' p : ℕ × ℕ, f p = ∑' y : ℕ, ∑' x : ℕ, f (x, y) := by
  rw [← (Equiv.prodComm ℕ ℕ).tsum_eq f]
  exact hf.prod_symm.tsum_prod

private lemma tsum_xlt {lam μ : ℝ} (hlam : 0 ≤ lam) (hμ : 0 ≤ μ) :
    (∑' p : ℕ × ℕ, (if p.1 < p.2 then (p.1 : ℝ) else 0) * poissonPMF lam p.1 * poissonPMF μ p.2) =
      lam * evProb (fun p => p.1 + 1 < p.2) lam μ := by
  have hxlt := summable_prod_ite_fst hlam hμ (fun p => p.1 < p.2)
  have hlt2 := summable_evProb (fun p => p.1 + 1 < p.2) hlam hμ
  have hxlt_swap := hxlt.prod_symm
  have hlt2_swap := hlt2.prod_symm
  rw [tsum_comm_prod hxlt]
  unfold evProb
  rw [tsum_comm_prod hlt2]
  have hinner : ∀ y : ℕ,
      (∑' x : ℕ, (if x < y then (x : ℝ) else 0) * poissonPMF lam x * poissonPMF μ y) =
      lam * ∑' x : ℕ, (if x + 1 < y then (1 : ℝ) else 0) * poissonPMF lam x * poissonPMF μ y := by
    intro y
    have hxy : Summable (fun x : ℕ => (if x < y then (x : ℝ) else 0) * poissonPMF lam x * poissonPMF μ y) :=
      hxlt_swap.comp_injective (i := fun x => (y, x)) (fun _ _ h => (Prod.mk.inj h).2)
    have hlt2y : Summable (fun x : ℕ => (if x + 1 < y then (1 : ℝ) else 0) * poissonPMF lam x * poissonPMF μ y) :=
      hlt2_swap.comp_injective (i := fun x => (y, x)) (fun _ _ h => (Prod.mk.inj h).2)
    rw [hxy.tsum_eq_zero_add]
    have hz : (if 0 < y then ((0 : ℕ) : ℝ) else 0) * poissonPMF lam 0 * poissonPMF μ y = 0 := by simp
    rw [hz, zero_add]
    have hsub : (fun x : ℕ => (if x + 1 < y then ((x + 1 : ℕ) : ℝ) else 0) *
          poissonPMF lam (x + 1) * poissonPMF μ y) =
        fun x => lam * ((if x + 1 < y then (1 : ℝ) else 0) * poissonPMF lam x * poissonPMF μ y) := by
      funext x
      have hs := poissonPMF_succ lam x
      by_cases hxy' : x + 1 < y
      · simp only [hxy', ↓reduceIte, Nat.cast_add, Nat.cast_one, one_mul]
        rw [hs]; ring
      · simp [hxy']
    rw [hsub, hlt2y.tsum_mul_left]
  simp_rw [hinner]
  have hprod : Summable (fun y : ℕ => ∑' x : ℕ,
      (if x + 1 < y then (1 : ℝ) else 0) * poissonPMF lam x * poissonPMF μ y) :=
    hlt2_swap.prod
  exact hprod.tsum_mul_left lam

private lemma tsum_evProb_eq (lam μ : ℝ) (hlam : 0 ≤ lam) (hμ : 0 ≤ μ) :
    evProb (fun p => p.1 = p.2) lam μ = ∑' n : ℕ, poissonPMF lam n * poissonPMF μ n := by
  unfold evProb
  rw [(summable_evProb (fun p => p.1 = p.2) hlam hμ).tsum_prod]
  refine tsum_congr (fun x => ?_)
  have h : (fun y : ℕ => (if x = y then (1 : ℝ) else 0) * poissonPMF lam x * poissonPMF μ y) =
      fun y => if y = x then poissonPMF lam x * poissonPMF μ y else 0 := by
    funext y; by_cases hxy : x = y <;> simp [hxy, eq_comm]
  rw [h, tsum_ite_eq x (fun y => poissonPMF lam x * poissonPMF μ y)]

private lemma tsum_evProb_succ (lam μ : ℝ) (hlam : 0 ≤ lam) (hμ : 0 ≤ μ) :
    evProb (fun p => p.2 = p.1 + 1) lam μ = ∑' n : ℕ, poissonPMF lam n * poissonPMF μ (n + 1) := by
  unfold evProb
  rw [(summable_evProb (fun p => p.2 = p.1 + 1) hlam hμ).tsum_prod]
  refine tsum_congr (fun x => ?_)
  have h : (fun y : ℕ => (if y = x + 1 then (1 : ℝ) else 0) * poissonPMF lam x * poissonPMF μ y) =
      fun y => if y = x + 1 then poissonPMF lam x * poissonPMF μ y else 0 := by
    funext y; by_cases hxy : y = x + 1 <;> simp [hxy]
  rw [h, tsum_ite_eq (x + 1) (fun y => poissonPMF lam x * poissonPMF μ y)]

private lemma evProb_part {lam μ : ℝ} (hlam : 0 ≤ lam) (hμ : 0 ≤ μ) :
    evProb (fun p => p.2 < p.1) lam μ + evProb (fun p => p.1 = p.2) lam μ +
      evProb (fun p => p.1 < p.2) lam μ = 1 := by
  have hgt := summable_evProb (fun p => p.2 < p.1) hlam hμ
  have hlt := summable_evProb (fun p => p.1 < p.2) hlam hμ
  have heq := summable_evProb (fun p => p.1 = p.2) hlam hμ
  have hprod := tsum_mul_tsum_of_summable_norm (summable_norm_poissonPMF hlam) (summable_norm_poissonPMF hμ)
  rw [tsum_poissonPMF, tsum_poissonPMF, mul_one] at hprod
  trans ∑' p : ℕ × ℕ, poissonPMF lam p.1 * poissonPMF μ p.2
  · unfold evProb
    rw [← hgt.tsum_add heq, ← (hgt.add heq).tsum_add hlt]
    refine tsum_congr (fun p => ?_)
    rcases lt_trichotomy p.1 p.2 with h | h | h
    · have h1' : ¬ p.2 < p.1 := by omega
      have h2' : p.1 ≠ p.2 := by omega
      simp [h, h1', h2']
    · simp [h]
    · have h1' : p.1 ≠ p.2 := by omega
      have h2' : ¬ p.1 < p.2 := by omega
      simp [h, h1', h2']
  · exact hprod.symm

private lemma evProb_le_eq {lam μ : ℝ} (hlam : 0 ≤ lam) (hμ : 0 ≤ μ) :
    evProb (fun p => p.1 ≤ p.2) lam μ =
      evProb (fun p => p.1 = p.2) lam μ + evProb (fun p => p.1 < p.2) lam μ := by
  have heq := summable_evProb (fun p => p.1 = p.2) hlam hμ
  have hlt := summable_evProb (fun p => p.1 < p.2) hlam hμ
  unfold evProb
  rw [← heq.tsum_add hlt]
  refine tsum_congr (fun p => ?_)
  rcases lt_trichotomy p.1 p.2 with h | h | h
  · have hle' : p.1 ≤ p.2 := h.le
    have hne' : p.1 ≠ p.2 := h.ne
    simp [h, hle', hne']
  · simp [h]
  · have hle' : ¬ p.1 ≤ p.2 := by omega
    have hne' : p.1 ≠ p.2 := by omega
    have hlt' : ¬ p.1 < p.2 := by omega
    simp [hle', hne', hlt']

private lemma evProb_lt_eq {lam μ : ℝ} (hlam : 0 ≤ lam) (hμ : 0 ≤ μ) :
    evProb (fun p => p.1 < p.2) lam μ =
      evProb (fun p => p.1 + 1 < p.2) lam μ + evProb (fun p => p.2 = p.1 + 1) lam μ := by
  have hlt2 := summable_evProb (fun p => p.1 + 1 < p.2) hlam hμ
  have hsucc := summable_evProb (fun p => p.2 = p.1 + 1) hlam hμ
  unfold evProb
  rw [← hlt2.tsum_add hsucc]
  refine tsum_congr (fun p => ?_)
  by_cases h12 : p.1 + 1 < p.2
  · have h13 : p.1 < p.2 := by omega
    have h14 : p.2 ≠ p.1 + 1 := by omega
    simp [h12, h13, h14]
  · by_cases h14 : p.2 = p.1 + 1
    · simp [h14]
    · have h13 : ¬ p.1 < p.2 := by omega
      simp [h12, h13, h14]

private lemma general_id {lam μ : ℝ} (hlam : 0 ≤ lam) (hμ : 0 ≤ μ) :
    absDiffExpectation lam μ =
      (lam - μ) * (∑' x : ℕ, ∑' y : ℕ,
        (if y < x then (1 : ℝ) else if x < y then -1 else 0) *
          poissonPMF lam x * poissonPMF μ y) +
      (lam + μ) * (∑' n : ℕ, poissonPMF lam n * poissonPMF μ n) +
      lam * (∑' n : ℕ, poissonPMF lam n * poissonPMF μ (n + 1)) +
      μ * (∑' n : ℕ, poissonPMF lam (n + 1) * poissonPMF μ n) := by
  have hAbs := summable_prod_absDiff hlam hμ
  have h1 := summable_prod_poissonPMF hlam hμ
  have hx := summable_prod_fst hlam hμ
  have hy := summable_prod_snd hlam hμ
  have hgt := summable_evProb (fun p => p.2 < p.1) hlam hμ
  have hlt := summable_evProb (fun p => p.1 < p.2) hlam hμ
  have hylt := summable_prod_ite_snd hlam hμ (fun p => p.1 < p.2)
  have hxlt := summable_prod_ite_fst hlam hμ (fun p => p.1 < p.2)
  have hsum_x : ∑' p : ℕ × ℕ, (p.1 : ℝ) * poissonPMF lam p.1 * poissonPMF μ p.2 = lam := by
    have hprod := tsum_mul_tsum_of_summable_norm (summable_norm_mul_poissonPMF hlam) (summable_norm_poissonPMF hμ)
    rw [tsum_mul_poissonPMF, tsum_poissonPMF, mul_one] at hprod
    exact hprod.symm
  have hsum_y : ∑' p : ℕ × ℕ, (p.2 : ℝ) * poissonPMF lam p.1 * poissonPMF μ p.2 = μ := by
    have hprod := tsum_mul_tsum_of_summable_norm (summable_norm_poissonPMF hlam) (summable_norm_mul_poissonPMF hμ)
    rw [tsum_poissonPMF, tsum_mul_poissonPMF, one_mul] at hprod
    trans ∑' p : ℕ × ℕ, poissonPMF lam p.1 * ((p.2 : ℝ) * poissonPMF μ p.2)
    · refine tsum_congr (fun p => by ring)
    · exact hprod.symm
  have hdiff_exp : absDiffExpectation lam μ =
      (lam - μ) + 2 * (μ * evProb (fun p => p.1 ≤ p.2) lam μ -
        lam * evProb (fun p => p.1 + 1 < p.2) lam μ) := by
    unfold absDiffExpectation
    rw [← hAbs.tsum_prod]
    have hsplit : (fun p : ℕ × ℕ => |(p.1 : ℝ) - (p.2 : ℝ)| * poissonPMF lam p.1 * poissonPMF μ p.2) =
        fun p => ((p.1 : ℝ) * poissonPMF lam p.1 * poissonPMF μ p.2 -
          (p.2 : ℝ) * poissonPMF lam p.1 * poissonPMF μ p.2) +
          2 * ((if p.1 < p.2 then (p.2 : ℝ) else 0) * poissonPMF lam p.1 * poissonPMF μ p.2 -
            (if p.1 < p.2 then (p.1 : ℝ) else 0) * poissonPMF lam p.1 * poissonPMF μ p.2) := by
      funext p
      by_cases hxy : p.1 < p.2
      · have hle' : (p.1 : ℝ) ≤ p.2 := by exact_mod_cast hxy.le
        rw [abs_of_nonpos (sub_nonpos.mpr hle')]
        simp only [hxy, ↓reduceIte]; ring
      · have hle' : (p.2 : ℝ) ≤ p.1 := by exact_mod_cast (not_lt.mp hxy)
        rw [abs_of_nonneg (sub_nonneg.mpr hle')]
        simp only [hxy, ↓reduceIte]; ring
    rw [hsplit, (hx.sub hy).tsum_add ((hylt.sub hxlt).mul_left 2), hx.tsum_sub hy,
      (hylt.sub hxlt).tsum_mul_left 2, hylt.tsum_sub hxlt, hsum_x, hsum_y,
      tsum_ylt hlam hμ, tsum_xlt hlam hμ]
  have hsign : (∑' x : ℕ, ∑' y : ℕ,
      (if y < x then (1 : ℝ) else if x < y then -1 else 0) * poissonPMF lam x * poissonPMF μ y) =
      evProb (fun p => p.2 < p.1) lam μ - evProb (fun p => p.1 < p.2) lam μ := by
    have hsb : Summable (fun p : ℕ × ℕ =>
        (if p.2 < p.1 then (1 : ℝ) else if p.1 < p.2 then -1 else 0) * poissonPMF lam p.1 * poissonPMF μ p.2) :=
      summable_prod_bd hlam hμ (fun p => by split_ifs <;> norm_num)
    unfold evProb
    rw [← hsb.tsum_prod, ← hgt.tsum_sub hlt]
    refine tsum_congr (fun p => ?_)
    rcases lt_trichotomy p.1 p.2 with h | h | h
    · have h1' : ¬ p.2 < p.1 := by omega
      simp [h, h1']
    · have h1' : ¬ p.2 < p.1 := by omega
      have h2' : ¬ p.1 < p.2 := by omega
      simp [h1', h2']
    · have h2' : ¬ p.1 < p.2 := by omega
      simp [h, h2']
  have hsymm : lam * (∑' n : ℕ, poissonPMF lam n * poissonPMF μ (n + 1)) =
      μ * (∑' n : ℕ, poissonPMF lam (n + 1) * poissonPMF μ n) := by
    have hsum1 : Summable (fun n : ℕ => poissonPMF lam n * poissonPMF μ (n + 1)) :=
      h1.comp_injective (i := fun n => (n, n + 1)) (fun _ _ hab => (Prod.mk.inj hab).1)
    have hsum2 : Summable (fun n : ℕ => poissonPMF lam (n + 1) * poissonPMF μ n) :=
      h1.comp_injective (i := fun n => (n + 1, n)) (fun _ _ hab => (Prod.mk.inj hab).2)
    rw [← hsum1.tsum_mul_left, ← hsum2.tsum_mul_left]
    refine tsum_congr (fun n => ?_)
    have h1n := poissonPMF_succ lam n
    have h2n := poissonPMF_succ μ n
    calc lam * (poissonPMF lam n * poissonPMF μ (n + 1))
        = (lam * poissonPMF lam n) * poissonPMF μ (n + 1) := by ring
      _ = ((n + 1 : ℝ) * poissonPMF lam (n + 1)) * poissonPMF μ (n + 1) := by rw [← h1n]
      _ = poissonPMF lam (n + 1) * ((n + 1 : ℝ) * poissonPMF μ (n + 1)) := by ring
      _ = poissonPMF lam (n + 1) * (μ * poissonPMF μ n) := by rw [h2n]
      _ = μ * (poissonPMF lam (n + 1) * poissonPMF μ n) := by ring
  rw [hdiff_exp, hsign, ← tsum_evProb_eq lam μ hlam hμ, ← hsymm, ← tsum_evProb_succ lam μ hlam hμ]
  have hpart := evProb_part hlam hμ
  have hle_eq := evProb_le_eq hlam hμ
  have hlt_eq := evProb_lt_eq hlam hμ
  conv_lhs => rw [← mul_one (lam - μ), ← hpart]
  rw [hle_eq, hlt_eq]
  ring

private lemma besselTerm_eq (lam : ℝ) (k n : ℕ) :
    poissonPMF lam n * poissonPMF lam (n + k) =
      Real.exp (-2 * lam) *
        ((2 * lam / 2) ^ (2 * n + k) / ((n.factorial : ℝ) * ((n + k).factorial : ℝ))) := by
  unfold poissonPMF
  rw [mul_div_cancel_left₀ lam two_ne_zero]
  have hexp : Real.exp (-lam) * Real.exp (-lam) = Real.exp (-2 * lam) := by
    rw [← Real.exp_add]; ring_nf
  have hpow : lam ^ n * lam ^ (n + k) = lam ^ (2 * n + k) := by
    rw [← pow_add]; ring_nf
  calc (Real.exp (-lam) * lam ^ n / ↑n.factorial) *
        (Real.exp (-lam) * lam ^ (n + k) / ↑(n + k).factorial)
      = (Real.exp (-lam) * Real.exp (-lam)) * (lam ^ n * lam ^ (n + k)) /
          (↑n.factorial * ↑(n + k).factorial) := by ring
    _ = Real.exp (-2 * lam) * (lam ^ (2 * n + k) / (↑n.factorial * ↑(n + k).factorial)) := by
        rw [hexp, hpow]; ring

private lemma tsum_bessel_eq {lam : ℝ} (hlam : 0 ≤ lam) (k : ℕ) :
    ∑' n : ℕ, poissonPMF lam n * poissonPMF lam (n + k) =
      Real.exp (-2 * lam) * modifiedBesselI k (2 * lam) := by
  have h1 := summable_prod_poissonPMF hlam hlam
  have hleft : Summable (fun n : ℕ => poissonPMF lam n * poissonPMF lam (n + k)) :=
    h1.comp_injective (i := fun n => (n, n + k)) (fun _ _ hab => (Prod.mk.inj hab).1)
  have hb_sum : Summable (fun m : ℕ =>
      (2 * lam / 2) ^ (2 * m + k) / ((m.factorial : ℝ) * ((m + k).factorial : ℝ))) := by
    have hmul : Summable (fun m : ℕ => Real.exp (2 * lam) * (poissonPMF lam m * poissonPMF lam (m + k))) :=
      hleft.mul_left (Real.exp (2 * lam))
    refine hmul.congr (fun m => ?_)
    rw [besselTerm_eq lam k m, ← mul_assoc, ← Real.exp_add]
    have hzero : 2 * lam + -2 * lam = 0 := by ring
    rw [hzero, Real.exp_zero, one_mul]
  have hcongr : (∑' n : ℕ, poissonPMF lam n * poissonPMF lam (n + k)) =
      ∑' n : ℕ, Real.exp (-2 * lam) *
        ((2 * lam / 2) ^ (2 * n + k) / ((n.factorial : ℝ) * ((n + k).factorial : ℝ))) :=
    tsum_congr (fun n => besselTerm_eq lam k n)
  rw [hcongr]
  unfold modifiedBesselI
  exact hb_sum.tsum_mul_left (Real.exp (-2 * lam))

end MO104008

theorem OMA.solution : type_of% @OMA.S_mo_104008.main := by
  refine ⟨fun lam μ hlam hμ => MO104008.general_id hlam hμ, fun lam hlam => ?_⟩
  have hg := MO104008.general_id hlam hlam
  have hb0 := MO104008.tsum_bessel_eq hlam 0
  have hb1 := MO104008.tsum_bessel_eq hlam 1
  have hcomm : (∑' n : ℕ, OMA.S_mo_104008.poissonPMF lam (n + 1) * OMA.S_mo_104008.poissonPMF lam n) =
      ∑' n : ℕ, OMA.S_mo_104008.poissonPMF lam n * OMA.S_mo_104008.poissonPMF lam (n + 1) := by
    refine tsum_congr (fun n => mul_comm _ _)
  simp only [Nat.add_zero] at hb0
  rw [hg, sub_self, zero_mul, zero_add, hcomm, hb0, hb1]
  ring
