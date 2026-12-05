import OMAReductions.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H1_R1_H2_R2_H1_R1

-- Credit: @Oceanswave

/-!
# Proof of `HardyLittlewood.first_hardy_littlewood_conjecture.R2.H2.R2.H2.R1.H2.R1.H1.R1.H2.R2.H1.R1.H1`

Proves discrete Fourier orthogonality on `Ico 0 (N + 1)` for frequencies in `Ioc 0 N`, derives
both 1D Parseval and 2D ternary orthogonality, uses inclusion-exclusion to separate the `ξ₁ = 0`
and `ξ₂ = 0` axes from `Ico 1 (N + 1)²`, bounds all four pieces by `4 * W * U * (log(N + M) + 1)³ / N`,
and concludes by the elementary bound `log x ≤ 8 * x^(1/8)`.
-/

open Finset Filter Complex

private lemma sum_exp_Ico_eq (N a b : ℕ) (ha : a ∈ Ioc 0 N) (hb : b ∈ Ioc 0 N) :
    ∑ ξ ∈ Ico 0 (N + 1),
      Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (a : ℂ) / ((N + 1 : ℕ) : ℂ))) *
      starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (b : ℂ) / ((N + 1 : ℕ) : ℂ)))) =
      if a = b then ((N + 1 : ℕ) : ℂ) else 0 := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (((a : ℂ) - (b : ℂ)) / ((N + 1 : ℕ) : ℂ)))
  have hterm : ∀ ξ : ℕ,
      Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (a : ℂ) / ((N + 1 : ℕ) : ℂ))) *
      starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (b : ℂ) / ((N + 1 : ℕ) : ℂ)))) =
      ζ ^ ξ := by
    intro ξ
    rw [← Complex.exp_conj]
    simp only [map_mul, map_div₀, Complex.conj_ofReal, map_natCast, map_ofNat, Complex.conj_I]
    rw [← Complex.exp_add, ← Complex.exp_nat_mul]
    congr 1
    ring
  simp_rw [hterm]
  by_cases hab : a = b
  · subst hab
    have hζ1 : ζ = 1 := by simp [ζ]
    simp [hζ1, Nat.Ico_zero_eq_range]
  · rw [if_neg hab, Nat.Ico_zero_eq_range]
    have hN1 : ((N + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
    have hζpow : ζ ^ (N + 1) = 1 := by
      dsimp [ζ]
      rw [← Complex.exp_nat_mul]
      have hexp : ((N + 1 : ℕ) : ℂ) *
          (2 * Real.pi * Complex.I * (((a : ℂ) - (b : ℂ)) / ((N + 1 : ℕ) : ℂ))) =
          (((a : ℤ) - (b : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        field_simp [hN1]
      rw [hexp]
      exact Complex.exp_int_mul_two_pi_mul_I ((a : ℤ) - (b : ℤ))
    have hζne : ζ ≠ 1 := by
      intro h1
      obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h1
      have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hdiv : ((a : ℂ) - (b : ℂ)) / ((N + 1 : ℕ) : ℂ) = (k : ℂ) := by
        apply mul_left_cancel₀ h2piI
        rw [hk]
        ring
      have heqC : (a : ℂ) - (b : ℂ) = (k : ℂ) * ((N + 1 : ℕ) : ℂ) := (div_eq_iff hN1).mp hdiv
      have heqZ : (a : ℤ) - (b : ℤ) = k * ((N + 1 : ℕ) : ℤ) := by exact_mod_cast heqC
      have ha1Z : (0 : ℤ) < (a : ℤ) := by exact_mod_cast (mem_Ioc.mp ha).1
      have ha2Z : (a : ℤ) ≤ (N : ℤ) := by exact_mod_cast (mem_Ioc.mp ha).2
      have hb1Z : (0 : ℤ) < (b : ℤ) := by exact_mod_cast (mem_Ioc.mp hb).1
      have hb2Z : (b : ℤ) ≤ (N : ℤ) := by exact_mod_cast (mem_Ioc.mp hb).2
      have heqZ' : (a : ℤ) - (b : ℤ) = k * ((N : ℤ) + 1) := by simpa [Nat.cast_add, Nat.cast_one] using heqZ
      rcases lt_trichotomy k 0 with hlt | rfl | hgt
      · nlinarith
      · omega
      · nlinarith
    rw [geom_sum_eq hζne, hζpow, sub_self, zero_div]

private lemma sum_Ico_parseval (N : ℕ) (u v : ℕ → ℂ) :
    let expN : ℕ → ℕ → ℂ := fun ξ n =>
      Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))
    ∑ ξ ∈ Ico 0 (N + 1),
      (∑ n ∈ Ioc 0 N, u n * expN ξ n) * starRingEnd ℂ (∑ m ∈ Ioc 0 N, v m * expN ξ m) =
      ((N + 1 : ℕ) : ℂ) * ∑ n ∈ Ioc 0 N, u n * starRingEnd ℂ (v n) := by
  intro expN
  have h1 : ∀ ξ : ℕ,
      (∑ n ∈ Ioc 0 N, u n * expN ξ n) * starRingEnd ℂ (∑ m ∈ Ioc 0 N, v m * expN ξ m) =
      ∑ n ∈ Ioc 0 N, ∑ m ∈ Ioc 0 N,
        (u n * starRingEnd ℂ (v m)) * (expN ξ n * starRingEnd ℂ (expN ξ m)) := by
    intro ξ
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_mul]
    ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  calc
    ∑ n ∈ Ioc 0 N, ∑ ξ ∈ Ico 0 (N + 1), ∑ m ∈ Ioc 0 N,
        (u n * starRingEnd ℂ (v m)) * (expN ξ n * starRingEnd ℂ (expN ξ m))
        = ∑ n ∈ Ioc 0 N, ∑ m ∈ Ioc 0 N,
            (u n * starRingEnd ℂ (v m)) *
              ∑ ξ ∈ Ico 0 (N + 1), expN ξ n * starRingEnd ℂ (expN ξ m) := by
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.mul_sum]
    _ = ∑ n ∈ Ioc 0 N, ∑ m ∈ Ioc 0 N,
          if n = m then ((N + 1 : ℕ) : ℂ) * (u n * starRingEnd ℂ (v m)) else 0 := by
          refine Finset.sum_congr rfl fun n hn => Finset.sum_congr rfl fun m hm => ?_
          rw [sum_exp_Ico_eq N n m hn hm]
          split_ifs <;> ring
    _ = ∑ n ∈ Ioc 0 N, ((N + 1 : ℕ) : ℂ) * (u n * starRingEnd ℂ (v n)) := by
          refine Finset.sum_congr rfl fun n hn => ?_
          rw [Finset.sum_ite_eq (Ioc 0 N) n, if_pos hn]
    _ = ((N + 1 : ℕ) : ℂ) * ∑ n ∈ Ioc 0 N, u n * starRingEnd ℂ (v n) := by
          rw [Finset.mul_sum]

private lemma sum_Ico_ternary (N : ℕ) (u v w : ℕ → ℂ) :
    let expN : ℕ → ℕ → ℂ := fun ξ n =>
      Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))
    ∑ ξ₁ ∈ Ico 0 (N + 1), ∑ ξ₂ ∈ Ico 0 (N + 1),
      (∑ n₁ ∈ Ioc 0 N, u n₁ * expN ξ₁ n₁) *
      (∑ n₂ ∈ Ioc 0 N, v n₂ * expN ξ₂ n₂) *
      starRingEnd ℂ (∑ n₃ ∈ Ioc 0 N, w n₃ * expN (ξ₁ + ξ₂) n₃) =
      ((N + 1 : ℕ) : ℂ) ^ 2 * ∑ n ∈ Ioc 0 N, u n * v n * starRingEnd ℂ (w n) := by
  intro expN
  have hexp_add : ∀ ξ₁ ξ₂ n₃ : ℕ, expN (ξ₁ + ξ₂) n₃ = expN ξ₁ n₃ * expN ξ₂ n₃ := fun ξ₁ ξ₂ n₃ => by
    dsimp [expN]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hstep1 : ∀ ξ₁ : ℕ,
      ∑ ξ₂ ∈ Ico 0 (N + 1),
        (∑ n₁ ∈ Ioc 0 N, u n₁ * expN ξ₁ n₁) *
        (∑ n₂ ∈ Ioc 0 N, v n₂ * expN ξ₂ n₂) *
        starRingEnd ℂ (∑ n₃ ∈ Ioc 0 N, w n₃ * expN (ξ₁ + ξ₂) n₃) =
      ((N + 1 : ℕ) : ℂ) *
        (∑ n₁ ∈ Ioc 0 N, u n₁ * expN ξ₁ n₁) *
        starRingEnd ℂ (∑ n₃ ∈ Ioc 0 N, (starRingEnd ℂ (v n₃) * w n₃) * expN ξ₁ n₃) := by
    intro ξ₁
    have hrewrite : ∀ ξ₂ : ℕ,
        (∑ n₁ ∈ Ioc 0 N, u n₁ * expN ξ₁ n₁) *
        (∑ n₂ ∈ Ioc 0 N, v n₂ * expN ξ₂ n₂) *
        starRingEnd ℂ (∑ n₃ ∈ Ioc 0 N, w n₃ * expN (ξ₁ + ξ₂) n₃) =
        (∑ n₁ ∈ Ioc 0 N, u n₁ * expN ξ₁ n₁) *
        ((∑ n₂ ∈ Ioc 0 N, v n₂ * expN ξ₂ n₂) *
         starRingEnd ℂ (∑ n₃ ∈ Ioc 0 N, (w n₃ * expN ξ₁ n₃) * expN ξ₂ n₃)) := by
      intro ξ₂
      rw [mul_assoc]
      apply congrArg (_ * ·)
      apply congrArg (_ * ·)
      apply congrArg (starRingEnd ℂ)
      refine Finset.sum_congr rfl fun n₃ _ => ?_
      rw [hexp_add, mul_assoc]
    simp_rw [hrewrite, ← Finset.mul_sum]
    rw [sum_Ico_parseval N v (fun n₃ => w n₃ * expN ξ₁ n₃)]
    have hconj : ∑ n₃ ∈ Ioc 0 N, v n₃ * starRingEnd ℂ (w n₃ * expN ξ₁ n₃) =
        starRingEnd ℂ (∑ n₃ ∈ Ioc 0 N, (starRingEnd ℂ (v n₃) * w n₃) * expN ξ₁ n₃) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun n₃ _ => ?_
      simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
      ring
    rw [hconj]
    ring
  simp_rw [hstep1]
  have hpull :
      ∑ ξ₁ ∈ Ico 0 (N + 1),
        ((N + 1 : ℕ) : ℂ) * (∑ n₁ ∈ Ioc 0 N, u n₁ * expN ξ₁ n₁) *
        starRingEnd ℂ (∑ n₃ ∈ Ioc 0 N, (starRingEnd ℂ (v n₃) * w n₃) * expN ξ₁ n₃) =
      ((N + 1 : ℕ) : ℂ) *
        ∑ ξ₁ ∈ Ico 0 (N + 1),
          (∑ n₁ ∈ Ioc 0 N, u n₁ * expN ξ₁ n₁) *
          starRingEnd ℂ (∑ n₃ ∈ Ioc 0 N, (starRingEnd ℂ (v n₃) * w n₃) * expN ξ₁ n₃) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ξ₁ _ => by ring
  rw [hpull, sum_Ico_parseval N u (fun n₃ => starRingEnd ℂ (v n₃) * w n₃)]
  have hsimp : ∑ n ∈ Ioc 0 N, u n * starRingEnd ℂ (starRingEnd ℂ (v n) * w n) =
      ∑ n ∈ Ioc 0 N, u n * v n * starRingEnd ℂ (w n) := by
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
    ring
  rw [hsimp]
  ring

theorem OMA.solution :
    OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H1_R1_H2_R2_H1_R1.H1 := by
  intro W M ε hM hε a₁ a₂ a₃ hsupp hbd1 hbd2 hbd3
  obtain ⟨K, hK⟩ := exists_nat_gt (8 * 17 ^ 3 * (W : ℝ) / ε)
  let K' := max K 1
  have hK'_ge1 : 1 ≤ K' := le_max_right K 1
  have hK'_gt : 8 * 17 ^ 3 * (W : ℝ) / ε < (K' : ℝ) :=
    lt_of_lt_of_le hK (Nat.cast_le.mpr (le_max_left K 1))
  filter_upwards [eventually_ge_atTop (max (max M 1) (K' ^ 4))] with N hN
  have hNM : M ≤ N := le_trans (le_max_left M 1) (le_trans (le_max_left _ _) hN)
  have hN1 : 1 ≤ N := le_trans (le_max_right M 1) (le_trans (le_max_left _ _) hN)
  have hNK4 : K' ^ 4 ≤ N := le_trans (le_max_right _ _) hN
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN1pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos N)
  set U : ℕ := Nat.sqrt (Nat.sqrt N) + 1
  set L : ℝ := Real.log ((N + M : ℕ) : ℝ) + 1
  have hLpos : 0 < L := by
    have : 0 ≤ Real.log ((N + M : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N + M))
    linarith
  let expN : ℕ → ℕ → ℂ := fun ξ n =>
    Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))
  let F : (ℕ → ℕ → ℝ) → ℕ → ℂ := fun a ξ => ∑ n ∈ Ioc 0 N, (a N n : ℂ) * expN ξ n
  let g : ℕ → ℕ → ℂ := fun ξ₁ ξ₂ => F a₁ ξ₁ * F a₂ ξ₂ * starRingEnd ℂ (F a₃ (ξ₁ + ξ₂))
  -- Inclusion-exclusion for Ico 1 (N + 1) inside Ico 0 (N + 1)
  have hIco : Ico 0 (N + 1) = insert 0 (Ico 1 (N + 1)) := by
    ext x; simp only [mem_Ico, mem_insert]; omega
  have h0not : (0 : ℕ) ∉ Ico 1 (N + 1) := by simp
  have hincl :
      ∑ ξ₁ ∈ Ico 1 (N + 1), ∑ ξ₂ ∈ Ico 1 (N + 1), g ξ₁ ξ₂ =
        (∑ ξ₁ ∈ Ico 0 (N + 1), ∑ ξ₂ ∈ Ico 0 (N + 1), g ξ₁ ξ₂) -
        (∑ ξ₂ ∈ Ico 0 (N + 1), g 0 ξ₂) -
        (∑ ξ₁ ∈ Ico 0 (N + 1), g ξ₁ 0) + g 0 0 := by
    have hsplit1 : ∀ h : ℕ → ℂ, ∑ ξ ∈ Ico 0 (N + 1), h ξ = h 0 + ∑ ξ ∈ Ico 1 (N + 1), h ξ :=
      fun h => by rw [hIco, Finset.sum_insert h0not]
    rw [hsplit1 (fun ξ₁ => ∑ ξ₂ ∈ Ico 0 (N + 1), g ξ₁ ξ₂),
      hsplit1 (fun ξ₂ => g 0 ξ₂), hsplit1 (fun ξ₁ => g ξ₁ 0)]
    have hinner : ∑ ξ₁ ∈ Ico 1 (N + 1), ∑ ξ₂ ∈ Ico 0 (N + 1), g ξ₁ ξ₂ =
        (∑ ξ₁ ∈ Ico 1 (N + 1), g ξ₁ 0) + ∑ ξ₁ ∈ Ico 1 (N + 1), ∑ ξ₂ ∈ Ico 1 (N + 1), g ξ₁ ξ₂ := by
      simp_rw [hsplit1 (fun ξ₂ => g _ ξ₂), Finset.sum_add_distrib]
    rw [hinner]
    ring
  -- Helper support & norm bounds on Ioc 0 N
  have hcard_small : ((Ioc 0 N).filter (· ≤ U)).card ≤ U := by
    have hsub : (Ioc 0 N).filter (· ≤ U) ⊆ Ioc 0 U := by
      intro x hx
      simp only [mem_filter, mem_Ioc] at hx ⊢
      exact ⟨hx.1.1, hx.2⟩
    exact (Finset.card_le_card hsub).trans (by simp [Nat.card_Ioc])
  have hsum_a1_bd : ∀ (h : ℕ → ℂ) (B : ℝ), 0 ≤ B →
      (∀ n ∈ Ioc 0 N, ‖h n‖ ≤ B) →
      ‖∑ n ∈ Ioc 0 N, (a₁ N n : ℂ) * h n‖ ≤ (U : ℝ) * (L * B) := by
    intro h B hB hh
    have hfilt : ∑ n ∈ Ioc 0 N, (a₁ N n : ℂ) * h n =
        ∑ n ∈ (Ioc 0 N).filter (· ≤ U), (a₁ N n : ℂ) * h n := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun n hn hnf => ?_
      have hgt : U < n := by
        simp only [mem_filter, hn, true_and, not_le] at hnf
        exact hnf
      rw [hsupp N n hgt, Complex.ofReal_zero, zero_mul]
    rw [hfilt]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ n ∈ (Ioc 0 N).filter (· ≤ U), ‖(a₁ N n : ℂ) * h n‖
        ≤ ∑ _ ∈ (Ioc 0 N).filter (· ≤ U), (L * B) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn' := (mem_filter.mp hn).1
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul (hbd1 N n (mem_Ioc.mp hn').1 (mem_Ioc.mp hn').2) (hh n hn')
            (norm_nonneg _) hLpos.le
      _ = (((Ioc 0 N).filter (· ≤ U)).card : ℝ) * (L * B) := by simp
      _ ≤ (U : ℝ) * (L * B) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_small) (mul_nonneg hLpos.le hB)
  have hF0_1 : ‖F a₁ 0‖ ≤ (U : ℝ) * L := by
    simpa [F, expN, mul_one] using hsum_a1_bd (fun _ => 1) 1 zero_le_one (fun _ _ => by simp)
  have hF0_2 : ‖F a₂ 0‖ ≤ (N : ℝ) * L := by
    have h1 : F a₂ 0 = ∑ n ∈ Ioc 0 N, (a₂ N n : ℂ) := by simp [F, expN]
    rw [h1]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ n ∈ Ioc 0 N, ‖(a₂ N n : ℂ)‖
        ≤ ∑ _ ∈ Ioc 0 N, L := Finset.sum_le_sum fun n hn => by
          rw [Complex.norm_real, Real.norm_eq_abs]
          exact hbd2 N n (mem_Ioc.mp hn).1 (mem_Ioc.mp hn).2
      _ = (N : ℝ) * L := by simp [Nat.card_Ioc]
  have hF0_3 : ‖F a₃ 0‖ ≤ (N : ℝ) * L := by
    have h1 : F a₃ 0 = ∑ n ∈ Ioc 0 N, (a₃ N n : ℂ) := by simp [F, expN]
    rw [h1]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ n ∈ Ioc 0 N, ‖(a₃ N n : ℂ)‖
        ≤ ∑ _ ∈ Ioc 0 N, L := Finset.sum_le_sum fun n hn => by
          rw [Complex.norm_real, Real.norm_eq_abs]
          exact hbd3 N n (mem_Ioc.mp hn).1 (mem_Ioc.mp hn).2
      _ = (N : ℝ) * L := by simp [Nat.card_Ioc]
  -- Bound the 4 pieces
  have hp1 : ‖∑ ξ₁ ∈ Ico 0 (N + 1), ∑ ξ₂ ∈ Ico 0 (N + 1), g ξ₁ ξ₂‖ ≤
      ((N + 1 : ℕ) : ℝ) ^ 2 * ((U : ℝ) * L ^ 3) := by
    have heq := sum_Ico_ternary N (fun n => (a₁ N n : ℂ)) (fun n => (a₂ N n : ℂ)) (fun n => (a₃ N n : ℂ))
    dsimp only at heq
    change ‖∑ ξ₁ ∈ Ico 0 (N + 1), ∑ ξ₂ ∈ Ico 0 (N + 1),
      (∑ n₁ ∈ Ioc 0 N, (a₁ N n₁ : ℂ) * expN ξ₁ n₁) *
      (∑ n₂ ∈ Ioc 0 N, (a₂ N n₂ : ℂ) * expN ξ₂ n₂) *
      starRingEnd ℂ (∑ n₃ ∈ Ioc 0 N, (a₃ N n₃ : ℂ) * expN (ξ₁ + ξ₂) n₃)‖ ≤ _
    rw [heq, norm_mul, norm_pow, Complex.norm_natCast]
    have hdiag : ‖∑ n ∈ Ioc 0 N, (a₁ N n : ℂ) * (a₂ N n : ℂ) * starRingEnd ℂ (a₃ N n : ℂ)‖ ≤
        (U : ℝ) * L ^ 3 := by
      have hre : ∑ n ∈ Ioc 0 N, (a₁ N n : ℂ) * (a₂ N n : ℂ) * starRingEnd ℂ (a₃ N n : ℂ) =
          ∑ n ∈ Ioc 0 N, (a₁ N n : ℂ) * ((a₂ N n : ℂ) * starRingEnd ℂ (a₃ N n : ℂ)) :=
        Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
      rw [hre]
      have hbd := hsum_a1_bd (fun n => (a₂ N n : ℂ) * starRingEnd ℂ (a₃ N n : ℂ)) (L ^ 2)
        (sq_nonneg L) (fun n hn => by
          rw [norm_mul, Complex.norm_conj, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs, sq]
          exact mul_le_mul (hbd2 N n (mem_Ioc.mp hn).1 (mem_Ioc.mp hn).2)
            (hbd3 N n (mem_Ioc.mp hn).1 (mem_Ioc.mp hn).2) (abs_nonneg _) hLpos.le)
      linarith [show (U : ℝ) * (L * L ^ 2) = (U : ℝ) * L ^ 3 by ring]
    exact mul_le_mul_of_nonneg_left hdiag (sq_nonneg _)
  have hp2 : ‖∑ ξ₂ ∈ Ico 0 (N + 1), g 0 ξ₂‖ ≤
      ((N + 1 : ℕ) : ℝ) * ((N : ℝ) * ((U : ℝ) * L ^ 3)) := by
    have heq : ∑ ξ₂ ∈ Ico 0 (N + 1), g 0 ξ₂ =
        F a₁ 0 * (((N + 1 : ℕ) : ℂ) * ∑ n ∈ Ioc 0 N, (a₂ N n : ℂ) * starRingEnd ℂ (a₃ N n : ℂ)) := by
      have hpull : ∑ ξ₂ ∈ Ico 0 (N + 1), g 0 ξ₂ =
          F a₁ 0 * ∑ ξ₂ ∈ Ico 0 (N + 1), F a₂ ξ₂ * starRingEnd ℂ (F a₃ ξ₂) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ξ₂ _ => by dsimp [g]; rw [zero_add, mul_assoc]
      rw [hpull, sum_Ico_parseval N (fun n => (a₂ N n : ℂ)) (fun n => (a₃ N n : ℂ))]
    rw [heq, norm_mul, norm_mul, Complex.norm_natCast]
    have h23 : ‖∑ n ∈ Ioc 0 N, (a₂ N n : ℂ) * starRingEnd ℂ (a₃ N n : ℂ)‖ ≤ (N : ℝ) * L ^ 2 := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ n ∈ Ioc 0 N, ‖(a₂ N n : ℂ) * starRingEnd ℂ (a₃ N n : ℂ)‖
          ≤ ∑ _ ∈ Ioc 0 N, L ^ 2 := Finset.sum_le_sum fun n hn => by
            rw [norm_mul, Complex.norm_conj, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs, sq]
            exact mul_le_mul (hbd2 N n (mem_Ioc.mp hn).1 (mem_Ioc.mp hn).2)
              (hbd3 N n (mem_Ioc.mp hn).1 (mem_Ioc.mp hn).2) (abs_nonneg _) hLpos.le
        _ = (N : ℝ) * L ^ 2 := by simp [Nat.card_Ioc]
    have hmul := mul_le_mul hF0_1 (mul_le_mul_of_nonneg_left h23 hN1pos.le)
      (by positivity) (by positivity)
    linarith [show (U : ℝ) * L * (((N + 1 : ℕ) : ℝ) * ((N : ℝ) * L ^ 2)) =
      ((N + 1 : ℕ) : ℝ) * ((N : ℝ) * ((U : ℝ) * L ^ 3)) by ring]
  have hp3 : ‖∑ ξ₁ ∈ Ico 0 (N + 1), g ξ₁ 0‖ ≤
      ((N + 1 : ℕ) : ℝ) * ((N : ℝ) * ((U : ℝ) * L ^ 3)) := by
    have heq : ∑ ξ₁ ∈ Ico 0 (N + 1), g ξ₁ 0 =
        F a₂ 0 * (((N + 1 : ℕ) : ℂ) * ∑ n ∈ Ioc 0 N, (a₁ N n : ℂ) * starRingEnd ℂ (a₃ N n : ℂ)) := by
      have hpull : ∑ ξ₁ ∈ Ico 0 (N + 1), g ξ₁ 0 =
          F a₂ 0 * ∑ ξ₁ ∈ Ico 0 (N + 1), F a₁ ξ₁ * starRingEnd ℂ (F a₃ ξ₁) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ξ₁ _ => by dsimp [g]; ring
      rw [hpull, sum_Ico_parseval N (fun n => (a₁ N n : ℂ)) (fun n => (a₃ N n : ℂ))]
    rw [heq, norm_mul, norm_mul, Complex.norm_natCast]
    have h13 : ‖∑ n ∈ Ioc 0 N, (a₁ N n : ℂ) * starRingEnd ℂ (a₃ N n : ℂ)‖ ≤ (U : ℝ) * L ^ 2 := by
      have hbd := hsum_a1_bd (fun n => starRingEnd ℂ (a₃ N n : ℂ)) L hLpos.le fun n hn => by
        rw [Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs]
        exact hbd3 N n (mem_Ioc.mp hn).1 (mem_Ioc.mp hn).2
      linarith [show (U : ℝ) * (L * L) = (U : ℝ) * L ^ 2 by ring]
    have hmul := mul_le_mul hF0_2 (mul_le_mul_of_nonneg_left h13 hN1pos.le)
      (by positivity) (by positivity)
    linarith [show (N : ℝ) * L * (((N + 1 : ℕ) : ℝ) * ((U : ℝ) * L ^ 2)) =
      ((N + 1 : ℕ) : ℝ) * ((N : ℝ) * ((U : ℝ) * L ^ 3)) by ring]
  have hp4 : ‖g 0 0‖ ≤ (N : ℝ) ^ 2 * ((U : ℝ) * L ^ 3) := by
    dsimp [g]
    rw [norm_mul, norm_mul, Complex.norm_conj]
    have h12 := mul_le_mul hF0_1 hF0_2 (norm_nonneg _) (by positivity)
    have h123 := mul_le_mul h12 hF0_3 (norm_nonneg _) (by positivity)
    linarith [show (U : ℝ) * L * ((N : ℝ) * L) * ((N : ℝ) * L) = (N : ℝ) ^ 2 * ((U : ℝ) * L ^ 3) by ring]
  have hN_le_N1 : (N : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ N
  have hS_bd : ‖∑ ξ₁ ∈ Ico 1 (N + 1), ∑ ξ₂ ∈ Ico 1 (N + 1), g ξ₁ ξ₂‖ ≤
      4 * ((N + 1 : ℕ) : ℝ) ^ 2 * ((U : ℝ) * L ^ 3) := by
    rw [hincl]
    have ht1 := norm_add_le
      ((∑ ξ₁ ∈ Ico 0 (N + 1), ∑ ξ₂ ∈ Ico 0 (N + 1), g ξ₁ ξ₂) -
        (∑ ξ₂ ∈ Ico 0 (N + 1), g 0 ξ₂) -
        (∑ ξ₁ ∈ Ico 0 (N + 1), g ξ₁ 0)) (g 0 0)
    have ht2 := norm_sub_le
      ((∑ ξ₁ ∈ Ico 0 (N + 1), ∑ ξ₂ ∈ Ico 0 (N + 1), g ξ₁ ξ₂) -
        (∑ ξ₂ ∈ Ico 0 (N + 1), g 0 ξ₂))
      (∑ ξ₁ ∈ Ico 0 (N + 1), g ξ₁ 0)
    have ht3 := norm_sub_le
      (∑ ξ₁ ∈ Ico 0 (N + 1), ∑ ξ₂ ∈ Ico 0 (N + 1), g ξ₁ ξ₂)
      (∑ ξ₂ ∈ Ico 0 (N + 1), g 0 ξ₂)
    have hUL3 : 0 ≤ (U : ℝ) * L ^ 3 := by positivity
    have hle2 : ((N + 1 : ℕ) : ℝ) * ((N : ℝ) * ((U : ℝ) * L ^ 3)) ≤
        ((N + 1 : ℕ) : ℝ) ^ 2 * ((U : ℝ) * L ^ 3) := by
      rw [sq, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hN_le_N1 hUL3) hN1pos.le
    have hle4 : (N : ℝ) ^ 2 * ((U : ℝ) * L ^ 3) ≤
        ((N + 1 : ℕ) : ℝ) ^ 2 * ((U : ℝ) * L ^ 3) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg N) hN_le_N1 2) hUL3
    linarith
  -- Combine with prefactor W / (N * (N + 1)^2)
  have hmain_bd :
      ‖((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ) ^ 2)) *
        ∑ ξ₁ ∈ Ico 1 (N + 1), ∑ ξ₂ ∈ Ico 1 (N + 1), g ξ₁ ξ₂‖ ≤
      4 * (W : ℝ) * ((U : ℝ) * L ^ 3) / (N : ℝ) := by
    rw [norm_mul, norm_div, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_natCast,
      Complex.norm_natCast]
    have hdenom : 0 < (N : ℝ) * ((N + 1 : ℕ) : ℝ) ^ 2 := by positivity
    have hstep := mul_le_mul_of_nonneg_left hS_bd (div_nonneg (Nat.cast_nonneg W) hdenom.le)
    have hsimp : (W : ℝ) / ((N : ℝ) * ((N + 1 : ℕ) : ℝ) ^ 2) *
        (4 * ((N + 1 : ℕ) : ℝ) ^ 2 * ((U : ℝ) * L ^ 3)) =
        4 * (W : ℝ) * ((U : ℝ) * L ^ 3) / (N : ℝ) := by
      field_simp [hNpos.ne', hN1pos.ne']
    linarith
  -- Elementary bound: U ≤ 2 N^(1/4), L ≤ 17 N^(1/8), K' ≤ N^(3/8)
  have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hsqrt4 : (Nat.sqrt (Nat.sqrt N)) ^ 4 ≤ N := by
    have h1 : Nat.sqrt (Nat.sqrt N) * Nat.sqrt (Nat.sqrt N) ≤ Nat.sqrt N := Nat.sqrt_le (Nat.sqrt N)
    have h2 : Nat.sqrt N * Nat.sqrt N ≤ N := Nat.sqrt_le N
    calc (Nat.sqrt (Nat.sqrt N)) ^ 4
        = (Nat.sqrt (Nat.sqrt N) * Nat.sqrt (Nat.sqrt N)) *
            (Nat.sqrt (Nat.sqrt N) * Nat.sqrt (Nat.sqrt N)) := by ring
      _ ≤ Nat.sqrt N * Nat.sqrt N := Nat.mul_le_mul h1 h1
      _ ≤ N := h2
  have hsqrt_rpow : ((Nat.sqrt (Nat.sqrt N) : ℕ) : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
    have h4 : ((Nat.sqrt (Nat.sqrt N) : ℝ) ^ (4 : ℝ)) ≤ (N : ℝ) := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact_mod_cast hsqrt4
    calc ((Nat.sqrt (Nat.sqrt N) : ℕ) : ℝ)
        = ((Nat.sqrt (Nat.sqrt N) : ℝ) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_mul (Nat.cast_nonneg _), show (4 : ℝ) * (1 / 4 : ℝ) = 1 by norm_num,
            Real.rpow_one]
      _ ≤ (N : ℝ) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) h4 (by norm_num)
  have h1_le_N14 : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow hNge1 (by norm_num)
  have h1_le_N18 : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 8 : ℝ) := Real.one_le_rpow hNge1 (by norm_num)
  have hU_bd : (U : ℝ) ≤ 2 * (N : ℝ) ^ (1 / 4 : ℝ) := by
    have hUc : (U : ℝ) = ((Nat.sqrt (Nat.sqrt N) : ℕ) : ℝ) + 1 := by
      dsimp [U]; push_cast; ring
    linarith
  have hL_bd : L ≤ 17 * (N : ℝ) ^ (1 / 8 : ℝ) := by
    have h2N : (0 : ℝ) < 2 * (N : ℝ) := by positivity
    have hlog1 : Real.log ((N + M : ℕ) : ℝ) ≤ Real.log (2 * (N : ℝ)) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < N + M))
        (by exact_mod_cast (by omega : N + M ≤ 2 * N))
    have hlog2 : Real.log ((2 * (N : ℝ)) ^ (1 / 8 : ℝ)) ≤ (2 * (N : ℝ)) ^ (1 / 8 : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos h2N _)
    rw [Real.log_rpow h2N] at hlog2
    have h2pow : (2 : ℝ) ^ (1 / 8 : ℝ) ≤ 2 := by
      calc (2 : ℝ) ^ (1 / 8 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    have hmul_pow : (2 * (N : ℝ)) ^ (1 / 8 : ℝ) ≤ 2 * (N : ℝ) ^ (1 / 8 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) hNpos.le]
      exact mul_le_mul_of_nonneg_right h2pow (Real.rpow_nonneg hNpos.le _)
    dsimp [L]
    linarith
  have hL3_bd : L ^ 3 ≤ 17 ^ 3 * (N : ℝ) ^ (3 / 8 : ℝ) := by
    have h3 : L ^ 3 ≤ (17 * (N : ℝ) ^ (1 / 8 : ℝ)) ^ 3 :=
      pow_le_pow_left₀ hLpos.le hL_bd 3
    rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (1 / 8 : ℝ)) 3,
      ← Real.rpow_mul hNpos.le] at h3
    norm_num at h3 ⊢
    exact h3
  have hK'_rpow : (K' : ℝ) ≤ (N : ℝ) ^ (3 / 8 : ℝ) := by
    have hK4 : ((K' : ℝ) ^ (4 : ℝ)) ≤ (N : ℝ) := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact_mod_cast hNK4
    have hK14 : (K' : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
      calc (K' : ℝ) = ((K' : ℝ) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := by
            rw [← Real.rpow_mul (Nat.cast_nonneg _), show (4 : ℝ) * (1 / 4 : ℝ) = 1 by norm_num,
              Real.rpow_one]
        _ ≤ (N : ℝ) ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) hK4 (by norm_num)
    exact hK14.trans (Real.rpow_le_rpow_of_exponent_le hNge1 (by norm_num))
  have hUL3 : (U : ℝ) * L ^ 3 ≤ 2 * 17 ^ 3 * (N : ℝ) ^ (5 / 8 : ℝ) := by
    have hmul := mul_le_mul hU_bd hL3_bd (by positivity) (by positivity)
    have hadd : (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (3 / 8 : ℝ) = (N : ℝ) ^ (5 / 8 : ℝ) := by
      rw [← Real.rpow_add hNpos]; norm_num
    linarith
  have hK'N58 : (K' : ℝ) * (N : ℝ) ^ (5 / 8 : ℝ) ≤ (N : ℝ) := by
    calc (K' : ℝ) * (N : ℝ) ^ (5 / 8 : ℝ)
        ≤ (N : ℝ) ^ (3 / 8 : ℝ) * (N : ℝ) ^ (5 / 8 : ℝ) :=
          mul_le_mul_of_nonneg_right hK'_rpow (Real.rpow_nonneg hNpos.le _)
      _ = (N : ℝ) ^ ((3 / 8 : ℝ) + (5 / 8 : ℝ)) := (Real.rpow_add hNpos _ _).symm
      _ = (N : ℝ) := by norm_num
  have hK'pos : (0 : ℝ) < (K' : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfrac : (N : ℝ) ^ (5 / 8 : ℝ) / (N : ℝ) ≤ 1 / (K' : ℝ) := by
    rw [div_le_div_iff₀ hNpos hK'pos]
    linarith
  have hfinal : 4 * (W : ℝ) * ((U : ℝ) * L ^ 3) / (N : ℝ) < ε := by
    have h1 : 4 * (W : ℝ) * ((U : ℝ) * L ^ 3) / (N : ℝ) ≤
        8 * 17 ^ 3 * (W : ℝ) * ((N : ℝ) ^ (5 / 8 : ℝ) / (N : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hUL3 (show (0 : ℝ) ≤ 4 * (W : ℝ) by positivity)
      have hdiv := div_le_div_of_nonneg_right this hNpos.le
      linarith [show 4 * (W : ℝ) * (2 * 17 ^ 3 * (N : ℝ) ^ (5 / 8 : ℝ)) / (N : ℝ) =
        8 * 17 ^ 3 * (W : ℝ) * ((N : ℝ) ^ (5 / 8 : ℝ) / (N : ℝ)) by ring]
    have h2 : 8 * 17 ^ 3 * (W : ℝ) * ((N : ℝ) ^ (5 / 8 : ℝ) / (N : ℝ)) ≤
        8 * 17 ^ 3 * (W : ℝ) / (K' : ℝ) := by
      have := mul_le_mul_of_nonneg_left hfrac (show (0 : ℝ) ≤ 8 * 17 ^ 3 * (W : ℝ) by positivity)
      linarith [show 8 * 17 ^ 3 * (W : ℝ) * (1 / (K' : ℝ)) =
        8 * 17 ^ 3 * (W : ℝ) / (K' : ℝ) by ring]
    have h3 : 8 * 17 ^ 3 * (W : ℝ) / (K' : ℝ) < ε := by
      rw [div_lt_iff₀ hK'pos]
      have := (div_lt_iff₀ hε).mp hK'_gt
      linarith
    linarith
  exact lt_of_le_of_lt hmain_bd hfinal
