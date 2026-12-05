import OMAStatements.S_oeis_a119241

namespace OMA.Proof_oeis_a119241

open OMA.S_oeis_a119241

private lemma powerful_cube_mul_sq {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m) :
    Powerful (p ^ 3 * m ^ 2) := by
  refine ⟨?_, ?_⟩
  · exact Nat.mul_pos (pow_pos hp.pos 3) (pow_pos (by omega) 2)
  · intro r hr hdiv
    rcases hr.dvd_mul.mp hdiv with h1 | h2
    · have hrp : r ∣ p := hr.dvd_of_dvd_pow h1
      have heq : r = p := (Nat.prime_dvd_prime_iff_eq hr hp).mp hrp
      subst heq
      exact dvd_mul_of_dvd_left ⟨r, by ring⟩ _
    · have hrm : r ∣ m := hr.dvd_of_dvd_pow h2
      exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hrm 2) _

private lemma cube_mul_sq_ne_sq {p m q : ℕ} (hp : p.Prime) (hm : 0 < m) (hq : 0 < q) :
    p ^ 3 * m ^ 2 ≠ q ^ 2 := by
  intro heq
  have : Fact p.Prime := ⟨hp⟩
  have h1 : padicValNat p (p ^ 3 * m ^ 2) = padicValNat p (q ^ 2) := congrArg (padicValNat p) heq
  have hp3 : p ^ 3 ≠ 0 := pow_ne_zero 3 hp.ne_zero
  have hm2 : m ^ 2 ≠ 0 := pow_ne_zero 2 hm.ne'
  rw [padicValNat.mul hp3 hm2, padicValNat.prime_pow,
      sq, sq, padicValNat.mul hm.ne' hm.ne', padicValNat.mul hq.ne' hq.ne'] at h1
  omega

private lemma cube_mul_sq_ne_cube_mul_sq {p₁ p₂ m₁ m₂ : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hne : p₁ ≠ p₂) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    p₁ ^ 3 * m₁ ^ 2 ≠ p₂ ^ 3 * m₂ ^ 2 := by
  intro heq
  have : Fact p₁.Prime := ⟨hp₁⟩
  have h1 : padicValNat p₁ (p₁ ^ 3 * m₁ ^ 2) = padicValNat p₁ (p₂ ^ 3 * m₂ ^ 2) :=
    congrArg (padicValNat p₁) heq
  have hp1_3 : p₁ ^ 3 ≠ 0 := pow_ne_zero 3 hp₁.ne_zero
  have hp2_3 : p₂ ^ 3 ≠ 0 := pow_ne_zero 3 hp₂.ne_zero
  have hm1_2 : m₁ ^ 2 ≠ 0 := pow_ne_zero 2 hm₁.ne'
  have hm2_2 : m₂ ^ 2 ≠ 0 := pow_ne_zero 2 hm₂.ne'
  have hndvd : ¬ p₁ ∣ p₂ := fun h => hne ((Nat.prime_dvd_prime_iff_eq hp₁ hp₂).mp h)
  have hvp2 : padicValNat p₁ p₂ = 0 := padicValNat.eq_zero_of_not_dvd hndvd
  have hp2_2 : p₂ ^ 2 ≠ 0 := pow_ne_zero 2 hp₂.ne_zero
  rw [padicValNat.mul hp1_3 hm1_2, padicValNat.mul hp2_3 hm2_2,
      padicValNat.prime_pow, pow_succ p₂ 2, padicValNat.mul hp2_2 hp₂.ne_zero,
      sq p₂, padicValNat.mul hp₂.ne_zero hp₂.ne_zero, hvp2,
      sq m₁, padicValNat.mul hm₁.ne' hm₁.ne', sq m₂, padicValNat.mul hm₂.ne' hm₂.ne'] at h1
  omega

private lemma main_proof : ∀ B : ℕ, ∃ n : ℕ, 1 ≤ n ∧ B < a n := by
  classical
  intro B
  set k : ℕ := 2 * B + 1
  let p : Fin k → ℕ := fun i => Nat.nth Nat.Prime i.1
  have hp_prime : ∀ i : Fin k, (p i).Prime :=
    fun i => Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i.1
  have hp_inj : Function.Injective p := fun i j h => by
    have := Nat.nth_injective Nat.infinite_setOfPred_prime h
    exact Fin.ext this
  let c : Fin k → ℕ := fun i => (p i) ^ 3
  have hc_pos : ∀ i : Fin k, (0 : ℝ) < Real.sqrt (c i : ℝ) := fun i =>
    Real.sqrt_pos.mpr (by exact_mod_cast pow_pos (hp_prime i).pos 3)
  let Q : ℕ := (Finset.univ.sup p) ^ 2 + 2
  have hQ_pos : 0 < Q := by omega
  have hQ_gt_sqrt : ∀ i : Fin k, Real.sqrt (c i : ℝ) < (Q : ℝ) := by
    intro i
    have hle : p i ≤ Finset.univ.sup p := Finset.le_sup (f := p) (Finset.mem_univ i)
    have h1 : (c i : ℝ) < (Q : ℝ) ^ 2 := by
      have hc_le : c i ≤ (Finset.univ.sup p) ^ 3 := Nat.pow_le_pow_left hle 3
      have hsq : (Finset.univ.sup p) ^ 3 < Q ^ 2 := by
        dsimp [Q]
        nlinarith
      exact_mod_cast lt_of_le_of_lt hc_le hsq
    calc Real.sqrt (c i : ℝ) < Real.sqrt ((Q : ℝ) ^ 2) := Real.sqrt_lt_sqrt (by positivity) h1
      _ = (Q : ℝ) := Real.sqrt_sq (by positivity)
  let α : Fin k → ℝ := fun i => (1 : ℝ) / Real.sqrt (c i : ℝ)
  let box : Fin (Q ^ k + 1) → (Fin k → Fin Q) := fun t i =>
    ⟨⌊(Q : ℝ) * Int.fract ((2 * t.1 : ℝ) * α i)⌋₊, by
      have hf : Int.fract ((2 * t.1 : ℝ) * α i) < 1 := Int.fract_lt_one _
      have hlt : (Q : ℝ) * Int.fract ((2 * t.1 : ℝ) * α i) < (Q : ℝ) := by
        nlinarith [show (0 : ℝ) < (Q : ℝ) by exact_mod_cast hQ_pos]
      exact Nat.floor_lt' (by omega) |>.mpr hlt⟩
  have hcard : Fintype.card (Fin k → Fin Q) < Fintype.card (Fin (Q ^ k + 1)) := by
    simp
  obtain ⟨t₁, t₂, hne, hbox⟩ := Fintype.exists_ne_map_eq_of_card_lt box hcard
  have hlt_or : t₁.1 < t₂.1 ∨ t₂.1 < t₁.1 := Nat.lt_or_gt.mp (Fin.val_ne_of_ne hne)
  obtain ⟨u, v, huv, hbox_uv⟩ : ∃ u v : Fin (Q ^ k + 1), u.1 < v.1 ∧ box u = box v := by
    rcases hlt_or with h | h
    · exact ⟨t₁, t₂, h, hbox⟩
    · exact ⟨t₂, t₁, h, hbox.symm⟩
  set q : ℕ := 2 * (v.1 - u.1)
  have hq_ge : 2 ≤ q := by omega
  have hq_pos : 0 < q := by omega
  have hex_m : ∀ i : Fin k, ∃ m : ℕ, 1 ≤ m ∧ (q - 1) ^ 2 < c i * m ^ 2 ∧ c i * m ^ 2 < (q + 1) ^ 2 := by
    intro i
    have hbi : (box u i).1 = (box v i).1 := congrArg (fun f => (f i).1) hbox_uv
    dsimp [box] at hbi
    set fu : ℝ := Int.fract ((2 * u.1 : ℝ) * α i)
    set fv : ℝ := Int.fract ((2 * v.1 : ℝ) * α i)
    have hQposR : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ_pos
    have hfu_nn : 0 ≤ (Q : ℝ) * fu := mul_nonneg hQposR.le (Int.fract_nonneg _)
    have hfv_nn : 0 ≤ (Q : ℝ) * fv := mul_nonneg hQposR.le (Int.fract_nonneg _)
    have hdiff_lt : |fv - fu| < 1 / (Q : ℝ) := by
      have h1 : ((⌊(Q : ℝ) * fu⌋₊ : ℕ) : ℝ) ≤ (Q : ℝ) * fu := Nat.floor_le hfu_nn
      have h2 : (Q : ℝ) * fu < ((⌊(Q : ℝ) * fu⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
      have h3 : ((⌊(Q : ℝ) * fv⌋₊ : ℕ) : ℝ) ≤ (Q : ℝ) * fv := Nat.floor_le hfv_nn
      have h4 : (Q : ℝ) * fv < ((⌊(Q : ℝ) * fv⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
      rw [hbi] at h1 h2
      rw [abs_lt]
      constructor
      · have : -1 < (Q : ℝ) * (fv - fu) := by linarith
        rw [← neg_div, div_lt_iff₀ hQposR]
        linarith
      · have : (Q : ℝ) * (fv - fu) < 1 := by linarith
        rw [lt_div_iff₀ hQposR]
        linarith
    set mZ : ℤ := ⌊(2 * v.1 : ℝ) * α i⌋ - ⌊(2 * u.1 : ℝ) * α i⌋
    have hq_real : (q : ℝ) = (2 * v.1 : ℝ) - (2 * u.1 : ℝ) := by
      have hsub : ((v.1 - u.1 : ℕ) : ℝ) = (v.1 : ℝ) - (u.1 : ℝ) := Nat.cast_sub huv.le
      dsimp [q]
      push_cast [hsub]
      ring
    have hqm : (q : ℝ) * α i - (mZ : ℝ) = fv - fu := by
      dsimp [mZ, fv, fu]
      rw [Int.fract, Int.fract, hq_real]
      push_cast
      ring
    have habs : |(q : ℝ) * α i - (mZ : ℝ)| < α i := by
      rw [hqm]
      calc |fv - fu| < 1 / (Q : ℝ) := hdiff_lt
        _ < 1 / Real.sqrt (c i : ℝ) := one_div_lt_one_div_of_lt (hc_pos i) (hQ_gt_sqrt i)
        _ = α i := rfl
    have hmZ_pos : (0 : ℝ) < (mZ : ℝ) := by
      have hα_pos : 0 < α i := one_div_pos.mpr (hc_pos i)
      have hlow : (q : ℝ) * α i - (mZ : ℝ) < α i := (abs_lt.mp habs).2
      have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_ge
      nlinarith
    have hmZ_ge1 : (1 : ℤ) ≤ mZ := by
      have : (0 : ℤ) < mZ := by exact_mod_cast hmZ_pos
      omega
    have hm_cast : ((mZ.toNat : ℕ) : ℝ) = (mZ : ℝ) := by
      have : (mZ.toNat : ℤ) = mZ := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    have hsc_pos : 0 < Real.sqrt (c i : ℝ) := hc_pos i
    have hbound : |(q : ℝ) - (mZ : ℝ) * Real.sqrt (c i : ℝ)| < 1 := by
      have hmul := mul_lt_mul_of_pos_right habs hsc_pos
      have hα_mul : α i * Real.sqrt (c i : ℝ) = 1 := one_div_mul_cancel hsc_pos.ne'
      rw [← abs_of_pos hsc_pos, ← abs_mul, sub_mul, mul_assoc, hα_mul, mul_one] at hmul
      rw [abs_of_pos hsc_pos, hα_mul] at hmul
      exact hmul
    have hlow : (q : ℝ) - 1 < (mZ.toNat : ℝ) * Real.sqrt (c i : ℝ) := by
      rw [hm_cast]; linarith [(abs_lt.mp hbound).2]
    have hhigh : (mZ.toNat : ℝ) * Real.sqrt (c i : ℝ) < (q : ℝ) + 1 := by
      rw [hm_cast]; linarith [(abs_lt.mp hbound).1]
    have hsq_eq : ((mZ.toNat : ℝ) * Real.sqrt (c i : ℝ)) ^ 2 = (c i : ℝ) * (mZ.toNat : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    refine ⟨mZ.toNat, by omega, ?_, ?_⟩
    · have hq1_nn : (0 : ℝ) ≤ (q : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_ge
        linarith
      have hlt : ((q : ℝ) - 1) ^ 2 < (c i : ℝ) * (mZ.toNat : ℝ) ^ 2 := by
        rw [← hsq_eq]
        nlinarith
      have hq1 : 1 ≤ q := by omega
      have hsub : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
        rw [Nat.cast_sub hq1]; norm_num
      rw [← hsub] at hlt
      exact_mod_cast hlt
    · have hlt : (c i : ℝ) * (mZ.toNat : ℝ) ^ 2 < ((q : ℝ) + 1) ^ 2 := by
        rw [← hsq_eq]
        have hm_nn : (0 : ℝ) ≤ (mZ.toNat : ℝ) * Real.sqrt (c i : ℝ) := by positivity
        nlinarith
      exact_mod_cast hlt
  choose m hm_pos hm_low hm_high using hex_m
  let x : Fin k → ℕ := fun i => c i * (m i) ^ 2
  have hx_inj : Function.Injective x := by
    intro i j hij
    by_contra hne_ij
    exact cube_mul_sq_ne_cube_mul_sq (hp_prime i) (hp_prime j) (fun h => hne_ij (hp_inj h))
      (hm_pos i) (hm_pos j) hij
  have hx_pow : ∀ i : Fin k, Powerful (x i) := fun i => powerful_cube_mul_sq (hp_prime i) (hm_pos i)
  have hx_ne_q2 : ∀ i : Fin k, x i ≠ q ^ 2 := fun i =>
    cube_mul_sq_ne_sq (hp_prime i) (hm_pos i) hq_pos
  set S₁ : Finset ℕ := (Finset.Ioo ((q - 1) ^ 2) (q ^ 2)).filter Powerful
  set S₂ : Finset ℕ := (Finset.Ioo (q ^ 2) ((q + 1) ^ 2)).filter Powerful
  have hsub : Finset.univ.image x ⊆ S₁ ∪ S₂ := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
    rw [Finset.mem_union]
    rcases lt_or_gt_of_ne (hx_ne_q2 i) with hlt | hgt
    · left
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hm_low i, hlt⟩, hx_pow i⟩
    · right
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hgt, hm_high i⟩, hx_pow i⟩
  have hcard_img : (Finset.univ.image x).card = k := by
    rw [Finset.card_image_of_injective _ hx_inj, Finset.card_fin]
  have hsum : 2 * B + 1 ≤ S₁.card + S₂.card := by
    calc 2 * B + 1 = (Finset.univ.image x).card := hcard_img.symm
      _ ≤ (S₁ ∪ S₂).card := Finset.card_le_card hsub
      _ ≤ S₁.card + S₂.card := Finset.card_union_le S₁ S₂
  have hS1_eq : S₁.card = a (q - 1) := by
    dsimp [S₁, a]
    have : q - 1 + 1 = q := by omega
    rw [this]
  have hS2_eq : S₂.card = a q := rfl
  rw [hS1_eq, hS2_eq] at hsum
  by_cases h1 : B < a (q - 1)
  · exact ⟨q - 1, by omega, h1⟩
  · exact ⟨q, by omega, by omega⟩

end OMA.Proof_oeis_a119241

theorem OMA.solution : type_of% @OMA.S_oeis_a119241.main :=
  OMA.Proof_oeis_a119241.main_proof
