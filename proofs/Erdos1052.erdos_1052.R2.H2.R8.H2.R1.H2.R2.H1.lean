import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R8_H2_R1_H2_R2

-- Step Erdos1052.erdos_1052.R2.H2.R8.H2.R1.H2.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R8.H2.R1.H2.R2
-- Credit: @josusanmartin
-- The primes 547 and 9661 of 1 + 3^7 and 1 + 139^2 force 137, 4831, 23, 151, 19 and 5 into S, whose 1 + p contribute 18 factors of 2, so a is at least 20, and then at most five further primes, each at least 7 and not 19 or 23, cannot lift the abundancy product to 2 b / u.

lemma oma_w31_Ebound (E : Finset ℕ) (hE : ∀ p ∈ E, p.Prime ∧ 7 ≤ p ∧ p ≠ 19 ∧ p ≠ 23) (hc : E.card ≤ 5) :
    ∏ p ∈ E, (1 + 1 / (p : ℚ)) ≤ (8 / 7) * (12 / 11) * (14 / 13) * (18 / 17) * (30 / 29) := by
  classical
  set s : Finset ℕ := {7, 11, 13, 17} with hs
  set f : ℕ → ℚ := fun p => 1 + 1 / (p : ℚ) with hf
  have hfpos : ∀ p, 0 < f p := fun p => by simp only [hf]; positivity
  have hsplit := Finset.prod_filter_mul_prod_filter_not E (fun p => p ∈ s) f
  have hbig : ∀ p ∈ E.filter (fun p => p ∉ s), f p ≤ 30 / 29 := by
    intro p hp
    obtain ⟨hpE, hps⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpr, h7, h19, h23⟩ := hE p hpE
    have h29 : 29 ≤ p := by
      by_contra hlt
      push_neg at hlt
      simp only [hs, Finset.mem_insert, Finset.mem_singleton] at hps
      interval_cases p <;> first | omega | (norm_num at hpr) | (simp at hps)
    simp only [hf]
    have : (29 : ℚ) ≤ p := by exact_mod_cast h29
    have : 1 / (p : ℚ) ≤ 1 / 29 := one_div_le_one_div_of_le (by norm_num) this
    linarith
  have hsmall : ∀ p ∈ s, 30 / 29 ≤ f p := by
    intro p hp
    simp only [hs, Finset.mem_insert, Finset.mem_singleton] at hp
    simp only [hf]
    rcases hp with rfl | rfl | rfl | rfl <;> norm_num
  have hA : ∏ p ∈ E.filter (fun p => p ∉ s), f p ≤ (30 / 29 : ℚ) ^ (E.filter (fun p => p ∉ s)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun p _ => (hfpos p).le) hbig
  set E1 := E.filter (fun p => p ∈ s) with hE1
  have hE1s : E1 ⊆ s := fun p hp => (Finset.mem_filter.mp hp).2
  have hB : (∏ p ∈ E1, f p) * (30 / 29 : ℚ) ^ (s \ E1).card ≤ ∏ p ∈ s, f p := by
    rw [← Finset.prod_sdiff hE1s, mul_comm (∏ x ∈ s \ E1, f x)]
    apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg (fun p _ => (hfpos p).le))
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun p _ => by positivity)
      (fun p hp => hsmall p (Finset.mem_sdiff.mp hp).1)
  have hcard1 : E1.card + (E.filter (fun p => p ∉ s)).card = E.card :=
    Finset.card_filter_add_card_filter_not _
  have hcard2 : (s \ E1).card + E1.card = 4 := by
    rw [Finset.card_sdiff_add_card_eq_card hE1s]
    simp [hs]
  have hexp : (E.filter (fun p => p ∉ s)).card ≤ (s \ E1).card + 1 := by omega
  have hsval : ∏ p ∈ s, f p = (8 / 7) * (12 / 11) * (14 / 13) * (18 / 17) := by
    simp only [hs, hf]
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_singleton]
    norm_num
  have hq : (1 : ℚ) ≤ 30 / 29 := by norm_num
  have hP1 : 0 ≤ ∏ p ∈ E1, f p := Finset.prod_nonneg (fun p _ => (hfpos p).le)
  have hk : (0 : ℚ) < (30 / 29 : ℚ) ^ (s \ E1).card := by positivity
  have hpow : (30 / 29 : ℚ) ^ (E.filter (fun p => p ∉ s)).card ≤ (30 / 29 : ℚ) ^ ((s \ E1).card + 1) :=
    pow_le_pow_right₀ hq hexp
  rw [← hsplit]
  have : ((∏ p ∈ E1, f p) * ∏ p ∈ E.filter (fun p => p ∉ s), f p) * (30 / 29 : ℚ) ^ (s \ E1).card ≤
      ((8 / 7) * (12 / 11) * (14 / 13) * (18 / 17) * (30 / 29)) * (30 / 29 : ℚ) ^ (s \ E1).card := by
    calc ((∏ p ∈ E1, f p) * ∏ p ∈ E.filter (fun p => p ∉ s), f p) * (30 / 29 : ℚ) ^ (s \ E1).card
        = ((∏ p ∈ E1, f p) * (30 / 29 : ℚ) ^ (s \ E1).card) * ∏ p ∈ E.filter (fun p => p ∉ s), f p := by ring
      _ ≤ (∏ p ∈ s, f p) * (30 / 29 : ℚ) ^ ((s \ E1).card + 1) := by
          apply mul_le_mul hB (hA.trans hpow) (Finset.prod_nonneg (fun p _ => (hfpos p).le))
          rw [hsval]; norm_num
      _ = _ := by rw [hsval, pow_succ]; ring
  exact le_of_mul_le_mul_right this hk

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R8_H2_R1_H2_R2.H1 := by
  intro a S b u ha hcase hS hEq
  have p139 : Nat.Prime 139 := by norm_num
  have hb0 : b = 2 ^ a * (3 ^ 7 * 139 ^ 2) := rfl
  have hpf : b.primeFactors = {2, 3, 139} := by
    rw [hb0, Nat.primeFactors_mul (by positivity) (by positivity),
      Nat.primeFactors_mul (by positivity) (by positivity),
      Nat.primeFactors_prime_pow (by omega) Nat.prime_two,
      Nat.primeFactors_prime_pow (by omega) Nat.prime_three,
      Nat.primeFactors_prime_pow (by omega) p139]
    rfl
  have hfac : b.factorization = (Finsupp.single 2 a) + (Finsupp.single 3 7 + Finsupp.single 139 2) := by
    rw [hb0, Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by positivity) (by positivity),
      Nat.Prime.factorization_pow Nat.prime_two, Nat.Prime.factorization_pow Nat.prime_three,
      Nat.Prime.factorization_pow p139]
  have hu : u = (1 + 2 ^ a) * 2188 * 19322 := by
    show ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q) = _
    rw [hpf, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton, hfac]
    simp [Finsupp.single_apply]
    ring
  rw [hu] at hEq
  -- primes dividing 2 b
  have h2b : ∀ l : ℕ, l.Prime → l ∣ 2 * b → l = 2 ∨ l = 3 ∨ l = 139 := by
    intro l hl hd
    rw [hb0] at hd
    rcases (Nat.Prime.dvd_mul hl).mp hd with h | h
    · left; exact (Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp h
    rcases (Nat.Prime.dvd_mul hl).mp h with h | h
    · left; exact (Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp (hl.dvd_of_dvd_pow h)
    rcases (Nat.Prime.dvd_mul hl).mp h with h | h
    · right; left; exact (Nat.prime_dvd_prime_iff_eq hl Nat.prime_three).mp (hl.dvd_of_dvd_pow h)
    · right; right; exact (Nat.prime_dvd_prime_iff_eq hl p139).mp (hl.dvd_of_dvd_pow h)
  have hmem : ∀ l : ℕ, l.Prime → l ≠ 2 → l ≠ 3 → l ≠ 139 →
      l ∣ (1 + 2 ^ a) * 2188 * 19322 * ∏ p ∈ S, (1 + p) → l ∈ S := by
    intro l hl h2 h3 h139 hd
    rw [hEq] at hd
    rcases (Nat.Prime.dvd_mul hl).mp hd with h | h
    · rcases h2b l hl h with e | e | e
      · exact absurd e h2
      · exact absurd e h3
      · exact absurd e h139
    · obtain ⟨p, hp, hlp⟩ := (Prime.dvd_finsetProd_iff hl.prime _).mp h
      have := (Nat.prime_dvd_prime_iff_eq hl (hS p hp).1).mp hlp
      rw [this]; exact hp
  have hstep : ∀ l p : ℕ, l.Prime → l ≠ 2 → l ≠ 3 → l ≠ 139 → p ∈ S → l ∣ 1 + p → l ∈ S := by
    intro l p hl h2 h3 h139 hp hd
    apply hmem l hl h2 h3 h139
    exact Dvd.dvd.mul_left (hd.trans (Finset.dvd_prod_of_mem _ hp)) _
  have m547 : 547 ∈ S := hmem 547 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (by norm_num) _) _) _)
  have m9661 : 9661 ∈ S := hmem 9661 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (Dvd.dvd.mul_right (Dvd.dvd.mul_left (by norm_num) _) _)
  have m137 : 137 ∈ S := hstep 137 547 (by norm_num) (by norm_num) (by norm_num) (by norm_num) m547 (by norm_num)
  have m4831 : 4831 ∈ S := hstep 4831 9661 (by norm_num) (by norm_num) (by norm_num) (by norm_num) m9661 (by norm_num)
  have m23 : 23 ∈ S := hstep 23 137 (by norm_num) (by norm_num) (by norm_num) (by norm_num) m137 (by norm_num)
  have m151 : 151 ∈ S := hstep 151 4831 (by norm_num) (by norm_num) (by norm_num) (by norm_num) m4831 (by norm_num)
  have m19 : 19 ∈ S := hstep 19 151 (by norm_num) (by norm_num) (by norm_num) (by norm_num) m151 (by norm_num)
  have m5 : 5 ∈ S := hstep 5 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) m19 (by norm_num)
  set F : Finset ℕ := {547, 9661, 137, 4831, 23, 151, 19, 5} with hF
  have hFS : F ⊆ S := by
    intro x hx
    simp only [hF, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hprodF1 : ∏ p ∈ F, (1 + p) = 548 * 9662 * 138 * 4832 * 24 * 152 * 20 * 6 := by
    simp only [hF]; rfl
  have hprodF2 : ∏ p ∈ F, p = 547 * 9661 * 137 * 4831 * 23 * 151 * 19 * 5 := by
    simp only [hF]; rfl
  have hsplit1 : (∏ x ∈ S \ F, (1 + x)) * ∏ x ∈ F, (1 + x) = ∏ x ∈ S, (1 + x) := Finset.prod_sdiff hFS
  have hodd : ∀ p ∈ S, p ≠ 2 := by
    intro p hp h
    apply (hS p hp).2
    rw [h, hb0]
    exact Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) _
  have ha20 : 20 ≤ a := by
    have hcop : Nat.Coprime (2 ^ 21) (3 ^ 7 * 139 ^ 2 * ∏ p ∈ S, p) := by
      apply Nat.Coprime.pow_left
      apply Nat.Coprime.mul_right (by norm_num)
      apply Nat.Coprime.prod_right
      intro p hp
      exact (Nat.coprime_primes Nat.prime_two (hS p hp).1).mpr (hodd p hp).symm
    have hdvd : 2 ^ 21 ∣ (1 + 2 ^ a) * 2188 * 19322 * ∏ p ∈ S, (1 + p) := by
      rw [← hsplit1, hprodF1]
      have : 2 ^ 21 ∣ 2188 * 19322 * (548 * 9662 * 138 * 4832 * 24 * 152 * 20 * 6) := by norm_num
      have h2 : (1 + 2 ^ a) * 2188 * 19322 * ((∏ x ∈ S \ F, (1 + x)) *
          (548 * 9662 * 138 * 4832 * 24 * 152 * 20 * 6)) =
          (2188 * 19322 * (548 * 9662 * 138 * 4832 * 24 * 152 * 20 * 6)) *
          ((1 + 2 ^ a) * ∏ x ∈ S \ F, (1 + x)) := by ring
      rw [h2]
      exact Dvd.dvd.mul_right this _
    rw [hEq, show 2 * b * ∏ p ∈ S, p = 2 ^ (a + 1) * (3 ^ 7 * 139 ^ 2 * ∏ p ∈ S, p) by
      rw [hb0]; ring] at hdvd
    have := (Nat.pow_dvd_pow_iff_le_right (by norm_num : 1 < 2)).mp (hcop.dvd_of_dvd_mul_right hdvd)
    omega
  rcases hcase with hlt | hcard
  · omega
  · -- abundancy
    have hE : ∀ p ∈ S \ F, p.Prime ∧ 7 ≤ p ∧ p ≠ 19 ∧ p ≠ 23 := by
      intro p hp
      obtain ⟨hpS, hpF⟩ := Finset.mem_sdiff.mp hp
      have hpr := (hS p hpS).1
      have h2 := hodd p hpS
      have h3 : p ≠ 3 := by
        intro h; apply (hS p hpS).2; rw [h, hb0]
        exact Dvd.dvd.mul_left (Dvd.dvd.mul_right (dvd_pow_self 3 (by norm_num)) _) _
      have h5 : p ≠ 5 := fun h => hpF (by rw [h, hF]; simp)
      have h19 : p ≠ 19 := fun h => hpF (by rw [h, hF]; simp)
      have h23 : p ≠ 23 := fun h => hpF (by rw [h, hF]; simp)
      refine ⟨hpr, ?_, h19, h23⟩
      by_contra hlt
      push_neg at hlt
      interval_cases p <;> first | omega | (norm_num at hpr)
    have hEc : (S \ F).card ≤ 5 := by
      rw [Finset.card_sdiff_of_subset hFS]
      have : F.card = 8 := by rw [hF]; rfl
      omega
    have hbound := oma_w31_Ebound (S \ F) hE hEc
    -- rational form of the equation
    have hq : ((1 + 2 ^ a) * 2188 * 19322 : ℚ) * ∏ p ∈ S, (1 + (p : ℚ)) =
        (2 * 2 ^ a * (3 ^ 7 * 139 ^ 2) : ℚ) * ∏ p ∈ S, (p : ℚ) := by
      have := congrArg (fun n : ℕ => (n : ℚ)) hEq
      simp only [hb0] at this
      push_cast at this
      linarith
    have hS1 : ∏ p ∈ S, (1 + (p : ℚ)) = (∏ p ∈ S, (p : ℚ)) * ∏ p ∈ S, (1 + 1 / (p : ℚ)) := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro p hp
      have : (p : ℚ) ≠ 0 := by exact_mod_cast (hS p hp).1.ne_zero
      field_simp
      ring
    have hF1 : ∏ p ∈ S, (1 + 1 / (p : ℚ)) = (∏ p ∈ S \ F, (1 + 1 / (p : ℚ))) * ∏ p ∈ F, (1 + 1 / (p : ℚ)) :=
      (Finset.prod_sdiff hFS).symm
    have hFv : ∏ p ∈ F, (1 + 1 / (p : ℚ)) = (548 * 9662 * 138 * 4832 * 24 * 152 * 20 * 6) /
        (547 * 9661 * 137 * 4831 * 23 * 151 * 19 * 5) := by
      simp only [hF]
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_singleton]
      norm_num
    have hPpos : (0 : ℚ) < ∏ p ∈ S, (p : ℚ) :=
      Finset.prod_pos (fun p hp => by exact_mod_cast (hS p hp).1.pos)
    rw [hS1, hF1, hFv] at hq
    set Y := ∏ p ∈ S \ F, (1 + 1 / (p : ℚ))
    set Pp := ∏ p ∈ S, (p : ℚ)
    set t : ℚ := 2 ^ a with ht
    have ht20 : (2 : ℚ) ^ 20 ≤ t := pow_le_pow_right₀ (by norm_num) (by omega)
    have hY0 : 0 ≤ Y := Finset.prod_nonneg (fun p _ => by positivity)
    -- divide by Pp
    have hq2 : ((1 + t) * 2188 * 19322 : ℚ) * (Y * ((548 * 9662 * 138 * 4832 * 24 * 152 * 20 * 6) /
        (547 * 9661 * 137 * 4831 * 23 * 151 * 19 * 5))) = (2 * t * (3 ^ 7 * 139 ^ 2) : ℚ) := by
      have := hq
      have e : ((1 + t) * 2188 * 19322 : ℚ) * (Pp * (Y * ((548 * 9662 * 138 * 4832 * 24 * 152 * 20 * 6) /
          (547 * 9661 * 137 * 4831 * 23 * 151 * 19 * 5)))) = Pp * (((1 + t) * 2188 * 19322 : ℚ) *
          (Y * ((548 * 9662 * 138 * 4832 * 24 * 152 * 20 * 6) / (547 * 9661 * 137 * 4831 * 23 * 151 * 19 * 5)))) := by ring
      rw [e, mul_comm (2 * t * (3 ^ 7 * 139 ^ 2) : ℚ) Pp] at this
      exact mul_left_cancel₀ hPpos.ne' this
    have ht0 : (0 : ℚ) ≤ 1 + t := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hbound ht0]
