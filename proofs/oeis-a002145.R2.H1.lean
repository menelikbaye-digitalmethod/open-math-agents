import OMAReductions.R_oeis_a002145_R2

-- Credit: @RiverMint78

private def M4 (u : ℕ) : ℕ := if u % 4 = 1 ∨ u % 4 = 2 then 1 else 0

private def P1 (n : ℕ) : ℕ := ((Finset.Icc 1 n).filter (fun k => k % 4 = 1)).prod id
private def P3 (n : ℕ) : ℕ := ((Finset.Icc 1 n).filter (fun k => k % 4 = 3)).prod id

private lemma P1_pos (n : ℕ) : 0 < P1 n := by
  unfold P1
  apply Finset.prod_pos
  intro k hk
  simp only [Finset.mem_filter, Finset.mem_Icc] at hk
  exact hk.1.1

private lemma P3_pos (n : ℕ) : 0 < P3 n := by
  unfold P3
  apply Finset.prod_pos
  intro k hk
  simp only [Finset.mem_filter, Finset.mem_Icc] at hk
  exact hk.1.1

private lemma P1_succ (n : ℕ) :
    P1 (n + 1) = if (n + 1) % 4 = 1 then P1 n * (n + 1) else P1 n := by
  unfold P1
  have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.prod_insert]
    · simp [mul_comm]
    · simp only [Finset.mem_filter, Finset.mem_Icc]; omega
  · rfl

private lemma P3_succ (n : ℕ) :
    P3 (n + 1) = if (n + 1) % 4 = 3 then P3 n * (n + 1) else P3 n := by
  unfold P3
  have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.prod_insert]
    · simp [mul_comm]
    · simp only [Finset.mem_filter, Finset.mem_Icc]; omega
  · rfl

private lemma P3_P1_rel (n : ℕ) (hn : 1 ≤ n) :
    ((n % 4 = 1 ∨ n % 4 = 2) → P3 n ≤ P1 n) ∧
    ((n % 4 = 3 ∨ n % 4 = 0) → P3 n ≤ n * P1 n) := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; decide
    · have hk1 : 1 ≤ k := by omega
      obtain ⟨ih12, ih30⟩ := ih hk1
      rw [P1_succ, P3_succ]
      refine ⟨?_, ?_⟩
      · intro hmod
        rcases hmod with h1 | h2
        · have hk0 : k % 4 = 0 := by omega
          have hnot3 : ¬ (k + 1) % 4 = 3 := by omega
          rw [if_pos h1, if_neg hnot3]
          have := ih30 (Or.inr hk0)
          nlinarith [P1_pos k]
        · have hk1' : k % 4 = 1 := by omega
          have hnot1 : ¬ (k + 1) % 4 = 1 := by omega
          have hnot3 : ¬ (k + 1) % 4 = 3 := by omega
          rw [if_neg hnot1, if_neg hnot3]
          exact ih12 (Or.inl hk1')
      · intro hmod
        rcases hmod with h3 | h0
        · have hk2 : k % 4 = 2 := by omega
          have hnot1 : ¬ (k + 1) % 4 = 1 := by omega
          rw [if_neg hnot1, if_pos h3]
          have := ih12 (Or.inr hk2)
          nlinarith
        · have hk3 : k % 4 = 3 := by omega
          have hnot1 : ¬ (k + 1) % 4 = 1 := by omega
          have hnot3 : ¬ (k + 1) % 4 = 3 := by omega
          rw [if_neg hnot1, if_neg hnot3]
          have := ih30 (Or.inl hk3)
          nlinarith [P1_pos k]

private lemma P3_le_mul_P1 (n : ℕ) (hn : 1 ≤ n) : P3 n ≤ n * P1 n := by
  obtain ⟨h12, h30⟩ := P3_P1_rel n hn
  by_cases h : n % 4 = 1 ∨ n % 4 = 2
  · have := h12 h; nlinarith [P1_pos n]
  · exact h30 (by omega)

private def numW (m : ℕ) : ℕ := (6 * m).factorial * m.factorial
private def denW (m : ℕ) : ℕ := (3 * m).factorial * (2 * m).factorial ^ 2

private lemma numW_pos (m : ℕ) : 0 < numW m :=
  Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)

private lemma denW_pos (m : ℕ) : 0 < denW m :=
  Nat.mul_pos (Nat.factorial_pos _) (pow_pos (Nat.factorial_pos _) 2)

private lemma denW_bound (m : ℕ) (hm : 2 ≤ m) :
    2 ^ (6 * m) * denW m ≤ 2 * numW m := by
  obtain ⟨d, rfl⟩ : ∃ d, m = d + 2 := ⟨m - 2, by omega⟩
  induction d with
  | zero => decide
  | succ d ih =>
    have hm2 : 2 ≤ d + 2 := by omega
    have ih' := ih hm2
    unfold denW numW at ih' ⊢
    set k := d + 2
    have h6 : (6 * (k + 1)).factorial =
        (6 * k + 6) * (6 * k + 5) * (6 * k + 4) * (6 * k + 3) * (6 * k + 2) * (6 * k + 1) * (6 * k).factorial := by
      change (6 * k + 6).factorial = _
      simp only [Nat.factorial_succ]; ring
    have h3 : (3 * (k + 1)).factorial = (3 * k + 3) * (3 * k + 2) * (3 * k + 1) * (3 * k).factorial := by
      change (3 * k + 3).factorial = _
      simp only [Nat.factorial_succ]; ring
    have h2 : (2 * (k + 1)).factorial = (2 * k + 2) * (2 * k + 1) * (2 * k).factorial := by
      change (2 * k + 2).factorial = _
      simp only [Nat.factorial_succ]; ring
    have h1 : (k + 1).factorial = (k + 1) * k.factorial := Nat.factorial_succ k
    have hp : 2 ^ (6 * (k + 1)) = 64 * 2 ^ (6 * k) := by
      change 2 ^ (6 * k + 6) = _
      rw [pow_add]; ring
    rw [h6, h3, h2, h1, hp]
    have hstep : 64 * ((3 * k + 3) * (3 * k + 2) * (3 * k + 1) * ((2 * k + 2) * (2 * k + 1)) ^ 2) ≤
        (6 * k + 6) * (6 * k + 5) * (6 * k + 4) * (6 * k + 3) * (6 * k + 2) * (6 * k + 1) * (k + 1) := by
      dsimp [k]; ring_nf; omega
    calc 64 * 2 ^ (6 * k) * ((3 * k + 3) * (3 * k + 2) * (3 * k + 1) * (3 * k).factorial *
          ((2 * k + 2) * (2 * k + 1) * (2 * k).factorial) ^ 2)
      _ = (64 * ((3 * k + 3) * (3 * k + 2) * (3 * k + 1) * ((2 * k + 2) * (2 * k + 1)) ^ 2)) *
          (2 ^ (6 * k) * ((3 * k).factorial * (2 * k).factorial ^ 2)) := by ring
      _ ≤ ((6 * k + 6) * (6 * k + 5) * (6 * k + 4) * (6 * k + 3) * (6 * k + 2) * (6 * k + 1) * (k + 1)) *
          (2 * ((6 * k).factorial * k.factorial)) := Nat.mul_le_mul hstep ih'
      _ = 2 * ((6 * k + 6) * (6 * k + 5) * (6 * k + 4) * (6 * k + 3) * (6 * k + 2) * (6 * k + 1) *
          (6 * k).factorial * ((k + 1) * k.factorial)) := by ring

private lemma card_mod4_one (u : ℕ) :
    ((Finset.Icc 1 u).filter (fun m => m % 4 = 1)).card = (u + 3) / 4 := by
  induction u with
  | zero => rfl
  | succ u ih =>
    have hIcc : Finset.Icc 1 (u + 1) = insert (u + 1) (Finset.Icc 1 u) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem]
      · rw [ih]; omega
      · simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    · rw [ih]; omega

private lemma card_mod4_three (u : ℕ) :
    ((Finset.Icc 1 u).filter (fun m => m % 4 = 3)).card = (u + 1) / 4 := by
  induction u with
  | zero => rfl
  | succ u ih =>
    have hIcc : Finset.Icc 1 (u + 1) = insert (u + 1) (Finset.Icc 1 u) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem]
      · rw [ih]; omega
      · simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    · rw [ih]; omega

private lemma card_dvd_mod4 (L d r : ℕ) (hd : 0 < d) :
    ((Finset.Icc 1 L).filter (fun k => k % 4 = r ∧ d ∣ k)).card =
      ((Finset.Icc 1 (L / d)).filter (fun m => (m * d) % 4 = r)).card := by
  symm
  refine Finset.card_bij (fun m _ => m * d) ?_ ?_ ?_
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
    refine ⟨⟨Nat.mul_pos hm.1.1 hd, ?_⟩, hm.2, dvd_mul_left d m⟩
    exact (Nat.le_div_iff_mul_le hd).mp hm.1.2
  · intro m1 _ m2 _ h
    exact Nat.eq_of_mul_eq_mul_right hd h
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_Icc] at hk
    obtain ⟨⟨hk1, hkL⟩, hkr, ⟨m, rfl⟩⟩ := hk
    refine ⟨m, ?_, by ring⟩
    simp only [Finset.mem_filter, Finset.mem_Icc]
    have hm1 : 1 ≤ m := by
      by_contra hm0
      have : m = 0 := by omega
      subst this; omega
    have hmL : m ≤ L / d := (Nat.le_div_iff_mul_le hd).mpr (by linarith)
    exact ⟨⟨hm1, hmL⟩, by simpa [mul_comm] using hkr⟩

private lemma factorization_eq_card_Ico {p b k : ℕ} (hp : p.Prime) (hk0 : 0 < k) (hkb : k < p ^ b) :
    k.factorization p = ((Finset.Ico 1 b).filter (fun j => p ^ j ∣ k)).card := by
  set v := k.factorization p
  have hv_dvd : p ^ v ∣ k := Nat.ordProj_dvd k p
  have hv_le : p ^ v ≤ k := Nat.le_of_dvd hk0 hv_dvd
  have hv_lt : v < b := (Nat.pow_lt_pow_iff_right hp.one_lt).mp (lt_of_le_of_lt hv_le hkb)
  have hset : (Finset.Ico 1 b).filter (fun j => p ^ j ∣ k) = Finset.Ico 1 (v + 1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Ico]
    rw [hp.pow_dvd_iff_le_factorization hk0.ne']
    omega
  rw [hset, Nat.card_Ico]
  omega

private lemma prod_filter_factorization {S : Finset ℕ} {p b : ℕ} (hp : p.Prime)
    (hS : ∀ k ∈ S, 0 < k ∧ k < p ^ b) :
    (S.prod id).factorization p =
      ∑ j ∈ Finset.Ico 1 b, (S.filter (fun k => p ^ j ∣ k)).card := by
  have hne : ∀ k ∈ S, id k ≠ 0 := fun k hk => (hS k hk).1.ne'
  rw [Nat.factorization_prod hne, Finsupp.finsetSum_apply]
  simp only [id_eq]
  have h1 : ∑ k ∈ S, k.factorization p =
      ∑ k ∈ S, ∑ j ∈ Finset.Ico 1 b, (if p ^ j ∣ k then 1 else 0) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [factorization_eq_card_Ico hp (hS k hk).1 (hS k hk).2, Finset.card_filter]
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.card_filter]

private lemma mod4_mul_swap (d u : ℕ) :
    (d % 4 = 1 →
      ((Finset.Icc 1 u).filter (fun m => (m * d) % 4 = 1)).card =
        ((Finset.Icc 1 u).filter (fun m => (m * d) % 4 = 3)).card + M4 u) ∧
    (d % 4 = 3 →
      ((Finset.Icc 1 u).filter (fun m => (m * d) % 4 = 3)).card =
        ((Finset.Icc 1 u).filter (fun m => (m * d) % 4 = 1)).card + M4 u) := by
  refine ⟨fun hd1 => ?_, fun hd3 => ?_⟩
  · have h1 : (Finset.Icc 1 u).filter (fun m => (m * d) % 4 = 1) =
        (Finset.Icc 1 u).filter (fun m => m % 4 = 1) := by
      refine Finset.filter_congr fun m _ => ?_
      rw [Nat.mul_mod, hd1]; omega
    have h3 : (Finset.Icc 1 u).filter (fun m => (m * d) % 4 = 3) =
        (Finset.Icc 1 u).filter (fun m => m % 4 = 3) := by
      refine Finset.filter_congr fun m _ => ?_
      rw [Nat.mul_mod, hd1]; omega
    rw [h1, h3, card_mod4_one, card_mod4_three]; unfold M4; split_ifs <;> omega
  · have h1 : (Finset.Icc 1 u).filter (fun m => (m * d) % 4 = 1) =
        (Finset.Icc 1 u).filter (fun m => m % 4 = 3) := by
      refine Finset.filter_congr fun m _ => ?_
      rw [Nat.mul_mod, hd3]
      have : m % 4 < 4 := Nat.mod_lt m (by decide)
      omega
    have h3 : (Finset.Icc 1 u).filter (fun m => (m * d) % 4 = 3) =
        (Finset.Icc 1 u).filter (fun m => m % 4 = 1) := by
      refine Finset.filter_congr fun m _ => ?_
      rw [Nat.mul_mod, hd3]
      have : m % 4 < 4 := Nat.mod_lt m (by decide)
      omega
    rw [h1, h3, card_mod4_one, card_mod4_three]; unfold M4; split_ifs <;> omega

private lemma factorial_ratio_layer (m p b : ℕ) (hp : p.Prime) (hb : Nat.log p (6 * m) < b) :
    (numW m).factorization p +
      ∑ j ∈ Finset.Ico 1 b, ((6 * m / p ^ j) / 2 + 2 * ((6 * m / p ^ j) / 3)) =
    (denW m).factorization p +
      ∑ j ∈ Finset.Ico 1 b, ((6 * m / p ^ j) + (6 * m / p ^ j) / 6) := by
  have : Fact p.Prime := ⟨hp⟩
  have hb1 : Nat.log p m < b := lt_of_le_of_lt (Nat.log_mono_right (by omega)) hb
  have hb2 : Nat.log p (2 * m) < b := lt_of_le_of_lt (Nat.log_mono_right (by omega)) hb
  have hb3 : Nat.log p (3 * m) < b := lt_of_le_of_lt (Nat.log_mono_right (by omega)) hb
  unfold numW denW
  rw [Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _),
      Nat.factorization_mul (Nat.factorial_ne_zero _) (pow_ne_zero 2 (Nat.factorial_ne_zero _)),
      Nat.factorization_pow]
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Nat.factorization_def _ hp]
  rw [padicValNat_factorial hb, padicValNat_factorial hb1, padicValNat_factorial hb2,
      padicValNat_factorial hb3]
  have hsum1 : ∑ i ∈ Finset.Ico 1 b, m / p ^ i = ∑ i ∈ Finset.Ico 1 b, (6 * m / p ^ i) / 6 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Nat.div_div_eq_div_mul, mul_comm (p ^ i) 6]
    exact (Nat.mul_div_mul_left m (p ^ i) (by decide : 0 < 6)).symm
  have hsum2 : ∑ i ∈ Finset.Ico 1 b, 2 * m / p ^ i = ∑ i ∈ Finset.Ico 1 b, (6 * m / p ^ i) / 3 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Nat.div_div_eq_div_mul, mul_comm (p ^ i) 3]
    have h6 : 6 * m = 3 * (2 * m) := by ring
    rw [h6, Nat.mul_div_mul_left (2 * m) (p ^ i) (by decide : 0 < 3)]
  have hsum3 : ∑ i ∈ Finset.Ico 1 b, 3 * m / p ^ i = ∑ i ∈ Finset.Ico 1 b, (6 * m / p ^ i) / 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Nat.div_div_eq_div_mul, mul_comm (p ^ i) 2]
    have h6 : 6 * m = 2 * (3 * m) := by ring
    rw [h6, Nat.mul_div_mul_left (3 * m) (p ^ i) (by decide : 0 < 2)]
  rw [hsum1, hsum2, hsum3, Finset.mul_sum]
  have hmul2 : ∑ i ∈ Finset.Ico 1 b, 2 * ((6 * m / p ^ i) / 3) =
      2 * ∑ i ∈ Finset.Ico 1 b, (6 * m / p ^ i) / 3 := (Finset.mul_sum _ _ _).symm
  simp only [Finset.sum_add_distrib, hmul2]
  ring

private lemma pow_mod4_3 (p j : ℕ) (hp3 : p % 4 = 3) :
    (p ^ j) % 4 = if j % 2 = 0 then 1 else 3 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ, Nat.mul_mod, ih, hp3]
    split_ifs <;> omega

private lemma pow_mod4_1 (p j : ℕ) (hp1 : p % 4 = 1) : (p ^ j) % 4 = 1 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pow_succ, Nat.mul_mod, ih, hp1]

private def Bsqrt (L : ℕ) : ℕ :=
  ((Finset.Icc 3 (Nat.sqrt L)).filter (fun p => p.Prime ∧ p % 4 = 3)).prod
    (fun p => p ^ (2 * Nat.log p L))

private def Bgood (L : ℕ) : ℕ :=
  ((Finset.range (L + 1)).filter (fun q => q.Prime ∧ q % 4 = 1)).prod
    (fun q => q ^ (2 * Nat.log q L))

private def Btot (L : ℕ) : ℕ :=
  2 ^ Nat.log 2 L * primorial (L / 7) * Bsqrt L * Bgood L

private lemma Bsqrt_pos (L : ℕ) : 0 < Bsqrt L :=
  Finset.prod_pos fun _ hp => pow_pos (Finset.mem_filter.mp hp).2.1.pos _

private lemma Bgood_pos (L : ℕ) : 0 < Bgood L :=
  Finset.prod_pos fun _ hq => pow_pos (Finset.mem_filter.mp hq).2.1.pos _

private lemma Btot_pos (L : ℕ) : 0 < Btot L :=
  Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos (by decide) _) (primorial_pos _)) (Bsqrt_pos L))
    (Bgood_pos L)

private lemma main_dvd (m : ℕ) (_hm : 68 ≤ m) :
    numW m * P1 (6 * m) ∣ denW m * P3 (6 * m) * Btot (6 * m) := by
  set L := 6 * m
  have hA0 : numW m * P1 L ≠ 0 := (Nat.mul_pos (numW_pos m) (P1_pos L)).ne'
  have hB0 : denW m * P3 L ≠ 0 := (Nat.mul_pos (denW_pos m) (P3_pos L)).ne'
  have hT0 : Btot L ≠ 0 := (Btot_pos L).ne'
  have hR0 : denW m * P3 L * Btot L ≠ 0 := Nat.mul_ne_zero hB0 hT0
  rw [← Nat.factorization_le_iff_dvd hA0 hR0]
  intro p
  by_cases hp : p.Prime
  · set b := Nat.log p L + 1
    have hb_log : Nat.log p L < b := by omega
    have hb_pow : L < p ^ b := Nat.lt_pow_succ_log_self hp.one_lt L
    have hfact := factorial_ratio_layer m p b hp hb_log
    change (numW m).factorization p +
        ∑ j ∈ Finset.Ico 1 b, ((L / p ^ j) / 2 + 2 * ((L / p ^ j) / 3)) =
      (denW m).factorization p +
        ∑ j ∈ Finset.Ico 1 b, (L / p ^ j + (L / p ^ j) / 6) at hfact
    rw [Nat.factorization_mul (numW_pos m).ne' (P1_pos L).ne',
        Nat.factorization_mul hB0 hT0,
        Nat.factorization_mul (denW_pos m).ne' (P3_pos L).ne']
    simp only [Finsupp.add_apply]
    by_cases hp2 : p = 2
    · subst hp2
      have hP1_even : (P1 L).factorization 2 = 0 := by
        unfold P1
        have hne2 : ∀ k ∈ (Finset.Icc 1 L).filter (fun k => k % 4 = 1), id k ≠ 0 := by
          intro k hk; simp only [Finset.mem_filter, Finset.mem_Icc] at hk; dsimp; omega
        rw [Nat.factorization_prod hne2, Finsupp.finsetSum_apply]
        refine Finset.sum_eq_zero fun k hk => ?_
        simp only [Finset.mem_filter, Finset.mem_Icc] at hk
        dsimp
        exact Nat.factorization_eq_zero_of_not_dvd (by omega)
      rw [hP1_even, add_zero]
      have hpow2 : 2 ^ Nat.log 2 L ∣ Btot L := by
        unfold Btot
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
      have h2bound : Nat.log 2 L ≤ (Btot L).factorization 2 :=
        (Nat.prime_two.pow_dvd_iff_le_factorization hT0).mp hpow2
      have hsum_step : ∑ j ∈ Finset.Ico 1 b, (L / 2 ^ j + (L / 2 ^ j) / 6) ≤
          ∑ j ∈ Finset.Ico 1 b, ((L / 2 ^ j) / 2 + 2 * ((L / 2 ^ j) / 3)) + Nat.log 2 L := by
        have : Nat.log 2 L = ∑ _j ∈ Finset.Ico 1 b, 1 := by simp [b]
        rw [this, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun j _ => by omega
      omega
    · have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
      have hp_mod4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
      by_cases hpL : L < p
      · have hlog0 : Nat.log p L = 0 := Nat.log_eq_zero_iff.mpr (Or.inl hpL)
        have hb1 : b = 1 := by omega
        have hIco : Finset.Ico 1 b = ∅ := by simp [hb1]
        have hP10 : (P1 L).factorization p = 0 := by
          unfold P1
          rw [prod_filter_factorization hp]
          · rw [hIco]; simp
          · intro k hk; simp only [Finset.mem_filter, Finset.mem_Icc] at hk
            exact ⟨hk.1.1, lt_of_le_of_lt hk.1.2 hb_pow⟩
        rw [hIco] at hfact
        simp only [Finset.sum_empty, add_zero] at hfact
        omega
      · have hpL' : p ≤ L := not_lt.mp hpL
        have hP_rel := prod_filter_factorization (S := (Finset.Icc 1 L).filter (fun k => k % 4 = 1)) hp
          (fun k hk => by simp only [Finset.mem_filter, Finset.mem_Icc] at hk; exact ⟨hk.1.1, lt_of_le_of_lt hk.1.2 hb_pow⟩)
        have hP3_rel := prod_filter_factorization (S := (Finset.Icc 1 L).filter (fun k => k % 4 = 3)) hp
          (fun k hk => by simp only [Finset.mem_filter, Finset.mem_Icc] at hk; exact ⟨hk.1.1, lt_of_le_of_lt hk.1.2 hb_pow⟩)
        change (P1 L).factorization p = _ at hP_rel
        change (P3 L).factorization p = _ at hP3_rel
        simp only [Finset.filter_filter] at hP_rel hP3_rel
        rcases hp_mod4 with hp1 | hp3
        · -- Case p % 4 = 1
          have hmem : p ∈ (Finset.range (L + 1)).filter (fun q => q.Prime ∧ q % 4 = 1) := by
            simp only [Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, hp, hp1⟩
          have hdvd_good : p ^ (2 * Nat.log p L) ∣ Bgood L := Finset.dvd_prod_of_mem _ hmem
          have hdvd_tot : p ^ (2 * Nat.log p L) ∣ Btot L := by
            unfold Btot; exact dvd_mul_of_dvd_right hdvd_good _
          have hbound_good : 2 * Nat.log p L ≤ (Btot L).factorization p :=
            (hp.pow_dvd_iff_le_factorization hT0).mp hdvd_tot
          have hP_diff : (P1 L).factorization p ≤ (P3 L).factorization p + Nat.log p L := by
            rw [hP_rel, hP3_rel]
            have : Nat.log p L = ∑ _j ∈ Finset.Ico 1 b, 1 := by simp [b]
            rw [this, ← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun j _ => ?_
            have hpj_pos : 0 < p ^ j := pow_pos hp.pos j
            rw [card_dvd_mod4 L (p ^ j) 1 hpj_pos, card_dvd_mod4 L (p ^ j) 3 hpj_pos]
            have hswap := (mod4_mul_swap (p ^ j) (L / p ^ j)).1 (pow_mod4_1 p j hp1)
            unfold M4 at hswap; split_ifs at hswap <;> omega
          have hW_diff : ∑ j ∈ Finset.Ico 1 b, (L / p ^ j + (L / p ^ j) / 6) ≤
              ∑ j ∈ Finset.Ico 1 b, ((L / p ^ j) / 2 + 2 * ((L / p ^ j) / 3)) + Nat.log p L := by
            have : Nat.log p L = ∑ _j ∈ Finset.Ico 1 b, 1 := by simp [b]
            rw [this, ← Finset.sum_add_distrib]
            exact Finset.sum_le_sum fun j _ => by omega
          omega
        · -- Case p % 4 = 3
          by_cases hpsqrt : p ≤ Nat.sqrt L
          · have hp3_ge : 3 ≤ p := by omega
            have hmem : p ∈ (Finset.Icc 3 (Nat.sqrt L)).filter (fun q => q.Prime ∧ q % 4 = 3) := by
              simp only [Finset.mem_filter, Finset.mem_Icc]; exact ⟨⟨hp3_ge, hpsqrt⟩, hp, hp3⟩
            have hdvd_sq : p ^ (2 * Nat.log p L) ∣ Bsqrt L := Finset.dvd_prod_of_mem _ hmem
            have hdvd_tot : p ^ (2 * Nat.log p L) ∣ Btot L := by
              unfold Btot; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdvd_sq _) _
            have hbound_sq : 2 * Nat.log p L ≤ (Btot L).factorization p :=
              (hp.pow_dvd_iff_le_factorization hT0).mp hdvd_tot
            have hP_diff : (P1 L).factorization p ≤ (P3 L).factorization p + Nat.log p L := by
              rw [hP_rel, hP3_rel]
              have : Nat.log p L = ∑ _j ∈ Finset.Ico 1 b, 1 := by simp [b]
              rw [this, ← Finset.sum_add_distrib]
              refine Finset.sum_le_sum fun j _ => ?_
              have hpj_pos : 0 < p ^ j := pow_pos hp.pos j
              rw [card_dvd_mod4 L (p ^ j) 1 hpj_pos, card_dvd_mod4 L (p ^ j) 3 hpj_pos]
              have hd4 := pow_mod4_3 p j hp3
              by_cases hj : j % 2 = 0
              · rw [if_pos hj] at hd4
                have hswap := (mod4_mul_swap (p ^ j) (L / p ^ j)).1 hd4
                unfold M4 at hswap; split_ifs at hswap <;> omega
              · rw [if_neg hj] at hd4
                have hswap := (mod4_mul_swap (p ^ j) (L / p ^ j)).2 hd4
                unfold M4 at hswap; split_ifs at hswap <;> omega
            have hW_diff : ∑ j ∈ Finset.Ico 1 b, (L / p ^ j + (L / p ^ j) / 6) ≤
                ∑ j ∈ Finset.Ico 1 b, ((L / p ^ j) / 2 + 2 * ((L / p ^ j) / 3)) + Nat.log p L := by
              have : Nat.log p L = ∑ _j ∈ Finset.Ico 1 b, 1 := by simp [b]
              rw [this, ← Finset.sum_add_distrib]
              exact Finset.sum_le_sum fun j _ => by omega
            omega
          · have hpsqrt' : Nat.sqrt L < p := not_le.mp hpsqrt
            have hp2_gt : L < p ^ 2 := by
              have := Nat.lt_succ_sqrt L
              nlinarith
            have hlog1 : Nat.log p L = 1 := by
              apply le_antisymm
              · exact Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow hp.one_lt (by omega)).mpr hp2_gt)
              · exact Nat.le_log_of_pow_le hp.one_lt (by simpa using hpL')
            have hb2 : b = 2 := by omega
            have hIco2 : Finset.Ico 1 b = {1} := by rw [hb2]; rfl
            rw [hIco2] at hfact hP_rel hP3_rel
            simp only [Finset.sum_singleton, pow_one] at hfact hP_rel hP3_rel
            rw [card_dvd_mod4 L p 1 hp.pos] at hP_rel
            rw [card_dvd_mod4 L p 3 hp.pos] at hP3_rel
            have hswap := (mod4_mul_swap p (L / p)).2 hp3
            by_cases hp7 : p ≤ L / 7
            · have hmem : p ∈ (Finset.range (L / 7 + 1)).filter Nat.Prime := by
                simp only [Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, hp⟩
              have hdvd_p : p ^ 1 ∣ primorial (L / 7) := by
                rw [pow_one]; exact Finset.dvd_prod_of_mem _ hmem
              have hdvd_tot : p ^ 1 ∣ Btot L := by
                unfold Btot
                exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdvd_p _) _) _
              have hbound_p : 1 ≤ (Btot L).factorization p :=
                (hp.pow_dvd_iff_le_factorization hT0).mp hdvd_tot
              unfold M4 at hswap; split_ifs at hswap <;> omega
            · have hp7' : L / 7 < p := not_le.mp hp7
              have hq7 : L / p < 7 := by
                rw [Nat.div_lt_iff_lt_mul hp.pos]
                have := Nat.div_add_mod L 7
                omega
              have hstep7 : L / p + (L / p) / 6 ≤ (L / p) / 2 + 2 * ((L / p) / 3) + M4 (L / p) := by
                generalize L / p = u at hq7 ⊢
                unfold M4; split_ifs <;> omega
              omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

private lemma Bsqrt_le (L K : ℕ) (hL0 : 0 < L) (hLK : L < 2 ^ K) :
    Bsqrt L ≤ (2 ^ (2 * K)) ^ ((Nat.sqrt L + 1) / 4) := by
  unfold Bsqrt
  have hsub : (Finset.Icc 3 (Nat.sqrt L)).filter (fun p => p.Prime ∧ p % 4 = 3) ⊆
      (Finset.Icc 1 (Nat.sqrt L)).filter (fun m => m % 4 = 3) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    exact ⟨⟨by omega, hp.1.2⟩, hp.2.2⟩
  calc ((Finset.Icc 3 (Nat.sqrt L)).filter (fun p => p.Prime ∧ p % 4 = 3)).prod
        (fun p => p ^ (2 * Nat.log p L))
    _ ≤ ((Finset.Icc 3 (Nat.sqrt L)).filter (fun p => p.Prime ∧ p % 4 = 3)).prod
        (fun _ => 2 ^ (2 * K)) := by
      refine Finset.prod_le_prod' fun p _ => ?_
      rw [mul_comm 2, pow_mul, mul_comm 2 K, pow_mul]
      refine Nat.pow_le_pow_left ?_ 2
      exact le_of_lt (lt_of_le_of_lt (Nat.pow_log_le_self p hL0.ne') hLK)
    _ = (2 ^ (2 * K)) ^ ((Finset.Icc 3 (Nat.sqrt L)).filter (fun p => p.Prime ∧ p % 4 = 3)).card := by
      simp
    _ ≤ (2 ^ (2 * K)) ^ ((Finset.Icc 1 (Nat.sqrt L)).filter (fun m => m % 4 = 3)).card :=
      Nat.pow_le_pow_right (by positivity) (Finset.card_le_card hsub)
    _ = (2 ^ (2 * K)) ^ ((Nat.sqrt L + 1) / 4) := by rw [card_mod4_three]

private lemma Bgood_le (L K : ℕ) (hL0 : 0 < L) (hLK : L < 2 ^ K) :
    Bgood L ≤ (2 ^ (2 * K)) ^ ((Finset.range (L + 1)).filter (fun q => q.Prime ∧ q % 4 = 1)).card := by
  unfold Bgood
  calc ((Finset.range (L + 1)).filter (fun q => q.Prime ∧ q % 4 = 1)).prod
        (fun q => q ^ (2 * Nat.log q L))
    _ ≤ ((Finset.range (L + 1)).filter (fun q => q.Prime ∧ q % 4 = 1)).prod
        (fun _ => 2 ^ (2 * K)) := by
      refine Finset.prod_le_prod' fun q _ => ?_
      rw [mul_comm 2, pow_mul, mul_comm 2 K, pow_mul]
      refine Nat.pow_le_pow_left ?_ 2
      exact le_of_lt (lt_of_le_of_lt (Nat.pow_log_le_self q hL0.ne') hLK)
    _ = (2 ^ (2 * K)) ^ ((Finset.range (L + 1)).filter (fun q => q.Prime ∧ q % 4 = 1)).card := by
      simp

private lemma pow2_sq_bound (K : ℕ) (hK : 12 ≤ K) : 28 * K ^ 2 ≤ 2 ^ K := by
  obtain ⟨d, rfl⟩ : ∃ d, K = d + 12 := ⟨K - 12, by omega⟩
  induction d with
  | zero => decide
  | succ d ih =>
    have ih' := ih (by omega)
    have hpow : 2 ^ (d + 1 + 12) = 2 * 2 ^ (d + 12) := by
      have : d + 1 + 12 = (d + 12) + 1 := by omega
      rw [this, pow_succ]; ring
    rw [hpow]
    nlinarith

private lemma final_arith (x m K q d7 c3 piL s : ℕ)
    (hm : 341 ≤ m) (hK12 : 12 ≤ K) (hx_hi : x < 12 * m + 12)
    (hexp : 6 * m < 2 * K + 1 + 2 * d7 + 2 * K * c3 + 2 * K * piL)
    (h28 : 28 * K ^ 2 ≤ x) (hs2 : s * s ≤ 6 * m)
    (hq_mul : 8 * (K + 1) * q ≤ x) (hd7_mul : 7 * d7 ≤ 6 * m)
    (hc3_mul : 4 * c3 ≤ s + 1) (hpi_le_q : piL ≤ q) : False := by
  have hKsq : 12 * K ≤ K ^ 2 := by nlinarith
  have hcs : 16 * (K * s) ≤ 64 * K ^ 2 + s * s := by
    have : 0 ≤ (8 * (K : ℤ) - (s : ℤ)) ^ 2 := sq_nonneg _
    zify; linarith
  have hpi_mul : K * piL ≤ K * q := Nat.mul_le_mul_left K hpi_le_q
  have hKq_le : 8 * (K * q) ≤ x := by nlinarith
  have hKc3_le : 4 * (K * c3) ≤ K * s + K := by
    have := Nat.mul_le_mul_left K hc3_mul
    linarith
  linarith [hKsq, hcs, hpi_mul, hKq_le, hKc3_le, h28, hs2, hd7_mul, hx_hi, hexp, hm, hK12]

private def L24 : List ℕ :=
  [5, 13, 17, 29, 37, 41, 53, 61, 73, 89, 97, 101, 109, 113, 137, 149, 157, 173, 181, 193, 197, 229, 233, 241]

private def L47 : List ℕ :=
  [5, 13, 17, 29, 37, 41, 53, 61, 73, 89, 97, 101, 109, 113, 137, 149, 157, 173, 181, 193, 197, 229, 233, 241,
   257, 269, 277, 281, 293, 313, 317, 337, 349, 353, 373, 389, 397, 401, 409, 421, 433, 449, 457, 461, 509, 521, 541]

private def S24 : Finset ℕ := L24.toFinset
private def S47 : Finset ℕ := L47.toFinset

private lemma L24_pw : L24.Pairwise (· < ·) := by
  decide

private lemma L47_pw : L47.Pairwise (· < ·) := by
  decide

private lemma S24_card : S24.card = 24 := by
  unfold S24
  rw [List.toFinset_card_of_nodup (L24_pw.imp ne_of_lt)]
  rfl

private lemma S47_card : S47.card = 47 := by
  unfold S47
  rw [List.toFinset_card_of_nodup (L47_pw.imp ne_of_lt)]
  rfl

private def checkPrime576 (q : ℕ) : Bool :=
  decide (2 ≤ q ∧ q < 576 ∧ q % 4 = 1) &&
    (List.range 24).all (fun d => decide (d < 2 ∨ q % d ≠ 0 ∨ d = q))

private lemma valid_of_checkPrime576 {q : ℕ} (h : checkPrime576 q = true) :
    q < 576 ∧ q.Prime ∧ q % 4 = 1 := by
  unfold checkPrime576 at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨hq2, hq576, hq4⟩, hdiv⟩ := h
  refine ⟨hq576, ?_, hq4⟩
  by_contra hnp
  have hm_prime : q.minFac.Prime := Nat.minFac_prime (by omega)
  have hm_ge2 : 2 ≤ q.minFac := hm_prime.two_le
  have hm_sq : q.minFac ^ 2 ≤ q := Nat.minFac_sq_le_self (by omega) hnp
  have hm_lt24 : q.minFac < 24 := by nlinarith
  have hm_dvd : q % q.minFac = 0 := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd q)
  rcases hdiv q.minFac hm_lt24 with hlt2 | hmod | heq
  · omega
  · exact hmod hm_dvd
  · rw [heq] at hm_prime; exact hnp hm_prime

private lemma L24_check : L24.all checkPrime576 = true := by decide
private lemma L47_check : L47.all checkPrime576 = true := by decide

private lemma S24_valid : ∀ q ∈ S24, q < 257 ∧ q.Prime ∧ q % 4 = 1 := by
  intro q hq
  have hmem : q ∈ L24 := List.mem_toFinset.mp hq
  have hchk : checkPrime576 q = true := List.all_eq_true.mp L24_check q hmem
  obtain ⟨_, hp, h4⟩ := valid_of_checkPrime576 hchk
  have hlt : L24.all (fun x => decide (x < 257)) = true := by decide
  exact ⟨ of_decide_eq_true (List.all_eq_true.mp hlt q hmem), hp, h4⟩

private lemma S47_valid : ∀ q ∈ S47, q < 961 ∧ q.Prime ∧ q % 4 = 1 := by
  intro q hq
  have hmem : q ∈ L47 := List.mem_toFinset.mp hq
  have hchk : checkPrime576 q = true := List.all_eq_true.mp L47_check q hmem
  obtain ⟨h576, hp, h4⟩ := valid_of_checkPrime576 hchk
  exact ⟨by omega, hp, h4⟩

theorem OMA.solution : OMA.R_oeis_a002145_R2.H1 := by
  intro x hx
  by_cases hx1 : x ≤ 511
  · have hlog : 7 ≤ x.log2 := by
      rw [Nat.le_log2 (by omega)]; omega
    have hlhs : x / (8 * (x.log2 + 1)) ≤ 7 := by
      have : 64 ≤ 8 * (x.log2 + 1) := by omega
      exact le_trans (Nat.div_le_div_left this (by positivity)) (by omega)
    have hsub : (Finset.range 67).filter (fun q => q.Prime ∧ q % 4 = 1) ⊆
        (Finset.range (x / 2 + 1)).filter (fun q => q.Prime ∧ q % 4 = 1) :=
      Finset.filter_subset_filter _ (Finset.range_mono (by omega))
    have hc67 : ((Finset.range 67).filter (fun q => q.Prime ∧ q % 4 = 1)).card = 8 := by decide
    have hrhs : 8 ≤ ((Finset.range (x / 2 + 1)).filter (fun q => q.Prime ∧ q % 4 = 1)).card := by
      rw [← hc67]; exact Finset.card_le_card hsub
    omega
  · by_cases hx2 : x ≤ 1919
    · have hlog : 9 ≤ x.log2 := by
        rw [Nat.le_log2 (by omega)]; omega
      have hlhs : x / (8 * (x.log2 + 1)) ≤ 23 := by
        have : 80 ≤ 8 * (x.log2 + 1) := by omega
        exact le_trans (Nat.div_le_div_left this (by positivity)) (by omega)
      have hsub : S24 ⊆ (Finset.range (x / 2 + 1)).filter (fun q => q.Prime ∧ q % 4 = 1) := by
        intro q hq
        obtain ⟨hlt, hp, hm4⟩ := S24_valid q hq
        simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, hp, hm4⟩
      have hrhs : 24 ≤ ((Finset.range (x / 2 + 1)).filter (fun q => q.Prime ∧ q % 4 = 1)).card := by
        rw [← S24_card]; exact Finset.card_le_card hsub
      omega
    · by_cases hx3 : x ≤ 4095
      · have hlog : 10 ≤ x.log2 := by
          rw [Nat.le_log2 (by omega)]; omega
        have hlhs : x / (8 * (x.log2 + 1)) ≤ 46 := by
          have : 88 ≤ 8 * (x.log2 + 1) := by omega
          exact le_trans (Nat.div_le_div_left this (by positivity)) (by omega)
        have hsub : S47 ⊆ (Finset.range (x / 2 + 1)).filter (fun q => q.Prime ∧ q % 4 = 1) := by
          intro q hq
          obtain ⟨hlt, hp, hm4⟩ := S47_valid q hq
          simp only [Finset.mem_filter, Finset.mem_range]
          exact ⟨by omega, hp, hm4⟩
        have hrhs : 47 ≤ ((Finset.range (x / 2 + 1)).filter (fun q => q.Prime ∧ q % 4 = 1)).card := by
          rw [← S47_card]; exact Finset.card_le_card hsub
        omega
      · set m := x / 12
        set L := 6 * m
        set K := x.log2
        have hm341 : 341 ≤ m := by omega
        have hL_pos : 0 < L := by omega
        have hK12 : 12 ≤ K := by
          dsimp [K]; rw [Nat.le_log2 (by omega)]; omega
        have h2K_le_x : 2 ^ K ≤ x := by
          dsimp [K]; rw [Nat.log2_eq_log_two]; exact Nat.pow_log_le_self 2 (by omega)
        have hx_lt_2K1 : x < 2 ^ (K + 1) := by
          dsimp [K]; rw [Nat.log2_eq_log_two]; exact Nat.lt_pow_succ_log_self (by decide) x
        have hL_lt_2K : L < 2 ^ K := by
          have h2L : 2 * L ≤ x := by omega
          have : 2 ^ (K + 1) = 2 * 2 ^ K := by ring
          omega
        set B := denW m * P3 L
        have hB_pos : 0 < B := Nat.mul_pos (denW_pos m) (P3_pos L)
        have hA_le : numW m * P1 L ≤ B * Btot L :=
          Nat.le_of_dvd (Nat.mul_pos hB_pos (Btot_pos L)) (main_dvd m (by omega))
        have hW := denW_bound m (by omega)
        have hP := P3_le_mul_P1 L (by omega)
        have hcomb1 : B * 2 ^ (6 * m) ≤ 2 * L * (numW m * P1 L) := by
          calc denW m * P3 L * 2 ^ (6 * m)
            _ = (2 ^ (6 * m) * denW m) * P3 L := by ring
            _ ≤ (2 * numW m) * (L * P1 L) := Nat.mul_le_mul hW hP
            _ = 2 * L * (numW m * P1 L) := by ring
        set piL := ((Finset.range (L + 1)).filter (fun q => q.Prime ∧ q % 4 = 1)).card
        set c3 := (Nat.sqrt L + 1) / 4
        set d7 := L / 7
        have h2log : 2 ^ Nat.log 2 L < 2 ^ K :=
          lt_of_le_of_lt (Nat.pow_log_le_self 2 hL_pos.ne') hL_lt_2K
        have hprim : primorial d7 ≤ 2 ^ (2 * d7) := by
          have := primorial_le_four_pow d7
          have h4 : (4 : ℕ) ^ d7 = 2 ^ (2 * d7) := by rw [pow_mul]; norm_num
          omega
        have hbsq : Bsqrt L ≤ 2 ^ (2 * K * c3) := by
          rw [pow_mul]; exact Bsqrt_le L K hL_pos hL_lt_2K
        have hbgd : Bgood L ≤ 2 ^ (2 * K * piL) := by
          rw [pow_mul]; exact Bgood_le L K hL_pos hL_lt_2K
        have hprod_lt : 2 * L * Btot L <
            2 ^ (2 * K + 1 + 2 * d7 + 2 * K * c3 + 2 * K * piL) := by
          have h2L_lt : 2 * L * 2 ^ Nat.log 2 L < 2 ^ (2 * K + 1) := by
            have hsplit : 2 * K + 1 = 1 + K + K := by omega
            have : 2 ^ (2 * K + 1) = 2 * 2 ^ K * 2 ^ K := by
              rw [hsplit, pow_add, pow_add, pow_one]
            nlinarith
          have htail : primorial d7 * Bsqrt L * Bgood L ≤
              2 ^ (2 * d7 + 2 * K * c3 + 2 * K * piL) := by
            rw [pow_add, pow_add]
            exact Nat.mul_le_mul (Nat.mul_le_mul hprim hbsq) hbgd
          have hpow_split : 2 ^ (2 * K + 1 + 2 * d7 + 2 * K * c3 + 2 * K * piL) =
              2 ^ (2 * K + 1) * 2 ^ (2 * d7 + 2 * K * c3 + 2 * K * piL) := by
            rw [← pow_add]; ring_nf
          rw [hpow_split]; unfold Btot
          calc 2 * L * (2 ^ Nat.log 2 L * primorial d7 * Bsqrt L * Bgood L)
            _ = (2 * L * 2 ^ Nat.log 2 L) * (primorial d7 * Bsqrt L * Bgood L) := by ring
            _ < 2 ^ (2 * K + 1) * 2 ^ (2 * d7 + 2 * K * c3 + 2 * K * piL) :=
              lt_of_le_of_lt (Nat.mul_le_mul_left _ htail)
                (Nat.mul_lt_mul_of_pos_right h2L_lt (by positivity))
        have hB_lt : B * 2 ^ (6 * m) < B * 2 ^ (2 * K + 1 + 2 * d7 + 2 * K * c3 + 2 * K * piL) := by
          calc B * 2 ^ (6 * m)
            _ ≤ 2 * L * (numW m * P1 L) := hcomb1
            _ ≤ 2 * L * (B * Btot L) := Nat.mul_le_mul_left _ hA_le
            _ = B * (2 * L * Btot L) := by ring
            _ < B * 2 ^ (2 * K + 1 + 2 * d7 + 2 * K * c3 + 2 * K * piL) :=
              Nat.mul_lt_mul_of_pos_left hprod_lt hB_pos
        have hexp_lt : 6 * m < 2 * K + 1 + 2 * d7 + 2 * K * c3 + 2 * K * piL :=
          (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (Nat.lt_of_mul_lt_mul_left hB_lt)
        set q := x / (8 * (K + 1))
        have hpi_sub : piL ≤ ((Finset.range (x / 2 + 1)).filter (fun p => p.Prime ∧ p % 4 = 1)).card :=
          Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono (by omega)))
        suffices hq_lt : q < piL from lt_of_lt_of_le hq_lt hpi_sub
        by_contra! hpi_le_q
        exact final_arith x m K q d7 c3 piL (Nat.sqrt L)
          hm341 hK12 (by omega) hexp_lt
          (le_trans (pow2_sq_bound K hK12) h2K_le_x)
          (Nat.sqrt_le L)
          (Nat.mul_div_le x (8 * (K + 1)))
          (Nat.mul_div_le L 7)
          (Nat.mul_div_le (Nat.sqrt L + 1) 4)
          hpi_le_q
