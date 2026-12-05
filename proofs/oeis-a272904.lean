import OMAStatements.S_oeis_a272904

namespace OMA.A272904aux

open Real

def luc : ℕ → ℤ
  | 0 => 2
  | 1 => 1
  | k + 2 => luc (k + 1) + luc k

theorem luc_real (k : ℕ) : (luc k : ℝ) = goldenRatio ^ k + goldenConj ^ k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => simp [luc]; norm_num
    | 1 => simp [luc, goldenRatio_add_goldenConj]
    | k + 2 =>
      have h1 := ih (k + 1) (by omega)
      have h0 := ih k (by omega)
      simp only [luc, Int.cast_add, h1, h0]
      have a := goldenRatio_sq
      have b := goldenConj_sq
      generalize goldenRatio = p at *
      generalize goldenConj = q at *
      linear_combination (-(p ^ k)) * a - (q ^ k) * b

theorem key5 (a t : ℕ) :
    5 * ((Nat.fib a : ℤ) * Nat.fib (a + t)) = luc (2 * a + t) - (-1) ^ a * luc t := by
  have h : ((5 * ((Nat.fib a : ℤ) * Nat.fib (a + t)) : ℤ) : ℝ) =
      ((luc (2 * a + t) - (-1) ^ a * luc t : ℤ) : ℝ) := by
    push_cast
    rw [coe_fib_eq, coe_fib_eq, luc_real, luc_real]
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hs : Real.sqrt 5 ≠ 0 := by positivity
    have hxy : goldenRatio ^ a * goldenConj ^ a = (-1) ^ a := by
      rw [← mul_pow, goldenRatio_mul_goldenConj]
    have e1 : goldenRatio ^ (2 * a + t) = (goldenRatio ^ a) ^ 2 * goldenRatio ^ t := by ring
    have e2 : goldenConj ^ (2 * a + t) = (goldenConj ^ a) ^ 2 * goldenConj ^ t := by ring
    have e3 : goldenRatio ^ (a + t) = goldenRatio ^ a * goldenRatio ^ t := by ring
    have e4 : goldenConj ^ (a + t) = goldenConj ^ a * goldenConj ^ t := by ring
    rw [e1, e2, e3, e4]
    generalize goldenRatio ^ a = x at *
    generalize goldenConj ^ a = y at *
    generalize goldenRatio = p at *
    generalize goldenConj = q at *
    generalize Real.sqrt 5 = r at *
    field_simp
    linear_combination (-5 * (p ^ t + q ^ t)) * hxy + (-(x ^ 2 * p ^ t) - y ^ 2 * q ^ t + (p ^ t + q ^ t) * (-1) ^ a) * h5
  exact_mod_cast h


theorem luc_add_two (k : ℕ) : luc (k + 2) = luc (k + 1) + luc k := rfl

theorem luc_pos (k : ℕ) : 1 ≤ luc k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => simp [luc]
    | 1 => simp [luc]
    | k + 2 =>
      rw [luc_add_two]
      have := ih (k + 1) (by omega)
      have := ih k (by omega)
      omega

theorem luc_mono {k k' : ℕ} (hk : 1 ≤ k) (h : k ≤ k') : luc k ≤ luc k' := by
  induction k', h using Nat.le_induction with
  | base => exact le_refl _
  | succ k' hk' ih =>
    obtain ⟨r, rfl⟩ : ∃ r, k' = r + 1 := ⟨k' - 1, by omega⟩
    rw [show r + 1 + 1 = r + 2 by ring, luc_add_two]
    have := luc_pos r
    linarith

theorem luc_two : luc 2 = 3 := rfl

theorem K (m i j : ℕ) (hm : 2 ≤ m) (hi : 2 ≤ i) (hij : i ≤ j) :
    Nat.fib i * Nat.fib j ≤ Nat.fib m * Nat.fib m ↔
      (i + j < 2 * m ∨ (i + j = 2 * m ∧ (Even i ∨ i = j))) := by
  obtain ⟨t, rfl⟩ : ∃ t, j = i + t := ⟨j - i, by omega⟩
  have e1 := key5 i t
  have e2 := key5 m 0
  simp only [add_zero, luc] at e2
  have hz : Nat.fib i * Nat.fib (i + t) ≤ Nat.fib m * Nat.fib m ↔
      luc (2 * i + t) - (-1) ^ i * luc t ≤ luc (2 * m) - (-1) ^ m * 2 := by
    rw [← e1, ← e2]
    constructor
    · intro h
      have : ((Nat.fib i * Nat.fib (i + t) : ℕ) : ℤ) ≤ ((Nat.fib m * Nat.fib m : ℕ) : ℤ) := by
        exact_mod_cast h
      push_cast at this
      linarith
    · intro h
      have : ((Nat.fib i * Nat.fib (i + t) : ℕ) : ℤ) ≤ ((Nat.fib m * Nat.fib m : ℕ) : ℤ) := by
        push_cast; linarith
      exact_mod_cast this
  rw [hz]
  have hsi : (-1 : ℤ) ^ i = 1 ∨ (-1 : ℤ) ^ i = -1 := neg_one_pow_eq_or ℤ i
  have hsm : (-1 : ℤ) ^ m = 1 ∨ (-1 : ℤ) ^ m = -1 := neg_one_pow_eq_or ℤ m
  have hlt := luc_pos t
  rcases lt_trichotomy (2 * i + t) (2 * m) with hs | hs | hs
  · -- below the diagonal: always true
    have hP : i + (i + t) < 2 * m ∨ (i + (i + t) = 2 * m ∧ (Even i ∨ i = i + t)) := Or.inl (by omega)
    simp only [hP, iff_true]
    obtain ⟨u, hu⟩ : ∃ u, 2 * m = u + 2 := ⟨2 * m - 2, by omega⟩
    have h1 : luc (2 * i + t) ≤ luc (u + 1) := luc_mono (by omega) (by omega)
    have h2 : luc (t + 3) ≤ luc u := luc_mono (by omega) (by omega)
    have h3 : luc (t + 3) = 2 * luc (t + 1) + luc t := by
      rw [show t + 3 = (t + 1) + 2 by ring, luc_add_two, show t + 1 + 1 = t + 2 by ring, luc_add_two]
      ring
    have h4 := luc_pos (t + 1)
    rw [hu, luc_add_two]
    rcases hsi with h | h <;> rcases hsm with h' | h' <;> rw [h, h'] <;> linarith
  · -- on the diagonal
    rcases Nat.eq_zero_or_pos t with ht | ht
    · subst ht
      have him : i = m := by omega
      subst him
      simp only [add_zero, luc]
      exact ⟨fun _ => by simp [two_mul], fun _ => le_refl _⟩
    · have ht2 : 2 ≤ t := by omega
      have h3 : 3 ≤ luc t := by rw [← luc_two]; exact luc_mono (by norm_num) ht2
      have hne : i ≠ i + t := by omega
      rcases Nat.even_or_odd i with he | ho
      · have hP : i + (i + t) < 2 * m ∨ (i + (i + t) = 2 * m ∧ (Even i ∨ i = i + t)) :=
          Or.inr ⟨by omega, Or.inl he⟩
        simp only [hP, iff_true]
        rw [he.neg_one_pow, hs]
        rcases hsm with h' | h' <;> rw [h'] <;> linarith
      · have hP : ¬ (i + (i + t) < 2 * m ∨ (i + (i + t) = 2 * m ∧ (Even i ∨ i = i + t))) := by
          rintro (h | ⟨_, h | h⟩)
          · omega
          · exact (Nat.not_even_iff_odd.mpr ho) h
          · exact hne h
        simp only [hP, iff_false, not_le]
        rw [ho.neg_one_pow, hs]
        rcases hsm with h' | h' <;> rw [h'] <;> linarith
  · -- above the diagonal: always false
    have hP : ¬ (i + (i + t) < 2 * m ∨ (i + (i + t) = 2 * m ∧ (Even i ∨ i = i + t))) := by
      rintro (h | ⟨h, _⟩) <;> omega
    simp only [hP, iff_false, not_le]
    obtain ⟨u, hu⟩ : ∃ u, 2 * i + t = u + 4 := ⟨2 * i + t - 4, by omega⟩
    have hA : luc (2 * m) ≤ luc (u + 3) := luc_mono (by omega) (by omega)
    have hB : 3 ≤ luc (u + 1) := by rw [← luc_two]; exact luc_mono (by norm_num) (by omega)
    have hC : luc t ≤ luc u := by
      rcases Nat.eq_zero_or_pos t with ht | ht
      · subst ht
        have : 2 ≤ u := by omega
        have : 3 ≤ luc u := by rw [← luc_two]; exact luc_mono (by norm_num) this
        simp only [luc]; linarith
      · exact luc_mono ht (by omega)
    have hD : luc (u + 4) = luc (u + 3) + luc (u + 1) + luc u := by
      rw [show u + 4 = (u + 2) + 2 by ring, luc_add_two, show u + 2 + 1 = u + 3 by ring,
        luc_add_two]
      rw [show u + 1 + 1 = u + 2 by ring, luc_add_two u]; ring
    rw [hu, hD]
    rcases hsi with h | h <;> rcases hsm with h' | h' <;> rw [h, h'] <;> linarith

theorem le_fib_add_one (m : ℕ) : m ≤ Nat.fib m + 1 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    match m with
    | 0 => simp
    | 1 => simp
    | m + 2 =>
      rw [Nat.fib_add_two]
      have h1 := ih (m + 1) (by omega)
      rcases Nat.eq_zero_or_pos m with h | h
      · subst h; simp
      · have := Nat.fib_pos.mpr h
        omega

def T (m : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Ico 2 (2 * m + 1) ×ˢ Finset.Ico 2 (2 * m + 1)).filter fun p =>
    p.1 ≤ p.2 ∧ (p.1 + p.2 < 2 * m ∨ (p.1 + p.2 = 2 * m ∧ (Even p.1 ∨ p.1 = p.2)))

theorem pairs_eq (m : ℕ) (hm : 2 ≤ m) :
    OMA.S_oeis_a272904.pairsLE (Nat.fib m * Nat.fib m) = T m := by
  have hb : 2 * m ≤ Nat.fib m * Nat.fib m + 3 := by
    have := le_fib_add_one m
    nlinarith
  ext ⟨i, j⟩
  simp only [OMA.S_oeis_a272904.pairsLE, T, Finset.mem_filter, Finset.mem_product,
    Finset.mem_Icc, Finset.mem_Ico]
  constructor
  · rintro ⟨⟨⟨hi1, _⟩, ⟨_, _⟩⟩, hij, hF⟩
    have hP := (K m i j hm hi1 hij).1 hF
    have hj : j ≤ 2 * m := by rcases hP with h | ⟨h, _⟩ <;> omega
    exact ⟨⟨⟨hi1, by omega⟩, ⟨by omega, by omega⟩⟩, hij, hP⟩
  · rintro ⟨⟨⟨hi1, _⟩, ⟨hj1, _⟩⟩, hij, hP⟩
    have hF := (K m i j hm hi1 hij).2 hP
    have hj : j + 2 ≤ 2 * m := by rcases hP with h | ⟨h, _⟩ <;> omega
    exact ⟨⟨⟨hi1, by omega⟩, ⟨hj1, by omega⟩⟩, hij, hF⟩

def h (m i : ℕ) : ℕ := if i < m then 2 * m - 2 * i + (if Even i then 1 else 0) else if i = m then 1 else 0

theorem inner_card (m i : ℕ) (hi : 2 ≤ i) :
    ((Finset.Ico 2 (2 * m + 1)).filter fun j =>
      i ≤ j ∧ (i + j < 2 * m ∨ (i + j = 2 * m ∧ (Even i ∨ i = j)))).card = h m i := by
  by_cases hE : Even i
  · rcases lt_trichotomy i m with hlt | heq | hgt
    · have : ((Finset.Ico 2 (2 * m + 1)).filter fun j =>
          i ≤ j ∧ (i + j < 2 * m ∨ (i + j = 2 * m ∧ (Even i ∨ i = j)))) = Finset.Ico i (2 * m - i + 1) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_Ico, hE, true_or, and_true]; omega
      rw [this, Nat.card_Ico]; simp only [h, hlt, if_true, hE]; omega
    · have : ((Finset.Ico 2 (2 * m + 1)).filter fun j =>
          i ≤ j ∧ (i + j < 2 * m ∨ (i + j = 2 * m ∧ (Even i ∨ i = j)))) = Finset.Ico i (i + 1) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_Ico, hE, true_or, and_true]; omega
      rw [this, Nat.card_Ico]; simp only [h, heq, lt_irrefl, if_false, if_true]; omega
    · have : ((Finset.Ico 2 (2 * m + 1)).filter fun j =>
          i ≤ j ∧ (i + j < 2 * m ∨ (i + j = 2 * m ∧ (Even i ∨ i = j)))) = ∅ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_Ico, hE, true_or, and_true,
          Finset.notMem_empty, iff_false]; omega
      rw [this]; simp only [h, Finset.card_empty]
      rw [if_neg (by omega), if_neg (by omega)]
  · rcases lt_trichotomy i m with hlt | heq | hgt
    · have : ((Finset.Ico 2 (2 * m + 1)).filter fun j =>
          i ≤ j ∧ (i + j < 2 * m ∨ (i + j = 2 * m ∧ (Even i ∨ i = j)))) = Finset.Ico i (2 * m - i) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_Ico, hE, false_or]; omega
      rw [this, Nat.card_Ico]; simp only [h, hlt, if_true, hE, if_false]; omega
    · have : ((Finset.Ico 2 (2 * m + 1)).filter fun j =>
          i ≤ j ∧ (i + j < 2 * m ∨ (i + j = 2 * m ∧ (Even i ∨ i = j)))) = Finset.Ico i (i + 1) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_Ico, hE, false_or]; omega
      rw [this, Nat.card_Ico]; simp only [h, heq, lt_irrefl, if_false, if_true]; omega
    · have : ((Finset.Ico 2 (2 * m + 1)).filter fun j =>
          i ≤ j ∧ (i + j < 2 * m ∨ (i + j = 2 * m ∧ (Even i ∨ i = j)))) = ∅ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_Ico, hE, false_or,
          Finset.notMem_empty, iff_false]; omega
      rw [this]; simp only [h, Finset.card_empty]
      rw [if_neg (by omega), if_neg (by omega)]

theorem sumA (m : ℕ) (hm : 2 ≤ m) :
    ∑ i ∈ Finset.Ico 2 m, (2 * m - 2 * i) = (m - 2) * (m - 1) := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top hm]
    have : ∑ i ∈ Finset.Ico 2 m, (2 * (m + 1) - 2 * i) = ∑ i ∈ Finset.Ico 2 m, ((2 * m - 2 * i) + 2) := by
      apply Finset.sum_congr rfl
      intro i hi; simp only [Finset.mem_Ico] at hi; omega
    rw [this, Finset.sum_add_distrib, ih, Finset.sum_const, Nat.card_Ico, smul_eq_mul]
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
    simp only [Nat.add_sub_cancel, show k + 2 + 1 - 2 = k + 1 by omega,
      show k + 2 - 1 = k + 1 by omega, show k + 2 + 1 - 1 = k + 2 by omega]
    ring_nf; omega

theorem sumE (m : ℕ) (hm : 2 ≤ m) :
    ∑ i ∈ Finset.Ico 2 m, (if Even i then 1 else 0) = (m - 1) / 2 := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top hm, ih]
    rcases Nat.even_or_odd' m with ⟨r, rfl | rfl⟩
    · have : Even (2 * r) := ⟨r, by ring⟩
      rw [if_pos this]; omega
    · have : ¬ Even (2 * r + 1) := Nat.not_even_iff_odd.mpr ⟨r, rfl⟩
      rw [if_neg this]; omega

theorem card_T (m : ℕ) (hm : 2 ≤ m) : (T m).card = (m - 2) * (m - 1) + (m - 1) / 2 + 1 := by
  rw [T, Finset.card_filter, Finset.sum_product]
  have hin : ∀ i ∈ Finset.Ico 2 (2 * m + 1),
      (∑ j ∈ Finset.Ico 2 (2 * m + 1),
        if (i, j).1 ≤ (i, j).2 ∧ ((i, j).1 + (i, j).2 < 2 * m ∨
          ((i, j).1 + (i, j).2 = 2 * m ∧ (Even (i, j).1 ∨ (i, j).1 = (i, j).2))) then 1 else 0)
        = h m i := by
    intro i hi
    simp only [Finset.mem_Ico] at hi
    rw [← inner_card m i hi.1, Finset.card_filter]
  rw [Finset.sum_congr rfl hin, ← Finset.sum_Ico_consecutive _ hm (by omega : m ≤ 2 * m + 1),
    Finset.sum_eq_sum_Ico_succ_bot (by omega : m < 2 * m + 1)]
  have h0 : ∑ i ∈ Finset.Ico (m + 1) (2 * m + 1), h m i = 0 := by
    apply Finset.sum_eq_zero
    intro i hi; simp only [Finset.mem_Ico] at hi
    simp only [h]; rw [if_neg (by omega), if_neg (by omega)]
  have h1 : h m m = 1 := by simp [h]
  have h2 : ∑ i ∈ Finset.Ico 2 m, h m i =
      ∑ i ∈ Finset.Ico 2 m, ((2 * m - 2 * i) + (if Even i then 1 else 0)) := by
    apply Finset.sum_congr rfl
    intro i hi; simp only [Finset.mem_Ico] at hi
    simp only [h, if_pos hi.2]
  rw [h0, h1, h2, Finset.sum_add_distrib, sumA m hm, sumE m hm]

theorem pairsLE_mono {N N' : ℕ} (hN : N ≤ N') :
    OMA.S_oeis_a272904.pairsLE N ⊆ OMA.S_oeis_a272904.pairsLE N' := by
  intro p hp
  simp only [OMA.S_oeis_a272904.pairsLE, Finset.mem_filter, Finset.mem_product,
    Finset.mem_Icc] at hp ⊢
  obtain ⟨⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩, c, d⟩ := hp
  exact ⟨⟨⟨a1, by omega⟩, ⟨b1, by omega⟩⟩, c, le_trans d hN⟩

theorem col1_eq (n : ℕ) (hn : 1 ≤ n) :
    OMA.S_oeis_a272904.col1 n = OMA.S_oeis_a272904.pos (n + 1) (n + 1) := by
  have hmem : (n + 1, n + 1) ∈ OMA.S_oeis_a272904.pairsLE (Nat.fib (n + 1) * Nat.fib (n + 1)) := by
    have h1 := le_fib_add_one (n + 1)
    have h2 := Nat.fib_pos.mpr (by omega : 0 < n + 1)
    have h3 : Nat.fib (n + 1) ≤ Nat.fib (n + 1) * Nat.fib (n + 1) := Nat.le_mul_of_pos_left _ h2
    simp only [OMA.S_oeis_a272904.pairsLE, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, le_refl _, le_refl _⟩
  have hpos : 1 ≤ OMA.S_oeis_a272904.pos (n + 1) (n + 1) :=
    Finset.card_pos.mpr ⟨_, hmem⟩
  have hS : OMA.S_oeis_a272904.pos (n + 1) (n + 1) ∈ {k : ℕ | 1 ≤ k ∧ ∃ i j : ℕ, 2 ≤ i ∧ i ≤ j ∧
      OMA.S_oeis_a272904.pos i j = k ∧ i = n + 1} :=
    ⟨hpos, n + 1, n + 1, by omega, le_refl _, rfl, rfl⟩
  apply le_antisymm (Nat.sInf_le hS)
  apply le_csInf ⟨_, hS⟩
  rintro k ⟨_, i, j, _, hij, rfl, rfl⟩
  apply Finset.card_le_card
  apply pairsLE_mono
  exact Nat.mul_le_mul_left _ (Nat.fib_mono hij)

theorem b_closed (n : ℕ) : OMA.S_oeis_a272904.b n = (n : ℤ) * (n - 1) + ((n / 2 : ℕ) : ℤ) + 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [OMA.S_oeis_a272904.b]
    | 1 => simp [OMA.S_oeis_a272904.b]
    | 2 => simp [OMA.S_oeis_a272904.b]
    | 3 => simp [OMA.S_oeis_a272904.b]
    | n + 4 =>
      rw [show OMA.S_oeis_a272904.b (n + 4) = 2 * OMA.S_oeis_a272904.b (n + 3)
          - 2 * OMA.S_oeis_a272904.b (n + 1) + OMA.S_oeis_a272904.b n from rfl,
        ih (n + 3) (by omega), ih (n + 1) (by omega), ih n (by omega)]
      have e1 : (n + 4) / 2 = n / 2 + 2 := by omega
      have e2 : (n + 3) / 2 = (n + 1) / 2 + 1 := by omega
      rw [e1, e2]
      push_cast
      ring

end OMA.A272904aux

open OMA.S_oeis_a272904 OMA.A272904aux in
theorem OMA.solution : type_of% @OMA.S_oeis_a272904.main := by
  intro n hn
  rw [col1_eq n hn, OMA.S_oeis_a272904.pos, pairs_eq (n + 1) (by omega), card_T (n + 1) (by omega),
    b_closed n]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [show k + 1 + 1 - 2 = k by omega, show k + 1 + 1 - 1 = k + 1 by omega]
  push_cast
  ring

-- The statement statements/oeis-a272904.lean is now merged upstream; this proof was re-checked against it (tools/check.sh: accepted).
