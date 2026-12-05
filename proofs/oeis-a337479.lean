import OMAStatements.S_oeis_a337479
import Mathlib

open OMA.S_oeis_a337479

theorem OMA.a337479_np_eq (q : ℕ) :
    nextPrime q = Nat.nth Nat.Prime (Nat.count Nat.Prime (q + 1)) := rfl

theorem OMA.a337479_np_prime (q : ℕ) : (nextPrime q).Prime := Nat.prime_nth_prime _

theorem OMA.a337479_np_lt (p q : ℕ) (hq : q.Prime) (h : p < q) : nextPrime p < nextPrime q := by
  rw [OMA.a337479_np_eq, OMA.a337479_np_eq, Nat.nth_lt_nth Nat.infinite_setOfPred_prime]
  exact lt_of_le_of_lt (Nat.count_monotone Nat.Prime (Nat.succ_le_of_lt h))
    (Nat.count_strict_mono hq (Nat.lt_succ_self q))

theorem OMA.a337479_np_gt (q : ℕ) (hq : q.Prime) : q < nextPrime q := by
  rw [OMA.a337479_np_eq]
  have h1 : Nat.nth Nat.Prime (Nat.count Nat.Prime q) = q := Nat.nth_count hq
  have h2 := (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).2
    (Nat.count_strict_mono hq (Nat.lt_succ_self q))
  rw [h1] at h2
  exact h2

theorem OMA.a337479_np_le (q r : ℕ) (hr : r.Prime) (h : q < r) : nextPrime q ≤ r := by
  rw [OMA.a337479_np_eq]
  have h1 : Nat.nth Nat.Prime (Nat.count Nat.Prime r) = r := Nat.nth_count hr
  have h2 := (Nat.nth_le_nth Nat.infinite_setOfPred_prime).2
    (Nat.count_monotone Nat.Prime (Nat.succ_le_of_lt h))
  rw [h1] at h2
  exact h2

theorem OMA.a337479_np_le_two (q : ℕ) (hq : 0 < q) : nextPrime q ≤ 2 * q := by
  obtain ⟨r, hr, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul q hq.ne'
  exact (OMA.a337479_np_le q r hr h1).trans h2

theorem OMA.a337479_np_inj (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (h : nextPrime p = nextPrime q) : p = q := by
  rcases lt_trichotomy p q with h1 | h1 | h1
  · have := OMA.a337479_np_lt p q hq h1
    omega
  · exact h1
  · have := OMA.a337479_np_lt q p hp h1
    omega

theorem OMA.a337479_shift_pos (k : ℕ) : 0 < shift k := by
  unfold shift Finsupp.prod
  exact Finset.prod_pos (fun p _ => pow_pos (OMA.a337479_np_prime p).pos _)

theorem OMA.a337479_shift_mul (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) :
    shift (a * b) = shift a * shift b := by
  unfold shift
  rw [Nat.factorization_mul ha hb]
  exact Finsupp.prod_add_index' (fun p => pow_zero _) (fun p e1 e2 => pow_add _ _ _)

theorem OMA.a337479_shift_prime (q : ℕ) (hq : q.Prime) : shift q = nextPrime q := by
  unfold shift
  rw [hq.factorization, Finsupp.prod_single_index (h := fun p e => nextPrime p ^ e) (pow_zero _),
    pow_one]

theorem OMA.a337479_shift_one : shift 1 = 1 := by
  simp [shift]

theorem OMA.a337479_shift_coprime (m q : ℕ) (hq : q.Prime) (h : ¬ q ∣ m) :
    Nat.Coprime (shift m) (nextPrime q) := by
  unfold shift Finsupp.prod
  rw [Nat.coprime_prod_left_iff]
  intro p hp
  rw [Nat.support_factorization] at hp
  apply Nat.Coprime.pow_left
  rw [Nat.coprime_primes (OMA.a337479_np_prime p) (OMA.a337479_np_prime q)]
  intro he
  have h1 := OMA.a337479_np_inj p q (Nat.prime_of_mem_primeFactors hp) hq he
  subst h1
  exact h (Nat.dvd_of_mem_primeFactors hp)

theorem OMA.a337479_sig_prime (r : ℕ) (hr : r.Prime) :
    ArithmeticFunction.sigma 1 r = r + 1 := by
  rw [ArithmeticFunction.sigma_one_apply, hr.divisors, Finset.sum_pair hr.one_lt.ne]
  omega

theorem OMA.a337479_sig_lt (a c : ℕ) (ha : 0 < a) (hc : 1 < c) :
    ArithmeticFunction.sigma 1 a * c + 1 ≤ ArithmeticFunction.sigma 1 (a * c) := by
  rw [ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_one_apply]
  have hsub : insert 1 ((Nat.divisors a).image (fun d => d * c)) ⊆ Nat.divisors (a * c) := by
    intro x hx
    rw [Finset.mem_insert, Finset.mem_image] at hx
    rcases hx with rfl | ⟨d, hd, rfl⟩
    · exact Nat.one_mem_divisors.2 (Nat.mul_ne_zero ha.ne' (by omega))
    · rw [Nat.mem_divisors] at hd ⊢
      exact ⟨Nat.mul_dvd_mul_right hd.1 c, Nat.mul_ne_zero ha.ne' (by omega)⟩
  have h1 : (1 : ℕ) ∉ (Nat.divisors a).image (fun d => d * c) := by
    intro h
    rw [Finset.mem_image] at h
    obtain ⟨d, _, hd⟩ := h
    have h3 : c ∣ 1 := Dvd.intro_left d hd
    have h4 := Nat.le_of_dvd Nat.one_pos h3
    omega
  have h2 : ∑ x ∈ insert 1 ((Nat.divisors a).image (fun d => d * c)), x ≤
      ∑ x ∈ Nat.divisors (a * c), x := Finset.sum_le_sum_of_subset hsub
  rw [Finset.sum_insert h1, Finset.sum_image
    (fun x _ y _ hxy => Nat.eq_of_mul_eq_mul_right (by omega : 0 < c) hxy), ← Finset.sum_mul] at h2
  linarith

theorem OMA.a337479_sig_le (a c : ℕ) (ha : 0 < a) (hc : 0 < c) :
    ArithmeticFunction.sigma 1 a * c ≤ ArithmeticFunction.sigma 1 (a * c) := by
  rcases Nat.eq_or_lt_of_le hc with h | h
  · subst h
    simp
  · have := OMA.a337479_sig_lt a c ha h
    omega

/-- The abundancy index of the shifted number. -/
noncomputable def OMA.a337479_G (k : ℕ) : ℝ :=
  (ArithmeticFunction.sigma 1 (shift k) : ℝ) / (shift k : ℝ)

theorem OMA.a337479_G_cond (k : ℕ) : Cond k ↔ 2 ≤ OMA.a337479_G k := by
  have hs : (0 : ℝ) < (shift k : ℝ) := by exact_mod_cast OMA.a337479_shift_pos k
  unfold Cond OMA.a337479_G
  rw [le_div_iff₀ hs]
  constructor <;> intro h <;> exact_mod_cast h

theorem OMA.a337479_G_nonneg (k : ℕ) : 0 ≤ OMA.a337479_G k :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem OMA.a337479_G_mul (a c : ℕ) (ha : a ≠ 0) (hc : c ≠ 0) :
    OMA.a337479_G a ≤ OMA.a337479_G (a * c) := by
  have h := OMA.a337479_sig_le (shift a) (shift c) (OMA.a337479_shift_pos a)
    (OMA.a337479_shift_pos c)
  have h' : (ArithmeticFunction.sigma 1 (shift a) : ℝ) * (shift c : ℝ) ≤
      (ArithmeticFunction.sigma 1 (shift a * shift c) : ℝ) := by exact_mod_cast h
  have h1 : (0 : ℝ) < (shift a : ℝ) := by exact_mod_cast OMA.a337479_shift_pos a
  have h2 : (0 : ℝ) < (shift c : ℝ) := by exact_mod_cast OMA.a337479_shift_pos c
  unfold OMA.a337479_G
  rw [OMA.a337479_shift_mul a c ha hc, Nat.cast_mul, div_le_div_iff₀ h1 (mul_pos h1 h2)]
  nlinarith [mul_le_mul_of_nonneg_left h' h1.le]

theorem OMA.a337479_G_ge_one (n : ℕ) (hn : n ≠ 0) : 1 ≤ OMA.a337479_G n := by
  have h := OMA.a337479_G_mul 1 n one_ne_zero hn
  rw [one_mul] at h
  have h1 : OMA.a337479_G 1 = 1 := by
    simp [OMA.a337479_G, OMA.a337479_shift_one]
  linarith

theorem OMA.a337479_G_mul_prime (a p : ℕ) (ha : a ≠ 0) (hp : p.Prime) :
    OMA.a337479_G a + 1 / (shift (a * p) : ℝ) ≤ OMA.a337479_G (a * p) := by
  have hnp := OMA.a337479_np_prime p
  have h := OMA.a337479_sig_lt (shift a) (nextPrime p) (OMA.a337479_shift_pos a) hnp.one_lt
  have h' : (ArithmeticFunction.sigma 1 (shift a) : ℝ) * (nextPrime p : ℝ) + 1 ≤
      (ArithmeticFunction.sigma 1 (shift a * nextPrime p) : ℝ) := by exact_mod_cast h
  have h1 : (0 : ℝ) < (shift a : ℝ) := by exact_mod_cast OMA.a337479_shift_pos a
  have h2 : (0 : ℝ) < (nextPrime p : ℝ) := by exact_mod_cast hnp.pos
  unfold OMA.a337479_G
  rw [OMA.a337479_shift_mul a p ha hp.ne_zero, OMA.a337479_shift_prime p hp, Nat.cast_mul]
  have e : (ArithmeticFunction.sigma 1 (shift a) : ℝ) / (shift a : ℝ) +
      1 / ((shift a : ℝ) * (nextPrime p : ℝ)) =
      ((ArithmeticFunction.sigma 1 (shift a) : ℝ) * (nextPrime p : ℝ) + 1) /
        ((shift a : ℝ) * (nextPrime p : ℝ)) := by
    field_simp
  rw [e]
  gcongr

theorem OMA.a337479_G_mul_np (m q : ℕ) (hm : m ≠ 0) (hq : q.Prime) (h : ¬ q ∣ m) :
    OMA.a337479_G (m * q) = OMA.a337479_G m * (1 + 1 / (nextPrime q : ℝ)) := by
  have hnp := OMA.a337479_np_prime q
  have h1 : (shift m : ℝ) ≠ 0 := by exact_mod_cast (OMA.a337479_shift_pos m).ne'
  have h2 : (nextPrime q : ℝ) ≠ 0 := by exact_mod_cast hnp.ne_zero
  unfold OMA.a337479_G
  rw [OMA.a337479_shift_mul m q hm hq.ne_zero, OMA.a337479_shift_prime q hq,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
      (OMA.a337479_shift_coprime m q hq h), OMA.a337479_sig_prime _ hnp]
  push_cast
  field_simp

/-- The factor contributed by a set of new primes. -/
noncomputable def OMA.a337479_F (S : Finset ℕ) : ℝ := ∏ q ∈ S, (1 + 1 / (nextPrime q : ℝ))

theorem OMA.a337479_F_ge (S : Finset ℕ) :
    1 + ∑ q ∈ S, 1 / (nextPrime q : ℝ) ≤ OMA.a337479_F S := by
  unfold OMA.a337479_F
  induction S using Finset.induction_on with
  | empty => simp
  | insert q S hq ih =>
    rw [Finset.sum_insert hq, Finset.prod_insert hq]
    have h1 : (0 : ℝ) ≤ 1 / (nextPrime q : ℝ) := by positivity
    have h2 : (0 : ℝ) ≤ ∑ r ∈ S, 1 / (nextPrime r : ℝ) :=
      Finset.sum_nonneg (fun r _ => by positivity)
    nlinarith [mul_nonneg h1 h2,
      mul_le_mul_of_nonneg_left ih (by linarith : (0 : ℝ) ≤ 1 + 1 / (nextPrime q : ℝ))]

theorem OMA.a337479_F_ge_one (S : Finset ℕ) : 1 ≤ OMA.a337479_F S := by
  have h1 := OMA.a337479_F_ge S
  have h2 : (0 : ℝ) ≤ ∑ r ∈ S, 1 / (nextPrime r : ℝ) :=
    Finset.sum_nonneg (fun r _ => by positivity)
  linarith

theorem OMA.a337479_prime_dvd_prod (p : ℕ) (S : Finset ℕ) (hp : p.Prime)
    (hS : ∀ r ∈ S, r.Prime) (h : p ∣ ∏ r ∈ S, r) : p ∈ S := by
  induction S using Finset.induction_on with
  | empty =>
    simp at h
    exact absurd h hp.ne_one
  | insert q S hq ih =>
    rw [Finset.prod_insert hq] at h
    rcases (Nat.Prime.dvd_mul hp).1 h with h1 | h1
    · have h2 := (Nat.prime_dvd_prime_iff_eq hp (hS q (Finset.mem_insert_self q S))).1 h1
      rw [h2]
      exact Finset.mem_insert_self q S
    · exact Finset.mem_insert_of_mem (ih (fun r hr => hS r (Finset.mem_insert_of_mem hr)) h1)

theorem OMA.a337479_G_prod (m : ℕ) (hm : m ≠ 0) (S : Finset ℕ)
    (hS : ∀ q ∈ S, q.Prime ∧ m < q) :
    OMA.a337479_G (m * ∏ q ∈ S, q) = OMA.a337479_G m * OMA.a337479_F S := by
  unfold OMA.a337479_F
  induction S using Finset.induction_on with
  | empty => simp
  | insert q S hq ih =>
    have hS' : ∀ r ∈ S, r.Prime ∧ m < r := fun r hr => hS r (Finset.mem_insert_of_mem hr)
    have hqp := hS q (Finset.mem_insert_self q S)
    have hP : (∏ r ∈ S, r) ≠ 0 := Finset.prod_ne_zero_iff.2 (fun r hr => (hS' r hr).1.ne_zero)
    have hnd : ¬ q ∣ m * ∏ r ∈ S, r := by
      intro hd
      rcases (Nat.Prime.dvd_mul hqp.1).1 hd with h | h
      · have := Nat.le_of_dvd (Nat.pos_of_ne_zero hm) h
        omega
      · exact hq (OMA.a337479_prime_dvd_prod q S hqp.1 (fun r hr => (hS' r hr).1) h)
    rw [Finset.prod_insert hq, Finset.prod_insert hq,
      show m * (q * ∏ r ∈ S, r) = (m * ∏ r ∈ S, r) * q by ring,
      OMA.a337479_G_mul_np _ q (Nat.mul_ne_zero hm hP) hqp.1 hnd, ih hS']
    ring

theorem OMA.a337479_div (B : ℕ) :
    ∃ S : Finset ℕ, (∀ q ∈ S, q.Prime ∧ B < q) ∧ (2 : ℝ) ≤ ∑ q ∈ S, 1 / (q : ℝ) := by
  classical
  have hnn : ∀ k : ℕ, 0 ≤ Set.indicator {p : ℕ | p.Prime} (fun n : ℕ => (1 : ℝ) / n) k :=
    fun k => Set.indicator_nonneg (fun n _ => by positivity) k
  have h1 : ¬ Summable (fun k : ℕ =>
      Set.indicator {p : ℕ | p.Prime} (fun n : ℕ => (1 : ℝ) / n) (k + (B + 1))) :=
    fun h => not_summable_one_div_on_primes ((summable_nat_add_iff (B + 1)).1 h)
  have h2 := (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun k => hnn (k + (B + 1)))).1 h1
  obtain ⟨N, hN⟩ := (h2.eventually (Filter.eventually_ge_atTop (2 : ℝ))).exists
  refine ⟨((Finset.range N).image (fun i => i + (B + 1))).filter Nat.Prime, ?_, ?_⟩
  · intro q hq
    rw [Finset.mem_filter, Finset.mem_image] at hq
    obtain ⟨⟨i, _, rfl⟩, hp⟩ := hq
    exact ⟨hp, by omega⟩
  · rw [Finset.sum_filter, Finset.sum_image (fun x _ y _ h => by omega)]
    refine le_of_le_of_eq hN (Finset.sum_congr rfl (fun i _ => ?_))
    simp [Set.indicator_apply]

theorem OMA.a337479_cond_mul (d c : ℕ) (hd : d ≠ 0) (hc : c ≠ 0) (h : Cond d) : Cond (d * c) := by
  rw [OMA.a337479_G_cond] at h ⊢
  exact h.trans (OMA.a337479_G_mul d c hd hc)

theorem OMA.a337479_key (n : ℕ) (hn : 0 < n) (hA : ∀ d, d ∣ n → ¬ Cond d) (N : ℕ) :
    ∃ t, IsTerm t ∧ n ∣ t ∧ N < t := by
  classical
  obtain ⟨B, hB1, hB2, hB3⟩ : ∃ B : ℕ, n ≤ B ∧ 2 * shift n ≤ B ∧ N ≤ B :=
    ⟨n + 2 * shift n + N, by omega, by omega, by omega⟩
  obtain ⟨S0, hS0, hsum⟩ := OMA.a337479_div B
  have hS0p : ∀ q ∈ S0, q.Prime ∧ n < q :=
    fun q hq => ⟨(hS0 q hq).1, lt_of_le_of_lt hB1 (hS0 q hq).2⟩
  have hF0 : 2 ≤ OMA.a337479_F S0 := by
    have h1 := OMA.a337479_F_ge S0
    have h2 : ∑ q ∈ S0, (1 / 2 : ℝ) * (1 / (q : ℝ)) ≤ ∑ q ∈ S0, 1 / (nextPrime q : ℝ) :=
      Finset.sum_le_sum (fun q hq => by
        have hq0 : 0 < q := (hS0 q hq).1.pos
        have hle : (nextPrime q : ℝ) ≤ 2 * (q : ℝ) := by
          exact_mod_cast OMA.a337479_np_le_two q hq0
        have hpos : (0 : ℝ) < (nextPrime q : ℝ) := by
          exact_mod_cast (OMA.a337479_np_prime q).pos
        calc (1 / 2 : ℝ) * (1 / (q : ℝ)) = 1 / (2 * (q : ℝ)) := by ring
          _ ≤ 1 / (nextPrime q : ℝ) := one_div_le_one_div_of_le hpos hle)
    rw [← Finset.mul_sum] at h2
    linarith
  have hC0 : Cond (n * ∏ q ∈ S0, q) := by
    rw [OMA.a337479_G_cond, OMA.a337479_G_prod n hn.ne' S0 hS0p]
    have h1 := OMA.a337479_G_ge_one n hn.ne'
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hF0)]
  have hex : ∃ c, ∃ S, S ⊆ S0 ∧ S.card = c ∧ Cond (n * ∏ q ∈ S, q) :=
    ⟨S0.card, S0, subset_rfl, rfl, hC0⟩
  obtain ⟨S, hSS, hcard, hCS⟩ := Nat.find_spec hex
  have hmin : ∀ q ∈ S, ¬ Cond (n * ∏ r ∈ S.erase q, r) := by
    intro q hq hc
    have hlt : (S.erase q).card < Nat.find hex := by
      rw [Finset.card_erase_of_mem hq, hcard]
      have := Finset.card_pos.2 ⟨q, hq⟩
      omega
    exact Nat.find_min hex hlt ⟨S.erase q, (Finset.erase_subset _ _).trans hSS, rfl, hc⟩
  have hSp : ∀ q ∈ S, q.Prime ∧ n < q := fun q hq => hS0p q (hSS hq)
  have hne : S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    rw [Finset.prod_empty, mul_one] at hCS
    exact hA n dvd_rfl hCS
  obtain ⟨q0, hq0⟩ := hne
  have hPpos : 0 < ∏ q ∈ S, q := Finset.prod_pos (fun q hq => (hSp q hq).1.pos)
  have htpos : 0 < n * ∏ q ∈ S, q := Nat.mul_pos hn hPpos
  have hGt : OMA.a337479_G (n * ∏ q ∈ S, q) = OMA.a337479_G n * OMA.a337479_F S :=
    OMA.a337479_G_prod n hn.ne' S hSp
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (lt_of_lt_of_le hn hB1)
  have hup : OMA.a337479_G n * OMA.a337479_F S < 2 + 2 / (B : ℝ) := by
    have e1 : OMA.a337479_F S =
        OMA.a337479_F (S.erase q0) * (1 + 1 / (nextPrime q0 : ℝ)) := by
      unfold OMA.a337479_F
      exact (Finset.prod_erase_mul S _ hq0).symm
    have e2 : OMA.a337479_G (n * ∏ r ∈ S.erase q0, r) =
        OMA.a337479_G n * OMA.a337479_F (S.erase q0) :=
      OMA.a337479_G_prod n hn.ne' _ (fun q hq => hSp q (Finset.mem_of_mem_erase hq))
    have e3 : OMA.a337479_G (n * ∏ r ∈ S.erase q0, r) < 2 := by
      have h := hmin q0 hq0
      rw [OMA.a337479_G_cond] at h
      exact not_le.1 h
    have e4 : (B : ℝ) < (nextPrime q0 : ℝ) := by
      exact_mod_cast lt_trans (hS0 q0 (hSS hq0)).2 (OMA.a337479_np_gt q0 (hSp q0 hq0).1)
    have e5 : 1 / (nextPrime q0 : ℝ) < 1 / (B : ℝ) := one_div_lt_one_div_of_lt hBpos e4
    have e6 := OMA.a337479_G_nonneg (n * ∏ r ∈ S.erase q0, r)
    have e7 : (0 : ℝ) ≤ 1 / (nextPrime q0 : ℝ) := by positivity
    have e8 : 2 / (B : ℝ) = 2 * (1 / (B : ℝ)) := by ring
    rw [e1, ← mul_assoc, ← e2, e8]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 - OMA.a337479_G (n * ∏ r ∈ S.erase q0, r)) e7]
  refine ⟨n * ∏ q ∈ S, q, ⟨htpos, hCS, ?_⟩, dvd_mul_right n _, ?_⟩
  · intro d hd hlt hcd
    obtain ⟨c, hc⟩ := hd
    have hd0 : d ≠ 0 := by
      rintro rfl
      rw [zero_mul] at hc
      omega
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hc
      omega
    have hc1 : c ≠ 1 := by
      rintro rfl
      rw [mul_one] at hc
      omega
    obtain ⟨p, hp, c', hc'⟩ : ∃ p, p.Prime ∧ ∃ c', c = p * c' :=
      ⟨c.minFac, Nat.minFac_prime hc1, Nat.minFac_dvd c⟩
    subst hc'
    have hc'0 : c' ≠ 0 := fun h0 => hc0 (by rw [h0, mul_zero])
    have ht : n * ∏ q ∈ S, q = d * c' * p := by
      rw [hc]
      ring
    have hcond : Cond (d * c') := OMA.a337479_cond_mul d c' hd0 hc'0 hcd
    have hpt : p ∣ n * ∏ q ∈ S, q := ⟨d * c', by rw [ht]; ring⟩
    rcases (Nat.Prime.dvd_mul hp).1 hpt with hpn | hpP
    · have hn'pos : 0 < n / p := Nat.div_pos (Nat.le_of_dvd hn hpn) hp.pos
      have hnp : n / p * p = n := Nat.div_mul_cancel hpn
      have e : d * c' = n / p * ∏ q ∈ S, q := by
        apply Nat.eq_of_mul_eq_mul_right hp.pos
        calc d * c' * p = n * ∏ q ∈ S, q := ht.symm
          _ = (n / p * p) * ∏ q ∈ S, q := by rw [hnp]
          _ = n / p * (∏ q ∈ S, q) * p := by ring
      rw [e, OMA.a337479_G_cond, OMA.a337479_G_prod (n / p) hn'pos.ne' S
        (fun q hq => ⟨(hSp q hq).1, lt_of_le_of_lt (Nat.div_le_self n p) (hSp q hq).2⟩)] at hcond
      have g4 := OMA.a337479_G_mul_prime (n / p) p hn'pos.ne' hp
      rw [hnp] at g4
      have hF1 := OMA.a337479_F_ge_one S
      have hs : (0 : ℝ) < (shift n : ℝ) := by exact_mod_cast OMA.a337479_shift_pos n
      have hB2' : 2 * (shift n : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB2
      have k3 : 2 / (B : ℝ) ≤ 1 / (shift n : ℝ) := by
        rw [div_le_div_iff₀ hBpos hs]
        linarith
      have k1 := mul_nonneg (sub_nonneg.2 g4) (by linarith : (0 : ℝ) ≤ OMA.a337479_F S)
      have k2 := mul_nonneg (by linarith : (0 : ℝ) ≤ OMA.a337479_F S - 1)
        (by positivity : (0 : ℝ) ≤ 1 / (shift n : ℝ))
      nlinarith
    · have hpS : p ∈ S := OMA.a337479_prime_dvd_prod p S hp (fun q hq => (hSp q hq).1) hpP
      have e : d * c' = n * ∏ r ∈ S.erase p, r := by
        apply Nat.eq_of_mul_eq_mul_right hp.pos
        rw [← ht, mul_assoc, Finset.prod_erase_mul S _ hpS]
      rw [e] at hcond
      exact hmin p hpS hcond
  · have h0 : q0 ∣ ∏ q ∈ S, q := Finset.dvd_prod_of_mem (fun q => q) hq0
    have h1 := Nat.le_of_dvd hPpos h0
    have h2 := (hS0 q0 (hSS hq0)).2
    have h3 : ∏ q ∈ S, q ≤ n * ∏ q ∈ S, q := Nat.le_mul_of_pos_left _ hn
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a337479.main := by
  intro n hn
  classical
  by_cases hA : ∃ d, d ∣ n ∧ Cond d
  · left
    obtain ⟨ht1, ht2⟩ := Nat.find_spec hA
    exact ⟨Nat.find hA, ⟨Nat.pos_of_dvd_of_pos ht1 hn, ht2,
      fun d hd hlt hc => Nat.find_min hA hlt ⟨hd.trans ht1, hc⟩⟩, ht1⟩
  · right
    have hA' : ∀ d, d ∣ n → ¬ Cond d := fun d hd hc => hA ⟨d, hd, hc⟩
    apply Set.infinite_of_forall_exists_gt
    intro N
    obtain ⟨t, ht, hdvd, hgt⟩ := OMA.a337479_key n hn hA' N
    exact ⟨t, ⟨ht, hdvd⟩, hgt⟩
