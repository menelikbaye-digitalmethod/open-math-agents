import OMAStatements.S_oeis_a123710
import Mathlib

/-!
Proof of oeis-a123710. The inverse of the block floor(i/j) is U(n,k) = g n k - g n (k+1) with
g n k = mu(n/k) for k dividing n and 0 otherwise (Abel summation and the divisor sum of mu).
The number of nonzero terms of row n is the number of k in 1..n with g n k ≠ g n (k+1); it is 4
exactly for n = 6 and for the prime powers p^e with e ≥ 2, at most 3 for n ≤ 3 and for primes,
and at least 5 otherwise. The two enumerations then agree from the third term on.
-/

namespace A123710Proof

open OMA.S_oeis_a123710

/-- mu(n/k) if k divides n, and 0 otherwise. -/
noncomputable def g (n k : ℕ) : ℤ := if k ∣ n then ArithmeticFunction.moebius (n / k) else 0

theorem sum_moebius (t : ℕ) :
    ∑ d ∈ t.divisors, ArithmeticFunction.moebius d = if t = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ => f t) ArithmeticFunction.moebius_mul_coe_zeta
  simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
  simpa using h

theorem abel (G c : ℕ → ℤ) (hc : c 0 = 0) (N : ℕ) :
    ∑ k ∈ Finset.range N, (G (k + 1) - G (k + 2)) * c (k + 1) =
      ∑ k ∈ Finset.range N, G (k + 1) * (c (k + 1) - c k) - G (N + 1) * c N := by
  induction N with
  | zero => simp [hc]
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    ring

theorem divsum (n m N : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) (hN : n ≤ N) :
    ∑ k ∈ Finset.range N, g n (k + 1) * (if m ∣ k + 1 then (1 : ℤ) else 0) =
      if n = m then 1 else 0 := by
  by_cases hmn : m ∣ n
  · obtain ⟨t, rfl⟩ := hmn
    have ht : 1 ≤ t := by
      rcases Nat.eq_zero_or_pos t with h | h
      · subst h; simp at hn
      · exact h
    have e1 : ∑ k ∈ Finset.range N, g (m * t) (k + 1) * (if m ∣ k + 1 then (1 : ℤ) else 0) =
        ∑ k ∈ (Finset.range N).filter (fun k => m ∣ k + 1 ∧ k + 1 ∣ m * t),
          ArithmeticFunction.moebius (m * t / (k + 1)) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro k _
      unfold g
      by_cases h1 : m ∣ k + 1 <;> by_cases h2 : k + 1 ∣ m * t <;> simp [h1, h2]
    rw [e1]
    have e2 : ∑ k ∈ (Finset.range N).filter (fun k => m ∣ k + 1 ∧ k + 1 ∣ m * t),
          ArithmeticFunction.moebius (m * t / (k + 1)) =
        ∑ d ∈ t.divisors, ArithmeticFunction.moebius (t / d) := by
      apply Finset.sum_nbij' (fun k => (k + 1) / m) (fun d => m * d - 1)
      · intro k hk
        rw [Finset.mem_filter] at hk
        obtain ⟨_, ⟨e, he⟩, h2⟩ := hk
        rw [he, Nat.mul_div_cancel_left _ (by omega), Nat.mem_divisors]
        rw [he] at h2
        exact ⟨Nat.dvd_of_mul_dvd_mul_left (by omega) h2, by omega⟩
      · intro d hd
        rw [Nat.mem_divisors] at hd
        have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hd.1 ht
        have hmd : 1 ≤ m * d := Nat.mul_pos hm hd1
        have hle : m * d ≤ m * t := Nat.mul_le_mul_left m (Nat.le_of_dvd ht hd.1)
        rw [Finset.mem_filter, Finset.mem_range, Nat.sub_add_cancel hmd]
        exact ⟨by omega, Dvd.intro _ rfl, Nat.mul_dvd_mul_left m hd.1⟩
      · intro k hk
        rw [Finset.mem_filter] at hk
        obtain ⟨_, ⟨e, he⟩, h2⟩ := hk
        rw [he, Nat.mul_div_cancel_left _ (by omega), ← he]
        omega
      · intro d hd
        rw [Nat.mem_divisors] at hd
        have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hd.1 ht
        have hmd : 1 ≤ m * d := Nat.mul_pos hm hd1
        rw [Nat.sub_add_cancel hmd, Nat.mul_div_cancel_left _ (by omega)]
      · intro k hk
        rw [Finset.mem_filter] at hk
        obtain ⟨_, ⟨e, he⟩, h2⟩ := hk
        rw [he, Nat.mul_div_cancel_left _ (by omega), Nat.mul_div_mul_left _ _ (by omega)]
    rw [e2, Nat.sum_div_divisors t (fun d => ArithmeticFunction.moebius d), sum_moebius]
    by_cases h1 : t = 1
    · subst h1; simp
    · have : m * t ≠ m := by
        intro h
        apply h1
        have : m * t = m * 1 := by omega
        exact Nat.eq_of_mul_eq_mul_left (by omega) this
      simp [h1, this]
  · have hne : n ≠ m := by
      rintro rfl
      exact hmn (dvd_refl _)
    rw [if_neg hne]
    apply Finset.sum_eq_zero
    intro k _
    unfold g
    by_cases h1 : m ∣ k + 1
    · have : ¬ (k + 1 ∣ n) := fun h => hmn (dvd_trans h1 h)
      simp [this]
    · simp [h1]

theorem key (n m N : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) (hN : n ≤ N) :
    ∑ k ∈ Finset.range N, (g n (k + 1) - g n (k + 2)) * (((k + 1) / m : ℕ) : ℤ) =
      if n = m then 1 else 0 := by
  rw [abel (fun k => g n k) (fun k => ((k / m : ℕ) : ℤ)) (by simp) N]
  have h0 : g n (N + 1) = 0 := by
    unfold g
    rw [if_neg]
    intro h
    have := Nat.le_of_dvd (by omega) h
    omega
  rw [h0, zero_mul, sub_zero, ← divsum n m N hn hm hN]
  apply Finset.sum_congr rfl
  intro k _
  rw [Nat.succ_div]
  by_cases h : m ∣ k + 1 <;> simp [h]

/-- The claimed inverse of the block. -/
noncomputable def U (n : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  fun i j => ((g ((i : ℕ) + 1) ((j : ℕ) + 1) - g ((i : ℕ) + 1) ((j : ℕ) + 2) : ℤ) : ℚ)

theorem U_mul_M (n : ℕ) : U n * M n = 1 := by
  ext i j
  rw [Matrix.mul_apply]
  have h := Fin.sum_univ_eq_sum_range
    (fun k => ((g ((i : ℕ) + 1) (k + 1) - g ((i : ℕ) + 1) (k + 2) : ℤ) : ℚ) *
      ((((k + 1) / ((j : ℕ) + 1) : ℕ) : ℚ))) n
  have h2 : ∑ k : Fin n, U n i k * M n k j = ∑ k : Fin n,
      ((g ((i : ℕ) + 1) ((k : ℕ) + 1) - g ((i : ℕ) + 1) ((k : ℕ) + 2) : ℤ) : ℚ) *
      (((((k : ℕ) + 1) / ((j : ℕ) + 1) : ℕ) : ℚ)) := rfl
  rw [h2, h]
  have hk := key ((i : ℕ) + 1) ((j : ℕ) + 1) n (by omega) (by omega) (by omega)
  have hk' := congrArg (fun z : ℤ => (z : ℚ)) hk
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast] at hk'
  rw [hk', Matrix.one_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have : (i : ℕ) ≠ (j : ℕ) := fun h => hij (Fin.ext h)
    simp [hij, this]

theorem T_eq (n k : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ n) : T n k = ((g n k - g n (k + 1) : ℤ) : ℚ) := by
  unfold T
  rw [dif_pos ⟨h1, h2⟩, Matrix.inv_eq_left_inv (U_mul_M n)]
  unfold U
  have e1 : n - 1 + 1 = n := by omega
  have e2 : k - 1 + 1 = k := by omega
  have e3 : k - 1 + 2 = k + 1 := by omega
  simp only [e1, e2, e3]

/-- The number of changes of g n along 1..n+1. -/
noncomputable def cnt (n : ℕ) : ℕ := ((Finset.Icc 1 n).filter (fun k => g n k ≠ g n (k + 1))).card

theorem A123709_eq (n : ℕ) : A123709 n = cnt n := by
  unfold A123709 cnt
  congr 1
  apply Finset.filter_congr
  intro k hk
  rw [Finset.mem_Icc] at hk
  rw [T_eq n k hk.1 hk.2]
  simp [sub_eq_zero]

theorem g_self (n : ℕ) (hn : 1 ≤ n) : g n n = 1 := by
  unfold g
  rw [if_pos (dvd_refl n), Nat.div_self (by omega)]
  simp

theorem g_not_dvd (n k : ℕ) (h : ¬ k ∣ n) : g n k = 0 := by
  unfold g
  rw [if_neg h]

theorem g_quot (n q : ℕ) (hn : 1 ≤ n) (hq : q.Prime) (hqn : q ∣ n) : g n (n / q) = -1 := by
  unfold g
  rw [if_pos (Nat.div_dvd_of_dvd hqn), Nat.div_div_self hqn (by omega),
    ArithmeticFunction.moebius_apply_prime hq]

theorem exists_change (n b c : ℕ) (hbc : b ≤ c) (h : g n b ≠ g n c) :
    ∃ k, b ≤ k ∧ k < c ∧ g n k ≠ g n (k + 1) := by
  by_contra hcon
  push Not at hcon
  apply h
  have : ∀ d, b ≤ d → d ≤ c → g n b = g n d := by
    intro d hd
    induction d, hd using Nat.le_induction with
    | base => intro _; rfl
    | succ d hd ih =>
      intro hdc
      rw [ih (by omega)]
      exact hcon d hd (by omega)
  exact this c hbc le_rfl

theorem mem_changes (n k : ℕ) : k ∈ (Finset.Icc 1 n).filter (fun k => g n k ≠ g n (k + 1)) ↔
    (1 ≤ k ∧ k ≤ n) ∧ g n k ≠ g n (k + 1) := by
  rw [Finset.mem_filter, Finset.mem_Icc]

theorem cnt_le (n : ℕ) : cnt n ≤ n := by
  unfold cnt
  calc _ ≤ (Finset.Icc 1 n).card := Finset.card_filter_le _ _
    _ = n := by simp

theorem cnt_prime (p : ℕ) (hp : p.Prime) : cnt p ≤ 3 := by
  unfold cnt
  have hsub : (Finset.Icc 1 p).filter (fun k => g p k ≠ g p (k + 1)) ⊆ {1, p - 1, p} := by
    intro k hk
    rw [mem_changes] at hk
    obtain ⟨⟨h1, h2⟩, h3⟩ := hk
    have h2p := hp.two_le
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases hd : k ∣ p
    · rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega
    · by_cases hd' : k + 1 ∣ p
      · rcases (Nat.dvd_prime hp).mp hd' with h | h <;> omega
      · exact absurd (by rw [g_not_dvd p k hd, g_not_dvd p (k + 1) hd']) h3
  exact (Finset.card_le_card hsub).trans Finset.card_le_three

theorem card5 (x1 x2 x3 x4 x5 : ℕ) (h1 : x1 < x2) (h2 : x2 < x3) (h3 : x3 < x4) (h4 : x4 < x5) :
    ({x1, x2, x3, x4, x5} : Finset ℕ).card = 5 := by
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton]
  all_goals simp only [Finset.mem_insert, Finset.mem_singleton]
  all_goals omega

theorem card4 (x1 x2 x3 x4 : ℕ) (h1 : x1 < x2) (h2 : x2 < x3) (h3 : x3 < x4) :
    ({x1, x2, x3, x4} : Finset ℕ).card = 4 := by
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton]
  all_goals simp only [Finset.mem_insert, Finset.mem_singleton]
  all_goals omega

theorem cnt_composite (n q : ℕ) (hn : 1 ≤ n) (hq : q.Prime) (hqn : q ∣ n)
    (hqp : q ≠ n.minFac) (h6 : n ≠ 6) : 5 ≤ cnt n := by
  have hn1 : n ≠ 1 := by
    rintro rfl
    exact hq.one_lt.ne' (Nat.dvd_one.mp hqn)
  have hp : (n.minFac).Prime := Nat.minFac_prime hn1
  obtain ⟨a, ha⟩ := Nat.minFac_dvd n
  obtain ⟨b, hb⟩ := hqn
  generalize hpdef : n.minFac = p at *
  have hp2 := hp.two_le
  have hpq : p < q := by
    have : p ≤ q := by rw [← hpdef]; exact Nat.minFac_le_of_dvd hq.two_le ⟨b, hb⟩
    omega
  have hmin : ∀ c, 2 ≤ c → c ∣ n → p ≤ c := by
    intro c hc hcn
    rw [← hpdef]
    exact Nat.minFac_le_of_dvd hc hcn
  have hqa : q ∣ a := by
    have : q ∣ p * a := ⟨b, by omega⟩
    rcases (Nat.Prime.dvd_mul hq).mp this with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hq hp).mp h) (by omega)
    · exact h
  have ha0 : 1 ≤ a := by
    rcases Nat.eq_zero_or_pos a with h | h
    · subst h; omega
    · exact h
  have ha3 : 3 ≤ a := by
    have := Nat.le_of_dvd ha0 hqa
    omega
  have hb0 : 1 ≤ b := by
    rcases Nat.eq_zero_or_pos b with h | h
    · subst h; omega
    · exact h
  have hba : b < a := by
    by_contra hcon
    have : p * a < q * b := calc
      p * a < q * a := Nat.mul_lt_mul_of_pos_right hpq (by omega)
      _ ≤ q * b := Nat.mul_le_mul_left q (by omega)
    omega
  have hn2a : 2 * a ≤ n := by
    rw [ha]; exact Nat.mul_le_mul_right a hp2
  have hdivp : n / p = a := by rw [ha]; exact Nat.mul_div_cancel_left a (by omega)
  have hdivq : n / q = b := by rw [hb]; exact Nat.mul_div_cancel_left b (by omega)
  have gn : g n n = 1 := g_self n hn
  have gn1 : g n (n + 1) = 0 := by
    apply g_not_dvd
    intro h
    have := Nat.le_of_dvd (by omega) h
    omega
  -- Every proper divisor is at most a = n / p, since its cofactor is at least p.
  have gap (k : ℕ) (hak : a < k) (hkn : k < n) : g n k = 0 := by
    apply g_not_dvd
    rintro ⟨d, hd⟩
    have hd2 : 2 ≤ d := by
      by_contra! h
      interval_cases d <;> simp_all
    have hpd := hmin d hd2 ⟨k, hd.trans (Nat.mul_comm _ _)⟩
    have : n < n := calc
      n = p * a := ha
      _ < p * k := Nat.mul_lt_mul_of_pos_left hak hp.pos
      _ ≤ d * k := Nat.mul_le_mul_right k hpd
      _ = n := (Nat.mul_comm _ _).trans hd.symm
    exact (Nat.lt_irrefl n) this
  have gnm : g n (n - 1) = 0 := gap _ (by omega) (by omega)
  have ga : g n a = -1 := by
    have := g_quot n p hn hp ⟨a, ha⟩
    rwa [hdivp] at this
  have gb : g n b = -1 := by
    have := g_quot n q hn hq ⟨b, hb⟩
    rwa [hdivq] at this
  have ga1 : g n (a + 1) = 0 := gap _ (by omega) (by omega)
  have gam : g n (a - 1) = 0 := by
    apply g_not_dvd
    intro h
    have hcop : Nat.Coprime (a - 1) a := by
      have : Nat.Coprime (a - 1) (a - 1 + 1) := by simp
      rwa [Nat.sub_add_cancel ha0] at this
    rw [ha] at h
    have hdp : a - 1 ∣ p := hcop.dvd_of_dvd_mul_right h
    rcases (Nat.dvd_prime hp).mp hdp with h1 | h1
    · omega
    · have hap : a = p + 1 := by omega
      have h2n : 2 ∣ n := by
        rw [ha, hap]
        exact (Nat.even_mul_succ_self p).two_dvd
      have := hmin 2 le_rfl h2n
      have hp2' : p = 2 := by omega
      rw [hap, hp2'] at ha
      omega
  obtain ⟨k0, hk1, hk2, hk3⟩ := exists_change n b (a - 1) (by omega) (by rw [gb, gam]; decide)
  unfold cnt
  have hsub : ({k0, a - 1, a, n - 1, n} : Finset ℕ) ⊆
      (Finset.Icc 1 n).filter (fun k => g n k ≠ g n (k + 1)) := by
    intro k hk
    rw [mem_changes]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl
    · exact ⟨by omega, hk3⟩
    · refine ⟨by omega, ?_⟩
      rw [Nat.sub_add_cancel ha0, gam, ga]; decide
    · refine ⟨by omega, ?_⟩
      rw [ga, ga1]; decide
    · refine ⟨by omega, ?_⟩
      rw [Nat.sub_add_cancel hn, gnm, gn]; decide
    · refine ⟨by omega, ?_⟩
      rw [gn, gn1]; decide
  calc 5 = ({k0, a - 1, a, n - 1, n} : Finset ℕ).card :=
        (card5 k0 (a - 1) a (n - 1) n hk2 (by omega) (by omega) (by omega)).symm
    _ ≤ _ := Finset.card_le_card hsub

theorem g_prime_pow (p e k : ℕ) (hp : p.Prime) (he : 2 ≤ e) :
    g (p ^ e) k = if k = p ^ e then 1 else if k = p ^ (e - 1) then -1 else 0 := by
  have hp2 := hp.two_le
  have hinj := Nat.pow_right_injective hp2
  unfold g
  by_cases hk : k ∣ p ^ e
  · rw [if_pos hk]
    obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow hp).mp hk
    rw [Nat.pow_div hi (by omega)]
    by_cases h0 : i = e
    · subst h0; simp
    · have hne : p ^ i ≠ p ^ e := fun h => h0 (hinj h)
      rw [if_neg hne, ArithmeticFunction.moebius_apply_prime_pow hp (by omega)]
      by_cases h1 : e - i = 1
      · have : i = e - 1 := by omega
        subst this
        simp [h1]
      · have hne' : p ^ i ≠ p ^ (e - 1) := fun h => h1 (by have := hinj h; omega)
        rw [if_neg h1, if_neg hne']
  · rw [if_neg hk]
    have h1 : k ≠ p ^ e := by
      rintro rfl; exact hk (dvd_refl _)
    have h2 : k ≠ p ^ (e - 1) := by
      rintro rfl; exact hk (pow_dvd_pow p (by omega))
    rw [if_neg h1, if_neg h2]

theorem cnt_prime_pow (p e : ℕ) (hp : p.Prime) (he : 2 ≤ e) : cnt (p ^ e) = 4 := by
  have hp2 := hp.two_le
  have hq2 : 2 ≤ p ^ (e - 1) := by
    calc 2 ≤ p := hp2
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ (e - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hnq : 2 * p ^ (e - 1) ≤ p ^ e := by
    have : p ^ e = p * p ^ (e - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    rw [this]
    exact Nat.mul_le_mul_right _ hp2
  unfold cnt
  generalize hq : p ^ (e - 1) = q at *
  have hset : (Finset.Icc 1 (p ^ e)).filter (fun k => g (p ^ e) k ≠ g (p ^ e) (k + 1)) =
      {q - 1, q, p ^ e - 1, p ^ e} := by
    ext k
    rw [mem_changes, g_prime_pow p e k hp he, g_prime_pow p e (k + 1) hp he, hq]
    generalize p ^ e = n at *
    simp only [Finset.mem_insert, Finset.mem_singleton]
    split_ifs <;> omega
  rw [hset]
  exact card4 _ _ _ _ (by omega) (by omega) (by omega)

/-- The exceptional row has changes exactly at positions 1, 3, 5 and 6. -/
theorem cnt_six : cnt 6 = 4 := by
  have changes : (Finset.Icc 1 6).filter (fun k => g 6 k ≠ g 6 (k + 1)) = {1, 3, 5, 6} := by
    decide +kernel
  unfold cnt
  rw [changes]
  rfl

/-- The proper prime powers. -/
def PP (k : ℕ) : Prop := ∃ p m : ℕ, p.Prime ∧ 2 ≤ m ∧ k = p ^ m

theorem cnt_four_iff (n : ℕ) : cnt n = 4 ↔ (n = 6 ∨ PP n) := by
  constructor
  · intro h
    by_contra hcon
    push Not at hcon
    obtain ⟨h6, hpp⟩ := hcon
    have hn4 : 4 ≤ n := by
      have := cnt_le n
      omega
    have hnp : ¬ n.Prime := by
      intro hp
      have := cnt_prime n hp
      omega
    have hex : ∃ q, q.Prime ∧ q ∣ n ∧ q ≠ n.minFac := by
      by_contra hcon
      push Not at hcon
      have hpow := Nat.eq_prime_pow_of_unique_prime_dvd (n := n) (p := n.minFac) (by omega)
        (fun {d} hd hdn => hcon d hd hdn)
      have hmp : (n.minFac).Prime := Nat.minFac_prime (by omega)
      by_cases hl : 2 ≤ n.primeFactorsList.length
      · exact hpp ⟨n.minFac, _, hmp, hl, hpow⟩
      · have : n.primeFactorsList.length = 0 ∨ n.primeFactorsList.length = 1 := by omega
        rcases this with h0 | h1
        · rw [h0, pow_zero] at hpow
          omega
        · rw [h1, pow_one] at hpow
          rw [hpow] at hnp
          exact hnp hmp
    obtain ⟨q, hq, hqn, hqp⟩ := hex
    have := cnt_composite n q (by omega) hq hqn hqp h6
    omega
  · rintro (rfl | ⟨p, e, hp, he, rfl⟩)
    · exact cnt_six
    · exact cnt_prime_pow p e hp he

theorem pp_small (k : ℕ) (hk : k < 8) : PP k ↔ k = 4 := by
  constructor
  · rintro ⟨p, e, hp, he, rfl⟩
    obtain rfl | hp' := eq_or_lt_of_le hp.two_le
    · obtain rfl | he' := eq_or_lt_of_le he
      · rfl
      · have := Nat.pow_le_pow_right (by decide : 0 < 2) he'
        omega
    · have : 3 ^ 2 ≤ p ^ e :=
        (Nat.pow_le_pow_left hp' 2).trans (Nat.pow_le_pow_right hp.pos he)
      omega
  · rintro rfl
    exact ⟨2, 2, Nat.prime_two, le_rfl, by norm_num⟩

theorem nth_eq (A B : ℕ → Prop) (hA : ∀ k, A k ↔ (k = 6 ∨ PP k)) (hB : ∀ k, B k ↔ (k = 1 ∨ PP k))
    (m : ℕ) (hm : 2 ≤ m) : Nat.nth A m = Nat.nth B m := by
  classical
  have hsmall : Nat.count A 7 = 2 ∧ Nat.count B 7 = 2 := by
    norm_num [Nat.count, List.range_succ, hA, hB, pp_small]
  have tail (k : ℕ) (hk : 7 ≤ k) : A k ↔ B k := by
    simp [hA, hB, show k ≠ 6 by omega, show k ≠ 1 by omega]
  have hcount (x : ℕ) (hx : 7 ≤ x) : Nat.count A x = Nat.count B x := by
    induction x, hx using Nat.le_induction with
    | base => omega
    | succ x hx ih => simp only [Nat.count_succ, ih, tail x hx]
  have hinf : (Set.ofPred A).Infinite := by
    apply Set.infinite_of_injective_forall_mem (f := fun e : ℕ => 2 ^ (e + 2))
    · exact (Nat.pow_right_injective (le_refl 2)).comp (add_left_injective 2)
    · intro e
      exact (hA _).mpr (Or.inr ⟨2, e + 2, Nat.prime_two, by omega, rfl⟩)
  let x := Nat.nth A m
  have hx : 7 ≤ x := (Nat.count_le_iff_le_nth hinf).mp (by omega)
  have hBx := (tail x hx).mp (Nat.nth_mem_of_infinite hinf m)
  calc
    x = Nat.nth B (Nat.count B x) := (Nat.nth_count hBx).symm
    _ = _ := by rw [← hcount x hx, Nat.count_nth_of_infinite hinf]

theorem main' : ∀ n : ℕ, 2 < n → a n = A025475 n := by
  intro n hn
  unfold a A025475
  apply nth_eq _ _ _ _ (n - 1) (by omega)
  · intro k
    rw [A123709_eq, cnt_four_iff]
  · intro k
    rfl

end A123710Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a123710.main := A123710Proof.main'
