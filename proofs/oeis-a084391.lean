import OMAStatements.S_oeis_a084391

-- Problem: A084391: For n>3, a(n) = smallest number divisible by exactly n-2 previous terms; a(n)=n for n<=3.
-- Upstream: formal-conjectures statements/oeis-a084391.lean:0 (declaration OMA.S_oeis_a084391.main)
-- Credit: @timlantin (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
--
-- Proof idea. Put u = 6^k and N = 4k + 4. By induction on k: a(N) = 4u, every earlier term
-- divides 6u and is smaller than 4u, and some earlier term equals 3u. A candidate m for a later
-- term misses exactly one previous term, so of any two previous terms it is divisible by at
-- least one. Applied to the terms 3u, 4u, 6u, 18u, 12u this forces a(N+1..N+4) = 6u, 18u, 12u,
-- 24u: each smaller m is a multiple of 3u, 4u or 6u, hence either a previous term or (m = 12u at
-- step N+2) divisible by every previous term. So a(n+4) = 6 a(n) for n >= 4, and the g.f.
-- identity follows by comparing coefficients.

namespace OMA.P084391
open OMA.S_oeis_a084391

lemma card_iff (n : ℕ) (hn : 2 ≤ n) (f : ℕ → ℕ) (m : ℕ) :
    (Finset.univ.filter (fun i : Fin n => 1 ≤ i.1 ∧ f i.1 ∣ m)).card = n - 2 ↔
      ∃ i0, 1 ≤ i0 ∧ i0 < n ∧ ¬ f i0 ∣ m ∧ ∀ i, 1 ≤ i → i < n → i ≠ i0 → f i ∣ m := by
  have e1 : (Finset.univ.filter (fun i : Fin n => 1 ≤ i.1 ∧ f i.1 ∣ m)).card
      = ((Finset.Ico 1 n).filter (fun i => f i ∣ m)).card := by
    rw [← Finset.card_map Fin.valEmbedding]
    congr 1
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico,
      Fin.valEmbedding_apply]
    constructor
    · rintro ⟨i, ⟨h1, h2⟩, rfl⟩
      exact ⟨⟨h1, i.2⟩, h2⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨x, h2⟩, ⟨h1, h3⟩, rfl⟩
  have e2 := Finset.card_filter_add_card_filter_not (s := Finset.Ico 1 n)
    (fun i => f i ∣ m)
  rw [Nat.card_Ico] at e2
  rw [e1]
  have e3 : ((Finset.Ico 1 n).filter (fun i => f i ∣ m)).card = n - 2 ↔
      ((Finset.Ico 1 n).filter (fun i => ¬ f i ∣ m)).card = 1 := by omega
  rw [e3, Finset.card_eq_one]
  constructor
  · rintro ⟨i0, h⟩
    have hi0 : i0 ∈ (Finset.Ico 1 n).filter (fun i => ¬ f i ∣ m) := by
      rw [h]; exact Finset.mem_singleton_self i0
    rw [Finset.mem_filter, Finset.mem_Ico] at hi0
    refine ⟨i0, hi0.1.1, hi0.1.2, hi0.2, ?_⟩
    intro i h1 h2 hne
    by_contra hd
    have : i ∈ (Finset.Ico 1 n).filter (fun i => ¬ f i ∣ m) := by
      rw [Finset.mem_filter, Finset.mem_Ico]; exact ⟨⟨h1, h2⟩, hd⟩
    rw [h, Finset.mem_singleton] at this
    exact hne this
  · rintro ⟨i0, h1, h2, h3, h4⟩
    refine ⟨i0, ?_⟩
    ext i
    rw [Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨a1, a2⟩, a3⟩
      by_contra hne
      exact a3 (h4 i a1 a2 hne)
    · rintro rfl
      exact ⟨⟨h1, h2⟩, h3⟩

lemma a_small (n : ℕ) (h : n ≤ 3) : a n = n := by
  rw [a.eq_1, if_pos h]

/-- Criterion for the value of `a n`, `n > 3`. -/
lemma a_eq (n T : ℕ) (hn : 3 < n) (hT : 0 < T)
    (hne : ∀ i, 1 ≤ i → i < n → a i ≠ T)
    (hex : ∃ i0, 1 ≤ i0 ∧ i0 < n ∧ ¬ a i0 ∣ T ∧ ∀ i, 1 ≤ i → i < n → i ≠ i0 → a i ∣ T)
    (hmin : ∀ m, 0 < m → m < T → (∀ i, 1 ≤ i → i < n → a i ≠ m) →
      (∀ i j, 1 ≤ i → i < n → 1 ≤ j → j < n → i ≠ j → a i ∣ m ∨ a j ∣ m) →
      (∃ i0, 1 ≤ i0 ∧ i0 < n ∧ ¬ a i0 ∣ m) → False) :
    a n = T := by
  rw [a.eq_1, if_neg (by omega)]
  apply IsLeast.csInf_eq
  constructor
  · exact ⟨hT, fun i hi => hne i.1 hi i.2, (card_iff n (by omega) a T).2 hex⟩
  · rintro m ⟨hpos, hm1, hm2⟩
    by_contra hlt
    obtain ⟨i0, h1, h2, h3, h4⟩ := (card_iff n (by omega) a m).1 hm2
    refine hmin m hpos (by omega) (fun i hi hi' => hm1 ⟨i, hi'⟩ hi) ?_ ⟨i0, h1, h2, h3⟩
    intro i j hi hi' hj hj' hij
    by_cases h : i = i0
    · right; exact h4 j hj hj' (by omega)
    · left; exact h4 i hi hi' h

lemma a_four : a 4 = 4 := by
  have h1 := a_small 1 (by norm_num)
  have h2 := a_small 2 (by norm_num)
  have h3 := a_small 3 (by norm_num)
  apply a_eq 4 4 (by norm_num) (by norm_num)
  · intro i hi hi'
    rw [a_small i (by omega)]; omega
  · refine ⟨3, by norm_num, by norm_num, by rw [h3]; norm_num, ?_⟩
    intro i hi hi' hne
    have : i = 1 ∨ i = 2 := by omega
    rcases this with h | h <;> rw [h, a_small _ (by norm_num)] <;> norm_num
  · intro m hm hm' hne _ _
    exact hne m hm (by omega) (a_small m (by omega))

lemma mul_cases (d u m B : ℕ) (_hu : 0 < u) (hm : 0 < m) (hd : d * u ∣ m) (hB : m < d * B * u) :
    ∃ c, 0 < c ∧ c < B ∧ m = d * c * u := by
  obtain ⟨c, rfl⟩ := hd
  refine ⟨c, Nat.pos_of_ne_zero (by rintro rfl; simp at hm), ?_, by ring⟩
  by_contra h
  rw [not_lt] at h
  have : d * B * u ≤ d * u * c := by
    calc d * B * u = d * u * B := by ring
      _ ≤ d * u * c := Nat.mul_le_mul_left _ h
  omega

lemma six_of (u m : ℕ) (hu : 0 < u) (h3 : 3 * u ∣ m) (h4 : 4 * u ∣ m) : 6 * u ∣ m := by
  obtain ⟨c, rfl⟩ := h3
  obtain ⟨d, hd⟩ := h4
  have : 3 * c = 4 * d := by
    apply Nat.eq_of_mul_eq_mul_left hu
    calc u * (3 * c) = 3 * u * c := by ring
      _ = 4 * u * d := hd
      _ = u * (4 * d) := by ring
  obtain ⟨e, rfl⟩ : 2 ∣ c := by omega
  exact ⟨e, by ring⟩

lemma step (N u : ℕ) (hN : 4 ≤ N) (hu : 0 < u) (hN4 : a N = 4 * u)
    (hprev : ∀ i, 1 ≤ i → i < N → a i ∣ 6 * u ∧ a i < 4 * u)
    (hj : ∃ j, 1 ≤ j ∧ j < N ∧ a j = 3 * u) :
    a (N + 1) = 6 * u ∧ a (N + 2) = 18 * u ∧ a (N + 3) = 12 * u ∧ a (N + 4) = 24 * u := by
  obtain ⟨j, hj1, hj2, hj3⟩ := hj
  have d4_6 : ¬ 4 * u ∣ 6 * u := by rw [Nat.mul_dvd_mul_iff_right hu]; norm_num
  have d4_18 : ¬ 4 * u ∣ 18 * u := by rw [Nat.mul_dvd_mul_iff_right hu]; norm_num
  have d18_12 : ¬ 18 * u ∣ 12 * u := by rw [Nat.mul_dvd_mul_iff_right hu]; norm_num
  have d18_24 : ¬ 18 * u ∣ 24 * u := by rw [Nat.mul_dvd_mul_iff_right hu]; norm_num
  -- a (N+1)
  have A1 : a (N + 1) = 6 * u := by
    apply a_eq _ _ (by omega) (by omega)
    · intro i hi hi'
      rcases (by omega : i < N ∨ i = N) with h | h
      · have := (hprev i hi h).2; omega
      · rw [h, hN4]; omega
    · refine ⟨N, by omega, by omega, by rw [hN4]; exact d4_6, ?_⟩
      intro i hi hi' hne
      exact (hprev i hi (by omega)).1
    · intro m hm hm' hne hpair _
      rcases hpair j N hj1 (by omega) (by omega) (by omega) (by omega) with h | h
      · rw [hj3] at h
        obtain ⟨c, c1, c2, rfl⟩ := mul_cases 3 u m 2 hu hm h (by omega)
        interval_cases c
        exact hne j hj1 (by omega) (by rw [hj3])
      · rw [hN4] at h
        obtain ⟨c, c1, c2, rfl⟩ := mul_cases 4 u m 2 hu hm h (by omega)
        interval_cases c
        exact hne N (by omega) (by omega) (by rw [hN4])
  have A2 : a (N + 2) = 18 * u := by
    apply a_eq _ _ (by omega) (by omega)
    · intro i hi hi'
      rcases (by omega : i < N ∨ i = N ∨ i = N + 1) with h | h | h
      · have := (hprev i hi h).2; omega
      · rw [h, hN4]; omega
      · rw [h, A1]; omega
    · refine ⟨N, by omega, by omega, by rw [hN4]; exact d4_18, ?_⟩
      intro i hi hi' hne
      rcases (by omega : i < N ∨ i = N + 1) with h | h
      · exact (hprev i hi h).1.trans ⟨3, by ring⟩
      · rw [h, A1]; exact ⟨3, by ring⟩
    · intro m hm hm' hne hpair hnd
      have h6 : 6 * u ∣ m := by
        by_contra h6
        have ha : 3 * u ∣ m := by
          rcases hpair j (N + 1) hj1 (by omega) (by omega) (by omega) (by omega) with h | h
          · rw [hj3] at h; exact h
          · rw [A1] at h; exact absurd h h6
        have hb : 4 * u ∣ m := by
          rcases hpair N (N + 1) (by omega) (by omega) (by omega) (by omega) (by omega) with h | h
          · rw [hN4] at h; exact h
          · rw [A1] at h; exact absurd h h6
        exact h6 (six_of u m hu ha hb)
      obtain ⟨c, c1, c2, rfl⟩ := mul_cases 6 u m 3 hu hm h6 (by omega)
      interval_cases c
      · exact hne (N + 1) (by omega) (by omega) (by rw [A1])
      · obtain ⟨i0, h1, h2, h3⟩ := hnd
        apply h3
        rcases (by omega : i0 < N ∨ i0 = N ∨ i0 = N + 1) with h | h | h
        · exact (hprev i0 h1 h).1.trans ⟨2, by ring⟩
        · rw [h, hN4]; exact ⟨3, by ring⟩
        · rw [h, A1]; exact ⟨2, by ring⟩
  have A3 : a (N + 3) = 12 * u := by
    apply a_eq _ _ (by omega) (by omega)
    · intro i hi hi'
      rcases (by omega : i < N ∨ i = N ∨ i = N + 1 ∨ i = N + 2) with h | h | h | h
      · have := (hprev i hi h).2; omega
      · rw [h, hN4]; omega
      · rw [h, A1]; omega
      · rw [h, A2]; omega
    · refine ⟨N + 2, by omega, by omega, by rw [A2]; exact d18_12, ?_⟩
      intro i hi hi' hne
      rcases (by omega : i < N ∨ i = N ∨ i = N + 1) with h | h | h
      · exact (hprev i hi h).1.trans ⟨2, by ring⟩
      · rw [h, hN4]; exact ⟨3, by ring⟩
      · rw [h, A1]; exact ⟨2, by ring⟩
    · intro m hm hm' hne hpair _
      have h6 : 6 * u ∣ m := by
        rcases hpair (N + 1) (N + 2) (by omega) (by omega) (by omega) (by omega) (by omega)
          with h | h
        · rw [A1] at h; exact h
        · rw [A2] at h; exact Dvd.dvd.trans ⟨3, by ring⟩ h
      obtain ⟨c, c1, c2, rfl⟩ := mul_cases 6 u m 2 hu hm h6 (by omega)
      interval_cases c
      exact hne (N + 1) (by omega) (by omega) (by rw [A1])
  have A4 : a (N + 4) = 24 * u := by
    apply a_eq _ _ (by omega) (by omega)
    · intro i hi hi'
      rcases (by omega : i < N ∨ i = N ∨ i = N + 1 ∨ i = N + 2 ∨ i = N + 3) with h | h | h | h | h
      · have := (hprev i hi h).2; omega
      · rw [h, hN4]; omega
      · rw [h, A1]; omega
      · rw [h, A2]; omega
      · rw [h, A3]; omega
    · refine ⟨N + 2, by omega, by omega, by rw [A2]; exact d18_24, ?_⟩
      intro i hi hi' hne
      rcases (by omega : i < N ∨ i = N ∨ i = N + 1 ∨ i = N + 3) with h | h | h | h
      · exact (hprev i hi h).1.trans ⟨4, by ring⟩
      · rw [h, hN4]; exact ⟨6, by ring⟩
      · rw [h, A1]; exact ⟨4, by ring⟩
      · rw [h, A3]; exact ⟨2, by ring⟩
    · intro m hm hm' hne hpair _
      have h6 : 6 * u ∣ m := by
        rcases hpair (N + 2) (N + 3) (by omega) (by omega) (by omega) (by omega) (by omega)
          with h | h
        · rw [A2] at h; exact Dvd.dvd.trans ⟨3, by ring⟩ h
        · rw [A3] at h; exact Dvd.dvd.trans ⟨2, by ring⟩ h
      obtain ⟨c, c1, c2, rfl⟩ := mul_cases 6 u m 4 hu hm h6 (by omega)
      interval_cases c
      · exact hne (N + 1) (by omega) (by omega) (by rw [A1])
      · exact hne (N + 3) (by omega) (by omega) (by rw [A3])
      · exact hne (N + 2) (by omega) (by omega) (by rw [A2])
  exact ⟨A1, A2, A3, A4⟩

/-- The invariant at the end of block `k`. -/
lemma inv (k : ℕ) : a (4 * k + 4) = 4 * 6 ^ k ∧
    (∀ i, 1 ≤ i → i < 4 * k + 4 → a i ∣ 6 * 6 ^ k ∧ a i < 4 * 6 ^ k) ∧
    ∃ j, 1 ≤ j ∧ j < 4 * k + 4 ∧ a j = 3 * 6 ^ k := by
  induction k with
  | zero =>
    refine ⟨by simpa using a_four, ?_, 3, by norm_num, by norm_num, by simpa using a_small 3 (by norm_num)⟩
    intro i hi hi'
    rw [a_small i (by omega)]
    have : i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases this with h | h | h <;> rw [h] <;> norm_num
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have hu : 0 < 6 ^ k := by positivity
    obtain ⟨A1, A2, A3, A4⟩ := step (4 * k + 4) (6 ^ k) (by omega) hu h1 h2 h3
    have e : 4 * (k + 1) + 4 = 4 * k + 4 + 4 := by ring
    have p : 6 ^ (k + 1) = 6 * 6 ^ k := by ring
    rw [e, p]
    refine ⟨by rw [A4]; ring, ?_, 4 * k + 4 + 2, by omega, by omega, by rw [A2]; ring⟩
    intro i hi hi'
    rcases (by omega : i < 4 * k + 4 ∨ i = 4 * k + 4 ∨ i = 4 * k + 4 + 1 ∨ i = 4 * k + 4 + 2 ∨
      i = 4 * k + 4 + 3) with h | h | h | h | h
    · exact ⟨(h2 i hi h).1.trans ⟨6, by ring⟩, by have := (h2 i hi h).2; omega⟩
    · rw [h, h1]; exact ⟨⟨9, by ring⟩, by omega⟩
    · rw [h, A1]; exact ⟨⟨6, by ring⟩, by omega⟩
    · rw [h, A2]; exact ⟨⟨2, by ring⟩, by omega⟩
    · rw [h, A3]; exact ⟨⟨3, by ring⟩, by omega⟩

lemma block (k : ℕ) : a (4 * k + 4) = 4 * 6 ^ k ∧ a (4 * k + 5) = 6 * 6 ^ k ∧
    a (4 * k + 6) = 18 * 6 ^ k ∧ a (4 * k + 7) = 12 * 6 ^ k := by
  obtain ⟨h1, h2, h3⟩ := inv k
  obtain ⟨A1, A2, A3, A4⟩ := step (4 * k + 4) (6 ^ k) (by omega) (by positivity) h1 h2 h3
  exact ⟨h1, A1, A2, A3⟩

lemma rec6 (n : ℕ) (hn : 4 ≤ n) : a (n + 4) = 6 * a n := by
  obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 4 ∧ n = 4 * k + 4 + r := ⟨(n - 4) / 4, (n - 4) % 4, by omega, by omega⟩
  obtain ⟨b0, b1, b2, b3⟩ := block k
  obtain ⟨c0, c1, c2, c3⟩ := block (k + 1)
  have p : 6 ^ (k + 1) = 6 * 6 ^ k := by ring
  rw [p] at c0 c1 c2 c3
  interval_cases r
  · rw [show 4 * k + 4 + 0 + 4 = 4 * (k + 1) + 4 by ring, c0, show 4 * k + 4 + 0 = 4 * k + 4 by ring, b0]; ring
  · rw [show 4 * k + 4 + 1 + 4 = 4 * (k + 1) + 5 by ring, c1, show 4 * k + 4 + 1 = 4 * k + 5 by ring, b1]
  · rw [show 4 * k + 4 + 2 + 4 = 4 * (k + 1) + 6 by ring, c2, show 4 * k + 4 + 2 = 4 * k + 6 by ring, b2]; ring
  · rw [show 4 * k + 4 + 3 + 4 = 4 * (k + 1) + 7 by ring, c3, show 4 * k + 4 + 3 = 4 * k + 7 by ring, b3]; ring

end OMA.P084391

theorem OMA.solution : type_of% @OMA.S_oeis_a084391.main := by
  have hrec := OMA.P084391.rec6
  obtain ⟨b0, b1, b2, b3⟩ := OMA.P084391.block 0
  have s0 := OMA.P084391.a_small 0 (by norm_num)
  have s1 := OMA.P084391.a_small 1 (by norm_num)
  have s2 := OMA.P084391.a_small 2 (by norm_num)
  have s3 := OMA.P084391.a_small 3 (by norm_num)
  norm_num at b0 b1 b2 b3
  have e2 : (2 : PowerSeries ℤ) = PowerSeries.C (2 : ℤ) := (map_ofNat PowerSeries.C 2).symm
  have e3 : (3 : PowerSeries ℤ) = PowerSeries.C (3 : ℤ) := (map_ofNat PowerSeries.C 3).symm
  have e4 : (4 : PowerSeries ℤ) = PowerSeries.C (4 : ℤ) := (map_ofNat PowerSeries.C 4).symm
  have e6 : (6 : PowerSeries ℤ) = PowerSeries.C (6 : ℤ) := (map_ofNat PowerSeries.C 6).symm
  have hL : (PowerSeries.mk fun n => (OMA.S_oeis_a084391.a n : ℤ)) * (1 - 6 * PowerSeries.X ^ 4)
      = (PowerSeries.mk fun n => (OMA.S_oeis_a084391.a n : ℤ))
        - PowerSeries.C (6 : ℤ) * ((PowerSeries.mk fun n => (OMA.S_oeis_a084391.a n : ℤ))
          * PowerSeries.X ^ 4) := by
    rw [← e6]; ring
  have hR : -(PowerSeries.X * (6 * PowerSeries.X ^ 6 - 6 * PowerSeries.X ^ 5
      - 4 * PowerSeries.X ^ 3 - 3 * PowerSeries.X ^ 2 - 2 * PowerSeries.X - 1) : PowerSeries ℤ)
      = PowerSeries.X + PowerSeries.C (2 : ℤ) * PowerSeries.X ^ 2
        + PowerSeries.C (3 : ℤ) * PowerSeries.X ^ 3 + PowerSeries.C (4 : ℤ) * PowerSeries.X ^ 4
        + PowerSeries.C (6 : ℤ) * PowerSeries.X ^ 6 - PowerSeries.C (6 : ℤ) * PowerSeries.X ^ 7 := by
    rw [← e2, ← e3, ← e4, ← e6]; ring
  rw [hL, hR]
  ext n
  simp only [map_sub, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow',
    PowerSeries.coeff_X, PowerSeries.coeff_mk, PowerSeries.coeff_C]
  rcases Nat.lt_or_ge n 8 with h | h
  · interval_cases n <;> simp [s0, s1, s2, s3, b0, b1, b2, b3]
  · have h4 := hrec (n - 4) (by omega)
    rw [show n - 4 + 4 = n by omega] at h4
    have h4z : ((OMA.S_oeis_a084391.a n : ℕ) : ℤ) = 6 * (OMA.S_oeis_a084391.a (n - 4) : ℤ) := by
      rw [h4]; push_cast; ring
    split_ifs <;> omega
