import OMAStatements.S_oeis_a267824

-- Reduction oeis-a267824.R1 of A267824: Composite numbers n such that binomial(2n-1, n-1) == 1 (mod n^2).
-- Credit: @julianibarz
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a267824_R1

-- Known theorem (Kazandzidis 1968; McIntosh 1995, Acta Arith. 71, p. 385; Granville 1997):
-- For every prime p >= 5, binomial(2p^2 - 1, p^2 - 1) == binomial(2p - 1, p - 1) (mod p^6).
def H1 : Prop :=
  ∀ p : ℕ, Nat.Prime p → 5 ≤ p →
    (2 * p ^ 2 - 1).choose (p ^ 2 - 1) ≡ (2 * p - 1).choose (p - 1) [MOD p ^ 6]

-- Open subproblem (strictly weaker than McIntosh 1995, p. 385, who conjectured no prime p
-- satisfies binomial(2p - 1, p - 1) == 1 (mod p^5); logically necessary for A267824 since
-- any counterexample p >= 5 would make n = p^3 a composite solution via H1):
-- No prime p >= 5 satisfies binomial(2p - 1, p - 1) == 1 (mod p^6).
def H2 : Prop :=
  ∀ p : ℕ, Nat.Prime p → 5 ≤ p → ¬ ((2 * p - 1).choose (p - 1) ≡ 1 [MOD p ^ 6])

-- Open subproblem (converse of Babbage's congruence for odd composites with at least two
-- distinct prime factors; disjointness of A267824 from non-prime-powers such as A228562):
-- No odd integer n > 1 that is not a prime power satisfies binomial(2n - 1, n - 1) == 1 (mod n^2).
def H3 : Prop :=
  ∀ n : ℕ, 1 < n → Odd n → ¬ IsPrimePow n → ¬ ((2 * n - 1).choose (n - 1) ≡ 1 [MOD n ^ 2])

lemma prod_Ico_eq_factorial (n : ℕ) (hn : 1 ≤ n) :
    ∏ j ∈ Finset.Ico 1 n, j = (n - 1).factorial := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp
    | succ m =>
      rw [Nat.add_sub_cancel]
      rw [Finset.prod_Ico_succ_top (by omega : 1 ≤ m + 1)]
      rw [ih (by omega), Nat.add_sub_cancel, Nat.factorial_succ, mul_comm]

lemma factorial_mul_prod_Ico_add (n : ℕ) (hn : 1 ≤ n) :
    n.factorial * ∏ j ∈ Finset.Ico 1 n, (n + j) = (2 * n - 1).factorial := by
  have hgen : ∀ m : ℕ, n.factorial * ∏ j ∈ Finset.Ico 1 (m + 1), (n + j) = (n + m).factorial := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_Ico_succ_top (by omega : 1 ≤ m + 1), ← mul_assoc, ih]
      rw [show n + (m + 1) = (n + m) + 1 by omega, Nat.factorial_succ, mul_comm]
  have h := hgen (n - 1)
  rw [show n - 1 + 1 = n by omega, show n + (n - 1) = 2 * n - 1 by omega] at h
  exact h

lemma prod_Ico_mul_choose (n : ℕ) (hn : 1 ≤ n) :
    (∏ j ∈ Finset.Ico 1 n, j) * (2 * n - 1).choose (n - 1) =
      ∏ j ∈ Finset.Ico 1 n, (n + j) := by
  have hfac : (2 * n - 1).choose (n - 1) * ((n - 1).factorial * n.factorial) =
      (2 * n - 1).factorial := by
    have h1 := Nat.choose_mul_factorial_mul_factorial (show n - 1 ≤ 2 * n - 1 by omega)
    rw [show 2 * n - 1 - (n - 1) = n by omega] at h1
    linarith
  have hmul : n.factorial * ((∏ j ∈ Finset.Ico 1 n, j) * (2 * n - 1).choose (n - 1)) =
      n.factorial * ∏ j ∈ Finset.Ico 1 n, (n + j) := by
    rw [factorial_mul_prod_Ico_add n hn, prod_Ico_eq_factorial n hn]
    linarith
  exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos n) hmul

lemma prod_filter_dvd_Ico (a p : ℕ) (hp : 1 ≤ p) (f : ℕ → ℕ) :
    ∏ j ∈ (Finset.Ico 1 (a * p)).filter (fun j => p ∣ j), f j =
      ∏ i ∈ Finset.Ico 1 a, f (i * p) := by
  symm
  refine Finset.prod_bij (fun i _ => i * p) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_Ico, Finset.mem_filter] at hi ⊢
    refine ⟨⟨?_, ?_⟩, dvd_mul_left p i⟩
    · exact Nat.mul_pos hi.1 hp
    · exact Nat.mul_lt_mul_of_pos_right hi.2 hp
  · intro i₁ _ i₂ _ h
    exact Nat.eq_of_mul_eq_mul_right hp h
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_Ico] at hj
    obtain ⟨⟨hj1, hja⟩, ⟨i, rfl⟩⟩ := hj
    refine ⟨i, ?_, mul_comm i p⟩
    simp only [Finset.mem_Ico]
    constructor
    · by_contra h0
      have hi0 : i = 0 := by omega
      subst hi0
      omega
    · exact Nat.lt_of_mul_lt_mul_left (show p * i < p * a by linarith)
  · intro i _
    rfl

lemma choose_mul_step_identity (a p : ℕ) (ha : 1 ≤ a) (hp : 1 ≤ p) :
    (∏ j ∈ (Finset.Ico 1 (a * p)).filter (fun j => ¬ p ∣ j), j) *
        (2 * (a * p) - 1).choose (a * p - 1) =
      (2 * a - 1).choose (a - 1) *
        ∏ j ∈ (Finset.Ico 1 (a * p)).filter (fun j => ¬ p ∣ j), (a * p + j) := by
  have hap : 1 ≤ a * p := Nat.mul_pos ha hp
  have h1 := prod_Ico_mul_choose (a * p) hap
  rw [← Finset.prod_filter_mul_prod_filter_not (Finset.Ico 1 (a * p)) (fun j => p ∣ j) (fun j => j)] at h1
  rw [← Finset.prod_filter_mul_prod_filter_not (Finset.Ico 1 (a * p)) (fun j => p ∣ j) (fun j => a * p + j)] at h1
  rw [prod_filter_dvd_Ico a p hp (fun j => j)] at h1
  rw [prod_filter_dvd_Ico a p hp (fun j => a * p + j)] at h1
  have hL : ∏ i ∈ Finset.Ico 1 a, (i * p) = (∏ i ∈ Finset.Ico 1 a, i) * p ^ (a - 1) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Ico]
  have hR : ∏ i ∈ Finset.Ico 1 a, (a * p + i * p) =
      (∏ i ∈ Finset.Ico 1 a, (a + i)) * p ^ (a - 1) := by
    have heq : ∀ i ∈ Finset.Ico 1 a, a * p + i * p = (a + i) * p := fun i _ => by ring
    rw [Finset.prod_congr rfl heq, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Ico]
  rw [hL, hR, ← prod_Ico_mul_choose a ha] at h1
  have hCpos : 0 < (∏ i ∈ Finset.Ico 1 a, i) * p ^ (a - 1) := by
    rw [prod_Ico_eq_factorial a ha]
    exact Nat.mul_pos (Nat.factorial_pos _) (Nat.pow_pos hp)
  apply Nat.eq_of_mul_eq_mul_left hCpos
  calc ((∏ i ∈ Finset.Ico 1 a, i) * p ^ (a - 1)) *
        ((∏ j ∈ (Finset.Ico 1 (a * p)).filter (fun j => ¬ p ∣ j), j) *
          (2 * (a * p) - 1).choose (a * p - 1))
      = ((∏ i ∈ Finset.Ico 1 a, i) * p ^ (a - 1) *
          ∏ j ∈ (Finset.Ico 1 (a * p)).filter (fun j => ¬ p ∣ j), j) *
          (2 * (a * p) - 1).choose (a * p - 1) := by ring
    _ = (∏ i ∈ Finset.Ico 1 a, i) * (2 * a - 1).choose (a - 1) * p ^ (a - 1) *
          ∏ j ∈ (Finset.Ico 1 (a * p)).filter (fun j => ¬ p ∣ j), (a * p + j) := h1
    _ = ((∏ i ∈ Finset.Ico 1 a, i) * p ^ (a - 1)) *
        ((2 * a - 1).choose (a - 1) *
          ∏ j ∈ (Finset.Ico 1 (a * p)).filter (fun j => ¬ p ∣ j), (a * p + j)) := by ring

lemma prod_modEq_of_forall {α : Type*} (s : Finset α) (f g : α → ℕ) (m : ℕ)
    (h : ∀ x ∈ s, f x ≡ g x [MOD m]) :
    (∏ x ∈ s, f x) ≡ (∏ x ∈ s, g x) [MOD m] := by
  induction s using Finset.cons_induction with
  | empty => simp [Nat.ModEq]
  | cons a t ha ih =>
    rw [Finset.prod_cons, Finset.prod_cons]
    exact (h a (Finset.mem_cons_self a t)).mul
      (ih (fun x hx => h x (Finset.mem_cons_of_mem hx)))

lemma prod_Ico_add_modEq (p k : ℕ) (hp : Nat.Prime p) (hk : 2 ≤ k) :
    (∏ j ∈ (Finset.Ico 1 (p ^ k)).filter (fun j => ¬ p ∣ j), (p ^ k + j)) ≡
      (∏ j ∈ (Finset.Ico 1 (p ^ k)).filter (fun j => ¬ p ∣ j), j) [MOD (p ^ k) ^ 2] := by
  set N := p ^ k with hN
  set S := (Finset.Ico 1 N).filter (fun j => ¬ p ∣ j) with hS
  have hp_dvd_N : p ∣ N := dvd_pow_self p (by omega)
  have hno_mid : ∀ j ∈ S, 2 * j ≠ N := by
    intro j hj h2j
    simp only [hS, Finset.mem_filter, Finset.mem_Ico] at hj
    have hp2_dvd_N : p ^ 2 ∣ N := pow_dvd_pow p hk
    rw [← h2j] at hp2_dvd_N
    by_cases hp2 : p = 2
    · subst hp2
      have : 4 ∣ 2 * j := by simpa using hp2_dvd_N
      have : 2 ∣ j := by omega
      exact hj.2 this
    · have hp_dvd_2j : p ∣ 2 * j := dvd_trans (dvd_pow_self p (by omega : 2 ≠ 0)) hp2_dvd_N
      rcases hp.dvd_mul.mp hp_dvd_2j with h2 | hj_dvd
      · have hle := Nat.le_of_dvd (by omega) h2
        have hge := hp.two_le
        omega
      · exact hj.2 hj_dvd
  have hpair : ∀ f : ℕ → ℕ,
      ∏ j ∈ S, f j = ∏ j ∈ S.filter (fun j => 2 * j < N), (f j * f (N - j)) := by
    intro f
    rw [← Finset.prod_filter_mul_prod_filter_not S (fun j => 2 * j < N) f]
    rw [Finset.prod_mul_distrib]
    congr 1
    symm
    refine Finset.prod_bij (fun j _ => N - j) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, hS, Finset.mem_Ico] at hj ⊢
      refine ⟨⟨⟨by omega, by omega⟩, ?_⟩, by omega⟩
      intro hdvd
      have : p ∣ N - (N - j) := Nat.dvd_sub hp_dvd_N hdvd
      rw [Nat.sub_sub_self (by omega)] at this
      exact hj.1.2 this
    · intro j₁ hj₁ j₂ hj₂ heq
      simp only [Finset.mem_filter, hS, Finset.mem_Ico] at hj₁ hj₂
      omega
    · intro j hj
      simp only [Finset.mem_filter, hS, Finset.mem_Ico] at hj
      have hne : 2 * j ≠ N := hno_mid j (by simp only [hS, Finset.mem_filter, Finset.mem_Ico]; exact hj.1)
      refine ⟨N - j, ?_, Nat.sub_sub_self (by omega)⟩
      simp only [Finset.mem_filter, hS, Finset.mem_Ico]
      refine ⟨⟨⟨by omega, by omega⟩, ?_⟩, by omega⟩
      intro hdvd
      have : p ∣ N - (N - j) := Nat.dvd_sub hp_dvd_N hdvd
      rw [Nat.sub_sub_self (by omega)] at this
      exact hj.1.2 this
    · intro j _
      rfl
  rw [hpair (fun j => N + j), hpair (fun j => j)]
  refine prod_modEq_of_forall _ _ _ _ fun j hj => ?_
  simp only [Finset.mem_filter, hS, Finset.mem_Ico] at hj
  set r := N - j
  have hNjr : N = j + r := by omega
  have halg : (N + j) * (N + r) = 2 * N ^ 2 + j * r := by
    rw [hNjr]; ring
  rw [halg]
  have hzero : 2 * N ^ 2 ≡ 0 [MOD N ^ 2] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left (N ^ 2) 2)
  have hadd := hzero.add_right (j * r)
  simp only [zero_add] at hadd
  exact hadd

lemma choose_prime_pow_step (p k : ℕ) (hp : Nat.Prime p) (hk : 2 ≤ k) :
    (2 * p ^ k - 1).choose (p ^ k - 1) ≡
      (2 * p ^ (k - 1) - 1).choose (p ^ (k - 1) - 1) [MOD (p ^ k) ^ 2] := by
  have ha : 1 ≤ p ^ (k - 1) := Nat.one_le_pow _ _ hp.pos
  have hid := choose_mul_step_identity (p ^ (k - 1)) p ha hp.pos
  have hpk : p ^ (k - 1) * p = p ^ k := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  rw [hpk] at hid
  set P := ∏ j ∈ (Finset.Ico 1 (p ^ k)).filter (fun j => ¬ p ∣ j), j
  set Q := ∏ j ∈ (Finset.Ico 1 (p ^ k)).filter (fun j => ¬ p ∣ j), (p ^ k + j)
  have hPQ : Q ≡ P [MOD (p ^ k) ^ 2] := prod_Ico_add_modEq p k hp hk
  have hmul : P * (2 * p ^ k - 1).choose (p ^ k - 1) ≡
      P * (2 * p ^ (k - 1) - 1).choose (p ^ (k - 1) - 1) [MOD (p ^ k) ^ 2] := by
    rw [hid]
    calc (2 * p ^ (k - 1) - 1).choose (p ^ (k - 1) - 1) * Q
        ≡ (2 * p ^ (k - 1) - 1).choose (p ^ (k - 1) - 1) * P [MOD (p ^ k) ^ 2] :=
          Nat.ModEq.mul_left _ hPQ
      _ = P * (2 * p ^ (k - 1) - 1).choose (p ^ (k - 1) - 1) := mul_comm _ _
  have hcop : Nat.Coprime ((p ^ k) ^ 2) P := by
    refine Nat.Coprime.prod_right fun j hj => ?_
    simp only [Finset.mem_filter] at hj
    exact ((hp.coprime_iff_not_dvd.mpr hj.2).pow_left k).pow_left 2
  exact Nat.ModEq.cancel_left_of_coprime hcop hmul

lemma choose_prime_pow_ge_three (p k : ℕ) (hp : Nat.Prime p) (hk : 3 ≤ k)
    (h : (2 * p ^ k - 1).choose (p ^ k - 1) ≡ 1 [MOD (p ^ k) ^ 2]) :
    (2 * p ^ 2 - 1).choose (p ^ 2 - 1) ≡ 1 [MOD p ^ 6] := by
  induction k with
  | zero => omega
  | succ m ih =>
    have hstep := choose_prime_pow_step p (m + 1) hp (by omega)
    rw [Nat.add_sub_cancel] at hstep
    by_cases hm : m = 2
    · subst hm
      have h6 : (p ^ 3) ^ 2 = p ^ 6 := by ring
      rw [h6] at hstep h
      exact hstep.symm.trans h
    · have hm3 : 3 ≤ m := by omega
      have hdvd : (p ^ m) ^ 2 ∣ (p ^ (m + 1)) ^ 2 := by
        rw [← pow_mul, ← pow_mul]
        exact pow_dvd_pow p (by omega)
      have h' : (2 * p ^ m - 1).choose (p ^ m - 1) ≡ 1 [MOD (p ^ m) ^ 2] :=
        (hstep.symm.trans h).of_dvd hdvd
      exact ih hm3 h'

lemma two_dvd_choose_of_odd_gt_one (n : ℕ) (hn : 1 < n) (hodd : Odd n) :
    2 ∣ (2 * n - 1).choose (n - 1) := by
  have h1 : n * (2 * n - 1).choose n = (2 * n - 1) * (2 * n - 2).choose (n - 1) := by
    have hfa := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n - 1 by omega)
    have hfb := Nat.choose_mul_factorial_mul_factorial (show n - 1 ≤ 2 * n - 2 by omega)
    rw [show 2 * n - 1 - n = n - 1 by omega] at hfa
    rw [show 2 * n - 2 - (n - 1) = n - 1 by omega] at hfb
    have hfac1 : (2 * n - 1).factorial = (2 * n - 1) * (2 * n - 2).factorial := by
      rw [show 2 * n - 1 = (2 * n - 2) + 1 by omega, Nat.factorial_succ]
    have hfac2 : n.factorial = n * (n - 1).factorial :=
      (Nat.mul_factorial_pred (by omega)).symm
    have hpos : 0 < (n - 1).factorial * (n - 1).factorial :=
      Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
    apply Nat.eq_of_mul_eq_mul_right hpos
    calc n * (2 * n - 1).choose n * ((n - 1).factorial * (n - 1).factorial)
        = (2 * n - 1).choose n * (n * (n - 1).factorial) * (n - 1).factorial := by ring
      _ = (2 * n - 1).choose n * n.factorial * (n - 1).factorial := by rw [← hfac2]
      _ = (2 * n - 1).factorial := hfa
      _ = (2 * n - 1) * (2 * n - 2).factorial := hfac1
      _ = (2 * n - 1) * ((2 * n - 2).choose (n - 1) * (n - 1).factorial * (n - 1).factorial) := by
          rw [← hfb]
      _ = (2 * n - 1) * (2 * n - 2).choose (n - 1) * ((n - 1).factorial * (n - 1).factorial) := by ring
  have hsymm : (2 * n - 1).choose n = (2 * n - 1).choose (n - 1) := by
    rw [← Nat.choose_symm (show n - 1 ≤ 2 * n - 1 by omega)]
    congr 1
    omega
  have h2 : (2 * n - 2).choose (n - 1) = 2 * (2 * n - 3).choose (n - 2) := by
    have hrec := Nat.choose_succ_succ (2 * n - 3) (n - 2)
    simp only [Nat.succ_eq_add_one] at hrec
    rw [show 2 * n - 3 + 1 = 2 * n - 2 by omega, show n - 2 + 1 = n - 1 by omega] at hrec
    have hsymm2 : (2 * n - 3).choose (n - 1) = (2 * n - 3).choose (n - 2) := by
      rw [← Nat.choose_symm (show n - 2 ≤ 2 * n - 3 by omega)]
      congr 1
      omega
    rw [hrec, hsymm2]
    ring
  have hdvd : 2 ∣ n * (2 * n - 1).choose (n - 1) := by
    rw [← hsymm, h1, h2]
    exact ⟨(2 * n - 1) * (2 * n - 3).choose (n - 2), by ring⟩
  exact (Nat.coprime_two_left.mpr hodd).dvd_of_dvd_mul_left hdvd

lemma odd_prod_of_forall {α : Type*} (s : Finset α) (f : α → ℕ)
    (h : ∀ x ∈ s, Odd (f x)) : Odd (∏ x ∈ s, f x) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t ha ih =>
    rw [Finset.prod_cons]
    exact (h a (Finset.mem_cons_self a t)).mul (ih (fun x hx => h x (Finset.mem_cons_of_mem hx)))

lemma two_dvd_choose_of_not_pow_two (n : ℕ) (hn : 1 ≤ n)
    (hnot : ∀ k : ℕ, n ≠ 2 ^ k) :
    2 ∣ (2 * n - 1).choose (n - 1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h2 : 2 ∣ n
    · obtain ⟨m, rfl⟩ := h2
      have hm1 : 1 ≤ m := by omega
      have hmlt : m < 2 * m := by omega
      have hmnot : ∀ k : ℕ, m ≠ 2 ^ k := by
        intro k hmk
        exact hnot (k + 1) (by rw [hmk, pow_succ, mul_comm])
      have hih : 2 ∣ (2 * m - 1).choose (m - 1) := ih m hmlt hm1 hmnot
      have hid := choose_mul_step_identity m 2 hm1 (by omega)
      rw [mul_comm m 2] at hid
      have hoddP : Odd (∏ j ∈ (Finset.Ico 1 (2 * m)).filter (fun j => ¬ 2 ∣ j), j) := by
        refine odd_prod_of_forall _ _ fun j hj => ?_
        simp only [Finset.mem_filter] at hj
        exact Nat.not_even_iff_odd.mp (fun ⟨r, hr⟩ => hj.2 ⟨r, by omega⟩)
      have hdvdL : 2 ∣ (∏ j ∈ (Finset.Ico 1 (2 * m)).filter (fun j => ¬ 2 ∣ j), j) *
          (2 * (2 * m) - 1).choose (2 * m - 1) := by
        rw [hid]
        exact dvd_mul_of_dvd_left hih _
      exact (Nat.coprime_two_left.mpr hoddP).dvd_of_dvd_mul_left hdvdL
    · have hodd : Odd n := Nat.not_even_iff_odd.mp (fun ⟨r, hr⟩ => h2 ⟨r, by omega⟩)
      have hgt1 : 1 < n := by
        by_contra hle
        have : n = 1 := by omega
        exact hnot 0 (by simpa using this)
      exact two_dvd_choose_of_odd_gt_one n hgt1 hodd

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a267824.main := by
  intro h1 h2 h3 n hn hnotprime
  constructor
  · intro hcong
    by_cases hpp : IsPrimePow n
    · rw [isPrimePow_nat_iff] at hpp
      obtain ⟨p, k, hp, hk, rfl⟩ := hpp
      have hk2 : 2 ≤ k := by
        by_contra hklt
        have hk1 : k = 1 := by omega
        subst hk1
        simp at hnotprime
        exact hnotprime hp
      by_cases hk2eq : k = 2
      · subst hk2eq
        refine ⟨p, ⟨hp, ?_⟩, rfl⟩
        have hstep := choose_prime_pow_step p 2 hp (le_refl 2)
        have h4 : (p ^ 2) ^ 2 = p ^ 4 := by ring
        rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one, h4] at hstep
        rw [h4] at hcong
        exact hstep.symm.trans hcong
      · have hk3 : 3 ≤ k := by omega
        have hmod6 := choose_prime_pow_ge_three p k hp hk3 hcong
        have hp5 : 5 ≤ p := by
          have hp2 := hp.two_le
          have hstep2 := choose_prime_pow_step p 2 hp (le_refl 2)
          have h4 : (p ^ 2) ^ 2 = p ^ 4 := by ring
          rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one, h4] at hstep2
          have hmod4 : (2 * p - 1).choose (p - 1) ≡ 1 [MOD p ^ 4] :=
            hstep2.symm.trans (hmod6.of_dvd (pow_dvd_pow p (by omega : 4 ≤ 6)))
          by_contra hp_lt
          interval_cases p
          · norm_num [Nat.ModEq, Nat.choose] at hmod4
          · norm_num [Nat.ModEq, Nat.choose] at hmod4
          · norm_num at hp
        exact absurd ((h1 p hp hp5).symm.trans hmod6) (h2 p hp hp5)
    · by_cases hodd : Odd n
      · exact absurd hcong (h3 n hn hodd hpp)
      · have h2n : 2 ∣ n := by
          rcases Nat.even_or_odd n with ⟨r, hr⟩ | ho
          · exact ⟨r, by omega⟩
          · exact absurd ho hodd
        have hnotpow2 : ∀ k : ℕ, n ≠ 2 ^ k := by
          intro k hk
          subst hk
          cases k with
          | zero => omega
          | succ m =>
            exact hpp (Nat.prime_two.prime.isPrimePow.pow (by omega))
        have h2c : 2 ∣ (2 * n - 1).choose (n - 1) :=
          two_dvd_choose_of_not_pow_two n (by omega) hnotpow2
        have hmod2 : (2 * n - 1).choose (n - 1) ≡ 1 [MOD 2] :=
          hcong.of_dvd (dvd_pow h2n (by omega : 2 ≠ 0))
        have hmod0 : (2 * n - 1).choose (n - 1) ≡ 0 [MOD 2] :=
          Nat.modEq_zero_iff_dvd.mpr h2c
        have h01 : 0 ≡ 1 [MOD 2] := hmod0.symm.trans hmod2
        norm_num [Nat.ModEq] at h01
  · rintro ⟨p, ⟨hp, hwp⟩, rfl⟩
    have hstep := choose_prime_pow_step p 2 hp (le_refl 2)
    have h4 : (p ^ 2) ^ 2 = p ^ 4 := by ring
    rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one, h4] at hstep
    rw [h4]
    exact hstep.trans hwp

end OMA.R_oeis_a267824_R1
