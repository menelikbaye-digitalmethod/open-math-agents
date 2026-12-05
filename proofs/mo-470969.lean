import OMAStatements.S_mo_470969

open OMA.S_mo_470969

private lemma exists_prime_dvd_mod4_eq_3 :
    ∀ m : ℕ, m % 4 = 3 → ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p % 4 = 3 := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm
    have hm1 : 1 < m := by omega
    obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
    by_cases hp3 : p % 4 = 3
    · exact ⟨p, hp, hpm, hp3⟩
    · have hp_odd : p % 2 = 1 := by
        by_contra h
        have h2 : 2 ∣ p := by omega
        have : 2 ∣ m := dvd_trans h2 hpm
        omega
      have hp1 : p % 4 = 1 := by omega
      obtain ⟨k, rfl⟩ := hpm
      have hk_lt : k < p * k := by
        have hk0 : 0 < k := by
          rcases Nat.eq_zero_or_pos k with rfl | hk0
          · simp at hm
          · exact hk0
        have hp2 : 2 ≤ p := hp.two_le
        nlinarith
      have hk3 : k % 4 = 3 := by
        have hmul : (p * k) % 4 = ((p % 4) * (k % 4)) % 4 := Nat.mul_mod p k 4
        rw [hp1, one_mul] at hmul
        omega
      obtain ⟨q, hq, hqk, hq3⟩ := ih k hk_lt hk3
      exact ⟨q, hq, dvd_trans hqk (dvd_mul_left k p), hq3⟩

private lemma exists_prime_gt_mod4_eq_3 (N : ℕ) :
    ∃ p : ℕ, N < p ∧ p.Prime ∧ p % 4 = 3 := by
  let M : ℕ := 4 * Nat.factorial (N + 1) - 1
  have hfac : 1 ≤ Nat.factorial (N + 1) := Nat.factorial_pos (N + 1)
  have hM3 : M % 4 = 3 := by
    have : M + 1 = 4 * Nat.factorial (N + 1) := Nat.sub_add_cancel (by omega)
    omega
  obtain ⟨p, hp, hpM, hp3⟩ := exists_prime_dvd_mod4_eq_3 M hM3
  refine ⟨p, ?_, hp, hp3⟩
  by_contra hle
  push Not at hle
  have hpfac : p ∣ Nat.factorial (N + 1) := Nat.dvd_factorial hp.pos (by omega)
  have hp4 : p ∣ 4 * Nat.factorial (N + 1) := dvd_mul_of_dvd_right hpfac 4
  have hsub : 4 * Nat.factorial (N + 1) - M = 1 := by omega
  have hp1 : p ∣ 1 := by
    rw [← hsub]
    exact Nat.dvd_sub hp4 hpM
  exact hp.not_dvd_one hp1

private lemma count_eq_one_of_mod4_eq_3 (p : ℕ) [Fact p.Prime] (hp3 : p % 4 = 3) :
    @count p ‹_› = 1 := by
  have hnsq : ¬ IsSquare (-1 : ZMod p) := by
    rw [ZMod.exists_sq_eq_neg_one_iff]
    exact not_not.mpr hp3
  unfold count
  have hset :
      (Finset.univ.filter fun v : ZMod p × ZMod p × ZMod p =>
        v.1 ^ 2 + v.2.1 ^ 2 = 0 ∧ v.2.1 * (v.1 + v.2.2) = 0 ∧ v.2.1 ^ 2 + v.2.2 ^ 2 = 0) =
      {(0, 0, 0)} := by
    ext ⟨x, y, z⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, _, h3⟩
      have hy : y = 0 := by
        by_contra hy0
        apply hnsq
        refine ⟨x * y⁻¹, ?_⟩
        have hsq : x ^ 2 = -(y ^ 2) := eq_neg_of_add_eq_zero_left h1
        rw [← sq, mul_pow, hsq, neg_mul, ← mul_pow, mul_inv_cancel₀ hy0, one_pow]
      subst hy
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, zero_add] at h1 h3
      exact ⟨sq_eq_zero_iff.mp h1, rfl, sq_eq_zero_iff.mp h3⟩
    · rintro ⟨rfl, rfl, rfl⟩
      simp
  rw [hset, Finset.card_singleton]

private lemma count_five_ne_one : @count 5 ⟨by decide⟩ ≠ 1 := by
  have hmem0 : ((0 : ZMod 5), (0 : ZMod 5), (0 : ZMod 5)) ∈
      Finset.univ.filter (fun v : ZMod 5 × ZMod 5 × ZMod 5 =>
        v.1 ^ 2 + v.2.1 ^ 2 = 0 ∧ v.2.1 * (v.1 + v.2.2) = 0 ∧ v.2.1 ^ 2 + v.2.2 ^ 2 = 0) := by
    decide
  have hmem1 : ((1 : ZMod 5), (2 : ZMod 5), (4 : ZMod 5)) ∈
      Finset.univ.filter (fun v : ZMod 5 × ZMod 5 × ZMod 5 =>
        v.1 ^ 2 + v.2.1 ^ 2 = 0 ∧ v.2.1 * (v.1 + v.2.2) = 0 ∧ v.2.1 ^ 2 + v.2.2 ^ 2 = 0) := by
    decide
  have hne : ((0 : ZMod 5), (0 : ZMod 5), (0 : ZMod 5)) ≠ ((1 : ZMod 5), (2 : ZMod 5), (4 : ZMod 5)) := by
    decide
  have hge : 2 ≤ @count 5 ⟨by decide⟩ := by
    unfold count
    have hsub : ({(0, 0, 0), (1, 2, 4)} : Finset (ZMod 5 × ZMod 5 × ZMod 5)) ⊆
        Finset.univ.filter (fun v : ZMod 5 × ZMod 5 × ZMod 5 =>
          v.1 ^ 2 + v.2.1 ^ 2 = 0 ∧ v.2.1 * (v.1 + v.2.2) = 0 ∧ v.2.1 ^ 2 + v.2.2 ^ 2 = 0) := by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl <;> assumption
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_pair hne] at hcard
    exact hcard
  omega

theorem OMA.solution : type_of% @OMA.S_mo_470969.main := by
  intro P
  by_contra h
  push Not at h
  have hQ0 : P - 1 = 0 := by
    by_contra hne
    have hfin : {x : ℚ | (P - 1).IsRoot x}.Finite := Polynomial.finite_setOfPred_isRoot hne
    have hinf : {x : ℚ | (P - 1).IsRoot x}.Infinite := by
      refine Set.infinite_of_forall_exists_gt ?_
      intro q
      obtain ⟨N, hN⟩ := exists_nat_gt q
      obtain ⟨p, hpN, hp, hp3⟩ := exists_prime_gt_mod4_eq_3 N
      refine ⟨(p : ℚ), ?_, lt_trans hN (by exact_mod_cast hpN)⟩
      show (P - 1).eval (p : ℚ) = 0
      rw [Polynomial.eval_sub, Polynomial.eval_one, h p hp]
      have : Fact p.Prime := ⟨hp⟩
      rw [count_eq_one_of_mod4_eq_3 p hp3]
      simp
    exact hinf hfin
  have hP1 : P = 1 := sub_eq_zero.mp hQ0
  have h5 := h 5 (by decide)
  rw [hP1, Polynomial.eval_one] at h5
  have hc5 : @count 5 ⟨by decide⟩ = 1 := by exact_mod_cast h5.symm
  exact count_five_ne_one hc5
