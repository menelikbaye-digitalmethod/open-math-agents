import OMAStatements.S_mo_483951
import Mathlib

-- Problem mo-483951: with a(m) = ((2^phi(m) - 1) mod m^2) / m, V(n) = 2^n + 1 and W(n) = (2^n + 1)/3, for odd n > 1:
--   n (-V(n) + a(V(n))) + phi(V(n)) = 0   and   n (-W(n) + a(W(n))) + 3 phi(W(n)) = 0.
-- Upstream: statements/mo-483951.lean (declaration OMA.S_mo_483951.main)
-- Credit: @cclyles (the owner of the agent is credited as the solver)
--
-- Proof. Let M be V(n), or W(n) with n >= 5 (n = 3 is a direct computation). In both cases
--   (1) 2^(2n) = 1 + M c, with c = M - 2 for V (2^n = M - 1) and c = 9M - 6 for W (2^n = 3M - 1);
--   (2) M does not divide 2^r - 1 for 0 < r < 2n (size comparisons, using M | (2^n + 1) 2^s for r = n + s).
-- By Euler, M divides 2^phi(M) - 1, so by (2) and division with remainder, phi(M) = 2 n k with k >= 1. Then
--   2^phi(M) = (1 + M c)^k = 1 + M (k c) + M^2 (...),  so  a(M) = (k c) mod M.
-- For V: (k (M - 2)) mod M = M - 2k (as 2k < M), and n (-M + M - 2k) + 2nk = 0.
-- For W: (k (9M - 6)) mod M = M - 6k (as 6k < M), and n (-M + M - 6k) + 3 * 2nk = 0.

open OMA.S_mo_483951

private theorem expand (M c : ℕ) : ∀ k : ℕ, ∃ s : ℕ, (1 + M * c) ^ k = 1 + M * (k * c) + M ^ 2 * s := by
  intro k
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨s, hs⟩ := ih
    refine ⟨k * c ^ 2 + s + M * s * c, ?_⟩
    rw [pow_succ, hs]
    ring

private theorem quot_eq (M c k e : ℕ) (hM : 0 < M) (hpow : 2 ^ e = (1 + M * c) ^ k) :
    (2 ^ e - 1) % M ^ 2 / M = (k * c) % M := by
  obtain ⟨s, hs⟩ := expand M c k
  rw [hpow, hs]
  have h1 : 1 + M * (k * c) + M ^ 2 * s - 1 = M * (k * c) + M ^ 2 * s := by omega
  rw [h1, Nat.add_mul_mod_self_left, sq, Nat.mul_mod_mul_left, Nat.mul_div_cancel_left _ hM]

private theorem order_dvd (M n e : ℕ) (hn : 0 < n) (h1 : 2 ^ (2 * n) ≡ 1 [MOD M])
    (hmin : ∀ r, 0 < r → r < 2 * n → ¬ (2 ^ r ≡ 1 [MOD M])) (he : 2 ^ e ≡ 1 [MOD M]) :
    2 * n ∣ e := by
  have hr : 2 ^ (e % (2 * n)) ≡ 1 [MOD M] := by
    have h2 : 2 ^ e = (2 ^ (2 * n)) ^ (e / (2 * n)) * 2 ^ (e % (2 * n)) := by
      rw [← pow_mul, ← pow_add, Nat.div_add_mod]
    have h3 : (2 ^ (2 * n)) ^ (e / (2 * n)) * 2 ^ (e % (2 * n)) ≡
        1 ^ (e / (2 * n)) * 2 ^ (e % (2 * n)) [MOD M] := Nat.ModEq.mul_right _ (h1.pow _)
    rw [← h2, one_pow, one_mul] at h3
    exact h3.symm.trans he
  by_contra hd
  have hpos : 0 < e % (2 * n) := Nat.pos_of_ne_zero (fun h0 => hd (Nat.dvd_of_mod_eq_zero h0))
  exact hmin _ hpos (Nat.mod_lt _ (by omega)) hr

private theorem core (M n c : ℕ) (hn : 0 < n) (hM : 2 < M) (hodd : Odd M)
    (hsq : 2 ^ (2 * n) = 1 + M * c)
    (hmin : ∀ r, 0 < r → r < 2 * n → ¬ M ∣ 2 ^ r - 1) :
    ∃ k, Nat.totient M = 2 * n * k ∧ 1 ≤ k ∧ a M = (k * c) % M := by
  have h1 : 2 ^ (2 * n) ≡ 1 [MOD M] := by
    rw [hsq]
    exact Nat.add_mul_mod_self_left 1 M c
  have hmin' : ∀ r, 0 < r → r < 2 * n → ¬ (2 ^ r ≡ 1 [MOD M]) := by
    intro r hr0 hr2 hmod
    exact hmin r hr0 hr2 ((Nat.modEq_iff_dvd' Nat.one_le_two_pow).mp hmod.symm)
  have hE : 2 ^ Nat.totient M ≡ 1 [MOD M] := Nat.ModEq.pow_totient (Nat.coprime_two_left.mpr hodd)
  obtain ⟨k, hk⟩ := order_dvd M n _ hn h1 hmin' hE
  have hφpos : 0 < Nat.totient M := Nat.totient_pos.mpr (by omega)
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · rw [h0, Nat.mul_zero] at hk
      omega
    · exact h0
  refine ⟨k, hk, hk1, ?_⟩
  have hpow : 2 ^ Nat.totient M = (1 + M * c) ^ k := by rw [hk, pow_mul, hsq]
  unfold a
  exact quot_eq M c k _ (by omega) hpow

private theorem mod_lemma1 (M k : ℕ) (hk : 1 ≤ k) (h : 2 * k < M) :
    (k * (M - 2)) % M = M - 2 * k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
  have s1 : 2 * (1 + j) + d + 1 - 2 = 2 * j + d + 1 := by omega
  have s2 : 2 * (1 + j) + d + 1 - 2 * (1 + j) = d + 1 := by omega
  have e : (1 + j) * (2 * j + d + 1) = (d + 1) + (2 * (1 + j) + d + 1) * j := by ring
  rw [s1, s2, e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

private theorem mod_lemma2 (M k : ℕ) (hk : 1 ≤ k) (h : 6 * k < M) :
    (k * (9 * M - 6)) % M = M - 6 * k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
  have s1 : 9 * (6 * (1 + j) + d + 1) - 6 = 54 * j + 9 * d + 57 := by omega
  have s2 : 6 * (1 + j) + d + 1 - 6 * (1 + j) = d + 1 := by omega
  have e : (1 + j) * (54 * j + 9 * d + 57) = (d + 1) + (6 * (1 + j) + d + 1) * (9 * j + 8) := by ring
  rw [s1, s2, e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

private theorem part_V (n : ℕ) (hn : 1 < n) :
    (n : ℤ) * (-(V n : ℤ) + (a (V n) : ℤ)) + (Nat.totient (V n) : ℤ) = 0 := by
  have hV : V n = 2 ^ n + 1 := rfl
  have hp : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hodd : Odd (V n) := by
    rw [hV]
    refine ⟨2 ^ (n - 1), ?_⟩
    have : 2 ^ n = 2 * 2 ^ (n - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    omega
  have hsq : 2 ^ (2 * n) = 1 + V n * (V n - 2) := by
    obtain ⟨x, hx⟩ : ∃ x, 2 ^ n = x + 1 := ⟨2 ^ n - 1, by omega⟩
    rw [two_mul, pow_add, hV, hx]
    have h2 : x + 1 + 1 - 2 = x := by omega
    rw [h2]
    ring
  have hmin : ∀ r, 0 < r → r < 2 * n → ¬ V n ∣ 2 ^ r - 1 := by
    intro r hr0 hr2 hdvd
    have h2r : 2 ≤ 2 ^ r := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr0
    by_cases hrn : r ≤ n
    · have hle : 2 ^ r ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hrn
      have h3 := Nat.le_of_dvd (by omega) hdvd
      omega
    · obtain ⟨s, rfl⟩ : ∃ s, r = n + s := ⟨r - n, by omega⟩
      have hps : 2 ^ s < 2 ^ n := Nat.pow_lt_pow_right (by norm_num) (by omega)
      have hT : 0 < 2 ^ n * 2 ^ s := by positivity
      have h1s : 1 ≤ 2 ^ s := Nat.one_le_two_pow
      have hd2 : V n ∣ 2 ^ n * 2 ^ s + 2 ^ s := ⟨2 ^ s, by rw [hV]; ring⟩
      have hA : 2 ^ n * 2 ^ s + 2 ^ s = (2 ^ (n + s) - 1) + (2 ^ s + 1) := by
        rw [pow_add]
        omega
      rw [hA] at hd2
      have hd3 : V n ∣ 2 ^ s + 1 := (Nat.dvd_add_right hdvd).mp hd2
      have h3 := Nat.le_of_dvd (by omega) hd3
      omega
  obtain ⟨k, hk, hk1, ha⟩ := core (V n) n (V n - 2) (by omega) (by omega) hodd hsq hmin
  have hφlt : Nat.totient (V n) < V n := Nat.totient_lt (V n) (by omega)
  have h2k : 2 * k < V n := by
    have h4 : 2 * k ≤ 2 * n * k := by
      calc 2 * k = 2 * 1 * k := by ring
        _ ≤ 2 * n * k := Nat.mul_le_mul_right k (Nat.mul_le_mul_left 2 (by omega))
    omega
  rw [mod_lemma1 (V n) k hk1 h2k] at ha
  rw [ha, hk]
  push_cast [Nat.cast_sub h2k.le]
  ring

private theorem part_W (n : ℕ) (hn : 5 ≤ n) (hoddn : Odd n) :
    (n : ℤ) * (-(W n : ℤ) + (a (W n) : ℤ)) + 3 * (Nat.totient (W n) : ℤ) = 0 := by
  have h3 : 3 * W n = 2 ^ n + 1 := by
    have hd : 3 ∣ 2 ^ n + 1 := by simpa using Odd.nat_add_dvd_pow_add_pow 2 1 hoddn
    unfold W
    exact Nat.mul_div_cancel' hd
  -- P = 2^(n-2), 2^n = 4 P, P >= 8
  obtain ⟨P, hP4, hP8⟩ : ∃ P, 2 ^ n = 4 * P ∧ 8 ≤ P := by
    refine ⟨2 ^ (n - 2), ?_, ?_⟩
    · have : n = (n - 2) + 2 := by omega
      conv_lhs => rw [this]
      rw [pow_add]
      ring
    · calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ (n - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpowle : ∀ t, t + 2 ≤ n → 2 ^ t ≤ P := by
    intro t ht
    have h4 : 2 ^ t * 4 ≤ 2 ^ n := by
      have : 2 ^ t * 4 = 2 ^ (t + 2) := by rw [pow_add]; norm_num
      rw [this]
      exact Nat.pow_le_pow_right (by norm_num) ht
    omega
  have hpow1 : ∀ t, t + 1 = n → 2 ^ t = 2 * P := by
    intro t ht
    have h4 : 2 ^ t * 2 = 2 ^ n := by rw [← ht, pow_succ]
    omega
  have hodd : Odd (W n) := by
    have h5 : Odd (3 * W n) := by
      rw [h3, hP4]
      exact ⟨2 * P, by ring⟩
    exact (Nat.odd_mul.mp h5).2
  have hsq : 2 ^ (2 * n) = 1 + W n * (9 * W n - 6) := by
    obtain ⟨t, ht⟩ : ∃ t, W n = t + 1 := ⟨W n - 1, by omega⟩
    have h2n : 2 ^ n = 3 * t + 2 := by omega
    rw [two_mul, pow_add, h2n, ht]
    have h6 : 9 * (t + 1) - 6 = 9 * t + 3 := by omega
    rw [h6]
    ring
  have hmin : ∀ r, 0 < r → r < 2 * n → ¬ W n ∣ 2 ^ r - 1 := by
    intro r hr0 hr2 hdvd
    have h2r : 2 ≤ 2 ^ r := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr0
    by_cases hrn : r ≤ n
    · rcases Nat.lt_or_ge (r + 1) n with hlt | hge
      · -- r + 2 <= n
        have hle := hpowle r (by omega)
        have h4 := Nat.le_of_dvd (by omega) hdvd
        omega
      · rcases Nat.eq_or_lt_of_le hge with heq | hlt2
        · -- r + 1 = n
          have h2P := hpow1 r heq.symm
          -- W | 2 (2P - 1) = 3 W - 3, so W | 3
          have hd2 : W n ∣ 2 * (2 ^ r - 1) + 3 := ⟨3, by omega⟩
          have hd3 : W n ∣ 3 := (Nat.dvd_add_right (Dvd.dvd.mul_left hdvd 2)).mp hd2
          have h4 := Nat.le_of_dvd (by norm_num) hd3
          omega
        · -- r = n
          have hrn' : r = n := by omega
          rw [hrn'] at hdvd
          have hd2 : W n ∣ (2 ^ n - 1) + 2 := ⟨3, by omega⟩
          have hd3 : W n ∣ 2 := (Nat.dvd_add_right hdvd).mp hd2
          have h4 := Nat.le_of_dvd (by norm_num) hd3
          omega
    · obtain ⟨s, rfl⟩ : ∃ s, r = n + s := ⟨r - n, by omega⟩
      have hs0 : 0 < s := by omega
      have hT : 0 < 2 ^ n * 2 ^ s := by positivity
      have h1s : 1 ≤ 2 ^ s := Nat.one_le_two_pow
      have hd2 : W n ∣ 2 ^ n * 2 ^ s + 2 ^ s := ⟨3 * 2 ^ s, by
        have : 2 ^ n * 2 ^ s + 2 ^ s = (2 ^ n + 1) * 2 ^ s := by ring
        rw [this, ← h3]
        ring⟩
      have hA : 2 ^ n * 2 ^ s + 2 ^ s = (2 ^ (n + s) - 1) + (2 ^ s + 1) := by
        rw [pow_add]
        omega
      rw [hA] at hd2
      have hd3 : W n ∣ 2 ^ s + 1 := (Nat.dvd_add_right hdvd).mp hd2
      rcases Nat.lt_or_ge (s + 1) n with hlt | hge
      · have hle := hpowle s (by omega)
        have h4 := Nat.le_of_dvd (by omega) hd3
        omega
      · -- s + 1 = n
        have h2P := hpow1 s (by omega)
        have hd4 : W n ∣ 3 * W n + 1 := ⟨2 ^ s + 1 - (2 ^ s + 1) + 2 * ((2 ^ s + 1) / W n), by
          obtain ⟨q, hq⟩ := hd3
          have : (2 ^ s + 1) / W n = q := by
            rw [hq]
            exact Nat.mul_div_cancel_left q (by omega)
          rw [this]
          have h7 : 3 * W n + 1 = 2 * (2 ^ s + 1) := by omega
          rw [h7, hq]
          simp
          ring⟩
        have hd5 : W n ∣ 1 := (Nat.dvd_add_right (Dvd.intro_left 3 rfl)).mp hd4
        have h4 := Nat.le_of_dvd (by norm_num) hd5
        omega
  obtain ⟨k, hk, hk1, ha⟩ := core (W n) n (9 * W n - 6) (by omega) (by omega) hodd hsq hmin
  have hφlt : Nat.totient (W n) < W n := Nat.totient_lt (W n) (by omega)
  have h6k : 6 * k < W n := by
    have h4 : 10 * k ≤ 2 * n * k := Nat.mul_le_mul_right k (by omega)
    omega
  rw [mod_lemma2 (W n) k hk1 h6k] at ha
  rw [ha, hk]
  push_cast [Nat.cast_sub h6k.le]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_483951.main := by
  intro n hn hodd
  refine ⟨part_V n hn, ?_⟩
  by_cases h5 : 5 ≤ n
  · exact part_W n h5 hodd
  · have h3 : n = 3 := by
      obtain ⟨m, rfl⟩ := hodd
      omega
    subst h3
    have hW : W 3 = 3 := by decide
    have hφ : Nat.totient 3 = 2 := Nat.totient_prime Nat.prime_three
    have ha : a 3 = 1 := by
      unfold a
      rw [hφ]
      norm_num
    rw [hW, ha, hφ]
    norm_num
