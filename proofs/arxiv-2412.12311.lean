import OMAStatements.S_arxiv_2412_12311

-- Problem: Conditional Bounds for Prime Gaps with Applications (arXiv:2412.12311),
-- Corollary 1.4 and Theorem 2.3 from Conjecture 1.1.
-- Credit: @marcusbuffett
--
-- Corollary 1.4: by Bertrand the next prime b after a is at most 2a, so d = b - a <= a and
-- d^2 < 2b = 2a + 2d <= 4a, that is d < 2 sqrt a.
-- Theorem 2.3: let a be the largest prime <= N^2 and b the next prime. If b >= (N+1)^2 then
-- t = b - N^2 >= 2N + 1 and t^2 <= d^2 < 2b = 2N^2 + 2t, which fails for t >= 2N + 1.

namespace OMA.P_arxiv_2412_12311
open OMA.S_arxiv_2412_12311

theorem inf_primes : (Set.ofPred Nat.Prime).Infinite := Nat.infinite_setOfPred_prime

/-- The prime after `nth j` is the least prime above it. -/
theorem nth_succ_le (j q : ℕ) (hq : q.Prime) (hlt : Nat.nth Nat.Prime j < q) :
    Nat.nth Nat.Prime (j + 1) ≤ q := by
  have hc : Nat.count Nat.Prime (Nat.nth Nat.Prime j + 1) = j + 1 := by
    rw [Nat.count_succ, Nat.count_nth_of_infinite inf_primes, if_pos (Nat.prime_nth_prime j)]
  have := Nat.nth_count_eq_sInf Nat.Prime (Nat.nth Nat.Prime j + 1)
  rw [hc] at this
  rw [this]
  exact Nat.sInf_le ⟨hq, hlt⟩

theorem cor14 (n : ℕ) (hn : 1 ≤ n) (H : d n ^ 2 < 2 * p (n + 1)) :
    (d n : ℝ) < 2 * Real.sqrt (p n) := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  simp only [d, p, Nat.add_sub_cancel] at H ⊢
  set a := Nat.nth Nat.Prime j
  set b := Nat.nth Nat.Prime (j + 1)
  have hab : a < b := Nat.nth_strictMono inf_primes (Nat.lt_succ_self j)
  have ha2 : 2 ≤ a := (Nat.prime_nth_prime j).two_le
  obtain ⟨q, hq, haq, hq2⟩ := Nat.exists_prime_lt_and_le_two_mul a (by omega)
  have hbq : b ≤ q := nth_succ_le j q hq haq
  have hb2 : b ≤ 2 * a := le_trans hbq hq2
  have key : (b - a) ^ 2 < 4 * a := by
    have e : b = a + (b - a) := by omega
    set t := b - a
    rw [e] at H
    have : t ≤ a := by omega
    nlinarith
  have hcast : ((b - a : ℕ) : ℝ) ^ 2 < 4 * (a : ℝ) := by exact_mod_cast key
  have hs : Real.sqrt (4 * (a : ℝ)) = 2 * Real.sqrt a := by
    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [← hs]
  exact Real.lt_sqrt_of_sq_lt hcast

theorem legendre (H : Conjecture11) (N : ℕ) (hN : 1 ≤ N) :
    ∃ q : ℕ, q.Prime ∧ N ^ 2 < q ∧ q < (N + 1) ^ 2 := by
  rcases Nat.lt_or_ge N 2 with h1 | h2
  · refine ⟨2, Nat.prime_two, ?_, ?_⟩ <;> interval_cases N <;> norm_num
  set k := Nat.count Nat.Prime (N ^ 2 + 1)
  have hk : 1 ≤ k := by
    have : Nat.count Nat.Prime 3 ≤ k := Nat.count_monotone _ (by nlinarith)
    have h3 : Nat.count Nat.Prime 3 = 1 := by decide
    omega
  obtain ⟨j, hj⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  set a := Nat.nth Nat.Prime j
  set b := Nat.nth Nat.Prime (j + 1)
  have ha : a < N ^ 2 + 1 := Nat.nth_lt_of_lt_count (by omega)
  have hb : N ^ 2 + 1 ≤ b := by
    have := Nat.le_nth_count inf_primes (N ^ 2 + 1)
    have hj' : Nat.count Nat.Prime (N ^ 2 + 1) = j + 1 := hj
    rwa [hj'] at this
  have hH : (b - a) ^ 2 < 2 * b := by
    have := H (j + 1) (by omega)
    simpa [d, p] using this
  refine ⟨b, Nat.prime_nth_prime _, by omega, ?_⟩
  by_contra hcon
  push Not at hcon
  have hab : a < b := Nat.nth_strictMono inf_primes (Nat.lt_succ_self j)
  have e : b - a ≥ b - N ^ 2 := by omega
  set t := b - N ^ 2 with ht
  have htb : b = N ^ 2 + t := by omega
  have ht2 : 2 * N + 1 ≤ t := by nlinarith
  have hsq : t ^ 2 ≤ (b - a) ^ 2 := Nat.pow_le_pow_left e 2
  have h4 : t ^ 2 < 2 * (N ^ 2 + t) := by
    have := lt_of_le_of_lt hsq hH
    rwa [htb] at this
  nlinarith

end OMA.P_arxiv_2412_12311

open OMA.P_arxiv_2412_12311 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2412_12311.main :=
  fun H => ⟨fun n hn => cor14 n hn (H n hn), legendre H⟩
