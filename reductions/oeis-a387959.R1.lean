import OMAStatements.S_oeis_a387959

-- Reduction oeis-a387959.R1 of A387959: least m making the (prime(i) - 1)^2, 1 ≤ i ≤ n, distinct mod m.
-- Credit: @PieLord757
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Upper bound, proved here for every n ≥ 1: with q = prime(n + 1), (p - 1)^2 ≡ (p' - 1)^2 (mod q) for
-- primes p ≠ p' below q forces q ∣ p + p' - 2, so p + p' = q + 2; this is impossible by parity (q is odd,
-- two odd primes have an even sum, and p = 2 would give p' = q). So m = q works and a(n) ≤ prime(n + 1).
-- Lower bound: a modulus m < n fails by the pigeonhole principle (proved here). The remaining moduli
-- n ≤ m < prime(n + 1) are the two steps: up to prime(n), and strictly between prime(n) and prime(n + 1).

namespace OMA.R_oeis_a387959_R1

open OMA.S_oeis_a387959

/-- For `n ∉ {1, 2, 4, 9}`, no modulus `m` with `n ≤ m ≤ prime n` separates the squares. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ∉ ({1, 2, 4, 9} : Finset ℕ) → ∀ m : ℕ, n ≤ m → m ≤ prime n →
  ¬ Set.InjOn (fun i => (prime i - 1) ^ 2 % m) (Set.Icc 1 n)

/-- For `n ∉ {1, 2, 4, 9}`, no modulus `m` with `prime n < m < prime (n + 1)` separates the squares. -/
def H2 : Prop := ∀ n : ℕ, 1 ≤ n → n ∉ ({1, 2, 4, 9} : Finset ℕ) → ∀ m : ℕ, prime n < m →
  m < prime (n + 1) → ¬ Set.InjOn (fun i => (prime i - 1) ^ 2 % m) (Set.Icc 1 n)

lemma inf_primes : (Set.ofPred Nat.Prime).Infinite := Nat.infinite_setOfPred_prime

lemma prime_prime (i : ℕ) : (prime i).Prime := Nat.nth_mem_of_infinite inf_primes _

lemma prime_lt {i j : ℕ} (hi : 1 ≤ i) (h : i < j) : prime i < prime j :=
  Nat.nth_strictMono inf_primes (by omega)

/-- The upper bound: `prime (n + 1)` separates the squares. -/
lemma injOn_top (n : ℕ) (hn : 1 ≤ n) :
    Set.InjOn (fun i => (prime i - 1) ^ 2 % prime (n + 1)) (Set.Icc 1 n) := by
  intro i hi j hj hij
  simp only [Set.mem_Icc] at hi hj
  simp only at hij
  set q := prime (n + 1) with hqdef
  have hq := prime_prime (n + 1)
  have hq3 : 3 ≤ q := by
    have h2 : prime 2 = 3 := by
      show Nat.nth Nat.Prime 1 = 3
      exact Nat.nth_prime_one_eq_three
    rw [hqdef, ← h2]
    rcases (show n + 1 = 2 ∨ 2 < n + 1 by omega) with h | h
    · rw [h]
    · exact (prime_lt (by norm_num) h).le
  set p := prime i with hpdef
  set p' := prime j with hp'def
  have hp := prime_prime i
  have hp' := prime_prime j
  have hpq : p < q := prime_lt hi.1 (by omega)
  have hp'q : p' < q := prime_lt hj.1 (by omega)
  have h2p := hp.two_le
  have h2p' := hp'.two_le
  have hmod : (p - 1) ^ 2 ≡ (p' - 1) ^ 2 [MOD q] := hij
  have hdvd := (Nat.modEq_iff_dvd.1 hmod)
  push_cast [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_sub (by omega : 1 ≤ p')] at hdvd
  have hfac : ((p' : ℤ) - 1) ^ 2 - ((p : ℤ) - 1) ^ 2 = ((p' : ℤ) - p) * ((p' : ℤ) + p - 2) := by ring
  rw [hfac] at hdvd
  rcases (Nat.prime_iff_prime_int.mp hq).dvd_or_dvd hdvd with h | h
  · obtain ⟨k, hk⟩ := h
    have hk0 : k = 0 := by
      rcases lt_trichotomy k 0 with hk' | hk' | hk'
      · nlinarith
      · exact hk'
      · nlinarith
    rw [hk0, mul_zero, sub_eq_zero] at hk
    have hpp : p = p' := by exact_mod_cast hk.symm
    have := Nat.nth_injective inf_primes hpp
    omega
  · exfalso
    obtain ⟨k, hk⟩ := h
    have hk1 : k = 1 := by
      rcases lt_trichotomy k 1 with hk' | hk' | hk'
      · have : k ≤ 0 := by omega
        nlinarith
      · exact hk'
      · have : 2 ≤ k := by omega
        nlinarith
    rw [hk1, mul_one] at hk
    have hsum : p' + p = q + 2 := by omega
    rcases hq.eq_two_or_odd with hq2 | hq2
    · omega
    rcases hp.eq_two_or_odd with h1 | h1 <;> rcases hp'.eq_two_or_odd with h2 | h2 <;> omega

/-- Pigeonhole: a modulus `m < n` cannot separate `n` numbers. -/
lemma not_injOn_small (n m : ℕ) (hm0 : 0 < m) (hm : m < n) :
    ¬ Set.InjOn (fun i => (prime i - 1) ^ 2 % m) (Set.Icc 1 n) := by
  intro hinj
  obtain ⟨x, hx, y, hy, hxy, hf⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.Icc 1 n) (t := Finset.range m) (f := fun i => (prime i - 1) ^ 2 % m)
    (by simp; omega) (fun a _ => by simp [Nat.mod_lt _ hm0])
  apply hxy
  exact hinj (by simpa using hx) (by simpa using hy) hf

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a387959.main := by
  intro h1 h2 n hn hexc
  set S := {m : ℕ | 0 < m ∧ Set.InjOn (fun i => (prime i - 1) ^ 2 % m) (Set.Icc 1 n)} with hS
  have hqS : prime (n + 1) ∈ S := ⟨(prime_prime _).pos, injOn_top n hn⟩
  have hlow : ∀ m ∈ S, prime (n + 1) ≤ m := by
    rintro m ⟨hm0, hinj⟩
    by_contra hlt
    push_neg at hlt
    rcases (show m < n ∨ (n ≤ m ∧ m ≤ prime n) ∨ (prime n < m) by omega) with h | h | h
    · exact not_injOn_small n m hm0 h hinj
    · exact h1 n hn hexc m h.1 h.2 hinj
    · exact h2 n hn hexc m h hlt hinj
  exact le_antisymm (Nat.sInf_le hqS) (le_csInf ⟨_, hqS⟩ hlow)

end OMA.R_oeis_a387959_R1
