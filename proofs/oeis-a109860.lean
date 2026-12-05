import OMAStatements.S_oeis_a109860
import Mathlib

/-!
Disproof of the conjecture of A109860 (finitely many composite terms).

Write L(n) = T n (n - 1) for the last term of row n (L(0) = 0). Row n + 1 is `Nat.nth` of the
condition `P n`: above L(n) and coprime to (n + 1)!. For n ≥ 2 all its terms are coprime to 6,
so two steps inside the row advance by at least 6 and T (n + 1) j ≥ L(n) + 3 j. Summing,
3 n (n - 1) ≤ 2 L(n) + 6 for n ≥ 2 and (n + 1)^2 ≤ L(n) for n ≥ 8. For a prime p ≥ 11 the
least n with p^2 ≤ L(n) is therefore at most p - 1, so p^2 is coprime to n! and lies between
L(n - 1) and L(n); such a number is a term of row n. The squares of the primes p ≥ 11 are
infinitely many composite terms.
-/

namespace OMA.D_oeis_a109860

open OMA.S_oeis_a109860

/-- The condition defining row n + 1: above the last term of row n and coprime to (n + 1)!. -/
def P (n m : ℕ) : Prop := T n (n - 1) < m ∧ Nat.Coprime m (n + 1).factorial

theorem T_succ (n j : ℕ) : T (n + 1) j = Nat.nth (P n) j := by
  rw [T]; rfl

theorem T_zero (j : ℕ) : T 0 j = 0 := by
  rw [T]

/-- Infinitely many numbers satisfy the condition of a row. -/
theorem P_infinite (n : ℕ) : {m | P n m}.Infinite := by
  refine Set.infinite_of_forall_exists_gt (fun a => ?_)
  have hf : 0 < (n + 1).factorial := Nat.factorial_pos _
  refine ⟨(a + T n (n - 1) + 1) * (n + 1).factorial + 1, ⟨?_, ?_⟩, ?_⟩
  · nlinarith
  · simp [Nat.Coprime]
  · nlinarith

theorem T_mem (n j : ℕ) : P n (T (n + 1) j) := by
  rw [T_succ]
  exact Nat.nth_mem_of_infinite (P_infinite n) j

theorem T_lt (n : ℕ) {i j : ℕ} (h : i < j) : T (n + 1) i < T (n + 1) j := by
  rw [T_succ, T_succ]
  exact Nat.nth_strictMono (P_infinite n) h

/-- A number coprime to (n + 1)! with n ≥ 2 is divisible neither by 2 nor by 3. -/
theorem not_dvd_of_coprime {n m : ℕ} (hn : 2 ≤ n) (h : Nat.Coprime m (n + 1).factorial) :
    ¬ 2 ∣ m ∧ ¬ 3 ∣ m := by
  have h6 : (6 : ℕ) ∣ (n + 1).factorial :=
    Nat.factorial_dvd_factorial (m := 3) (by omega)
  have hc : Nat.Coprime m 6 := Nat.Coprime.coprime_dvd_right h6 h
  constructor
  · intro h2
    have := Nat.dvd_gcd h2 (by norm_num : 2 ∣ 6)
    rw [hc] at this
    omega
  · intro h3
    have := Nat.dvd_gcd h3 (by norm_num : 3 ∣ 6)
    rw [hc] at this
    omega

theorem T_nd (n j : ℕ) (hn : 2 ≤ n) : T (n + 1) j % 6 = 1 ∨ T (n + 1) j % 6 = 5 := by
  have h := not_dvd_of_coprime hn (T_mem n j).2
  omega

/-- From row 3 on, the term at position j is at least 3 * j above the end of the previous row. -/
theorem T_lower (n : ℕ) (hn : 2 ≤ n) (j : ℕ) : T n (n - 1) + 3 * j ≤ T (n + 1) j := by
  induction j using Nat.twoStepInduction with
  | zero =>
    have := (T_mem n 0).1
    omega
  | one =>
    have h0 := (T_mem n 0).1
    have h1 := T_lt n (show 0 < 1 by norm_num)
    have a0 := T_nd n 0 hn
    have a1 := T_nd n 1 hn
    omega
  | more j ih _ =>
    have h1 := T_lt n (show j < j + 1 by omega)
    have h2 := T_lt n (show j + 1 < j + 2 by omega)
    have a0 := T_nd n j hn
    have a1 := T_nd n (j + 1) hn
    have a2 := T_nd n (j + 2) hn
    omega

/-- Growth of the last terms: 3 (k+2)(k+1) ≤ 2 L(k+2) + 6. -/
theorem last_growth (k : ℕ) : 3 * ((k + 2) * (k + 1)) ≤ 2 * T (k + 2) (k + 1) + 6 := by
  induction k with
  | zero => omega
  | succ k ih =>
    have h := T_lower (k + 2) (by omega) (k + 2)
    have e : k + 2 - 1 = k + 1 := by omega
    rw [e] at h
    have e2 : k + 1 + 2 = k + 2 + 1 := by omega
    have e3 : k + 1 + 1 = k + 2 := by omega
    rw [e2, e3]
    nlinarith

/-- For n ≥ 8 the last term of row n is at least (n + 1)^2. -/
theorem last_ge_sq (n : ℕ) (hn : 8 ≤ n) : (n + 1) ^ 2 ≤ T n (n - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have h := last_growth k
  have e : k + 2 - 1 = k + 1 := by omega
  rw [e]
  have hk : 6 ≤ k := by omega
  nlinarith

/-- A row contains every number coprime to (n + 1)! between the end of the previous row and its
own end. -/
theorem covered (n m : ℕ) (h1 : T n (n - 1) < m) (h2 : m ≤ T (n + 1) n)
    (hc : Nat.Coprime m (n + 1).factorial) : ∃ j, j < n + 1 ∧ T (n + 1) j = m := by
  classical
  have hP : P n m := ⟨h1, hc⟩
  refine ⟨Nat.count (P n) m, ?_, ?_⟩
  · by_contra hlt
    have hlt' : n < Nat.count (P n) m := by omega
    have := T_lt n hlt'
    rw [T_succ n (Nat.count (P n) m), Nat.nth_count hP] at this
    omega
  · rw [T_succ, Nat.nth_count hP]

/-- The square of every prime p ≥ 11 is a term. -/
theorem sq_isTerm (p : ℕ) (hp : p.Prime) (h11 : 11 ≤ p) : IsTerm (p ^ 2) := by
  have hex : ∃ n, p ^ 2 ≤ T n (n - 1) := by
    refine ⟨p - 1, ?_⟩
    have := last_ge_sq (p - 1) (by omega)
    have e : p - 1 + 1 = p := by omega
    rwa [e] at this
  classical
  have hle : Nat.find hex ≤ p - 1 := by
    apply Nat.find_min'
    have := last_ge_sq (p - 1) (by omega)
    have e : p - 1 + 1 = p := by omega
    rwa [e] at this
  have hspec := Nat.find_spec hex
  have hpos : 0 < p ^ 2 := pow_pos hp.pos 2
  rcases hn : Nat.find hex with _ | k
  · rw [hn, T_zero] at hspec
    omega
  · rw [hn] at hspec hle
    have hmin : ¬ p ^ 2 ≤ T k (k - 1) := Nat.find_min hex (by omega)
    have hcop : Nat.Coprime (p ^ 2) (k + 1).factorial := by
      apply Nat.Coprime.pow_left
      rw [Nat.Prime.coprime_iff_not_dvd hp, hp.dvd_factorial]
      omega
    have e : k + 1 - 1 = k := by omega
    rw [e] at hspec
    obtain ⟨j, hj, hT⟩ := covered k (p ^ 2) (by omega) hspec hcop
    exact ⟨k + 1, j, by omega, hj, hT⟩

/-- The set of composite terms is infinite. -/
theorem composite_infinite : {m : ℕ | IsTerm m ∧ 1 < m ∧ ¬ m.Prime}.Infinite := by
  refine Set.infinite_of_forall_exists_gt (fun a => ?_)
  obtain ⟨p, hpa, hp⟩ := Nat.exists_infinite_primes (a + 11)
  refine ⟨p ^ 2, ⟨sq_isTerm p hp (by omega), ?_, ?_⟩, ?_⟩
  · have := hp.two_le
    nlinarith
  · exact Nat.Prime.not_prime_pow (by norm_num)
  · have := hp.two_le
    nlinarith

end OMA.D_oeis_a109860

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a109860.main) :=
  OMA.D_oeis_a109860.composite_infinite
