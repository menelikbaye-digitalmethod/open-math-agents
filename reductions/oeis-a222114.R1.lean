import OMAStatements.S_oeis_a222114

-- Reduction oeis-a222114.R1 of A222114: Least integer m>1 such that 6*pk*(pk-1) (k=1,...,n) are pairwise incongruent modulo m, where p_k denotes the k-th prime.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A222114: the least separating modulus is the least admissible prime

Write `p_k = pr k`. For `1 ≤ a ≤ b`,
`6 * b * (b - 1) = 6 * a * (a - 1) + 6 * (b - a) * (a + b - 1)`, so the values
`6 * p_k * (p_k - 1)` (`1 ≤ k ≤ n`) collide modulo `m` exactly when `m` divides some
`6 * (p_j - p_i) * (p_i + p_j - 1)` with `i < j ≤ n`.
A prime `p ≥ p_n` (with `n ≥ 3`, so `p ≥ 5`) dividing no `p_i + p_j - 1` divides none of these
numbers: `p` does not divide `6`, and `0 < p_j - p_i < p`. So every such prime lies in `S n`,
and `main` reduces the conjecture to two statements about `a(n)`, the least element of `S n`:

* `H1`: no modulus below `p_n` separates the values, so `p_n ≤ a(n)`;
* `H2`: `a(n)` is prime.

Both are open. `H1` already implies binary Goldbach for `q + 1` whenever `q ≥ 5` is a prime
whose next prime is not `q + 2` (take `n` with `p_(n-1) = q`).
Exhaustive check: both hold for every `n ≤ 10000`. The tightest composite moduli are the powers of
two. `2^k` separates the values until two primes differ by exactly `2^(k-1)`.
-/

namespace OMA.R_oeis_a222114_R1
open OMA.S_oeis_a222114

/-- Every modulus that separates the values `6 * p_k * (p_k - 1)`, `1 ≤ k ≤ n`, is at least `p_n`. -/
def H1 : Prop := ∀ n m : ℕ, 3 ≤ n → m ∈ S n → pr n ≤ m

/-- The least modulus that separates the values `6 * p_k * (p_k - 1)`, `1 ≤ k ≤ n`, is prime. -/
def H2 : Prop := ∀ n m : ℕ, 3 ≤ n → IsLeast (S n) m → m.Prime

theorem key_identity (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) :
    6 * b * (b - 1) = 6 * a * (a - 1) + 6 * (b - a) * (a + b - 1) := by
  obtain ⟨c, rfl⟩ : ∃ c, a = c + 1 := ⟨a - 1, by omega⟩
  obtain ⟨d, rfl⟩ : ∃ d, b = c + 1 + d := ⟨b - (c + 1), by omega⟩
  have e1 : c + 1 - 1 = c := by omega
  have e2 : c + 1 + d - 1 = c + d := by omega
  have e3 : c + 1 + d - (c + 1) = d := by omega
  have e4 : c + 1 + (c + 1 + d) - 1 = 2 * c + 1 + d := by omega
  rw [e1, e2, e3, e4]
  ring

theorem mod_eq_of_dvd {m a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (h : m ∣ a + b - 1) :
    6 * a * (a - 1) % m = 6 * b * (b - 1) % m := by
  obtain ⟨t, ht⟩ : m ∣ 6 * (b - a) * (a + b - 1) := Dvd.dvd.mul_left h _
  rw [key_identity a b ha hab, ht, Nat.add_mul_mod_self_left]

theorem dvd_of_mod_eq {m a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b)
    (h : 6 * a * (a - 1) % m = 6 * b * (b - 1) % m) :
    m ∣ 6 * (b - a) * (a + b - 1) := by
  rw [key_identity a b ha hab] at h
  have h0 := Nat.sub_mod_eq_zero_of_mod_eq h.symm
  rw [Nat.add_sub_cancel_left] at h0
  exact Nat.dvd_of_mod_eq_zero h0

theorem pr_prime (k : ℕ) : (pr k).Prime := Nat.prime_nth_prime _

theorem pr_lt {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) : pr i < pr j :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)

theorem pr_mono {i j : ℕ} (hij : i ≤ j) : pr i ≤ pr j :=
  Nat.nth_monotone Nat.infinite_setOfPred_prime (by omega)

theorem pr_three : pr 3 = 5 := Nat.nth_prime_two_eq_five

theorem five_le_pr {n : ℕ} (hn : 3 ≤ n) : 5 ≤ pr n := pr_three ▸ pr_mono hn

/-- A prime `p ≥ p_n` dividing no `p_i + p_j - 1` separates the values. -/
theorem mem_S_of_good {n p : ℕ} (hn : 3 ≤ n) (hp : p.Prime) (hpn : pr n ≤ p)
    (hgood : ∀ i j : ℕ, 1 ≤ i → i < j → j ≤ n → ¬ p ∣ pr i + pr j - 1) : p ∈ S n := by
  have h5 : 5 ≤ p := le_trans (five_le_pr hn) hpn
  have key : ∀ i j : ℕ, 1 ≤ i → i < j → j ≤ n →
      6 * pr i * (pr i - 1) % p = 6 * pr j * (pr j - 1) % p → False := by
    intro i j hi hij hjn heq
    have hlt : pr i < pr j := pr_lt hi hij
    have h2i : 2 ≤ pr i := (pr_prime i).two_le
    have hd := dvd_of_mod_eq (by omega) hlt.le heq
    rcases (Nat.Prime.dvd_mul hp).mp hd with h | h
    · rcases (Nat.Prime.dvd_mul hp).mp h with h6 | hdiff
      · rcases (Nat.Prime.dvd_mul hp).mp (show p ∣ 2 * 3 from h6) with h' | h'
        · have := Nat.le_of_dvd (by norm_num) h'
          omega
        · have := Nat.le_of_dvd (by norm_num) h'
          omega
      · have hjp : pr j ≤ p := le_trans (pr_mono hjn) hpn
        have := Nat.le_of_dvd (by omega) hdiff
        omega
    · exact hgood i j hi hij hjn h
  show 1 < p ∧ Set.InjOn (fun k : ℕ => 6 * pr k * (pr k - 1) % p) (Set.Icc 1 n)
  refine ⟨hp.one_lt, ?_⟩
  intro i hi j hj hij
  simp only [Set.mem_Icc] at hi hj
  rcases lt_trichotomy i j with h | h | h
  · exact (key i j hi.1 h hj.2 hij).elim
  · exact h
  · exact (key j i hj.1 h hi.2 hij.symm).elim

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a222114.main := by
  intro h1 h2 n m hn hm
  have hmS : m ∈ S n := hm.1
  refine ⟨⟨h2 n m hn hm, h1 n m hn hmS, ?_⟩, ?_⟩
  · intro i j hi hij hjn hdvd
    have hlt : pr i < pr j := pr_lt hi hij
    have h2i : 2 ≤ pr i := (pr_prime i).two_le
    have heq := mod_eq_of_dvd (m := m) (by omega) hlt.le hdvd
    have hinj := hmS.2
    have : i = j := hinj (show i ∈ Set.Icc 1 n from ⟨hi, by omega⟩)
      (show j ∈ Set.Icc 1 n from ⟨by omega, hjn⟩) heq
    omega
  · intro p hp
    exact hm.2 (mem_S_of_good hn hp.1 hp.2.1 hp.2.2)

end OMA.R_oeis_a222114_R1
