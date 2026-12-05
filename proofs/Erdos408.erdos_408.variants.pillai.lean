import FormalConjectures.ErdosProblems.«408»

/-! Pillai's bounds for the iterated totient.

Let `c` be the completely additive function with `c p = c (p / 2) + 1` at primes (Shapiro's function),
defined directly by recursion over `primeFactorsList`, so additivity is a permutation of lists.
Strong induction gives `2 ^ c m ≤ m ≤ 3 ^ c m`, and induction on primes gives `c (φ (2 * m)) = c m`.
Hence `c` drops by one along even iterates, and `φ^[k + 1] m = 1 ↔ c (φ m) ≤ k`, which gives both bounds.

Reused from the incumbent proof (it credits no author): the idea of controlling the lower bound with a
completely additive corrected totient height; the bound `m ≤ 3 ^ height` by strong induction splitting off a
prime factor; additivity over a prime, splitting on whether it divides the cofactor; the split of `n` into
even `2 * t` and odd in the lower bound `n ≤ 2 * 3 ^ k`; `2 ^ k ≤ n` from evenness of totients; the use of
`Nat.sInf_le` and `le_csInf` for `f`, with an `rintro` split of the exponent; and the final conversion to
real logarithms through `Nat.floor_le_of_le`, `Nat.le_floor`, `div_le_iff₀` and `le_div_iff₀`. -/

open Erdos408 Nat

def c (n : ℕ) : ℕ := (n.primeFactorsList.attach.map fun p => c (p.1 / 2) + 1).sum
decreasing_by
  have := le_of_mem_primeFactorsList p.2
  have := pos_of_mem_primeFactorsList p.2
  omega

lemma cc (n) : c n = (n.primeFactorsList.map fun p => c (p / 2) + 1).sum := by
  rw [c]
  simp

lemma mul {a b} (h : a ≠ 0) (k : b ≠ 0) : c (a * b) = c a + c b := by
  rw [cc, cc a, cc b, ((perm_primeFactorsList_mul h k).map _).sum_eq, List.map_append, List.sum_append]

lemma prm {p} (h : p.Prime) : c p = c (p / 2) + 1 := by
  simp [cc p, primeFactorsList_prime h]

lemma one : c 1 = 0 := by
  simp [cc 1]

lemma two {t} (h : t ≠ 0) : c (2 * t) = c t + 1 := by
  simp [mul two_ne_zero h, prm prime_two, add_comm, one]

lemma bound (m) (h : m ≠ 0) : 2 ^ c m ≤ m ∧ m ≤ 3 ^ c m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    obtain rfl | k := eq_or_ne m 1
    · simp [one]
    obtain ⟨p, hp, d, rfl⟩ := exists_prime_and_dvd k
    have hd := right_ne_zero_of_mul h
    have := hp.two_le
    have := ih (p / 2) (by have := Nat.le_mul_of_pos_right p hd.bot_lt; omega) (by omega)
    have B := ih d (lt_mul_left hd.bot_lt hp.one_lt) hd
    rw [mul hp.ne_zero hd, prm hp]
    simp only [pow_add, pow_one]
    exact ⟨Nat.mul_le_mul (by omega) B.1, Nat.mul_le_mul (by omega) B.2⟩

lemma even (m) : c (φ (2 * m)) = c m := by
  induction m using induction_on_primes with
  | zero => rfl
  | one => rfl
  | prime_mul p a hp ih =>
    obtain rfl | h := eq_or_ne a 0
    · simp
    have q : φ (2 * a) ≠ 0 := by simpa
    rw [mul_left_comm, mul hp.ne_zero h, ← ih]
    by_cases k : p ∣ 2 * a
    · rw [totient_mul_of_prime_of_dvd hp k, mul hp.ne_zero q]
    · obtain ⟨t, rfl⟩ := hp.odd_of_ne_two (by rintro rfl; simp at k)
      have := hp.two_le
      rw [totient_mul_of_prime_of_not_dvd hp k, prm hp, mul (by omega) q, add_tsub_cancel_right,
        two (by omega), show (2 * t + 1) / 2 = t by omega]
lemma iter (k : ℕ) : ∀ m ≠ 0, φ^[k + 1] m = 1 ↔ c (φ m) ≤ k := by
  induction k with
  | zero =>
    intro m h
    have := bound (φ m) (by simpa)
    exact ⟨fun h ↦ by simp_all [one], fun h ↦ by simp_all; omega⟩
  | succ k ih =>
    intro m h
    refine (ih _ (by simpa)).trans ?_
    obtain g | g := le_or_gt m 2
    · interval_cases m <;> simp_all [one]
    obtain ⟨t, g⟩ := (totient_even g).two_dvd
    rw [g, even, two (by rintro rfl; simp_all), Nat.add_le_add_iff_right]

theorem OMA.solution : type_of% @Erdos408.erdos_408.variants.pillai := by
  intro n hn
  have h : n ≠ 0 := by omega
  have l : n ≤ 2 * 3 ^ c (φ n) := by
    obtain ⟨t, rfl⟩ | g := n.even_or_odd
    · rw [← two_mul, even]
      have := (bound t (by omega)).2
      omega
    · rw [← totient_two_mul_of_odd g, even]
      have := (bound n h).2
      omega
  have u := (bound (φ n) (by simpa)).1.trans (totient_le n)
  have i := fun k ↦ iter k n h
  constructor
  · refine le_csInf ⟨_, le_add_left _ _, (i _).2 le_rfl⟩ ?_
    rintro (_ | k) ⟨_, g⟩
    · omega
    refine Nat.succ_le_succ (floor_le_of_le ((div_le_iff₀ (Real.log_pos (by norm_num))).2 ?_))
    rw [← Real.log_div (by simpa) (by simp), ← Real.log_pow]
    refine Real.log_le_log (by positivity) ((div_le_iff₀' two_pos).2 ?_)
    exact_mod_cast l.trans (by gcongr; simp; exact (i k).1 g)
  · refine Nat.sInf_le ⟨le_add_left _ _, (i _).2 (le_floor ((le_div_iff₀ (Real.log_pos (by norm_num))).2 ?_))⟩
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast u)
