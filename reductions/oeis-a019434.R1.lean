import OMAStatements.S_oeis_a019434

-- Reduction oeis-a019434.R1 of A019434: Fermat primes: primes of the form 2^(2^k) + 1, for some k >= 0.
-- Credit: @julianibarz
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of the Fermat-prime conjecture (OEIS A019434)

The target asserts that `{k : ℕ | (2 ^ (2 ^ k) + 1).Prime} = {0, 1, 2, 3, 4}`.
This file settles the first twenty Fermat numbers directly and proves the necessary direction of
Pépin's primality test (1877), splitting the remaining indices into three distinct regimes:

* Proved here: `F_0, ..., F_4` are prime (Fermat, 1640); `F_5, ..., F_19` are composite via
  explicit prime factors (Euler 1732 through Keller 2010) certified by repeated modular squaring;
  and for every `k ≥ 1`, if `F_k` is prime then `F_k ∣ 3 ^ (2 ^ (2 ^ k - 1)) + 1` (Pépin,
  C. R. Acad. Sci. Paris 85 (1877), 329-331).
* `H1` (known, explicit factors): `F_k` is composite for `21 ≤ k ≤ 32`, `k ≠ 24` (11 cases, all
  with explicit prime factors in Keller's tables; provable via repeated modular squaring).
* `H2` (known, Pépin test without known factors): Pépin's test fails for `F_20` (Young and Buell,
  Math. Comp. 50 (1988), 261-263) and `F_24` (Crandall, Mayer and Papadopoulos, Math. Comp. 72
  (2003), 1555-1572).
* `H3` (open frontier): `F_k` is composite for all `k ≥ 33`, starting at `F_33`, the smallest
  Fermat number of unknown primality status (see OEIS A019434; Křížek, Luca and Somer, 2001).
-/

namespace OMA.R_oeis_a019434_R1

/-- Known composite Fermat numbers in the consecutive frontier `5 ≤ k ≤ 32` beyond `F_19` that
have explicit prime factors in Keller's tables (`F_21, F_22, F_23` and `F_25, ..., F_32`). -/
def H1 : Prop :=
  ∀ k : ℕ, 21 ≤ k → k ≤ 32 → k ≠ 24 → ¬ (2 ^ (2 ^ k) + 1).Prime

/-- Pépin's test fails for `F_20` (Young and Buell, 1988) and `F_24` (Crandall, Mayer and
Papadopoulos, 2003); neither number has a known prime factor. -/
def H2 : Prop :=
  ¬ (2 ^ (2 ^ 20) + 1 ∣ 3 ^ (2 ^ (2 ^ 20 - 1)) + 1) ∧
    ¬ (2 ^ (2 ^ 24) + 1 ∣ 3 ^ (2 ^ (2 ^ 24 - 1)) + 1)

/-- The open frontier: every Fermat number `F_k` with `k ≥ 33` is composite (`F_33` is the
smallest Fermat number of unknown primality status). -/
def H3 : Prop :=
  ∀ k : ℕ, 33 ≤ k → ¬ (2 ^ (2 ^ k) + 1).Prime

/-- The five known Fermat primes `F_0 = 3, F_1 = 5, F_2 = 17, F_3 = 257, F_4 = 65537`. -/
lemma fermat_prime_le_four {k : ℕ} (hk : k ≤ 4) : (2 ^ (2 ^ k) + 1).Prime := by
  interval_cases k <;> norm_num

/-- Repeated squaring modulo `d` computes `2 ^ (2 ^ k) % d` without forming `2 ^ (2 ^ k)`. -/
lemma iter_sq_mod (d k : ℕ) : (fun r => r * r % d)^[k] (2 % d) = 2 ^ (2 ^ k) % d := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, ← sq, ← Nat.pow_mod, ← pow_mul, ← pow_succ]

/-- A proper divisor certified by repeated modular squaring shows `F_k` is composite. -/
lemma not_prime_of_iter (k d e : ℕ) (hd2 : 2 ≤ d) (hde : d < 2 ^ e) (hek : e ≤ 2 ^ k)
    (hrem : (fun r => r * r % d)^[k] (2 % d) + 1 = d) :
    ¬ (2 ^ (2 ^ k) + 1).Prime := by
  have hdvd : d ∣ 2 ^ (2 ^ k) + 1 := by
    rw [iter_sq_mod] at hrem
    have hdiv := Nat.div_add_mod (2 ^ (2 ^ k)) d
    refine ⟨2 ^ (2 ^ k) / d + 1, ?_⟩
    rw [mul_add, mul_one]
    omega
  have hlt : d < 2 ^ (2 ^ k) + 1 := by
    have hpow : 2 ^ e ≤ 2 ^ (2 ^ k) := Nat.pow_le_pow_right (by norm_num) hek
    omega
  exact Nat.not_prime_of_dvd_of_lt hdvd hd2 hlt

/-- The first fifteen composite Fermat numbers `F_5, ..., F_19` are composite, certified by known
prime factors (Euler 1732 through Keller 2010) via repeated modular squaring. -/
lemma fermat_composite_5_to_19 (k : ℕ) (hlo : 5 ≤ k) (hhi : k ≤ 19) :
    ¬ (2 ^ (2 ^ k) + 1).Prime := by
  interval_cases k
  · exact not_prime_of_iter 5 641 32 (by norm_num) (by norm_num) (by norm_num) rfl
  · exact not_prime_of_iter 6 274177 64 (by norm_num) (by norm_num) (by norm_num) rfl
  · exact not_prime_of_iter 7 59649589127497217 128 (by norm_num) (by norm_num) (by norm_num) rfl
  · exact not_prime_of_iter 8 1238926361552897 180 (by norm_num) (by norm_num) (by norm_num) rfl
  · exact not_prime_of_iter 9 2424833 180 (by norm_num) (by norm_num) (by norm_num) rfl
  · exact not_prime_of_iter 10 45592577 180 (by norm_num) (by norm_num) (by norm_num) rfl
  · exact not_prime_of_iter 11 319489 180 (by norm_num) (by norm_num) (by norm_num) rfl
  · exact not_prime_of_iter 12 114689 180 (by norm_num) (by norm_num) (by norm_num) rfl
  · exact not_prime_of_iter 13 2710954639361 180 (by norm_num) (by norm_num) (by norm_num) rfl
  · exact not_prime_of_iter 14 116928085873074369829035993834596371340386703423373313 180
      (by norm_num) (by norm_num) (by norm_num) rfl
  · exact not_prime_of_iter 15 1214251009 180 (by norm_num) (by norm_num) (by norm_num) rfl
  · exact not_prime_of_iter 16 825753601 180 (by norm_num) (by norm_num) (by norm_num) rfl
  · exact not_prime_of_iter 17 31065037602817 180 (by norm_num) (by norm_num) (by norm_num) rfl
  · exact not_prime_of_iter 18 13631489 180 (by norm_num) (by norm_num) (by norm_num) rfl
  · exact not_prime_of_iter 19 70525124609 180 (by norm_num) (by norm_num) (by norm_num) rfl

/-- Necessary condition of Pépin's primality test (1877): for every `k ≥ 1`, if `F_k = 2^(2^k) + 1`
is prime then `F_k ∣ 3^(2^(2^k - 1)) + 1`. -/
lemma pepin_necessary (k : ℕ) (hk : 1 ≤ k) (hp : (2 ^ (2 ^ k) + 1).Prime) :
    2 ^ (2 ^ k) + 1 ∣ 3 ^ (2 ^ (2 ^ k - 1)) + 1 := by
  let p := 2 ^ (2 ^ k) + 1
  have : Fact p.Prime := ⟨hp⟩
  have h2k : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have hp4 : p % 4 = 1 := by
    have hdvd : 4 ∣ 2 ^ (2 ^ k) := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ∣ 2 ^ (2 ^ k) := Nat.pow_dvd_pow 2 h2k
    obtain ⟨m, hm⟩ := hdvd
    change (2 ^ (2 ^ k) + 1) % 4 = 1
    omega
  have hp3 : p % 3 = 2 := by
    have hpow : 2 ^ (2 ^ k) % 3 = 1 := by
      have he : 2 ^ k = 2 * 2 ^ (k - 1) := by
        rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hk]
      rw [he, pow_mul, Nat.pow_mod]
      norm_num
    change (2 ^ (2 ^ k) + 1) % 3 = 2
    omega
  have hjac : jacobiSym 3 p = -1 := by
    have hodd : Odd (3 : ℕ) := by decide
    change jacobiSym ((3 : ℕ) : ℤ) p = -1
    rw [jacobiSym.quadratic_reciprocity_one_mod_four' hodd hp4]
    have hmod : jacobiSym (p : ℤ) 3 = jacobiSym 2 3 := by
      apply jacobiSym.mod_left'
      exact_mod_cast hp3
    rw [hmod, jacobiSym.at_two hodd, ZMod.χ₈_nat_eq_if_mod_eight]
    norm_num
  have hleg : legendreSym p 3 = -1 := by
    rw [jacobiSym.legendreSym.to_jacobiSym]
    exact hjac
  have hhalf : p / 2 = 2 ^ (2 ^ k - 1) := by
    have he : 2 ^ (2 ^ k) = 2 * 2 ^ (2 ^ k - 1) := by
      rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega)]
    change (2 ^ (2 ^ k) + 1) / 2 = 2 ^ (2 ^ k - 1)
    omega
  have heuler : (3 : ZMod p) ^ (2 ^ (2 ^ k - 1)) = -1 := by
    have h := legendreSym.eq_pow p (3 : ℤ)
    rw [hleg, hhalf] at h
    simpa using h.symm
  have hzero : ((3 ^ (2 ^ (2 ^ k - 1)) + 1 : ℕ) : ZMod p) = 0 := by
    push_cast
    rw [heuler]
    ring
  exact (ZMod.natCast_eq_zero_iff _ _).mp hzero

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a019434.main := by
  intro h1 h2 h3
  ext k
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hp
    by_contra hnot
    have hk5 : 5 ≤ k := by omega
    by_cases h19 : k ≤ 19
    · exact fermat_composite_5_to_19 k hk5 h19 hp
    · by_cases h20 : k = 20
      · subst h20
        exact h2.1 (pepin_necessary 20 (by norm_num) hp)
      · by_cases h24 : k = 24
        · subst h24
          exact h2.2 (pepin_necessary 24 (by norm_num) hp)
        · by_cases h32 : k ≤ 32
          · exact h1 k (by omega) h32 h24 hp
          · exact h3 k (by omega) hp
  · intro hk
    have hle : k ≤ 4 := by omega
    exact fermat_prime_le_four hle

end OMA.R_oeis_a019434_R1
