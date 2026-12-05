import OMAStatements.S_oeis_a290203
import Mathlib

-- Reduction oeis-a290203.R2 of A290203: two primes dividing every nontrivial binomial coefficient of m.
-- Credit: @7fff-zip
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A290203: a one-sided Lucas sieve leaves a very sparse residual set

The target (J. Shareshian and R. Woodroofe, Divisibility of binomial coefficients and generation
of alternating groups, Pacific J. Math. 292 (2018) 223-238, arXiv:1505.05143, Question 1.1; the
numbering below is that of arXiv v3): for every `m ≥ 2` there are primes `p, r` such that every
`C(m, k)`, `1 ≤ k ≤ m - 1`, is divisible by `p` or by `r`.

Proved here (`main`, from `H1`):
* `pow_dvd_of_not_dvd_choose`: if `p^a ∣ m`, `0 < k ≤ m` and `p ∤ C(m, k)`, then `p^a ∣ k`
  (from `m C(m-1, k-1) = k C(m, k)`).
* `sieve`: suppose `p^a ∣ m` (`p` prime) and `Q` is a prime such that no `k` with `0 < k < m`
  whose base-`Q` digits are all at most those of `m` (written `k % Q^j ≤ m % Q^j` for every `j`)
  is divisible by `p^a`. Then `p` and `Q` work for `m`: if neither divides `C(m, k)`, the
  previous item gives `p^a ∣ k`, and `H1` (no carry) says that the digits of `k` lie below
  those of `m`.
* `main`: every `m` admitting such a triple `(p, a, Q)` is settled by `sieve`; the remaining
  `m` are exactly the domain of `H2`.
* How small the domain of `H2` is, proved here as well:
  - `sieve_two_prime_powers`: every `m = p^a r^b` (at most two prime factors) admits a triple;
  - `sieve_window`: if `p^a ∣ m` and some prime power `r^b` satisfies `r^b ≤ m < r^b + p^a`,
    then `m` admits a triple. With `b = 1` and `r` the largest prime below `m` this is the
    remark of the OEIS entry (Lucas's theorem settles every `m` outside A290203), and the
    prime-power form is part (A) of the Sieve Lemma 1.8 of Shareshian-Woodroofe (its part (B),
    `p ∣ m` prime and `r + 2 < m < r + p`, is the case `a = b = 1`). So the domain of `H2`
    contains no `m` with at most two prime factors and is contained in A290203 (if the largest
    prime power `d ∣ m` equals `m - r`, then `d = r` and `m = 2r`).
  Computed outside Lean (python, exhaustive over the primes `Q ≤ m` and the prime powers
  `p^a ∥ m`): among `2 ≤ m ≤ 30000` the domain of `H2` is only `{14280, 17290, 22610}`, while
  A290203 has 52 terms there (126, 210, 330, 630, 1144, ...). These three do have good pairs,
  `(2, 59)`, `(5, 2161)` and `(2, 7)` (checked on the exact binomial coefficients), which the
  one-sided sieve does not detect.

Left as hypotheses:
* `H1` (E. Kummer, J. reine angew. Math. 44 (1852) 93-146: the exponent of `Q` in `C(m, k)` is
  the number of carries when adding `k` and `m - k` in base `Q`): if `Q ∤ C(m, k)` then
  `k % Q^j ≤ m % Q^j` for every `j`. Classical, and a short corollary of Mathlib's
  `padicValNat_choose`; a kernel-checked proof is held, to be filed as its step.
* `H2` (open): the target for the `m` that admit no triple. Evidence: (i) a computation, not a
  proof: Shareshian and Woodroofe verified their Condition (2), which implies the target, for
  every `m ≤ 10^9` (their Proposition 1.7), so `H2` holds for `m ≤ 10^9`; (ii) the domain of
  `H2` is very sparse: the proof of their Theorem 1.5 (their section 5) uses only Sieve Lemma
  1.8 (B), every case of which is a case of `sieve_window` (`a = b = 1`), so it shows that the
  domain of `H2` has upper asymptotic density at most `ρ(20) < 10^(-28)` (Jia's short-interval
  primes and Dickman's smooth-number count), and density `0` under the Riemann hypothesis or
  Cramér's conjecture. No structural reason is known why the target should hold on the
  domain of `H2`, and we do not know whether that domain is finite.
-/

namespace OMA.R_oeis_a290203_R2

/-- Kummer's no-carry lemma: if the prime `Q` does not divide `C(m, k)`, then every base-`Q`
truncation of `k` is at most the corresponding truncation of `m`. -/
def H1 : Prop :=
  ∀ Q m k j : ℕ, Q.Prime → k ≤ m → ¬ Q ∣ m.choose k → k % Q ^ j ≤ m % Q ^ j

/-- The open part: the target for the `m ≥ 2` admitting no sieve triple `(p, a, Q)`, i.e. no
prime power `p^a ∣ m` and prime `Q` such that `p^a` divides no `k ∈ (0, m)` whose base-`Q`
digits lie below those of `m`. -/
def H2 : Prop :=
  ∀ m : ℕ, 2 ≤ m →
    (¬ ∃ p a Q : ℕ, p.Prime ∧ Q.Prime ∧ p ^ a ∣ m ∧
      ∀ k : ℕ, 0 < k → k < m → (∀ j : ℕ, k % Q ^ j ≤ m % Q ^ j) → ¬ p ^ a ∣ k) →
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ m - 1 → p ∣ m.choose k ∨ r ∣ m.choose k

-- Proved part.

/-- If `p^a ∣ m`, `0 < k ≤ m` and the prime `p` does not divide `C(m, k)`, then `p^a ∣ k`. -/
theorem pow_dvd_of_not_dvd_choose {p a m k : ℕ} (hp : p.Prime) (hpa : p ^ a ∣ m)
    (hk0 : 0 < k) (hkm : k ≤ m) (hnd : ¬ p ∣ m.choose k) : p ^ a ∣ k := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
  have key : (n + 1) * n.choose i = (n + 1).choose (i + 1) * (i + 1) :=
    Nat.add_one_mul_choose_eq n i
  have hcop : (p ^ a).Coprime ((n + 1).choose (i + 1)) :=
    Nat.Coprime.pow_left a ((Nat.Prime.coprime_iff_not_dvd hp).2 hnd)
  have hdvd : p ^ a ∣ (n + 1).choose (i + 1) * (i + 1) := by
    rw [← key]
    exact Dvd.dvd.mul_right hpa _
  exact hcop.dvd_of_dvd_mul_left hdvd

/-- The sieve: a triple `(p, a, Q)` as in `H2` gives the pair `p, Q`. -/
theorem sieve (h1 : H1) {m p a Q : ℕ} (hp : p.Prime) (hQ : Q.Prime) (hpa : p ^ a ∣ m)
    (hsep : ∀ k : ℕ, 0 < k → k < m → (∀ j : ℕ, k % Q ^ j ≤ m % Q ^ j) → ¬ p ^ a ∣ k) :
    ∀ k : ℕ, 1 ≤ k → k ≤ m - 1 → p ∣ m.choose k ∨ Q ∣ m.choose k := by
  intro k hk1 hk2
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hpn, hQn⟩ := hcon
  have hkm : k < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h
      simp at hk2
      omega
    · omega
  have hpk : p ^ a ∣ k := pow_dvd_of_not_dvd_choose hp hpa (by omega) hkm.le hpn
  exact hsep k (by omega) hkm (fun j => h1 Q m k j hQ hkm.le hQn) hpk

/-- Every `m = p^a r^b` with `p, r` prime admits a sieve triple: take `Q = r`, and use the
digit condition at `j = b`. -/
theorem sieve_two_prime_powers {m p a r b : ℕ} (hp : p.Prime) (hr : r.Prime)
    (hm : m = p ^ a * r ^ b) :
    ∃ p' a' Q : ℕ, p'.Prime ∧ Q.Prime ∧ p' ^ a' ∣ m ∧
      ∀ k : ℕ, 0 < k → k < m → (∀ j : ℕ, k % Q ^ j ≤ m % Q ^ j) → ¬ p' ^ a' ∣ k := by
  by_cases hpr : p = r
  · subst hpr
    refine ⟨p, a + b, p, hp, hp, by rw [hm, pow_add], ?_⟩
    intro k hk0 hkm hdig hdk
    have hm' : m = p ^ (a + b) := by rw [hm, pow_add]
    rw [hm'] at hkm
    exact absurd (Nat.le_of_dvd hk0 hdk) (by omega)
  · refine ⟨p, a, r, hp, hr, ⟨r ^ b, hm⟩, ?_⟩
    intro k hk0 hkm hdig hdk
    have h0 : m % r ^ b = 0 := by
      rw [hm]
      exact Nat.mul_mod_left _ _
    have hrk : r ^ b ∣ k := by
      have := hdig b
      rw [h0] at this
      exact Nat.dvd_of_mod_eq_zero (Nat.le_zero.mp this)
    have hcop : (p ^ a).Coprime (r ^ b) :=
      Nat.Coprime.pow a b ((Nat.coprime_primes hp hr).2 hpr)
    have hmk : m ∣ k := by
      rw [hm]
      exact hcop.mul_dvd_of_dvd_of_dvd hdk hrk
    exact absurd (Nat.le_of_dvd hk0 hmk) (by omega)

/-- The window sieve (Lucas; Shareshian-Woodroofe, Sieve Lemma (A)): if `p^a ∣ m` and the prime
power `r^b` satisfies `r^b ≤ m < r^b + p^a`, then `m` admits a sieve triple. -/
theorem sieve_window {m p a r b : ℕ} (hp : p.Prime) (hr : r.Prime) (hpa : p ^ a ∣ m)
    (hlo : r ^ b ≤ m) (hhi : m < r ^ b + p ^ a) :
    ∃ p' a' Q : ℕ, p'.Prime ∧ Q.Prime ∧ p' ^ a' ∣ m ∧
      ∀ k : ℕ, 0 < k → k < m → (∀ j : ℕ, k % Q ^ j ≤ m % Q ^ j) → ¬ p' ^ a' ∣ k := by
  refine ⟨p, a, r, hp, hr, hpa, ?_⟩
  intro k hk0 hkm hdig hdk
  have hrb : 0 < r ^ b := pow_pos hr.pos b
  have hm0 : 0 < m := lt_of_lt_of_le hk0 hkm.le
  have hPm : p ^ a ≤ m := Nat.le_of_dvd hm0 hpa
  by_cases h2 : 2 * r ^ b ≤ m
  · -- then `p^a > m / 2`, so `p^a = m`
    obtain ⟨c, hc⟩ := hpa
    have hc1 : c = 1 := by
      rcases Nat.lt_or_ge c 2 with h | h
      · interval_cases c
        · simp at hc; omega
        · rfl
      · exfalso
        have : p ^ a * 2 ≤ p ^ a * c := Nat.mul_le_mul_left _ h
        omega
    subst hc1
    rw [mul_one] at hc
    rw [hc] at hkm
    exact absurd (Nat.le_of_dvd hk0 hdk) (by omega)
  · push Not at h2
    have hmod : m % r ^ b = m - r ^ b := by
      rw [Nat.mod_eq_sub_mod hlo, Nat.mod_eq_of_lt (by omega)]
    have hd := hdig b
    rw [hmod] at hd
    by_cases hkr : k < r ^ b
    · rw [Nat.mod_eq_of_lt hkr] at hd
      exact absurd (Nat.le_of_dvd hk0 hdk) (by omega)
    · push Not at hkr
      have hkmod : k % r ^ b = k - r ^ b := by
        rw [Nat.mod_eq_sub_mod hkr, Nat.mod_eq_of_lt (by omega)]
      rw [hkmod] at hd
      have hsub : p ^ a ∣ m - k := Nat.dvd_sub hpa hdk
      exact absurd (Nat.le_of_dvd (by omega) hsub) (by omega)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a290203.main := by
  intro h1 h2 m hm
  by_cases hc : ∃ p a Q : ℕ, p.Prime ∧ Q.Prime ∧ p ^ a ∣ m ∧
      ∀ k : ℕ, 0 < k → k < m → (∀ j : ℕ, k % Q ^ j ≤ m % Q ^ j) → ¬ p ^ a ∣ k
  · obtain ⟨p, a, Q, hp, hQ, hpa, hsep⟩ := hc
    exact ⟨p, Q, hp, hQ, sieve h1 hp hQ hpa hsep⟩
  · exact h2 m hm hc

end OMA.R_oeis_a290203_R2
