import OMAStatements.S_arxiv_2511_19744

-- Reduction arxiv-2511.19744.R2 of Toda primes
-- Credit: @SulkBash
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Toda primes (McKean, Conjecture 1.3): only the two one-sided cases are hard

Target: `OMA.S_arxiv_2511_19744.main`, every positive integer `n` has two distinct Toda primes,
where a Toda prime of `n` is an odd prime `p` with `p - 1 ∣ 4n` and `gcd(p, 4n / (p - 1)) = 1`.

Since `2 ∣ 4n` and `4 ∣ 4n`, the primes `3` and `5` are Toda primes of `n` unless they divide `n`.
This file proves that the conjecture holds for all `n` once it holds in the two one-sided cases,
and only for odd squarefree `n`:

* `H1`: if `n` is odd and squarefree, `5 ∣ n` and `3 ∤ n`, then `n` has a Toda prime other than `3`
  (so `t(n) ≥ 2`, as `3` is one); in McKean's words, `t(5a) ≥ 2` for `a` coprime to `15`;
* `H2`: if `n` is odd and squarefree, `3 ∣ n` and `5 ∤ n`, then `n` has a Toda prime other than `5`;

and in both only for "self-generated" `n`: every prime factor `r` of `n` has `r - 1 ∣ 4n`.
So `H1` says exactly that no finite set `S ∋ 5` of primes, `3 ∉ S`, is a fixed point of
`S ↦ {q odd prime, q ≠ 3 : q - 1 ∣ 4 ∏ S}`, i.e. that the `3`-avoiding closure of `{5}`
(`5, 11, 23, 47, 461, 941, ...`) is infinite; `H2` says the same for the `5`-avoiding closure of `{3}`
(`3, 7, 13, 29, 43, 53, 59, 79, 107, 157, ...`).

In particular the whole case `15 ∣ n` follows by induction, and nothing beyond `H1` and `H2` is
needed (McKean's Theorem 1.5 assumes his Conjecture 1.4 for every multiple of `3`).

The argument, by strong induction on `n`:
* If `2 ∣ n` or `r² ∣ n` for a prime `r`, then `m = n / 2` or `m = n / r` has the same odd prime
  factors, so every Toda prime of `m` is a Toda prime of `n` (`isTodaPrime_mul`).
* If a prime `r ∣ n` has `r - 1 ∤ 4n`, then `r` is not a Toda prime of `m = n / r`, so again every
  Toda prime of `m` is one of `n`.
* If `n` is odd, squarefree and `15 ∣ n`, assume `n` has at most one Toda prime. For each prime
  `r ∣ n`, the induction hypothesis gives two Toda primes of `n / r`, and one of them, `b ≠ r`, is a
  Toda prime of `n`. So all these `b` are one and the same prime `a`, and `a - 1 ∣ 4n / r` for
  every prime `r ∣ n`. An odd prime `r ∣ gcd(a - 1, n)` would then give `r² ∣ n`, so
  `a - 1` is coprime to `n` and `a - 1 ∣ 4`, i.e. `a ∈ {3, 5}`. But `3` and `5` divide `n`, and a
  Toda prime never divides `n`: a contradiction.
-/

namespace OMA.R_arxiv_2511_19744_R2

open OMA.S_arxiv_2511_19744

/-- Conjecture 1.3 for odd squarefree multiples of `5` prime to `3`: a Toda prime besides `3`. -/
def H1 : Prop :=
  ∀ n : ℕ, Squarefree n → Odd n → ¬ 3 ∣ n → 5 ∣ n → (∀ p : ℕ, p.Prime → p ∣ n → (p - 1) ∣ 4 * n) →
    ∃ p : ℕ, p ≠ 3 ∧ IsTodaPrime n p

/-- Conjecture 1.3 for odd squarefree multiples of `3` prime to `5`: a Toda prime besides `5`. -/
def H2 : Prop :=
  ∀ n : ℕ, Squarefree n → Odd n → 3 ∣ n → ¬ 5 ∣ n → (∀ p : ℕ, p.Prime → p ∣ n → (p - 1) ∣ 4 * n) →
    ∃ p : ℕ, p ≠ 5 ∧ IsTodaPrime n p

/-- For an odd prime `p` with `p - 1 ∣ 4n` and `p ∤ n`, `p` is a Toda prime of `n`. -/
lemma isTodaPrime_of {n p : ℕ} (hp : p.Prime) (hodd : Odd p) (hd : (p - 1) ∣ 4 * n)
    (hpn : ¬ p ∣ n) : IsTodaPrime n p := by
  have hp2 : p ≠ 2 := fun h => by subst h; exact absurd hodd (by decide)
  have hp4 : ¬ p ∣ 4 := fun h4 => by
    have : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 by simpa using h4)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 this)
  refine ⟨hp, hodd, hd, (Nat.Prime.coprime_iff_not_dvd hp).2 fun h => ?_⟩
  have h4n : p ∣ 4 * n := h.trans (Nat.div_dvd_of_dvd hd)
  rcases (Nat.Prime.dvd_mul hp).1 h4n with h1 | h1
  · exact hp4 h1
  · exact hpn h1

/-- A Toda prime of `n` never divides `n`. -/
lemma not_dvd_of_isTodaPrime {n p : ℕ} (h : IsTodaPrime n p) : ¬ p ∣ n := by
  obtain ⟨hp, -, hd, hc⟩ := h
  intro hpn
  have h4 : p ∣ 4 * n / (p - 1) * (p - 1) := by
    rw [Nat.div_mul_cancel hd]; exact Dvd.dvd.mul_left hpn 4
  have h2 := hp.two_le
  rcases (Nat.Prime.dvd_mul hp).1 h4 with h | h
  · exact hp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd hc h)
  · have := Nat.le_of_dvd (by omega) h
    omega

lemma toda3 {n : ℕ} (h : ¬ 3 ∣ n) : IsTodaPrime n 3 :=
  isTodaPrime_of Nat.prime_three (by decide) ⟨2 * n, by ring⟩ h

lemma toda5 {n : ℕ} (h : ¬ 5 ∣ n) : IsTodaPrime n 5 :=
  isTodaPrime_of (by norm_num) (by decide) ⟨n, by ring⟩ h

/-- A Toda prime of `m` is a Toda prime of `r * m` as long as it still does not divide. -/
lemma isTodaPrime_mul {r m p : ℕ} (h : IsTodaPrime m p) (hpr : p ∣ r * m → p ∣ m) :
    IsTodaPrime (r * m) p :=
  isTodaPrime_of h.1 h.2.1 (h.2.2.1.trans (Nat.mul_dvd_mul_left 4 (Dvd.intro_left r rfl)))
    (fun hh => not_dvd_of_isTodaPrime h (hpr hh))

/-- A Toda prime does not divide `2`. -/
lemma not_dvd_two {n p : ℕ} (h : IsTodaPrime n p) : ¬ p ∣ 2 := by
  intro hd
  have h1 := Nat.le_of_dvd two_pos hd
  have h2 := h.1.two_le
  have : p = 2 := by omega
  subst this
  exact absurd h.2.1 (by decide)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2511_19744.main := by
  intro h1 h2 n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn
  -- even `n`: pass to `n / 2`
  by_cases he : 2 ∣ n
  · obtain ⟨m, rfl⟩ := he
    obtain ⟨p, q, hpq, hp, hq⟩ := ih m (by omega) (by omega)
    exact ⟨p, q, hpq,
      isTodaPrime_mul hp fun hd => ((Nat.Prime.dvd_mul hp.1).1 hd).resolve_left (not_dvd_two hp),
      isTodaPrime_mul hq fun hd => ((Nat.Prime.dvd_mul hq.1).1 hd).resolve_left (not_dvd_two hq)⟩
  have hodd : Odd n := Nat.odd_iff.2 (by omega)
  -- non-squarefree `n`: pass to `n / r` where `r² ∣ n`
  by_cases hsq : Squarefree n
  swap
  · rw [Nat.squarefree_iff_prime_squarefree] at hsq
    push Not at hsq
    obtain ⟨r, hr, c, hc⟩ := hsq
    have hn' : n = r * (r * c) := by rw [hc]; ring
    subst hn'
    have hm : 0 < r * c := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hn
    have hr2 := hr.two_le
    obtain ⟨p, q, hpq, hp, hq⟩ := ih (r * c) (by nlinarith) hm
    have key : ∀ b, IsTodaPrime (r * c) b → b ∣ r * (r * c) → b ∣ r * c := by
      intro b _ hd
      rcases (Nat.Prime.dvd_mul (by exact ‹IsTodaPrime (r * c) b›.1)).1 hd with h | h
      · have hbr : b = r :=
          (Nat.prime_dvd_prime_iff_eq ‹IsTodaPrime (r * c) b›.1 hr).1 h
        rw [hbr]; exact dvd_mul_right r c
      · exact h
    exact ⟨p, q, hpq, isTodaPrime_mul hp (key p hp), isTodaPrime_mul hq (key q hq)⟩
  -- a prime factor `r` of `n` with `r - 1 ∤ 4n`: pass to `n / r`
  by_cases hgen : ∀ p : ℕ, p.Prime → p ∣ n → (p - 1) ∣ 4 * n
  swap
  · push Not at hgen
    obtain ⟨r, hr, hrn, hr1⟩ := hgen
    obtain ⟨m, rfl⟩ := hrn
    have hm : 0 < m := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hn
    have hr2 := hr.two_le
    obtain ⟨p, q, hpq, hp, hq⟩ := ih m (by nlinarith) hm
    have key : ∀ b, IsTodaPrime m b → IsTodaPrime (r * m) b := fun b hb =>
      isTodaPrime_mul hb fun hd => ((Nat.Prime.dvd_mul hb.1).1 hd).resolve_left fun h => by
        have hbr : b = r := (Nat.prime_dvd_prime_iff_eq hb.1 hr).1 h
        rw [hbr] at hb
        exact hr1 (hb.2.2.1.trans (Nat.mul_dvd_mul_left 4 (Dvd.intro_left r rfl)))
    exact ⟨p, q, hpq, key p hp, key q hq⟩
  -- odd squarefree `n` all of whose prime factors `r` have `r - 1 ∣ 4n`
  by_cases h3 : 3 ∣ n
  · by_cases h5 : 5 ∣ n
    · -- the case `15 ∣ n`, by the induction hypothesis
      by_contra hne
      push Not at hne
      have hb : ∀ r, r.Prime → r ∣ n → ∃ b, IsTodaPrime (n / r) b ∧ IsTodaPrime n b := by
        intro r hr hrn
        obtain ⟨m, rfl⟩ := hrn
        have hm : 0 < m := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hn
        have hr2 := hr.two_le
        rw [Nat.mul_div_cancel_left m hr.pos]
        obtain ⟨p, q, hpq, hp, hq⟩ := ih m (by nlinarith) hm
        have key : ∀ b, IsTodaPrime m b → b ≠ r → IsTodaPrime (r * m) b := fun b hb hbr =>
          isTodaPrime_mul hb fun hd => ((Nat.Prime.dvd_mul hb.1).1 hd).resolve_left
            fun h => hbr ((Nat.prime_dvd_prime_iff_eq hb.1 hr).1 h)
        by_cases hpr : p = r
        · exact ⟨q, hq, key q hq fun h => hpq (hpr.trans h.symm)⟩
        · exact ⟨p, hp, key p hp hpr⟩
      obtain ⟨a, -, ha⟩ := hb 3 Nat.prime_three h3
      have hall : ∀ r, r.Prime → r ∣ n → (a - 1) ∣ 4 * (n / r) := by
        intro r hr hrn
        obtain ⟨b, hb1, hb2⟩ := hb r hr hrn
        have hba : b = a := by
          by_contra hba
          exact hne b a hba hb2 ha
        rw [← hba]
        exact hb1.2.2.1
      have hcop : Nat.Coprime (a - 1) n := by
        apply Nat.coprime_of_dvd
        intro r hr hra hrn
        have hr4 : ¬ r ∣ 4 := by
          intro h
          rcases (Nat.Prime.dvd_mul hr).1 (show r ∣ 2 * 2 from h) with h' | h' <;>
          · have : r = 2 := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 h'
            subst this
            exact he hrn
        have hrr : r ∣ n / r :=
          ((Nat.Prime.dvd_mul hr).1 (hra.trans (hall r hr hrn))).resolve_left hr4
        have hsq' : r * r ∣ n := by
          obtain ⟨m, hm⟩ := hrn
          rw [hm, Nat.mul_div_cancel_left m hr.pos] at hrr
          rw [hm]
          exact Nat.mul_dvd_mul_left r hrr
        exact hr.one_lt.ne' (Nat.isUnit_iff.1 (hsq r hsq'))
      have h4 : (a - 1) ∣ 4 := hcop.dvd_of_dvd_mul_right ha.2.2.1
      have ha5 : a ≤ 5 := by
        have := Nat.le_of_dvd (by norm_num) h4
        omega
      have ha2 := ha.1.two_le
      interval_cases a
      · exact absurd ha.2.1 (by decide)
      · exact not_dvd_of_isTodaPrime ha h3
      · exact absurd ha.1 (by decide)
      · exact not_dvd_of_isTodaPrime ha h5
    · obtain ⟨p, hp5, hp⟩ := h2 n hsq hodd h3 h5 hgen
      exact ⟨5, p, fun h => hp5 h.symm, toda5 h5, hp⟩
  · by_cases h5 : 5 ∣ n
    · obtain ⟨p, hp3, hp⟩ := h1 n hsq hodd h3 h5 hgen
      exact ⟨3, p, fun h => hp3 h.symm, toda3 h3, hp⟩
    · exact ⟨3, 5, by decide, toda3 h3, toda5 h5⟩

end OMA.R_arxiv_2511_19744_R2
