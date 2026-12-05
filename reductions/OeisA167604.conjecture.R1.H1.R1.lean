import OMAReductions.R_OeisA167604_conjecture_R1

/-!
# Capture step of Chua's sequence from the residue theorem (`OeisA167604.conjecture.R1.H1.R1`)

The step: at a prefix of length `m` containing every prime below `p`, if `-product m` is a square
modulo `p`, then `p` already occurs or is the next term.

* `H1` (residue theorem, Booker-Pomerance, Theorem 1, in the weak form `± r`): every nonzero
  residue modulo a prime `p` is, up to sign, a product of distinct primes below `p`. It no longer
  mentions the sequence. (For `p ≥ 11` Booker and Pomerance prove the stronger statement without
  the sign; for `p ≤ 7` the sign handles the exceptions `4 mod 5` and `4 mod 7`.)
* `H2` (structure of the sequence): every `product m` is squarefree and its prime divisors are
  exactly the terms `a 1, …, a m`.

`main`: let `N = product m` and `x ^ 2 ≡ -N (mod p)`. If `p ∣ N`, then `p` is a term by `H2`.
Otherwise `x ≢ 0`, and `H1` gives a product `d` of distinct primes below `p` with `d ^ 2 ≡ x ^ 2`.
Each such prime is a term, so `d ∣ N`, and `d * (d + N / d) = d ^ 2 + N ≡ 0` with `p ∤ d`,
so `p` divides `d + N / d` and hence the product defining `next N`: `minFac ≤ p`. Conversely a prime
`r < p` divides `N` (it is a term), so it divides exactly one of `e` and `N / e` for each divisor
`e` (as `N` is squarefree), hence no factor `e + N / e`: `minFac ≥ p`. So `a (m + 1) = p`.
-/

-- Credit: @muhuuh

namespace OMA.R_OeisA167604_conjecture_R1_H1_R1

open OeisA167604

/-- Residue theorem, weak form: every nonzero residue modulo a prime `p` is, up to sign, a product
of distinct primes below `p`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → ∀ x : ZMod p, x ≠ 0 →
    ∃ T : Finset ℕ, (∀ q ∈ T, q.Prime ∧ q < p) ∧ (∏ q ∈ T, (q : ZMod p)) ^ 2 = x ^ 2

/-- Structure of Chua's sequence: `product m` is squarefree and its prime divisors are exactly
the terms `a 1, …, a m`. -/
def H2 : Prop :=
  ∀ m : ℕ, Squarefree (product m) ∧
    ∀ q : ℕ, q.Prime → (q ∣ product m ↔ ∃ i, 1 ≤ i ∧ i ≤ m ∧ a i = q)

/-- A prime dividing a squarefree `N` divides no `e + N / e` with `e ∣ N`. -/
theorem not_dvd_shift {N r e : ℕ} (hN : Squarefree N) (hr : r.Prime) (hrN : r ∣ N) (he : e ∣ N) :
    ¬ r ∣ e + N / e := by
  intro hre
  have hmul : e * (N / e) = N := Nat.mul_div_cancel' he
  have hboth : r ∣ e ∧ r ∣ N / e := by
    rcases (Nat.Prime.dvd_mul hr).1 (hmul ▸ hrN) with h | h
    · exact ⟨h, (Nat.dvd_add_right h).1 hre⟩
    · exact ⟨(Nat.dvd_add_left h).1 hre, h⟩
  have hrr : r * r ∣ N := hmul ▸ Nat.mul_dvd_mul hboth.1 hboth.2
  exact hr.one_lt.ne' (Nat.isUnit_iff.mp (hN r hrr))

theorem main : H1 → H2 → OMA.R_OeisA167604_conjecture_R1.H1 := by
  intro hres hstr p m hp _h7 hcov hsq
  obtain ⟨x, hx⟩ := hsq
  obtain ⟨hsqf, hdiv⟩ := hstr m
  have hN0 : product m ≠ 0 := hsqf.ne_zero
  by_cases hpN : p ∣ product m
  · exact Or.inl ((hdiv p hp).1 hpN)
  right
  have : Fact p.Prime := ⟨hp⟩
  -- `x ^ 2 + N ≡ 0 (mod p)`
  have hxN : ((x : ZMod p)) ^ 2 + (product m : ZMod p) = 0 := by
    have h := (ZMod.natCast_eq_zero_iff (x ^ 2 + product m) p).2 hx
    push_cast at h
    exact h
  have hx0 : (x : ZMod p) ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero, zero_add] at hxN
    exact hpN ((ZMod.natCast_eq_zero_iff _ p).1 hxN)
  obtain ⟨T, hT, hTsq⟩ := hres p hp (x : ZMod p) hx0
  obtain ⟨d, hd⟩ : ∃ d : ℕ, d = ∏ q ∈ T, q := ⟨_, rfl⟩
  -- `d ∣ N`
  have hdN : d ∣ product m := by
    rw [hd]
    apply Finset.prod_primes_dvd
    · intro q hq
      exact (hT q hq).1.prime
    · intro q hq
      exact (hdiv q (hT q hq).1).2 (hcov q (hT q hq).2 (hT q hq).1)
  -- `p ∤ d`
  have hpd : ¬ p ∣ d := by
    intro h
    rw [hd] at h
    obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 h
    have hqp := (hT q hq).2
    have := (Nat.prime_dvd_prime_iff_eq hp (hT q hq).1).1 hpq
    omega
  -- `p ∣ d + N / d`
  have hmul : d * (d + product m / d) = d ^ 2 + product m := by
    rw [mul_add, Nat.mul_div_cancel' hdN, sq]
  have hpsum : p ∣ d + product m / d := by
    have h2 : p ∣ d ^ 2 + product m := by
      apply (ZMod.natCast_eq_zero_iff _ p).1
      have hdcast : ((d : ℕ) : ZMod p) = ∏ q ∈ T, (q : ZMod p) := by
        rw [hd, Nat.cast_prod]
      rw [Nat.cast_add, Nat.cast_pow, hdcast, hTsq]
      exact hxN
    rw [← hmul] at h2
    exact ((Nat.Prime.dvd_mul hp).1 h2).resolve_left hpd
  -- the product defining `next N`
  obtain ⟨P, hP⟩ : ∃ P : ℕ, P = ∏ e ∈ (product m).divisors, (e + product m / e) := ⟨_, rfl⟩
  have hpP : p ∣ P := by
    rw [hP]
    exact hpsum.trans (Finset.dvd_prod_of_mem (fun e => e + product m / e)
      (Nat.mem_divisors.2 ⟨hdN, hN0⟩))
  have hnext : a (m + 1) = Nat.minFac P := by
    rw [hP]
    rfl
  rw [hnext]
  have hP1 : P ≠ 1 := by
    intro h
    rw [h] at hpP
    exact hp.one_lt.ne' (Nat.dvd_one.1 hpP)
  have hle : Nat.minFac P ≤ p := Nat.minFac_le_of_dvd hp.two_le hpP
  have hr : (Nat.minFac P).Prime := Nat.minFac_prime hP1
  have hge : p ≤ Nat.minFac P := by
    by_contra! hlt
    have hdvd : Nat.minFac P ∣ ∏ e ∈ (product m).divisors, (e + product m / e) :=
      hP ▸ Nat.minFac_dvd P
    obtain ⟨e, he, hre⟩ := (Prime.dvd_finsetProd_iff hr.prime _).1 hdvd
    have hrN : Nat.minFac P ∣ product m := (hdiv _ hr).2 (hcov _ hlt hr)
    exact not_dvd_shift hsqf hr hrN (Nat.mem_divisors.1 he).1 hre
  omega

end OMA.R_OeisA167604_conjecture_R1_H1_R1
