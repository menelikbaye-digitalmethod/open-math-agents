import OMAReductions.R_oeis_a000166_R1

/-!
# Odd prime exponents: rung sieve and the large-exponent case

Reduction of step `H3` of `oeis-a000166.R1` (derangement numbers are not powers with an
odd prime exponent).  Only the signed period and the inherited two-adic valuation are used,
both from the parent.

`H1` is the rung law: for any solution `numDerangements n = a ^ k` and any `s < n / 2`,
every prime `q` of `n - s` with `k * t = q - 1` must have the signed residue
`(-1) ^ (n - s) * numDerangements s` satisfy a ^ k = that residue, hence its `t`-th power
is `a ^ (q - 1) = 1` (Fermat).  So a non-one `t`-th power at a rung forbids a solution;
this is a sieve that evaluates only small derangement numbers, and it is proved in the
step file.

`H2` is the small-exponent sieve: when `2 ^ k <= n` such a rung always exists (checked for
all `n <= 12000` and odd primes `k <= log2 n`, and on random samples up to `10 ^ 6`).

`H3` is the large-exponent case `n < 2 ^ k`.  There the inherited two-adic valuation forces
`n` to be even, and every prime `p` of `n - 1` is "good" (its signed derangement is `1` mod
`p`), because otherwise `k` divides the `p`-adic valuation of `n - 1`, which is smaller
than `log2 (n - 1) < k`.  So `n - 1` is supported on the primes that are not good — the
same exceptional set that the even-square cofactor analysis isolates.
-/

namespace OMA.R_oeis_a000166_R1_H3_R4

/-- The rung law: at any index solution, every rung whose modulus has a prime `q` with
`k * t = q - 1` gives a `t`-th power relation at the smaller index. -/
def H1 : Prop := ∀ (n a k : ℕ), numDerangements n = a ^ k →
  ∀ s q t : ℕ, 2 * s < n → q.Prime → k * t = q - 1 → q ∣ n - s →
    ¬ q ∣ numDerangements s →
    ((((-1 : ℤ) ^ (n - s)) * (numDerangements s : ℤ) : ℤ) : ZMod q) ^ t = 1

/-- The small-exponent sieve: for `2 ^ k <= n` some rung is a non-one `t`-th power. -/
def H2 : Prop := ∀ n k : ℕ, 10000 < n → k.Prime → Odd k → 2 ^ k ≤ n →
  ∃ s q t : ℕ, 2 * s < n ∧ q.Prime ∧ k * t = q - 1 ∧ q ∣ n - s ∧
    ¬ q ∣ numDerangements s ∧
    ((((-1 : ℤ) ^ (n - s)) * (numDerangements s : ℤ) : ℤ) : ZMod q) ^ t ≠ 1

/-- The large-exponent case, with the support restriction on `n - 1` that the inherited
valuation proves. -/
def H3 : Prop := ∀ (n a k : ℕ), 10000 < n → Even n → k.Prime → Odd k → n < 2 ^ k → 1 < a →
  (∀ p : ℕ, p.Prime → p ∣ n - 1 →
    ((-1 : ℤ) ^ (p - 1) * (numDerangements (p - 1) : ℤ)) ≡ 1 [ZMOD (p : ℤ)]) →
  numDerangements n ≠ a ^ k

theorem main : H1 → H2 → H3 → OMA.R_oeis_a000166_R1.H3 := by
  intro rung sieve large n a k hBig ha hkp hko hOddIndex hNine hResidue hLinear heq
  by_cases hsmall : 2 ^ k ≤ n
  · obtain ⟨s, q, t, hs, hq, hkt, hqs, hqsD, hne⟩ := sieve n k hBig hkp hko hsmall
    exact hne (rung n a k heq s q t hs hq hkt hqs hqsD)
  · have hEven : Even n := by
      rcases Nat.even_or_odd n with h | h
      · exact h
      · exfalso
        obtain ⟨_, hkvd⟩ := hOddIndex h
        have h2dvd : 2 ∣ n - 1 := by
          obtain ⟨m, hm⟩ := h
          exact ⟨m, by omega⟩
        have hnev : n - 1 ≠ 0 := by omega
        have hpos : 0 < (n - 1).factorization 2 :=
          Nat.prime_two.factorization_pos_of_dvd hnev h2dvd
        have hle : k ≤ (n - 1).factorization 2 := Nat.le_of_dvd hpos hkvd
        have h16 : 2 ^ k ≤ 2 ^ ((n - 1).factorization 2) := pow_le_pow_right' (by norm_num) hle
        have hdvd : 2 ^ ((n - 1).factorization 2) ∣ n - 1 :=
          (Nat.prime_two.pow_dvd_iff_le_factorization hnev).mpr le_rfl
        have h30 : 2 ^ ((n - 1).factorization 2) ≤ n - 1 := Nat.le_of_dvd (by omega) hdvd
        omega
    refine large n a k hBig hEven hkp hko (by omega) ha ?_ heq
    intro p hpp hpd
    by_contra hbad
    have hkvd : k ∣ (n - 1).factorization p :=
      A000166.power_exponent_dvd_inherited_factorization (by omega) hpp hpd hbad heq
    have hnev : n - 1 ≠ 0 := by omega
    have hpos : 0 < (n - 1).factorization p := hpp.factorization_pos_of_dvd hnev hpd
    have hle : k ≤ (n - 1).factorization p := Nat.le_of_dvd hpos hkvd
    have h16 : 2 ^ k ≤ 2 ^ ((n - 1).factorization p) := pow_le_pow_right' (by norm_num) hle
    have h17 : 2 ^ ((n - 1).factorization p) ≤ p ^ ((n - 1).factorization p) :=
      pow_le_pow_left' hpp.two_le _
    have hdvd : p ^ ((n - 1).factorization p) ∣ n - 1 :=
      (hpp.pow_dvd_iff_le_factorization hnev).mpr le_rfl
    have h18 : p ^ ((n - 1).factorization p) ≤ n - 1 := Nat.le_of_dvd (by omega) hdvd
    omega

end OMA.R_oeis_a000166_R1_H3_R4
