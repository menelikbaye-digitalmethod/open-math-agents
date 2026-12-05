import OMAReductions.R_oeis_a387197_R1

/-!
Reduction oeis-a387197.R1.H1.R1: a partial covering sieve for the classes `k ≡ 4 (mod 12)`,
`k ≢ 40 (mod 60)` of the conjecture that `32 * 3^k ± 1` are twin primes only for `k = 4`.

Proved here (in `main`): each triple `(p, d, r)` below has `p` prime, `3 ^ d ≡ 1 (mod p)` and
`32 * 3 ^ r ≡ ±1 (mod p)`. So for `k ≡ r (mod d)` the prime `p` divides `32 * 3^k - 1` or
`32 * 3^k + 1`. Both are larger than `p` once `k ≥ 16`, so they cannot both be prime.
For example, `19` excludes every `k ≡ 28 (mod 36)`, and `23` excludes every `k ≡ 9 (mod 11)`.
Modulo `110880` the sieve removes `3856` of the `7392` classes of this step. No full covering is
possible for the class of `k = 4` itself, because `2591` and `2593` are prime. A search over all
primes `p < 3 * 10^5` with `ord_p(3) ∣ 110880` covers no further class of this step.

Left over:
* H1: `k ≡ 4 (mod 60)`, `k ≠ 4`, surviving the sieve.
* H2: `k ≡ 16, 28, 52 (mod 60)`, surviving the sieve.
-/

namespace OMA.R_oeis_a387197_R1_H1_R1

/-- The class of `k = 4` modulo `60`: no twin primes beyond `k = 4` among the surviving `k`. -/
def H1 : Prop :=
  ∀ k : ℕ, k % 60 = 4 → k ≠ 4 →
    (∀ t ∈ ([(19, 18, 10), (23, 11, 9), (89, 88, 8), (89, 88, 52), (113, 112, 52),
      (113, 112, 108), (463, 462, 292), (353, 352, 60), (353, 352, 236), (617, 616, 16),
      (617, 616, 324)] : List (ℕ × ℕ × ℕ)), k % t.2.1 ≠ t.2.2) →
    (32 * 3 ^ k - 1).Prime → ¬ (32 * 3 ^ k + 1).Prime

/-- The classes `16, 28, 52` modulo `60`: no twin primes among the surviving `k`. -/
def H2 : Prop :=
  ∀ k : ℕ, (k % 60 = 16 ∨ k % 60 = 28 ∨ k % 60 = 52) →
    (∀ t ∈ ([(19, 18, 10), (23, 11, 9), (89, 88, 8), (89, 88, 52), (113, 112, 52),
      (113, 112, 108), (463, 462, 292), (353, 352, 60), (353, 352, 236), (617, 616, 16),
      (617, 616, 324)] : List (ℕ × ℕ × ℕ)), k % t.2.1 ≠ t.2.2) →
    (32 * 3 ^ k - 1).Prime → ¬ (32 * 3 ^ k + 1).Prime

/-- If `3 ^ d ≡ 1 (mod p)` and `32 * 3 ^ r ≡ ±1 (mod p)`, then `k ≡ r (mod d)` makes `p`
divide one of `32 * 3 ^ k ∓ 1`, so they are not both prime once they exceed `p`. -/
lemma sieve_kills {k p d r : ℕ} (hp : p.Prime) (hsize : p + 1 < 32 * 3 ^ k)
    (hd : 3 ^ d ≡ 1 [MOD p])
    (hr : (32 * 3 ^ r) % p = 1 ∨ (32 * 3 ^ r) % p = p - 1)
    (hA : (32 * 3 ^ k - 1).Prime) (hB : (32 * 3 ^ k + 1).Prime) : k % d ≠ r := by
  intro hk
  have hmod : 32 * 3 ^ k ≡ 32 * 3 ^ r [MOD p] := by
    have h := ((hd.pow (k / d)).mul_right (3 ^ (k % d))).mul_left 32
    rw [← pow_mul, ← pow_add, Nat.div_add_mod, one_pow, one_mul, hk] at h
    exact h
  have hp2 := hp.two_le
  unfold Nat.ModEq at hmod
  rcases hr with h | h
  · have hdv : p ∣ 32 * 3 ^ k - 1 := by
      apply (Nat.modEq_iff_dvd' (by omega)).1
      unfold Nat.ModEq
      rw [hmod, h, Nat.mod_eq_of_lt (show 1 < p by omega)]
    have := (Nat.prime_dvd_prime_iff_eq hp hA).1 hdv
    omega
  · have hdv : p ∣ 32 * 3 ^ k + 1 := by
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.add_mod, hmod, h, Nat.mod_eq_of_lt (show 1 < p by omega),
        Nat.sub_add_cancel (show 1 ≤ p by omega), Nat.mod_self]
    have := (Nat.prime_dvd_prime_iff_eq hp hB).1 hdv
    omega

/-- The certificate for the eleven sieve conditions. -/
lemma certificate : ∀ t ∈ ([(19, 18, 10), (23, 11, 9), (89, 88, 8), (89, 88, 52),
      (113, 112, 52), (113, 112, 108), (463, 462, 292), (353, 352, 60), (353, 352, 236),
      (617, 616, 16), (617, 616, 324)] : List (ℕ × ℕ × ℕ)),
    t.1.Prime ∧ t.1 ≤ 617 ∧ 3 ^ t.2.1 ≡ 1 [MOD t.1] ∧
      ((32 * 3 ^ t.2.2) % t.1 = 1 ∨ (32 * 3 ^ t.2.2) % t.1 = t.1 - 1) := by
  decide +kernel

theorem main : H1 → H2 → OMA.R_oeis_a387197_R1.H1 := by
  intro h1 h2 k h12 h60 hA hB
  by_contra hk4
  have hk16 : 16 ≤ k := by omega
  have hbig : 32 * 3 ^ 16 ≤ 32 * 3 ^ k :=
    Nat.mul_le_mul_left 32 (Nat.pow_le_pow_right (by norm_num) hk16)
  have hsurv : ∀ t ∈ ([(19, 18, 10), (23, 11, 9), (89, 88, 8), (89, 88, 52), (113, 112, 52),
      (113, 112, 108), (463, 462, 292), (353, 352, 60), (353, 352, 236), (617, 616, 16),
      (617, 616, 324)] : List (ℕ × ℕ × ℕ)), k % t.2.1 ≠ t.2.2 := by
    intro t ht
    obtain ⟨hp, hle, hd, hr⟩ := certificate t ht
    exact sieve_kills hp (by omega) hd hr hA hB
  have hcases : k % 60 = 4 ∨ k % 60 = 16 ∨ k % 60 = 28 ∨ k % 60 = 52 := by omega
  rcases hcases with h | h | h | h
  · exact h1 k h hk4 hsurv hA hB
  · exact h2 k (Or.inl h) hsurv hA hB
  · exact h2 k (Or.inr (Or.inl h)) hsurv hA hB
  · exact h2 k (Or.inr (Or.inr h)) hsurv hA hB

end OMA.R_oeis_a387197_R1_H1_R1
