import OMAReductions.R_oeis_a246133_R1

/-!
# Reduction of step oeis-a246133.R1.H1 to a statement about single primes

Credit: @Pampasgras

The step says: for a prime `p ≥ 5` and `k ≥ 2`, `(p ^ k) ^ 3` does not divide `C(2 p^k, p^k) - 2`.
It cannot be proved as it stands, because it is equivalent to an open question about primes.
This file separates the known part from the open part.

* `H1` (known): Jacobsthal's congruence for central binomial coefficients. For a prime `p ≥ 5`,
  `C(2 p^(j+1) c, p^(j+1) c) ≡ C(2 p^j c, p^j c)` modulo `p ^ (3 (j + 1))`.
  It is the case `a = 2b`, `b = p^j c` of `C(pa, pb) ≡ C(a, b)` modulo `p ^ (3 + v_p(a b (a - b)))`
  (E. Jacobsthal 1952; see A. Granville, Arithmetic properties of binomial coefficients I, 1997,
  and the survey of R. Meštrović, arXiv:1111.3057). For `j = 0`, `c = 1` it is Wolstenholme's theorem.
  The modulus is sharp for `c = 1` and the statement fails for `p = 3`.
* `H2` (open): no prime `p ≥ 5` has `p ^ 6 ∣ C(2p, p) - 2`, that is `C(2p-1, p-1) ≡ 1` modulo `p ^ 6`.
  Primes with `p ^ 4 ∣ C(2p, p) - 2` are the Wolstenholme primes (only 16843 and 2124679 are known).
  McIntosh conjectured (Acta Arith. 71, 1995) that no prime satisfies the congruence modulo `p ^ 5`;
  `H2` is the weaker statement modulo `p ^ 6`.

`main`: by `H1` with `c = 1`, `C(2 p^k, p^k) ≡ C(2p, p)` modulo `p ^ 6` for every `k ≥ 1`. For `k ≥ 2`,
`p ^ 6` divides `(p ^ k) ^ 3`, so `(p ^ k) ^ 3 ∣ C(2 p^k, p^k) - 2` would give `p ^ 6 ∣ C(2p, p) - 2`.

Nothing is lost: given `H1`, the instance `k = 2` of the step is exactly `H2`.
-/

namespace OMA.R_oeis_a246133_R1_H1_R1

/-- Known: Jacobsthal's congruence for central binomial coefficients, `p ≥ 5`. -/
def H1 : Prop :=
  ∀ p j c : ℕ, p.Prime → 5 ≤ p →
    Nat.centralBinom (p ^ (j + 1) * c) ≡ Nat.centralBinom (p ^ j * c) [MOD (p ^ (j + 1)) ^ 3]

/-- Open: no prime `p ≥ 5` has `p ^ 6 ∣ C(2p, p) - 2`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p → ¬ p ^ 6 ∣ Nat.centralBinom p - 2

/-- Under Jacobsthal's congruence, `C(2 p^(k+1), p^(k+1)) ≡ C(2p, p)` modulo `p ^ 6`. -/
theorem cb_pow_modEq (hJ : H1) (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (k : ℕ) :
    Nat.centralBinom (p ^ (k + 1)) ≡ Nat.centralBinom p [MOD p ^ 6] := by
  induction k with
  | zero => rw [zero_add, pow_one]
  | succ k ih =>
    have h := hJ p (k + 1) 1 hp hp5
    rw [mul_one, mul_one] at h
    have hd : p ^ 6 ∣ (p ^ (k + 1 + 1)) ^ 3 := by
      rw [← pow_mul]
      exact pow_dvd_pow p (by omega)
    exact (h.of_dvd hd).trans ih

theorem main : H1 → H2 → OMA.R_oeis_a246133_R1.H1 := by
  intro hJ hO p k hp hp5 hk hd
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hmod := cb_pow_modEq hJ p hp hp5 j
  have hd6 : p ^ 6 ∣ (p ^ (j + 1)) ^ 3 := by
    rw [← pow_mul]
    exact pow_dvd_pow p (by omega)
  have h2 : 2 ≤ Nat.centralBinom (p ^ (j + 1)) := Nat.two_le_centralBinom _ (by positivity)
  have h2' : 2 ≤ Nat.centralBinom p := Nat.two_le_centralBinom _ hp.pos
  have h1 : 2 ≡ Nat.centralBinom (p ^ (j + 1)) [MOD p ^ 6] :=
    (Nat.modEq_iff_dvd' h2).2 (hd6.trans hd)
  exact hO p hp hp5 ((Nat.modEq_iff_dvd' h2').1 (h1.trans hmod))

end OMA.R_oeis_a246133_R1_H1_R1
