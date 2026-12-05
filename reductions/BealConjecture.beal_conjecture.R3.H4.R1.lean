import OMAReductions.R_BealConjecture_beal_conjecture_R3
import Mathlib.NumberTheory.FLT.Three

/-!
# The ramified cyclotomic step of Beal: peel off the signatures settled in the literature

Reduction BealConjecture.beal_conjecture.R3.H4.R1 of step BealConjecture.beal_conjecture.R3.H4.
Credit: @noaholland

The step says: for an odd prime p dividing u + v, with (u + v) * p = s ^ r, the cyclotomic
cofactor (u ^ p + v ^ p) / (u + v) is not p * t ^ r. Multiplying the two relations gives
u ^ p + v ^ p = (s * t) ^ r, a coprime solution of signature (p, p, r). Hence:

* p = r = 3 is Euler's case of Fermat, in Mathlib (fermatLastTheoremThree). It is closed inside
  main and is no hypothesis.
* H1: p = r, p >= 5. Fermat's Last Theorem (Wiles, Taylor-Wiles 1995). Known, not in Mathlib.
* H2: p >= 5 and r = 3 or r = 4, signatures (p, p, 3) and (p, p, 4). Darmon-Merel 1997
  (x^n + y^n = z^3 for n >= 3 and x^n + y^n = z^2 for n >= 4 have no primitive solution with
  positive x, y; a fourth power is a square). Known, not in Mathlib.
* H3: p = 3 and r = 4 or r a prime at least 5, signature (3, 3, r). Known for r = 4, 5 (Bruin),
  for r up to 10^9 (Kraus, Dahmen, Chen-Siksek) and r = 2 mod 3 (Freitas). Open in general.
* H4: the step itself restricted to primes p, r >= 5 with r different from p. Open.

H1, H2 and H3 are consequences of Fermat and Beal, so nothing beyond the conjecture is assumed.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R3_H4_R1

/-- Fermat's Last Theorem for prime exponents at least five (Wiles). -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 5 ≤ p → FermatLastTheoremFor p

/-- Darmon-Merel: signatures (p, p, 3) and (p, p, 4) for primes p at least five. -/
def H2 : Prop :=
  ∀ p u v w : ℕ, p.Prime → 5 ≤ p → 0 < u → 0 < v → u.Coprime v →
    u ^ p + v ^ p ≠ w ^ 3 ∧ u ^ p + v ^ p ≠ w ^ 4

/-- Signature (3, 3, r) with r = 4 or r a prime at least five. -/
def H3 : Prop :=
  ∀ r u v w : ℕ, (r = 4 ∨ (r.Prime ∧ 5 ≤ r)) → 0 < u → 0 < v → u.Coprime v →
    u ^ 3 + v ^ 3 ≠ w ^ r

/-- The ramified cyclotomic step for distinct primes p, r at least five. -/
def H4 : Prop :=
  ∀ u v p r s t : ℕ, 0 < u → 0 < v → u.Coprime v → p.Prime → 5 ≤ p →
    r.Prime → 5 ≤ r → r ≠ p → p ∣ u + v → (u + v) * p = s ^ r →
    ¬ p ∣ t → 1 < t → (∀ q : ℕ, q.Prime → q ∣ t → 2 * p ∣ q - 1) →
    (u ^ p + v ^ p) / (u + v) ≠ p * t ^ r

lemma five_le {p : ℕ} (hp : p.Prime) (ho : Odd p) (h3 : p ≠ 3) : 5 ≤ p := by
  obtain ⟨k, hk⟩ := ho
  by_contra h
  have h1 : p = 1 := by omega
  rw [h1] at hp
  exact Nat.not_prime_one hp

/-- The two relations of the step multiply to a solution of signature (p, p, r). -/
lemma sum_eq {u v p r s t : ℕ} (ho : Odd p) (hs : (u + v) * p = s ^ r)
    (he : (u ^ p + v ^ p) / (u + v) = p * t ^ r) : u ^ p + v ^ p = (s * t) ^ r := by
  have hd : u + v ∣ u ^ p + v ^ p := ho.nat_add_dvd_pow_add_pow u v
  have h := Nat.div_mul_cancel hd
  rw [he] at h
  rw [mul_pow, ← hs, ← h]
  ring

theorem main : H1 → H2 → H3 → H4 → OMA.R_BealConjecture_beal_conjecture_R3.H4 := by
  intro h1 h2 h3 h4 u v p r s t hu hv huv hp ho hr hpd hs hpt ht hq he
  have hsum := sum_eq ho hs he
  have hr0 : r ≠ 0 := by
    rcases hr with h | h
    · omega
    · exact h.1.ne_zero
  have hs0 : s ≠ 0 := by
    intro h0
    rw [h0, zero_pow hr0] at hs
    have hpos := Nat.mul_pos (Nat.add_pos_left hu v) hp.pos
    omega
  have hst : s * t ≠ 0 := Nat.mul_ne_zero hs0 (by omega)
  by_cases hrp : r = p
  · rw [hrp] at hsum
    by_cases hp3 : p = 3
    · rw [hp3] at hsum
      exact fermatLastTheoremThree u v (s * t) hu.ne' hv.ne' hst hsum
    · exact h1 p hp (five_le hp ho hp3) u v (s * t) hu.ne' hv.ne' hst hsum
  · by_cases hp3 : p = 3
    · rw [hp3] at hsum
      have hr' : r = 4 ∨ (r.Prime ∧ 5 ≤ r) := by
        rcases hr with h | h
        · exact Or.inl h
        · exact Or.inr ⟨h.1, five_le h.1 h.2 (by omega)⟩
      exact h3 r u v (s * t) hr' hu hv huv hsum
    · have hp5 := five_le hp ho hp3
      rcases hr with h | h
      · rw [h] at hsum
        exact (h2 p u v (s * t) hp hp5 hu hv huv).2 hsum
      · by_cases hr3 : r = 3
        · rw [hr3] at hsum
          exact (h2 p u v (s * t) hp hp5 hu hv huv).1 hsum
        · exact h4 u v p r s t hu hv huv hp hp5 h.1 (five_le h.1 h.2 hr3) hrp hpd hs hpt ht hq he

end OMA.R_BealConjecture_beal_conjecture_R3_H4_R1
