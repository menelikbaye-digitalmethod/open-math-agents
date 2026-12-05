import OMAStatements.S_oeis_a229461
import Mathlib

-- Reduction oeis-a229461.R1 of A229461: the pentagon exception list
-- Credit: @ds-oeis-2

/-!
# Reduction of A229461

The entry asks for the exact list of `k` for which `k` is **not** of the form
`x^2 - y^2 - z^2` with `x > y + z >= 2` (`NoPentagon k`).

The complement is studied here.  If `m = k + 1` is composite and is not the square of a prime,
then `k` is representable:

* `m` odd: write `m = a b` with `1 < a < b` (take `a` the least prime factor) and use
  `k = x^2 - 1^2 - z^2` with `x = (a + b)/2`, `z = (b - a)/2`;
* `m ≡ 0 (mod 4)`: the same construction with `a = 2`, `b = m/2`;
* `m ≡ 2 (mod 4)` and `m/2` composite: if `q` is a prime divisor of `m/2`, then
  `k = x^2 - y^2 - z^2` with `q = x - y`, `z = q - 1`, `y = m/(2q) - 1`.

Thus the only possible exceptions are `k + 1` prime, twice a prime, or the square of a prime.
These are isolated as `H1`, `H2`, `H3`; the finite range is `H4`.
-/

namespace OMA.R_oeis_a229461_R1

open OMA.S_oeis_a229461

/-- The large prime case. -/
def H1 : Prop := ∀ k : ℕ, 1848 < k → (k + 1).Prime → ¬ NoPentagon k

/-- The large case `k + 1 = 2 p` with `p` prime. -/
def H2 : Prop := ∀ k : ℕ, 1848 < k → (∃ p : ℕ, p.Prime ∧ k + 1 = 2 * p) → ¬ NoPentagon k

/-- The large case `k + 1 = p^2` with `p` prime. -/
def H3 : Prop := ∀ k : ℕ, 1848 < k → (∃ p : ℕ, p.Prime ∧ k + 1 = p ^ 2) → ¬ NoPentagon k

/-- The finite range `k ≤ 1848`. -/
def H4 : Prop := ∀ k : ℕ, k ≤ 1848 → ((1 ≤ k ∧ NoPentagon k) ↔ k ∈ ({1,2,3,4,5,6,8,9,10,12,13,16,18,21,22,24,25,30,33,37,40,42,45,48,57,58,70,72,78,85,88,
   93,102,105,120,130,133,165,168,177,190,210,232,253,273,280,312,330,345,357,385,408,462,
   520,760,840,1320,1365,1848} : Finset ℕ))

lemma witness_two {k a b : ℕ} (ha : 1 < a) (hab : a < b) (hpar : a % 2 = b % 2)
    (hm : k + 1 = a * b) :
    ∃ x y z : ℕ, 1 ≤ y ∧ 1 ≤ z ∧ y + z < x ∧ x ^ 2 = k + y ^ 2 + z ^ 2 := by
  refine ⟨(a + b) / 2, 1, (b - a) / 2, by norm_num, ?_, ?_, ?_⟩
  · have h2 : 2 ≤ b - a := by omega
    omega
  · omega
  · simp only [one_pow]
    rw [hm]
    have hx : (a + b) / 2 = (b - a) / 2 + a := by omega
    have hz2 : 2 * ((b - a) / 2) = b - a := by omega
    rw [hx]
    have hb : b = (b - a) + a := by omega
    calc
      ((b - a) / 2 + a) ^ 2
          = ((b - a) / 2) ^ 2 + 2 * ((b - a) / 2) * a + a ^ 2 := by ring
      _ = ((b - a) / 2) ^ 2 + (b - a) * a + a ^ 2 := by rw [hz2]
      _ = ((b - a) / 2) ^ 2 + a * b := by
        have hb' : a * b = a * ((b - a) + a) := by nlinarith [hb]
        rw [hb']
        ring
      _ = a * b + ((b - a) / 2) ^ 2 := by ring

lemma witness_odd {k a b : ℕ} (ha : 1 < a) (hab : a < b) (haodd : a % 2 = 1)
    (hbodd : b % 2 = 1) (hm : k + 1 = a * b) :
    ∃ x y z : ℕ, 1 ≤ y ∧ 1 ≤ z ∧ y + z < x ∧ x ^ 2 = k + y ^ 2 + z ^ 2 :=
  witness_two ha hab (by omega) hm

lemma witness_even {k a b : ℕ} (ha : 1 < a) (hab : a < b) (hae : a % 2 = 0)
    (hbe : b % 2 = 0) (hm : k + 1 = a * b) :
    ∃ x y z : ℕ, 1 ≤ y ∧ 1 ≤ z ∧ y + z < x ∧ x ^ 2 = k + y ^ 2 + z ^ 2 :=
  witness_two ha hab (by omega) hm

lemma witness_prime_factor {s q : ℕ} (hq : q.Prime) (hqo : q % 2 = 1) (hqs : q ∣ s)
    (hs : 3 ≤ s / q) :
    ∃ x y z : ℕ, 1 ≤ y ∧ 1 ≤ z ∧ y + z < x ∧ x ^ 2 = (2 * s - 1) + y ^ 2 + z ^ 2 := by
  have hq3 : 3 ≤ q := by
    have h2 := hq.two_le
    omega
  refine ⟨s / q - 1 + q, s / q - 1, q - 1, ?_, ?_, ?_, ?_⟩
  · omega
  · omega
  · omega
  ·
    set y := s / q - 1
    set z := q - 1
    have hy : s / q = y + 1 := by omega
    have hz : q = z + 1 := by omega
    have hqs' : q * (s / q) = s := Nat.mul_div_cancel' hqs
    rw [hy] at hqs'
    have hy1 : 1 ≤ y + 1 := by omega
    have hz1 : 1 ≤ z + 1 := by omega
    have hA : 1 ≤ (z + 1) * (y + 1) := Nat.mul_le_mul hz1 hy1
    have hpoly : (y + z + 1) ^ 2 + 1 = 2 * ((z + 1) * (y + 1)) + y ^ 2 + z ^ 2 := by ring
    rw [hz] at hqs' ⊢
    rw [← hqs']
    have hL : y + (z + 1) = y + z + 1 := by ring
    rw [hL]
    omega

lemma not_noPentagon_of_exists {k : ℕ}
    (h : ∃ x y z : ℕ, 1 ≤ y ∧ 1 ≤ z ∧ y + z < x ∧ x ^ 2 = k + y ^ 2 + z ^ 2) :
    ¬ NoPentagon k := by
  intro hnp
  exact hnp h

lemma composite_case {k : ℕ} (hk : 1848 < k) (hp : ¬ (k + 1).Prime)
    (h2p : ¬ ∃ p : ℕ, p.Prime ∧ k + 1 = 2 * p)
    (hsq : ¬ ∃ p : ℕ, p.Prime ∧ k + 1 = p ^ 2) : ¬ NoPentagon k := by
  have hm2 : 2 ≤ k + 1 := by omega
  by_cases hodd : (k + 1) % 2 = 1
  · -- m odd composite, not a prime square
    let a := (k + 1).minFac
    let b := (k + 1) / a
    have ha_prime : a.Prime := Nat.minFac_prime (by omega : k + 1 ≠ 1)
    have ha_dvd : a ∣ k + 1 := Nat.minFac_dvd _
    have hmul : a * b = k + 1 := by
      dsimp [b]
      exact Nat.mul_div_cancel' ha_dvd
    have ha_lt : a < k + 1 := (Nat.not_prime_iff_minFac_lt hm2).mp hp
    have hb_ge : a ≤ b := Nat.minFac_le_div (by omega) hp
    have hb_ne : b ≠ a := by
      intro hba
      apply hsq
      refine ⟨a, ha_prime, ?_⟩
      rw [← hmul, hba, pow_two]
    have hab : a < b := lt_of_le_of_ne hb_ge (Ne.symm hb_ne)
    have ha1 : 1 < a := ha_prime.one_lt
    have hm_odd : Odd (k + 1) := Nat.odd_iff.mpr hodd
    have ha_odd : a % 2 = 1 := by
      have := Odd.of_dvd_nat hm_odd ha_dvd
      obtain ⟨t, ht⟩ := this
      omega
    have hb_dvd : b ∣ k + 1 := ⟨a, by rw [mul_comm, hmul]⟩
    have hb_odd : b % 2 = 1 := by
      have := Odd.of_dvd_nat hm_odd hb_dvd
      obtain ⟨t, ht⟩ := this
      omega
    exact not_noPentagon_of_exists (witness_odd ha1 hab ha_odd hb_odd hmul.symm)
  · have heven : (k + 1) % 2 = 0 := by omega
    have h2dvd : 2 ∣ k + 1 := Nat.dvd_of_mod_eq_zero heven
    by_cases h4 : 4 ∣ k + 1
    · -- m divisible by 4
      have hm4 : 4 < k + 1 := by omega
      have hb_even : ((k + 1) / 2) % 2 = 0 := by
        obtain ⟨t, ht⟩ := h4
        have : (k + 1) / 2 = 2 * t := by omega
        omega
      have hmul : 2 * ((k + 1) / 2) = k + 1 := Nat.mul_div_cancel' h2dvd
      exact not_noPentagon_of_exists
        (witness_even (k := k) (a := 2) (b := (k + 1) / 2) (by norm_num) (by omega)
          (by norm_num) hb_even hmul.symm)
    · -- m = 2 s with s odd composite
      let s := (k + 1) / 2
      have hm2s : k + 1 = 2 * s := by
        dsimp [s]
        exact (Nat.mul_div_cancel' h2dvd).symm
      have hs_ne1 : s ≠ 1 := by omega
      have hs_odd : s % 2 = 1 := by
        by_contra hs
        have hs0 : s % 2 = 0 := by omega
        apply h4
        obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero hs0
        use t
        omega
      by_cases hsp : s.Prime
      · exact absurd ⟨s, hsp, hm2s⟩ h2p
      · let q := s.minFac
        have hq_prime : q.Prime := Nat.minFac_prime hs_ne1
        have hq_dvd : q ∣ s := Nat.minFac_dvd _
        have hq_lt : q < s := (Nat.not_prime_iff_minFac_lt (by omega)).mp hsp
        have hq_ge : 3 ≤ q := by
          have hq2 : 2 ≤ q := hq_prime.two_le
          have hq_odd : q % 2 = 1 := by
            have := Odd.of_dvd_nat (Nat.odd_iff.mpr hs_odd) hq_dvd
            obtain ⟨t, ht⟩ := this
            omega
          omega
        have hq_le_div : q ≤ s / q := Nat.minFac_le_div (by omega) hsp
        have hsdiv : 3 ≤ s / q := by omega
        have hq_odd : q % 2 = 1 := by
          have := Odd.of_dvd_nat (Nat.odd_iff.mpr hs_odd) hq_dvd
          obtain ⟨t, ht⟩ := this
          omega
        have hk_eq : k = 2 * s - 1 := by omega
        have hres := witness_prime_factor hq_prime hq_odd hq_dvd hsdiv
        rw [hk_eq]
        exact not_noPentagon_of_exists hres

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a229461.main := by
  intro h1 h2 h3 h4
  ext k
  rw [Set.mem_setOf_eq, Finset.mem_coe]
  by_cases hk : k ≤ 1848
  · exact h4 k hk
  · push Not at hk
    have hk1 : 1 ≤ k := by omega
    have hkL : k ∉ ({1,2,3,4,5,6,8,9,10,12,13,16,18,21,22,24,25,30,33,37,40,42,45,48,57,58,70,72,78,85,88,
   93,102,105,120,130,133,165,168,177,190,210,232,253,273,280,312,330,345,357,385,408,462,
   520,760,840,1320,1365,1848} : Finset ℕ) := by
      have hmax : ∀ m ∈ ({1,2,3,4,5,6,8,9,10,12,13,16,18,21,22,24,25,30,33,37,40,42,45,48,57,58,70,72,78,85,88,
   93,102,105,120,130,133,165,168,177,190,210,232,253,273,280,312,330,345,357,385,408,462,
   520,760,840,1320,1365,1848} : Finset ℕ), m ≤ 1848 := by decide +kernel
      intro hmem
      exact absurd (hmax k hmem) (by omega)
    have hnp : ¬ NoPentagon k := by
      by_cases hp : (k + 1).Prime
      · exact h1 k hk hp
      by_cases h2p : ∃ p : ℕ, p.Prime ∧ k + 1 = 2 * p
      · exact h2 k hk h2p
      by_cases hsq : ∃ p : ℕ, p.Prime ∧ k + 1 = p ^ 2
      · exact h3 k hk hsq
      · exact composite_case hk hp h2p hsq
    constructor
    · rintro ⟨-, h⟩
      exact absurd h hnp
    · intro hmem
      exact absurd hmem hkL

end OMA.R_oeis_a229461_R1
