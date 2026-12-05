import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R3
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
# Split fixed-order simple prime divisors by quadratic residue class mod 8

For a unitary perfect number `n` with `a = n.factorization 2` and an order index
`d` dividing `2 * a` but not `a`, we establish the arithmetic constraints forced on
every simple prime divisor `p` of `n` with `orderOf (2 : ZMod p) = d`:
1. `d` must be even (`d = 2 * m` with `m > 0` and `m ∣ a`), `p` is odd, `p ∣ 2 ^ m + 1`,
   and `d ∣ p - 1`.
2. When `d = 2`, `p ∣ 3` forces `p = 3`, so at most `1` such prime exists.
3. For `d ≥ 4`, any prime with `p % 4 ≠ 1` must satisfy `p % 4 = 3`, which rules out
   `4 ∣ d` (hence forces both `a` and `d / 2` to be odd, with `6 ≤ d`). Moreover,
   by the second supplement to quadratic reciprocity, `p % 8 = 7` would make `2` a
   square mod `p` and force `orderOf (2 : ZMod p)` to divide the odd number `(p - 1) / 2`,
   contradicting `2 ∣ d`. Hence every such prime satisfies `p % 8 = 3`.

This reduces `H2` to bounding separately:
- `H1`: simple primes `p ≡ 1 (mod 4)` (so `v₂(p + 1) = 1`) for `4 ≤ d`, and
- `H2`: simple primes `p ≡ 3 (mod 8)` (so `v₂(p + 1) = 2`) for odd `a`, odd `d / 2`, `6 ≤ d`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R3_H2_R1

/-- Bound the simple prime divisors `p ≡ 1 (mod 4)` of `n` having exact order `d ≥ 4` of `2`,
dividing `2 ^ (d / 2) + 1`, and satisfying `d ∣ p - 1`. -/
def H1 : Prop :=
  ∃ L : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ d : ℕ,
    d ∣ 2 * n.factorization 2 → ¬ d ∣ n.factorization 2 → 2 ∣ d → 4 ≤ d →
    (n.primeFactors.filter fun p =>
      n.factorization p = 1 ∧ p % 4 = 1 ∧ p ∣ 2 ^ (d / 2) + 1 ∧
      d ∣ p - 1 ∧ orderOf (2 : ZMod p) = d).card ≤ L

/-- Bound the simple prime divisors `p ≡ 3 (mod 8)` of `n` having exact order `d ≥ 6` of `2`,
which can arise only when `n.factorization 2` and `d / 2` are both odd, and which satisfy
`p ∣ 2 ^ (d / 2) + 1` and `d ∣ p - 1`. -/
def H2 : Prop :=
  ∃ L : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ d : ℕ,
    Odd (n.factorization 2) → d ∣ 2 * n.factorization 2 → ¬ d ∣ n.factorization 2 →
    2 ∣ d → Odd (d / 2) → 6 ≤ d →
    (n.primeFactors.filter fun p =>
      n.factorization p = 1 ∧ p % 8 = 3 ∧ p ∣ 2 ^ (d / 2) + 1 ∧
      d ∣ p - 1 ∧ orderOf (2 : ZMod p) = d).card ≤ L

lemma even_and_pos_of_dvd_two_mul_not_dvd {a d : ℕ} (hd2a : d ∣ 2 * a) (hda : ¬ d ∣ a) :
    2 ∣ d ∧ 0 < d / 2 := by
  have hd_ne : d ≠ 0 := by
    intro h0
    subst h0
    have ha0 : a = 0 := by
      have h2a := zero_dvd_iff.mp hd2a
      omega
    exact hda (by rw [ha0])
  have h2d : 2 ∣ d := by
    by_contra hodd
    have hcop : Nat.Coprime d 2 := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hodd |>.symm
    exact hda (hcop.dvd_of_dvd_mul_left hd2a)
  exact ⟨h2d, by omega⟩

lemma ne_two_of_orderOf_pos {p d : ℕ} (hd : 0 < d) (hord : orderOf (2 : ZMod p) = d) :
    p ≠ 2 := by
  intro hp2
  subst hp2
  have h0 : (2 : ZMod 2) = 0 := by decide
  rw [h0, orderOf_zero] at hord
  omega

lemma dvd_two_pow_half_add_one {p d : ℕ} (hp : p.Prime) (h2d : 2 ∣ d) (hpos : 0 < d / 2)
    (hord : orderOf (2 : ZMod p) = d) :
    p ∣ 2 ^ (d / 2) + 1 := by
  have : Fact p.Prime := ⟨hp⟩
  set m := d / 2
  have hdm : d = 2 * m := by omega
  have hpow : (2 : ZMod p) ^ (2 * m) = 1 := by
    rw [← hdm, ← hord, pow_orderOf_eq_one]
  have hsq : ((2 : ZMod p) ^ m) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, hpow]
  have hne : (2 : ZMod p) ^ m ≠ 1 := by
    intro h1
    have hdvd : d ∣ m := by
      rw [← hord]
      exact orderOf_dvd_of_pow_eq_one h1
    have hle : d ≤ m := Nat.le_of_dvd hpos hdvd
    omega
  have hmul : ((2 : ZMod p) ^ m - 1) * ((2 : ZMod p) ^ m + 1) = 0 := by
    linear_combination hsq
  rcases mul_eq_zero.mp hmul with hsub | hadd
  · exact absurd (sub_eq_zero.mp hsub) hne
  · have hcast : ((2 ^ m + 1 : ℕ) : ZMod p) = 0 := by
      push_cast
      exact hadd
    exact (ZMod.natCast_eq_zero_iff (2 ^ m + 1) p).mp hcast

lemma order_dvd_pred {p d : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hord : orderOf (2 : ZMod p) = d) :
    d ∣ p - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd)
  rw [← hord]
  exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h2ne)

lemma odd_a_and_half_of_not_four_dvd {a d : ℕ} (hd2a : d ∣ 2 * a) (hda : ¬ d ∣ a)
    (h2d : 2 ∣ d) (h4d : ¬ 4 ∣ d) :
    Odd a ∧ Odd (d / 2) := by
  set m := d / 2
  have hdm : d = 2 * m := by omega
  have hm_odd : Odd m := by
    rw [Nat.odd_iff]
    omega
  have ha_odd : Odd a := by
    rw [Nat.odd_iff]
    by_contra heven
    have h2a : 2 ∣ a := by omega
    rcases h2a with ⟨b, rfl⟩
    have hm2b : m ∣ 2 * b := by
      rw [hdm] at hd2a
      exact (Nat.mul_dvd_mul_iff_left (by omega : 0 < 2)).mp hd2a
    have hcop : Nat.Coprime m 2 := by
      refine (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr ?_ |>.symm
      rcases hm_odd with ⟨k, hk⟩
      omega
    have hmb : m ∣ b := hcop.dvd_of_dvd_mul_left hm2b
    apply hda
    rw [hdm]
    exact mul_dvd_mul_left 2 hmb
  exact ⟨ha_odd, hm_odd⟩

lemma mod_eight_eq_three_of_mod_four_eq_three {p d : ℕ} (hp : p.Prime) (hp4 : p % 4 = 3)
    (h2d : 2 ∣ d) (hord : orderOf (2 : ZMod p) = d) :
    p % 8 = 3 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  have hnot7 : p % 8 ≠ 7 := by
    intro hp8
    have hsq : IsSquare (2 : ZMod p) :=
      (ZMod.exists_sq_eq_two_iff hp2).mpr (Or.inr hp8)
    rcases hsq with ⟨x, hx⟩
    have hxsq : x ^ 2 = (2 : ZMod p) := by
      rw [sq, ← hx]
    have hx0 : x ≠ 0 := by
      intro h0
      rw [h0] at hxsq
      have h20 : (2 : ZMod p) = 0 := by simpa using hxsq.symm
      have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h20)
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd)
    have hfermat : x ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hx0
    have hpow2 : (2 : ZMod p) ^ ((p - 1) / 2) = 1 := by
      rw [← hxsq, ← pow_mul, show 2 * ((p - 1) / 2) = p - 1 by omega, hfermat]
    have hdvd : d ∣ (p - 1) / 2 := by
      rw [← hord]
      exact orderOf_dvd_of_pow_eq_one hpow2
    have h2half : 2 ∣ (p - 1) / 2 := dvd_trans h2d hdvd
    omega
  omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R3.H2 := by
  rintro ⟨L1, hL1⟩ ⟨L2, hL2⟩
  refine ⟨L1 + L2 + 1, fun n hn d hd2a hda => ?_⟩
  obtain ⟨h2d, hpos⟩ := even_and_pos_of_dvd_two_mul_not_dvd hd2a hda
  set S := n.primeFactors.filter fun p =>
    n.factorization p = 1 ∧ orderOf (2 : ZMod p) = d
  by_cases hd2 : d = 2
  · have hsub : S ⊆ {3} := by
      intro p hp
      obtain ⟨hpn, _, hord⟩ := Finset.mem_filter.mp hp
      have hprime := Nat.prime_of_mem_primeFactors hpn
      have hdvd3 : p ∣ 3 := by
        have h := dvd_two_pow_half_add_one hprime h2d hpos hord
        rw [hd2] at h
        simpa using h
      exact Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hprime Nat.prime_three).mp hdvd3)
    have hcard : S.card ≤ 1 := by
      simpa using Finset.card_le_card hsub
    omega
  · have hd4 : 4 ≤ d := by omega
    set S1 := S.filter fun p => p % 4 = 1
    set S3 := S.filter fun p => ¬ p % 4 = 1
    have hsplit : S.card = S1.card + S3.card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter_not S S _),
        Finset.filter_union_filter_not_eq]
    have hS1 : S1.card ≤ L1 := by
      apply le_trans _ (hL1 n hn d hd2a hda h2d hd4)
      apply Finset.card_le_card
      intro p hp
      obtain ⟨hpS, hp4⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpn, hfac, hord⟩ := Finset.mem_filter.mp hpS
      have hprime := Nat.prime_of_mem_primeFactors hpn
      have hp2 := ne_two_of_orderOf_pos (by omega) hord
      exact Finset.mem_filter.mpr
        ⟨hpn, hfac, hp4, dvd_two_pow_half_add_one hprime h2d hpos hord,
          order_dvd_pred hprime hp2 hord, hord⟩
    have hS3 : S3.card ≤ L2 := by
      by_cases hne : S3.Nonempty
      · rcases hne with ⟨p0, hp0⟩
        obtain ⟨hp0S, hp0_ne1⟩ := Finset.mem_filter.mp hp0
        obtain ⟨hp0n, _, hp0_ord⟩ := Finset.mem_filter.mp hp0S
        have hp0_prime := Nat.prime_of_mem_primeFactors hp0n
        have hp0_ne2 := ne_two_of_orderOf_pos (by omega) hp0_ord
        have hp0_odd : p0 % 2 = 1 := hp0_prime.eq_two_or_odd.resolve_left hp0_ne2
        have hp0_mod4 : p0 % 4 = 3 := by omega
        have hd_dvd_p0 : d ∣ p0 - 1 := order_dvd_pred hp0_prime hp0_ne2 hp0_ord
        have hnot4d : ¬ 4 ∣ d := by
          intro h4d
          have h4p0 : 4 ∣ p0 - 1 := dvd_trans h4d hd_dvd_p0
          omega
        obtain ⟨ha_odd, hhalf_odd⟩ := odd_a_and_half_of_not_four_dvd hd2a hda h2d hnot4d
        have hd6 : 6 ≤ d := by
          rcases hhalf_odd with ⟨k, hk⟩
          omega
        apply le_trans _ (hL2 n hn d ha_odd hd2a hda h2d hhalf_odd hd6)
        apply Finset.card_le_card
        intro p hp
        obtain ⟨hpS, hp_ne1⟩ := Finset.mem_filter.mp hp
        obtain ⟨hpn, hfac, hord⟩ := Finset.mem_filter.mp hpS
        have hprime := Nat.prime_of_mem_primeFactors hpn
        have hp2 := ne_two_of_orderOf_pos (by omega) hord
        have hp_odd : p % 2 = 1 := hprime.eq_two_or_odd.resolve_left hp2
        have hp_mod4 : p % 4 = 3 := by omega
        exact Finset.mem_filter.mpr
          ⟨hpn, hfac, mod_eight_eq_three_of_mod_four_eq_three hprime hp_mod4 h2d hord,
            dvd_two_pow_half_add_one hprime h2d hpos hord,
            order_dvd_pred hprime hp2 hord, hord⟩
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
        simp
    omega

end OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R3_H2_R1
