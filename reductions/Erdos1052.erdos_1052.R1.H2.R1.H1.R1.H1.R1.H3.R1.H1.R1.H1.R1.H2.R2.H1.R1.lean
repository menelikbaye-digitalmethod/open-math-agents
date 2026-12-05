import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R2
import Mathlib.FieldTheory.Finite.Basic

/-! Trace the largest prime divisor congruent to 3 modulo 4 to a divisor
of one of the two prime-power shifts. Every intermediate supplier is
congruent to 1 modulo 4. -/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R1.H2.R2.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R1.H2.R2.H1
-- Credit: @proxical

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R2_H1_R1

-- uses note #243115

open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul sum_udiv_of_isUnitaryPerfect)
open scoped BigOperators

-- Direct suppliers from the binary prime power.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    800 < n.factorization 3 →
    n.factorization 3 % 4 ≠ 2 →
    (∀ d ∈ ({502, 503, 508, 509, 512, 514, 521, 523, 524, 526, 538, 541, 542, 547, 548, 554, 556, 557,
        562, 563, 566, 569, 571, 586, 587, 593, 596, 599, 601, 604, 607, 613, 614, 617, 619,
        622, 626, 628, 631, 634, 641, 643, 647, 652, 653, 659, 661, 662, 668, 673, 674, 677,
        683, 691, 692, 694, 698, 701, 706, 709, 716, 718, 719, 724, 727, 733, 734, 739, 743,
        746, 751, 757, 758, 761, 766, 769, 772, 773, 778, 787, 788, 794, 796, 797} : Finset ℕ),
      n.factorization 3 % (2 * d) ≠ d) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({31, 40, 41, 43, 44, 47, 49, 53, 58, 61, 71, 73, 79, 88, 89, 92, 93, 101, 103, 104, 107, 109,
        113, 127, 128, 129, 136, 137, 139, 148, 151, 159, 161, 163, 164, 166, 167, 172, 173,
        174, 176, 178, 179, 181, 183, 184, 187, 188, 191, 193, 194, 197, 199, 200} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    ∀ q ∈ n.primeFactors, 3 < q → 4 ∣ q + 1 →
      (∀ p ∈ n.primeFactors, 4 ∣ p + 1 → p ≤ q) →
      Odd (n.factorization 2) → q ∣ 1 + 2 ^ n.factorization 2 → q ≤ A

-- Direct suppliers from the ternary prime power.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    800 < n.factorization 3 →
    n.factorization 3 % 4 ≠ 2 →
    (∀ d ∈ ({502, 503, 508, 509, 512, 514, 521, 523, 524, 526, 538, 541, 542, 547, 548, 554, 556, 557,
        562, 563, 566, 569, 571, 586, 587, 593, 596, 599, 601, 604, 607, 613, 614, 617, 619,
        622, 626, 628, 631, 634, 641, 643, 647, 652, 653, 659, 661, 662, 668, 673, 674, 677,
        683, 691, 692, 694, 698, 701, 706, 709, 716, 718, 719, 724, 727, 733, 734, 739, 743,
        746, 751, 757, 758, 761, 766, 769, 772, 773, 778, 787, 788, 794, 796, 797} : Finset ℕ),
      n.factorization 3 % (2 * d) ≠ d) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({31, 40, 41, 43, 44, 47, 49, 53, 58, 61, 71, 73, 79, 88, 89, 92, 93, 101, 103, 104, 107, 109,
        113, 127, 128, 129, 136, 137, 139, 148, 151, 159, 161, 163, 164, 166, 167, 172, 173,
        174, 176, 178, 179, 181, 183, 184, 187, 188, 191, 193, 194, 197, 199, 200} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    ∀ q ∈ n.primeFactors, 3 < q → 4 ∣ q + 1 →
      (∀ p ∈ n.primeFactors, 4 ∣ p + 1 → p ≤ q) →
      Odd (n.factorization 3) → q ∣ 1 + 3 ^ n.factorization 3 → q ≤ A

-- Indirect suppliers through a chain of primes congruent to 1 modulo 4.
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    800 < n.factorization 3 →
    n.factorization 3 % 4 ≠ 2 →
    (∀ d ∈ ({502, 503, 508, 509, 512, 514, 521, 523, 524, 526, 538, 541, 542, 547, 548, 554, 556, 557,
        562, 563, 566, 569, 571, 586, 587, 593, 596, 599, 601, 604, 607, 613, 614, 617, 619,
        622, 626, 628, 631, 634, 641, 643, 647, 652, 653, 659, 661, 662, 668, 673, 674, 677,
        683, 691, 692, 694, 698, 701, 706, 709, 716, 718, 719, 724, 727, 733, 734, 739, 743,
        746, 751, 757, 758, 761, 766, 769, 772, 773, 778, 787, 788, 794, 796, 797} : Finset ℕ),
      n.factorization 3 % (2 * d) ≠ d) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({31, 40, 41, 43, 44, 47, 49, 53, 58, 61, 71, 73, 79, 88, 89, 92, 93, 101, 103, 104, 107, 109,
        113, 127, 128, 129, 136, 137, 139, 148, 151, 159, 161, 163, 164, 166, 167, 172, 173,
        174, 176, 178, 179, 181, 183, 184, 187, 188, 191, 193, 194, 197, 199, 200} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    ∀ q ∈ n.primeFactors, 3 < q → 4 ∣ q + 1 →
      (∀ p ∈ n.primeFactors, 4 ∣ p + 1 → p ≤ q) →
      ∀ s, Relation.TransGen
        (fun r p => p ∈ n.primeFactors ∧ p % 4 = 1 ∧ r < p ∧ r ∣ (p + 1) / 2) q s →
        (s ∣ 1 + 2 ^ n.factorization 2 ∨ s ∣ 1 + 3 ^ n.factorization 3) → q ≤ A

theorem seed_exponent_odd {q b e : ℕ} (hq : q.Prime) (hq3 : 3 < q)
    (hq4 : 4 ∣ q + 1) (hdiv : q ∣ 1 + b ^ e) : Odd e := by
  let _ : Fact q.Prime := ⟨hq⟩
  let _ : Fact (2 < q) := ⟨by omega⟩
  have hz := (ZMod.natCast_eq_zero_iff (1 + b ^ e) q).2 hdiv
  push_cast at hz
  have hneg : (b : ZMod q) ^ e = -1 := by
    linear_combination hz
  by_contra hn
  obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp hn
  let x : ZMod q := (b : ZMod q) ^ k
  have hx : x ^ 2 = -1 := by
    dsimp [x]
    rwa [← pow_mul, show k * 2 = e by omega]
  have hx0 : x ≠ 0 := by
    intro h
    simp [h] at hx
  have hodd : Odd ((q - 1) / 2) := by
    rw [Nat.odd_iff]
    rw [Nat.dvd_iff_mod_eq_zero] at hq4
    omega
  apply ZMod.neg_one_ne_one (n := q)
  calc
    -1 = (-1 : ZMod q) ^ ((q - 1) / 2) := hodd.neg_one_pow.symm
    _ = x ^ (q - 1) := by rw [← hx, ← pow_mul, show 2 * ((q - 1) / 2) = q - 1 by omega]
    _ = 1 := ZMod.pow_card_sub_one_eq_one hx0

theorem incoming_supplier {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hr : r ∈ n.primeFactors) :
    ∃ p ∈ n.primeFactors, r ∣ 1 + p ^ n.factorization p := by
  have hprod : r ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
    rw [prod_eq_two_mul hn]
    exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hr) 2
  exact ((Nat.prime_of_mem_primeFactors hr).prime.dvd_finsetProd_iff _).mp hprod

theorem supplier_chain {n Q r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hrep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (hmax : ∀ p ∈ n.primeFactors, 4 ∣ p + 1 → p ≤ Q)
    (hQ3 : 3 < Q) (hr : r ∈ n.primeFactors) (hrQ : Q ≤ r) :
    ∃ s, (r = s ∨ Relation.TransGen
      (fun i p => p ∈ n.primeFactors ∧ p % 4 = 1 ∧ i < p ∧ i ∣ (p + 1) / 2) r s) ∧
      (s ∣ 1 + 2 ^ n.factorization 2 ∨ s ∣ 1 + 3 ^ n.factorization 3) := by
  suffices aux : ∀ k r, n - r = k → r ∈ n.primeFactors → Q ≤ r →
      ∃ s, (r = s ∨ Relation.TransGen
        (fun i p => p ∈ n.primeFactors ∧ p % 4 = 1 ∧ i < p ∧ i ∣ (p + 1) / 2) r s) ∧
        (s ∣ 1 + 2 ^ n.factorization 2 ∨ s ∣ 1 + 3 ^ n.factorization 3) from
    aux (n - r) r rfl hr hrQ
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro r hk hr hrQ
    obtain ⟨p, hp, hd⟩ := incoming_supplier hn hr
    by_cases hp2 : p = 2
    · subst p
      exact ⟨r, Or.inl rfl, Or.inl hd⟩
    by_cases hp3 : p = 3
    · subst p
      exact ⟨r, Or.inl rfl, Or.inr hd⟩
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hn0 := (sum_udiv_of_isUnitaryPerfect hn).1.ne'
    have hpos := hprime.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp)
    have hfactor : n.factorization p = 1 := by
      by_contra h
      have hsq := (hprime.pow_dvd_iff_le_factorization hn0).2 (by omega : 2 ≤ n.factorization p)
      exact hp3 ((hrep p).mp ⟨hprime, hp2, hsq⟩)
    have hpodd := hprime.eq_two_or_odd.resolve_left hp2
    have hsplit : 1 + p = 2 * ((p + 1) / 2) := by omega
    rw [hfactor, pow_one, hsplit] at hd
    have hrprime := Nat.prime_of_mem_primeFactors hr
    have hhalf : r ∣ (p + 1) / 2 :=
      (hrprime.dvd_mul.mp hd).resolve_left fun h => by
        have := Nat.le_of_dvd (by decide : 0 < 2) h
        omega
    have hle := Nat.le_of_dvd (show 0 < (p + 1) / 2 by have := hprime.two_le; omega) hhalf
    have hrp : r < p := by omega
    have hp4 : p % 4 = 1 := by
      have hnot : ¬ 4 ∣ p + 1 := fun h => by have := hmax p hp h; omega
      rw [Nat.dvd_iff_mod_eq_zero] at hnot
      omega
    have hpn := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) (Nat.dvd_of_mem_primeFactors hp)
    obtain ⟨s, heq | hpath, hseed⟩ := ih (n - p) (by omega) p rfl hp (by omega)
    · subst s
      exact ⟨p, Or.inr (.single ⟨hp, hp4, hrp, hhalf⟩), hseed⟩
    · exact ⟨s, Or.inr (.trans (.single ⟨hp, hp4, hrp, hhalf⟩) hpath), hseed⟩

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R2.H1 := by
  classical
  rintro ⟨A, hA⟩ ⟨B, hB⟩ ⟨C, hC⟩
  refine ⟨max 3 (max A (max B C)), ?_⟩
  intro n hn hrep he he4 hE hD1 hD2 q hq hq4
  let S := n.primeFactors.filter fun p => 4 ∣ p + 1
  have hqS : q ∈ S := Finset.mem_filter.mpr ⟨hq, hq4⟩
  let Q := S.max' ⟨q, hqS⟩
  have hQ : Q ∈ n.primeFactors ∧ 4 ∣ Q + 1 :=
    Finset.mem_filter.mp (show Q ∈ S from S.max'_mem ⟨q, hqS⟩)
  have hqQ : q ≤ Q := S.le_max' q hqS
  have hmax (p : ℕ) (hp : p ∈ n.primeFactors) (hp4 : 4 ∣ p + 1) : p ≤ Q :=
    S.le_max' p (Finset.mem_filter.mpr ⟨hp, hp4⟩)
  apply hqQ.trans
  by_cases hQ3 : 3 < Q
  · obtain ⟨s, heq | hchain, hseed⟩ := supplier_chain hn hrep hmax hQ3 hQ.1 le_rfl
    · subst s
      have hp := Nat.prime_of_mem_primeFactors hQ.1
      rcases hseed with hb | ht
      · exact (hA n hn hrep he he4 hE hD1 hD2 Q hQ.1 hQ3 hQ.2 hmax
          (seed_exponent_odd hp hQ3 hQ.2 hb) hb).trans
          ((le_max_left _ _).trans (le_max_right _ _))
      · exact (hB n hn hrep he he4 hE hD1 hD2 Q hQ.1 hQ3 hQ.2 hmax
          (seed_exponent_odd hp hQ3 hQ.2 ht) ht).trans
          ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    · exact (hC n hn hrep he he4 hE hD1 hD2 Q hQ.1 hQ3 hQ.2 hmax s hchain hseed).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  · exact (Nat.le_of_not_gt hQ3).trans (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R2_H1_R1
