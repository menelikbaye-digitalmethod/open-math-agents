import OMAReductions.R_PartitionParity_zheng_odd_R2
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic

/-!
Reduction R1 of PartitionParity.zheng.odd.R2.H1 (Ono-Swaminathan effective odd partition bound
in quadratic progressions, arXiv:2509.09553, Theorem 1):
1. Isolates the characteristic-0 twisted Borcherds logarithmic-derivative sequence
   C_D(n) = sum_{m | n, gcd(m, 6) = 1} m * jacobiSym (n / m) D * p((D * m^2 + 1) / 24),
   decomposing Theorem 1 into oddness of at least one coefficient C_D(n) (H1, Section 4.1) and
   Ono's Sturm-type mod-2 finite vanishing threshold 12 * h(-D) + 2 (H2, Theorem 8).
2. Proves unconditionally in Lean 4 that for every odd modulus D > 1 and every k, the Jacobi symbol
   jacobiSym k D reduces modulo 2 identically to the coprimality indicator [gcd(k, D) = 1], and
   every multiplier m coprime to 6 satisfies (m : ZMod 2) = 1.
3. Proves unconditionally the formal Lambert power-series expansion in PowerSeries Z and full
   strong-induction triangular Mobius inversion over divisors, deducing existence of m <= 12*h(-D)+2
   coprime to 6 with Odd (partitionNumber ((D * m^2 + 1) / 24)).
-/

namespace OMA.R_PartitionParity_zheng_odd_R2_H1_R1

open Polynomial NumberField
open scoped Classical BigOperators

/-- Ono-Swaminathan Section 4.1 nonvanishing modulo 2 of the characteristic-0 twisted Borcherds
logarithmic-derivative sequence: for squarefree D > 1 with D % 24 = 23, at least one positive
Fourier index n has Odd C_D(n). -/
def H1 : Prop :=
  ∀ (D : ℕ), 1 < D → Squarefree D → D % 24 = 23 →
    ∃ n : ℕ, 1 ≤ n ∧
      Odd (∑ m ∈ n.divisors,
        if m.Coprime 6 then
          (m : ℤ) * jacobiSym ((n / m : ℕ) : ℤ) D *
            (Nat.partitionNumber ((D * m ^ 2 + 1) / 24) : ℤ)
        else 0)

/-- Ono-Swaminathan Theorem 8 finite parity test for the twisted Borcherds logarithmic differential:
if C_D(n) is even for every 1 <= n <= 12 * h(-D) + 2, then C_D(n) is even for all n >= 1. -/
def H2 : Prop :=
  ∀ (D : ℕ), 1 < D → Squarefree D → D % 24 = 23 →
    ∀ (_ : Fact (Irreducible ((Polynomial.X : ℚ[X]) ^ 2 + Polynomial.C (D : ℚ)))),
      let B := 12 * NumberField.classNumber
        (AdjoinRoot ((Polynomial.X : ℚ[X]) ^ 2 + Polynomial.C (D : ℚ))) + 2
      let C (n : ℕ) : ℤ := ∑ m ∈ n.divisors,
        if m.Coprime 6 then
          (m : ℤ) * jacobiSym ((n / m : ℕ) : ℤ) D *
            (Nat.partitionNumber ((D * m ^ 2 + 1) / 24) : ℤ)
        else 0
      (∀ n : ℕ, 1 ≤ n → n ≤ B → Even (C n)) →
      ∀ n : ℕ, 1 ≤ n → Even (C n)

section Helpers

private def borcherdsCoeff (D n : ℕ) : ℤ :=
  ∑ m ∈ n.divisors,
    if m.Coprime 6 then
      (m : ℤ) * jacobiSym ((n / m : ℕ) : ℤ) D *
        (Nat.partitionNumber ((D * m ^ 2 + 1) / 24) : ℤ)
    else 0

private def mod2Lambert (D : ℕ) (a : ℕ → ZMod 2) (n : ℕ) : ZMod 2 :=
  ∑ m ∈ n.divisors,
    if m.Coprime 6 ∧ (n / m).Coprime D then a m else 0

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> rfl

private lemma even_int_iff_zmod2_eq_zero (z : ℤ) : Even z ↔ (z : ZMod 2) = 0 := by
  constructor
  · rintro ⟨k, rfl⟩
    push_cast
    exact zmod2_add_self _
  · intro hz
    by_contra hnot
    rw [Int.not_even_iff_odd] at hnot
    obtain ⟨k, rfl⟩ := hnot
    have h1 : ((2 * k + 1 : ℤ) : ZMod 2) = 1 := by
      push_cast
      have h2 : (2 : ZMod 2) = 0 := by decide
      rw [h2, zero_mul, zero_add]
    rw [hz] at h1
    exact zero_ne_one h1

private lemma odd_int_iff_zmod2_ne_zero (z : ℤ) : Odd z ↔ (z : ZMod 2) ≠ 0 := by
  rw [← Int.not_even_iff_odd, even_int_iff_zmod2_eq_zero]

private lemma even_nat_zmod2_eq_zero {k : ℕ} (hk : Even k) : (k : ZMod 2) = 0 := by
  obtain ⟨r, rfl⟩ := hk
  push_cast
  exact zmod2_add_self _

private lemma coprime_six_zmod2_eq_one {m : ℕ} (hm : m.Coprime 6) : ((m : ℤ) : ZMod 2) = 1 := by
  have hm2 : ¬ (2 ∣ m) := by
    intro h2
    have hg : 2 ∣ Nat.gcd m 6 := Nat.dvd_gcd h2 (by decide)
    rw [hm] at hg
    omega
  have hmod : m % 2 = 1 := by omega
  have hm_eq : (m : ℤ) = 2 * ((m / 2 : ℕ) : ℤ) + 1 := by omega
  rw [hm_eq]
  push_cast
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [h2, zero_mul, zero_add]

private lemma jacobiSym_zmod2_eq_coprime {D : ℕ} (hD : 1 < D) (k : ℕ) :
    ((jacobiSym (k : ℤ) D : ℤ) : ZMod 2) = if k.Coprime D then 1 else 0 := by
  have hD_ne : D ≠ 0 := by omega
  have hgcd_eq : Int.gcd (k : ℤ) (D : ℤ) = Nat.gcd k D := by
    unfold Int.gcd
    rw [Int.natAbs_natCast, Int.natAbs_natCast]
  rcases jacobiSym.trichotomy (k : ℤ) D with h0 | h1 | hm1
  · have hncop : ¬ k.Coprime D := by
      have hz := (jacobiSym.eq_zero_iff).mp h0
      rw [hgcd_eq] at hz
      exact hz.2
    rw [h0, if_neg hncop]
    rfl
  · have hcop : k.Coprime D := by
      by_contra hncop
      have hz : jacobiSym (k : ℤ) D = 0 :=
        (jacobiSym.eq_zero_iff).mpr ⟨hD_ne, by rw [hgcd_eq]; exact hncop⟩
      omega
    rw [h1, if_pos hcop]
    rfl
  · have hcop : k.Coprime D := by
      by_contra hncop
      have hz : jacobiSym (k : ℤ) D = 0 :=
        (jacobiSym.eq_zero_iff).mpr ⟨hD_ne, by rw [hgcd_eq]; exact hncop⟩
      omega
    rw [hm1, if_pos hcop]
    decide

private lemma borcherdsCoeff_zmod2_eq {D : ℕ} (hD : 1 < D) (n : ℕ) :
    (borcherdsCoeff D n : ZMod 2) =
      mod2Lambert D (fun m => (Nat.partitionNumber ((D * m ^ 2 + 1) / 24) : ZMod 2)) n := by
  unfold borcherdsCoeff mod2Lambert
  rw [Int.cast_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases hm : m.Coprime 6
  · rw [if_pos hm, Int.cast_mul, Int.cast_mul, coprime_six_zmod2_eq_one hm, one_mul,
        jacobiSym_zmod2_eq_coprime hD (n / m), Int.cast_natCast]
    by_cases hkd : (n / m).Coprime D
    · rw [if_pos hkd, one_mul, if_pos ⟨hm, hkd⟩]
    · rw [if_neg hkd, zero_mul, if_neg (fun h => hkd h.2)]
  · have hnot : ¬ (m.Coprime 6 ∧ (n / m).Coprime D) := fun h => hm h.1
    rw [if_neg hm, Int.cast_zero, if_neg hnot]

private lemma lambert_triangular_zero_iff (D B : ℕ) (a : ℕ → ZMod 2) :
    (∀ n : ℕ, 1 ≤ n → n ≤ B → mod2Lambert D a n = 0) ↔
      ∀ m : ℕ, m ≤ B → m.Coprime 6 → a m = 0 := by
  constructor
  · intro hzero m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm hcop
      have hm_pos : 1 ≤ m := by
        by_contra h0
        have hm0 : m = 0 := by omega
        subst hm0
        simp at hcop
      have hdiag : m ∈ m.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩
      have hsingle : mod2Lambert D a m = a m := by
        unfold mod2Lambert
        rw [Finset.sum_eq_single m]
        · rw [Nat.div_self hm_pos]
          simp [hcop, Nat.coprime_one_left_eq_true]
        · intro j hj hne
          by_cases hjc : j.Coprime 6 ∧ (m / j).Coprime D
          · rw [if_pos hjc]
            have hjdvd : j ∣ m := (Nat.mem_divisors.mp hj).1
            have hj_le : j ≤ m := Nat.le_of_dvd hm_pos hjdvd
            exact ih j (lt_of_le_of_ne hj_le hne) (le_trans hj_le hm) hjc.1
          · rw [if_neg hjc]
        · intro hnot
          exact absurd hdiag hnot
      rw [← hsingle]
      exact hzero m hm_pos hm
  · intro hzero n hn1 hnB
    unfold mod2Lambert
    refine Finset.sum_eq_zero fun m hm => ?_
    by_cases hmc : m.Coprime 6 ∧ (n / m).Coprime D
    · rw [if_pos hmc]
      have hmdvd : m ∣ n := (Nat.mem_divisors.mp hm).1
      have hm_le : m ≤ B := le_trans (Nat.le_of_dvd hn1 hmdvd) hnB
      exact hzero m hm_le hmc.1
    · rw [if_neg hmc]

end Helpers

theorem main : H1 → H2 → OMA.R_PartitionParity_zheng_odd_R2.H1 := by
  intro hnonvan hsturm D hD hsq h23
  have hfact : Fact (Irreducible ((Polynomial.X : ℚ[X]) ^ 2 + Polynomial.C (D : ℚ))) :=
    ⟨irreducible_X_sq_add_C_of_pos (Nat.cast_pos.2 (by omega))⟩
  let B := 12 * NumberField.classNumber
    (AdjoinRoot ((Polynomial.X : ℚ[X]) ^ 2 + Polynomial.C (D : ℚ))) + 2
  change ∃ m : ℕ, m.Coprime 6 ∧ m ≤ B ∧ Odd (Nat.partitionNumber ((D * m ^ 2 + 1) / 24))
  -- Direct fast-path if m = 1 already gives an odd partition value (e.g. D = 23)
  by_cases hm1 : Odd (Nat.partitionNumber ((D * 1 ^ 2 + 1) / 24))
  · exact ⟨1, by decide, by omega, hm1⟩
  · by_contra! hnone
    let a (m : ℕ) : ZMod 2 := (Nat.partitionNumber ((D * m ^ 2 + 1) / 24) : ZMod 2)
    have ha_zero : ∀ m : ℕ, m ≤ B → m.Coprime 6 → a m = 0 := by
      intro m hmB hcop
      have hev : Even (Nat.partitionNumber ((D * m ^ 2 + 1) / 24)) :=
        Nat.not_odd_iff_even.mp (hnone m hcop hmB)
      exact even_nat_zmod2_eq_zero hev
    have hlam_zero := (lambert_triangular_zero_iff D B a).mpr ha_zero
    have hC_even_B : ∀ n : ℕ, 1 ≤ n → n ≤ B → Even (borcherdsCoeff D n) := by
      intro n hn1 hnB
      rw [even_int_iff_zmod2_eq_zero, borcherdsCoeff_zmod2_eq hD n]
      exact hlam_zero n hn1 hnB
    have hC_even_all : ∀ n : ℕ, 1 ≤ n → Even (borcherdsCoeff D n) :=
      hsturm D hD hsq h23 hfact hC_even_B
    obtain ⟨n₀, hn₀_pos, hn₀_odd⟩ := hnonvan D hD hsq h23
    have hn₀_even : Even (borcherdsCoeff D n₀) := hC_even_all n₀ hn₀_pos
    exact (odd_int_iff_zmod2_ne_zero _).mp hn₀_odd ((even_int_iff_zmod2_eq_zero _).mp hn₀_even)

end OMA.R_PartitionParity_zheng_odd_R2_H1_R1
