import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R1
import Mathlib

/-!
# Moving a binomial window to its left endpoint

Credit: @cheniverse
Source: https://www.erdosproblems.com/396

For P(m) = (m+1)...(m+L), the binomial recurrence gives
P(m) B(m+L) = Q(m) B(m), where B is the central binomial coefficient.
The common factor of P(m)² and Q(m) is determined by m modulo one positive
integer D depending only on L. Thus a finite table of exact multipliers works
for each length, even when searching for witnesses of arbitrarily large length.
The numerical size of D can be large. The existence of witnesses is H2.

The moving-endpoint identity also appears in upstream PR #55240.
-/

namespace OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R1_H2_R1

open Finset

/-- The common factor divides a product of fixed distances between even and odd offsets. -/
def H1 : Prop := ∀ m L : ℕ,
  let P := (m + L).descFactorial L
  let Q := 2 ^ L * ∏ j ∈ range L, (2 * (m + j) + 1)
  let D := 2 ^ L * ∏ j ∈ range L, (∏ i ∈ range L, Nat.dist (2 * (i + 1)) (2 * j + 1)) ^ 2
  (P ^ 2).gcd Q ∣ D

/-- For arbitrarily large lengths, some residue class contains a witness to its fixed test. -/
def H2 : Prop := ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧
  let L := k + 1
  let P := fun a : ℕ => (a + L).descFactorial L
  let Q := fun a : ℕ => 2 ^ L * ∏ j ∈ range L, (2 * (a + j) + 1)
  let D := 2 ^ L * ∏ j ∈ range L, (∏ i ∈ range L, Nat.dist (2 * (i + 1)) (2 * j + 1)) ^ 2
  ∃ r m : ℕ, r < D ∧ m ≡ r [MOD D] ∧ P m ^ 2 ∣ ((P r ^ 2).gcd (Q r)) * m.centralBinom

theorem period_pos (L : ℕ) :
    0 < 2 ^ L * ∏ j ∈ range L, (∏ i ∈ range L, Nat.dist (2 * (i + 1)) (2 * j + 1)) ^ 2 := by
  refine Nat.mul_pos (by positivity) (Finset.prod_pos fun j _ => pow_pos ?_ 2)
  exact Finset.prod_pos fun i _ => Nat.dist_pos_of_ne (by omega)

theorem window_product (m L : ℕ) :
    (m + L).descFactorial L = ∏ i ∈ range L, (m + i + 1) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Nat.add_succ, Nat.succ_descFactorial_succ, ih, Finset.prod_range_succ]
    exact Nat.mul_comm _ _

theorem endpoint_identity (m L : ℕ) :
    (m + L).descFactorial L * (m + L).centralBinom =
      (2 ^ L * ∏ j ∈ range L, (2 * (m + j) + 1)) * m.centralBinom := by
  induction L with
  | zero => simp
  | succ L ih =>
    have step := Nat.succ_mul_centralBinom_succ (m + L)
    calc
      (m + (L + 1)).descFactorial (L + 1) * (m + (L + 1)).centralBinom =
          (m + L).descFactorial L * ((m + L + 1) * (m + L + 1).centralBinom) := by
            rw [Nat.add_succ, Nat.succ_descFactorial_succ]
            ac_rfl
      _ = (2 * (2 * (m + L) + 1)) * ((m + L).descFactorial L * (m + L).centralBinom) := by
            rw [step]
            ring
      _ = _ := by rw [ih, pow_succ, Finset.prod_range_succ]; ring

private theorem square_test {P Q A B : ℕ} (hp : 0 < P) (h : P * B = Q * A) :
    P ∣ B ↔ P ^ 2 ∣ (P ^ 2).gcd Q * A := by
  rw [← gcd_eq_nat_gcd, dvd_gcd_mul_iff_dvd_mul, ← h, pow_two]
  exact (Nat.mul_dvd_mul_iff_left hp).symm

private theorem transfer {a b d D : ℕ} (h : a ≡ b [MOD D]) (hd : d ∣ D)
    (ha : d ∣ a) : d ∣ b :=
  Nat.modEq_zero_iff_dvd.mp ((h.of_dvd hd).symm.trans (Nat.modEq_zero_iff_dvd.mpr ha))

private theorem gcd_table {a b c e D : ℕ} (ha : a ≡ b [MOD D]) (hc : c ≡ e [MOD D])
    (h₁ : a.gcd c ∣ D) (h₂ : b.gcd e ∣ D) : a.gcd c = b.gcd e := by
  apply Nat.dvd_antisymm
  · exact Nat.dvd_gcd (transfer ha h₁ (Nat.gcd_dvd_left _ _))
      (transfer hc h₁ (Nat.gcd_dvd_right _ _))
  · exact Nat.dvd_gcd (transfer ha.symm h₂ (Nat.gcd_dvd_left _ _))
      (transfer hc.symm h₂ (Nat.gcd_dvd_right _ _))

/-- On each residue class the test is exact in both directions. -/
theorem residue_test (bound : H1) (m r L : ℕ) :
    let P := fun a : ℕ => (a + L).descFactorial L
    let Q := fun a : ℕ => 2 ^ L * ∏ j ∈ range L, (2 * (a + j) + 1)
    let D := 2 ^ L * ∏ j ∈ range L, (∏ i ∈ range L, Nat.dist (2 * (i + 1)) (2 * j + 1)) ^ 2
    m ≡ r [MOD D] →
      (P m ∣ (m + L).centralBinom ↔ P m ^ 2 ∣ ((P r ^ 2).gcd (Q r)) * m.centralBinom) := by
  intro P Q D hr
  have hp : P m ^ 2 ≡ P r ^ 2 [MOD D] := by
    simp only [P, window_product]
    exact (Nat.ModEq.prod (fun i _ => (hr.add_right i).add_right 1)).pow 2
  have hq : Q m ≡ Q r [MOD D] :=
    (Nat.ModEq.prod (fun j _ => ((hr.add_right j).mul_left 2).add_right 1)).mul_left _
  rw [← gcd_table hp hq (bound m L) (bound r L)]
  exact square_test (Nat.descFactorial_pos.mpr (by omega)) (endpoint_identity m L)

private theorem window_valuation (n L p : ℕ) (hle : L ≤ n) (hp : p.Prime) :
    (n.descFactorial L).factorization p = ∑ i ∈ range L, padicValNat p (n - i) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Nat.descFactorial_succ, Finset.sum_range_succ,
      Nat.factorization_mul (by omega) (Nat.descFactorial_pos.mpr (by omega)).ne',
      Finsupp.coe_add, Pi.add_apply, ih (by omega), Nat.factorization_def (n - L) hp, Nat.add_comm]

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R1.H2 := by
  intro bound existence K
  obtain ⟨k, hk, r, m, _, hr, test⟩ := existence K
  let L := k + 1
  have hd : (m + L).descFactorial L ∣ (m + L).centralBinom :=
    (residue_test bound m r L hr).mpr test
  refine ⟨k, hk, m + L, by dsimp [L]; omega, ?_⟩
  intro p hp
  rw [← window_valuation (m + L) (k + 1) p (by dsimp [L]; omega) hp]
  exact (Nat.factorization_le_iff_dvd (Nat.descFactorial_pos.mpr (by dsimp [L]; omega)).ne'
    (Nat.centralBinom_pos _).ne').mpr hd p

end OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R1_H2_R1
