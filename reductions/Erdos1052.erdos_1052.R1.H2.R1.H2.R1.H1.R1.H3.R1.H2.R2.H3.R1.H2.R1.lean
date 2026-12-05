import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H3_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H2.R2.H3.R1.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H2.R2.H3.R1.H2
-- Credit: @PetrouilFan

/-!
# Fermat-layer divisibility bridge for the a = 256 mod 512 step

H1 is the exact target with one additional substantive premise: the large
Fermat factor 1238926361552897 divides n. Dropping that premise recovers the
target verbatim, so H1 is the genuine open core and asks for no answer.

H2 is the proved bridge: the divisibility follows unconditionally from
IsUnitaryPerfect n, 48 <= padicValNat 2 n and a % 512 = 256, using the
already-merged parent lemma fermat_layer_dvd (an odd a multiple of 256 forces
every coprime divisor of 2^256+1 to divide n). main feeds the proved bridge
into H1 and returns the target.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H3_R1_H2_R1

/-- Open core: the target assuming the Fermat-factor divisibility. -/
def H1 : Prop :=
∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    607 ∣ n → 223 ∣ n → ¬ 3967 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → S.card ≤ 44 → 128 ∣ padicValNat 2 n →
    (∀ z ∈ S, 2626 ≤ z) →
    padicValNat 2 n % 512 = 256 →
    8 ∣ n.factorization 1238926361552897 → 1238926361552897 ^ 8 ∣ n →
    n.factorization 1238926361552897 % 32 ≠ 16 → n.factorization 1238926361552897 % 64 ≠ 32 →
    1238926361552897 ∣ n →
    padicValNat 2 n ≤ A

/-- Proved bridge: the Fermat factor divides n in this congruence class. -/
def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 48 ≤ padicValNat 2 n →
    padicValNat 2 n % 512 = 256 → 1238926361552897 ∣ n

/-- Proof of the bridge from the imported parent reduction. -/
lemma g_dvd_bridge : H2 := by
  intro n hp h48 hmod
  have h2n : 2 ∣ n := dvd_of_one_le_padicValNat ((show 1 ≤ 48 by norm_num).trans h48)
  exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H3_R1.fermat_layer_dvd hp h2n (c := 256) hmod (by norm_num) (by decide)

/-- Feed the proved bridge into H1. -/
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H3_R1.H2 := by
  intro h1 h2
  rcases h1 with ⟨A, h1⟩
  refine ⟨A, ?_⟩
  intro n hp hsq hS hSdef hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64 h31 hw h607 h223 nh3967 h48 hthick hc2 hc44 h128 hfloor hmod hg8 hgpow hg32 hg64
  exact h1 n hp hsq hS hSdef hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64 h31 hw h607 h223 nh3967 h48 hthick hc2 hc44 h128 hfloor hmod hg8 hgpow hg32 hg64 (h2 n hp h48 hmod)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H3_R1_H2_R1
