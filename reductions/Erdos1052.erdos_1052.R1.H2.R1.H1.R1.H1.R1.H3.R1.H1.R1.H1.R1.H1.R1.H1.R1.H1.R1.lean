import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1

/-!
# Divisor restrictions on a Fermat prime in a unitary-perfect number

Write a for the exponent of 2 in n and s for the exponent of 2 in a.
In the prime-Fermat case the successor of F_s supplies every 2^d+1
with odd d dividing 2^s-1. The first hypothesis records the resulting
forbidden prime chains and the finite gap from s = 5 through s = 88.
The second asks for a bound on the remaining exponents under those constraints.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ n s : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) →
    n.factorization 3 % 4 = 2 → 0 < s →
    padicValNat 2 n % 2^(s+1) = 2^s → (2^(2^s)+1).Prime →
    (s ≤ 4 ∨ 89 ≤ s) ∧
    (∀ m ∈ ([5,6,7,8,9,11,17,23,29,37,41,43,47,52,53,57,59,61,67,71,73,76,79,83,97,101,103,113,131,139,151,157,163,173,178,179,181,191,193,211,214,223,229,233,239,274,298,359,411,431,443,491,508,562,586,659,683,719,743,796,1108,1228,1282,1306,1492] : List ℕ), ¬m ∣ s) ∧
    (∀ q : ℕ, q.Prime → q ≠ 3 → q % 8 = 3 → ¬q*(q/2) ∣ 2^s-1) ∧
    (∀ q : ℕ, q.Prime → q % 152 = 75 → ¬(q/2) ∣ 2^s-1)

def H2 : Prop :=
  ∃ B : ℕ, ∀ n s : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) →
    800 < n.factorization 3 → n.factorization 3 % 4 = 2 →
    padicValNat 2 n % 2^(s+1) = 2^s → (2^(2^s)+1).Prime → 89 ≤ s →
    (∀ m ∈ ([5,6,7,8,9,11,17,23,29,37,41,43,47,52,53,57,59,61,67,71,73,76,79,83,97,101,103,113,131,139,151,157,163,173,178,179,181,191,193,211,214,223,229,233,239,274,298,359,411,431,443,491,508,562,586,659,683,719,743,796,1108,1228,1282,1306,1492] : List ℕ), ¬m ∣ s) →
    (∀ q : ℕ, q.Prime → q ≠ 3 → q % 8 = 3 → ¬q*(q/2) ∣ 2^s-1) →
    (∀ q : ℕ, q.Prime → q % 152 = 75 → ¬(q/2) ∣ 2^s-1) →
    (∀ r : ℕ, r.Prime → r % 40 = 19 → 2^s % (r/2) ≠ 1) →
    (∀ q : ℕ, q.Prime → q ∣ 2^padicValNat 2 n + 1 →
      2^22 ∣ q-1 ∧ ¬∃ j k : ℕ, q+1 = 2^j * 3^k) → 2^s ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  rintro exclusions ⟨B,bound⟩
  refine ⟨max B 16, ?_⟩
  intro n
  dsimp only
  intro hn hS heLarge he _ _ _ _ _ _ twenty _ _ seed fern inherited t dt
  have apos : padicValNat 2 n ≠ 0 := by
    have h : 0 < padicValNat 2 n :=
      one_le_padicValNat_of_dvd hn.2.ne'
        (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect hn)
    omega
  obtain ⟨s,u,hu,prod⟩ := Nat.exists_eq_two_pow_mul_odd apos
  have exponent_le (k : ℕ) (dv : 2^k ∣ padicValNat 2 n) : k ≤ s := by
    have inside : 2^k ∣ 2^s*u := prod ▸ dv
    have co : Nat.Coprime (2^k) u := (Nat.coprime_two_left.mpr hu).pow_left k
    exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1<2)).mp (co.dvd_of_dvd_mul_right inside)
  have hs20 := exponent_le 20 twenty
  have exactIndex := (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.mod_two_pow_unique hu prod (s := s)).mpr rfl
  have fp := fern s exactIndex
  obtain ⟨gap, periods, quadratic, linear⟩ := exclusions n s hn hS he (by omega) exactIndex fp
  have large : 89 ≤ s := by omega
  have hs := bound n s hn hS heLarge he exactIndex fp large periods quadratic linear
    (inherited s exactIndex).1 seed
  exact (Nat.pow_le_pow_right (by decide : 0<2) (exponent_le t dt)).trans
    (hs.trans (Nat.le_max_left _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
