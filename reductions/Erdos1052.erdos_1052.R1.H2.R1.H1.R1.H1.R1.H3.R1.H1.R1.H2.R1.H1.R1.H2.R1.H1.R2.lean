import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1

/-! For an odd binary exponent, geometric quotients place a uniform limit
on the multiplicity of every prime at least five. The remaining arithmetic
question concerns the size of the prime bases alone. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R2
open Finset

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ r, r.Prime ∧ r≠2 ∧ r^2∣n ↔ r=3) →
    Odd (padicValNat 2 n) → ∀ p : ℕ, p.Prime → 5≤p →
    (padicValNat 2 n).factorization p ≤ n.factorization 3+1

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 764 →
    padicValNat 2 n % 2 = 1 →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    5 ∣ n → 7 ∣ n → 41 ∣ n → ¬ 13 ∣ n →
    (∃ q : ℕ, q.Prime ∧ q ∣ n ∧ 5 ∣ q+1 ∧ ¬ 25 ∣ q+1) →
    (∀ r : ℕ, r.Prime → 5 ≤ r → (padicValNat 2 n).factorization r ≤ 765) →
    ∀ p ∈ (padicValNat 2 n).primeFactors, p % 3 = 1 →
      p ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro mult bound
  obtain ⟨B,hB⟩ := bound
  refine ⟨(B+1)^765,?_⟩
  intro n up only3 e odd sieve five seven fortyone thirteen supply p hp good
  have cap (r : ℕ) (pr : r.Prime) (h : 5≤r) : (padicValNat 2 n).factorization r≤765 := by
    simpa [e] using mult n up only3 (Nat.odd_iff.mpr odd) r pr h
  have pp := Nat.prime_of_mem_primeFactors hp
  have lo : 5≤p := by
    have htwo := pp.two_le
    have ne : p≠4 := fun h => (by decide : ¬Nat.Prime 4) (h ▸ pp)
    omega
  exact (Nat.pow_le_pow_left (show p≤B+1 from
    (hB n up only3 e odd sieve five seven fortyone thirteen supply cap p hp good).trans (Nat.le_succ B)) _).trans
    (Nat.pow_le_pow_right (by omega) (cap p pp lo))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R2
