import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R2_H3_R1_H2_R3_H4_R1_H2_R1_H2_R1_H2_R1

/-!
# Reduction Erdos396....H2.R1.H1.R1: k = 2 vs k ≥ 3

The parent is a medium-prime carry-deficit bound, quantified over every
admissible window length `k ≥ 2`. That family splits into the base window
`k = 2` (H1) and the remaining windows `k ≥ 3` (H2).
-/

-- Credit: @josephabickel

open Finset
open scoped Classical

namespace OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R2_H3_R1_H2_R3_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ k M B Q T d : ℕ, k = 2 → 2 ≤ k → k + 1 < M → 2 * k + 1 ≤ B → B ≤ Q → 1 < T →
    Q ^ (2 * d + 1) ≤ T → (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    6 ^ d * ((range T).filter fun u =>
      let n := M * (u + 1) - 1
      ∃ p ∈ Ioc B Q, p.Prime ∧ ∃ i ≤ k,
        p ∣ n - i ∧
        ((Icc 1 (Nat.log p (2 * n))).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card <
          padicValNat p (n - i)).card ≤
      160 * (k + 1) * 5 ^ d * T

def H2 : Prop :=
  ∀ k M B Q T d : ℕ, 3 ≤ k → k + 1 < M → 2 * k + 1 ≤ B → B ≤ Q → 1 < T →
    Q ^ (2 * d + 1) ≤ T → (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    6 ^ d * ((range T).filter fun u =>
      let n := M * (u + 1) - 1
      ∃ p ∈ Ioc B Q, p.Prime ∧ ∃ i ≤ k,
        p ∣ n - i ∧
        ((Icc 1 (Nat.log p (2 * n))).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card <
          padicValNat p (n - i)).card ≤
      160 * (k + 1) * 5 ^ d * T

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 →
    OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R2_H3_R1_H2_R3_H4_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h2 hrest k M B Q T d hk hM hB hBQ hT hQd hdiv
  have : k = 2 ∨ 3 ≤ k := by omega
  rcases this with heq | hge
  · exact h2 k M B Q T d heq hk hM hB hBQ hT hQd hdiv
  · exact hrest k M B Q T d hge hM hB hBQ hT hQd hdiv

end OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R2_H3_R1_H2_R3_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1
