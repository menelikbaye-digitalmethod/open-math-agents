import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R1
import Mathlib

/-!
# Kummer Carry Criterion for Individual Large-Prime Certificates

We reduce `OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1.H1` by replacing each prime-valuation
inequality `m.factorization p ≤ m.centralBinom.factorization p` with its equivalent base-`p`
Kummer carry count.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1

/-- By Kummer's theorem, having at least `m.factorization p` base-`p` carries when doubling `m`
implies `m.factorization p ≤ m.centralBinom.factorization p`. -/
def H1 : Prop :=
  ∀ m p : ℕ, p.Prime →
    m.factorization p ≤
      ((Finset.Ico 1 (Nat.log p (2 * m) + 1)).filter
        (fun r => p ^ r ≤ 2 * (m % p ^ r))).card →
    m.factorization p ≤ m.centralBinom.factorization p

/-- Aligned window search with individual large-prime certificates stated directly via
base-`p` Kummer carries. -/
def H2 : Prop :=
  ∀ k : ℕ, 17 ≤ k →
    (∃ n : ℕ, n.descFactorial (k + 1) ∣ n.centralBinom) →
    ∃ a : ℕ, (k + 2).factorial ^ 2 ∣ a + (k + 2) + 1 ∧
      ∀ j : ℕ, 0 < j → j ≤ k + 2 → ∀ p : ℕ, p.Prime → k + 2 < p →
        (a + j).factorization p ≤
          ((Finset.Ico 1 (Nat.log p (2 * (a + j)) + 1)).filter
            (fun r => p ^ r ≤ 2 * ((a + j) % p ^ r))).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1.H1 := by
  intro h1 h2 k hk hw
  obtain ⟨a, halign, hrun⟩ := h2 k hk hw
  exact ⟨a, halign, fun j hj hjL p hp hlt => h1 (a + j) p hp (hrun j hj hjL p hp hlt)⟩

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1
