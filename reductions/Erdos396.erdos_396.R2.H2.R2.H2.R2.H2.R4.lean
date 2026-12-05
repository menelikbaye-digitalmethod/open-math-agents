import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2
import Mathlib

/-!
# Base-`p` Digit-Sum Drop & Medium-Prime Elimination (`R4`) for `Erdos396.erdos_396.R2.H2.R2.H2.R2.H2`

Raising the smoothness cutoff to `2 * k + 1 ≤ B` renders the medium-prime branch `B < p ≤ 2 * k`
vacuous, and we convert the large-prime cofactor remainder-carry condition into Legendre's
base-`p` digit-sum drop:
1. (`H1`) Kummer carry existence: `p ∣ q.centralBinom` implies `∃ j ≥ 1, p ^ j ≤ 2 * (q % p ^ j)`.
2. (`H2`) Legendre digit-sum drop: `(Nat.digits p (2 * q)).sum < 2 * (Nat.digits p q).sum`
   implies `p ∣ q.centralBinom`.
-/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R4

open Finset

/-- Kummer carry existence: any prime dividing `q.centralBinom` has a base-`p` carry at some `j ≥ 1`. -/
def H1 : Prop :=
  ∀ p q : ℕ, p.Prime → p ∣ q.centralBinom → ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (q % p ^ j)

/-- Legendre digit-sum drop implies central-binomial divisibility. -/
def H2 : Prop :=
  ∀ p q : ℕ, p.Prime → (Nat.digits p (2 * q)).sum < 2 * (Nat.digits p q).sum → p ∣ q.centralBinom

/-- Open core: complementary exceptional-set bound for base-`p` digit-sum drops on the
cofactor `(n - i) / p` at primes `p > B` (`2 * k + 2 ≤ B`). -/
def H3 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 * k + 2 ≤ B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ, ∃ E : Finset ℕ, E ⊆ range T ∧
      E.card + (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < T ∧
      ∀ t < T, t ∉ E → ∀ p : ℕ, p.Prime → B < p → ∀ i : ℕ, i ≤ k →
        p ∣ M * (t + 1) - 1 - i →
        (Nat.digits p (2 * ((M * (t + 1) - 1 - i) / p))).sum <
          2 * (Nat.digits p ((M * (t + 1) - 1 - i) / p)).sum

theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2.H2 := by
  intro h1 h2 h3 k
  obtain ⟨B, hkB, hM_all⟩ := h3 k
  refine ⟨B, by omega, by omega, fun M hM hMsmooth => ?_⟩
  obtain ⟨T, E, hET, hEcard, hdrop⟩ := hM_all M hM hMsmooth
  refine ⟨T, E, hET, hEcard, fun t ht htE p hp hpB => ⟨fun hle _ => by omega, fun _ i hik hpdvd => ?_⟩⟩
  exact h1 p ((M * (t + 1) - 1 - i) / p) hp
    (h2 p ((M * (t + 1) - 1 - i) / p) hp (hdrop t ht htE p hp hpB i hik hpdvd))

end OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R4
