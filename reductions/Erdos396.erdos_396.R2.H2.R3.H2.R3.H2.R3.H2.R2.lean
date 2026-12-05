import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R3
import Mathlib

/-!
# Two-lemma carry criterion for `Erdos396.erdos_396.R2.H2.R3.H2.R3.H2.R3.H2`

* `H1`: one carry of `n + n` in base `p` forces `p ∣ C(2n, n)` (Kummer).
* `H2`: `p ∣ C(2n, n)` forces `s_p(2n) < 2 s_p(n)`, since `(p - 1) v_p(C(2n, n)) = 2 s_p(n) - s_p(2n)`.
* `H3`: the remaining sieve core, with the step's condition replaced by the explicit carry condition
  `∃ j ≥ 1, p ^ j ≤ 2 (n mod p ^ j)`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R3_H2_R2

open Finset

def H1 : Prop :=
  ∀ p n : ℕ, p.Prime → (∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (n % p ^ j)) → p ∣ Nat.centralBinom n

def H2 : Prop :=
  ∀ p n : ℕ, p.Prime → p ∣ Nat.centralBinom n →
    (Nat.digits p (2 * n)).sum < 2 * (Nat.digits p n).sum

/-- The sieve core with the explicit carry condition. -/
def H3 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 * k + 2 ≤ B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ, ∃ G : Finset ℕ, G ⊆ range T ∧
      (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < G.card ∧
      ∀ t ∈ G, ∀ p : ℕ, p.Prime → B < p → p ≤ M * (t + 1) - 1 → ∀ i ≤ k,
        p ∣ M * (t + 1) - 1 - i →
        ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * ((M * (t + 1) - 1) % p ^ j)

theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R3.H2 := by
  intro h1 h2 h3 k
  obtain ⟨B, hB, hM⟩ := h3 k
  refine ⟨B, hB, fun M hkM hs => ?_⟩
  obtain ⟨T, G, hG, hcard, hgood⟩ := hM M hkM hs
  exact ⟨T, G, hG, hcard, fun t ht p hp hBp hpn i hi hd => h2 p _ hp (h1 p _ hp (hgood t ht p hp hBp hpn i hi hd))⟩

end OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R3_H2_R2
