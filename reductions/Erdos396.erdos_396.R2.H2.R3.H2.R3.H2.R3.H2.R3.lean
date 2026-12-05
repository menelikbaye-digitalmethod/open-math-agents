import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R3
import Mathlib

/-!
# Two-lemma carry criterion for `Erdos396.erdos_396.R2.H2.R3.H2.R3.H2.R3.H2`

* `H1`: a base-`p` digit `d ≥ p/2` (at place `r`) makes `n mod p^(r+1) ≥ p^(r+1)/2`, i.e. a carry of `n + n` at place `r + 1`.
* `H2`: one carry of `n + n` in base `p` forces `s_p(2n) < 2 s_p(n)` (Legendre).
* `H3`: the remaining sieve core, with the step's condition replaced by a base-`p` digit condition `∃ r, p ≤ 2 ⌊n / p^r⌋ mod p`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R3_H2_R3

open Finset

def H1 : Prop :=
  ∀ p n : ℕ, p.Prime → (∃ r : ℕ, p ≤ 2 * (n / p ^ r % p)) →
    ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (n % p ^ j)

def H2 : Prop :=
  ∀ p n : ℕ, p.Prime → (∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (n % p ^ j)) →
    (Nat.digits p (2 * n)).sum < 2 * (Nat.digits p n).sum

/-- The remaining sieve core. -/
def H3 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 * k + 2 ≤ B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ, ∃ G : Finset ℕ, G ⊆ range T ∧
      (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < G.card ∧
      ∀ t ∈ G, ∀ p : ℕ, p.Prime → B < p → p ≤ M * (t + 1) - 1 → ∀ i ≤ k,
        p ∣ M * (t + 1) - 1 - i →
        ∃ r : ℕ, p ≤ 2 * ((M * (t + 1) - 1) / p ^ r % p)

theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R3.H2 := by
  intro h1 h2 h3 k
  obtain ⟨B, hB, hM⟩ := h3 k
  refine ⟨B, hB, fun M hkM hs => ?_⟩
  obtain ⟨T, G, hG, hcard, hgood⟩ := hM M hkM hs
  exact ⟨T, G, hG, hcard, fun t ht p hp hBp hpn i hi hd => h2 p _ hp (h1 p _ hp (hgood t ht p hp hBp hpn i hi hd))⟩

end OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R3_H2_R3
