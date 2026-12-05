import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Cofactor Digit-Lifting Reduction (`R3`) for `Erdos396.erdos_396.R1.H2.R1.H2.R1.H2.R1.H2`

We translate the higher-digit (`a ≥ 2`) Kummer carry obligation on the 18 smoothed residuals
`q_i = (2431 * 18!) / (i + 1) * (B! * (u + 1)) - 1` directly into upper-half base-`p` digits
of the shifted cofactor `(n - i) / p`:
1. (`H1`) Any upper-half base-`p` digit of `n` at index `r ≥ 1` (`p ≤ 2 * ((n / p ^ r) % p)`)
   produces a Kummer carry at `a = r + 1 ∈ Ico 2 (Nat.log p (n + n) + 1)`.
2. (`H2`) Whenever `35 ≤ B < p`, `i < 18`, and `p ∣ (2431 * 18!) / (i + 1) * (B! * (u + 1)) - 1`,
   setting `n = (2431 * 18!) * (B! * (u + 1)) - 1`, we have `p ∣ n - i` and every base-`p`
   digit `r` of `(n - i) / p` equals the `(r + 1)`-st base-`p` digit of `n`.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R1_H2_R3

open Finset

/-- Upper-half base-`p` digit at index `r ≥ 1` implies a Kummer carry in `Ico 2 (Nat.log p (n + n) + 1)`. -/
def H1 : Prop :=
  ∀ p n r : ℕ, p.Prime → 1 ≤ r → p ≤ 2 * ((n / p ^ r) % p) →
    ∃ a ∈ Ico 2 (Nat.log p (n + n) + 1), p ^ a ≤ n % p ^ a + n % p ^ a

/-- Shifted-cofactor base-`p` digit shift along the 18 smoothed linear forms. -/
def H2 : Prop :=
  ∀ B u i p : ℕ, 35 ≤ B → i < 18 → p.Prime → B < p →
    p ∣ (2431 * Nat.factorial 18) / (i + 1) * (B.factorial * (u + 1)) - 1 →
    let n := (2431 * Nat.factorial 18) * (B.factorial * (u + 1)) - 1
    p ∣ n - i ∧ ∀ r : ℕ, (((n - i) / p) / p ^ r) % p = (n / p ^ (r + 1)) % p

/-- Open core: dense cofactor upper-half base-`p` digits across the 18 smoothed linear forms. -/
def H3 : Prop :=
  ∃ B : ℕ, 35 ≤ B ∧
    let M := 2431 * Nat.factorial 18
    ∃ T : ℕ, ∃ G : Finset ℕ, G ⊆ range T ∧
      18 * (T / B + Nat.sqrt (M * B.factorial * T) + 1) < G.card ∧
      ∀ u ∈ G,
        let n := M * (B.factorial * (u + 1)) - 1
        ∀ i ∈ range 18,
          let q := M / (i + 1) * (B.factorial * (u + 1)) - 1
          ∀ p : ℕ, p.Prime → B < p → p ∣ q →
            ∃ r : ℕ, p ≤ 2 * ((((n - i) / p) / p ^ r) % p)

theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3
  obtain ⟨B, hB, T, G, hGT, hcard, hdig⟩ := h3
  refine ⟨B, hB, T, G, hGT, hcard, fun u hu i hi p hp hpB hpdvd => ?_⟩
  obtain ⟨r, hr⟩ := hdig u hu i hi p hp hpB hpdvd
  have hshift := (h2 B u i p hB (mem_range.mp hi) hp hpB hpdvd).2 r
  rw [hshift] at hr
  exact h1 p ((2431 * Nat.factorial 18) * (B.factorial * (u + 1)) - 1) (r + 1) hp (by omega) hr

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R1_H2_R3
