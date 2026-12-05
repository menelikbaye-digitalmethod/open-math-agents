import OMAReductions.R_arxiv_2608_27058_R1

-- Reduction arxiv-2608.27058.R1.H3.R1 of step arxiv-2608.27058.R1.H3
-- Credit: @LiJiaHua1024

/-!
Splits the exclusion of `(p^3 | E_n, p^2 | E_{n+1}, p | E_{n+2})` in the mod-p^3 period
window into two independent consecutive `p^2`-divisibility exclusions separated by parity:
1. Secant-to-tangent: no even index `2k >= 2` in the window has `p^2 | E_{2k}` and `p^2 | E_{2k+1}`.
2. Tangent-to-secant: no odd index `2k + 1` in the window has `p^2 | E_{2k+1}` and `p^2 | E_{2k+2}`.
-/

namespace OMA.R_arxiv_2608_27058_R1_H3_R1

open OMA.S_arxiv_2608_27058 OMA.R_arxiv_2608_27058_R1

/-- Secant-to-tangent separation: for every odd prime `p` and positive even index `2k`
in the first mod-`p^3` period window, `p^2` does not divide both `zigzag (2k)` and
`zigzag (2k + 1)`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 →
    ∀ k : ℕ, 1 ≤ k → 2 * k < 3 + p ^ 2 * Nat.lcm (p - 1) 4 →
      ¬ (p ^ 2 ∣ zigzag (2 * k) ∧ p ^ 2 ∣ zigzag (2 * k + 1))

/-- Tangent-to-secant separation: for every odd prime `p` and odd index `2k + 1`
in the first mod-`p^3` period window, `p^2` does not divide both `zigzag (2k + 1)` and
`zigzag (2k + 2)`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 →
    ∀ k : ℕ, 2 * k + 1 < 3 + p ^ 2 * Nat.lcm (p - 1) 4 →
      ¬ (p ^ 2 ∣ zigzag (2 * k + 1) ∧ p ^ 2 ∣ zigzag (2 * k + 2))

theorem main : H1 → H2 → OMA.R_arxiv_2608_27058_R1.H3 := by
  intro hSecTan hTanSec p hp hp2
  dsimp only
  intro a ha1 _ _ _ _ j hj hbad
  have hp2dvd : p ^ 2 ∣ p ^ 3 := pow_dvd_pow p (by decide)
  have h0 : p ^ 2 ∣ zigzag (a + j * Nat.lcm (p - 1) 4) := hp2dvd.trans hbad.1
  have h1 : p ^ 2 ∣ zigzag (a + j * Nat.lcm (p - 1) 4 + 1) := hbad.2.1
  rcases Nat.even_or_odd (a + j * Nat.lcm (p - 1) 4) with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hk2 : a + j * Nat.lcm (p - 1) 4 = 2 * k := by omega
    have hkpos : 1 ≤ k := by omega
    rw [hk2] at hj h0 h1
    exact hSecTan p hp hp2 k hkpos hj ⟨h0, h1⟩
  · rw [hk] at hj h0 h1
    rw [show 2 * k + 1 + 1 = 2 * k + 2 by omega] at h1
    exact hTanSec p hp hp2 k hj ⟨h0, h1⟩

end OMA.R_arxiv_2608_27058_R1_H3_R1
