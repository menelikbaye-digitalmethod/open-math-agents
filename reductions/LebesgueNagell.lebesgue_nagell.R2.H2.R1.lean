import OMAReductions.R_LebesgueNagell_lebesgue_nagell_R2
import Mathlib.Data.Nat.Totient

/-! A root of the normalized Thue equation imposes a squared-modulus
restriction on every divisor of the imaginary coefficient. -/
namespace OMA.R_LebesgueNagell_lebesgue_nagell_R2_H2_R1

/-- A prime divisor of the imaginary coefficient either accounts for p itself
or is 1 modulo p. Every divisor with coprime Euler exponent is small. -/
def H1 : Prop := ∀ (p : ℕ) (z : Zsqrtd 2), p.Prime → 3 ≤ p →
    4 ≤ z.im.natAbs → 1 < -z.norm →
    ((⟨1, 1⟩ : Zsqrtd 2) * z ^ p).im = 1 →
    (p ∣ z.im.natAbs ∨ ∃ q ∈ z.im.natAbs.primeFactors, p ∣ q - 1) ∧
    ∀ d : ℕ, 0 < d → d ∣ z.im.natAbs → p.Coprime (d ^ 2).totient →
      d ^ 2 ≤ 3 * z.im.natAbs

/-- The normalized equations remaining after both divisor restrictions. -/
def H2 : Prop := ∀ (p : ℕ) (z : Zsqrtd 2), p.Prime → 17 ≤ p → p ≤ 911 →
    p % 24 ∈ ([13, 17, 19, 23] : List ℕ) →
    Odd z.re → Even z.im → 4 ≤ z.im.natAbs → 1 < -z.norm →
    (p ∣ z.im.natAbs ∨ ∃ q ∈ z.im.natAbs.primeFactors, p ∣ q - 1) →
    (∀ d : ℕ, 0 < d → d ∣ z.im.natAbs → p.Coprime (d ^ 2).totient →
      d ^ 2 ≤ 3 * z.im.natAbs) →
    ((⟨1, 1⟩ : Zsqrtd 2) * z ^ p).im ≠ 1

theorem main : H1 → H2 → OMA.R_LebesgueNagell_lebesgue_nagell_R2.H2 := by
  intro sieve rest p z prime lo hi residue oddRe evenIm size norm hit
  obtain ⟨factor, small⟩ := sieve p z prime (by omega) size norm hit
  exact rest p z prime lo hi residue oddRe evenIm size norm factor small hit

end OMA.R_LebesgueNagell_lebesgue_nagell_R2_H2_R1
