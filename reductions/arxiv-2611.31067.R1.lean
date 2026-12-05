import OMAStatements.S_arxiv_2611_31067
import Mathlib

/-!
# Reduction of arxiv-2611.31067: L = 2 base case and odd/even split for L ≥ 5

Proves `OMA.S_arxiv_2611_31067.main` unconditionally for `L = 2` using the primitive
cube root of unity `ω = -1/2 + (Real.sqrt 3 / 2) * I`, proves `L % 3 = 2` implies
`L = 2 ∨ 5 ≤ L`, and splits `5 ≤ L` into `Odd L` (`H1`) and `Even L` (`H2`).
-/

namespace OMA.R_arxiv_2611_31067_R1

open OMA.S_arxiv_2611_31067

private noncomputable def ω : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩

private lemma ω_cube : ω ^ 3 = 1 := by
  apply Complex.ext
  · simp only [ω, pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im, Complex.one_re]
    ring_nf
    rw [Real.sq_sqrt (by norm_num)]
    ring
  · simp only [ω, pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im, Complex.one_im]
    ring_nf
    rw [show Real.sqrt 3 ^ 3 = Real.sqrt 3 ^ 2 * Real.sqrt 3 by ring, Real.sq_sqrt (by norm_num)]
    ring

private lemma ω_add_star : ω + star ω = -1 := by
  apply Complex.ext <;> simp [ω]

private lemma L2_case :
    ∃ A B : ZMod 2 → ℂ,
      (∀ i, (A i)^3 = 1 ∧ (B i)^3 = 1) ∧
      ∀ s : ZMod 2, s ≠ 0 →
        periodicAutocorrelation A s + periodicAutocorrelation B s = -2 := by
  let A : ZMod 2 → ℂ := fun i => if i = 0 then 1 else ω
  refine ⟨A, A, ?_, ?_⟩
  · intro i
    have hi : i = 0 ∨ i = 1 := by revert i; decide
    rcases hi with rfl | rfl
    · simp [A]
    · simp [A, ω_cube]
  · intro s hs
    have hs1 : s = 1 := by revert s hs; decide
    subst hs1
    have hR : periodicAutocorrelation A 1 = -1 := by
      unfold periodicAutocorrelation
      erw [Fin.sum_univ_two]
      have h01 : (0 : ZMod 2) + 1 = 1 := by decide
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      have h1ne0 : (1 : ZMod 2) ≠ 0 := by decide
      change A 0 * star (A ((0 : ZMod 2) + 1)) + A 1 * star (A ((1 : ZMod 2) + 1)) = -1
      rw [h01, h11]
      simp only [A, if_pos rfl, if_neg h1ne0, one_mul, star_one, mul_one, add_comm]
      exact ω_add_star
    rw [hR]
    norm_num

def H1 : Prop :=
  ∀ (L : ℕ) [NeZero L], 5 ≤ L → L % 3 = 2 → Odd L →
    ∃ A B : ZMod L → ℂ,
      (∀ i, (A i)^3 = 1 ∧ (B i)^3 = 1) ∧
      ∀ s : ZMod L, s ≠ 0 →
        periodicAutocorrelation A s + periodicAutocorrelation B s = -2

def H2 : Prop :=
  ∀ (L : ℕ) [NeZero L], 5 ≤ L → L % 3 = 2 → Even L →
    ∃ A B : ZMod L → ℂ,
      (∀ i, (A i)^3 = 1 ∧ (B i)^3 = 1) ∧
      ∀ s : ZMod L, s ≠ 0 →
        periodicAutocorrelation A s + periodicAutocorrelation B s = -2

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2611_31067.main := by
  intro h1 h2 L _ hL2 hLmod
  by_cases hL5 : L < 5
  · have hEq : L = 2 := by omega
    subst hEq
    exact L2_case
  · have hge5 : 5 ≤ L := by omega
    rcases Nat.even_or_odd L with hev | hod
    · exact h2 L hge5 hLmod hev
    · exact h1 L hge5 hLmod hod

end OMA.R_arxiv_2611_31067_R1
