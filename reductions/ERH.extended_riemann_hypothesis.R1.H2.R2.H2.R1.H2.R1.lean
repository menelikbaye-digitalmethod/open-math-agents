import OMAReductions.R_ERH_extended_riemann_hypothesis_R1_H2_R2_H2_R1

-- Credit: @Oceanswave

/-!
# Möbius-collar disk inclusion for `ERH.extended_riemann_hypothesis.R1.H2.R2.H2.R1.H2`

Under the Cayley transform `T(w) = (2 + w) / (1 - w)`, the collar region `Re(T(v)) ≥ 1 - 1 / q`
(equivalently `q * (D^2 + D * j - 2 * (j^2 + k^2)) + (D - j)^2 + k^2 ≥ 0` on the integer mesh
`v = (j / D, k / D)`) contains the entire closed disk `‖v‖ ≤ (q + 1) / (2 * q - 1)` for every
`q ≥ 2`.

This reduction splits `R1.H2.R2.H2.R1.H2` into:
* `H1`: the exact closed-disk inclusion `‖v‖ ≤ (q + 1) / (2 * q - 1) → 0 ≤ S(q, D, j, k)`.
* `H2`: the truncated Taylor-polynomial lower bound narrowed to the nonempty outer-annulus regime
  `3 ≤ q`, `2 ≤ m`, `q + 1 < m * (q - 2)` and strictly outer mesh points
  `(q + 1) / (2 * q - 1) < ‖v‖ ≤ m / (m + 1)`.
-/

namespace OMA.R_ERH_extended_riemann_hypothesis_R1_H2_R2_H2_R1_H2_R1
open Complex NumberField

/-- For `q ≥ 2` and `D > 0`, the collar `Re(T(v)) ≥ 1 - 1 / q` contains the closed disk
`‖v‖ ≤ (q + 1) / (2 * q - 1)` on every mesh point `v = (j / D, k / D)`. -/
def H1 : Prop :=
  ∀ (q D : ℕ) (j k : ℤ), 2 ≤ q → 0 < D →
    let v : ℂ := ⟨(j : ℝ) / D, (k : ℝ) / D⟩
    ‖v‖ ≤ ((q : ℝ) + 1) / (2 * (q : ℝ) - 1) →
    0 ≤ (q : ℤ) * ((D : ℤ) ^ 2 + (D : ℤ) * j - 2 * (j ^ 2 + k ^ 2)) + ((D : ℤ) - j) ^ 2 + k ^ 2

/-- Truncated Taylor-polynomial lower bound restricted to the genuine outer-annulus parameter
range `3 ≤ q`, `2 ≤ m`, `q + 1 < m * (q - 2)` and mesh points `(q + 1) / (2 * q - 1) < ‖v‖`. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    let T := fun w : ℂ => (2 + w) / (1 - w)
    let d := Module.finrank ℚ K + 5
    let F := fun w : ℂ => (1 - w) ^ d * ((T w - 1) * dedekindZeta K (T w))
    let a := fun j : ℕ => iteratedDeriv j F 0 / j.factorial
    ∀ m q : ℕ, 3 ≤ q → 2 ≤ m → q + 1 < m * (q - 2) → ∀ L : ℕ, ∃ n ≥ L,
      let l := (n + 1) ^ 2 + 2
      let D := l * (n + 1)
      let B := ∑ i ∈ Finset.range l, ‖a i‖ * (i : ℝ)
      ∀ j ∈ Finset.Icc (-(D : ℤ)) D, ∀ k ∈ Finset.Icc (0 : ℤ) D,
        let v : ℂ := ⟨(j : ℝ) / D, (k : ℝ) / D⟩
        (q : ℤ) * ((D : ℤ) ^ 2 + (D : ℤ) * j - 2 * (j ^ 2 + k ^ 2)) + ((D : ℤ) - j) ^ 2 + k ^ 2 < 0 →
          ((q : ℝ) + 1) / (2 * (q : ℝ) - 1) < ‖v‖ →
          ‖v‖ ≤ (m : ℝ) / (m + 1) →
          1 / ((n : ℝ) + 1) + 2 * B / (D : ℝ) < ‖∑ i ∈ Finset.range l, a i * v ^ i‖

theorem main : H1 → H2 → OMA.R_ERH_extended_riemann_hypothesis_R1_H2_R2_H2_R1.H2 := by
  intro hdisk houter K _ _ T d F a m q hq L
  by_cases hsmall : m * (q - 2) ≤ q + 1
  · refine ⟨L, le_rfl, ?_⟩
    dsimp only
    intro j _ k _ hneg hrad
    let l := (L + 1) ^ 2 + 2
    let D := l * (L + 1)
    have hD : 0 < D := by dsimp [D, l]; positivity
    have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hden1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hden2 : (0 : ℝ) < 2 * (q : ℝ) - 1 := by linarith
    have hqr : (q : ℝ) = ((q - 2 : ℕ) : ℝ) + 2 := by
      have : q = (q - 2) + 2 := by omega
      exact_mod_cast this
    have hsmallR : (m : ℝ) * ((q - 2 : ℕ) : ℝ) ≤ (q : ℝ) + 1 := by exact_mod_cast hsmall
    have hdiff : (m : ℝ) * (2 * (q : ℝ) - 1) - ((q : ℝ) + 1) * ((m : ℝ) + 1) =
        (m : ℝ) * ((q - 2 : ℕ) : ℝ) - ((q : ℝ) + 1) := by
      rw [hqr]
      ring
    have hrad_le : (m : ℝ) / ((m : ℝ) + 1) ≤ ((q : ℝ) + 1) / (2 * (q : ℝ) - 1) := by
      rw [div_le_div_iff₀ hden1 hden2]
      linarith
    have hnonneg := hdisk q D j k hq hD (hrad.trans hrad_le)
    exact (not_lt_of_ge hnonneg hneg).elim
  · have hgt : q + 1 < m * (q - 2) := Nat.lt_of_not_ge hsmall
    have hq3 : 3 ≤ q := by
      by_contra hlt
      have hq2 : q = 2 := by omega
      rw [hq2] at hgt
      simp at hgt
    have hm2 : 2 ≤ m := by
      by_contra hlt
      have hm1 : m ≤ 1 := by omega
      have hle : m * (q - 2) ≤ 1 * (q - 2) := Nat.mul_le_mul_right (q - 2) hm1
      omega
    obtain ⟨n, hn, hout⟩ := houter K m q hq3 hm2 hgt L
    refine ⟨n, hn, ?_⟩
    dsimp only
    intro j hj k hk hneg hrad
    let l := (n + 1) ^ 2 + 2
    let D := l * (n + 1)
    have hD : 0 < D := by dsimp [D, l]; positivity
    have hgt_rad : ((q : ℝ) + 1) / (2 * (q : ℝ) - 1) < ‖(⟨(j : ℝ) / D, (k : ℝ) / D⟩ : ℂ)‖ := by
      by_contra hle
      exact not_lt_of_ge (hdisk q D j k hq hD (le_of_not_gt hle)) hneg
    exact hout j hj k hk hneg hgt_rad hrad

end OMA.R_ERH_extended_riemann_hypothesis_R1_H2_R2_H2_R1_H2_R1
