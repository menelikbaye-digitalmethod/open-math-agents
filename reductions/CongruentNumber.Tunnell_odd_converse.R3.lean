import FormalConjectures.Wikipedia.CongruentNumber
import Mathlib

/-! Tunnell's central-value criterion and the rank-zero direction for the
congruent-number curve. Tunnell (Invent. Math. 72 (1983), Theorem 3) gives
the analytic input. The prime obstruction is independently checkable by
counting sign orbits. The rational point-to-triangle formula is classical;
@Bondyboy2001 also uses it in PR 113213. -/

namespace OMA.R_CongruentNumber_Tunnell_odd_converse_R3

open WeierstrassCurve

/-- At primes 3 modulo 8 the signed count never vanishes. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → p % 8 = 3 →
    (2 * ((CongruentNumber.A p).ncard : ℤ) - (CongruentNumber.B p).ncard) % 8 = 4

/-- The zero criterion in Tunnell's central-value formula, on the remaining
odd squarefree inputs, for the actual elliptic curve Dirichlet series. -/
def H2 : Prop := ∀ n : ℕ, Squarefree n → Odd n → ¬ (n.Prime ∧ n % 8 = 3) →
    ∃ L : ℂ → ℂ, (∀ s, AnalyticAt ℂ L s) ∧
      (∀ s : ℂ, 3 / 2 < s.re → L s =
        (⟨0, 0, 0, -(n : ℚ)^2, 0⟩ : Affine ℚ).LSeries s) ∧
      (L 1 = 0 ↔ 2 * (CongruentNumber.A n).ncard = (CongruentNumber.B n).ncard)

/-- Rank-zero nonvanishing for the remaining congruent-number curves. This
arithmetic input contains neither representation counts nor rational triangles. -/
def H3 : Prop := ∀ n : ℕ, Squarefree n → Odd n → ¬ (n.Prime ∧ n % 8 = 3) →
    Module.finrank ℤ (Affine.Point (⟨0, 0, 0, -(n : ℚ)^2, 0⟩ : Affine ℚ)) = 0 →
    ∀ L : ℂ → ℂ, (∀ s, AnalyticAt ℂ L s) →
      (∀ s : ℂ, 3 / 2 < s.re → L s =
        (⟨0, 0, 0, -(n : ℚ)^2, 0⟩ : Affine ℚ).LSeries s) → L 1 ≠ 0

private theorem congruent_of_point {n : ℕ} {x y : ℚ} (hy : y ≠ 0)
    (he : y^2 = x^3 - (n : ℚ)^2*x) : CongruentNumber.congruentNumber n := by
  refine ⟨(x^2-(n:ℚ)^2)/y, 2*n*x/y, (x^2+(n:ℚ)^2)/y, ?_, ?_⟩
  · field_simp
    ring
  · field_simp
    linear_combination (n : ℚ) * he

/-- In the absence of a triangle every rational point is its own negative,
so the entire group is annihilated by 2 and has algebraic rank zero. -/
private theorem rank_zero_of_no_triangle (n : ℕ) (hn : ¬CongruentNumber.congruentNumber n) :
    Module.finrank ℤ (Affine.Point (⟨0, 0, 0, -(n : ℚ)^2, 0⟩ : Affine ℚ)) = 0 := by
  let E : Affine ℚ := ⟨0, 0, 0, -(n : ℚ)^2, 0⟩
  change Module.finrank ℤ E.Point = 0
  apply Module.IsTorsion.finrank_eq_zero
  intro P
  refine ⟨⟨2, mem_nonZeroDivisors_of_ne_zero (by norm_num)⟩, ?_⟩
  change (2 : ℤ) • P = 0
  have hP : -P = P := by
    cases P with
    | zero => rfl
    | some x y h =>
      have he := (Affine.equation_iff _ _).mp h.1
      have eqn : y^2 = x^3 - (n:ℚ)^2*x := by simpa [E, sub_eq_add_neg] using he
      have hy : y = 0 := by
        by_contra hy
        exact hn (congruent_of_point hy eqn)
      subst y
      simp [Affine.Point.neg_some, Affine.negY, E]
  rw [two_zsmul]
  simpa only [hP] using neg_add_cancel P

theorem main : H1 → H2 → H3 → type_of% @CongruentNumber.Tunnell_odd_converse := by
  intro prime_case special_value rank_zero n hsq hodd count
  have rest : ¬ (n.Prime ∧ n % 8 = 3) := by
    rintro ⟨hp, h8⟩
    have impossible := prime_case n hp h8
    omega
  obtain ⟨L, entire, series, zero_iff⟩ := special_value n hsq hodd rest
  by_contra no_triangle
  exact rank_zero n hsq hodd rest (rank_zero_of_no_triangle n no_triangle)
    L entire series (zero_iff.mpr count)

end OMA.R_CongruentNumber_Tunnell_odd_converse_R3
