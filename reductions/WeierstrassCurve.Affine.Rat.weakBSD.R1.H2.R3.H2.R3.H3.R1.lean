import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R3

/-!
The cubic-field descent and the rational two-isogeny descent apply to
different factorization types of the two-division cubic. In the absence of
full rational two-torsion, the cubic is either irreducible or has one root
and an irreducible shifted quadratic factor. The second hypothesis uses
that root and the nonsquare discriminant as explicit descent data.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R3_H3_R1

open WeierstrassCurve WeierstrassCurve.Affine Polynomial

/-- Bounded exponent in the irreducible cubic case. -/
def H1 : Prop := ∀ (E : Affine ℚ) [E.IsElliptic],
    Irreducible (X^3 + C (E.b₂/4)*X^2 + C (E.b₄/2)*X + C (E.b₆/4) : ℚ[X]) →
    ∃ e : ℕ, ∀ (x : E.tateShafarevich) (n : ℕ), (2^n:ℕ) • x = 0 → (2^e:ℕ) • x = 0

/-- Bounded exponent in the rational two-isogeny case. Translate the root r
 to zero; the remaining factor is X² + A·X + B with nonsquare discriminant. -/
def H2 : Prop := ∀ (E : Affine ℚ) [E.IsElliptic] (r : ℚ),
    r^3 + (E.b₂/4)*r^2 + (E.b₄/2)*r + E.b₆/4 = 0 →
    let A := 3*r + E.b₂/4
    let B := 3*r^2 + (E.b₂/2)*r + E.b₄/2
    B ≠ 0 → ¬ IsSquare (A^2 - 4*B) →
    ∃ e : ℕ, ∀ (x : E.tateShafarevich) (n : ℕ), (2^n:ℕ) • x = 0 → (2^e:ℕ) • x = 0

private lemma point_at_root (E : Affine ℚ) [E.IsElliptic] (r : ℚ)
    (hr : r^3 + (E.b₂/4)*r^2 + (E.b₄/2)*r + E.b₆/4 = 0) :
    ∃ h : E.Nonsingular r (-(E.a₁*r+E.a₃)/2),
      (2:ℕ) • Point.some r (-(E.a₁*r+E.a₃)/2) h = 0 := by
  have he : E.Equation r (-(E.a₁*r+E.a₃)/2) := by
    rw [equation_iff']
    simp only [b₂, b₄, b₆] at hr
    linear_combination -hr
  refine ⟨equation_iff_nonsingular.mp he, ?_⟩
  rw [two_nsmul]
  apply Point.add_of_Y_eq rfl
  unfold negY
  ring

private lemma constant_ne_zero (E : Affine ℚ) [E.IsElliptic] {r : ℚ}
    (hr : r^3 + (E.b₂/4)*r^2 + (E.b₄/2)*r + E.b₆/4 = 0) :
    3*r^2 + (E.b₂/2)*r + E.b₄/2 ≠ 0 := by
  intro H
  obtain ⟨h, _⟩ := point_at_root E r hr
  obtain ⟨_, hn | hn⟩ := (nonsingular_iff' r _).mp h
  · apply hn
    simp only [b₂, b₄] at H
    linear_combination -H
  · apply hn
    ring

private lemma irreducible_of_no_root (E : Affine ℚ)
    (hn : ∀ r : ℚ, r^3 + (E.b₂/4)*r^2 + (E.b₄/2)*r + E.b₆/4 ≠ 0) :
    Irreducible (X^3 + C (E.b₂/4)*X^2 + C (E.b₄/2)*X + C (E.b₆/4) : ℚ[X]) := by
  have hdeg : (X^3 + C (E.b₂/4)*X^2 + C (E.b₄/2)*X + C (E.b₆/4) : ℚ[X]).natDegree = 3 := by
    compute_degree <;> norm_num
  apply irreducible_of_degree_le_three_of_not_isRoot (by rw [hdeg]; decide)
  intro r
  simpa only [IsRoot, eval_add, eval_mul, eval_C, eval_X, eval_pow] using hn r

set_option maxHeartbeats 600000 in
theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R3.H3 := by
  intro one two E _ atMostOne
  by_cases hr : ∃ r : ℚ, r^3 + (E.b₂/4)*r^2 + (E.b₄/2)*r + E.b₆/4 = 0
  · obtain ⟨r, h⟩ := hr
    have hb := constant_ne_zero E h
    refine two E r h hb ?_
    let A := 3*r + E.b₂/4
    let B := 3*r^2 + (E.b₂/2)*r + E.b₄/2
    change ¬ IsSquare (A^2 - 4*B)
    rintro ⟨q, hq⟩
    let u := (-A + q)/2
    have hqu : u^2 + A*u + B = 0 := by
      dsimp only [u]
      linear_combination -(1/4:ℚ)*hq
    have hu : u ≠ 0 := by
      intro h0
      rw [h0] at hqu
      have : B = 0 := by simpa only [zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero, zero_add] using hqu
      exact hb this
    have h' : (r+u)^3 + (E.b₂/4)*(r+u)^2 + (E.b₄/2)*(r+u) + E.b₆/4 = 0 := by
      dsimp only [A,B] at hqu
      linear_combination h + u*hqu
    obtain ⟨p, hp⟩ := point_at_root E r h
    obtain ⟨p', hp'⟩ := point_at_root E (r+u) h'
    refine atMostOne ⟨.some _ _ p, .some _ _ p', Point.some_ne_zero _, Point.some_ne_zero _, ?_, hp, hp'⟩
    intro he
    have hx := (Point.some.inj he).1
    exact hu (by linarith)
  · exact one E (irreducible_of_no_root E (fun r h ↦ hr ⟨r,h⟩))

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R3_H3_R1
