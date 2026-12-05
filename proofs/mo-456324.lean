import OMAStatements.S_mo_456324

-- Refutation of mo-456324 with the supplied Malfatti configuration.
-- Credit: @jsk1004ha

namespace OMA.S_mo_456324

open BigOperators

/-! ### Helper constants and lemmas for √3 -/

private noncomputable def s3 : ℝ := Real.sqrt 3

private lemma s3_sq : s3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

private lemma s3_pos : 0 < s3 := Real.sqrt_pos.mpr (by norm_num)

/-! ### Counterexample triangle: equilateral triangle of side length 2 -/

private noncomputable def vEq : Fin 3 → P
  | 0 => (0, s3)
  | 1 => (-1, 0)
  | 2 => (1, 0)

private noncomputable def NEq : Fin 3 → P
  | 0 => (0, 1)
  | 1 => (-s3 / 2, -1 / 2)
  | 2 => (s3 / 2, -1 / 2)

private noncomputable def hEq : Fin 3 → ℝ
  | 0 => 0
  | 1 => s3 / 2
  | 2 => s3 / 2

private lemma triangle_eq : triangle vEq NEq hEq := by
  intro i
  refine ⟨?_, ?_, ?_⟩
  · fin_cases i <;> simp [NEq, dot] <;> nlinarith [s3_sq]
  · fin_cases i <;> simp [vEq, NEq, hEq, dot] <;> nlinarith [s3_pos]
  · intro j hji
    fin_cases i <;> fin_cases j <;> simp_all [vEq, NEq, hEq, dot] <;> ring

/-! ### Greedy 3-disk packing in the equilateral triangle -/

private noncomputable def pG : Fin 3 → P
  | 0 => (0, s3 / 3)
  | 1 => (0, 7 * s3 / 9)
  | 2 => (2 / 3, s3 / 9)

private noncomputable def rG : Fin 3 → ℝ
  | 0 => s3 / 3
  | 1 => s3 / 9
  | 2 => s3 / 9

private lemma packing_greedy : packing NEq hEq pG rG := by
  intro i
  refine ⟨?_, ?_, ?_⟩
  · fin_cases i <;> simp [rG] <;> nlinarith [s3_pos]
  · intro k
    fin_cases i <;> fin_cases k <;> simp [pG, rG, NEq, hEq, dot] <;>
      nlinarith [s3_sq, s3_pos]
  · intro j hji
    fin_cases i <;> fin_cases j <;> norm_num at hji <;>
      simp [pG, rG, dsq] <;> nlinarith [s3_sq, s3_pos]

/-- Any disk contained in `vEq` has radius at most `√3 / 3`. -/
private lemma radius_le_incircle {z : P} {s : ℝ}
    (hs : ∀ k, s ≤ dot (NEq k) z + hEq k) : s ≤ s3 / 3 := by
  have h0 := hs 0
  have h1 := hs 1
  have h2 := hs 2
  simp [NEq, hEq, dot] at h0 h1 h2
  linarith

/-- Any disk in `vEq` disjoint from the interior of the incircle `D(pG 0, √3 / 3)`
    has radius at most `√3 / 9`. -/
private lemma radius_le_corner {z : P} {s : ℝ}
    (hs_pos : 0 < s)
    (hs : ∀ k, s ≤ dot (NEq k) z + hEq k)
    (hdisj : (s3 / 3 + s) ^ 2 ≤ dsq (pG 0) z) : s ≤ s3 / 9 := by
  have h0 := hs 0
  have h1 := hs 1
  have h2 := hs 2
  simp [NEq, hEq, dot] at h0 h1 h2
  have hle : s ≤ s3 / 3 := by linarith
  have hsq := hdisj
  simp [dsq, pG] at hsq
  set vx : ℝ := z.1
  set vy : ℝ := z.2 - s3 / 3
  set M : ℝ := s3 / 3 - s
  set a1 : ℝ := -vy
  set a2 : ℝ := (s3 / 2) * vx + (1 / 2) * vy
  set a3 : ℝ := -(s3 / 2) * vx + (1 / 2) * vy
  have hm1 : 0 ≤ M - a1 := by dsimp [M, a1, vy]; linarith
  have hm2 : 0 ≤ M - a2 := by dsimp [M, a2, vx, vy]; linarith
  have hm3 : 0 ≤ M - a3 := by dsimp [M, a3, vx, vy]; linarith
  have hprod : 0 ≤ (M - a1) * (M - a2) + (M - a2) * (M - a3) + (M - a3) * (M - a1) := by
    nlinarith
  have hident :
      (M - a1) * (M - a2) + (M - a2) * (M - a3) + (M - a3) * (M - a1)
      = 3 * M ^ 2 - (3 / 4) * (vx ^ 2 + vy ^ 2) := by
    dsimp [a1, a2, a3]
    nlinarith [s3_sq]
  have hdist_eq : vx ^ 2 + vy ^ 2 = (z.1 - 0) ^ 2 + (z.2 - s3 / 3) ^ 2 := by
    dsimp [vx, vy]; ring
  have hM : (s3 / 3 + s) ^ 2 ≤ 4 * M ^ 2 := by
    nlinarith [hprod, hident, hdist_eq, hsq]
  -- 4*(s3/3 - s)^2 - (s3/3 + s)^2 = (s3/3 - 3*s)*(s3 - s) ≥ 0 and s3 - s > 0
  have hfac : 0 ≤ (s3 / 3 - 3 * s) * (s3 - s) := by
    dsimp [M] at hM
    nlinarith
  nlinarith [s3_pos, hle, hfac]

/-- `(pG, rG)` satisfies the greedy maximality condition at every step `i : Fin 3`. -/
private lemma greedy_maximal :
    ∀ i z s, fits NEq hEq pG rG i z s → s ≤ rG i := by
  intro i z s ⟨hs_pos, hs_tri, hs_prev⟩
  fin_cases i
  · simpa [rG] using radius_le_incircle hs_tri
  · have h0 : (rG 0 + s) ^ 2 ≤ dsq (pG 0) z := hs_prev 0 (by decide)
    simpa [rG] using radius_le_corner hs_pos hs_tri (by simpa [rG] using h0)
  · have h0 : (rG 0 + s) ^ 2 ≤ dsq (pG 0) z := hs_prev 0 (by decide)
    simpa [rG] using radius_le_corner hs_pos hs_tri (by simpa [rG] using h0)

/-! ### Malfatti 3-disk packing beating the greedy perimeter sum -/

private noncomputable def t0 : ℝ := (s3 - 1) / 2

private lemma t0_pos : 0 < t0 := by
  unfold t0
  nlinarith [s3_sq, s3_pos]

private noncomputable def qM : Fin 3 → P
  | 0 => (-t0, t0)
  | 1 => (t0, t0)
  | 2 => (0, 1)

private noncomputable def tM : Fin 3 → ℝ := fun _ => t0

private lemma packing_malfatti : packing NEq hEq qM tM := by
  intro i
  refine ⟨?_, ?_, ?_⟩
  · exact t0_pos
  · intro k
    fin_cases i <;> fin_cases k <;> simp [qM, tM, t0, NEq, hEq, dot] <;>
      nlinarith [s3_sq, s3_pos]
  · intro j hji
    fin_cases i <;> fin_cases j <;> norm_num at hji <;>
      simp [qM, tM, dsq, t0] <;> nlinarith [s3_sq, s3_pos]

/-! ### Main refutation theorem -/

theorem not_main : ¬ (type_of% @main) := by
  intro hmain
  have hineq := hmain vEq NEq hEq triangle_eq 3 pG rG packing_greedy greedy_maximal
    qM tM packing_malfatti
  rw [Fin.sum_univ_three, Fin.sum_univ_three] at hineq
  simp only [tM, rG, t0] at hineq
  -- hineq reduces to 2*π*(3*(s3 - 1)/2) ≤ 2*π*(5*s3/9), i.e. 17*s3 ≤ 27,
  -- contradicting (17*s3)^2 = 867 > 729 = 27^2.
  have hpi : 0 < Real.pi := Real.pi_pos
  have hrad : 3 * ((s3 - 1) / 2) ≤ s3 / 3 + s3 / 9 + s3 / 9 := by
    nlinarith [hineq, hpi]
  nlinarith [hrad, s3_sq, s3_pos]


end OMA.S_mo_456324

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_456324.main) := OMA.S_mo_456324.not_main
