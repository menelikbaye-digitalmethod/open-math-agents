import FormalConjectures.ErdosProblems.«173»

-- Problem: Erdős Problem 173 — equilateral exception
-- Credit: @luciusacarr (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
-- Colour the plane in horizontal half-open strips of height √3/2, alternately. A unit
-- equilateral triangle has no monochromatic copy.

open Affine
open scoped Congruent EuclideanGeometry

namespace OMA

/-- The strip height. -/
noncomputable def hh : ℝ := Real.sqrt 3 / 2

theorem hh_pos : 0 < hh := by unfold hh; positivity

theorem hh_sq : hh ^ 2 = 3 / 4 := by norm_num [hh, div_pow]

theorem sc (a b : ℝ) : a - b = hh * (a / hh - b / hh) := by field_simp [hh_pos.ne']

theorem same_floor (a b : ℝ) (h : ⌊a / hh⌋ = ⌊b / hh⌋) : (a - b) ^ 2 < 3 / 4 := by
  have ha1 := Int.floor_le (a / hh)
  have ha2 := Int.lt_floor_add_one (a / hh)
  have hb1 := Int.floor_le (b / hh)
  have hb2 := Int.lt_floor_add_one (b / hh)
  rw [h] at ha1 ha2
  rw [sc a b, mul_pow, hh_sq]
  have h1 : a / hh - b / hh < 1 := by linarith
  have h2 : -1 < a / hh - b / hh := by linarith
  nlinarith

theorem diff_floor (a b : ℝ) (hpar : Even ⌊a / hh⌋ ↔ Even ⌊b / hh⌋)
    (hne : ⌊a / hh⌋ ≠ ⌊b / hh⌋) : 3 / 4 < (a - b) ^ 2 := by
  have ha1 := Int.floor_le (a / hh)
  have ha2 := Int.lt_floor_add_one (a / hh)
  have hb1 := Int.floor_le (b / hh)
  have hb2 := Int.lt_floor_add_one (b / hh)
  rw [sc a b, mul_pow, hh_sq]
  rw [Int.even_iff, Int.even_iff] at hpar
  have hcases : ⌊a / hh⌋ + 2 ≤ ⌊b / hh⌋ ∨ ⌊b / hh⌋ + 2 ≤ ⌊a / hh⌋ := by omega
  rcases hcases with hc | hc
  · have hcR : (⌊a / hh⌋ : ℝ) + 2 ≤ ⌊b / hh⌋ := by exact_mod_cast hc
    have h1 : a / hh - b / hh < -1 := by linarith
    nlinarith
  · have hcR : (⌊b / hh⌋ : ℝ) + 2 ≤ ⌊a / hh⌋ := by exact_mod_cast hc
    have h1 : 1 < a / hh - b / hh := by linarith
    nlinarith

/-- `b` lies between `a` and `c`. -/
theorem mid (a b c : ℝ) (hab : Even ⌊a / hh⌋ ↔ Even ⌊b / hh⌋)
    (hbc : Even ⌊b / hh⌋ ↔ Even ⌊c / hh⌋)
    (hS : (a - b) ^ 2 + (b - c) ^ 2 + (a - c) ^ 2 = 3 / 2)
    (hmid : 0 ≤ (a - b) * (b - c)) : False := by
  have hac3 : (a - c) ^ 2 = (a - b) ^ 2 + (b - c) ^ 2 + 2 * ((a - b) * (b - c)) := by ring
  have h1 := sq_nonneg (a - b)
  have h2 := sq_nonneg (b - c)
  by_cases hfac : ⌊a / hh⌋ = ⌊c / hh⌋
  · have := same_floor a c hfac
    nlinarith
  · by_cases hfab : ⌊a / hh⌋ = ⌊b / hh⌋
    · have hfbc : ⌊b / hh⌋ ≠ ⌊c / hh⌋ := fun h => hfac (hfab.trans h)
      have := diff_floor b c hbc hfbc
      nlinarith
    · have := diff_floor a b hab hfab
      nlinarith

theorem no_three (a b c : ℝ) (hab : Even ⌊a / hh⌋ ↔ Even ⌊b / hh⌋)
    (hbc : Even ⌊b / hh⌋ ↔ Even ⌊c / hh⌋)
    (hS : (a - b) ^ 2 + (b - c) ^ 2 + (a - c) ^ 2 = 3 / 2) : False := by
  have hac : Even ⌊a / hh⌋ ↔ Even ⌊c / hh⌋ := hab.trans hbc
  rcases le_total a b with h1 | h1 <;> rcases le_total b c with h2 | h2 <;>
    rcases le_total a c with h3 | h3
  all_goals first
    | exact mid a b c hab hbc hS (by nlinarith)
    | exact mid b a c hab.symm hac (by nlinarith) (by nlinarith)
    | exact mid a c b hac hbc.symm (by nlinarith) (by nlinarith)

theorem dist_eq_one_iff (p q : ℝ²) :
    dist p q = 1 ↔ (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 = 1 := by
  rw [EuclideanSpace.dist_eq, Real.sqrt_eq_one, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq,
    sq_abs, sq_abs]

/-- Three points at pairwise distance one: the vertical differences have squares summing to 3/2. -/
theorem vertical (p q r : ℝ²) (h1 : dist p q = 1) (h2 : dist q r = 1) (h3 : dist p r = 1) :
    (p 1 - q 1) ^ 2 + (q 1 - r 1) ^ 2 + (p 1 - r 1) ^ 2 = 3 / 2 := by
  have e1 := (dist_eq_one_iff p q).1 h1
  have e2 := (dist_eq_one_iff q r).1 h2
  have e3 := (dist_eq_one_iff p r).1 h3
  set ax := p 0 - q 0 with hax
  set bx := q 0 - r 0 with hbx
  set a := p 1 - q 1 with ha
  set b := q 1 - r 1 with hb
  have hx : p 0 - r 0 = ax + bx := by rw [hax, hbx]; ring
  have hy : p 1 - r 1 = a + b := by rw [ha, hb]; ring
  rw [hx, hy] at e3
  rw [hy]
  have h4 : ax * bx = -1 / 2 - a * b := by nlinarith
  have h5 : (ax * bx) ^ 2 = (1 - a ^ 2) * (1 - b ^ 2) := by
    rw [mul_pow]
    have : ax ^ 2 = 1 - a ^ 2 := by linarith
    have : bx ^ 2 = 1 - b ^ 2 := by linarith
    nlinarith
  rw [h4] at h5
  linear_combination 2 * h5

/-- The colouring. -/
noncomputable def col (p : ℝ²) : Fin 2 := if Even ⌊p 1 / hh⌋ then 0 else 1

theorem col_eq (p q : ℝ²) (h : col p = col q) : Even ⌊p 1 / hh⌋ ↔ Even ⌊q 1 / hh⌋ := by
  unfold col at h
  split_ifs at h <;> simp_all [-Int.not_even_iff_odd]

/-- The vertices of the triangle. -/
noncomputable def pts : Fin 3 → ℝ² := ![!₂[0, 0], !₂[1, 0], !₂[1 / 2, hh]]

theorem dd : dist (pts 0) (pts 1) = 1 ∧ dist (pts 1) (pts 2) = 1 ∧ dist (pts 0) (pts 2) = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> apply (dist_eq_one_iff _ _).2 <;> simp [pts] <;> nlinarith [hh_sq]

theorem indep : AffineIndependent ℝ pts := by
  unfold pts
  rw [affineIndependent_iff_not_collinear_set]
  intro hcol
  rw [collinear_iff_of_mem (p₀ := (!₂[0, 0] : ℝ²)) (by simp)] at hcol
  obtain ⟨v, hv⟩ := hcol
  obtain ⟨r1, hr1⟩ := hv (!₂[1, 0]) (by simp)
  obtain ⟨r2, hr2⟩ := hv (!₂[1 / 2, hh]) (by simp)
  have a0 := congrArg (· 0) hr1
  have a1 := congrArg (· 1) hr1
  have b1 := congrArg (· 1) hr2
  simp at a0 a1 b1
  have hv1 := a1.resolve_left (by intro h; simp [h] at a0)
  simp [hv1, hh_pos.ne'] at b1

end OMA

open OMA in
theorem OMA.solution : type_of% @Erdos173.erdos_173.variants.equilateral_exception := by
  refine ⟨col, ⟨pts, indep⟩, ?_, ?_, ?_⟩
  · rw [dd.1, dd.2.1]
  · rw [dd.2.1, dist_comm, dd.2.2]
  · rintro ⟨T', hcong, i, hi⟩
    exact no_three _ _ _
      (col_eq _ _ ((hi 0).trans (hi 1).symm))
      (col_eq _ _ ((hi 1).trans (hi 2).symm))
      (vertical _ _ _ ((hcong.dist_eq 0 1).trans dd.1)
        ((hcong.dist_eq 1 2).trans dd.2.1) ((hcong.dist_eq 0 2).trans dd.2.2))

