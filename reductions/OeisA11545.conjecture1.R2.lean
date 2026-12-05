import FormalConjectures.OEIS.«11545»
import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.NumberTheory.DiophantineApproximation.Basic

-- Credit: @perturbedmuffin

/-!
A square prefix forces a lower continued-fraction convergent to one of two
square roots. Its reduced denominator divides the decimal scale, and the
classical lower error bound forces its successor denominator to be large.
-/

namespace OMA.R_OeisA11545_conjecture1_R2

open Real

private noncomputable def root (r : ℕ) : ℝ := √(π * (10 : ℝ) ^ r)

private def threshold (r : ℕ) : ℕ := if r = 0 then 3 else 10

private theorem root_irrational (r : ℕ) : Irrational (root r) := by
  rintro ⟨q, hq⟩
  apply irrational_pi
  refine ⟨q ^ 2 / (10 : ℚ) ^ r, ?_⟩
  push_cast
  apply (div_eq_iff (by positivity)).mpr
  rw [hq, root, Real.sq_sqrt (by positivity)]

private theorem square_approximation {r : ℕ} (hr : r = 0 ∨ r = 1) (m : ℕ)
    (hsquare : IsSquare (OeisA11545.a (2 * m + r))) :
    ∃ j : ℕ, let q := (root r).convergent j
      q.den ∣ 10 ^ m ∧ (q : ℝ) < root r ∧
        (root r - q) * (threshold r : ℝ) * ((10 : ℝ) ^ m) ^ 2 < 1 := by
  obtain ⟨k, hk⟩ := hsquare
  let B : ℕ := 10 ^ m
  let α := root r
  let η := π * (10 : ℝ) ^ r
  let q : ℚ := Rat.divInt (k : ℤ) (B : ℤ)
  have hB : 0 < B := by positivity
  have hBp : (0 : ℝ) < B := by exact_mod_cast hB
  have hB1 : (1 : ℝ) ≤ (B : ℝ) ^ 2 := by
    have h : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
    nlinarith
  have hsq : α ^ 2 = η := Real.sq_sqrt (by positivity)
  have hα : 0 ≤ α := Real.sqrt_nonneg _
  have hprefix : π * (10 : ℝ) ^ (2 * m + r) = η * (B : ℝ) ^ 2 := by
    dsimp [η, B]
    push_cast
    rw [pow_add, ← pow_mul, Nat.mul_comm m 2]
    ring
  have hfl : ⌊π * (10 : ℝ) ^ (2 * m + r)⌋₊ = k * k := by
    simpa [OeisA11545.a, Int.floor_toNat] using hk
  have hbounds := (Nat.floor_eq_iff (show 0 ≤ π * (10 : ℝ) ^ (2 * m + r) by positivity)).mp hfl
  push_cast at hbounds
  rw [hprefix] at hbounds
  have hq : (q : ℝ) = (k : ℝ) / B := by simp [q, Rat.divInt_eq_div]
  have hq0 : 0 ≤ (q : ℝ) := by rw [hq]; positivity
  have hqmul : (q : ℝ) * B = k := by rw [hq, div_mul_cancel₀ _ hBp.ne']
  have hscaled : (η - (q : ℝ) ^ 2) * (B : ℝ) ^ 2 =
      η * (B : ℝ) ^ 2 - (k : ℝ) * (k : ℝ) := by
    calc
      _ = η * (B : ℝ) ^ 2 - ((q : ℝ) * B) ^ 2 := by ring
      _ = _ := by rw [hqmul]; ring
  have hg0 : 0 ≤ η - (q : ℝ) ^ 2 :=
    nonneg_of_mul_nonneg_left (by rw [hscaled]; linarith [hbounds.1]) (by positivity)
  have hbelow : (q : ℝ) ≤ α :=
    (sq_le_sq₀ hq0 hα).mp (by linarith [hsq])
  have hdelta : 0 ≤ α - (q : ℝ) := sub_nonneg.mpr hbelow
  have hgap : (η - (q : ℝ) ^ 2) * (B : ℝ) ^ 2 < 1 := by rw [hscaled]; linarith [hbounds.2]
  have hclose : η - (q : ℝ) ^ 2 < 1 := by
    have hle := mul_le_mul_of_nonneg_left hB1 hg0
    linarith
  have hsum : (threshold r : ℝ) ≤ α + (q : ℝ) := by
    rcases hr with rfl | rfl
    · have hα1 : (17 / 10 : ℝ) < α := (sq_lt_sq₀ (by norm_num) hα).mp (by
        rw [hsq]
        norm_num [η]
        linarith [pi_gt_three])
      have hq1 : (7 / 5 : ℝ) < (q : ℝ) := (sq_lt_sq₀ (by norm_num) hq0).mp (by
        norm_num [η] at hclose
        nlinarith [pi_gt_three])
      norm_num [threshold]
      linarith
    · have hα1 : (5 : ℝ) < α := (sq_lt_sq₀ (by norm_num) hα).mp (by
        rw [hsq]
        norm_num [η]
        linarith [pi_gt_three])
      have hq1 : (5 : ℝ) < (q : ℝ) := (sq_lt_sq₀ (by norm_num) hq0).mp (by
        norm_num [η] at hclose
        nlinarith [pi_gt_three])
      norm_num [threshold]
      linarith
  have hmeasure : (α - (q : ℝ)) * (threshold r : ℝ) * (B : ℝ) ^ 2 < 1 := by
    calc
      _ ≤ (α - (q : ℝ)) * (α + (q : ℝ)) * (B : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum hdelta) (sq_nonneg _)
      _ = (η - (q : ℝ) ^ 2) * (B : ℝ) ^ 2 := by rw [← hsq]; ring
      _ < 1 := hgap
  have hdvd : q.den ∣ B := by exact_mod_cast Rat.den_dvd (k : ℤ) (B : ℤ)
  have hden : (q.den : ℝ) ≤ B := by exact_mod_cast Nat.le_of_dvd hB hdvd
  have hc2 : (2 : ℝ) ≤ (threshold r : ℝ) := by unfold threshold; split <;> norm_num
  have hleg : |α - (q : ℝ)| < 1 / (2 * (q.den : ℝ) ^ 2) := by
    rw [abs_of_nonneg hdelta]
    apply (lt_div_iff₀ (by have := q.pos; positivity)).mpr
    calc
      _ = (α - (q : ℝ)) * 2 * (q.den : ℝ) ^ 2 := by ring
      _ ≤ (α - (q : ℝ)) * 2 * (B : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) hden 2) (by positivity)
      _ ≤ (α - (q : ℝ)) * (threshold r : ℝ) * (B : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc2 hdelta) (sq_nonneg _)
      _ < 1 := hmeasure
  obtain ⟨j, hj⟩ := Real.exists_rat_eq_convergent hleg
  have hstrict : (q : ℝ) < α :=
    lt_of_le_of_ne hbelow (fun h => root_irrational r ⟨q, h⟩)
  change q = (root r).convergent j at hj
  refine ⟨j, ?_⟩
  rw [← hj]
  exact ⟨hdvd, hstrict, by simpa [α, B] using hmeasure⟩

/-- The lower error bound obtained by comparing the continued-fraction tail
to its next partial quotient plus one. -/
def H1 : Prop := ∀ (α : ℝ), Irrational α → ∀ j : ℕ, let q := α.convergent j
  (q : ℝ) < α → 1 ≤ (α - q) * ((q.den * (q.den + (α.convergent (j + 1)).den) : ℕ) : ℝ)

/-- Lower convergents to sqrt(pi) with decimal-compatible denominators
have bounded products of adjacent denominators. -/
def H2 : Prop := ∀ m j : ℕ, let α := root 0; let q := α.convergent j
  (q : ℝ) < α → q.den ∣ 10 ^ m →
    q.den * (q.den + (α.convergent (j + 1)).den) ≤ 3 * (10 ^ m) ^ 2

/-- The corresponding denominator bound for sqrt(10*pi). -/
def H3 : Prop := ∀ m j : ℕ, let α := root 1; let q := α.convergent j
  (q : ℝ) < α → q.den ∣ 10 ^ m →
    q.den * (q.den + (α.convergent (j + 1)).den) ≤ 10 * (10 ^ m) ^ 2

theorem main : H1 → H2 → H3 → type_of% @OeisA11545.conjecture1 := by
  intro error even odd n h
  let m := n / 2
  let r := n % 2
  have hn : n = 2 * m + r := by dsimp [m, r]; omega
  have hr : r = 0 ∨ r = 1 := by dsimp [r]; omega
  rw [hn] at h
  obtain ⟨j, hdvd, hbelow, htight⟩ := square_approximation hr m h
  let α := root r
  let q := α.convergent j
  have hden : q.den * (q.den + (α.convergent (j + 1)).den) ≤ threshold r * (10 ^ m) ^ 2 := by
    rcases hr with h | h
    · simpa [q, α, threshold, h] using even m j (by simpa [h] using hbelow) (by simpa [h] using hdvd)
    · simpa [q, α, threshold, h] using odd m j (by simpa [h] using hbelow) (by simpa [h] using hdvd)
  have hscale := mul_le_mul_of_nonneg_left
    (show ((q.den * (q.den + (α.convergent (j + 1)).den) : ℕ) : ℝ) ≤
      (threshold r : ℝ) * ((10 : ℝ) ^ m) ^ 2 by exact_mod_cast hden)
    (sub_nonneg.mpr hbelow.le)
  have hlow := error α (root_irrational r) j hbelow
  nlinarith only [hscale, hlow, htight]

end OMA.R_OeisA11545_conjecture1_R2
