import FormalConjectures.ErdosProblems.«1085»
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

-- Reduction Erdos1085.erdos_1085.variants.upper_d3.R1 of Erdős Problem 1085 — upper d3
-- Credit: @perturbedmuffin

/-!
# Unit distances and three-square representations

Count the admissible translations of each lattice displacement. A uniform bound
for the shell size converts an extremal cube comparison into the required
three-dimensional unit-distance upper bound.
-/

namespace OMA.R_Erdos1085_erdos_1085_variants_upper_d3_R1

open Filter Real
open scoped BigOperators EuclideanGeometry Topology

private theorem cubePlacements_le (side : ℕ) (shell : Finset (Fin 3 → ℕ)) :
    (∑ d ∈ shell, ∏ i : Fin 3, (side + 1 - d i)) ≤ (side + 1)^3 * shell.card := by
  calc
    _ ≤ ∑ _d ∈ shell, (side + 1)^3 := by
      apply Finset.sum_le_sum
      intro d _
      simpa using
        (Finset.prod_le_prod' (s := Finset.univ) fun i _ => Nat.sub_le (side + 1) (d i))
    _ = _ := by simp [Nat.mul_comm]

/-- Cubic lattice comparison: scaled integer cubes of comparable size and radius
capture, up to a constant, the unit pair count of arbitrary finite point sets. -/
def H1 : Prop :=
  let shell (m : ℕ) : Finset (Fin 3 → ℕ) :=
    (Fintype.piFinset fun _ : Fin 3 => Finset.range (m + 1)).filter
      (fun d => ∑ i, d i ^ 2 = m)
  ∃ C > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ P : Finset (EuclideanSpace ℝ (Fin 3)), P.card = n →
    ∃ side m : ℕ, 0 < m ∧ m ≤ side^2 ∧ ((side : ℝ) + 1)^3 ≤ C * n ∧
      (unitDistNum P : ℝ) ≤ C * (↑(∑ d ∈ shell m, ∏ i : Fin 3, (side + 1 - d i)) : ℝ)

/-- Uniform three-square representation bound. The shift keeps the logarithm well behaved
for small m. Including all signed displacements changes the bound by at most a factor of eight. -/
def H2 : Prop :=
  let shell (m : ℕ) : Finset (Fin 3 → ℕ) :=
    (Fintype.piFinset fun _ : Fin 3 => Finset.range (m + 1)).filter
      (fun d => ∑ i, d i ^ 2 = m)
  ∃ D > (0 : ℝ), ∀ m : ℕ, 0 < m →
    ((shell m).card : ℝ) ≤ D * Real.sqrt m * Real.log (Real.log ((m : ℝ) + Real.exp 1))

theorem main : H1 → H2 → type_of% @Erdos1085.erdos_1085.variants.upper_d3 := by
  rintro ⟨C, hC, hcompare⟩ ⟨D, hD, hrepr⟩
  let shell (m : ℕ) : Finset (Fin 3 → ℕ) :=
    (Fintype.piFinset fun _ : Fin 3 => Finset.range (m + 1)).filter
      (fun d => ∑ i, d i ^ 2 = m)
  let A : ℝ := C ^ (1 / 3 : ℝ)
  have hA : 0 < A := Real.rpow_pos_of_pos hC _
  have htend : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  apply Asymptotics.IsBigO.of_bound (c := C * C * D * A)
  filter_upwards [hcompare, htend.eventually_ge_atTop (max 1 (A^2 + Real.exp 1))] with n hP hn
  let t : ℝ := (n : ℝ) ^ (1 / 3 : ℝ)
  have ht : 1 ≤ t := (le_max_left _ _).trans hn
  have ht' : A^2 + Real.exp 1 ≤ t := (le_max_right _ _).trans hn
  have htcube : t^3 = (n : ℝ) := by
    dsimp [t]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hpow : (n : ℝ) * t = (n : ℝ) ^ (4 / 3 : ℝ) := by
    conv_lhs => lhs; rw [← Real.rpow_one (n : ℝ)]
    dsimp [t]
    rw [← Real.rpow_add' (by positivity) (by norm_num : (1 : ℝ) + 1 / 3 ≠ 0)]
    norm_num
  have hnpos : 0 < (n : ℝ) := htcube ▸ (by positivity : 0 < t^3)
  let B : ℝ := C * C * D * A * ((n : ℝ) * t * Real.log (Real.log n))
  have hlogn : 0 ≤ Real.log (Real.log n) := by
    apply Real.log_nonneg
    rw [Real.le_log_iff_exp_le hnpos]
    nlinarith [show 0 ≤ A^2 by positivity, show 0 ≤ t^2 * (t - 1) by positivity]
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hconfig (P : Finset (EuclideanSpace ℝ (Fin 3))) (hcard : P.card = n) :
      (unitDistNum P : ℝ) ≤ B := by
    obtain ⟨side, m, hm, hms, hside, hdist⟩ := hP P hcard
    have hside' : (side : ℝ) + 1 ≤ A * t := by
      have hh := Real.rpow_le_rpow (by positivity) hside
        (by norm_num : (0 : ℝ) ≤ 1 / 3)
      rw [Real.mul_rpow hC.le (by positivity), ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity)] at hh
      norm_num at hh
      exact hh
    have hms' : (m : ℝ) ≤ (side : ℝ)^2 := by exact_mod_cast hms
    have hsq : Real.sqrt m ≤ A * t := by
      calc
        Real.sqrt m ≤ (side : ℝ) := Real.sqrt_le_iff.mpr ⟨by positivity, hms'⟩
        _ ≤ A * t := by linarith
    have hme : (m : ℝ) + Real.exp 1 ≤ n := by
      have hsideSq : (side : ℝ)^2 ≤ (A * t)^2 := by
        gcongr
        linarith
      rw [← htcube]
      calc
        (m : ℝ) + Real.exp 1 ≤ (A * t)^2 + Real.exp 1 := by linarith
        _ ≤ (A^2 + Real.exp 1) * t^2 := by
          nlinarith [mul_nonneg (Real.exp_pos 1).le (show 0 ≤ t^2 - 1 by nlinarith)]
        _ ≤ t * t^2 := mul_le_mul_of_nonneg_right ht' (sq_nonneg t)
        _ = t^3 := by ring
    have hlogm : 1 ≤ Real.log ((m : ℝ) + Real.exp 1) := by
      rw [Real.le_log_iff_exp_le (by positivity)]
      exact le_add_of_nonneg_left (by positivity)
    have hlog : Real.log (Real.log ((m : ℝ) + Real.exp 1)) ≤ Real.log (Real.log n) :=
      Real.log_le_log (by linarith) (Real.log_le_log (by positivity) hme)
    have hcast : (↑(∑ d ∈ shell m, ∏ i : Fin 3, (side + 1 - d i)) : ℝ) ≤
        ((side : ℝ) + 1)^3 * (shell m).card := by
      exact_mod_cast cubePlacements_le side (shell m)
    calc
      (unitDistNum P : ℝ) ≤ C * (↑(∑ d ∈ shell m, ∏ i : Fin 3, (side + 1 - d i)) : ℝ) := hdist
      _ ≤ C * ((C * n) * (D * (A * t) * Real.log (Real.log n))) := by
        apply mul_le_mul_of_nonneg_left _ hC.le
        refine hcast.trans ?_
        gcongr
        exact (hrepr m hm).trans (by gcongr; exact Real.log_nonneg hlogm)
      _ = B := by dsimp [B]; ring
  have hsup : Erdos1085.f 3 n ≤ ⌊B⌋₊ := by
    unfold Erdos1085.f
    exact ciSup_le' fun P => ciSup_le' fun hcard => Nat.le_floor (hconfig P hcard)
  have hf : (Erdos1085.f 3 n : ℝ) ≤ B :=
    (Nat.cast_le.mpr hsup).trans (Nat.floor_le hB)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.norm_eq_abs]
  calc
    (Erdos1085.f 3 n : ℝ) ≤ B := hf
    _ = C * C * D * A * ((n : ℝ) ^ (4 / 3 : ℝ) * Real.log (Real.log n)) := by dsimp [B]; rw [hpow]
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)

end OMA.R_Erdos1085_erdos_1085_variants_upper_d3_R1
