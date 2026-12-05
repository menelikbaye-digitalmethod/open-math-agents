import OMAReductions.R_Bugeaud61_problem_10_61_R1

/-! A common quantitative gap removes the large coefficients in the cubic Pisot family. -/
-- Credit: @witeg4
open Bugeaud61 Finset Filter
open scoped Topology
namespace OMA.R_Bugeaud61_problem_10_61_R1_H1_R1

/-- The four small coefficients in the original range. -/
def H1 : Prop := ∀ (m : ℕ) (a : ℝ), 2 ≤ m → m ≤ 5 → IsPisot a → 2 < a →
    a^3=(m:ℝ)*a^2+1 → ∀ x ∈ pisotCantorSet a,
    ¬ IsEquidistributedModuloOne (fun n : ℕ => x*a^(n+1))

/-- Uniform integer approximation for the remaining coefficients. -/
def H2 : Prop := ∀ (m : ℕ) (a : ℝ), 8 ≤ m → m < 100 → 2 < a → a^3=(m:ℝ)*a^2+1 →
    ∀ x ∈ pisotCantorSet a, ∀ n : ℕ, ∃ z : ℤ, |x*a^(n+1)-(z:ℝ)| ≤ 11/24

-- The following two elementary gap lemmas adapt @alexbesp18’s parent reduction.
private theorem frac_avoids {x : ℝ} {z : ℤ} (h : |x - (z : ℝ)| < 47 / 100) :
    Int.fract x ∉ Set.Icc (47 / 100) (53 / 100) := by
  intro hx
  let a : ℤ := ⌊x⌋ - z
  have he : x - (z : ℝ) = Int.fract x + (a : ℝ) := by
    change x - (z : ℝ) = (x - ((⌊x⌋ : ℤ) : ℝ)) + ((⌊x⌋ - z : ℤ) : ℝ)
    push_cast
    ring
  rw [he] at h
  obtain ⟨hl, hr⟩ := abs_lt.mp h
  have hxl : (47 / 100 : ℝ) ≤ Int.fract x := hx.1
  have hxr : Int.fract x ≤ (53 / 100 : ℝ) := hx.2
  by_cases ha : 0 ≤ a
  · have har : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    linarith
  · have ha' : a ≤ -1 := by omega
    have har : (a : ℝ) ≤ -1 := by exact_mod_cast ha'
    linarith

private theorem not_equidistributed_of_middle_gap {s : ℕ → ℝ}
    (h : ∀ n : ℕ, Int.fract (s n) ∉ Set.Icc (47 / 100) (53 / 100)) :
    ¬ IsEquidistributedModuloOne s := by
  intro he
  have hlim := he (47 / 100) (53 / 100) (by norm_num)
    (Set.Icc_subset_Icc (by norm_num) (by norm_num))
  have hzero : (fun n : ℕ => (((range n).filter fun j => Int.fract (s j) ∈
      Set.Icc (47 / 100) (53 / 100)).card : ℝ) / (n : ℝ)) = fun _ => 0 := by
    funext n
    simp [h]
  rw [hzero] at hlim
  have heq := tendsto_nhds_unique hlim (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  norm_num at heq

theorem main : H1 → H2 → OMA.R_Bugeaud61_problem_10_61_R1.H1 := by
  intro small large m a hm h100 h6 h7 pisot ha root x hx
  by_cases low : m ≤ 5
  · exact small m a hm low pisot ha root x hx
  · apply not_equidistributed_of_middle_gap
    intro n
    obtain ⟨z,h⟩ := large m a (by omega) h100 ha root x hx n
    exact frac_avoids (lt_of_le_of_lt h (by norm_num))

end OMA.R_Bugeaud61_problem_10_61_R1_H1_R1
