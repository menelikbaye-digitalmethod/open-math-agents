import OMAStatements.S_mo_262656
import Mathlib

open Set MeasureTheory Filter Topology OMA.S_mo_262656
open scoped ENNReal

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_262656.main) := by
  intro claim
  let I (n : ℕ) := Ioo (n : ℝ) ((n : ℝ) + (1/2 : ℝ)^n)
  let U := ⋃ n : ℕ, I n
  have ho : IsOpen U := isOpen_iUnion fun _ => isOpen_Ioo
  have hpoint (n : ℕ) : (n : ℝ) + (1/2 : ℝ)^n / 2 ∈ U := by
    apply mem_iUnion.mpr
    refine ⟨n, ?_⟩
    dsimp [I]
    constructor <;> linarith [show (0:ℝ) < (1/2 : ℝ)^n by positivity]
  have hfin : volume U ≠ ⊤ := by
    apply ne_top_of_le_ne_top _ (measure_iUnion_le I)
    have hvol (n : ℕ) : volume (I n) = (1/2 : ℝ≥0∞)^n := by
      dsimp [I]
      rw [Real.volume_Ioo, add_sub_cancel_left, ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 1/2)]
      norm_num [ENNReal.ofReal_div_of_pos]
    simp_rw [hvol]
    rw [ENNReal.tsum_geometric, ENNReal.inv_ne_top]
    norm_num
  have hc : InClosure U (fun _ => (1 : ℝ)) := by
    refine ⟨0, ?_, ?_⟩
    · exact integrableOn_const hfin
    · intro ε he
      refine ⟨fun _ => 1, ?_, ?_, ?_⟩
      · refine ⟨contDiffOn_const, integrableOn_const hfin, ?_, ⟨1, by simp⟩⟩
        simpa using (integrableOn_const hfin : IntegrableOn (fun _ : ℝ => (0:ℝ)) U)
      · intro x hx
        simp [he.le]
      · simp [he.le]
  have hk := ((claim U ho ⟨_, hpoint 0⟩ _).mp hc).1.2 1 zero_lt_one
  have hcompact : IsCompact U := by simpa using hk
  obtain ⟨b, hb⟩ := hcompact.bddAbove
  obtain ⟨n, hn⟩ := exists_nat_gt b
  have hle := hb (hpoint n)
  linarith [show (0:ℝ) < (1/2 : ℝ)^n by positivity]
