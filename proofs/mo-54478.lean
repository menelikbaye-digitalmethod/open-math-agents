import OMAStatements.S_mo_54478
import Mathlib

open OMA.S_mo_54478

theorem mo54478_half : ENNReal.ofReal (1 / 2) * (1 - ENNReal.ofReal (1 / 2))⁻¹ = 1 := by
  have e : ENNReal.ofReal (1 / 2) = 2⁻¹ := by
    rw [one_div, ENNReal.ofReal_inv_of_pos two_pos]; simp
  rw [e, ENNReal.one_sub_inv_two, inv_inv]
  exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top

theorem mo54478_vol (r : ℕ+ → ℚ) (n : ℕ+) :
    MeasureTheory.volume (⋃ k : ℕ+,
      Set.Ioo ((r k : ℝ) - (1 / 2 : ℝ) ^ ((k : ℕ) + (n : ℕ)))
        ((r k : ℝ) + (1 / 2 : ℝ) ^ ((k : ℕ) + (n : ℕ)))) ≤
      ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ (n : ℕ)) := by
  refine (MeasureTheory.measure_iUnion_le _).trans ?_
  simp only [Real.volume_Ioo]
  have e : ∀ k : ℕ+, ENNReal.ofReal ((r k : ℝ) + (1 / 2 : ℝ) ^ ((k : ℕ) + (n : ℕ)) -
      ((r k : ℝ) - (1 / 2 : ℝ) ^ ((k : ℕ) + (n : ℕ)))) =
      ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ (n : ℕ)) * ENNReal.ofReal (1 / 2) ^ (k : ℕ) := by
    intro k
    rw [← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  simp only [e]
  rw [ENNReal.tsum_mul_left, tsum_pnat_eq_tsum_succ (f := fun k => ENNReal.ofReal (1 / 2) ^ k),
    ENNReal.tsum_geometric_add_one, mo54478_half, mul_one]

theorem OMA.solution : type_of% @OMA.S_mo_54478.main := by
  intro r hr O
  have hopen : ∀ n, IsOpen (O n) := fun n => isOpen_iUnion (fun k => isOpen_Ioo)
  have hvol : ∀ n, MeasureTheory.volume (O n) ≤ ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ (n : ℕ)) :=
    fun n => mo54478_vol r n
  refine ⟨fun n => ⟨hopen n, hvol n⟩, IsGδ.iInter_of_isOpen hopen, ?_, ?_⟩
  · apply le_antisymm _ (zero_le)
    apply ENNReal.le_of_forall_pos_le_add
    intro ε hε _
    rw [zero_add]
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < ε / 2 by positivity)
      (show (1 / 2 : ℝ) < 1 by norm_num)
    let N : ℕ+ := ⟨m + 1, Nat.succ_pos m⟩
    calc MeasureTheory.volume (⋂ n, O n) ≤ MeasureTheory.volume (O N) :=
          MeasureTheory.measure_mono (Set.iInter_subset _ N)
      _ ≤ ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ (N : ℕ)) := hvol N
      _ ≤ ENNReal.ofReal (ε : ℝ) := by
          apply ENNReal.ofReal_le_ofReal
          have h1 : (1 / 2 : ℝ) ^ (N : ℕ) ≤ (1 / 2 : ℝ) ^ m :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by simp [N])
          linarith
      _ = (ε : ENNReal) := ENNReal.ofReal_coe_nnreal
  · intro x
    rw [Set.mem_iInter]
    intro n
    obtain ⟨k, hk⟩ := hr x
    rw [Set.mem_iUnion]
    refine ⟨k, ?_⟩
    rw [hk]
    have : (0 : ℝ) < (1 / 2 : ℝ) ^ ((k : ℕ) + (n : ℕ)) := by positivity
    constructor <;> linarith
