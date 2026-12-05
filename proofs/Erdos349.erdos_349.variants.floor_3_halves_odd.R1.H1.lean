import OMAReductions.R_Erdos349_erdos_349_variants_floor_3_halves_odd_R1
import Mathlib

-- Step Erdos349.erdos_349.variants.floor_3_halves_odd.R1.H1

namespace OMA.Erdos349FloorOddH1

theorem floor_eq (n : ℕ) : ⌊(3 / 2 : ℝ) ^ n⌋ = ((3 ^ n / 2 ^ n : ℕ) : ℤ) := by
  have h : (3 / 2 : ℝ) ^ n = ((3 ^ n : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ) := by
    push_cast; rw [div_pow]
  rw [h]
  first
    | (rw [← Int.natCast_floor_eq_floor (by positivity), Nat.floor_div_eq_div])
    | (rw [← Int.floor_toNat, Nat.floor_div_eq_div]; simp)
    | (have e : ((3 ^ n : ℕ) : ℝ) = (((3 ^ n : ℕ) : ℤ) : ℝ) := by norm_cast
       rw [e, Int.floor_intCast_div_natCast]; norm_cast)

theorem key (n : ℕ) (h : 2 ^ n ≤ 3 ^ n % 2 ^ (n + 1)) : (3 ^ n / 2 ^ n) % 2 = 1 := by
  have hp : 0 < 2 ^ n := by positivity
  have e : 3 ^ n % 2 ^ (n + 1) / 2 ^ n = 3 ^ n / 2 ^ n % 2 := by
    rw [pow_succ]; exact Nat.mod_mul_right_div_self _ _ _
  have h1 : 1 ≤ 3 ^ n % 2 ^ (n + 1) / 2 ^ n := (Nat.le_div_iff_mul_le hp).2 (by simpa using h)
  omega

end OMA.Erdos349FloorOddH1

theorem OMA.solution : OMA.R_Erdos349_erdos_349_variants_floor_3_halves_odd_R1.H1 := by
  intro h
  apply Set.infinite_of_forall_exists_gt
  intro a
  obtain ⟨n, hn, hle⟩ := h (a + 1)
  refine ⟨n, ?_, by omega⟩
  show Odd ⌊(3 / 2 : ℝ) ^ n⌋
  rw [OMA.Erdos349FloorOddH1.floor_eq]
  have := OMA.Erdos349FloorOddH1.key n hle
  exact (Int.odd_coe_nat _).2 (Nat.odd_iff.2 this)
