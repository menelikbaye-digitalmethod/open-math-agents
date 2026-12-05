import OMAStatements.S_mo_237201
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Algebra.Order.Round
import Mathlib.Data.ZMod.Units
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

-- Previous accepted proof by @Solfanbtc.
-- https://mathoverflow.net/questions/237201/on-cluster-points-of-a-particular-sequence
open Filter OMA.S_mo_237201
open scoped Topology

private theorem approx_large_den {ξ : ℝ} (hξ : Irrational ξ) (D : ℕ) :
    ∃ r : ℚ, D < r.den ∧ |ξ - (r : ℝ)| < 1 / (r.den : ℝ) ^ 2 := by
  let F := D.factorial
  let u := (F : ℝ) * ξ
  let j := round u
  have hF : (0 : ℝ) < F := by dsimp [F]; positivity
  obtain ⟨r, hr, hbetter⟩ :=
    Real.exists_rat_abs_sub_lt_and_lt_of_irrational hξ ((j : ℚ) / (F : ℚ))
  refine ⟨r, ?_, hr⟩
  by_contra! hD
  obtain ⟨k, hk⟩ := Nat.dvd_factorial r.pos hD
  change F = r.den * k at hk
  have hJ : ((r.num * (k : ℤ) : ℤ) : ℝ) = (F : ℝ) * (r : ℝ) := by
    rw [Rat.cast_def, hk]
    push_cast
    field_simp
  have h := round_le u (r.num * (k : ℤ))
  change |(F : ℝ) * ξ - (j : ℝ)| ≤ |(F : ℝ) * ξ - _| at h
  rw [hJ, ← mul_sub, abs_mul, abs_of_pos hF] at h
  have hscale : (F : ℝ) * |ξ - (j : ℝ) / F| = |(F : ℝ) * ξ - (j : ℝ)| := by
    calc
      _ = |(F : ℝ) * (ξ - (j : ℝ) / F)| := by rw [abs_mul, abs_of_pos hF]
      _ = _ := by congr 1; field_simp
  push_cast at hbetter
  rw [← hscale] at h
  exact h.not_gt (mul_lt_mul_of_pos_left hbetter hF)

private theorem rational_residue (r : ℚ) (j : ℕ) :
    ∃ m : ℕ, m < r.den ∧ ∃ k : ℤ,
      (m : ℝ) * (r : ℝ) = (k : ℝ) + (j : ℝ) / r.den := by
  have hc : IsCoprime r.num (r.den : ℤ) :=
    Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd, Nat.Coprime] using r.reduced)
  have : NeZero r.den := ⟨r.pos.ne'⟩
  let a := ZMod.unitOfIsCoprime r.num hc
  let z : ZMod r.den := (j : ZMod r.den) * ↑(a⁻¹)
  let m := z.val
  have hz : ((j : ℤ) : ZMod r.den) = ↑((m : ℤ) * r.num) := by
    push_cast
    rw [show (m : ZMod r.den) = z from ZMod.natCast_zmod_val z]
    exact (Units.inv_mul_cancel_right (j : ZMod r.den) a).symm
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hz
  refine ⟨m, z.val_lt, k, ?_⟩
  have heq : (m : ℝ) * (r.num : ℝ) = (k : ℝ) * r.den + j := by
    exact_mod_cast (show (m : ℤ) * r.num = k * (r.den : ℤ) + j by rw [mul_comm k]; omega)
  rw [Rat.cast_def, ← mul_div_assoc, heq, add_div, mul_div_cancel_right₀ _ (by positivity)]

private theorem approximate_half {ξ : ℝ} {r : ℚ}
    (hr : |ξ - (r : ℝ)| < 1 / (r.den : ℝ) ^ 2) (hd : 5 < r.den) :
    ∃ n : ℕ, r.den ≤ n ∧ n ≤ 2 * r.den ∧
      |Int.fract ((n : ℝ) * ξ) - 1 / 2| ≤ 5 / (2 * (r.den : ℝ)) := by
  let d := r.den
  let j := d / 2
  obtain ⟨m, hm, k, hk⟩ := rational_residue r j
  let n := m + d
  let t := k + r.num
  have hn₁ : d ≤ n := by dsimp [n]; omega
  have hn₂ : n ≤ 2 * d := by dsimp [n]; omega
  have hdR : 0 < (d : ℝ) := by exact_mod_cast r.pos
  have hd5 : (5 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hnR : (n : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast hn₂
  refine ⟨n, hn₁, hn₂, ?_⟩
  have hnr : (n : ℝ) * (r : ℝ) = (t : ℝ) + (j : ℝ) / d := by
    have hnum : (d : ℝ) * (r : ℝ) = r.num := by
      rw [Rat.cast_def]
      exact mul_div_cancel₀ _ hdR.ne'
    push_cast [n, t]
    linarith only [hk, hnum]
  have hfloor₁ : 2 * (j : ℝ) ≤ (d : ℝ) := by
    exact_mod_cast (show 2 * j ≤ d by dsimp [j]; omega)
  have hfloor₂ : (d : ℝ) ≤ 2 * (j : ℝ) + 1 := by
    exact_mod_cast (show d ≤ 2 * j + 1 by dsimp [j]; omega)
  have hfloor : |(j : ℝ) / d - 1 / 2| ≤ 1 / (2 * (d : ℝ)) := by
    have hj : (j : ℝ) / d ≤ 1 / 2 := (div_le_iff₀ hdR).mpr (by linarith)
    rw [abs_of_nonpos (sub_nonpos.mpr hj), neg_sub]
    calc
      1 / 2 - (j : ℝ) / d = ((d : ℝ) / 2 - j) / d := by field_simp
      _ ≤ (1 / 2) / (d : ℝ) := div_le_div_of_nonneg_right (by linarith) hdR.le
      _ = 1 / (2 * (d : ℝ)) := by ring
  let u := (n : ℝ) * ξ - (t : ℝ)
  have hu : |u - 1 / 2| ≤ 5 / (2 * (d : ℝ)) := by
    rw [show u - 1 / 2 =
        (n : ℝ) * (ξ - (r : ℝ)) + ((j : ℝ) / d - 1 / 2) by dsimp [u]; linarith only [hnr]]
    calc
      _ ≤ |(n : ℝ) * (ξ - (r : ℝ))| + |(j : ℝ) / d - 1 / 2| := abs_add_le _ _
      _ ≤ (2 * (d : ℝ)) * (1 / (d : ℝ) ^ 2) + 1 / (2 * (d : ℝ)) := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ))]
        exact add_le_add (mul_le_mul hnR hr.le (abs_nonneg _) (by positivity)) hfloor
      _ = 5 / (2 * (d : ℝ)) := by field_simp; ring
  have hLt : 5 / (2 * (d : ℝ)) < 1 / 2 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
  have hBounds := abs_lt.mp (hu.trans_lt hLt)
  have hFract : Int.fract ((n : ℝ) * ξ) = u := by
    rw [← Int.fract_sub_intCast _ t]
    exact Int.fract_eq_self.mpr ⟨by linarith [hBounds.1], by linarith [hBounds.2]⟩
  rwa [hFract]

theorem OMA.solution : type_of% @OMA.S_mo_237201.main := by
  intro ξ _ hξ
  have hf : ∃ᶠ n in atTop, scaledFract ξ n ∈ Set.Icc (-10 : ℝ) 10 := by
    apply frequently_atTop.mpr
    intro B
    obtain ⟨r, hDen, hErr⟩ := approx_large_den hξ (max B 5)
    obtain ⟨n, hn₁, hn₂, hGap⟩ := approximate_half hErr ((le_max_right B 5).trans_lt hDen)
    refine ⟨n, (le_max_left B 5).trans (hDen.le.trans hn₁), abs_le.mp ?_⟩
    rw [scaledFract, show 2 * (n : ℝ) * Int.fract ((n : ℝ) * ξ) - n =
      (2 * (n : ℝ)) * (Int.fract ((n : ℝ) * ξ) - 1 / 2) by ring,
      abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * (n : ℝ))]
    calc
      _ ≤ (4 * (r.den : ℝ)) * (5 / (2 * (r.den : ℝ))) :=
        mul_le_mul (by have h : (n : ℝ) ≤ 2 * (r.den : ℝ) := by exact_mod_cast hn₂
                       linarith) hGap (abs_nonneg _) (by positivity)
      _ = 10 := by field_simp; ring
  obtain ⟨L, -, s, hs, hT⟩ := isCompact_Icc.isSeqCompact.subseq_of_frequently_in hf
  exact ⟨L, s, hs, hT⟩
