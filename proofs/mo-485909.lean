import OMAStatements.S_mo_485909
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Normed.Lp.lpHolder
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

open scoped Matrix.Norms.L2Operator Topology ENNReal
open Filter

namespace OMA.S_mo_485909

noncomputable def row (j : ℕ) (k : Fin (2 ^ j)) : Algebra :=
  lp.single ∞ j (Matrix.single 0 k (1 : ℂ))

noncomputable def sequence (n : ℕ) : Algebra :=
  let p := Nat.unpair n
  if h : p.2 < 2 ^ p.1 then row p.1 ⟨p.2, h⟩ else 0

end OMA.S_mo_485909


-- Component: MO485909Enumeration.lean

open scoped Matrix.Norms.L2Operator Topology ENNReal
open Filter

namespace OMA.S_mo_485909

theorem sequence_pair (j : ℕ) (k : Fin (2 ^ j)) :
    sequence (Nat.pair j k.val) = row j k := by
  unfold sequence
  rw [Nat.unpair_pair]
  exact dif_pos k.isLt

/-- Every bounded set of stages contributes only finitely many terms. -/
theorem eventually_sequence_stage_ge (J : ℕ) :
    ∀ᶠ n in atTop, sequence n = 0 ∨ J ≤ (Nat.unpair n).1 := by
  filter_upwards [eventually_ge_atTop (Nat.pair J (2 ^ J))] with n hn
  by_cases h : (Nat.unpair n).2 < 2 ^ (Nat.unpair n).1
  · right
    by_contra hJ
    have hj : (Nat.unpair n).1 < J := Nat.lt_of_not_ge hJ
    have hk : (Nat.unpair n).2 < 2 ^ J :=
      h.trans_le (pow_le_pow_right₀ (by norm_num) hj.le)
    have hpair := (Nat.pair_lt_pair_left (Nat.unpair n).2 hj).trans
      (Nat.pair_lt_pair_right J hk)
    rw [Nat.pair_unpair] at hpair
    exact (not_lt_of_ge hn) hpair
  · left
    simp [sequence, h]

end OMA.S_mo_485909

-- Component: MO485909Matrix.lean

open WithLp
open scoped Matrix.Norms.L2Operator ENNReal

namespace OMA.S_mo_485909

theorem block_entry_norm_le (j : ℕ) (A : Block j) (i k : Fin (2 ^ j)) :
    ‖A i k‖ ≤ ‖A‖ := by
  let v : EuclideanSpace ℂ (Fin (2 ^ j)) := toLp 2 (Pi.single k 1)
  let T := Matrix.toEuclideanCLM (n := Fin (2 ^ j)) (𝕜 := ℂ) A
  have hcol : T v = toLp 2 (A.col k) := by
    simp only [T, v, Matrix.toEuclideanCLM_toLp, Matrix.mulVec_single_one]
  calc
    ‖A i k‖ = ‖T v i‖ := by rw [hcol] <;> rfl
    _ ≤ ‖T v‖ := PiLp.norm_apply_le _ _
    _ ≤ ‖T‖ * ‖v‖ := T.le_opNorm v
    _ = ‖A‖ := by simp [T, v, Matrix.l2_opNorm_toEuclideanCLM]

theorem block_diag_isStarProjection (j : ℕ) (k : Fin (2 ^ j)) :
    IsStarProjection (Matrix.single k k (1 : ℂ) : Block j) := by
  rw [isStarProjection_iff']
  simp [Matrix.star_eq_conjTranspose]

theorem block_compl_norm_le_one (j : ℕ) (k : Fin (2 ^ j)) :
    ‖(1 : Block j) - Matrix.single k k (1 : ℂ)‖ ≤ 1 :=
  IsStarProjection.norm_le _ (block_diag_isStarProjection j k).one_sub

theorem block_compl_mul_single (j : ℕ) (i k : Fin (2 ^ j)) :
    ((1 : Block j) - Matrix.single i i (1 : ℂ)) * Matrix.single i k 1 = 0 := by
  simp [sub_mul]

theorem block_single_norm_one (j : ℕ) (i k : Fin (2 ^ j)) :
    ‖(Matrix.single i k (1 : ℂ) : Block j)‖ = 1 := by
  let A : Block j := Matrix.single i k 1
  have hsq := CStarRing.norm_star_mul_self (x := A)
  have hprod : star A * A = Matrix.single k k (1 : ℂ) := by
    simp [A, Matrix.star_eq_conjTranspose]
  have hdiag : ‖star A * A‖ = 1 := by
    rw [hprod, ← Matrix.diagonal_single, Matrix.l2_opNorm_diagonal, Pi.norm_single, norm_one]
  change ‖A‖ = 1
  nlinarith [norm_nonneg A]

@[simp] theorem row_block (j : ℕ) (k : Fin (2 ^ j)) :
    row j k j = Matrix.single 0 k (1 : ℂ) :=
  lp.single_apply_self _ _ _

theorem row_block_ne (j : ℕ) (k : Fin (2 ^ j)) {l : ℕ} (h : l ≠ j) :
    row j k l = 0 :=
  lp.single_apply_ne _ _ _ h

theorem norm_row (j : ℕ) (k : Fin (2 ^ j)) : ‖row j k‖ = 1 := by
  rw [row, lp.norm_single (by simp), block_single_norm_one]

theorem energy_row (j : ℕ) (k : Fin (2 ^ j)) :
    energy (row j k) = (2 ^ j : ℝ≥0∞)⁻¹ := by
  rw [energy, trace, tsum_eq_single j]
  · change (2 ^ j : ℝ≥0∞)⁻¹ *
        ENNReal.ofReal (Matrix.trace (star (row j k j) * row j k j)).re = _
    simp [Matrix.star_eq_conjTranspose]
  · intro l hl
    change (2 ^ l : ℝ≥0∞)⁻¹ *
        ENNReal.ofReal (Matrix.trace (star (row j k l) * row j k l)).re = _
    simp [row_block_ne j k hl]

theorem row_mul_entry (j : ℕ) (k b : Fin (2 ^ j)) (e : Algebra) :
    (row j k * e) j 0 b = e j k b := by
  change (row j k j * e j) 0 b = _
  simp

theorem diag_re_le_row_norm (j : ℕ) (k : Fin (2 ^ j)) (e : Algebra) :
    ((e j) k k).re ≤ ‖row j k * e‖ := by
  calc
    ((e j) k k).re ≤ ‖e j k k‖ := Complex.re_le_norm _
    _ = ‖(row j k * e) j 0 k‖ := by rw [row_mul_entry]
    _ ≤ ‖(row j k * e) j‖ := block_entry_norm_le j _ 0 k
    _ ≤ ‖row j k * e‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero _ _

end OMA.S_mo_485909

-- Component: MO485909Convergence.lean

open scoped Matrix.Norms.L2Operator Topology ENNReal
open Filter

namespace OMA.S_mo_485909

@[simp] theorem energy_zero : energy (0 : Algebra) = 0 := by
  simp [energy, trace]

theorem sequence_energy_finite (n : ℕ) : energy (sequence n) < ⊤ := by
  unfold sequence
  dsimp only
  split_ifs with h
  · rw [energy_row]
    simp
    positivity
  · simp

theorem sequence_energy_tendsto :
    Tendsto (fun n => energy (sequence n)) atTop (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  have hw : Tendsto (fun j : ℕ => (2 ^ j : ℝ≥0∞)⁻¹) atTop (𝓝 0) := by
    simpa only [ENNReal.inv_pow] using
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
        (r := (2 : ℝ≥0∞)⁻¹) (by norm_num))
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (ENNReal.tendsto_nhds_zero.mp hw ε hε)
  filter_upwards [eventually_sequence_stage_ge J] with n hn
  rcases hn with hz | hj
  · simp [hz]
  · unfold sequence
    dsimp only
    split_ifs with h
    · rw [energy_row]
      exact hJ _ hj
    · simp

theorem sequence_l2Norm_tendsto :
    Tendsto (fun n => l2Norm (sequence n)) atTop (𝓝 0) := by
  have h : Tendsto (fun n => (energy (sequence n)).toReal) atTop (𝓝 (0 : ℝ)) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp sequence_energy_tendsto
  simpa only [Function.comp_def, l2Norm, Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto 0).comp h

noncomputable def cutoff (J : ℕ) : Algebra :=
  ⟨fun j => if j < J then 1 else 1 - Matrix.single 0 0 (1 : ℂ),
    memℓp_infty_iff.mpr ⟨1, by
      rintro _ ⟨j, rfl⟩
      change ‖(if j < J then (1 : Block j) else 1 - Matrix.single 0 0 (1 : ℂ))‖ ≤ 1
      split_ifs
      · simp
      · exact block_compl_norm_le_one j 0⟩⟩

theorem cutoff_isStarProjection (J : ℕ) : IsStarProjection (cutoff J) := by
  have hp (j : ℕ) : IsStarProjection (cutoff J j) := by
    change IsStarProjection (if j < J then (1 : Block j)
      else 1 - Matrix.single 0 0 (1 : ℂ))
    split_ifs
    · exact IsStarProjection.one _
    · exact (block_diag_isStarProjection j 0).one_sub
  rw [isStarProjection_iff']
  constructor
  · apply lp.ext
    funext j
    exact (hp j).isIdempotentElem.eq
  · apply lp.ext
    funext j
    exact (hp j).isSelfAdjoint.star_eq

theorem trace_cutoff_compl (J : ℕ) :
    trace (1 - cutoff J) = ∑' n : ℕ, (2 ^ (n + J) : ℝ≥0∞)⁻¹ := by
  have hterm : trace (1 - cutoff J) =
      ∑' j : ℕ, if j < J then 0 else (2 ^ j : ℝ≥0∞)⁻¹ := by
    apply tsum_congr
    intro j
    change (2 ^ j : ℝ≥0∞)⁻¹ *
      ENNReal.ofReal (Matrix.trace ((1 : Block j) - cutoff J j)).re = _
    by_cases hj : j < J <;> simp [cutoff, hj]
  have hs : (∑ j ∈ Finset.range J,
      if j < J then (0 : ℝ≥0∞) else (2 ^ j : ℝ≥0∞)⁻¹) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    simp [Finset.mem_range.mp hj]
  have ht := Summable.sum_add_tsum_nat_add'
    (f := fun j : ℕ => if j < J then (0 : ℝ≥0∞) else (2 ^ j : ℝ≥0∞)⁻¹)
    (k := J) ENNReal.summable
  rw [hs, zero_add] at ht
  rw [hterm, ← ht]
  apply tsum_congr
  intro n
  simp [Nat.not_lt.mpr (Nat.le_add_left J n)]

theorem trace_cutoff_compl_tendsto :
    Tendsto (fun J => trace (1 - cutoff J)) atTop (𝓝 0) := by
  simp_rw [trace_cutoff_compl]
  exact ENNReal.tendsto_sum_nat_add (fun j : ℕ => (2 ^ j : ℝ≥0∞)⁻¹)
    (by simp [ENNReal.inv_pow])

theorem cutoff_mul_row_zero (J j : ℕ) (k : Fin (2 ^ j)) (hj : J ≤ j) :
    cutoff J * row j k = 0 := by
  apply lp.ext
  funext l
  change cutoff J l * row j k l = 0
  by_cases hl : l = j
  · subst l
    rw [row_block]
    change (if j < J then (1 : Block j) else 1 - Matrix.single 0 0 (1 : ℂ)) *
      Matrix.single 0 k (1 : ℂ) = 0
    rw [if_neg (not_lt.mpr hj)]
    exact block_compl_mul_single j 0 k
  · simp [row_block_ne j k hl]

theorem cutoff_mul_sequence_eventually_zero (J : ℕ) :
    ∀ᶠ n in atTop, cutoff J * sequence n = 0 := by
  filter_upwards [eventually_sequence_stage_ge J] with n hn
  rcases hn with hz | hj
  · simp [hz]
  · unfold sequence
    dsimp only
    split_ifs with h
    · exact cutoff_mul_row_zero J _ _ hj
    · simp

theorem sequence_bilaterallyAlmostUniformlyZero :
    BilaterallyAlmostUniformlyZero sequence := by
  intro ε hε
  have hε' : (0 : ℝ≥0∞) < ENNReal.ofReal ε := ENNReal.ofReal_pos.mpr hε
  obtain ⟨J, hJ⟩ := (trace_cutoff_compl_tendsto.eventually (gt_mem_nhds hε')).exists
  refine ⟨cutoff J, cutoff_isStarProjection J, hJ, ?_⟩
  apply (tendsto_congr' ?_).mpr tendsto_const_nhds
  filter_upwards [cutoff_mul_sequence_eventually_zero J] with n hn
  simp [hn]

end OMA.S_mo_485909

-- Component: MO485909NonAU.lean

open scoped Matrix.Norms.L2Operator Topology ENNReal
open Filter

namespace OMA.S_mo_485909

/-- Small total trace deficit forces a large diagonal entry in every block. -/
theorem exists_large_diagonal (e : Algebra)
    (h : trace (1 - e) < ENNReal.ofReal (1 / 2)) (j : ℕ) :
    ∃ k : Fin (2 ^ j), (1 / 2 : ℝ) < ((e j) k k).re := by
  classical
  have hdim : 0 < (2 : ℝ) ^ j := by positivity
  have hscale : ENNReal.ofReal ((2 : ℝ) ^ j) = (2 : ℝ≥0∞) ^ j := by
    rw [ENNReal.ofReal_pow (by norm_num : 0 ≤ (2 : ℝ))]
    norm_num
  have hterm : (2 ^ j : ℝ≥0∞)⁻¹ * ENNReal.ofReal (Matrix.trace ((1 - e) j)).re
      < ENNReal.ofReal (1 / 2) :=
    lt_of_le_of_lt (ENNReal.le_tsum (f := fun i : ℕ =>
      (2 ^ i : ℝ≥0∞)⁻¹ * ENNReal.ofReal (Matrix.trace ((1 - e) i)).re) j) h
  have hquot : (Matrix.trace ((1 - e) j)).re / (2 : ℝ) ^ j < 1 / 2 := by
    apply (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1 / 2)).mp
    calc
      ENNReal.ofReal ((Matrix.trace ((1 - e) j)).re / (2 : ℝ) ^ j) =
          ENNReal.ofReal (Matrix.trace ((1 - e) j)).re / ENNReal.ofReal ((2 : ℝ) ^ j) :=
        ENNReal.ofReal_div_of_pos hdim
      _ = (2 ^ j : ℝ≥0∞)⁻¹ * ENNReal.ofReal (Matrix.trace ((1 - e) j)).re := by
        rw [hscale, div_eq_mul_inv, mul_comm]
      _ < _ := hterm
  have hdef := (div_lt_iff₀ hdim).mp hquot
  change (Matrix.trace ((1 : Block j) - e j)).re < (1 / 2) * (2 : ℝ) ^ j at hdef
  have hre : ((2 : ℂ) ^ j).re = (2 : ℝ) ^ j := by
    simpa only [Complex.ofReal_pow, Complex.ofReal_ofNat] using Complex.ofReal_re ((2 : ℝ) ^ j)
  have htr : (2 : ℝ) ^ j - (Matrix.trace (e j)).re < (1 / 2) * (2 : ℝ) ^ j := by
    simpa [Matrix.trace_sub, Matrix.trace_one, hre] using hdef
  by_contra! hall
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (2 ^ j))))
    (fun k _ => hall k)
  have hup : (Matrix.trace (e j)).re ≤ (2 : ℝ) ^ j * (1 / 2) := by
    simpa [Matrix.trace, Complex.re_sum] using hsum
  linarith

/-- The argument applies to every bounded projection, with no diagonality assumption. -/
theorem not_almostUniformlyZero_of_row_bound
    (hrow : ∀ j (k : Fin (2 ^ j)) (e : Algebra), ((e j) k k).re ≤ ‖row j k * e‖) :
    ¬ AlmostUniformlyZero sequence := by
  intro hau
  obtain ⟨e, _, he, hlim⟩ := hau (1 / 2) (by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hlim.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨k, hk⟩ := exists_large_diagonal e he N
  have hi := hN (Nat.pair N k.val) (Nat.left_le_pair N k.val)
  have hs : sequence (Nat.pair N k.val) = row N k := by
    unfold sequence
    rw [Nat.unpair_pair]
    exact dif_pos k.isLt
  rw [hs] at hi
  exact (not_lt_of_ge ((hrow N k e).trans hi.le)) hk

theorem sequence_not_almostUniformlyZero : ¬ AlmostUniformlyZero sequence :=
  not_almostUniformlyZero_of_row_bound diag_re_le_row_norm

end OMA.S_mo_485909

-- Component: MO485909Model.lean

open scoped Matrix.Norms.L2Operator Topology ComplexOrder ENNReal
open Filter

namespace OMA.S_mo_485909

def BlockPositive (a : Algebra) : Prop := ∀ j, (a j).PosSemidef

noncomputable def blockMass (a : Algebra) (j : ℕ) : ℝ≥0∞ :=
  (2 ^ j : ℝ≥0∞)⁻¹ * ENNReal.ofReal (a j).trace.re

theorem trace_eq_sum_mass (a : Algebra) : trace a = ∑' j, blockMass a j := rfl

theorem trace_add_positive {a b : Algebra} (ha : BlockPositive a) (hb : BlockPositive b) :
    trace (a + b) = trace a + trace b := by
  rw [trace_eq_sum_mass, trace_eq_sum_mass, trace_eq_sum_mass, ← ENNReal.tsum_add]
  congr 1
  funext j
  change _ * ENNReal.ofReal ((a j + b j).trace.re) = _ * _ + _ * _
  rw [Matrix.trace_add, Complex.add_re, ENNReal.ofReal_add
    (Complex.nonneg_iff.mp (ha j).trace_nonneg).1
    (Complex.nonneg_iff.mp (hb j).trace_nonneg).1, mul_add]

theorem trace_star_mul_eq_mul_star (a : Algebra) : trace (star a * a) = trace (a * star a) := by
  unfold trace
  congr 1
  funext j
  change _ * ENNReal.ofReal (star (a j) * a j).trace.re =
    _ * ENNReal.ofReal (a j * star (a j)).trace.re
  rw [Matrix.trace_mul_comm]

theorem trace_zero_iff_of_positive {a : Algebra} (ha : BlockPositive a) :
    trace a = 0 ↔ a = 0 := by
  constructor
  · intro h
    have hj := ENNReal.tsum_eq_zero.mp h
    apply lp.ext
    funext j
    apply (ha j).trace_eq_zero_iff.mp
    apply Complex.ext
    · have hz : ENNReal.ofReal (a j).trace.re = 0 := by
        rcases mul_eq_zero.mp (hj j) with hz | hz
        · simp at hz
        · exact hz
      exact le_antisymm (ENNReal.ofReal_eq_zero.mp hz) (Complex.nonneg_iff.mp (ha j).trace_nonneg).1
    · exact (Complex.nonneg_iff.mp (ha j).trace_nonneg).2.symm
  · rintro rfl
    simp [trace]

/-- Central truncations of a bounded family to finitely many matrix summands. -/
noncomputable def truncateBlocks (F : Finset ℕ) (a : Algebra) : Algebra :=
  ⟨fun j => if j ∈ F then a j else 0, memℓp_infty ⟨‖a‖, by
    rintro _ ⟨j, rfl⟩
    by_cases hj : j ∈ F
    · simpa [hj] using lp.norm_apply_le_norm ENNReal.top_ne_zero a j
    · simp [hj]⟩⟩

@[simp] theorem truncateBlocks_apply (F : Finset ℕ) (a : Algebra) (j : ℕ) :
    truncateBlocks F a j = if j ∈ F then a j else 0 := rfl

theorem trace_truncateBlocks (F : Finset ℕ) (a : Algebra) :
    trace (truncateBlocks F a) = ∑ j ∈ F, blockMass a j := by
  rw [trace_eq_sum_mass, tsum_eq_sum (s := F)]
  · apply Finset.sum_congr rfl
    intro j hj
    simp [blockMass, hj]
  · intro j hj
    simp [blockMass, hj]

theorem trace_truncateBlocks_finite (F : Finset ℕ) (a : Algebra) :
    trace (truncateBlocks F a) < ⊤ := by
  rw [trace_truncateBlocks, ENNReal.sum_lt_top]
  intro j _
  dsimp [blockMass]
  finiteness

theorem trace_eq_iSup_truncateBlocks (a : Algebra) :
    trace a = ⨆ F : Finset ℕ, trace (truncateBlocks F a) := by
  simp_rw [trace_truncateBlocks]
  exact ENNReal.tsum_eq_iSup_sum

theorem truncateBlocks_positive {a : Algebra} (ha : BlockPositive a) (F : Finset ℕ) :
    BlockPositive (truncateBlocks F a) ∧ BlockPositive (a - truncateBlocks F a) := by
  constructor <;> intro j
  · by_cases hj : j ∈ F <;> simp [hj, ha j, Matrix.PosSemidef.zero]
  · change (a j - truncateBlocks F a j).PosSemidef
    by_cases hj : j ∈ F <;> simp [hj, ha j, Matrix.PosSemidef.zero]

/-- Normality test for arbitrary directed nets. Positive increasing strong limits have
increasing block trace and converge on every diagonal matrix coefficient. -/
theorem trace_normal_blockNet {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    (a : ι → Algebra) (b : Algebra)
    (hmono : ∀ j, Monotone fun i => ((a i) j).trace.re)
    (hcoeff : ∀ j (k : Fin (2 ^ j)),
      Tendsto (fun i => (((a i) j) k k).re) atTop (𝓝 ((b j) k k).re)) :
    trace b = ⨆ i, trace (a i) := by
  have htr (j : ℕ) : Tendsto (fun i => ((a i) j).trace.re) atTop (𝓝 (b j).trace.re) := by
    simpa [Matrix.trace, Complex.re_sum] using
      (tendsto_finsetSum Finset.univ (fun k _ => hcoeff j k))
  have hmass (j : ℕ) : Tendsto (fun i => blockMass (a i) j) atTop (𝓝 (blockMass b j)) := by
    exact ENNReal.Tendsto.const_mul (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (htr j))
      (Or.inr (by simp))
  apply le_antisymm
  · rw [trace_eq_sum_mass, ENNReal.tsum_eq_iSup_sum]
    apply iSup_le
    intro F
    apply le_of_tendsto' (tendsto_finsetSum F (fun j _ => hmass j))
    intro i
    exact (ENNReal.sum_le_tsum F).trans (le_iSup (fun i => trace (a i)) i)
  · apply iSup_le
    intro i
    apply ENNReal.tsum_le_tsum
    intro j
    simpa only [mul_comm] using
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal ((hmono j).ge_of_tendsto (htr j) i))
        ((2 ^ j : ℝ≥0∞)⁻¹))

noncomputable abbrev ModelFiber (j : ℕ) := EuclideanSpace ℂ (Fin (2 ^ j))
noncomputable abbrev ModelHilbert := lp ModelFiber 2

noncomputable abbrev fiberEquiv (j : ℕ) :=
  Matrix.toEuclideanCLM (n := Fin (2 ^ j)) (𝕜 := ℂ)

noncomputable def blockAction (a : Algebra) : ModelHilbert →L[ℂ] ModelHilbert :=
  lp.mapCLM 2 (fun j => (fiberEquiv j) (a j)) (norm_nonneg a)
    (fun j => lp.norm_apply_le_norm ENNReal.top_ne_zero a j)

@[simp] theorem blockAction_apply (a : Algebra) (x : ModelHilbert) (j : ℕ) :
    (blockAction a x) j = (fiberEquiv j) (a j) (x j) := rfl

noncomputable def fiberCut (j : ℕ) : ModelHilbert →L[ℂ] ModelHilbert :=
  (lp.singleContinuousLinearMap ℂ ModelFiber 2 j).comp (lp.evalCLM ℂ ModelFiber 2 j)

@[simp] theorem fiberCut_apply (j : ℕ) (x : ModelHilbert) :
    fiberCut j x = lp.single 2 j (x j) := rfl

theorem fiberCut_selfAdjoint (j : ℕ) : star (fiberCut j) = fiberCut j := by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).2
  intro x y
  simp [lp.inner_single_left, lp.inner_single_right]

/-- Concrete von Neumann algebra on the Hilbert orthogonal sum. -/
noncomputable def operatorModel : VonNeumannAlgebra ModelHilbert where
  toStarSubalgebra := StarSubalgebra.centralizer ℂ (Set.range fiberCut)
  centralizer_centralizer' := Set.centralizer_centralizer_centralizer _

theorem fiberCut_commutes (a : Algebra) (j : ℕ) :
    fiberCut j * blockAction a = blockAction a * fiberCut j := by
  apply ContinuousLinearMap.ext
  intro x
  apply lp.ext
  funext i
  change lp.single (E := ModelFiber) 2 j ((fiberEquiv j) (a j) (x j)) i =
    (fiberEquiv i) (a i) (lp.single (E := ModelFiber) 2 j (x j) i)
  by_cases h : i = j
  · subst i
    rw [lp.single_apply_self, lp.single_apply_self]
  · simp [lp.single_apply_ne, h]

theorem blockAction_mem (a : Algebra) : blockAction a ∈ operatorModel := by
  apply (StarSubalgebra.mem_centralizer_iff ℂ).2
  rintro _ ⟨j, rfl⟩
  exact ⟨fiberCut_commutes a j, by simpa [fiberCut_selfAdjoint] using fiberCut_commutes a j⟩

noncomputable def fiberCompression (T : ModelHilbert →L[ℂ] ModelHilbert) (j : ℕ) :
    ModelFiber j →L[ℂ] ModelFiber j :=
  (lp.evalCLM ℂ ModelFiber 2 j).comp (T.comp (lp.singleContinuousLinearMap ℂ ModelFiber 2 j))

theorem fiberCompression_norm_le (T : ModelHilbert →L[ℂ] ModelHilbert) (j : ℕ) :
    ‖fiberCompression T j‖ ≤ ‖T‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  change ‖(T (lp.single 2 j v)) j‖ ≤ _
  calc
    _ ≤ ‖T (lp.single 2 j v)‖ := lp.norm_apply_le_norm (by norm_num) _ _
    _ ≤ ‖T‖ * ‖lp.single 2 j v‖ := T.le_opNorm _
    _ = _ := by rw [lp.norm_single (by norm_num)]

noncomputable def compressionFamily (T : ModelHilbert →L[ℂ] ModelHilbert) : Algebra :=
  ⟨fun j ↦ (fiberEquiv j).symm (fiberCompression T j), memℓp_infty ⟨‖T‖, by
    rintro _ ⟨j, rfl⟩
    change ‖(fiberEquiv j) ((fiberEquiv j).symm (fiberCompression T j))‖ ≤ _
    simpa using fiberCompression_norm_le T j⟩⟩

theorem compressionFamily_blockAction (a : Algebra) : compressionFamily (blockAction a) = a := by
  apply lp.ext
  funext j
  apply (fiberEquiv j).injective
  change (fiberEquiv j) ((fiberEquiv j).symm (fiberCompression (blockAction a) j)) = _
  rw [StarAlgEquiv.apply_symm_apply]
  apply ContinuousLinearMap.ext
  intro v
  change (fiberEquiv j) (a j) ((lp.single 2 j v) j) = _
  rw [lp.single_apply_self]
  rfl

theorem blockAction_compressionFamily {T : ModelHilbert →L[ℂ] ModelHilbert}
    (hT : T ∈ operatorModel) : blockAction (compressionFamily T) = T := by
  apply ContinuousLinearMap.ext
  intro x
  apply lp.ext
  funext j
  have hc := ((StarSubalgebra.mem_centralizer_iff ℂ).mp hT (fiberCut j) ⟨j, rfl⟩).1
  have he := congrArg (fun S : ModelHilbert →L[ℂ] ModelHilbert => (S x) j) hc
  change (lp.single 2 j ((T x) j)) j = (T (lp.single 2 j (x j))) j at he
  rw [lp.single_apply_self] at he
  change (fiberEquiv j) ((fiberEquiv j).symm (fiberCompression T j)) (x j) = _
  rw [StarAlgEquiv.apply_symm_apply]
  exact he.symm

theorem blockAction_range : Set.range blockAction = (operatorModel : Set _) := by
  ext T
  constructor
  · rintro ⟨a, rfl⟩
    exact blockAction_mem a
  · intro h
    exact ⟨compressionFamily T, blockAction_compressionFamily h⟩

theorem blockAction_norm (a : Algebra) : ‖blockAction a‖ = ‖a‖ := by
  apply le_antisymm
  · exact lp.norm_mapCLM_le _ _ _ _
  · apply lp.norm_le_of_forall_le (norm_nonneg _)
    intro j
    have h := congrArg (fun z : Algebra => z j) (compressionFamily_blockAction a)
    rw [← h, Matrix.cstar_norm_def]
    change ‖(fiberEquiv j) ((fiberEquiv j).symm (fiberCompression (blockAction a) j))‖ ≤ _
    rw [StarAlgEquiv.apply_symm_apply]
    exact fiberCompression_norm_le _ _

theorem blockAction_mul (a b : Algebra) :
    blockAction (a * b) = blockAction a * blockAction b := by
  apply ContinuousLinearMap.ext
  intro x
  apply lp.ext
  funext j
  change (fiberEquiv j) (a j * b j) (x j) =
    (fiberEquiv j) (a j) ((fiberEquiv j) (b j) (x j))
  rw [map_mul]
  rfl

theorem blockAction_star (a : Algebra) : blockAction (star a) = star (blockAction a) := by
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).2
  intro x y
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  congr 1
  funext j
  change inner ℂ ((fiberEquiv j) (star (a j)) (x j)) (y j) =
    inner ℂ (x j) ((fiberEquiv j) (a j) (y j))
  rw [map_star]
  exact ContinuousLinearMap.adjoint_inner_left _ _ _

theorem trace_smul_positive (a : Algebra) (t : ℝ) (ht : 0 ≤ t) :
    trace ((t : ℂ) • a) = ENNReal.ofReal t * trace a := by
  rw [trace_eq_sum_mass, trace_eq_sum_mass, ← ENNReal.tsum_mul_left]
  congr 1
  funext j
  change _ * ENNReal.ofReal (((t : ℂ) • a j).trace.re) = _ * (_ * _)
  rw [Matrix.trace_smul]
  simp only [smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, ENNReal.ofReal_mul ht]
  ac_rfl

/-- Strong-operator convergence and increasing Loewner order imply the normality identity
for the weighted trace. The index type can be any nonempty directed preorder. -/
theorem trace_normal_strong {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    (a : ι → Algebra) (b : Algebra)
    (hmono : ∀ i l, i ≤ l → BlockPositive (a l - a i))
    (hSOT : ∀ x : ModelHilbert, Tendsto (fun i => blockAction (a i) x) atTop
      (𝓝 (blockAction b x))) : trace b = ⨆ i, trace (a i) := by
  apply trace_normal_blockNet
  · intro j i l hil
    have hp := Complex.nonneg_iff.mp ((hmono i l hil j).trace_nonneg)
    change 0 ≤ ((a l j - a i j).trace).re ∧ _ at hp
    simpa [Matrix.trace_sub] using hp.1
  · intro j k
    let v : ModelFiber j := WithLp.toLp 2 (Pi.single k (1 : ℂ))
    let x : ModelHilbert := lp.single 2 j v
    have hc : Continuous (fun y : ModelHilbert => ((y j) k).re) :=
      Complex.continuous_re.comp ((PiLp.continuous_apply _ _ k).comp
        (lp.evalCLM ℂ ModelFiber 2 j).continuous)
    have hdiag (c : Algebra) : (((blockAction c x) j) k).re = ((c j) k k).re := by
      change (((fiberEquiv j) (c j) ((lp.single 2 j v) j)) k).re = _
      rw [lp.single_apply_self]
      simp [fiberEquiv, v]
    have hl := hc.continuousAt.tendsto.comp (hSOT x)
    change Tendsto (fun i => (((blockAction (a i) x) j) k).re) atTop
      (𝓝 (((blockAction b x) j) k).re) at hl
    simp_rw [hdiag] at hl
    exact hl

theorem blockAction_one : blockAction 1 = 1 := by
  apply ContinuousLinearMap.ext
  intro x
  apply lp.ext
  funext j
  change (fiberEquiv j) (1 : Block j) (x j) = x j
  simp

theorem blockAction_add (a b : Algebra) :
    blockAction (a + b) = blockAction a + blockAction b := by
  apply ContinuousLinearMap.ext
  intro x
  apply lp.ext
  funext j
  change (fiberEquiv j) (a j + b j) (x j) = _
  rw [map_add]
  rfl

theorem blockAction_sub (a b : Algebra) :
    blockAction (a - b) = blockAction a - blockAction b := by
  apply ContinuousLinearMap.ext
  intro x
  apply lp.ext
  funext j
  change (fiberEquiv j) (a j - b j) (x j) = _
  rw [map_sub]
  rfl

theorem blockAction_smul (c : ℂ) (a : Algebra) : blockAction (c • a) = c • blockAction a := by
  apply ContinuousLinearMap.ext
  intro x
  apply lp.ext
  funext j
  change (fiberEquiv j) (c • a j) (x j) = _
  rw [map_smul]
  rfl

theorem single_adjoint_eq_eval (j : ℕ) :
    (lp.singleContinuousLinearMap ℂ ModelFiber 2 j).adjoint = lp.evalCLM ℂ ModelFiber 2 j := by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).2
  intro x v
  change inner ℂ (x j) v = inner ℂ x (lp.single 2 j v)
  rw [lp.inner_single_right]

open scoped MatrixOrder in
theorem blockPositive_iff_operatorPositive (a : Algebra) :
    BlockPositive a ↔ (blockAction a).IsPositive := by
  constructor
  · intro ha
    choose y hy using fun j => CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (ha j).nonneg
    let b : Algebra := ⟨y, memℓp_infty ⟨‖a‖ + 1, by
      rintro _ ⟨j, rfl⟩
      have hn := lp.norm_apply_le_norm ENNReal.top_ne_zero a j
      rw [hy j, CStarRing.norm_star_mul_self] at hn
      nlinarith [norm_nonneg a, sq_nonneg (‖y j‖ - 1)]⟩⟩
    have hab : a = star b * b := lp.ext (funext hy)
    rw [hab, blockAction_mul, blockAction_star]
    exact ContinuousLinearMap.isPositive_adjoint_comp_self _
  · intro ha j
    have hc := ha.adjoint_conj (lp.singleContinuousLinearMap ℂ ModelFiber 2 j)
    rw [single_adjoint_eq_eval] at hc
    have hcomp : (fiberCompression (blockAction a) j).IsPositive := hc
    have haction : fiberCompression (blockAction a) j = (fiberEquiv j) (a j) := by
      apply ContinuousLinearMap.ext
      intro v
      change (fiberEquiv j) (a j) ((lp.single 2 j v) j) = _
      rw [lp.single_apply_self]
    rw [haction] at hcomp
    obtain ⟨y, hy⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp
      ((ContinuousLinearMap.nonneg_iff_isPositive _).mpr hcomp)
    have he : a j = star ((fiberEquiv j).symm y) * (fiberEquiv j).symm y := calc
      a j = (fiberEquiv j).symm ((fiberEquiv j) (a j)) :=
        ((fiberEquiv j).symm_apply_apply _).symm
      _ = (fiberEquiv j).symm (star y * y) := congrArg (fun z => (fiberEquiv j).symm z) hy
      _ = (fiberEquiv j).symm (star y) * (fiberEquiv j).symm y :=
        (fiberEquiv j).symm.map_mul' _ _
      _ = _ := congrArg (fun z : Block j => z * (fiberEquiv j).symm y)
        ((fiberEquiv j).symm.map_star' y)
    rw [he]
    exact Matrix.posSemidef_conjTranspose_mul_self _

theorem trace_normal_operatorNet {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    (a : ι → Algebra) (b : Algebra) (hmono : Monotone (fun i => blockAction (a i)))
    (hSOT : ∀ x : ModelHilbert, Tendsto (fun i => blockAction (a i) x) atTop
      (𝓝 (blockAction b x))) : trace b = ⨆ i, trace (a i) := by
  apply trace_normal_strong a b _ hSOT
  intro i l hil
  rw [blockPositive_iff_operatorPositive, blockAction_sub]
  exact (ContinuousLinearMap.nonneg_iff_isPositive _).mp (sub_nonneg.mpr (hmono hil))

/-- The explicit concrete von Neumann realization and the faithful normal semifinite
trace laws for the algebra used in the counterexample. The directed-net test is in
the Loewner order and the genuine strong operator topology of the representation. -/
structure ModelCertificate : Prop where
  image : Set.range blockAction = (operatorModel : Set _)
  injective : Function.Injective blockAction
  opNorm (a : Algebra) : ‖blockAction a‖ = ‖a‖
  unit : blockAction 1 = 1
  add (a b : Algebra) : blockAction (a + b) = blockAction a + blockAction b
  smul (c : ℂ) (a : Algebra) : blockAction (c • a) = c • blockAction a
  mul (a b : Algebra) : blockAction (a * b) = blockAction a * blockAction b
  adjoint (a : Algebra) : blockAction (star a) = star (blockAction a)
  positive (a : Algebra) : BlockPositive a ↔ (blockAction a).IsPositive
  additive {a b : Algebra} : BlockPositive a → BlockPositive b → trace (a+b) = trace a + trace b
  homogeneous (a : Algebra) (t : ℝ) : 0 ≤ t → trace ((t : ℂ) • a) = ENNReal.ofReal t * trace a
  tracial (a : Algebra) : trace (star a * a) = trace (a * star a)
  faithful {a : Algebra} : BlockPositive a → (trace a = 0 ↔ a = 0)
  normal {ι : Type} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι] (a : ι → Algebra)
    (b : Algebra) : Monotone (fun i => blockAction (a i)) →
      (∀ x : ModelHilbert, Tendsto (fun i => blockAction (a i) x) atTop
        (𝓝 (blockAction b x))) → trace b = ⨆ i, trace (a i)
  semifinite (a : Algebra) : BlockPositive a →
    (∀ F : Finset ℕ, BlockPositive (truncateBlocks F a) ∧
      BlockPositive (a - truncateBlocks F a) ∧ trace (truncateBlocks F a) < ⊤) ∧
      trace a = ⨆ F : Finset ℕ, trace (truncateBlocks F a)

theorem modelCertificate : ModelCertificate where
  image := blockAction_range
  injective := Function.LeftInverse.injective compressionFamily_blockAction
  opNorm := blockAction_norm
  unit := blockAction_one
  add := blockAction_add
  smul := blockAction_smul
  mul := blockAction_mul
  adjoint := blockAction_star
  positive := blockPositive_iff_operatorPositive
  additive := trace_add_positive
  homogeneous := trace_smul_positive
  tracial := trace_star_mul_eq_mul_star
  faithful := trace_zero_iff_of_positive
  normal := trace_normal_operatorNet
  semifinite a ha := ⟨fun F => ⟨(truncateBlocks_positive ha F).1,
    (truncateBlocks_positive ha F).2, trace_truncateBlocks_finite F a⟩,
    trace_eq_iSup_truncateBlocks a⟩

end OMA.S_mo_485909

-- Component: MO485909Main.lean

open scoped Matrix.Norms.L2Operator Topology ENNReal
open Filter

namespace OMA.S_mo_485909

/-- A complete counterexample, together with its actual von Neumann model
and faithful normal semifinite trace certificate. -/
theorem certified_counterexample : ModelCertificate ∧
    ∃ x : ℕ → Algebra,
      (∀ n, energy (x n) < ⊤) ∧
      Tendsto (fun n => l2Norm (x n)) atTop (𝓝 0) ∧
      BilaterallyAlmostUniformlyZero x ∧ ¬ AlmostUniformlyZero x := by
  exact ⟨modelCertificate, sequence, sequence_energy_finite, sequence_l2Norm_tendsto,
    sequence_bilaterallyAlmostUniformlyZero, sequence_not_almostUniformlyZero⟩

theorem full_counterexample :
    ∃ x : ℕ → Algebra,
      (∀ n, energy (x n) < ⊤) ∧
      Tendsto (fun n => l2Norm (x n)) atTop (𝓝 0) ∧
      BilaterallyAlmostUniformlyZero x ∧ ¬ AlmostUniformlyZero x :=
  certified_counterexample.2


end OMA.S_mo_485909

theorem OMA.solution : type_of% @OMA.S_mo_485909.main := by
  exact OMA.S_mo_485909.full_counterexample
