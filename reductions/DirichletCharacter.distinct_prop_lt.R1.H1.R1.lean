import OMAReductions.R_DirichletCharacter_distinct_prop_lt_R1
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Separate the arithmetic spectral estimate, the real Fourier-grid overlap estimate, and
endpoint zero counting. The same concrete tapered Fourier vectors occur in both spectral and
overlap hypotheses; no choice of unrelated Gram matrices is allowed. The finite pinching,
three-point defect, exceptional-block count, and error absorption are proved here. -/

namespace OMA.R_DirichletCharacter_distinct_prop_lt_R1_H1_R1

open ZetaZeros Filter Classical Set Matrix Unitary MeasureTheory
open scoped BigOperators ComplexOrder Matrix

theorem clip_lower {value : ℝ} (upper : value ≤ 3) :
    let clip := fun value : ℝ => if value ≤ 2 then (value - 1) ^ 2 else 2 * value - 3
    (3 / 4 : ℝ) * (value - 1) ^ 2 ≤ clip value := by
  intro clip
  unfold clip
  split_ifs with cutoff
  · nlinarith [sq_nonneg (value - 1)]
  · have factor : 0 ≤ 3 * value - 5 := by linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr upper) factor]

theorem shifted_trace {index : Type*} [Fintype index] [DecidableEq index]
    (gram : Matrix index index ℂ) (hermitian : gram.IsHermitian) :
    ((gram - 1) * (gram - 1)).trace.re = ∑ col, (hermitian.eigenvalues col - 1) ^ 2 := by
  let rotate := conjStarAlgAut ℂ _ hermitian.eigenvectorUnitary
  have spectral : gram = rotate (diagonal fun col => (hermitian.eigenvalues col : ℂ)) :=
    hermitian.spectral_theorem
  have shift : gram - 1 = rotate (diagonal fun col => ((hermitian.eigenvalues col - 1 : ℝ) : ℂ)) := by
    calc
      gram - 1 = rotate ((diagonal fun col => (hermitian.eigenvalues col : ℂ)) - 1) := by
        rw [map_sub, map_one, ← spectral]
      _ = _ := by
        congr 1
        conv_lhs => rw [← diagonal_one, diagonal_sub]
        simp
  rw [shift, ← map_mul]
  dsimp only [rotate]
  rw [conjStarAlgAut_apply, trace_mul_cycle, coe_star_mul_self, one_mul,
    diagonal_mul_diagonal', trace_diagonal]
  simp [pow_two]

theorem trace_norm_squares {index : Type*} [Fintype index]
    (gram : Matrix index index ℂ) (hermitian : gram.IsHermitian) :
    (gram * gram).trace.re = ∑ row, ∑ col, ‖gram row col‖ ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro row _
  apply Finset.sum_congr rfl
  intro col _
  rw [← hermitian.apply col row]
  simp [Complex.mul_conj, Complex.sq_norm]

theorem three_point_defect (gram : Matrix (Fin 3) (Fin 3) ℂ)
    (positive : gram.PosSemidef) (trace_bound : gram.trace.re ≤ 3) :
    let clip := fun value : ℝ => if value ≤ 2 then (value - 1) ^ 2 else 2 * value - 3
    (3 / 2 : ℝ) * (‖gram 0 1‖ ^ 2 + ‖gram 1 2‖ ^ 2 + ‖gram 0 2‖ ^ 2) ≤
      ∑ col, clip (positive.1.eigenvalues col) := by
  intro clip
  have total : (∑ col, positive.1.eigenvalues col) = gram.trace.re := by
    simpa using congrArg Complex.re positive.1.trace_eq_sum_eigenvalues.symm
  have upper (col : Fin 3) : positive.1.eigenvalues col ≤ 3 := by
    have one_le_total := Finset.single_le_sum (f := positive.1.eigenvalues)
      (fun other _ => positive.eigenvalues_nonneg other) (Finset.mem_univ col)
    exact one_le_total.trans (total ▸ trace_bound)
  have entries : (∑ col, (positive.1.eigenvalues col - 1) ^ 2) =
      ∑ row, ∑ col, ‖(gram - 1) row col‖ ^ 2 :=
    (shifted_trace gram positive.1).symm.trans
      (trace_norm_squares (gram - 1) (positive.1.sub isHermitian_one))
  have mirror (row col : Fin 3) : ‖gram col row‖ = ‖gram row col‖ := by
    rw [← positive.1.apply col row, norm_star]
  have twice : 2 * (‖gram 0 1‖ ^ 2 + ‖gram 1 2‖ ^ 2 + ‖gram 0 2‖ ^ 2) ≤
      ∑ col, (positive.1.eigenvalues col - 1) ^ 2 := by
    rw [entries]
    simp only [Fin.sum_univ_three, Matrix.sub_apply, Matrix.one_apply]
    norm_num [show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide,
      show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
    rw [mirror 0 1, mirror 0 2, mirror 1 2]
    nlinarith [sq_nonneg ‖gram 0 0 - 1‖, sq_nonneg ‖gram 1 1 - 1‖,
      sq_nonneg ‖gram 2 2 - 1‖]
  have clipped : (3 / 4 : ℝ) * (∑ col, (positive.1.eigenvalues col - 1) ^ 2) ≤
      ∑ col, clip (positive.1.eigenvalues col) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun col _ => clip_lower (upper col)
  linarith

theorem triple_count {point : Type*} (roots simple : Finset point) (subset : simple ⊆ roots)
    (multiplicity : point → ℕ) (marked : ∀ root ∈ simple, multiplicity root = 1)
    (height : point → ℝ) {count : ℕ} (coordinates : Fin count → Fin 3 → ℝ)
    (contained : ∀ block col, coordinates block col ∈ simple.image height)
    (distinct : Function.Injective (fun pair : Fin count × Fin 3 => coordinates pair.1 pair.2)) :
    3 * count ≤ ∑ root ∈ roots, multiplicity root := by
  classical
  let embed : Fin count × Fin 3 → ↥(simple.image height) :=
    fun pair => ⟨coordinates pair.1 pair.2, contained pair.1 pair.2⟩
  have injective : Function.Injective embed := fun _ _ equal => distinct (congrArg Subtype.val equal)
  have card_bound : 3 * count ≤ (simple.image height).card := by
    simpa [Nat.mul_comm] using Fintype.card_le_of_injective embed injective
  have weight : simple.card = ∑ root ∈ simple, multiplicity root := calc
    simple.card = ∑ _root ∈ simple, 1 := by simp
    _ = _ := Finset.sum_congr rfl fun root member => (marked root member).symm
  calc
    3 * count ≤ (simple.image height).card := card_bound
    _ ≤ simple.card := Finset.card_image_le
    _ = _ := weight
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg subset fun _ _ _ => Nat.zero_le _


theorem clip_nonneg (value : ℝ) :
    let clip := fun value : ℝ => if value ≤ 2 then (value - 1) ^ 2 else 2 * value - 3
    0 ≤ clip value := by
  intro clip
  unfold clip
  split_ifs with cutoff
  · exact sq_nonneg _
  · linarith

theorem supporting_line (center value : ℝ) :
    let clip := fun value : ℝ => if value ≤ 2 then (value - 1) ^ 2 else 2 * value - 3
    clip center + (if center ≤ 2 then 2 * (center - 1) else 2) * (value - center) ≤ clip value := by
  intro clip
  by_cases center_cut : center ≤ 2 <;> by_cases value_cut : value ≤ 2
  · simp only [clip, if_pos center_cut, if_pos value_cut]
    nlinarith [sq_nonneg (value - center)]
  · simp only [clip, if_pos center_cut, if_neg value_cut]
    have tail : 0 ≤ value - 2 := by linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr center_cut) tail, sq_nonneg (2 - center)]
  · simp only [clip, if_neg center_cut, if_pos value_cut]
    nlinarith [sq_nonneg (value - 2)]
  · simp only [clip, if_neg center_cut, if_neg value_cut]
    linarith

theorem substochastic_clip {rows cols : Type*} [Fintype rows] [Fintype cols]
    (weight : rows → cols → ℝ) (coarse : rows → ℝ) (fine : cols → ℝ)
    (nonnegative : ∀ row col, 0 ≤ weight row col)
    (row_sum : ∀ row, ∑ col, weight row col = 1)
    (col_sum : ∀ col, ∑ row, weight row col ≤ 1)
    (moment : ∀ row, ∑ col, weight row col * fine col = coarse row) :
    let clip := fun value : ℝ => if value ≤ 2 then (value - 1) ^ 2 else 2 * value - 3
    ∑ row, clip (coarse row) ≤ ∑ col, clip (fine col) := by
  intro clip
  have per_row (row : rows) : clip (coarse row) ≤ ∑ col, weight row col * clip (fine col) := by
    let slope := if coarse row ≤ 2 then 2 * (coarse row - 1) else 2
    have tangent : (∑ col, weight row col * (clip (coarse row) + slope * (fine col - coarse row))) =
        clip (coarse row) := calc
      _ = ∑ col, (weight row col * (clip (coarse row) - slope * coarse row) +
        (weight row col * fine col) * slope) := Finset.sum_congr rfl fun col _ => by ring
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, row_sum, moment]
        ring
    rw [← tangent]
    exact Finset.sum_le_sum fun col _ =>
      mul_le_mul_of_nonneg_left (supporting_line (coarse row) (fine col)) (nonnegative row col)
  calc
    ∑ row, clip (coarse row) ≤ ∑ row, ∑ col, weight row col * clip (fine col) :=
      Finset.sum_le_sum fun row _ => per_row row
    _ = ∑ col, (∑ row, weight row col) * clip (fine col) := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ ≤ _ := Finset.sum_le_sum fun col _ => by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (col_sum col) (clip_nonneg (fine col))

theorem row_square_sum {rows cols : Type*} [Fintype cols] (frame : Matrix rows cols ℂ) (row : rows) :
    ((frame * frameᴴ) row row).re = ∑ col, ‖frame row col‖ ^ 2 := by
  rw [Matrix.mul_apply, Complex.re_sum]
  exact Finset.sum_congr rfl fun col _ => by
    simp [Matrix.conjTranspose_apply, Complex.mul_conj, Complex.sq_norm]

theorem col_square_sum {rows cols : Type*} [Fintype rows] (frame : Matrix rows cols ℂ) (col : cols) :
    ((frameᴴ * frame) col col).re = ∑ row, ‖frame row col‖ ^ 2 := by
  rw [Matrix.mul_apply, Complex.re_sum]
  exact Finset.sum_congr rfl fun row _ => by
    rw [Matrix.conjTranspose_apply, mul_comm]
    simp [Complex.mul_conj, Complex.sq_norm]

theorem diagonal_moment {rows cols : Type*} [Fintype cols] [DecidableEq cols]
    (frame : Matrix rows cols ℂ) (value : cols → ℝ) (row : rows) :
    ((frame * diagonal (fun col => (value col : ℂ)) * frameᴴ) row row).re =
      ∑ col, ‖frame row col‖ ^ 2 * value col := by
  rw [Matrix.mul_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro col _
  rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
  have swap : frame row col * (value col : ℂ) * star (frame row col) =
      (frame row col * star (frame row col)) * (value col : ℂ) := by ring
  rw [swap]
  simp [Complex.mul_conj, Complex.sq_norm]

theorem restrict_frame {ambient spectral localIdx : Type*} [Fintype spectral]
    (frame : Matrix ambient spectral ℂ) (select : localIdx → ambient) :
    (frame * frameᴴ).submatrix select select =
      frame.submatrix select id * (frame.submatrix select id)ᴴ := by
  ext row col
  simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, id_eq]

theorem restrict_scaled_frame {ambient spectral localIdx : Type*} [Fintype spectral] [DecidableEq spectral]
    (frame : Matrix ambient spectral ℂ) (scale : spectral → ℂ) (select : localIdx → ambient) :
    (frame * diagonal scale * frameᴴ).submatrix select select =
      frame.submatrix select id * diagonal scale * (frame.submatrix select id)ᴴ := by
  ext row col
  simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, id_eq]

theorem spectral_factor {axis : Type*} [Fintype axis] [DecidableEq axis]
    (gram : Matrix axis axis ℂ) (hermitian : gram.IsHermitian) :
    gram = (hermitian.eigenvectorUnitary : Matrix axis axis ℂ) *
      diagonal (fun col => (hermitian.eigenvalues col : ℂ)) *
      (hermitian.eigenvectorUnitary : Matrix axis axis ℂ)ᴴ := by
  simpa [conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using hermitian.spectral_theorem

set_option maxHeartbeats 1200000 in
theorem disjoint_pinching {ambient groups members : Type*}
    [Fintype ambient] [DecidableEq ambient] [Fintype groups] [Fintype members] [DecidableEq members]
    (gram : Matrix ambient ambient ℂ) (hermitian : gram.IsHermitian) (select : groups → members → ambient)
    (disjoint : Function.Injective (fun pair : groups × members => select pair.1 pair.2)) :
    let clip := fun value : ℝ => if value ≤ 2 then (value - 1) ^ 2 else 2 * value - 3
    (∑ block, ∑ member, clip ((hermitian.submatrix (select block)).eigenvalues member)) ≤
      ∑ col, clip (hermitian.eigenvalues col) := by
  intro clip
  classical
  let basis : Matrix ambient ambient ℂ := hermitian.eigenvectorUnitary
  let fine := fun col => (hermitian.eigenvalues col : ℂ)
  let localBasis (block : groups) : Matrix members members ℂ :=
    (hermitian.submatrix (select block)).eigenvectorUnitary
  let coarse (block : groups) (member : members) := ((hermitian.submatrix (select block)).eigenvalues member : ℂ)
  let cut (block : groups) := basis.submatrix (select block) id
  let rotate (block : groups) := (localBasis block)ᴴ * cut block
  let weight (pair : groups × members) (col : ambient) := ‖rotate pair.1 pair.2 col‖ ^ 2
  let pick (pair : groups × members) := select pair.1 pair.2
  have global_left : basisᴴ * basis = 1 := coe_star_mul_self hermitian.eigenvectorUnitary
  have global_right : basis * basisᴴ = 1 := coe_mul_star_self hermitian.eigenvectorUnitary
  have local_left (block : groups) : (localBasis block)ᴴ * localBasis block = 1 :=
    coe_star_mul_self (hermitian.submatrix (select block)).eigenvectorUnitary
  have local_right (block : groups) : localBasis block * (localBasis block)ᴴ = 1 :=
    coe_mul_star_self (hermitian.submatrix (select block)).eigenvectorUnitary
  have row_gram (block : groups) : rotate block * (rotate block)ᴴ = 1 := by
    have inj : Function.Injective (select block) := fun left right equal =>
      congrArg Prod.snd (disjoint (a₁ := (block, left)) (a₂ := (block, right)) equal)
    have cut_gram : cut block * (cut block)ᴴ = 1 := calc
      _ = (basis * basisᴴ).submatrix (select block) (select block) := (restrict_frame basis (select block)).symm
      _ = _ := by rw [global_right, Matrix.submatrix_one _ inj]
    dsimp only [rotate]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc
      _ = (localBasis block)ᴴ * (cut block * (cut block)ᴴ) * localBasis block := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [cut_gram, Matrix.mul_one, local_left]
  have col_gram (block : groups) : (rotate block)ᴴ * rotate block = (cut block)ᴴ * cut block := by
    dsimp only [rotate]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc
      _ = (cut block)ᴴ * (localBasis block * (localBasis block)ᴴ) * cut block := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [local_right, Matrix.mul_one]
  have moment_matrix (block : groups) : rotate block * diagonal fine * (rotate block)ᴴ = diagonal (coarse block) := by
    have middle : cut block * diagonal fine * (cut block)ᴴ =
        localBasis block * diagonal (coarse block) * (localBasis block)ᴴ := calc
      _ = (basis * diagonal fine * basisᴴ).submatrix (select block) (select block) :=
        (restrict_scaled_frame basis fine (select block)).symm
      _ = gram.submatrix (select block) (select block) := congrArg
        (fun matrix : Matrix ambient ambient ℂ => matrix.submatrix (select block) (select block))
        (spectral_factor gram hermitian).symm
      _ = _ := spectral_factor _ (hermitian.submatrix (select block))
    dsimp only [rotate]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc
      _ = (localBasis block)ᴴ * (cut block * diagonal fine * (cut block)ᴴ) * localBasis block := by
        simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [middle]
        calc
          _ = ((localBasis block)ᴴ * localBasis block) * diagonal (coarse block) *
            ((localBasis block)ᴴ * localBasis block) := by simp only [Matrix.mul_assoc]
          _ = _ := by rw [local_left, Matrix.one_mul, Matrix.mul_one]
  have row_sum (pair : groups × members) : ∑ col, weight pair col = 1 := calc
    _ = ((rotate pair.1 * (rotate pair.1)ᴴ) pair.2 pair.2).re := (row_square_sum (rotate pair.1) pair.2).symm
    _ = _ := by rw [row_gram]; simp
  have moment (pair : groups × members) : ∑ col, weight pair col * hermitian.eigenvalues col =
      (hermitian.submatrix (select pair.1)).eigenvalues pair.2 := calc
    _ = ((rotate pair.1 * diagonal fine * (rotate pair.1)ᴴ) pair.2 pair.2).re :=
      (diagonal_moment (rotate pair.1) hermitian.eigenvalues pair.2).symm
    _ = _ := by rw [moment_matrix]; simp [coarse]
  have col_same (block : groups) (col : ambient) : ∑ member, weight (block, member) col =
      ∑ member, ‖basis (select block member) col‖ ^ 2 := calc
    _ = (((rotate block)ᴴ * rotate block) col col).re := (col_square_sum (rotate block) col).symm
    _ = (((cut block)ᴴ * cut block) col col).re := by rw [col_gram]
    _ = _ := col_square_sum (cut block) col
  have col_sum (col : ambient) : ∑ pair, weight pair col ≤ 1 := calc
    _ = ∑ block, ∑ member, weight (block, member) col := Fintype.sum_prod_type _
    _ = ∑ block, ∑ member, ‖basis (select block member) col‖ ^ 2 := Finset.sum_congr rfl fun block _ => col_same block col
    _ = ∑ pair, ‖basis (pick pair) col‖ ^ 2 :=
      (Fintype.sum_prod_type (fun pair : groups × members => ‖basis (pick pair) col‖ ^ 2)).symm
    _ = ∑ axis ∈ Finset.univ.image pick, ‖basis axis col‖ ^ 2 :=
      (Finset.sum_image (f := fun axis => ‖basis axis col‖ ^ 2) (s := Finset.univ) disjoint.injOn).symm
    _ ≤ ∑ axis, ‖basis axis col‖ ^ 2 := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) fun axis _ _ => sq_nonneg ‖basis axis col‖
    _ = ((basisᴴ * basis) col col).re := (col_square_sum basis col).symm
    _ = _ := by rw [global_left]; simp
  have result := substochastic_clip weight
    (fun pair => (hermitian.submatrix (select pair.1)).eigenvalues pair.2) hermitian.eigenvalues
    (fun pair col => sq_nonneg _) row_sum col_sum moment
  simpa only [Fintype.sum_prod_type] using result

theorem touched_blocks {ambient groups members : Type*} [Fintype groups] [Fintype members]
    [DecidableEq ambient] (select : groups → members → ambient) (bad : Finset ambient)
    (disjoint : Function.Injective (fun pair : groups × members => select pair.1 pair.2)) :
    ((Finset.univ : Finset groups).filter (fun block => ∃ member, select block member ∈ bad)).card ≤ bad.card := by
  classical
  let touched := (Finset.univ : Finset groups).filter (fun block => ∃ member, select block member ∈ bad)
  have exists_bad (block : ↥touched) : ∃ member, select block.val member ∈ bad :=
    (Finset.mem_filter.mp block.property).2
  let representative (block : ↥touched) := Classical.choose (exists_bad block)
  let inject (block : ↥touched) : ↥bad :=
    ⟨select block.val (representative block), Classical.choose_spec (exists_bad block)⟩
  apply Finset.card_le_card_of_injective (f := inject)
  intro left right equal
  apply Subtype.ext
  exact congrArg Prod.fst (disjoint (a₁ := (left.val, representative left))
    (a₂ := (right.val, representative right)) (congrArg Subtype.val equal))

theorem squared_alignment {target radius : ℝ} {entry : ℂ} (aligned : |target| ≤ ‖entry‖ + radius) :
    target ^ 2 ≤ 2 * ‖entry‖ ^ 2 + 2 * radius ^ 2 := by
  have squared := pow_le_pow_left₀ (abs_nonneg target) aligned 2
  rw [sq_abs] at squared
  nlinarith [sq_nonneg (‖entry‖ - radius)]

set_option maxHeartbeats 600000 in
theorem bulk_energy {axis : Type*} [Fintype axis] [DecidableEq axis] {count : ℕ}
    (gram : Matrix axis axis ℂ) (positive : gram.PosSemidef) (unit_diag : ∀ pos, (gram pos pos).re ≤ 1)
    (height : axis → ℝ) (select : Fin count → Fin 3 → axis)
    (disjoint : Function.Injective (fun pair : Fin count × Fin 3 => select pair.1 pair.2))
    (bad : Finset axis) (kernel : ℝ → ℝ) {amplitude radius : ℝ}
    (bounded : ∀ diff, |kernel diff| ≤ amplitude)
    (alignment : ∀ block row col, row < col → select block row ∉ bad → select block col ∉ bad →
      |kernel (height (select block row) - height (select block col))| ≤ ‖gram (select block row) (select block col)‖ + radius) :
    let clip := fun value : ℝ => if value ≤ 2 then (value - 1) ^ 2 else 2 * value - 3
    (∑ block : Fin count, ((kernel (height (select block 0) - height (select block 1))) ^ 2 +
      (kernel (height (select block 1) - height (select block 2))) ^ 2 +
      (kernel (height (select block 0) - height (select block 2))) ^ 2)) / 4 ≤
      (∑ col, clip (positive.1.eigenvalues col)) + (3 / 2 : ℝ) * count * radius ^ 2 +
        bad.card * (3 / 4 : ℝ) * amplitude ^ 2 := by
  intro clip
  classical
  let covered := (Finset.univ : Finset (Fin count)).filter (fun block => ∃ member, select block member ∈ bad)
  let entry (block : Fin count) (row col : Fin 3) := kernel (height (select block row) - height (select block col))
  let energy (block : Fin count) := ((entry block 0 1) ^ 2 + (entry block 1 2) ^ 2 + (entry block 0 2) ^ 2) / 4
  let defect (block : Fin count) := ∑ col, clip ((positive.1.submatrix (select block)).eigenvalues col)
  let penalty := (3 / 4 : ℝ) * amplitude ^ 2
  have trace_bound (block : Fin count) : (gram.submatrix (select block) (select block)).trace.re ≤ 3 := by
    simp [Matrix.trace, Fin.sum_univ_three]
    linarith [unit_diag (select block 0), unit_diag (select block 1), unit_diag (select block 2)]
  have per (block : Fin count) : energy block ≤ defect block + (3 / 2 : ℝ) * radius ^ 2 +
      (if block ∈ covered then penalty else 0) := by
    by_cases hit : block ∈ covered
    · rw [if_pos hit]
      have each (row col : Fin 3) : entry block row col ^ 2 ≤ amplitude ^ 2 := by
        have bound := pow_le_pow_left₀ (abs_nonneg (entry block row col)) (bounded _) 2
        simpa only [sq_abs] using bound
      have hd : 0 ≤ defect block := Finset.sum_nonneg fun col _ => clip_nonneg _
      dsimp only [energy, penalty]
      linarith [each 0 1, each 1 2, each 0 2, sq_nonneg radius]
    · rw [if_neg hit, add_zero]
      have clear (col : Fin 3) : select block col ∉ bad := fun mem =>
        hit (Finset.mem_filter.mpr ⟨Finset.mem_univ _, col, mem⟩)
      have aligned (row col : Fin 3) (order : row < col) : entry block row col ^ 2 ≤
          2 * ‖gram (select block row) (select block col)‖ ^ 2 + 2 * radius ^ 2 :=
        squared_alignment (alignment block row col order (clear row) (clear col))
      have local_defect := three_point_defect _ (positive.submatrix (select block)) (trace_bound block)
      change (3 / 2 : ℝ) * (‖gram (select block 0) (select block 1)‖ ^ 2 +
        ‖gram (select block 1) (select block 2)‖ ^ 2 + ‖gram (select block 0) (select block 2)‖ ^ 2) ≤ defect block at local_defect
      dsimp only [energy]
      linarith [aligned 0 1 (by decide), aligned 1 2 (by decide), aligned 0 2 (by decide),
        sq_nonneg ‖gram (select block 0) (select block 1)‖, sq_nonneg ‖gram (select block 1) (select block 2)‖,
        sq_nonneg ‖gram (select block 0) (select block 2)‖]
  have sparse_nat : covered.card ≤ bad.card := by
    refine (le_of_eq ?_).trans (touched_blocks select bad disjoint)
    apply congrArg Finset.card
    ext block
    simp [covered]
  have sparse : (covered.card : ℝ) ≤ bad.card := by exact_mod_cast sparse_nat
  have cost : (∑ block : Fin count, if block ∈ covered then penalty else 0) = (covered.card : ℝ) * penalty := by
    rw [← Finset.sum_filter]
    simp
  have pinched : (∑ block, defect block) ≤ ∑ col, clip (positive.1.eigenvalues col) :=
    disjoint_pinching gram positive.1 select disjoint
  have total := Finset.sum_le_sum (s := Finset.univ) fun block _ => per block
  rw [Finset.sum_div]
  change (∑ block, energy block) ≤ (∑ col, clip (positive.1.eigenvalues col)) +
    (3 / 2 : ℝ) * count * radius ^ 2 + bad.card * (3 / 4 : ℝ) * amplitude ^ 2
  simp only [Finset.sum_add_distrib, cost, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at total
  have penalty_nonneg : 0 ≤ penalty := by dsimp [penalty]; positivity
  have mass := mul_le_mul_of_nonneg_right sparse penalty_nonneg
  dsimp only [penalty] at total mass
  linarith

/-- Arithmetic clipped-trace bound for the concrete finite Fourier grid. The bandwidth may be
chosen arbitrarily close to one, but is fixed before the height tends to infinity. -/
def H1 : Prop :=
  let grid := fun (T band : ℝ) => ⌊T * (band * Real.log (T / (2 * Real.pi))) / (2 * Real.pi)⌋₊
  let sample := fun (T band : ℝ) (index : ℕ) (ordinate : ℝ) =>
    let scale := Real.log (T / (2 * Real.pi))
    let width := band * scale
    let profile := fun u : ℝ => Real.sqrt (Real.cos (Real.sqrt 2 * u / scale)) *
      Real.smoothTransition (width / 2 - |u|)
    let center := T + 2 * Real.pi * index / width
    (∫ u : ℝ, profile u * Real.cos ((ordinate - center) * u)) / Real.sqrt (width * ∫ u : ℝ, profile u ^ 2)
  ∀ (modulus : ℕ) [NeZero modulus] (χ : DirichletCharacter ℂ modulus), χ.IsPrimitive →
    ∀ ε : ℝ, 0 < ε → ∀ lower : ℝ, 0 < lower → lower < 1 → ∃ band : ℝ, lower < band ∧ band < 1 ∧
    ∀ᶠ T : ℝ in atTop, ∀ roots : Finset ℂ,
      (roots : Set ℂ) = nontrivialZeros (DirichletCharacter.LFunction χ) T (2 * T) →
      let mult := analyticOrderNatAt (DirichletCharacter.LFunction χ)
      let simple := roots.filter fun z => z.re = 1 / 2 ∧ mult z = 1
      let frame : Matrix (Fin (grid T band)) ↥simple ℂ := fun index z => (sample T band index z.val.im : ℂ)
      let eigen := (Matrix.isHermitian_conjTranspose_mul_self frame).eigenvalues
      (∑ z ∈ roots, max (2 * (mult z : ℝ)) (4 * mult z - 4)) - simple.card +
        (∑ z, if eigen z ≤ 2 then (eigen z - 1) ^ 2 else 2 * eigen z - 3) ≤
          (montgomeryTaylorConst⁻¹ + ε) * N (DirichletCharacter.LFunction χ) T (2 * T)

/-- Character-free Fourier estimates: columns have norm at most one and their inner products
recover the normalized cosine kernel for bounded separations away from the grid ends. -/
def H2 : Prop :=
  let grid := fun (T band : ℝ) => ⌊T * (band * Real.log (T / (2 * Real.pi))) / (2 * Real.pi)⌋₊
  let sample := fun (T band : ℝ) (index : ℕ) (ordinate : ℝ) =>
    let scale := Real.log (T / (2 * Real.pi))
    let width := band * scale
    let profile := fun u : ℝ => Real.sqrt (Real.cos (Real.sqrt 2 * u / scale)) *
      Real.smoothTransition (width / 2 - |u|)
    let center := T + 2 * Real.pi * index / width
    (∫ u : ℝ, profile u * Real.cos ((ordinate - center) * u)) / Real.sqrt (width * ∫ u : ℝ, profile u ^ 2)
  let kernel := fun t : ℝ =>
    (Real.sinc (Real.pi * t - 1 / Real.sqrt 2) + Real.sinc (Real.pi * t + 1 / Real.sqrt 2)) /
      (2 * Real.sinc (1 / Real.sqrt 2))
  ∀ radius : ℝ, 0 < radius → ∃ lower : ℝ, 0 < lower ∧ lower < 1 ∧
    ∀ band : ℝ, lower < band → band < 1 → ∀ᶠ T : ℝ in atTop,
      (∀ u : ℝ, (∑ k : Fin (grid T band), (sample T band k u) ^ 2) ≤ 1) ∧
      ∀ u v : ℝ, (T + Real.sqrt T ≤ u ∧ u ≤ 2 * T - Real.sqrt T) →
        (T + Real.sqrt T ≤ v ∧ v ≤ 2 * T - Real.sqrt T) →
        let gap := u * (Real.log T / (2 * Real.pi)) - v * (Real.log T / (2 * Real.pi))
        |gap| ≤ 100 → |kernel gap| ≤ |∑ k : Fin (grid T band), sample T band k u * sample T band k v| + radius

/-- Simple zeros in the two physical endpoint strips of width sqrt(T) have negligible mass. -/
def H3 : Prop :=
  ∀ (modulus : ℕ) [NeZero modulus] (χ : DirichletCharacter ℂ modulus), χ.IsPrimitive →
    ∀ density : ℝ, 0 < density → ∀ᶠ T : ℝ in atTop, ∀ roots : Finset ℂ,
      (roots : Set ℂ) = nontrivialZeros (DirichletCharacter.LFunction χ) T (2 * T) →
      let simple := roots.filter fun z => z.re = 1 / 2 ∧ analyticOrderNatAt (DirichletCharacter.LFunction χ) z = 1
      (((Finset.univ : Finset ↥simple).filter fun z =>
        ¬ (T + Real.sqrt T ≤ z.val.im ∧ z.val.im ≤ 2 * T - Real.sqrt T)).card : ℝ) ≤
          density * N (DirichletCharacter.LFunction χ) T (2 * T)

lemma absorb_errors {baseline spectrum bonus mass blocks bad radius amplitude fraction ε constant : ℝ}
    (eps_pos : 0 < ε) (mass_pos : 0 ≤ mass) (fraction_pos : 0 ≤ fraction)
    (scale : radius ^ 2 = ε / 2) (fraction_scale : fraction * (3 * (amplitude ^ 2 + 1)) = ε)
    (size : 3 * blocks ≤ mass) (sparse : bad ≤ fraction * mass)
    (global : baseline + spectrum ≤ (constant + ε / 2) * mass)
    (local_bound : bonus ≤ spectrum + (3 / 2 : ℝ) * blocks * radius ^ 2 + bad * (3 / 4) * amplitude ^ 2) :
    baseline + bonus ≤ (constant + ε) * mass := by
  have count_error : (3 / 2 : ℝ) * blocks * radius ^ 2 ≤ (ε / 4) * mass := by
    rw [scale]
    nlinarith only [mul_le_mul_of_nonneg_right size eps_pos.le]
  have unit_error : fraction * (3 / 4 : ℝ) * amplitude ^ 2 ≤ ε / 4 := by
    nlinarith only [fraction_scale, fraction_pos]
  have bad_error : bad * (3 / 4 : ℝ) * amplitude ^ 2 ≤ (ε / 4) * mass := calc
    _ ≤ (fraction * mass) * ((3 / 4 : ℝ) * amplitude ^ 2) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_right sparse (by positivity)
    _ = (fraction * (3 / 4 : ℝ) * amplitude ^ 2) * mass := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right unit_error mass_pos
  linarith only [global, local_bound, count_error, bad_error]

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → OMA.R_DirichletCharacter_distinct_prop_lt_R1.H1 := by
  classical
  intro spectral fourier endpoints modulus _ χ primitive ε eps_pos
  let grid := fun (T band : ℝ) => ⌊T * (band * Real.log (T / (2 * Real.pi))) / (2 * Real.pi)⌋₊
  let sample := fun (T band : ℝ) (index : ℕ) (ordinate : ℝ) =>
    let scale := Real.log (T / (2 * Real.pi))
    let width := band * scale
    let profile := fun u : ℝ => Real.sqrt (Real.cos (Real.sqrt 2 * u / scale)) *
      Real.smoothTransition (width / 2 - |u|)
    let center := T + 2 * Real.pi * index / width
    (∫ u : ℝ, profile u * Real.cos ((ordinate - center) * u)) / Real.sqrt (width * ∫ u : ℝ, profile u ^ 2)
  let kernel := fun t : ℝ =>
    (Real.sinc (Real.pi * t - 1 / Real.sqrt 2) + Real.sinc (Real.pi * t + 1 / Real.sqrt 2)) /
      (2 * Real.sinc (1 / Real.sqrt 2))
  let amplitude := (2 : ℝ) / |2 * Real.sinc (1 / Real.sqrt 2)|
  let radius := Real.sqrt (ε / 2)
  let fraction := ε / (3 * (amplitude ^ 2 + 1))
  have denom_pos : 0 < 3 * (amplitude ^ 2 + 1) := by positivity
  have fraction_pos : 0 < fraction := div_pos eps_pos denom_pos
  have radius_pos : 0 < radius := Real.sqrt_pos.2 (by positivity)
  have bounded (t : ℝ) : |kernel t| ≤ amplitude := by
    dsimp only [amplitude, kernel]
    rw [abs_div]
    apply div_le_div_of_nonneg_right _ (abs_nonneg _)
    apply (abs_add_le _ _).trans
    have left := Real.abs_sinc_le_one (Real.pi * t - 1 / Real.sqrt 2)
    have right := Real.abs_sinc_le_one (Real.pi * t + 1 / Real.sqrt 2)
    linarith only [left, right]
  obtain ⟨lower, lower_pos, lower_lt, grid_limit⟩ := fourier radius radius_pos
  obtain ⟨band, band_lo, band_hi, spectral_limit⟩ := spectral modulus χ primitive (ε / 2) (by positivity) lower lower_pos lower_lt
  filter_upwards [spectral_limit, grid_limit band band_lo band_hi, endpoints modulus χ primitive fraction fraction_pos] with T spectral_at fourier_at endpoints_at
  intro roots root_set
  dsimp only
  intro count points contained distinct separation
  let mult := analyticOrderNatAt (DirichletCharacter.LFunction χ)
  let simple := roots.filter fun z => z.re = 1 / 2 ∧ mult z = 1
  let height := fun z : ↥simple => z.val.im * (Real.log T / (2 * Real.pi))
  let frame : Matrix (Fin (grid T band)) ↥simple ℂ := fun index z => (sample T band index z.val.im : ℂ)
  let gram := frameᴴ * frame
  let positive : gram.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self frame
  let central := fun u : ℝ => T + Real.sqrt T ≤ u ∧ u ≤ 2 * T - Real.sqrt T
  let bad := (Finset.univ : Finset ↥simple).filter fun z => ¬ central z.val.im
  have entries (left right : ↥simple) : gram left right = ((∑ k : Fin (grid T band),
      sample T band k left.val.im * sample T band k right.val.im : ℝ) : ℂ) := by
    change (frameᴴ * frame) left right = _
    rw [Matrix.mul_apply, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro index _
    rw [Matrix.conjTranspose_apply]
    simp [frame]
  have diagonal (z : ↥simple) : (gram z z).re ≤ 1 := by
    rw [entries, Complex.ofReal_re]
    have column : (∑ k : Fin (grid T band), (sample T band k z.val.im) ^ 2) ≤ 1 := fourier_at.1 z.val.im
    simpa only [pow_two] using column
  have lifts (block : Fin count) (col : Fin 3) : ∃ z : ↥simple, height z = points block col := by
    obtain ⟨z, hz, target⟩ := Finset.mem_image.mp (contained block col)
    exact ⟨⟨z, hz⟩, target⟩
  let select := fun block col => Classical.choose (lifts block col)
  have selected (block : Fin count) (col : Fin 3) : height (select block col) = points block col :=
    Classical.choose_spec (lifts block col)
  have injective : Function.Injective (fun pair : Fin count × Fin 3 => select pair.1 pair.2) :=
    fun left right same => distinct ((selected left.1 left.2).symm.trans ((congrArg height same).trans (selected right.1 right.2)))
  have interior (z : ↥simple) (clear : z ∉ bad) : central z.val.im := by
    by_contra absent
    exact clear (Finset.mem_filter.mpr ⟨Finset.mem_univ _, absent⟩)
  have aligned (block : Fin count) (row col : Fin 3) (_ : row < col)
      (hl : select block row ∉ bad) (hr : select block col ∉ bad) :
      |kernel (height (select block row) - height (select block col))| ≤ ‖gram (select block row) (select block col)‖ + radius := by
    have nearby : |height (select block row) - height (select block col)| ≤ 100 := by simpa only [selected] using separation block row col
    rw [entries, Complex.norm_real, Real.norm_eq_abs]
    exact fourier_at.2 _ _ (interior _ hl) (interior _ hr) nearby
  have finite := bulk_energy gram positive diagonal height select injective bad kernel bounded aligned
  simp only [selected] at finite
  have counted := triple_count roots simple (Finset.filter_subset _ _) mult
    (fun _ mem => (Finset.mem_filter.mp mem).2.2) (fun z : ℂ => z.im * (Real.log T / (2 * Real.pi))) points contained distinct
  have total : (∑ z ∈ roots, mult z) = N (DirichletCharacter.LFunction χ) T (2 * T) := by
    simp only [N, Complex.zeroCountOn, ← root_set, finsum_mem_coe_finset, mult]
  rw [total] at counted
  exact absorb_errors eps_pos (Nat.cast_nonneg _) fraction_pos.le (Real.sq_sqrt (by positivity : 0 ≤ ε / 2))
    (div_mul_cancel₀ ε denom_pos.ne') (by exact_mod_cast counted) (endpoints_at roots root_set) (spectral_at roots root_set) finite

end OMA.R_DirichletCharacter_distinct_prop_lt_R1_H1_R1
