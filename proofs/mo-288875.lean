import OMAStatements.S_mo_288875
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Topology.Compactness.LocallyCompact

open MeasureTheory MulOpposite
open scoped ENNReal Function Matrix NNReal Pointwise

namespace OMA.S_mo_288875

section Cosets

variable {H : Type*} [Group H] (K : Subgroup H) (t : H)

private lemma leftStabilizer_mem (k : K) :
    k ∈ leftStabilizer K t ↔ t⁻¹ * (k : H) * t ∈ K := by
  simp [leftStabilizer]

private lemma leftPiece_disjoint : Pairwise (Disjoint on leftPiece K t) := by
  intro i j hij
  change Disjoint (leftPiece K t i) (leftPiece K t j)
  rw [Set.disjoint_left]
  intro x hx hy
  apply hij
  have hx' : ((i.out : K).val * t)⁻¹ * x ∈ K := (mem_leftCoset_iff _).mp hx
  have hy' : ((j.out : K).val * t)⁻¹ * x ∈ K := (mem_leftCoset_iff _).mp hy
  have h : (i.out : K)⁻¹ * j.out ∈ leftStabilizer K t := by
    rw [leftStabilizer_mem]
    push_cast
    convert K.mul_mem hx' (K.inv_mem hy') using 1
    group
  simpa only [Quotient.out_eq'] using (QuotientGroup.eq.mpr h)

private lemma doubleCoset_leftPieces :
    DoubleCoset.doubleCoset t (K : Set H) K = ⋃ q, leftPiece K t q := by
  ext x
  rw [DoubleCoset.mem_doubleCoset, Set.mem_iUnion]
  constructor
  · rintro ⟨k, hk, l, hl, rfl⟩
    let a : K := ⟨k, hk⟩
    let q : K ⧸ leftStabilizer K t := QuotientGroup.mk a
    refine ⟨q, (mem_leftCoset_iff _).mpr ?_⟩
    have hq : (q.out : K)⁻¹ * a ∈ leftStabilizer K t :=
      QuotientGroup.eq.mp (Quotient.out_eq' q)
    have hm := K.mul_mem ((leftStabilizer_mem K t _).mp hq) hl
    have heq : (((q.out : K) : H) * t)⁻¹ * (k * t * l) =
        t⁻¹ * (((q.out : K)⁻¹ * a : K) : H) * t * l := by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]
      dsimp [a]
      group
    rw [heq]
    exact hm
  · rintro ⟨q, hq⟩
    have hx : (((q.out : K) : H) * t)⁻¹ * x ∈ K := (mem_leftCoset_iff _).mp hq
    exact ⟨q.out.val, q.out.property, _, hx, (mul_inv_cancel_left _ _).symm⟩

end Cosets

section LeftLevel

variable {F : Type*} [Field F] (K : Subgroup (G F))
    (R : Subring F) (A : Set R) {n : R} (hn : n ≠ 0)

private lemma doubleCoset_diagonal (p : DiagonalIndex A n) :
    let t := upper R hn p.val 0
    DoubleCoset.doubleCoset (DoubleCoset.mk K K t).out (K : Set (G F)) K =
      DoubleCoset.doubleCoset t (K : Set (G F)) K :=
  (DoubleCoset.eq'' K K).mp (DoubleCoset.out_eq' K K _)

private lemma heckeLevel_leftPieces :
    heckeLevel K R (A := A) hn = ⋃ i : LeftIndex K R A hn, leftLevelPiece i := by
  ext x
  simp only [heckeLevel, Set.mem_iUnion, Sigma.exists, leftLevelPiece]
  constructor
  · rintro ⟨p, hp⟩
    let d : levelDoubleCosets K R A hn := ⟨DoubleCoset.mk K K (upper R hn p.val 0), p, rfl⟩
    refine ⟨d, ?_⟩
    change ∃ q, x ∈ leftPiece K (DoubleCoset.mk K K (upper R hn p.val 0)).out q
    simpa only [← Set.mem_iUnion, ← doubleCoset_leftPieces, doubleCoset_diagonal K R A hn] using hp
  · rintro ⟨⟨_, p, rfl⟩, q, hx⟩
    refine ⟨p, ?_⟩
    rw [← doubleCoset_diagonal K R A hn p, doubleCoset_leftPieces]
    exact Set.mem_iUnion.mpr ⟨q, hx⟩

private lemma heckeLevel_leftPieces_disjoint :
    Pairwise (Disjoint on (leftLevelPiece : LeftIndex K R A hn → Set (G F))) := by
  rintro ⟨d, i⟩ ⟨e, j⟩ hne
  change Disjoint (leftPiece K d.val.out i) (leftPiece K e.val.out j)
  by_cases h : d = e
  · subst e
    exact leftPiece_disjoint K d.val.out (fun hij => hne (by subst j; rfl))
  · have hde : d.val ≠ e.val := fun heq => h (Subtype.ext heq)
    have hsub (t : G F) (q : K ⧸ leftStabilizer K t) :
        leftPiece K t q ⊆ DoubleCoset.doubleCoset t (K : Set (G F)) K := by
      rw [doubleCoset_leftPieces]
      exact Set.subset_iUnion _ q
    exact (DoubleCoset.disjoint_out (H := K) (K := K) hde).mono (hsub _ i) (hsub _ j)

end LeftLevel

section ModularCharacter

variable {F : Type*} [Field F]

private def matrixUnit (a b c d : F) (h : a * d - b * c ≠ 0) : G F :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![a, b; c, d] (by simpa [Matrix.det_fin_two] using h)

private lemma matrixUnit_val (a b c d : F) (h : a * d - b * c ≠ 0) :
    (matrixUnit a b c d h).val = !![a, b; c, d] := rfl

private def swapRows : G F := matrixUnit 0 1 1 0 (by simp)
private def reflection (b : F) : G F := matrixUnit (-1) b 0 1 (by simp)
private def unipotent (b : F) : G F := Matrix.GeneralLinearGroup.upperRightHom b
private def diag (a d : F) (ha : a ≠ 0) (hd : d ≠ 0) : G F :=
  matrixUnit a 0 0 d (by simpa using mul_ne_zero ha hd)

private lemma nnreal_eq_one_of_mul_self (x : ℝ≥0) (h : x * x = 1) : x = 1 := by
  exact (mul_self_inj (show 0 ≤ x from zero_le) (show 0 ≤ (1 : ℝ≥0) from zero_le)).mp (by simpa only [mul_one] using h)

variable [TopologicalSpace F] [IsTopologicalRing F] [T2Space F] [LocallyCompactSpace F]

local instance : LocallyCompactSpace (Matrix (Fin 2) (Fin 2) F) :=
  inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → F))

private lemma modular_central (g : G F) (h : ∀ x : G F, x * g = g * x) :
    Measure.modularCharacter g = 1 := by
  borelize (G F)
  let μ : Measure (G F) := Measure.haar
  change Measure.modularCharacterFun g = 1
  rw [Measure.modularCharacterFun_eq_haarScalarFactor μ]
  have hmap : Measure.map (· * g) μ = μ := by
    simpa only [show (· * g) = (g * ·) from funext h] using
      (measurePreserving_mul_left μ g).map_eq
  simp only [hmap, Measure.haarScalarFactor_self]

private lemma modular_involution (g : G F) (h : g * g = 1) :
    Measure.modularCharacter g = 1 := by
  apply nnreal_eq_one_of_mul_self
  rw [← map_mul, h, map_one]

private lemma modular_swapRows : Measure.modularCharacter (swapRows : G F) = 1 := by
  apply modular_involution
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [swapRows, matrixUnit_val, Matrix.mul_apply, Fin.sum_univ_two]

private lemma modular_reflection (b : F) : Measure.modularCharacter (reflection b) = 1 := by
  apply modular_involution
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [reflection, matrixUnit_val, Matrix.mul_apply, Fin.sum_univ_two]

private lemma modular_unipotent (b : F) : Measure.modularCharacter (unipotent b) = 1 := by
  have h : unipotent b = reflection b * reflection 0 := by
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [unipotent, reflection, matrixUnit_val, Matrix.mul_apply, Fin.sum_univ_two]
  rw [h, map_mul, modular_reflection, modular_reflection, one_mul]

private lemma modular_diag (a d : F) (ha : a ≠ 0) (hd : d ≠ 0) :
    Measure.modularCharacter (diag a d ha hd) = 1 := by
  have hswap : swapRows * diag a d ha hd = diag d a hd ha * swapRows := by
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [swapRows, diag, matrixUnit_val, Matrix.mul_apply, Fin.sum_univ_two]
  have heq : Measure.modularCharacter (diag a d ha hd) =
      Measure.modularCharacter (diag d a hd ha) := by
    simpa only [map_mul, modular_swapRows, one_mul, mul_one] using
      congrArg Measure.modularCharacter hswap
  let u := Units.mk0 (a * d) (mul_ne_zero ha hd)
  have hprod : diag a d ha hd * diag d a hd ha = Matrix.GeneralLinearGroup.scalar _ u := by
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [diag, matrixUnit_val, Matrix.mul_apply, Fin.sum_univ_two, Matrix.scalar_apply,
        Matrix.diagonal_apply, u, mul_comm]
  apply nnreal_eq_one_of_mul_self
  calc
    Measure.modularCharacter (diag a d ha hd) * Measure.modularCharacter (diag a d ha hd) =
        Measure.modularCharacter (diag a d ha hd * diag d a hd ha) := by rw [map_mul, heq]
    _ = 1 := by
      rw [hprod]
      exact modular_central _ (fun x => (Matrix.GeneralLinearGroup.scalar_commute u x).symm)

private lemma modular_upper (g : G F) (h : g 1 0 = 0) : Measure.modularCharacter g = 1 := by
  have hdet : g 0 0 * g 1 1 ≠ 0 := by
    simpa [Matrix.det_fin_two, h] using g.det_ne_zero
  have ha := left_ne_zero_of_mul hdet
  have hd := right_ne_zero_of_mul hdet
  have heq : g = diag (g 0 0) (g 1 1) ha hd * unipotent (g 0 1 / g 0 0) := by
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [diag, unipotent, matrixUnit_val, Matrix.mul_apply, Fin.sum_univ_two, h,
        mul_div_cancel₀, ha, mul_comm]
  rw [heq, map_mul, modular_diag, modular_unipotent, one_mul]

private lemma modular_trivial (g : G F) : Measure.modularCharacter g = 1 := by
  by_cases h : g 1 0 = 0
  · exact modular_upper g h
  · let u := unipotent (-(g 0 0 / g 1 0))
    have hupper : (swapRows * (u * g)).val 1 0 = 0 := by
      simp [swapRows, u, unipotent, matrixUnit_val, Matrix.mul_apply,
        Matrix.vecMul_apply_eq_sum, Fin.sum_univ_two, neg_mul, div_mul_cancel₀ _ h]
    simpa only [map_mul, modular_swapRows, modular_unipotent, u, one_mul] using
      modular_upper _ hupper

variable [MeasurableSpace (G F)] [BorelSpace (G F)]

private lemma rightCoset_measure (K : Subgroup (G F)) (hK : IsCompact (K : Set (G F)))
    (μ : Measure (G F)) [Measure.IsHaarMeasure μ] (g : G F) :
    μ (op g • (K : Set (G F))) = μ (K : Set (G F)) := by
  have hmap := Measure.measure_isMulInvariant_eq_smul_of_isCompact_closure
    (μ.map (· * g⁻¹)) μ hK.closure
  rw [← Measure.modularCharacterFun_eq_haarScalarFactor μ] at hmap
  change (μ.map (· * g⁻¹)) (K : Set (G F)) =
    Measure.modularCharacter g⁻¹ • μ (K : Set (G F)) at hmap
  rw [modular_trivial, one_smul, Measure.map_apply (measurable_mul_const _) hK.isClosed.measurableSet]
    at hmap
  have heq : (fun x => x * g⁻¹) ⁻¹' (K : Set (G F)) = op g • (K : Set (G F)) :=
    Set.ext fun _ => (mem_rightCoset_iff g).symm
  rwa [heq] at hmap

end ModularCharacter

section Transpose

variable {F : Type*} [Field F] (K : Subgroup (G F))

private lemma transpose_twice (g : G F) : transpose (transpose g) = g := by
  exact Units.ext (Matrix.transpose_transpose _)

private lemma transpose_reverse (g h : G F) : transpose (g * h) = transpose h * transpose g :=
  Units.ext (Matrix.transpose_mul _ _)

private lemma transpose_rightCoset (hK : ∀ k ∈ K, transpose k ∈ K) (g : G F) :
    transpose '' (op g • (K : Set (G F))) = transpose g • (K : Set (G F)) := by
  ext x
  constructor
  · rintro ⟨y, ⟨k, hk, rfl⟩, rfl⟩
    exact ⟨transpose k, hK k hk, (transpose_reverse k g).symm⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨transpose k * g, ⟨transpose k, hK k hk, rfl⟩, by
      rw [transpose_reverse, transpose_twice]
      rfl⟩

private lemma transpose_upper_zero {R : Subring F} {A : Set R} {n : R} (hn : n ≠ 0)
    (p : Factor A n) : transpose (upper R hn p 0) = upper R hn p 0 := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [transpose, upper, Matrix.transpose_apply]

private lemma transpose_doubleCoset (hK : ∀ k ∈ K, transpose k ∈ K) {g : G F}
    (hg : transpose g = g) :
    transpose '' DoubleCoset.doubleCoset g (K : Set (G F)) K =
      DoubleCoset.doubleCoset g (K : Set (G F)) K := by
  have hclosed : ∀ x ∈ DoubleCoset.doubleCoset g (K : Set (G F)) K,
      transpose x ∈ DoubleCoset.doubleCoset g (K : Set (G F)) K := by
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hx
    exact DoubleCoset.mem_doubleCoset.mpr ⟨transpose b, hK b hb, transpose a, hK a ha, by
      simp only [transpose_reverse, hg, mul_assoc]⟩
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hclosed y hy
  · intro hx
    exact ⟨transpose x, hclosed x hx, transpose_twice x⟩

end Transpose

end OMA.S_mo_288875

open OMA.S_mo_288875

theorem OMA.solution : type_of% @OMA.S_mo_288875.main := by
  intro F _ _ _ _ _ _ _ K hK μ _ R A n hn
  refine ⟨heckeLevel_leftPieces K R A hn, heckeLevel_leftPieces_disjoint K R A hn,
    rightCoset_measure K hK.1 μ, ?_⟩
  intro lift _ r hcover hdisj
  constructor
  · intro _ _
    have hmeas (i : RightIndex A n) : MeasurableSet (op (r i) • (K : Set (G F))) :=
      (hK.1.image (continuous_mul_const (r i))).isClosed.measurableSet
    rw [hcover, measure_iUnion hdisj hmeas]
    simp only [rightCoset_measure K hK.1 μ, tsum_fintype, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, Fintype.card_sigma, Nat.cast_sum]
  · intro htrans
    have htransposeLevel : transpose '' heckeLevel K R (A := A) hn = heckeLevel K R (A := A) hn := by
      simp only [heckeLevel, Set.image_iUnion, transpose_doubleCoset K htrans (transpose_upper_zero hn _)]
    have himage : (⋃ i, transpose (r i) • (K : Set (G F))) =
        ⋃ i, transpose '' (op (r i) • (K : Set (G F))) := by
      simp only [transpose_rightCoset K htrans]
    refine ⟨?_, ?_⟩
    · rw [himage, ← Set.image_iUnion, ← hcover, htransposeLevel]
    · intro i j hij
      change Disjoint (transpose (r i) • (K : Set (G F))) (transpose (r j) • (K : Set (G F)))
      rw [← transpose_rightCoset K htrans, ← transpose_rightCoset K htrans]
      exact Set.disjoint_image_of_injective (Function.LeftInverse.injective transpose_twice) (hdisj hij)
