import OMAStatements.S_mo_165316
import Mathlib.Algebra.Group.ULift
import Mathlib.Analysis.Complex.Norm
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Matrix Complex
open scoped MatrixGroups ComplexConjugate

namespace OMA.S_mo_165316

noncomputable section

private abbrev RealSL2 := SL(2, ℝ)

-- Write a real linear transformation of the complex plane as z ↦ a*z + b*conj z.
private def pairMatrix (a b : ℂ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![a.re + b.re, b.im - a.im; a.im + b.im, a.re - b.re]

private theorem det_pairMatrix (a b : ℂ) :
    (pairMatrix a b).det = normSq a - normSq b := by
  rw [pairMatrix, Matrix.det_fin_two_of]
  simp only [normSq_apply]
  ring

private def ofPair (a b : ℂ) (h : normSq a - normSq b = 1) : RealSL2 :=
  ⟨pairMatrix a b, (det_pairMatrix a b).trans h⟩

private def linearPart (g : RealSL2) : ℂ :=
  ⟨(g 0 0 + g 1 1) / 2, (g 1 0 - g 0 1) / 2⟩

private def antilinearPart (g : RealSL2) : ℂ :=
  ⟨(g 0 0 - g 1 1) / 2, (g 1 0 + g 0 1) / 2⟩

private theorem pairMatrix_parts (g : RealSL2) :
    pairMatrix (linearPart g) (antilinearPart g) = (g : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pairMatrix, linearPart, antilinearPart] <;> ring

private theorem normSq_parts (g : RealSL2) :
    normSq (linearPart g) - normSq (antilinearPart g) = 1 := by
  rw [← det_pairMatrix, pairMatrix_parts, Matrix.SpecialLinearGroup.det_coe]

private theorem ofPair_parts (g : RealSL2) :
    ofPair (linearPart g) (antilinearPart g) (normSq_parts g) = g :=
  Subtype.ext (pairMatrix_parts g)

private theorem antilinearPart_ofPair (a b : ℂ) (h : normSq a - normSq b = 1) :
    antilinearPart (ofPair a b h) = b := by
  apply Complex.ext
  · change (a.re + b.re - (a.re - b.re)) / 2 = b.re
    ring
  · change (a.im + b.im + (b.im - a.im)) / 2 = b.im
    ring

private theorem pairMatrix_mul (a b c d : ℂ) :
    pairMatrix a b * pairMatrix c d =
      pairMatrix (a * c + b * conj d) (a * d + b * conj c) := by
  rw [pairMatrix, pairMatrix, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pairMatrix, Complex.mul_re, Complex.mul_im] <;> ring

private theorem pair_mul_det {a b c d : ℂ}
    (h₁ : normSq a - normSq b = 1) (h₂ : normSq c - normSq d = 1) :
    normSq (a * c + b * conj d) - normSq (a * d + b * conj c) = 1 := by
  rw [← det_pairMatrix, ← pairMatrix_mul, Matrix.det_mul, det_pairMatrix, det_pairMatrix,
    h₁, h₂, mul_one]

private theorem ofPair_mul (a b c d : ℂ) (h₁ : normSq a - normSq b = 1)
    (h₂ : normSq c - normSq d = 1) :
    ofPair a b h₁ * ofPair c d h₂ =
      ofPair (a * c + b * conj d) (a * d + b * conj c) (pair_mul_det h₁ h₂) :=
  Subtype.ext (pairMatrix_mul a b c d)

private theorem ofPair_inv (a b : ℂ) (h : normSq a - normSq b = 1) :
    (ofPair a b h)⁻¹ = ofPair (conj a) (-b) (by simpa using h) := by
  apply Subtype.ext
  change Matrix.adjugate (pairMatrix a b) = pairMatrix (conj a) (-b)
  rw [pairMatrix, Matrix.adjugate_fin_two_of]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pairMatrix] <;> ring

private theorem ofPair_congr (a b c d : ℂ) (h₁ : normSq a - normSq b = 1)
    (h₂ : normSq c - normSq d = 1) (ha : a = c) (hb : b = d) :
    ofPair a b h₁ = ofPair c d h₂ := by
  subst c
  subst d
  rfl

private def rotation (u : ℂ) (hu : normSq u = 1) : RealSL2 :=
  ofPair u 0 (by simpa using hu)

private theorem rotation_one : rotation 1 normSq_one = 1 := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [rotation, ofPair, pairMatrix, Matrix.one_apply]

private theorem rotation_mul (u v : ℂ) (hu : normSq u = 1) (hv : normSq v = 1) :
    rotation u hu * rotation v hv =
      rotation (u * v) (by rw [normSq_mul, hu, hv, one_mul]) := by
  unfold rotation
  rw [ofPair_mul]
  apply ofPair_congr <;> simp

private theorem rotation_inv (u : ℂ) (hu : normSq u = 1) :
    (rotation u hu)⁻¹ = rotation (conj u) (by simpa using hu) := by
  unfold rotation
  rw [ofPair_inv]
  apply ofPair_congr <;> simp

private def rotations : Subgroup RealSL2 where
  carrier := {g | ∃ (u : ℂ) (hu : normSq u = 1), g = rotation u hu}
  one_mem' := ⟨1, normSq_one, rotation_one.symm⟩
  mul_mem' := by
    rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    exact ⟨u * v, by rw [normSq_mul, hu, hv, one_mul], rotation_mul u v hu hv⟩
  inv_mem' := by
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨conj u, by simpa using hu, rotation_inv u hu⟩

private theorem rotation_mem (u : ℂ) (hu : normSq u = 1) : rotation u hu ∈ rotations :=
  ⟨u, hu, rfl⟩

private theorem mem_rotations_iff (g : RealSL2) : g ∈ rotations ↔ antilinearPart g = 0 := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact antilinearPart_ofPair _ _ _
  · intro h
    have hu : normSq (linearPart g) = 1 := by simpa [h] using normSq_parts g
    refine ⟨linearPart g, hu, ?_⟩
    conv_lhs => rw [← ofPair_parts g]
    exact ofPair_congr _ _ _ _ _ _ rfl h

private theorem rotations_commutative : IsMulCommutative rotations := by
  apply IsMulCommutative.of_comm
  rintro ⟨_, u, hu, rfl⟩ ⟨_, v, hv, rfl⟩
  apply Subtype.ext
  change rotation u hu * rotation v hv = rotation v hv * rotation u hu
  rw [rotation_mul, rotation_mul]
  unfold rotation
  apply ofPair_congr
  · exact mul_comm _ _
  · rfl

private def scale (t : ℝ) : ℝ := Real.sqrt (1 + t ^ 2)

private theorem scale_sq (t : ℝ) : scale t ^ 2 = 1 + t ^ 2 :=
  Real.sq_sqrt (by positivity)

private theorem scale_nonneg (t : ℝ) : 0 ≤ scale t :=
  Real.sqrt_nonneg _

private theorem one_le_scale (t : ℝ) : 1 ≤ scale t := by
  have h := scale_sq t
  nlinarith [scale_nonneg t, sq_nonneg t]

private def boost (t : ℝ) : RealSL2 :=
  ofPair (scale t : ℂ) (t : ℂ) (by
    rw [normSq_ofReal, normSq_ofReal, ← sq, ← sq, scale_sq]
    ring)

private theorem antilinearPart_boost (t : ℝ) : antilinearPart (boost t) = (t : ℂ) :=
  antilinearPart_ofPair _ _ _

private theorem exists_phase (z : ℂ) : ∃ u : ℂ, normSq u = 1 ∧ z = (‖z‖ : ℂ) * u := by
  by_cases hz : z = 0
  · subst z
    exact ⟨1, normSq_one, by simp⟩
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hcast : (‖z‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hn
  refine ⟨z / (‖z‖ : ℂ), ?_, ?_⟩
  · rw [normSq_div, normSq_ofReal, ← sq, Complex.sq_norm]
    exact div_self (normSq_pos.mpr hz).ne'
  · rw [mul_div_cancel₀ _ hcast]

private theorem conj_mul_of_unit {u : ℂ} (hu : normSq u = 1) : conj u * u = 1 := by
  rw [← normSq_eq_conj_mul_self, hu, ofReal_one]

private theorem exists_unit_square_root (z : ℂ) (hz : normSq z = 1) :
    ∃ u : ℂ, u ^ 2 = z := by
  have hzsq : z.re ^ 2 + z.im ^ 2 = 1 := by simpa [normSq_apply, pow_two] using hz
  have hnorm : ‖z‖ = 1 := by rw [Complex.norm_def, hz, Real.sqrt_one]
  have hre : -1 ≤ z.re := (abs_le.mp (hnorm ▸ Complex.abs_re_le_norm z)).1
  by_cases hr : z.re = -1
  · have hi : z.im = 0 := by
      rw [hr] at hzsq
      exact sq_eq_zero_iff.mp (by linarith only [hzsq])
    refine ⟨I, ?_⟩
    rw [pow_two, I_mul_I]
    exact Complex.ext (by simpa using hr.symm) (by simpa using hi.symm)
  · have hpos : 0 < (1 + z.re) / 2 := by linarith [lt_of_le_of_ne hre (Ne.symm hr)]
    let x := Real.sqrt ((1 + z.re) / 2)
    have hx0 : 0 < x := Real.sqrt_pos.2 hpos
    have hx2 : x ^ 2 = (1 + z.re) / 2 := Real.sq_sqrt hpos.le
    let y := z.im / (2 * x)
    have hd : 2 * x ≠ 0 := (show 0 < 2 * x by positivity).ne'
    have hxy : (2 * x) * y = z.im := mul_div_cancel₀ _ hd
    have hy2 : y ^ 2 = (1 - z.re) / 2 := by
      change (z.im / (2 * x)) ^ 2 = _
      rw [div_pow]
      apply (div_eq_iff (pow_ne_zero 2 hd)).mpr
      rw [mul_pow, hx2]
      nlinarith only [hzsq]
    refine ⟨⟨x, y⟩, ?_⟩
    rw [pow_two]
    apply Complex.ext
    · change x * x - y * y = z.re
      nlinarith only [hx2, hy2]
    · change x * y + y * x = z.im
      calc
        x * y + y * x = (2 * x) * y := by ring
        _ = z.im := hxy

-- The two unit phases give the left and right rotation factors of the matrix.
private theorem phase_factors {p q : ℂ} (hp : normSq p = 1) (hq : normSq q = 1) :
    ∃ u v : ℂ, ∃ (_hu : normSq u = 1) (_hv : normSq v = 1),
      u * v = p ∧ u * conj v = q := by
  have hpq : normSq (p * q) = 1 := by rw [normSq_mul, hp, hq, one_mul]
  obtain ⟨u, hu₂⟩ := exists_unit_square_root (p * q) hpq
  have hs := congrArg normSq hu₂
  simp only [pow_two, normSq_mul, hp, hq, mul_one] at hs
  have hu : normSq u = 1 := by nlinarith [normSq_nonneg u]
  have huc := conj_mul_of_unit hu
  refine ⟨u, conj u * p, hu, by rw [normSq_mul, normSq_conj, hu, hp, one_mul], ?_, ?_⟩
  · rw [← mul_assoc, mul_comm u (conj u), huc, one_mul]
  · rw [map_mul, starRingEnd_self_apply, ← mul_assoc, ← pow_two, hu₂]
    calc
      p * q * conj p = q * (conj p * p) := by ring
      _ = q := by rw [conj_mul_of_unit hp, mul_one]

private theorem rotation_decomposition (g : RealSL2) :
    ∃ u v : ℂ, ∃ (hu : normSq u = 1) (hv : normSq v = 1),
      g = rotation u hu * boost ‖antilinearPart g‖ * rotation v hv := by
  have hsq := normSq_parts g
  rw [← Complex.sq_norm, ← Complex.sq_norm] at hsq
  have hscale : scale ‖antilinearPart g‖ = ‖linearPart g‖ := by
    apply (sq_eq_sq₀ (scale_nonneg _) (norm_nonneg _)).mp
    rw [scale_sq]
    linarith
  obtain ⟨p, hp, hpa⟩ := exists_phase (linearPart g)
  obtain ⟨q, hq, hqb⟩ := exists_phase (antilinearPart g)
  obtain ⟨u, v, hu, hv, huv, huv'⟩ := phase_factors hp hq
  refine ⟨u, v, hu, hv, (ofPair_parts g).symm.trans ?_⟩
  unfold rotation boost
  simp only [ofPair_mul, map_zero, zero_mul, mul_zero, add_zero, zero_add]
  symm
  apply ofPair_congr
  · calc
      (u * (scale ‖antilinearPart g‖ : ℂ)) * v =
          (scale ‖antilinearPart g‖ : ℂ) * (u * v) := by ring
      _ = linearPart g := by rw [huv, hscale, ← hpa]
  · calc
      (u * (‖antilinearPart g‖ : ℂ)) * conj v =
          (‖antilinearPart g‖ : ℂ) * (u * conj v) := by ring
      _ = antilinearPart g := by simpa only [huv'] using hqb.symm

private theorem mem_iff_boost_mem {H : Subgroup RealSL2} (hH : rotations ≤ H) (g : RealSL2) :
    g ∈ H ↔ boost ‖antilinearPart g‖ ∈ H := by
  obtain ⟨u, v, hu, hv, hg⟩ := rotation_decomposition g
  have huH := hH (rotation_mem u hu)
  have hvH := hH (rotation_mem v hv)
  constructor
  · intro hgH
    have hmem := H.mul_mem (H.mul_mem (H.inv_mem huH) hgH) (H.inv_mem hvH)
    have hcancel : (rotation u hu)⁻¹ * g * (rotation v hv)⁻¹ =
        boost ‖antilinearPart g‖ := by
      conv_lhs => rw [hg]
      group
    exact hcancel ▸ hmem
  · intro hb
    exact hg.symm ▸ H.mul_mem (H.mul_mem huH hb) hvH

private theorem antilinearPart_conjugate (s : ℝ) (u : ℂ) (hu : normSq u = 1) :
    antilinearPart (boost s * rotation u hu * (boost s)⁻¹) =
      ((scale s * s : ℝ) : ℂ) * (conj u - u) := by
  unfold boost rotation
  rw [ofPair_inv]
  simp only [ofPair_mul, antilinearPart_ofPair, map_zero, mul_zero, add_zero, zero_add,
    conj_ofReal, ofReal_mul]
  ring

-- Conjugating rotations by a single positive boost produces an interval of boost parameters.
private theorem boost_mem_of_le {H : Subgroup RealSL2} (hH : rotations ≤ H)
    {s t : ℝ} (hs : 0 < s) (hbs : boost s ∈ H) (ht : 0 ≤ t) (hst : t ≤ 2 * s) :
    boost t ∈ H := by
  have hA : 0 < scale s := lt_of_lt_of_le zero_lt_one (one_le_scale s)
  have hden : 0 < 2 * scale s * s := by positivity
  let x : ℝ := t / (2 * scale s * s)
  have hx0 : 0 ≤ x := div_nonneg ht hden.le
  have hx1 : x ≤ 1 := by
    apply (div_le_iff₀ hden).mpr
    have hbound := mul_le_mul_of_nonneg_right (one_le_scale s) (show 0 ≤ 2 * s by positivity)
    nlinarith
  have hsqrt : 0 ≤ 1 - x ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hx1) hx0]
  let u : ℂ := ⟨Real.sqrt (1 - x ^ 2), x⟩
  have hu : normSq u = 1 := by
    change Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - x ^ 2) + x * x = 1
    rw [← sq, Real.sq_sqrt hsqrt]
    ring
  have hmem := H.mul_mem (H.mul_mem hbs (hH (rotation_mem u hu))) (H.inv_mem hbs)
  have hnorm : ‖antilinearPart (boost s * rotation u hu * (boost s)⁻¹)‖ = t := by
    rw [antilinearPart_conjugate, Complex.norm_mul, Complex.norm_of_nonneg (by positivity),
      ← dist_eq_norm, Complex.dist_conj_self]
    change scale s * s * (2 * |x|) = t
    rw [abs_of_nonneg hx0]
    have hx : x * (2 * scale s * s) = t := (div_mul_cancel₀ _ hden.ne')
    calc
      scale s * s * (2 * x) = x * (2 * scale s * s) := by ring
      _ = t := hx
  exact hnorm ▸ (mem_iff_boost_mem hH _).mp hmem

private theorem all_boosts_mem {H : Subgroup RealSL2} (hH : rotations ≤ H)
    {s : ℝ} (hs : 0 < s) (hbs : boost s ∈ H) (t : ℝ) (ht : 0 ≤ t) :
    boost t ∈ H := by
  have hn (n : ℕ) : boost (s * ((n : ℝ) + 1)) ∈ H := by
    induction n with
    | zero => simpa using hbs
    | succ n ih =>
      rw [Nat.cast_succ]
      apply boost_mem_of_le hH (by positivity) ih (by positivity)
      linarith [mul_nonneg hs.le (Nat.cast_nonneg (α := ℝ) n)]
  obtain ⟨n, hn'⟩ := exists_nat_gt (t / s)
  have hnt := (div_lt_iff₀ hs).mp hn'
  apply boost_mem_of_le hH (by positivity) (hn n) ht
  linarith [mul_nonneg hs.le (Nat.cast_nonneg (α := ℝ) n)]

private theorem rotations_maximal : IsCoatom rotations := by
  classical
  constructor
  · intro htop
    have hmem : boost 1 ∈ rotations := htop.symm ▸ Subgroup.mem_top _
    have hz := (mem_rotations_iff _).mp hmem
    rw [antilinearPart_boost, ofReal_one] at hz
    exact one_ne_zero hz
  · intro H hH
    have hnle : ¬ H ≤ rotations := not_le_of_gt hH
    obtain ⟨g, hgH, hgr⟩ := Set.not_subset.mp hnle
    have hg0 : antilinearPart g ≠ 0 := fun h => hgr ((mem_rotations_iff g).mpr h)
    have hs : 0 < ‖antilinearPart g‖ := norm_pos_iff.mpr hg0
    have hb := (mem_iff_boost_mem hH.le g).mp hgH
    apply top_unique
    intro k _
    exact (mem_iff_boost_mem hH.le k).mpr
      (all_boosts_mem hH.le hs hb _ (norm_nonneg _))

private theorem realSL2_infinite : Infinite RealSL2 := by
  apply Infinite.of_injective boost
  intro x y h
  exact ofReal_injective (by simpa only [antilinearPart_boost] using congrArg antilinearPart h)

private theorem realSL2_not_solvable : ¬ Group.IsSolvable RealSL2 := by
  let _ := realSL2_infinite
  intro h
  let _ := h
  have htop : commutator RealSL2 = ⊤ :=
    Matrix.SL2.commutator_eq_top (a := (2 : ℝ)) (by norm_num) (by norm_num)
  have hlt := Group.IsSolvable.commutator_lt_top_of_nontrivial RealSL2
  exact hlt.ne htop

private theorem refute_infinite_group_extension.{u} :
    ¬ (type_of% @OMA.S_mo_165316.main.{u}) := by
  intro h
  let _ : Infinite RealSL2 := realSL2_infinite
  let e : ULift.{u} RealSL2 ≃* RealSL2 := MulEquiv.ulift
  let _ : Infinite (ULift.{u} RealSL2) := Infinite.of_injective e.symm e.symm.injective
  let M := e.comapSubgroup rotations
  have hmax : IsCoatom M := (e.comapSubgroup.isCoatom_iff rotations).mpr rotations_maximal
  have hcomm : IsMulCommutative M := by
    apply IsMulCommutative.of_comm
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    apply Subtype.ext
    apply e.injective
    change e (a * b) = e (b * a)
    rw [map_mul, map_mul]
    exact congrArg Subtype.val
      (isMulCommutative_iff.mp rotations_commutative ⟨e a, ha⟩ ⟨e b, hb⟩)
  let _ := (h (ULift.{u} RealSL2) ⟨M, hmax, hcomm⟩).1
  exact realSL2_not_solvable (Group.isSolvable_of_surjective (f := e.toMonoidHom) e.surjective)

end

end OMA.S_mo_165316

open OMA.S_mo_165316 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_165316.main) := refute_infinite_group_extension
