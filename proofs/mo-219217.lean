import OMAStatements.S_mo_219217

open WeierstrassCurve

namespace EllipticReductionExample

open OMA.S_mo_219217
open Affine
open scoped Classical

lemma double_not_maximal {A : Type*} [AddCommGroup A] (Q T : A)
    (ha : (2 : ℤ) • T = 0) (ht : T ≠ 0) : ¬ MaximalCyclicGenerator ((2 : ℤ) • Q) := by
  intro h
  let P := (2 : ℤ) • Q
  by_cases hq : Q ∈ AddSubgroup.zmultiples P
  · have ht' : T ∉ AddSubgroup.zmultiples P := by
      intro htP
      obtain ⟨a, hqa⟩ := AddSubgroup.mem_zmultiples_iff.mp hq
      obtain ⟨b, htb⟩ := AddSubgroup.mem_zmultiples_iff.mp htP
      have hqq : P = a • ((2 : ℤ) • P) := by
        change (2 : ℤ) • Q = _
        rw [smul_comm a (2 : ℤ), hqa]
      have hkill : T = a • ((2 : ℤ) • T) := by
        calc
          T = b • P := htb.symm
          _ = b • (a • ((2 : ℤ) • P)) := congrArg (b • ·) hqq
          _ = a • ((2 : ℤ) • (b • P)) := by rw [smul_comm b a, smul_comm b (2 : ℤ)]
          _ = a • ((2 : ℤ) • T) := by rw [htb]
      exact ht (by simpa only [ha, smul_zero] using hkill)
    have hp : P ∈ AddSubgroup.zmultiples (Q + T) :=
      AddSubgroup.mem_zmultiples_iff.mpr ⟨2, by simp [P, smul_add, ha]⟩
    have hqt := h (Q + T) (AddSubgroup.zmultiples_le.mpr hp)
      (AddSubgroup.mem_zmultiples (Q + T))
    exact ht' (by simpa using (AddSubgroup.zmultiples P).sub_mem hqt hq)
  · have hp : P ∈ AddSubgroup.zmultiples Q := AddSubgroup.mem_zmultiples_iff.mpr ⟨2, rfl⟩
    exact hq (h Q (AddSubgroup.zmultiples_le.mpr hp) (AddSubgroup.mem_zmultiples Q))

def exampleModel : WeierstrassCurve ℤ := ⟨0, 0, 0, -2, 0⟩

abbrev exampleOver (F : Type*) [Field F] := exampleModel.map (Int.castRingHom F)

lemma exampleDisc (F : Type*) [Field F] (h2 : (2 : F) ≠ 0) : (exampleOver F).Δ ≠ 0 := by
  have heq : (exampleOver F).Δ = (2 : F)^9 := by
    simp [exampleOver, exampleModel, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈, WeierstrassCurve.map]
    ring
  rw [heq]
  exact pow_ne_zero _ h2

lemma exampleNonsingular (F : Type*) [Field F] (h2 : (2 : F) ≠ 0) {x y : F}
    (h : y^2 = x^3 - 2*x) : (exampleOver F).toAffine.Nonsingular x y := by
  apply ((exampleOver F).toAffine.equation_iff_nonsingular_of_Δ_ne_zero (exampleDisc F h2)).mp
  simpa [Affine.equation_iff, exampleOver, exampleModel, WeierstrassCurve.map, sub_eq_add_neg,
    mul_comm, mul_left_comm, mul_assoc] using h

lemma exampleEquation {x y : ℚ} (h : (exampleOver ℚ).toAffine.Nonsingular x y) :
    y^2 = x^3 - 2*x := by
  simpa [Affine.equation_iff, exampleOver, exampleModel, WeierstrassCurve.map, sub_eq_add_neg,
    mul_comm, mul_left_comm, mul_assoc] using h.1

lemma y_ne_neg (F : Type*) [Field F] (h2 : (2 : F) ≠ 0) {x y : F} (hy : y ≠ 0) :
    y ≠ (exampleOver F).toAffine.negY x y := by
  have h : y + y ≠ 0 := by rw [← two_mul]; exact mul_ne_zero h2 hy
  intro heq
  have heq' : y = -y := by
    simpa [Affine.negY, exampleOver, exampleModel, WeierstrassCurve.map] using heq
  apply h
  linear_combination heq'

lemma doubleCoords {F : Type*} [Field F] [DecidableEq F] (h2 : (2 : F) ≠ 0) {x y : F} (hy : y ≠ 0) :
    let W := (exampleOver F).toAffine
    let l := W.slope x x y y
    W.addX x x l = ((3*x^2-2)/(2*y))^2 - 2*x ∧
    W.addY x x y l = ((3*x^2-2)/(2*y)) * (x - W.addX x x l) - y := by
  dsimp
  rw [Affine.slope_of_Y_ne rfl (y_ne_neg F h2 hy)]
  simp [Affine.addX, Affine.addY, Affine.negAddY, Affine.negY, exampleOver, exampleModel,
    WeierstrassCurve.map, sub_neg_eq_add, ← two_mul]
  constructor <;> ring

def projectiveCoords : Fin 3 → ℤ := ![18, -21, 8]

lemma projectiveCoords_nonsingular (F : Type*) [Field F] (h2 : (2 : F) ≠ 0) :
    (exampleOver F).toProjective.Nonsingular (fun i => (projectiveCoords i : F)) := by
  have h8 : (8 : F) ≠ 0 := by
    have : (2 : F)^3 ≠ 0 := pow_ne_zero _ h2
    norm_num at this ⊢
    exact this
  have hz : ((projectiveCoords 2 : ℤ) : F) ≠ 0 := by simpa [projectiveCoords] using h8
  apply (Projective.nonsingular_of_Z_ne_zero hz).mpr
  apply exampleNonsingular F h2
  norm_num [projectiveCoords, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  field_simp
  ring

noncomputable def modelPoint (F : Type*) [Field F] : (exampleOver F).toAffine.Point :=
  Projective.Point.toAffine (exampleOver F).toProjective (fun i => (projectiveCoords i : F))

lemma modelPoint_coords (F : Type*) [Field F] (h2 : (2 : F) ≠ 0) :
    ∃ h, modelPoint F = Affine.Point.some ((18 : F)/8) ((-21 : F)/8) h := by
  have h8 : (8 : F) ≠ 0 := by
    have : (2 : F)^3 ≠ 0 := pow_ne_zero _ h2
    norm_num at this ⊢
    exact this
  have hz : ((projectiveCoords 2 : ℤ) : F) ≠ 0 := by simpa [projectiveCoords] using h8
  rw [modelPoint, Projective.Point.toAffine_of_Z_ne_zero (projectiveCoords_nonsingular F h2) hz]
  simp only [projectiveCoords, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Int.cast_ofNat, Int.cast_neg]
  refine ⟨exampleNonsingular F h2 ?_, trivial⟩
  field_simp
  ring

lemma modelPoint_nonmaximal (F : Type*) [Field F] [DecidableEq F] (h2 : (2 : F) ≠ 0) :
    ¬ MaximalCyclicGenerator (modelPoint F) := by
  let W := (exampleOver F).toAffine
  let Q : W.Point := .some 2 2 (exampleNonsingular F h2 (by ring))
  let T : W.Point := .some 0 0 (exampleNonsingular F h2 (by ring))
  have ht : T ≠ 0 := Point.some_ne_zero _
  have hT : (2 : ℤ) • T = 0 := by
    rw [two_zsmul]
    exact Point.add_self_of_Y_eq (by
      simp [W, Affine.negY, exampleModel, WeierstrassCurve.map])
  have hq : (2 : ℤ) • Q = modelPoint F := by
    obtain ⟨h, hmodel⟩ := modelPoint_coords F h2
    rw [two_zsmul, hmodel]
    change (Affine.Point.some 2 2 _ : W.Point) + Affine.Point.some 2 2 _ = _
    rw [Point.add_self_of_Y_ne (y_ne_neg F h2 h2)]
    obtain ⟨hx, hy⟩ := doubleCoords h2 (x := (2 : F)) h2
    have h8 : (8 : F) ≠ 0 := by
      have : (2 : F)^3 ≠ 0 := pow_ne_zero _ h2
      norm_num at this ⊢
      exact this
    have h4 : (4 : F) ≠ 0 := by
      have h := pow_ne_zero 2 h2
      norm_num at h ⊢
      exact h
    have hx' : W.addX 2 2 (W.slope 2 2 2 2) = (18 : F)/8 := by
      dsimp only [W]
      rw [hx]
      field_simp [h2, h4, h8]
      ring
    have hy' : W.addY 2 2 2 (W.slope 2 2 2 2) = (-21 : F)/8 := by
      dsimp only [W] at hx' ⊢
      rw [hy, hx']
      field_simp [h2, h4, h8]
      ring
    congr 1
  rw [← hq]
  exact double_not_maximal Q T hT ht

lemma val_two : padicValRat 2 2 = 1 := padicValRat.self (by decide : 1 < (2 : ℕ))

lemma val_odd (n : ℕ) (hn : ¬2 ∣ n) : padicValRat 2 (n : ℚ) = 0 := by
  rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hn]
  rfl

lemma val_sub {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (hlt : padicValRat 2 a < padicValRat 2 b) :
    padicValRat 2 (a - b) = padicValRat 2 a := by
  have hab : a - b ≠ 0 := fun he => hlt.ne (congrArg (padicValRat 2) (sub_eq_zero.mp he))
  have hlt' : padicValRat 2 a < padicValRat 2 (-b) := by simpa only [padicValRat.neg] using hlt
  rw [sub_eq_add_neg] at hab ⊢
  exact padicValRat.add_eq_of_lt hab ha (neg_ne_zero.mpr hb) hlt'

-- In the negative valuation range, the lowest valuation terms determine
-- the valuations in the tangent slope and the new first coordinate.
lemma val_doubleX {x y : ℚ} (heq : y^2 = x^3 - 2*x) (hv : padicValRat 2 x < 0) :
    y ≠ 0 ∧ padicValRat 2 (((3*x^2-2)/(2*y))^2 - 2*x) = padicValRat 2 x - 2 := by
  have hx : x ≠ 0 := fun e => by simp [e] at hv
  have hv2x : padicValRat 2 (2*x) = 1 + padicValRat 2 x := by
    rw [padicValRat.mul (show (2 : ℚ) ≠ 0 by norm_num) hx, val_two]
  have hvx3 : padicValRat 2 (x^3) = 3 * padicValRat 2 x := by
    rw [padicValRat.pow]
    norm_num
  have hvy2 : padicValRat 2 (y^2) = 3 * padicValRat 2 x := by
    rw [heq, val_sub (pow_ne_zero _ hx) (mul_ne_zero (by norm_num) hx) (by
      rw [hvx3, hv2x]; omega), hvx3]
  have hy : y ≠ 0 := fun eq => by simp [eq] at hvy2; omega
  have hvy : 2 * padicValRat 2 y = 3 * padicValRat 2 x := by
    simpa only [padicValRat.pow, Nat.cast_ofNat] using hvy2
  have hv3x2 : padicValRat 2 (3*x^2) = 2 * padicValRat 2 x := by
    rw [padicValRat.mul (show (3 : ℚ) ≠ 0 by norm_num) (pow_ne_zero _ hx), padicValRat.pow,
      show padicValRat 2 3 = 0 from val_odd 3 (by decide)]
    norm_num
  have hvN : padicValRat 2 (3*x^2-2) = 2 * padicValRat 2 x := by
    rw [val_sub (mul_ne_zero (by norm_num) (pow_ne_zero _ hx)) (by norm_num) (by
      rw [hv3x2, val_two]; omega), hv3x2]
  have hN : 3*x^2-2 ≠ 0 := fun eq => by simp [eq] at hvN; omega
  have hD : 2*y ≠ 0 := mul_ne_zero (by norm_num) hy
  have hs : padicValRat 2 ((3*x^2-2)/(2*y)) = 2 * padicValRat 2 x - (1 + padicValRat 2 y) := by
    rw [padicValRat.div hN hD, hvN, padicValRat.mul (show (2 : ℚ) ≠ 0 by norm_num) hy, val_two]
  have hss : padicValRat 2 (((3*x^2-2)/(2*y))^2) = padicValRat 2 x - 2 := by
    rw [padicValRat.pow, hs]
    push_cast
    omega
  refine ⟨hy, ?_⟩
  rw [val_sub (pow_ne_zero _ (div_ne_zero hN hD)) (mul_ne_zero (by norm_num) hx) (by
    rw [hss, hv2x]; omega), hss]

abbrev CurveQ := (exampleOver ℚ).toAffine

def pointVal : CurveQ.Point → ℤ
  | .zero => 0
  | .some x _ _ => padicValRat 2 x

lemma double_step (P : CurveQ.Point) (hP : pointVal P < 0) :
    pointVal (P+P) = pointVal P - 2 := by
  cases P with
  | zero => simp [pointVal] at hP
  | some x y hp =>
    have h := val_doubleX (exampleEquation hp) hP
    rw [Point.add_self_of_Y_ne (y_ne_neg ℚ (by norm_num) h.1)]
    change padicValRat 2 ((exampleOver ℚ).toAffine.addX x x ((exampleOver ℚ).toAffine.slope x x y y)) = padicValRat 2 x - 2
    rw [(doubleCoords (F := ℚ) (x := x) (by norm_num) h.1).1, h.2]

lemma start_neg : pointVal (modelPoint ℚ) < 0 := by
  obtain ⟨h, hp⟩ := modelPoint_coords ℚ (by norm_num)
  rw [hp]
  change padicValRat 2 ((18 : ℚ)/8) < 0
  have hv9 : padicValRat 2 9 = 0 := val_odd 9 (by decide)
  rw [show (18 : ℚ)/8 = 9/(2^2) by norm_num, padicValRat.div (show (9 : ℚ) ≠ 0 by norm_num) (show (2 : ℚ)^2 ≠ 0 by norm_num),
    hv9, padicValRat.pow, val_two]
  norm_num

lemma modelPoint_infinite : addOrderOf (modelPoint ℚ) = 0 := by
  apply addOrderOf_eq_zero_iff.mpr
  intro hfin
  let P := modelPoint ℚ
  let f (n : ℕ) : CurveQ.Point := (2^n : ℕ) • P
  have hf (n : ℕ) : f (n+1) = f n + f n := by
    simp [f, pow_succ', mul_nsmul, two_nsmul]
  have hneg (n : ℕ) : pointVal (f n) < 0 := by
    induction n with
    | zero => simpa [P, f] using start_neg
    | succ n ih => rw [hf, double_step _ ih]; omega
  have hstrict : StrictAnti fun n => pointVal (f n) :=
    strictAnti_nat_of_succ_lt fun n => by rw [hf, double_step _ (hneg n)]; omega
  have hinj : Function.Injective f := fun _ _ eq => hstrict.injective (congrArg pointVal eq)
  let g (n : ℕ) : AddSubgroup.zmultiples P :=
    ⟨f n, AddSubgroup.mem_zmultiples_iff.mpr ⟨(2^n : ℕ), by simp [f]; rfl⟩⟩
  have : Finite (AddSubgroup.zmultiples P) := hfin.finite_zmultiples.to_subtype
  have : Finite ℕ := Finite.of_injective g (fun _ _ eq => hinj (congrArg Subtype.val eq))
  exact not_finite ℕ

end EllipticReductionExample

open EllipticReductionExample OMA.S_mo_219217

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_219217.main) := by
  intro h
  obtain ⟨N, hN⟩ := h exampleModel (exampleDisc ℚ (by norm_num)) (modelPoint ℚ) modelPoint_infinite
  obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes (max N 2 + 1)
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : 2 < p := by omega
  have h2 : (2 : ZMod p) ≠ 0 := fun eq => by
    have hdiv := (ZMod.natCast_eq_zero_iff 2 p).mp eq
    exact (Nat.not_dvd_of_pos_of_lt (by decide) hp2) hdiv
  have hred := hN p (by omega)
  unfold ReductionAt at hred
  have hmax := (hred (exampleDisc (ZMod p) h2)).2 projectiveCoords
    ⟨projectiveCoords_nonsingular ℚ (by norm_num), rfl, projectiveCoords_nonsingular (ZMod p) h2⟩
  exact modelPoint_nonmaximal (ZMod p) h2 hmax
