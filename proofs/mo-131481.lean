import OMAStatements.S_mo_131481
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.SchurComplement

open Matrix
open scoped Matrix

namespace OMA.S_mo_131481

private abbrev Coord : ℕ → Type
  | 0 => Unit
  | k + 1 => Coord k ⊕ Coord k

private instance coordFintype (k : ℕ) : Fintype (Coord k) :=
  match k with
  | 0 => inferInstanceAs (Fintype Unit)
  | k + 1 =>
    letI := coordFintype k
    inferInstanceAs (Fintype (Coord k ⊕ Coord k))

private instance coordDecidableEq (k : ℕ) : DecidableEq (Coord k) :=
  match k with
  | 0 => inferInstanceAs (DecidableEq Unit)
  | k + 1 =>
    letI := coordDecidableEq k
    inferInstanceAs (DecidableEq (Coord k ⊕ Coord k))

private def firstCoord : (k : ℕ) → Coord k
  | 0 => ()
  | k + 1 => Sum.inl (firstCoord k)

private theorem coord_card (k : ℕ) : Fintype.card (Coord k) = 2 ^ k := by
  induction k with
  | zero => exact Fintype.card_unit
  | succ k ih =>
    change Fintype.card (Coord k ⊕ Coord k) = 2 ^ (k + 1)
    rw [Fintype.card_sum, ih, pow_succ]
    omega

private theorem coord_card_sq (k : ℕ) : Fintype.card (Coord k) ^ 2 = 4 ^ k := by
  rw [coord_card, ← pow_mul, mul_comm k, pow_mul]
  rfl

private abbrev Square (k : ℕ) := Matrix (Coord k) (Coord k) ℝ

private theorem Circuit.append {X Y Z : Type} {f : X → Y} {g : X × Y → Z} {c d : ℕ}
    (hf : Circuit f c) (hg : Circuit g d) :
    Circuit (fun x => g (x, f x)) (c + d) := by
  simpa only [zero_add] using Circuit.comp (Circuit.pair Circuit.id hf) hg

private theorem Circuit.count_eq {X Y : Type} {f : X → Y} {c d : ℕ}
    (h : Circuit f c) (hc : c = d) : Circuit f d :=
  hc ▸ h

private def mulCost : ℕ → ℕ
  | 0 => 1
  | k + 1 => 7 * mulCost k + 18 * 4 ^ k

private theorem mulCost_balance (k : ℕ) : mulCost k + 6 * 4 ^ k = 7 * 7 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [mulCost, pow_succ]
    calc
      7 * mulCost k + 18 * 4 ^ k + 6 * (4 ^ k * 4) =
          7 * (mulCost k + 6 * 4 ^ k) := by ring
      _ = 7 * (7 ^ k * 7) := by rw [ih]; ring

private theorem mulCost_bound (k : ℕ) : mulCost k ≤ 7 * 7 ^ k := by
  have := mulCost_balance k
  omega

private abbrev Products (k : ℕ) :=
  Square k × Square k × Square k × Square k × Square k × Square k × Square k

private noncomputable def strassenProducts (k : ℕ) :
    Square (k + 1) × Square (k + 1) → Products k :=
  fun p =>
    let A := p.1
    let B := p.2
    ((A.toBlocks₁₁ + A.toBlocks₂₂) * (B.toBlocks₁₁ + B.toBlocks₂₂),
     (A.toBlocks₂₁ + A.toBlocks₂₂) * B.toBlocks₁₁,
     A.toBlocks₁₁ * (B.toBlocks₁₂ - B.toBlocks₂₂),
     A.toBlocks₂₂ * (B.toBlocks₂₁ - B.toBlocks₁₁),
     (A.toBlocks₁₁ + A.toBlocks₁₂) * B.toBlocks₂₂,
     (A.toBlocks₂₁ - A.toBlocks₁₁) * (B.toBlocks₁₁ + B.toBlocks₁₂),
     (A.toBlocks₁₂ - A.toBlocks₂₂) * (B.toBlocks₂₁ + B.toBlocks₂₂))

private def strassenAssemble (k : ℕ) (p : Products k) : Square (k + 1) :=
  fromBlocks
    (p.1 + p.2.2.2.1 - p.2.2.2.2.1 + p.2.2.2.2.2.2)
    (p.2.2.1 + p.2.2.2.2.1)
    (p.2.1 + p.2.2.2.1)
    (p.1 - p.2.1 + p.2.2.1 + p.2.2.2.2.2.1)

private theorem strassen_correct (k : ℕ) :
    (fun p : Square (k + 1) × Square (k + 1) => p.1 * p.2) =
      fun p => strassenAssemble k (strassenProducts k p) := by
  funext p
  rcases p with ⟨A, B⟩
  change A * B = strassenAssemble k (strassenProducts k (A, B))
  conv_lhs =>
    rw [← fromBlocks_toBlocks A, ← fromBlocks_toBlocks B, fromBlocks_multiply]
  simp only [strassenAssemble, strassenProducts, fromBlocks_inj]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> noncomm_ring

set_option maxHeartbeats 800000 in
private theorem mulCircuit (k : ℕ) :
    Circuit (fun p : Square k × Square k => p.1 * p.2) (mulCost k) := by
  induction k with
  | zero => exact Circuit.scalarMul
  | succ k ih =>
    rw [strassen_correct]
    let Input := Square (k + 1) × Square (k + 1)
    have mult {f g : Input → Square k} {c d : ℕ} (hf : Circuit f c) (hg : Circuit g d) :
        Circuit (fun x => f x * g x) (c + d + mulCost k) :=
      Circuit.comp (Circuit.pair hf hg) ih
    have ha := Circuit.fst (Circuit.id (X := Input))
    have hb := Circuit.snd (Circuit.id (X := Input))
    have a₁₁ := Circuit.block₁₁ ha
    have a₁₂ := Circuit.block₁₂ ha
    have a₂₁ := Circuit.block₂₁ ha
    have a₂₂ := Circuit.block₂₂ ha
    have b₁₁ := Circuit.block₁₁ hb
    have b₁₂ := Circuit.block₁₂ hb
    have b₂₁ := Circuit.block₂₁ hb
    have b₂₂ := Circuit.block₂₂ hb
    have products :=
      Circuit.pair (mult (Circuit.add a₁₁ a₂₂) (Circuit.add b₁₁ b₂₂))
        (Circuit.pair (mult (Circuit.add a₂₁ a₂₂) b₁₁)
        (Circuit.pair (mult a₁₁ (Circuit.sub b₁₂ b₂₂))
        (Circuit.pair (mult a₂₂ (Circuit.sub b₂₁ b₁₁))
        (Circuit.pair (mult (Circuit.add a₁₁ a₁₂) b₂₂)
        (Circuit.pair (mult (Circuit.sub a₂₁ a₁₁) (Circuit.add b₁₁ b₁₂))
          (mult (Circuit.sub a₁₂ a₂₂) (Circuit.add b₂₁ b₂₂)))))))
    have wires := Circuit.id (X := Products k)
    have p₁ := Circuit.fst wires
    have p₂ := Circuit.fst (Circuit.snd wires)
    have p₃ := Circuit.fst (Circuit.snd (Circuit.snd wires))
    have p₄ := Circuit.fst (Circuit.snd (Circuit.snd (Circuit.snd wires)))
    have p₅ := Circuit.fst (Circuit.snd (Circuit.snd (Circuit.snd (Circuit.snd wires))))
    have p₆ := Circuit.fst (Circuit.snd (Circuit.snd (Circuit.snd (Circuit.snd (Circuit.snd wires)))))
    have p₇ := Circuit.snd (Circuit.snd (Circuit.snd (Circuit.snd (Circuit.snd (Circuit.snd wires)))))
    have assemble := Circuit.blocks (Circuit.add (Circuit.sub (Circuit.add p₁ p₄) p₅) p₇)
      (Circuit.add p₃ p₅) (Circuit.add p₂ p₄)
      (Circuit.add (Circuit.add (Circuit.sub p₁ p₂) p₃) p₆)
    refine Circuit.count_eq (Circuit.comp products assemble) ?_
    simp only [mulCost, coord_card_sq, zero_add, add_zero]
    ring


private theorem Circuit.multiply {X : Type} {k : ℕ} {f g : X → Square k} {c d : ℕ}
    (hf : Circuit f c) (hg : Circuit g d) :
    Circuit (fun x => f x * g x) (c + d + mulCost k) :=
  Circuit.comp (Circuit.pair hf hg) (mulCircuit k)

private noncomputable def inverseStep (k : ℕ) (inv : Square k → Square k)
    (P : Square (k + 1)) : Square (k + 1) :=
  let E := inv P.toBlocks₁₁
  let U := E * P.toBlocks₁₂
  let V := P.toBlocks₂₁ * E
  let W := inv (P.toBlocks₂₂ - P.toBlocks₂₁ * U)
  let Q := U * W
  fromBlocks (E + Q * V) (-Q) (-(W * V)) W

private noncomputable def fastInverse : (k : ℕ) → Square k → Square k
  | 0 => fun P => Matrix.of fun _ _ => (P () ())⁻¹
  | k + 1 => inverseStep k (fastInverse k)

private def invCost : ℕ → ℕ
  | 0 => 1
  | k + 1 => 2 * invCost k + 6 * mulCost k + 4 * 4 ^ k

private theorem four_pow_le_seven_pow (k : ℕ) : 4 ^ k ≤ 7 ^ k :=
  Nat.pow_le_pow_left (by decide) k

private theorem invCost_bound (k : ℕ) : invCost k ≤ 10 * 7 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hm := mulCost_bound k
    have hp := four_pow_le_seven_pow k
    simp only [invCost, pow_succ]
    omega

set_option maxHeartbeats 800000 in
private theorem inverseCircuit (k : ℕ) : Circuit (fastInverse k) (invCost k) := by
  induction k with
  | zero => exact Circuit.scalarInv
  | succ k ih =>
    let Initial := Square (k + 1)
    let WithE := Initial × Square k
    let WithUV := WithE × (Square k × Square k)
    let WithW := WithUV × Square k
    let WithQ := WithW × Square k
    have computeE := Circuit.comp (Circuit.block₁₁ (Circuit.id (X := Initial))) ih
    have inputE := Circuit.id (X := WithE)
    have computeUV := Circuit.pair
      (Circuit.multiply (Circuit.snd inputE) (Circuit.block₁₂ (Circuit.fst inputE)))
      (Circuit.multiply (Circuit.block₂₁ (Circuit.fst inputE)) (Circuit.snd inputE))
    have inputUV := Circuit.id (X := WithUV)
    have original := Circuit.fst (Circuit.fst inputUV)
    have schur := Circuit.sub (Circuit.block₂₂ original)
      (Circuit.multiply (Circuit.block₂₁ original) (Circuit.fst (Circuit.snd inputUV)))
    have computeW := Circuit.comp schur ih
    have inputW := Circuit.id (X := WithW)
    have computeQ := Circuit.multiply (Circuit.fst (Circuit.snd (Circuit.fst inputW)))
      (Circuit.snd inputW)
    have inputQ := Circuit.id (X := WithQ)
    have e := Circuit.snd (Circuit.fst (Circuit.fst (Circuit.fst inputQ)))
    have v := Circuit.snd (Circuit.snd (Circuit.fst (Circuit.fst inputQ)))
    have w := Circuit.snd (Circuit.fst inputQ)
    have q := Circuit.snd inputQ
    have assemble := Circuit.blocks (Circuit.add e (Circuit.multiply q v))
      (Circuit.neg q) (Circuit.neg (Circuit.multiply w v)) w
    refine Circuit.count_eq (Circuit.append computeE
      (Circuit.append computeUV (Circuit.append computeW (Circuit.append computeQ assemble)))) ?_
    simp only [invCost, coord_card_sq, zero_add, add_zero]
    ring

private theorem schur_posDef {i : Type} [Fintype i] [DecidableEq i]
    {A B D : Matrix i i ℝ} (hA : A.PosDef) (h : (fromBlocks A B Bᴴ D).PosDef) :
    (D - Bᴴ * A⁻¹ * B).PosDef := by
  let := hA.isUnit.invertible
  have hs := (Matrix.PosDef.fromBlocks₁₁ B D hA).mp h.posSemidef
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hs.isHermitian ?_
  intro y hy
  let x := -((A⁻¹ * B) *ᵥ y)
  have hv : (x ⊕ᵥ y) ≠ 0 := by
    intro hv
    exact hy (funext fun a => congrFun hv (Sum.inr a))
  have hq := h.dotProduct_mulVec_pos hv
  rw [Matrix.dotProduct_mulVec, Matrix.schur_complement_eq₁₁ B D x y hA.isHermitian] at hq
  simpa [x, Matrix.dotProduct_mulVec] using hq

private theorem inverseStep_correct (k : ℕ) {inv : Square k → Square k}
    (ih : ∀ P, P.PosDef → inv P = P⁻¹)
    (P : Square (k + 1)) (h : P.PosDef) : inverseStep k inv P = P⁻¹ := by
  let A := P.toBlocks₁₁
  let B := P.toBlocks₁₂
  let C := P.toBlocks₂₁
  let D := P.toBlocks₂₂
  have hP : fromBlocks A B C D = P := Matrix.fromBlocks_toBlocks P
  have hA : A.PosDef := h.submatrix Sum.inl_injective
  have hC : C = Bᴴ := by
    ext i j
    exact congrFun (congrFun h.isHermitian.eq (Sum.inr i)) (Sum.inl j) |>.symm
  have hS : (D - C * A⁻¹ * B).PosDef := by
    rw [hC]
    apply schur_posDef hA
    rwa [← hC, hP]
  let := hA.isUnit.invertible
  let : Invertible (D - C * ⅟A * B) := by
    rw [invOf_eq_nonsing_inv]
    exact hS.isUnit.invertible
  let : Invertible (fromBlocks A B C D) := by
    rw [hP]
    exact h.isUnit.invertible
  have hinv := invOf_fromBlocks₁₁_eq A B C D
  simp only [invOf_eq_nonsing_inv] at hinv
  rw [hP] at hinv
  change fromBlocks
    (inv A + (inv A * B * inv (D - C * (inv A * B))) * (C * inv A))
    (-(inv A * B * inv (D - C * (inv A * B))))
    (-(inv (D - C * (inv A * B)) * (C * inv A)))
    (inv (D - C * (inv A * B))) = P⁻¹
  rw [ih A hA, ← mul_assoc C, ih _ hS, hinv]
  simp only [Matrix.mul_assoc]

private theorem fastInverse_correct (k : ℕ) (P : Square k) (h : P.PosDef) :
    fastInverse k P = P⁻¹ := by
  induction k with
  | zero =>
    have hmul : P * fastInverse 0 P = 1 := by
      change (P * Matrix.of (fun (_ _ : Unit) => (P () ())⁻¹) : Matrix Unit Unit ℝ) = 1
      ext i j
      cases i
      cases j
      simp [Matrix.mul_apply, ne_of_gt (h.diag_pos (i := ()))]
    calc
      fastInverse 0 P = P⁻¹ * (P * fastInverse 0 P) := by
        rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp h.isUnit), Matrix.one_mul]
      _ = P⁻¹ := by rw [hmul, Matrix.mul_one]
  | succ k ih => exact inverseStep_correct k ih P h

private theorem pad_gram {i t j : Type} [Fintype i] [Fintype t] [Fintype j]
    [DecidableEq t] (e : i ⊕ t ≃ j) (L M : Matrix i i ℝ) :
    (padMatrix e 1 L)ᵀ * padMatrix e 1 L + (padMatrix e 0 M)ᵀ * padMatrix e 0 M =
      padMatrix e 1 (Lᵀ * L + Mᵀ * M) := by
  simp only [padMatrix, Matrix.diagonal_one, Matrix.diagonal_zero,
    Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv,
    Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.transpose_one,
    Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul,
    add_zero, zero_add]
  change ((fromBlocks (Lᵀ * L) 0 0 (1 : Matrix t t ℝ) +
    fromBlocks (Mᵀ * M) 0 0 0).submatrix e.symm e.symm) = _
  rw [Matrix.fromBlocks_add, add_zero, add_zero, add_zero]

private theorem pad_posDef {i t j : Type} [Fintype i] [Fintype t] [Fintype j]
    [DecidableEq t] (e : i ⊕ t ≃ j) {A : Matrix i i ℝ} (hA : A.PosDef) :
    (padMatrix e 1 A).PosDef := by
  simp only [padMatrix, Matrix.diagonal_one]
  apply Matrix.PosDef.submatrix _ e.symm.injective
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · rw [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, hA.isHermitian.eq]
    simp
  · intro x hx
    let u : i → ℝ := x ∘ Sum.inl
    let v : t → ℝ := x ∘ Sum.inr
    have hquad :
        star x ⬝ᵥ (fromBlocks A 0 0 1 *ᵥ x) =
          star u ⬝ᵥ (A *ᵥ u) + star v ⬝ᵥ ((1 : Matrix t t ℝ) *ᵥ v) := by
      simp [Matrix.fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type,
        u, v, Function.comp_def]
    rw [hquad]
    have h₁ := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA.posSemidef).2 u
    have h₂ := (Matrix.posSemidef_iff_dotProduct_mulVec.mp
      (Matrix.PosDef.one (n := t) (R := ℝ)).posSemidef).2 v
    by_cases hu : u = 0
    · have hv : v ≠ 0 := by
        intro hv
        apply hx
        funext a
        cases a with
        | inl a => exact congrFun hu a
        | inr a => exact congrFun hv a
      exact add_pos_of_nonneg_of_pos h₁ (Matrix.PosDef.one.dotProduct_mulVec_pos hv)
    · exact add_pos_of_pos_of_nonneg (hA.dotProduct_mulVec_pos hu) h₂

private abbrev SolverInput (i : Type) := Matrix i i ℝ × Matrix i i ℝ × (i → ℝ)

private noncomputable def paddedSolve {i t : Type} [DecidableEq t] (k : ℕ)
    (e : i ⊕ t ≃ Coord k) (p : SolverInput i) : i → ℝ :=
  let L := padMatrix e 1 p.1
  let M := padMatrix e 0 p.2.1
  let G := Lᵀ * L + Mᵀ * M
  let Y : Square k := Matrix.of fun a _ => padVector e p.2.2 a
  let X := fastInverse k G * Y
  fun a => X (e (Sum.inl a)) (firstCoord k)

private theorem paddedSolve_circuit {i t : Type} [DecidableEq t] (k : ℕ)
    (e : i ⊕ t ≃ Coord k) :
    ∃ cost ≤ 32 * 7 ^ k, Circuit (paddedSolve k e) cost := by
  let L := fun p : SolverInput i => padMatrix e 1 p.1
  let M := fun p : SolverInput i => padMatrix e 0 p.2.1
  have hL : Circuit L 0 := Circuit.padMat e true (Circuit.fst Circuit.id)
  have hM : Circuit M 0 := Circuit.padMat e false (Circuit.fst (Circuit.snd Circuit.id))
  have hGram := Circuit.add (Circuit.multiply (Circuit.transpose hL) hL)
    (Circuit.multiply (Circuit.transpose hM) hM)
  have hInv := Circuit.comp hGram (inverseCircuit k)
  have hRhs := Circuit.repeatCol (Circuit.padVec e (Circuit.snd (Circuit.snd (Circuit.id (X := SolverInput i)))))
  have hc := Circuit.unpadVec e (Circuit.takeCol (firstCoord k) (Circuit.multiply hInv hRhs))
  refine ⟨_, ?_, hc⟩
  simp only [coord_card_sq, zero_add, add_zero]
  have hm := mulCost_bound k
  have hi := invCost_bound k
  have hp := four_pow_le_seven_pow k
  omega

private theorem paddedSolve_correct {i t : Type} [Fintype i] [Fintype t]
    [DecidableEq t] (k : ℕ) (e : i ⊕ t ≃ Coord k)
    (L M : Matrix i i ℝ) (y : i → ℝ) (h : (Lᵀ * L + Mᵀ * M).PosDef) :
    (Lᵀ * L + Mᵀ * M) *ᵥ paddedSolve k e (L, M, y) = y := by
  let G := Lᵀ * L + Mᵀ * M
  let P := padMatrix e 1 G
  have hP : P.PosDef := pad_posDef e h
  have hSolve : P *ᵥ (P⁻¹ *ᵥ padVector e y) = padVector e y := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hP.isUnit),
      Matrix.one_mulVec]
  have hx : paddedSolve k e (L, M, y) = fun a => (P⁻¹ *ᵥ padVector e y) (e (Sum.inl a)) := by
    unfold paddedSolve
    dsimp only [Prod.fst, Prod.snd]
    rw [pad_gram, fastInverse_correct k P hP]
    rfl
  rw [hx]
  funext a
  have ha := congrFun hSolve (e (Sum.inl a))
  change ((fromBlocks G 0 0 (diagonal fun _ : t => (1 : ℝ))).submatrix e.symm e.symm *ᵥ
    (P⁻¹ *ᵥ padVector e y)) (e (Sum.inl a)) = padVector e y (e (Sum.inl a)) at ha
  rw [Matrix.submatrix_mulVec_equiv, Matrix.fromBlocks_mulVec] at ha
  simpa [Function.comp_def, padVector, G] using ha

private theorem solve_with_cost :
    ∃ C : ℕ, ∀ n : ℕ, ∃ solve : SolverInput (Fin n) → Fin n → ℝ,
      (∃ cost ≤ C * 7 ^ Nat.clog 2 n, Circuit solve cost) ∧
      ∀ (A B L M : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ),
        L.BlockTriangular id → M.BlockTriangular id →
        A = Lᵀ * L → B = Mᵀ * M → (A + B).PosDef →
        (A + B) *ᵥ solve (L, M, y) = y := by
  refine ⟨32, fun n => ?_⟩
  let k := Nat.clog 2 n
  have hn : n ≤ 2 ^ k := Nat.le_pow_clog (by decide) n
  let e : Fin n ⊕ Fin (2 ^ k - n) ≃ Coord k :=
    finSumFinEquiv.trans ((finCongr (by omega)).trans
      (Fintype.equivFinOfCardEq (coord_card k)).symm)
  refine ⟨paddedSolve k e, paddedSolve_circuit k e, ?_⟩
  intro A B L M y _ _ hA hB h
  subst A B
  exact paddedSolve_correct k e L M y h

end OMA.S_mo_131481

theorem OMA.solution : type_of% @OMA.S_mo_131481.main :=
  OMA.S_mo_131481.solve_with_cost
