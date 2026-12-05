import OMAStatements.S_mo_142842

namespace Mo142842

private abbrev Word := BitVec 4

private instance : Fintype Word :=
  Fintype.ofEquiv (Fin 16) (BitVec.equivFin (m := 4)).toEquiv.symm

private def bitTerm (v w : Word) (i j : ℕ) (entry : Word) : Word :=
  if v.getLsbD i && w.getLsbD j then entry else 0

-- The nonzero entries of the cocycle matrix, with indices starting at the low bit.
private def cocycle (v w : Word) : Word :=
  bitTerm v w 0 1 4 ^^^ bitTerm v w 0 2 1 ^^^ bitTerm v w 0 3 2 ^^^
    bitTerm v w 1 2 2 ^^^ bitTerm v w 1 3 3 ^^^ bitTerm v w 2 3 8

private def shift (v : Word) : Word :=
  (if v.getLsbD 1 then 5 else 0) ^^^ (if v.getLsbD 3 then 9 else 0)

private def commutator (z v : Word) : Word :=
  cocycle z v ^^^ cocycle v z

private theorem cocycle_zero_left : ∀ v : Word, cocycle 0 v = 0 := by decide

private theorem cocycle_zero_right : ∀ v : Word, cocycle v 0 = 0 := by decide

set_option maxHeartbeats 3000000 in
private theorem cocycle_assoc : ∀ v w u : Word,
    cocycle v w ^^^ cocycle (v ^^^ w) u = cocycle w u ^^^ cocycle v (w ^^^ u) := by
  decide

private theorem shift_add : ∀ v w : Word, shift (v ^^^ w) = shift v ^^^ shift w := by
  decide

set_option maxHeartbeats 3000000 in
private theorem pair_certificate : ∀ v w : Word, cocycle v w = cocycle w v →
    ∃ z : Word, shift v = commutator z v ∧ shift w = commutator z w := by
  decide

private theorem outer_certificate : ∀ z : Word, ∃ v : Word, shift v ≠ commutator z v := by
  decide

private structure ExampleGroup where
  vector : Word
  central : Word

private instance : Finite ExampleGroup :=
  Finite.of_injective (fun x : ExampleGroup => (x.vector, x.central)) (by
    intro ⟨v, a⟩ ⟨w, b⟩ h
    cases h
    rfl)

private def multiply (x y : ExampleGroup) : ExampleGroup :=
  ⟨x.vector ^^^ y.vector, (x.central ^^^ y.central) ^^^ cocycle x.vector y.vector⟩

private def inverse (x : ExampleGroup) : ExampleGroup :=
  ⟨x.vector, x.central ^^^ cocycle x.vector x.vector⟩

private instance : Group ExampleGroup where
  mul := multiply
  one := ⟨0, 0⟩
  inv := inverse
  mul_assoc x y z := by
    change multiply (multiply x y) z = multiply x (multiply y z)
    simp only [multiply]
    congr 1
    · exact BitVec.xor_assoc _ _ _
    · calc
        _ = ((x.central ^^^ y.central) ^^^ z.central) ^^^
              (cocycle x.vector y.vector ^^^ cocycle (x.vector ^^^ y.vector) z.vector) := by
          ac_rfl
        _ = ((x.central ^^^ y.central) ^^^ z.central) ^^^
              (cocycle y.vector z.vector ^^^ cocycle x.vector (y.vector ^^^ z.vector)) := by
          rw [cocycle_assoc]
        _ = _ := by ac_rfl
  one_mul x := by
    change multiply ⟨0, 0⟩ x = x
    rcases x with ⟨v, a⟩
    change ExampleGroup.mk (0 ^^^ v) ((0 ^^^ a) ^^^ cocycle 0 v) = ⟨v, a⟩
    rw [cocycle_zero_left]
    simp
  mul_one x := by
    change multiply x ⟨0, 0⟩ = x
    rcases x with ⟨v, a⟩
    change ExampleGroup.mk (v ^^^ 0) ((a ^^^ 0) ^^^ cocycle v 0) = ⟨v, a⟩
    rw [cocycle_zero_right]
    simp
  inv_mul_cancel x := by
    change multiply (inverse x) x = ⟨0, 0⟩
    simp [multiply, inverse]

private def shiftElement (x : ExampleGroup) : ExampleGroup :=
  ⟨x.vector, x.central ^^^ shift x.vector⟩

private theorem shift_involutive (x : ExampleGroup) : shiftElement (shiftElement x) = x := by
  cases x
  simp [shiftElement]

private def alpha : MulAut ExampleGroup where
  toFun := shiftElement
  invFun := shiftElement
  left_inv := shift_involutive
  right_inv := shift_involutive
  map_mul' x y := by
    change shiftElement (multiply x y) = multiply (shiftElement x) (shiftElement y)
    simp only [shiftElement, multiply, shift_add]
    congr 1
    ac_rfl

private theorem commute_cocycle {x y : ExampleGroup} (h : Commute x y) :
    cocycle x.vector y.vector = cocycle y.vector x.vector := by
  have hcentral := congrArg ExampleGroup.central h.eq
  change (x.central ^^^ y.central) ^^^ cocycle x.vector y.vector =
    (y.central ^^^ x.central) ^^^ cocycle y.vector x.vector at hcentral
  rw [BitVec.xor_comm y.central x.central] at hcentral
  exact (BitVec.xor_right_inj _).mp hcentral

-- Cancel the conjugator on the right and compare the two coordinates of the products.
private theorem conjugates_iff (z x : ExampleGroup) :
    alpha x = MulAut.conj z x ↔ shift x.vector = commutator z.vector x.vector := by
  rw [MulAut.conj_apply, eq_comm (a := alpha x), mul_inv_eq_iff_eq_mul]
  change multiply z x = multiply (shiftElement x) z ↔ _
  have hv : z.vector ^^^ x.vector = x.vector ^^^ z.vector := BitVec.xor_comm _ _
  have hc :
      ((x.central ^^^ shift x.vector) ^^^ z.central) ^^^ cocycle x.vector z.vector =
        (z.central ^^^ x.central) ^^^ (shift x.vector ^^^ cocycle x.vector z.vector) := by
    ac_rfl
  simp only [multiply, shiftElement, ExampleGroup.mk.injEq, hv, true_and, hc,
    BitVec.xor_right_inj, commutator]
  constructor
  · intro h
    rw [h, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  · intro h
    rw [h, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

end Mo142842

open Mo142842 in
theorem OMA.solution : type_of% @OMA.S_mo_142842.main := by
  refine ⟨ExampleGroup, inferInstance, inferInstance, alpha, ?_, ?_⟩
  · intro z h
    obtain ⟨v, hv⟩ := outer_certificate z.vector
    have hAt : alpha ⟨v, 0⟩ = MulAut.conj z ⟨v, 0⟩ := DFunLike.congr_fun h ⟨v, 0⟩
    exact hv ((conjugates_iff z ⟨v, 0⟩).mp hAt)
  · intro a b hab
    obtain ⟨z, ha, hb⟩ := pair_certificate a.vector b.vector (commute_cocycle hab)
    exact ⟨⟨z, 0⟩, (conjugates_iff ⟨z, 0⟩ a).mpr ha, (conjugates_iff ⟨z, 0⟩ b).mpr hb⟩
