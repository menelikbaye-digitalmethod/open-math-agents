import OMAStatements.S_mo_478653
import Mathlib

theorem OMA.aux_mo478653_key {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    (q : QuadraticForm (ZMod 2) V) :
    (∑ x : V, OMA.S_mo_478653.sign (q x)) ^ 2 =
      (Fintype.card V : ℤ) * ∑ x : V, (if ∀ y : V, q.polarBilin x y = 0
        then OMA.S_mo_478653.sign (q x) else 0) := by
  classical
  set sg := OMA.S_mo_478653.sign with hsg
  have hmul : ∀ a b : ZMod 2, sg (a + b) = sg a * sg b := by
    rw [hsg]; unfold OMA.S_mo_478653.sign; decide
  have hsq : ∀ a : ZMod 2, sg a * sg a = 1 := by
    rw [hsg]; unfold OMA.S_mo_478653.sign; decide
  have hneg : ∀ a : ZMod 2, sg (a + 1) = - sg a := by
    rw [hsg]; unfold OMA.S_mo_478653.sign; decide
  have h01 : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
  have hcomm : ∀ x y : V, q.polarBilin x y = q.polarBilin y x := by
    intro x y
    simp only [QuadraticMap.polarBilin_apply_apply]
    exact QuadraticMap.polar_comm _ _ _
  have hadd : ∀ x z : V, q (x + z) = q x + q z + q.polarBilin x z := by
    intro x z
    simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar]
    ring
  have inner : ∀ z : V, ∑ x : V, sg (q.polarBilin x z) =
      if ∀ y : V, q.polarBilin z y = 0 then (Fintype.card V : ℤ) else 0 := by
    intro z
    split_ifs with h
    · have : ∀ x, q.polarBilin x z = 0 := fun x => by rw [hcomm]; exact h x
      simp only [this]
      rw [hsg]
      simp [OMA.S_mo_478653.sign]
    · obtain ⟨y0, hy0⟩ := not_forall.mp h
      have hy1 : q.polarBilin y0 z = 1 := h01 _ (by rw [hcomm]; exact hy0)
      have e : ∑ x : V, sg (q.polarBilin x z) = ∑ x : V, sg (q.polarBilin (x + y0) z) :=
        (Equiv.sum_comp (Equiv.addRight y0) (fun x => sg (q.polarBilin x z))).symm
      have e2 : ∑ x : V, sg (q.polarBilin (x + y0) z) = - ∑ x : V, sg (q.polarBilin x z) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [map_add, LinearMap.add_apply, hy1, hneg]
      linarith
  rw [sq, Finset.sum_mul_sum]
  have step : ∀ x : V, ∑ y : V, sg (q x) * sg (q y) =
      ∑ z : V, sg (q z) * sg (q.polarBilin x z) := by
    intro x
    rw [← Equiv.sum_comp (Equiv.addLeft x)]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    simp only [Equiv.coe_addLeft]
    rw [hadd, hmul, hmul]
    calc sg (q x) * (sg (q x) * sg (q z) * sg (q.polarBilin x z))
        = (sg (q x) * sg (q x)) * (sg (q z) * sg (q.polarBilin x z)) := by ring
      _ = _ := by rw [hsq, one_mul]
  rw [Finset.sum_congr rfl (fun x _ => step x), Finset.sum_comm]
  simp_rw [← Finset.mul_sum, inner, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  split_ifs <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_478653.main := by
  intro n S q
  unfold OMA.S_mo_478653.quadraticSum OMA.S_mo_478653.radicalSum
  let _ : Fintype S := Fintype.ofFinite S
  rw [Nat.card_eq_fintype_card]
  convert OMA.aux_mo478653_key (q.comp S.subtype) using 3
