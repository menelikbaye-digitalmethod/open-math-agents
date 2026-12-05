import OMAStatements.S_mo_392653
import Mathlib
open OMA.S_mo_392653 WeierstrassCurve.Affine

theorem OMA.solution : type_of% @OMA.S_mo_392653.main := by
  intro K L _ _ _ _ _ _ _ _ _ E _ hpos
  classical
  have hadd (A B : (E.baseChange L).toAffine.Point) : tr E (A + B) = tr E A + tr E B := by
    simp [tr, Finset.sum_add_distrib]
  have hsm (n : ℕ) (A : (E.baseChange L).toAffine.Point) : tr E (n • A) = n • tr E A := by
    induction n with
    | zero => simp [tr]
    | succ n ih => simp [succ_nsmul, hadd, ih]
  have hfix (s : L ≃ₐ[K] L) (P) :
      Point.map (W' := E) s.toAlgHom (inc E P) = inc E P := by
    cases P with
    | zero => rfl
    | some x y h =>
      simp only [inc, Point.map, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      congr 1 <;> exact s.toAlgHom.commutes _
  have hbase (P) : tr E (inc (L := L) E P) = Nat.card (L ≃ₐ[K] L) • inc E P := by
    simp [tr, hfix, Nat.card_eq_fintype_card]
  constructor
  · intro h p _ _ P
    obtain ⟨Q, hQ⟩ := h P
    exact ⟨Q, 0, by simp [hQ]⟩
  · intro h P
    let d := Nat.card (L ≃ₐ[K] L)
    have hd : d ≠ 0 := Nat.card_pos.ne'
    have step (n : ℕ) : n ∣ d → ∀ A, ∃ Q B, inc (L := L) E A = tr E Q + n • inc E B := by
      induction n using Nat.recOnMul with
      | zero => intro hz; exact (hd (zero_dvd_iff.mp hz)).elim
      | one => intro _ A; exact ⟨0, A, by simp [tr]⟩
      | prime p hp => exact h p hp
      | mul a b ha hb =>
        intro hab A
        obtain ⟨Q, B, hB⟩ := ha (dvd_trans (dvd_mul_right a b) hab) A
        obtain ⟨U, C, hC⟩ := hb (dvd_trans (dvd_mul_left b a) hab) B
        exact ⟨Q + a • U, C, by rw [hB, hC, hadd, hsm, nsmul_add, mul_smul, add_assoc]⟩
    obtain ⟨Q, B, hB⟩ := step d dvd_rfl P
    exact ⟨Q + inc E B, by rw [hadd, hbase]; exact hB.symm⟩
