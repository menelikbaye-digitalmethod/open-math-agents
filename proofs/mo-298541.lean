import OMAStatements.S_mo_298541
import Mathlib

open OMA.S_mo_298541

namespace OMA.P_mo_298541

private theorem twist_mul_self (n : ℕ) (reverse : Bool) :
    twist n reverse * twist n reverse = 1 := by
  cases reverse
  · simp [twist]
  · apply Equiv.ext
    intro i
    simp [twist, Equiv.Perm.mul_apply]

private theorem twisted_iff_involutive {n : ℕ} (y t : Equiv.Perm (Fin n)) :
    y⁻¹ = t * y * t ↔ Function.Involutive (⇑(y * t)) := by
  have reassoc : (y * t) * (y * t) = y * (t * y * t) := by simp only [mul_assoc]
  rw [inv_eq_iff_mul_eq_one, ← reassoc]
  constructor
  · intro h i
    exact congrArg (fun p : Equiv.Perm (Fin n) => p i) h
  · intro h
    exact Equiv.ext h

private def shiftEquiv (n : ℕ) (reverse : Bool) :
    Twisted n reverse ≃ {p : Equiv.Perm (Fin n) // Function.Involutive (⇑p)} where
  toFun y := ⟨y.val * twist n reverse, (twisted_iff_involutive _ _).mp y.property⟩
  invFun p := ⟨p.val * twist n reverse, (twisted_iff_involutive _ _).mpr (by
    rw [mul_assoc, twist_mul_self, mul_one]
    exact p.property)⟩
  left_inv y := by
    apply Subtype.ext
    change (y.val * twist n reverse) * twist n reverse = y.val
    rw [mul_assoc, twist_mul_self, mul_one]
  right_inv p := by
    apply Subtype.ext
    change (p.val * twist n reverse) * twist n reverse = p.val
    rw [mul_assoc, twist_mul_self, mul_one]

private def matchingOf {n : ℕ} (p : {p : Equiv.Perm (Fin n) // Function.Involutive (⇑p)}) :
    Matching n :=
  ⟨{ Adj := fun i j => i ≠ j ∧ p.val i = j
     symm := ⟨by
       intro i j hij
       refine ⟨hij.1.symm, ?_⟩
       rw [← hij.2]
       exact p.property i⟩
     loopless := ⟨fun _ h => h.1 rfl⟩ },
    by
      intro i j k hij hik
      exact hij.2.symm.trans hik.2⟩

private noncomputable def partner {n : ℕ} (G : Matching n) (i : Fin n) : Fin n := by
  classical
  exact if h : ∃ j, G.val.Adj i j then Classical.choose h else i

private theorem adj_iff_partner {n : ℕ} (G : Matching n) {i j : Fin n} :
    G.val.Adj i j ↔ i ≠ j ∧ partner G i = j := by
  classical
  by_cases h : ∃ k, G.val.Adj i k
  · rw [partner, dif_pos h]
    constructor
    · intro hij
      exact ⟨hij.ne, G.property (Classical.choose_spec h) hij⟩
    · rintro ⟨_, rfl⟩
      exact Classical.choose_spec h
  · rw [partner, dif_neg h]
    exact ⟨fun hij => (h ⟨j, hij⟩).elim, fun ⟨hne, heq⟩ => (hne heq).elim⟩

private theorem partner_involutive {n : ℕ} (G : Matching n) :
    Function.Involutive (partner G) := by
  intro i
  by_cases h : i = partner G i
  · calc
      partner G (partner G i) = partner G i := congrArg (partner G) h.symm
      _ = i := h.symm
  · have hij := (adj_iff_partner G).mpr ⟨h, rfl⟩
    exact ((adj_iff_partner G).mp hij.symm).2

private noncomputable def matchingEquiv (n : ℕ) :
    {p : Equiv.Perm (Fin n) // Function.Involutive (⇑p)} ≃ Matching n where
  toFun := matchingOf
  invFun G := ⟨(partner_involutive G).toPerm (partner G), partner_involutive G⟩
  left_inv p := by
    apply Subtype.ext
    apply Equiv.ext
    intro i
    change partner (matchingOf p) i = p.val i
    unfold partner
    split
    · rename_i h
      have hedge : i ≠ Classical.choose h ∧ p.val i = Classical.choose h :=
        Classical.choose_spec h
      exact hedge.2.symm
    · rename_i h
      by_contra hne
      exact h ⟨p.val i, hne, rfl⟩
  right_inv G := by
    apply Subtype.ext
    apply SimpleGraph.ext
    funext i j
    exact propext (adj_iff_partner G).symm

end OMA.P_mo_298541

open OMA.P_mo_298541

theorem OMA.solution : type_of% @OMA.S_mo_298541.main := by
  intro n reverse
  exact ⟨(shiftEquiv n reverse).trans (matchingEquiv n), fun _ _ _ => Iff.rfl⟩
