import OMAStatements.S_mo_247926
import Mathlib
open OMA.S_mo_247926
theorem OMA.solution : type_of% @OMA.S_mo_247926.main := by
  intro k _ A B _ _ _ _ f p
  let q := TrivSqZeroExt.fstHom k k k
  have hq : SquareZero q := by
    constructor
    · exact fun x => ⟨TrivSqZeroExt.inl x, rfl⟩
    · intro x y hx hy
      change x.fst = 0 at hx
      change y.fst = 0 at hy
      ext <;> simp [TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, hx, hy]
  constructor
  · intro h u v huv
    have he := congrArg Subtype.val huv
    change u.val.comp f = v.val.comp f at he
    have hs := h (D k) k q hq (v.val.comp f) p (differential f p v).property
    let s : {l : B →ₐ[k] D k // q.comp l = p ∧ l.comp f = v.val.comp f} := ⟨u.val,u.property,he⟩
    let t : {l : B →ₐ[k] D k // q.comp l = p ∧ l.comp f = v.val.comp f} := ⟨v.val,v.property,rfl⟩
    have hst : s.val = t.val := congrArg Subtype.val (hs.elim s t)
    exact Subtype.ext hst
  · intro h v
    obtain ⟨l⟩ := h (D k) k q hq v.val p v.property
    exact ⟨⟨l.val,l.property.1⟩, Subtype.ext l.property.2⟩
