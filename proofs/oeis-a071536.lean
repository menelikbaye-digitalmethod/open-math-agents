import OMAStatements.S_oeis_a071536

open CategoryTheory OMA.S_oeis_a071536

private inductive P | a | b
open P

private def H : P → P → Type
  | a, a | b, b => Bool
  | a, b => Bool ⊕ Bool
  | b, a => Empty

private def cp : {X Y Z : P} → H X Y → H Y Z → H X Z
  | a, a, a, x, y | b, b, b, x, y => xor x y
  | a, a, b, x, .inl i => .inl (xor x i)
  | a, a, b, _, .inr i => .inr i
  | a, b, b, .inl i, _ => .inl i
  | a, b, b, .inr i, y => .inr (xor i y)
  | a, b, a, _, h | b, a, _, h, _ | b, b, a, _, h => nomatch h

private instance : SmallCategory P where
  Hom := H
  id := fun | a | b => false
  comp := @cp
  id_comp := by intro X Y f; cases X <;> cases Y <;> cases f <;> first | rfl | rename_i i; cases i <;> rfl
  comp_id := by intro X Y f; cases X <;> cases Y <;> cases f <;> first | rfl | rename_i i; cases i <;> rfl
  assoc := by intro X Y Z W f g h; cases X <;> cases Y <;> cases Z <;> cases W <;> cases f <;> cases g <;> cases h <;> first | rfl | rename_i i; cases i <;> rfl

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a071536.main) := fun ext => by
  obtain ⟨m, as, ag⟩ := ext P
  let u : Arr P := ⟨a, b, .inl false⟩; let v : Arr P := ⟨a, b, .inr false⟩
  let s : Arr P := ⟨a, a, true⟩; let t : Arr P := ⟨b, b, true⟩
  have hl : m t (m u v) = m u v := by rw [← as, ag a b b (.inl false) true]; rfl
  have hr : m (m u v) s = m u v := by rw [as, ag a a b true (.inr false)]; rfl
  rcases h : m u v with ⟨X, Y, f⟩; rw [h] at hl hr
  cases X <;> cases Y
  · rw [ag a a a true f] at hr; change Bool at f; cases f <;> cases hr
  · change Bool ⊕ Bool at f
    cases f with
    | inl i => rw [ag a a b true (.inl i)] at hr; cases i <;> cases hr
    | inr i => rw [ag a b b (.inr i) true] at hl; cases i <;> cases hl
  · exact nomatch f
  · rw [ag b b b f true] at hl; change Bool at f; cases f <;> cases hl
