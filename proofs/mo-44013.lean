import OMAStatements.S_mo_44013

namespace OMA.D_mo_44013

/-- A seven-element non-modular lattice: the subsets of `{0, 1, 2}` except `{1, 2}`, ordered by
inclusion. Element `i` of `Fin 7` is the set with bitmask `m i`; the missing set `{1, 2}`
(bitmask `6`) closes up to the top (bitmask `7`, element `6`). -/
def m (x : Fin 7) : ℕ := if x.val = 6 then 7 else x.val

def bk (k : ℕ) : Fin 7 := ⟨(if k = 6 ∨ k = 7 then 6 else k) % 7, Nat.mod_lt _ (by norm_num)⟩

def le7 (x y : Fin 7) : Prop := Nat.land (m x) (m y) = m x

def inf7 (x y : Fin 7) : Fin 7 := bk (Nat.land (m x) (m y))

def sup7 (x y : Fin 7) : Fin 7 := bk (Nat.lor (m x) (m y))

instance (x y : Fin 7) : Decidable (le7 x y) := Nat.decEq _ _

theorem t_refl : ∀ x, le7 x x := by decide
theorem t_trans : ∀ x y z, le7 x y → le7 y z → le7 x z := by decide
theorem t_anti : ∀ x y, le7 x y → le7 y x → x = y := by decide
theorem t_sl : ∀ x y, le7 x (sup7 x y) := by decide
theorem t_sr : ∀ x y, le7 y (sup7 x y) := by decide
theorem t_sle : ∀ x y z, le7 x z → le7 y z → le7 (sup7 x y) z := by decide
theorem t_il : ∀ x y, le7 (inf7 x y) x := by decide
theorem t_ir : ∀ x y, le7 (inf7 x y) y := by decide
theorem t_lei : ∀ x y z, le7 x y → le7 x z → le7 x (inf7 y z) := by decide
theorem t_bot : ∀ x, le7 0 x := by decide

def E : Type := Fin 7

instance : DecidableEq E := inferInstanceAs (DecidableEq (Fin 7))

instance : Fintype E := inferInstanceAs (Fintype (Fin 7))

instance instLatE : Lattice E where
  le x y := le7 x y
  le_refl := t_refl
  le_trans := t_trans
  le_antisymm := t_anti
  sup := sup7
  le_sup_left := t_sl
  le_sup_right := t_sr
  sup_le := t_sle
  inf := inf7
  inf_le_left := t_il
  inf_le_right := t_ir
  le_inf := t_lei

instance instBotE : OrderBot E where
  bot := (0 : Fin 7)
  bot_le := t_bot

instance (x y : E) : Decidable (x ≤ y) := Nat.decEq _ _

def eu : E := (1 : Fin 7)
def ev : E := (2 : Fin 7)
def ea : E := (3 : Fin 7)
def ew : E := (4 : Fin 7)
def eb : E := (5 : Fin 7)

theorem md_pair (p q : E) (hpq : p ≠ q) (h : p ⊓ q = ⊥) :
    OMA.S_mo_44013.MutuallyDisjoint ({p, q} : Set E) := by
  intro x hx
  rcases hx with rfl | rfl
  · exact ⟨q, by rw [Set.pair_sdiff_left hpq]; exact isLUB_singleton, h⟩
  · exact ⟨p, by rw [Set.pair_sdiff_right hpq]; exact isLUB_singleton, by rw [inf_comm]; exact h⟩

theorem key : ∀ y : E, ev ≤ y → ew ≤ y → eu ⊓ y = ⊥ → False := by decide

theorem not_md : ¬ OMA.S_mo_44013.MutuallyDisjoint
    (Set.image2 (· ⊓ ·) ({ea, ew} : Set E) ({eb, ev} : Set E)) := by
  intro hT
  obtain ⟨y, hy, hy2⟩ := hT eu ⟨ea, Set.mem_insert _ _, eb, Set.mem_insert _ _, by decide⟩
  have hv : ev ≤ y := hy.1 ⟨⟨ea, Set.mem_insert _ _, ev, Set.mem_insert_of_mem _ (Set.mem_singleton _),
    by decide⟩, fun e => absurd (Set.mem_singleton_iff.1 e) (by decide)⟩
  have hw : ew ≤ y := hy.1 ⟨⟨ew, Set.mem_insert_of_mem _ (Set.mem_singleton _), eb, Set.mem_insert _ _,
    by decide⟩, fun e => absurd (Set.mem_singleton_iff.1 e) (by decide)⟩
  exact key y hv hw hy2

end OMA.D_mo_44013

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_44013.main) := fun h =>
  OMA.D_mo_44013.not_md (h _ _ _ (OMA.D_mo_44013.md_pair _ _ (by decide) (by decide))
    (OMA.D_mo_44013.md_pair _ _ (by decide) (by decide)))
