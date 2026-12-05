import Mathlib

/-! # Homology and Burnside ring
https://mathoverflow.net/questions/202628

We read the face formula as insertion of an identity coordinate, retaining the
stated summation bounds (the last coordinate is never the inserted one).
Only the additive group of the Burnside ring enters homology. We present it by
finite permutation actions modulo equivariant isomorphism and disjoint union.
-/
namespace OMA.S_mo_202628
noncomputable section
structure Act (H : Type) [Group H] where
  X : Type
  fin : Finite X
  act : H →* Equiv.Perm X

variable {H K L : Type} [Group H] [Group K] [Group L]
def Act.res (a : Act H) (f : K →* H) : Act K := ⟨a.X, a.fin, a.act.comp f⟩
def Act.Iso (a b : Act H) : Prop := ∃ e : a.X ≃ b.X, ∀ h x, e (a.act h x) = b.act h (e x)
def Act.union (a b : Act H) : Act H := by
  letI := a.fin
  letI := b.fin
  exact ⟨a.X ⊕ b.X, inferInstance, (Equiv.Perm.sumCongrHom _ _).comp (a.act.prod b.act)⟩
abbrev ofA (a : Act H) := FreeAbelianGroup.of a
inductive Rel (H : Type) [Group H] : FreeAbelianGroup (Act H) → Prop where
  | iso (a b : Act H) (h : a.Iso b) : Rel H (ofA a - ofA b)
  | union (a b : Act H) : Rel H (ofA (a.union b) - (ofA a + ofA b))
abbrev N (H : Type) [Group H] := AddSubgroup.closure {x | Rel H x}
abbrev B (H : Type) [Group H] := FreeAbelianGroup (Act H) ⧸ N H
def res (f : K →* H) : B H →+ B K := by
  let q := QuotientAddGroup.mk' (N K)
  let p : FreeAbelianGroup (Act H) →+ B K := FreeAbelianGroup.lift (fun a => q (ofA (a.res f)))
  apply QuotientAddGroup.lift _ p
  apply (AddSubgroup.closure_le _).2
  intro x hx
  change p x = 0
  cases hx with
  | iso a b h =>
    obtain ⟨e, he⟩ := h
    change p (ofA a - ofA b) = 0
    rw [map_sub]
    change q (ofA (a.res f)) - q (ofA (b.res f)) = 0
    rw [← map_sub]
    apply (QuotientAddGroup.eq_zero_iff _).2
    exact AddSubgroup.subset_closure (Rel.iso _ _ ⟨e, fun k => he (f k)⟩)
  | union a b =>
    rw [map_sub, map_add]
    change q (ofA ((a.union b).res f)) - (q (ofA (a.res f)) + q (ofA (b.res f))) = 0
    rw [← map_add, ← map_sub]
    apply (QuotientAddGroup.eq_zero_iff _).2
    exact AddSubgroup.subset_closure (Rel.union (a.res f) (b.res f))

abbrev P (G : Type) (n : ℕ) := Fin (n+1) → G
def ins (G : Type) [Group G] {n : ℕ} (i : Fin (n+2)) : P G n →* P G (n+1) where
  toFun x := i.insertNth 1 x
  map_one' := by ext j; refine i.succAboveCases ?_ (fun k => ?_) j <;> simp
  map_mul' x y := by ext j; refine i.succAboveCases ?_ (fun k => ?_) j <;> simp

def d (G : Type) [Group G] (n : ℕ) (x : B (P G (n+1))) : B (P G n) :=
  ∑ i : Fin (n+1), ((-1 : ℤ)^i.val) • res (ins G i.castSucc) x

/-- H₀ vanishes (d₀ is onto), and in every higher degree every cycle bounds. -/
theorem main : ∀ (G : Type) [Group G] [Finite G], Function.Surjective (d G 0) ∧
    ∀ n x, d G n x = 0 → ∃ y, d G (n+1) y = x := by sorry
end
end OMA.S_mo_202628
