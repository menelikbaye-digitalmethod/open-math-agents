import Mathlib

/-! # Completion and convergence of spectral sequence
Source: https://mathoverflow.net/questions/224989

Test the proposed preservation on the class of two-column sequences supported
at (0,1) and (1,0) from page 2 onwards. All differentials are forced zero;
strong convergence to a group in degree 1 means exactly a two-step filtration
with the indicated graded pieces, i.e. the extension condition below. Conversely
any such extension gives this sequence by filtering the degree-1 complex by
the image of the injection. No compatibility of the *new* extension maps with
the old ones is demanded.
-/
namespace OMA.S_mo_224989

variable (p : ℕ) (A : Type) [AddCommGroup A]

/-- The subgroup p^n A. -/
def powers (n : ℕ) : AddSubgroup A where
  carrier := {x | ∃ y : A, (p^n) • y = x}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩; exact ⟨a+b, nsmul_add ..⟩
  neg_mem' := by rintro _ ⟨a,rfl⟩; exact ⟨-a, by simp⟩

abbrev red (n : ℕ) := QuotientAddGroup.mk' (powers p A n)

/-- Inverse limit of A/p^n A: adjacent residues agree under reduction iff
they admit a common representative. -/
def completion : AddSubgroup (∀ n : ℕ, A ⧸ powers p A n) where
  carrier := {x | ∀ n, ∃ a : A, red p A n a = x n ∧ red p A (n+1) a = x (n+1)}
  zero_mem' := by intro n; exact ⟨0,map_zero _,map_zero _⟩
  add_mem' := by
    intro x y hx hy n
    obtain ⟨a,h,k⟩ := hx n
    obtain ⟨b,h',k'⟩ := hy n
    exact ⟨a+b, by simp [map_add,h,h'], by simp [map_add,k,k']⟩
  neg_mem' := by
    intro x hx n
    obtain ⟨a,h,k⟩ := hx n
    exact ⟨-a, by simp [map_neg,h], by simp [map_neg,k]⟩

/-- Existence of the finite abutment filtration with associated graded L,R. -/
def Abuts (L R G : Type) [AddCommGroup L] [AddCommGroup R] [AddCommGroup G] : Prop :=
  ∃ (i : L →+ G) (q : G →+ R), Function.Injective i ∧ Function.Surjective q ∧ i.range = q.ker

theorem main : ∀ (p : ℕ), p.Prime → ∀ (L R G : Type) [AddCommGroup L] [AddCommGroup R] [AddCommGroup G], Abuts L R G → Abuts (completion p L) (completion p R) (completion p G) := by sorry
end OMA.S_mo_224989
