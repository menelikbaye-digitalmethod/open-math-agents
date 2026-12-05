import OMAStatements.S_mo_373782
import Mathlib
open OMA.S_mo_373782
private noncomputable def F (f : C → ℂ) (x : V) : ℂ :=
  if x = (0,0) then f 0 else if x = (0,1) then f 2 else if x = (1,0) then ((1+Complex.I)*f 1 + (1-Complex.I)*f 3)/2 else ((1-Complex.I)*f 1 + (1+Complex.I)*f 3)/2
private noncomputable def H (g : V → ℂ) (x : C) : ℂ :=
  if x = 0 then g (0,0) else if x = 2 then g (0,1) else if x = 1 then ((1-Complex.I)*g (1,0)+(1+Complex.I)*g (1,1))/2 else ((1+Complex.I)*g (1,0)+(1-Complex.I)*g (1,1))/2
private lemma sc (f : C → ℂ) : ∑ x, f x = f 0 + f 1 + f 2 + f 3 := by
  rw [show (Finset.univ : Finset C) = {0,1,2,3} by decide]; simp +decide; ring
private lemma sv (f : V → ℂ) : ∑ x, f x = f (0,0) + f (0,1) + f (1,0) + f (1,1) := by
  rw [show (Finset.univ : Finset V) = {(0,0),(0,1),(1,0),(1,1)} by decide]; simp +decide; ring
private lemma vc : ∀ x : V, x=(0,0) ∨ x=(0,1) ∨ x=(1,0) ∨ x=(1,1) := by decide
private lemma cc : ∀ x : C, x=0 ∨ x=1 ∨ x=2 ∨ x=3 := by decide
private noncomputable def E : (C → ℂ) ≃ₗ[ℂ] (V → ℂ) := {
      toFun := F
      invFun := H
      left_inv := by intro f; funext x; rcases cc x with h|h|h|h <;> subst x <;> simp +decide [F,H] <;> ring_nf <;> try simp [Complex.I_sq] <;> ring
      right_inv := by intro g; funext x; rcases vc x with h|h|h|h <;> subst x <;> simp +decide [F,H] <;> ring_nf <;> try simp [Complex.I_sq] <;> ring
      map_add' := by intro f g; funext x; simp only [Pi.add_apply,F]; split_ifs <;> ring
      map_smul' := by intro c f; funext x; simp only [Pi.smul_apply, RingHom.id_apply,smul_eq_mul,F]; split_ifs <;> ring }
set_option maxHeartbeats 0 in
theorem OMA.solution : type_of% @OMA.S_mo_373782.main := by
  constructor
  · rintro ⟨e⟩
    have h : ∀ v : V, v+v=0 := by decide
    have k := h (e 1)
    rw [← map_add, ← e.map_zero] at k
    exact (by decide : (1:C)+1 ≠ 0) (e.injective k)
  · refine ⟨E, ?_, ?_, ?_⟩
    · intro f g; funext x; change F (conv f g) x = conv (F f) (F g) x
      rcases vc x with h|h|h|h <;> subst x <;> simp +decide [conv,sc,sv,F] <;> ring_nf! <;> try simp [Complex.I_sq] <;> ring!
    · intro f; funext x; change F (adj f) x = adj (F f) x
      rcases vc x with h|h|h|h <;> subst x <;> simp +decide [adj,F,Complex.star_def] <;> ring!
    · intro z; funext x; change F (diag z) x = diag z x
      rcases vc x with h|h|h|h <;> subst x <;> simp +decide [F,diag]
