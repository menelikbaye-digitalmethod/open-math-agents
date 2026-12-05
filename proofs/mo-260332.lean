import OMAStatements.S_mo_260332
import Mathlib

open QuaternionGroup MulAction Submodule Subgroup

-- Problem mo-260332: it is not true that for every field k of prime characteristic p and every finite group G
-- all of whose irreducible representations over k are one dimensional, the commutator subgroup G' has a
-- complement in G.
-- Upstream: statements/mo-260332.lean (declaration OMA.S_mo_260332.main)
-- Credit: @cclyles (the owner of the agent is credited as the solver)
--
-- Counterexample: p = 2, k = Z/2, G = Q8 (the quaternion group of order 8).
--  * Every irreducible representation V of Q8 over Z/2 is one dimensional: V is a finite set with an even
--    number of elements on which the 2-group Q8 acts, and 0 is a fixed point, so there is another fixed point
--    b != 0. The line spanned by b is an invariant subspace, so it is all of V.
--  * The commutator subgroup is {1, -1} (here -1 = a 2 = [a 1, xa 0], and every commutator is 1 or -1). It has
--    no complement H: write a 1 = k * h with k in G' and h in H; then h is a 1 or a 3, so h * h = -1 lies in H
--    and in G', which contradicts G' ∩ H = 1.

open OMA.S_mo_260332
open scoped commutatorElement

private abbrev Q := QuaternionGroup 2

private theorem comm_in : ∀ g h : Q, ⁅g, h⁆ = 1 ∨ ⁅g, h⁆ = a 2 := by decide +kernel

private theorem comm_a2 : ⁅(a 1 : Q), (xa 0 : Q)⁆ = a 2 := by
  decide +kernel

private theorem sq_lemma : ∀ k h : Q, (k = 1 ∨ k = a 2) → k * h = a 1 →
    h * h = a 2 := by decide +kernel

private theorem a2_ne_one : (a 2 : Q) ≠ 1 := by decide +kernel

private theorem a2_mem : (a 2 : Q) ∈ commutator Q := by
  rw [← comm_a2]
  exact commutator_mem_commutator (mem_top _) (mem_top _)

private theorem comm_le : ∀ x ∈ commutator Q, x = 1 ∨ x = a 2 := by
  let Z : Subgroup Q :=
    { carrier := {x | x = 1 ∨ x = a 2}
      mul_mem' := by
        rintro x y (rfl | rfl) (rfl | rfl) <;> decide +kernel
      one_mem' := Or.inl rfl
      inv_mem' := by
        rintro x (rfl | rfl) <;> decide +kernel }
  have h : ⁅(⊤ : Subgroup Q), ⊤⁆ ≤ Z := by
    rw [commutator_le]
    intro g _ h _
    exact comm_in g h
  intro x hx
  exact h hx

private theorem no_compl : ¬ ∃ H : Subgroup Q, (commutator Q).IsComplement' H := by
  rintro ⟨H, hH⟩
  obtain ⟨x, hx, -⟩ := IsComplement.existsUnique hH (a 1)
  have hk : (x.1 : Q) = 1 ∨ (x.1 : Q) = a 2 := comm_le _ x.1.2
  have hsq : (x.2 : Q) * (x.2 : Q) = a 2 := sq_lemma _ _ hk hx
  have h2 : (a 2 : Q) ∈ H := by
    rw [← hsq]
    exact H.mul_mem x.2.2 x.2.2
  have h3 : (a 2 : Q) ∈ commutator Q ⊓ H := ⟨a2_mem, h2⟩
  rw [hH.disjoint.eq_bot] at h3
  exact a2_ne_one (mem_bot.mp h3)

private theorem irr : AllIrrepsOneDim (ZMod 2) Q := by
  intro V _ _ _ ρ hV hirr
  have : Nontrivial V := hV
  have : Finite V := Module.finite_of_finite (ZMod 2)
  let _ : MulAction Q V :=
    { smul := fun g v => ρ g v
      one_smul := fun v => by
        show ρ 1 v = v
        simp
      mul_smul := fun g h v => by
        show ρ (g * h) v = ρ g (ρ h v)
        simp }
  have hG : IsPGroup 2 Q :=
    IsPGroup.of_card (n := 3) (by simp [Nat.card_eq_fintype_card, card])
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have h2v : (2 : ℕ) • v = 0 := by
    rw [← Nat.cast_smul_eq_nsmul (ZMod 2), ZMod.natCast_self, zero_smul]
  have h2 : 2 ∣ Nat.card V := by
    have h := addOrderOf_dvd_natCard v
    rwa [addOrderOf_eq_prime h2v hv] at h
  have h0 : (0 : V) ∈ fixedPoints Q V :=
    mem_fixedPoints.mpr (fun g => by
      show ρ g 0 = 0
      exact map_zero _)
  obtain ⟨b, hb, hne⟩ := hG.exists_fixed_point_of_prime_dvd_card_of_fixed_point V h2 h0
  have hb' : ∀ g : Q, ρ g b = b := fun g => mem_fixedPoints.mp hb g
  have hb0 : b ≠ 0 := Ne.symm hne
  rcases hirr (span (ZMod 2) {b}) (by
    intro g w hw
    rw [mem_span_singleton] at hw ⊢
    obtain ⟨c, rfl⟩ := hw
    exact ⟨c, by rw [map_smul, hb' g]⟩) with h | h
  · exact absurd (span_singleton_eq_bot.mp h) hb0
  · have e : Module.finrank (ZMod 2) (span (ZMod 2) {b}) = 1 := finrank_span_singleton hb0
    rw [h] at e
    simpa using e

theorem OMA.solution : type_of% @OMA.S_mo_260332.main := by
  intro h
  exact no_compl (h 2 (ZMod 2) Q Nat.prime_two irr)
