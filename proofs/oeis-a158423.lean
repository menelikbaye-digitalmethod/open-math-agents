import OMAStatements.S_oeis_a158423
import Mathlib

namespace OMA.S_oeis_a158423
open Equiv Finset

theorem contains_inv {n k : ℕ} {π : Perm (Fin n)} {σ : Perm (Fin k)} (h : Contains π σ) :
    Contains π⁻¹ σ⁻¹ := by
  obtain ⟨f, hf⟩ := h
  have hm : StrictMono (fun j : Fin k => π (f (σ⁻¹ j))) := by
    intro j j' hjj'
    have := (hf (σ⁻¹ j) (σ⁻¹ j')).2 (by simpa using hjj')
    exact this
  refine ⟨OrderEmbedding.ofStrictMono _ hm, ?_⟩
  intro i j
  simp [f.lt_iff_lt]

def rc {n : ℕ} (π : Perm (Fin n)) : Perm (Fin n) := (Fin.revPerm.trans π).trans Fin.revPerm

theorem rc_apply {n : ℕ} (π : Perm (Fin n)) (i : Fin n) : rc π i = Fin.rev (π (Fin.rev i)) := rfl

theorem rc_rc {n : ℕ} (π : Perm (Fin n)) : rc (rc π) = π := by
  ext i; simp [rc_apply]

theorem contains_rc {n k : ℕ} {π : Perm (Fin n)} {σ : Perm (Fin k)} (h : Contains π σ) :
    Contains (rc π) (rc σ) := by
  obtain ⟨f, hf⟩ := h
  have hm : StrictMono (fun i : Fin k => Fin.rev (f (Fin.rev i))) := by
    intro i j hij
    have : Fin.rev j < Fin.rev i := Fin.rev_lt_rev.2 hij
    exact Fin.rev_lt_rev.2 (f.strictMono this)
  refine ⟨OrderEmbedding.ofStrictMono _ hm, ?_⟩
  intro i j
  simp only [OrderEmbedding.coe_ofStrictMono, rc_apply, Fin.rev_rev, Fin.rev_lt_rev]
  exact hf (Fin.rev j) (Fin.rev i)

def T {n : ℕ} (π : Perm (Fin n)) : Perm (Fin n) := (rc π)⁻¹

theorem contains_T {n k : ℕ} {π : Perm (Fin n)} {σ : Perm (Fin k)} :
    Contains (T π) (T σ) ↔ Contains π σ := by
  constructor
  · intro h
    have h1 := contains_inv h
    simp only [T, inv_inv] at h1
    have h2 := contains_rc h1
    rwa [rc_rc, rc_rc] at h2
  · intro h
    exact contains_inv (contains_rc h)

theorem T_pat : T pat12453 = pat23145 := by
  ext i; fin_cases i <;> decide

def Te (n : ℕ) : Perm (Fin n) ≃ Perm (Fin n) where
  toFun := T
  invFun := fun π => rc π⁻¹
  left_inv := by intro π; simp [T, rc_rc]
  right_inv := by intro π; simp [T, rc_rc]

end OMA.S_oeis_a158423

theorem OMA.solution : type_of% @OMA.S_oeis_a158423.main := by
  intro n hn
  open OMA.S_oeis_a158423 Equiv Finset in
  classical
  unfold OMA.S_oeis_a158423.a OMA.S_oeis_a158423.b
  have hcard : (Finset.univ.filter fun π : Perm (Fin n) => ¬ Contains π pat12453).card =
      (Finset.univ.filter fun π : Perm (Fin n) => ¬ Contains π pat23145).card := by
    apply Finset.card_equiv (Te n)
    intro π
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have := contains_T (π := π) (σ := pat12453)
    rw [T_pat] at this
    show _ ↔ ¬ Contains (T π) pat23145
    rw [this]
  rw [hcard]
  have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Perm (Fin n)))) (fun π => Contains π pat23145)
  rw [this]
  simp [Fintype.card_perm]
