import OMAStatements.S_arxiv_2604_15288
import Mathlib

namespace OMA.S_arxiv_2604_15288

private lemma solution_aux : type_of% @OMA.S_arxiv_2604_15288.main := by
  intro U X Z Y _ _ _ _ pU pX pZ pY _ _ _ hXsum _ hZsum _ hYsum hobs_pos xs y
  have hobsXZ_eq : ∀ x z, obsXZ pU pX pZ pY x z = pZ x z * ∑ u, pU u * pX u x := by
    intro x z
    unfold obsXZ obs
    rw [Finset.sum_comm]
    calc ∑ u : U, ∑ y' : Y, pU u * pX u x * pZ x z * pY z u y'
        = ∑ u : U, (pU u * pX u x * pZ x z) * ∑ y' : Y, pY z u y' := by
          apply Finset.sum_congr rfl
          intro u _
          rw [Finset.mul_sum]
      _ = ∑ u : U, pU u * pX u x * pZ x z := by
          apply Finset.sum_congr rfl
          intro u _
          rw [hYsum z u, mul_one]
      _ = pZ x z * ∑ u : U, pU u * pX u x := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro u _
          ring
  have hobsX_eq : ∀ x, obsX pU pX pZ pY x = ∑ u, pU u * pX u x := by
    intro x
    unfold obsX
    simp_rw [hobsXZ_eq]
    rw [← Finset.sum_mul, hZsum x, one_mul]
  have hobsXZ_pos : ∀ x z, 0 < obsXZ pU pX pZ pY x z := by
    intro x z
    unfold obsXZ
    exact Finset.sum_pos (fun y' _ => hobs_pos x z y') ⟨y, Finset.mem_univ y⟩
  have hobsX_pos : ∀ x, 0 < obsX pU pX pZ pY x := by
    intro x
    have hZne : Nonempty Z := by
      by_contra hne
      haveI : IsEmpty Z := not_nonempty_iff.mp hne
      have := hZsum x
      simp at this
    rcases hZne with ⟨z0⟩
    unfold obsX
    exact Finset.sum_pos (fun z _ => hobsXZ_pos x z) ⟨z0, Finset.mem_univ z0⟩
  have hpZ_pos : ∀ x z, 0 < pZ x z := by
    intro x z
    have h1 : 0 < pZ x z * obsX pU pX pZ pY x := by
      rw [hobsX_eq, ← hobsXZ_eq]
      exact hobsXZ_pos x z
    have h2 := hobsX_pos x
    nlinarith
  have hratio1 : ∀ z, obsXZ pU pX pZ pY xs z / obsX pU pX pZ pY xs = pZ xs z := by
    intro z
    rw [hobsXZ_eq, ← hobsX_eq]
    have hne := (hobsX_pos xs).ne'
    field_simp [hne]
  have hratio2 : ∀ x z,
      obs pU pX pZ pY x z y / obsXZ pU pX pZ pY x z * obsX pU pX pZ pY x =
        ∑ u, pU u * pX u x * pY z u y := by
    intro x z
    rw [hobsXZ_eq, ← hobsX_eq]
    have hobs_fac : obs pU pX pZ pY x z y = pZ x z * ∑ u, pU u * pX u x * pY z u y := by
      unfold obs
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      ring
    rw [hobs_fac]
    have hne1 := (hobsX_pos x).ne'
    have hne2 := (hpZ_pos x z).ne'
    field_simp [hne1, hne2]
  unfold frontDoor doEffect
  simp_rw [hratio1, hratio2]
  have hinner : ∀ z, ∑ x : X, ∑ u : U, pU u * pX u x * pY z u y = ∑ u : U, pU u * pY z u y := by
    intro z
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro u _
    calc ∑ x : X, pU u * pX u x * pY z u y
        = (pU u * pY z u y) * ∑ x : X, pX u x := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro x _
          ring
      _ = pU u * pY z u y := by rw [hXsum u, mul_one]
  simp_rw [hinner]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  ring

end OMA.S_arxiv_2604_15288

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_15288.main :=
  OMA.S_arxiv_2604_15288.solution_aux
