import OMAStatements.S_mo_31577
import Mathlib

open OMA.S_mo_31577

namespace OMA.P_mo_31577

abbrev ar : Fin 3 → ℕ := fun _ => 1

/-- In context `2`, both variables have colour `i`. -/
def both (i : Fin 3) : FO ar 2 :=
  .conj (.rel i (fun _ => (0 : Fin 2))) (.rel i (fun _ => (1 : Fin 2)))

def phi : FO ar 0 :=
  .conj (.all (.disj (.rel 0 (fun _ => (0 : Fin 1)))
      (.disj (.rel 1 (fun _ => (0 : Fin 1))) (.rel 2 (fun _ => (0 : Fin 1))))))
    (.all (.all (.disj (.neg (.edge 0 1))
      (.conj (.neg (both 0)) (.conj (.neg (both 1)) (.neg (both 2)))))))

theorem np3 : InNP threeColorable := by
  refine ⟨3, ar, phi, fun G => ?_⟩
  simp only [threeColorable, Set.mem_ofPred_eq, phi, both, eval, Function.comp_def,
    Fin.cases_zero]
  have hcs : ∀ a b : Fin G.1, (Fin.cases b (fun i => Fin.cases a Fin.elim0 i) (1 : Fin 2) : Fin G.1) = a :=
    fun a b => rfl
  simp only [hcs]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun i t => c (t 0) = i, ?_⟩
    simp only
    have h3 : ∀ z : Fin 3, z = 0 ∨ z = 1 ∨ z = 2 := by decide
    refine ⟨fun a => h3 (c a), fun a b => ?_⟩
    by_cases h : G.2.Adj b a
    · right
      have := hc b a h
      refine ⟨?_, ?_, ?_⟩ <;> rintro ⟨h1, h2⟩ <;> exact this (h1.trans h2.symm)
    · left; exact h
  · rintro ⟨R, hcov, hed⟩
    classical
    refine ⟨fun x => if R 0 (fun _ => x) then 0 else if R 1 (fun _ => x) then 1 else 2, ?_⟩
    intro x y hxy hc
    rcases hed y x with h | ⟨h0, h1, h2⟩
    · exact h hxy
    · have cx := hcov x
      have cy := hcov y
      by_cases a0 : R 0 (fun _ => x) <;> by_cases b0 : R 0 (fun _ => y) <;>
        by_cases a1 : R 1 (fun _ => x) <;> by_cases b1 : R 1 (fun _ => y) <;>
        simp_all

end OMA.P_mo_31577

theorem OMA.solution : type_of% @OMA.S_mo_31577.main := by
  intro NC hNC
  have e1 : NC ∩ threeColorable = threeColorable := Set.inter_eq_right.mpr hNC.1
  refine ⟨e1, ?_, ?_, ?_⟩
  · rw [e1]; exact OMA.P_mo_31577.np3
  · rw [e1]
    exact ⟨threeColorable, OMA.P_mo_31577.np3, le_refl _, Set.disjoint_sdiff_right⟩
  · constructor
    · rintro ⟨L, _, hL1, hL2⟩
      rw [e1] at hL1
      subst hL1
      ext x
      simp only [Set.mem_univ, iff_true]
      by_cases hx : x ∈ threeColorable
      · exact hNC.1 hx
      · have : x ∈ NC \ threeColorable := by rw [hL2]; exact hx
        exact this.1
    · intro h
      subst h
      refine ⟨threeColorable, OMA.P_mo_31577.np3, Set.univ_inter _, ?_⟩
      ext x; simp
