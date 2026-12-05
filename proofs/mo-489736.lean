import OMAStatements.S_mo_489736
import Mathlib
open OMA.S_mo_489736
open scoped BigOperators
theorem OMA.solution : type_of% @OMA.S_mo_489736.main := by
  intro V E _ _ _ _ _ _ p j R I b hb line A inv
  classical
  have H (x : ∀ v, Slot p j v) (s : Finset V) : A (fun v => if v ∈ s then x v else b v) = A b * ∏ v ∈ s, (I v (x v) / I v (b v)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert v s hv ih =>
      let y : ∀ w, Slot p j w := fun w => if w ∈ s then x w else b w
      obtain ⟨c,hc⟩ := line v (fun t => A (Function.update y v t)) (inv v y)
      have he : Function.update y v (x v) = (fun w => if w ∈ insert v s then x w else b w) := by
        funext w; by_cases h : w = v
        · subst w; simp
        · simp [h, y]
      have hf : Function.update y v (b v) = y := by
        have h : b v = y v := by simp [y,hv]
        rw [h, Function.update_eq_self]
      have h1 := hc (x v)
      have h2 := hc (b v)
      rw [he] at h1
      rw [hf] at h2
      rw [h1, Finset.prod_insert hv]
      change A y = _ at ih
      calc
        c * I v (x v) = (c * I v (b v)) * (I v (x v) / I v (b v)) := by field_simp [hb v]
        _ = A y * (I v (x v) / I v (b v)) := by rw [h2]
        _ = A b * (I v (x v) / I v (b v) * ∏ x_1 ∈ s, I x_1 (x x_1) / I x_1 (b x_1)) := by rw [ih]; ring
  refine ⟨A b / ∏ v, I v (b v), ?_⟩
  have fac (x : ∀ v, Slot p j v) := H x Finset.univ
  simp only [Finset.mem_univ, if_true, Finset.prod_div_distrib] at fac
  intro D
  congr 1
  funext m
  congr 1
  funext n
  rw [fac]
  ring
