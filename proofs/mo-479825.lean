import OMAStatements.S_mo_479825
import Mathlib

open scoped BigOperators
open OMA.S_mo_479825

private theorem expand {K E : Type*} [CommRing K] [DecidableEq E]
    (s : Finset E) (f g : E → K) (b : K) :
    (∏ p ∈ s, (f p + b * g p)) =
      ∑ A ∈ s.powerset, b ^ A.card * ∏ p ∈ s, if p ∈ A then g p else f p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, Finset.sum_powerset_insert ha, add_mul,
      Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro A hA
    all_goals
      have hs := Finset.mem_powerset.mp hA
      have hn : a ∉ A := fun h => ha (hs h)
      rw [Finset.prod_insert ha]
    · simp only [hn, if_false]
      ring
    · rw [Finset.card_insert_of_notMem hn, pow_succ]
      simp only [Finset.mem_insert, true_or, if_true]
      have hh : (∏ p ∈ s, if p = a ∨ p ∈ A then g p else f p) =
          ∏ p ∈ s, if p ∈ A then g p else f p := by
        apply Finset.prod_congr rfl
        intro p hp
        have h : p ≠ a := fun e => ha (e ▸ hp)
        simp [h]
      rw [hh]
      ring

private theorem group_prod {K : Type*} [CommRing K] {n : ℕ}
    (s : Finset (Fin n × Fin n)) (A : Finset (Fin n × Fin n)) (y : Fin n → K) :
    (∏ p ∈ s, if p ∈ A then y p.2 else y p.1) =
      ∏ i, y i ^ count s A i := by
  classical
  let d : Fin n × Fin n → Fin n := fun p => if p ∈ A then p.2 else p.1
  have h (p : Fin n × Fin n) : (if p ∈ A then y p.2 else y p.1) = y (d p) := by
    simp only [d]; split <;> rfl
  simp_rw [h]
  rw [← Finset.prod_fiberwise_of_maps_to (g := d) (t := Finset.univ) (fun _ _ => Finset.mem_univ _) ]
  apply Finset.prod_congr rfl
  intro i hi
  unfold count
  rw [← Finset.prod_const]
  apply Finset.prod_congr rfl
  intro p hp
  rw [(Finset.mem_filter.mp hp).2]

theorem OMA.solution : type_of% @OMA.S_mo_479825.main := by
  classical
  intro K _ n t x lam hx
  unfold hallLittlewood weyl
  congr 1
  congr 1
  simp_rw [sub_eq_add_neg, ← neg_mul, expand, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro A hA
  rw [Matrix.det_apply', Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ hσ
  rw [group_prod (y := fun i => x (σ i))]
  simp only [Matrix.of_apply, zpow_add₀ (hx _), zpow_natCast, Finset.prod_mul_distrib]
  ring
