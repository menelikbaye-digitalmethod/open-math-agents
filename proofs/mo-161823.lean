import OMAStatements.S_mo_161823
import Mathlib

open OMA.S_mo_161823

private lemma sum_fun_eq {n : ℕ} {X : Type} (f : Fin n → X → ℝ) :
    (∑ k, f k) = fun x => ∑ k, f k x := by
  funext x
  exact Finset.sum_apply x _ f

theorem OMA.solution : type_of% @OMA.S_mo_161823.main := by
  classical
  intro n M _ a b ha hb hn hw
  let D := fun x => ∑ k, a k x * a k x
  have hd : ∀ x ∈ M, D x ≠ 0 := by
    intro x hx
    obtain ⟨i, hi⟩ := hn x hx
    exact ne_of_gt (Finset.sum_pos' (fun k _ => mul_self_nonneg (a k x))
      ⟨i, Finset.mem_univ _, mul_self_pos.mpr hi⟩)
  let N := fun (j : Fin n) x => ∑ k, a k x * b k j x
  refine ⟨fun j x => N j x / D x, ⟨?_, ?_⟩, ?_⟩
  · intro j x hx
    apply AnalyticWithinAt.div _ _ (hd x hx)
    · simpa only [sum_fun_eq, N] using (Finset.analyticWithinAt_sum (f := fun k x => a k x * b k j x) Finset.univ (fun k _ => (ha.1 k x hx).mul (hb.1 k j x hx)))
    · simpa only [sum_fun_eq, D] using (Finset.analyticWithinAt_sum (f := fun k x => a k x * a k x) Finset.univ (fun k _ => (ha.1 k x hx).mul (ha.1 k x hx)))
  · intro x hx v hv
    simp only [← mul_div_assoc, ← Finset.sum_div, N, Finset.mul_sum]
    rw [Finset.sum_comm]
    have h (k : Fin n) : ∑ i, v i * (a k x * b k i x) = 0 := by
      simpa only [Finset.mul_sum, mul_left_comm, mul_zero] using
        congrArg (fun t => a k x * t) (hb.2.2 x hx v hv k)
    simp [h]
  · intro x hx i j
    rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div, div_eq_iff (hd x hx)]
    simp only [N, D, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    linear_combination -(a k x) * (hw x hx k i j)
