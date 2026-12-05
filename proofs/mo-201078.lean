import OMAStatements.S_mo_201078
import Mathlib

open OMA.S_mo_201078

set_option maxHeartbeats 2000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_201078.main) := by
  intro H
  let q : Cochain ℚ ℚ := LinearMap.mul ℚ ℚ
  let m : ℕ → Cochain ℚ ℚ := fun i => if i = 1 then q else 0
  let p : ℕ → Cochain ℚ ℚ := fun i => if i = 1 ∨ i = 2 then q else 0
  let g : ℕ → ℚ →ₗ[ℚ] ℚ := fun i => if i = 0 then LinearMap.id else if i = 1 then -LinearMap.id else 0
  have hm : AssocThrough 2 m := by
    intro d hd a b c
    interval_cases d <;> norm_num [m, q, Finset.sum_range_succ] <;> ring
  have hp : AssocThrough 2 p := by
    intro d hd a b c
    interval_cases d <;> norm_num [p, q, Finset.sum_range_succ] <;> ring
  have he : Equivalent 2 m p := by
    refine ⟨g, by simp [g], ?_⟩
    intro d hd a b
    interval_cases d <;> norm_num [m,p,g,q,Finset.sum_range_succ] <;> ring
  have hc : ∀ a b, m 0 a b = m 0 b a := by intros; simp [m]
  have hl : ∀ i, i ≤ 1 → m i = p i := by
    intro i hi
    interval_cases i <;> simp [m,p]
  have hb := (H ℚ ℚ 1 m p hc hm hp hl).mp he
  obtain ⟨f,hf⟩ := hb
  have hh := hf 1 1
  norm_num [m,p,q] at hh
