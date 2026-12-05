import OMAStatements.S_mo_247123
import Mathlib
open OMA.S_mo_247123

theorem OMA.solution : type_of% @OMA.S_mo_247123.main := by
  intro α hα
  let P := fun (k : ℕ) (u v : ℝ) => u^k*v^k
  refine ⟨P,P,?_,?_,?_⟩
  · intro k
    constructor
    · exact ⟨hα,fun _ => 0,by simp [P]⟩
    · exact ⟨inv_pos.mpr hα,fun _ => 0,by simp [P]⟩
  · rintro k R ⟨_,c,h⟩
    funext u v
    have he : ((Finset.range k).filter (fun a => 2*k-a ≤ a)) = ∅ := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
      omega
    grind
  · intro u v w z hp ht
    have e (k : ℕ) : P k u v * P k w z = (u*v*w*z)^k := by simp only [P,mul_pow]; ring
    simp only [e]
    exact ⟨hasSum_geometric_of_norm_lt_one (by simpa using ht),fun k => pow_ne_zero k (abs_pos.mp hp)⟩
