import OMAStatements.S_mo_393302
import Mathlib
open OMA.S_mo_393302
theorem OMA.solution : type_of% @OMA.S_mo_393302.main := by
  intro K A _ _ _ x y d n hd hn hx hy hxy hgen
  have slide (i : ℕ) : x*y^i = y^(d*i)*x := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ, ← mul_assoc,ih,mul_assoc,hxy,← mul_assoc,← pow_add,Nat.mul_succ]
  have normal (w : List Bool) : ∃ i j : ℕ, w.length ≤ i+j ∧ word x y w = y^i*x^j := by
    induction w with
    | nil => exact ⟨0,0,by simp,by simp [word]⟩
    | cons b w ih =>
      obtain ⟨i,j,hl,h⟩ := ih
      have eqn : word x y (b::w) = (if b then x else y)*word x y w := by simp [word]
      rw [eqn,h]; cases b with
      | false => exact ⟨i+1,j,by simp; omega,by simp [pow_succ',mul_assoc]⟩
      | true => exact ⟨d*i,j+1,by have hh := Nat.mul_le_mul_right i hd; simp at hh; simp; omega,by simp only [ite_true, Bool.true_eq]; rw [← mul_assoc, slide,mul_assoc,← pow_succ']⟩
  have kill (i j : ℕ) (h : n ≤ i ∨ n ≤ j) : y^i*x^j = 0 := by
    rcases h with h|h
    · rw [pow_eq_zero_of_le h hy, zero_mul]
    · rw [pow_eq_zero_of_le h hx, mul_zero]
  constructor
  · classical
    let s : Finset A := Finset.univ.image (fun p : Fin n × Fin n => y^(p.1.val)*x^(p.2.val))
    apply Module.Finite.of_fg_top
    refine ⟨s, top_unique ?_⟩
    rw [← hgen]; apply Submodule.span_le.mpr
    rintro _ ⟨w,rfl⟩
    obtain ⟨i,j,_,h⟩ := normal w
    rw [h]; by_cases hb : n ≤ i ∨ n ≤ j
    · rw [kill i j hb]; exact Submodule.zero_mem _
    · apply Submodule.subset_span; exact Finset.mem_image.mpr ⟨(⟨i,by omega⟩,⟨j,by omega⟩),Finset.mem_univ _,rfl⟩
  · intro w hw; obtain ⟨i,j,hl,h⟩ := normal w
    rw [h]; exact kill i j (by omega)
