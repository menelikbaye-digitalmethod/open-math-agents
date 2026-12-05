import OMAStatements.S_mo_302085

namespace OMA.X_mo_302085
open Matrix OMA.S_mo_302085

def r2 : Quad := ⟨0, 1⟩

def G1 : Matrix I₂ I₂ Quad := !![1, 1; 0, 1]
def G2 : Matrix I₂ I₂ Quad := !![1, 0; 1, 1]
def G3 : Matrix I₂ I₂ Quad := !![1, r2; 0, 1]

theorem d1 : G1.det = 1 := by simp [G1, det_fin_two]
theorem d2 : G2.det = 1 := by simp [G2, det_fin_two]
theorem d3 : G3.det = 1 := by simp [G3, det_fin_two]

end OMA.X_mo_302085

open Matrix OMA.S_mo_302085 OMA.X_mo_302085 in
theorem OMA.solution : type_of% @OMA.S_mo_302085.main := by
  intro M
  constructor
  · intro h
    have h1 := h G1 d1
    have h2 := h G2 d2
    have h3 := h G3 d3
    have e : ∀ (G : Matrix I₂ I₂ Quad), M * tau G = tau G * M → ∀ i j, (M * tau G) i j = (tau G * M) i j :=
      fun G hG i j => by rw [hG]
    have k1 := e _ h1
    have k2 := e _ h2
    have k3 := e _ h3
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, tau, fromBlocks,
      Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, G1, G2, G3, r2] at k1 k2 k3
    refine ⟨M (Sum.inl 0) (Sum.inl 0), M (Sum.inr 0) (Sum.inl 0), ?_⟩
    have a1 := k1 (Sum.inl 0) (Sum.inl 0)
    have a2 := k1 (Sum.inl 0) (Sum.inl 1)
    have a3 := k1 (Sum.inl 1) (Sum.inl 0)
    have a4 := k1 (Sum.inl 1) (Sum.inl 1)
    have a5 := k1 (Sum.inl 0) (Sum.inr 0)
    have a6 := k1 (Sum.inl 0) (Sum.inr 1)
    have a7 := k1 (Sum.inl 1) (Sum.inr 0)
    have a8 := k1 (Sum.inl 1) (Sum.inr 1)
    have a9 := k1 (Sum.inr 0) (Sum.inl 0)
    have a10 := k1 (Sum.inr 0) (Sum.inl 1)
    have a11 := k1 (Sum.inr 1) (Sum.inl 0)
    have a12 := k1 (Sum.inr 1) (Sum.inl 1)
    have a13 := k1 (Sum.inr 0) (Sum.inr 0)
    have a14 := k1 (Sum.inr 0) (Sum.inr 1)
    have a15 := k1 (Sum.inr 1) (Sum.inr 0)
    have a16 := k1 (Sum.inr 1) (Sum.inr 1)
    have b1 := k2 (Sum.inl 0) (Sum.inl 0)
    have b2 := k2 (Sum.inl 0) (Sum.inl 1)
    have b3 := k2 (Sum.inl 1) (Sum.inl 0)
    have b4 := k2 (Sum.inl 1) (Sum.inl 1)
    have b5 := k2 (Sum.inl 0) (Sum.inr 0)
    have b6 := k2 (Sum.inl 0) (Sum.inr 1)
    have b7 := k2 (Sum.inl 1) (Sum.inr 0)
    have b8 := k2 (Sum.inl 1) (Sum.inr 1)
    have b9 := k2 (Sum.inr 0) (Sum.inl 0)
    have b10 := k2 (Sum.inr 0) (Sum.inl 1)
    have b11 := k2 (Sum.inr 1) (Sum.inl 0)
    have b12 := k2 (Sum.inr 1) (Sum.inl 1)
    have b13 := k2 (Sum.inr 0) (Sum.inr 0)
    have b14 := k2 (Sum.inr 0) (Sum.inr 1)
    have b15 := k2 (Sum.inr 1) (Sum.inr 0)
    have b16 := k2 (Sum.inr 1) (Sum.inr 1)
    have c1 := k3 (Sum.inl 0) (Sum.inl 0)
    have c2 := k3 (Sum.inl 0) (Sum.inl 1)
    have c3 := k3 (Sum.inl 1) (Sum.inl 0)
    have c4 := k3 (Sum.inl 1) (Sum.inl 1)
    have c5 := k3 (Sum.inl 0) (Sum.inr 0)
    have c6 := k3 (Sum.inl 0) (Sum.inr 1)
    have c7 := k3 (Sum.inl 1) (Sum.inr 0)
    have c8 := k3 (Sum.inl 1) (Sum.inr 1)
    have c9 := k3 (Sum.inr 0) (Sum.inl 0)
    have c10 := k3 (Sum.inr 0) (Sum.inl 1)
    have c11 := k3 (Sum.inr 1) (Sum.inl 0)
    have c12 := k3 (Sum.inr 1) (Sum.inl 1)
    have c13 := k3 (Sum.inr 0) (Sum.inr 0)
    have c14 := k3 (Sum.inr 0) (Sum.inr 1)
    have c15 := k3 (Sum.inr 1) (Sum.inr 0)
    have c16 := k3 (Sum.inr 1) (Sum.inr 1)
    clear k1 k2 k3 h1 h2 h3 h e
    simp at *
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [fromBlocks, scal, diagonal] <;> linarith
  · rintro ⟨a, b, rfl⟩ G _
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, tau, fromBlocks, scal,
        diagonal_apply] <;> fin_cases i <;> fin_cases j <;> simp <;> ring
