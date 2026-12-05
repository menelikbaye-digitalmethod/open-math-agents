import OMAStatements.S_mo_376238
import Mathlib

open OMA.S_mo_376238

theorem OMA.solution : type_of% @OMA.S_mo_376238.main := by
  classical
  intro n
  constructor
  · intro v
    constructor
    · intro h
      ext i
      have hi := h (fun j => if j = i then 1 else 0)
      simpa [omega, mul_ite] using hi
    · intro hv b
      simp [omega, hv]
  · intro s hs
    constructor
    · intro h
      have hfiber (q p : Coord n) : s (q, p) = s (q, 0) := by
        let f : ℝ → ℂ := fun t => s (q, t • p)
        have hsm : Differentiable ℝ (fun t : ℝ => t • p) :=
          (differentiable_id : Differentiable ℝ (id : ℝ → ℝ)).smul_const p
        have hd : Differentiable ℝ f := hs.comp ((differentiable_const (c := q)).prodMk hsm)
        have hz (t : ℝ) : deriv f t = 0 := by
          have he : (fun u : ℝ => f (t + u)) = fun u : ℝ => s (q, t • p + u • p) := by
            funext u
            simp [f, add_smul]
          calc
            deriv f t = deriv (fun u : ℝ => f (t + u)) 0 := by
              rw [deriv_comp_const_add]
              simp
            _ = deriv (fun u : ℝ => s (q, t • p + u • p)) 0 := by rw [he]
            _ = 0 := h q (t • p) p
        simpa [f] using is_const_of_deriv_eq_zero hd hz 1 0
      refine ⟨fun q => s (q, 0), ⟨hs.comp (differentiable_id.prodMk (differentiable_const (c := (0 : Coord n)))), hfiber⟩, ?_⟩
      intro ψ hψ
      funext q
      exact (hψ.2 q 0).symm
    · rintro ⟨ψ, ⟨_, hψ⟩, _⟩ q p b
      simp only [hψ]
      exact deriv_const _ _
