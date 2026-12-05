import OMAStatements.S_mo_485420
import Mathlib
open Matrix OMA.S_mo_485420
open scoped BigOperators
theorem OMA.solution : type_of% @OMA.S_mo_485420.main := by
  classical
  intro G K n _ _ _ _ _ T hc _
  have aux (j l : n) : ∃ A : Matrix n n K, commutes T A ∧ (∀ B, commutes T B → (A * B).trace = B l j) ∧ ∀ i k, A i k = (∑ g : G, T g i j * T g⁻¹ l k) / (Fintype.card G : K) := by
    let E : Matrix n n K := Matrix.single j l 1
    let F := fun g : G => T g * E * T g⁻¹
    let A := (Fintype.card G : K)⁻¹ • ∑ g, F g
    have hf (g : G) (i k : n) : F g i k = T g i j * T g⁻¹ l k := by simp [F,E,Matrix.mul_apply,Matrix.single, Matrix.of_apply,ite_and,Finset.sum_ite_irrel]
    have ha (i k : n) : A i k = (∑ g : G, T g i j * T g⁻¹ l k) / (Fintype.card G : K) := by simp [A,Matrix.sum_apply,hf, div_eq_mul_inv,mul_comm]
    refine ⟨A, ?_, ?_, ha⟩
    · intro h
      have H (g : G) : T h * F g = F (h*g) * T h := by simp [F,map_mul,mul_assoc, ← map_mul]; rw [map_mul,mul_assoc]
      simp only [A,Matrix.mul_smul,Matrix.smul_mul,Finset.mul_sum,Finset.sum_mul,H]
      rw [← Equiv.sum_comp (Equiv.mulLeft h) (fun g => F g * T h)]
      rfl
    · intro B hB
      have H (g : G) : (F g * B).trace = B l j := by
        rw [show F g * B = T g * (E * (T g⁻¹ * B)) by simp [F,mul_assoc],hB]
        rw [Matrix.trace_mul_comm]
        simp [mul_assoc, ← map_mul,E,Matrix.trace,Matrix.mul_apply,Matrix.single,ite_and,Finset.sum_ite_irrel]
      simp [A,Matrix.smul_mul, Finset.sum_mul,Matrix.trace_sum,H,hc]
  intro j l A
  obtain ⟨C,hC,tC,eC⟩ := aux j l
  constructor
  · intro h
    have he : A = C := Matrix.ext fun i k => (h i k).trans (eC i k).symm
    exact he ▸ ⟨hC,tC⟩
  · rintro ⟨hA,tA⟩ i k
    obtain ⟨B,hB,tB,_⟩ := aux k i
    rw [← eC, ← tB A hA, ← tB C hC, Matrix.trace_mul_comm B A, Matrix.trace_mul_comm B C,tA B hB,tC B hB]
