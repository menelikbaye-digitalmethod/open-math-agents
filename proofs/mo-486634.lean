import OMAStatements.S_mo_486634
import Mathlib
open OMA.S_mo_486634
open Matrix

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_486634.main) := by
  intro h
  let W : Submodule ℝ (M × M) := {
    carrier := {p | p.1.trace = 0 ∧ p.2 = Complex.I • p.1}
    zero_mem' := by simp
    add_mem' := by intro p q hp hq; obtain ⟨a,b⟩ := hp; obtain ⟨c,d⟩ := hq; change (p.1 + q.1).trace = 0 ∧ p.2 + q.2 = _; simp [a,b,c,d,smul_add]
    smul_mem' := by intro r p hp; obtain ⟨a,b⟩ := hp; change (r • p.1).trace = 0 ∧ r • p.2 = Complex.I • (r • p.1); simp [a,b, smul_comm r Complex.I] }
  have mem (p : M × M) : p ∈ W ↔ p.1.trace = 0 ∧ p.2 = Complex.I • p.1 := Iff.rfl
  have out := h W (by intro p hp; obtain ⟨a,b⟩ := (mem p).mp hp; exact ⟨a, by simp [b,a]⟩) (by
    intro p hp; obtain ⟨a,b⟩ := (mem p).mp hp; rw [mem]; simp [b,a,smul_smul]) (by
    intro g p hp; obtain ⟨a,b⟩ := (mem p).mp hp; rw [mem]; change (conjM g p.1).trace = 0 ∧ conjM g p.2 = Complex.I • conjM g p.1
    constructor
    · have hi : (↑(g⁻¹) : M) * (↑g : M) = 1 := congrArg (fun k : G => (↑k : M)) (inv_mul_cancel g)
      unfold conjM; rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hi, one_mul]; exact a
    · simp [conjM,b])
  let X : M := !![0,1;0,0]
  have hx : X.trace = 0 := by simp [X,Matrix.trace,Fin.sum_univ_two]
  have hn : X ≠ 0 := by intro e; have := congrFun (congrFun e 0) 1; simpa [X] using this
  rcases out with hb | ht
  · have hw := (mem (X,Complex.I • X)).mpr ⟨hx,rfl⟩; rw [hb,Submodule.mem_bot] at hw; exact hn (congrArg Prod.fst hw)
  · have hw := (mem (0,X)).mp (ht (0,X) ⟨by simp,hx⟩); exact hn (by simpa using hw.2)
