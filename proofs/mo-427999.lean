import OMAStatements.S_mo_427999
import Mathlib

open OMA.S_mo_427999

/-- Ten points of `𝔽₅²` with no zero-sum-avoiding 2-colouring. -/
def mo427999_v : Fin 10 → Fin 2 → ZMod 5 :=
  ![![0, 1], ![0, 2], ![1, 4], ![2, 0], ![2, 2], ![2, 3], ![4, 0], ![4, 2], ![4, 3], ![4, 4]]

lemma mo427999_bool : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool,
    (b0 = b1 ∧ b1 = b1) ∨ (b0 = b2 ∧ b2 = b6) ∨ (b1 = b2 ∧ b2 = b9) ∨ (b2 = b5 ∧ b5 = b5) ∨
    (b3 = b6 ∧ b6 = b6) ∨ (b3 = b7 ∧ b7 = b8) ∨ (b4 = b6 ∧ b6 = b8) ∨ (b4 = b9 ∧ b9 = b9) ∨
    (b5 = b6 ∧ b6 = b7) ∨ (b5 = b8 ∧ b8 = b9) := by
  intro b0 b1 b2 b3 b4 b5 b6 b7 b8 b9
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;>
    cases b7 <;> cases b8 <;> cases b9 <;> decide

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_427999.main) := by
  intro h
  have hneg : ∀ a ∈ Finset.univ.image mo427999_v, -a ∉ Finset.univ.image mo427999_v := by
    decide
  obtain ⟨A', _, hA'⟩ := h 2 (Finset.univ.image mo427999_v) hneg
  have mem : ∀ i, mo427999_v i ∈ Finset.univ.image mo427999_v :=
    fun i => Finset.mem_image_of_mem mo427999_v (Finset.mem_univ i)
  let c : Fin 10 → Bool := fun i => decide (mo427999_v i ∈ A')
  have key : ∀ i j l : Fin 10, mo427999_v i + mo427999_v j + mo427999_v l = 0 →
      ¬ (c i = c j ∧ c j = c l) := by
    intro i j l hs ⟨e1, e2⟩
    have := hA' _ (mem i) _ (mem j) _ (mem l) hs
    simp only [c] at e1 e2
    by_cases hi : mo427999_v i ∈ A'
    · have hj : mo427999_v j ∈ A' := by simpa [hi] using e1.symm
      have hl : mo427999_v l ∈ A' := by simpa [hj] using e2.symm
      exact this.2 ⟨hi, hj, hl⟩
    · have hj : mo427999_v j ∉ A' := by simpa [hi] using e1.symm
      have hl : mo427999_v l ∉ A' := by simpa [hj] using e2.symm
      rcases this.1 with h1 | h1 | h1
      · exact hi h1
      · exact hj h1
      · exact hl h1
  rcases mo427999_bool (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7) (c 8) (c 9) with
    h | h | h | h | h | h | h | h | h | h
  · exact key 0 1 1 (by decide) h
  · exact key 0 2 6 (by decide) h
  · exact key 1 2 9 (by decide) h
  · exact key 2 5 5 (by decide) h
  · exact key 3 6 6 (by decide) h
  · exact key 3 7 8 (by decide) h
  · exact key 4 6 8 (by decide) h
  · exact key 4 9 9 (by decide) h
  · exact key 5 6 7 (by decide) h
  · exact key 5 8 9 (by decide) h
