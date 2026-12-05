import OMAStatements.S_arxiv_2006_11688
import Mathlib

open MvPolynomial OMA.S_arxiv_2006_11688 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2006_11688.main := by
  intro k A B D E _ _ _ _ _ I a b
  simp only
  apply Ideal.map_mono
  rw [Ideal.map_le_iff_le_comap]
  intro x hx
  rw [Ideal.mem_comap] at hx ⊢
  rw [Ideal.mem_comap]
  have key : ∀ y : MvPolynomial (A ⊕ (B ⊕ E)) k,
      (rename (keepWithoutZ (Y := B) (Z := D) (W := E))).toRingHom (specialize a y) =
      specialize a ((rename (Sum.map (id : A → A)
        (keepWithoutZ (Y := B) (Z := D) (W := E)))).toRingHom y) := by
    intro y
    induction y using MvPolynomial.induction_on with
    | C c => simp [specialize]
    | add p q hp hq => simp only [map_add] at hp hq ⊢; rw [hp, hq]
    | mul_X p i hp =>
      simp only [map_mul] at hp ⊢
      rw [hp]
      congr 1
      rcases i with i | i <;> simp [specialize, keepWithoutZ]
  rw [key]
  exact Ideal.mem_map_of_mem _ hx
