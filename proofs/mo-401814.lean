import OMAStatements.S_mo_401814
import Mathlib

open OMA.S_mo_401814

private theorem unitSquare : VeryAmple ((1,1) : Pic) := by
  intro s t
  dsimp
  let E : Set (ℤ × ℤ) := chartExp ((1,1) : Pic) s t '' sections (1,1)
  have corners (x y : ℤ) (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) : (x,y) ∈ E := by
    refine ⟨(if s then 1-x else x, if t then 1-y else y), ?_, ?_⟩
    · cases s <;> cases t <;> simp [sections] <;> omega
    · cases s <;> cases t <;> simp [chartExp]
  refine ⟨corners 0 0 (by omega) (by omega), ?_⟩
  intro i j
  have h₁ := AddSubmonoid.subset_closure (corners 1 0 (by omega) (by omega))
  have h₂ := AddSubmonoid.subset_closure (corners 0 1 (by omega) (by omega))
  have hh := (AddSubmonoid.closure E).add_mem ((AddSubmonoid.closure E).nsmul_mem h₁ i) ((AddSubmonoid.closure E).nsmul_mem h₂ j)
  simpa [Prod.smul_mk, Prod.mk_add_mk] using hh

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_401814.main) := by
  rintro ⟨b,h⟩
  let l := max (b 2 (-4) 0) 1
  let k := l + 1
  have ha : Ample ((1,1) : Pic) := ⟨1, by decide, by simpa using unitSquare⟩
  have hv := h (1,1) (k,-k) ha l (by simp [inter, canonical, l])
  obtain ⟨p,hp,_⟩ := (hv false false).1
  change 0 ≤ p.1 ∧ p.1 ≤ l * 1 - k ∧ _ at hp
  omega
