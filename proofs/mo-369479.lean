import OMAStatements.S_mo_369479
import Mathlib
open CategoryTheory OMA.S_mo_369479
private abbrev A : CosimplicialObject AddCommGrpCat := (Functor.const _).obj (AddCommGrpCat.of ℤ)
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_369479.main) := by
  intro h
  have inj := (h A 1 (by decide) 1 le_rfl).1
  have hb : Bs A 1 1 (fun _ => (1 : ℤ)) := by
    refine ⟨fun i => ((i 0).val : ℤ), ?_⟩
    funext j
    have hj : (j 0).val < (j 1).val := j.strictMono (show (0 : Fin 2) < 1 by decide)
    have ht := (j 1).isLt
    have h0 : (j 0).val = 0 := by omega
    have h1 : (j 1).val = 1 := by omega
    change (∑ r : Fin 2, (-1 : ℤ)^r.val • (((face j r 0).val : ℕ) : ℤ)) = 1
    rw [Fin.sum_univ_two]
    change (-1 : ℤ)^0 • ((j 1).val : ℤ) + (-1 : ℤ)^1 • ((j 0).val : ℤ) = 1
    simp [h0,h1]
  obtain ⟨y, hy⟩ := inj (1 : ℤ) (Or.inl rfl) hb
  change (∑ r : Fin 2, (-1 : ℤ)^r.val • (y : ℤ)) = (1 : ℤ) at hy
  simp [Fin.sum_univ_two] at hy
