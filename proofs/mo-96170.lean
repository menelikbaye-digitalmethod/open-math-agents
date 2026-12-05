import OMAStatements.S_mo_96170
import Mathlib
open OMA.S_mo_96170 MvPolynomial
private noncomputable def Q : MvPolynomial (Fin 2) ℂ := X 0 ^ 2 + X 1 ^ 2
private lemma derivQ (i : Fin 2) (s : Fin 2 → ℂ) : eval s (pderiv i Q) = 2 * s i := by
  fin_cases i <;> simp [Q, pderiv_pow, pderiv_X, Pi.single_apply]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_96170.main) := by
  intro h
  have hn : Q ≠ 0 := by
    intro hz
    have := congrArg (eval (fun _ : Fin 2 => (1 : ℂ))) hz
    norm_num [Q] at this
  have hh : Q.IsHomogeneous 2 := by
    exact ((isHomogeneous_X ℂ (0 : Fin 2)).pow 2).add ((isHomogeneous_X ℂ (1 : Fin 2)).pow 2)
  have ht : ∀ s : Fin 2 → ℂ, eval s Q = 0 → (∀ i, eval s (pderiv i Q) = 0) → s = 0 := by
    intro s _ hs
    funext i
    simpa [derivQ] using hs i
  have hc := (h 2 2 (by decide) (by decide) Q hn hh ht 1).1 0 1
  obtain ⟨b,hb⟩ := hc.bddAbove_image (f := fun x => x.2.re) (Complex.continuous_re.comp continuous_snd).continuousOn
  let t := |b| + 1
  have hm : (0, (t : ℂ)) ∈ {x | U 2 Q 1 0 0 x ≤ 1} := by
    change U 2 Q 1 0 0 (0, (t : ℂ)) ≤ 1
    simp [U, derivQ, Q, Fin.sum_univ_two] <;> nlinarith [sq_nonneg ‖(t : ℂ)‖, sq_nonneg t, sq_nonneg |t|]
  have hh' := hb (Set.mem_image_of_mem (fun x : (Fin 2 → ℂ) × ℂ => x.2.re) hm)
  change |b| + 1 ≤ b at hh'
  linarith [le_abs_self b]
