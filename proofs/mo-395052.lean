import OMAStatements.S_mo_395052
import Mathlib

private abbrev V := Fin 6 → ℂ
private noncomputable def block (i j k : Fin 6) : V [⋀^Fin 3]→ₗ[ℂ] ℂ :=
  Matrix.detRowAlternating.compLinearMap (LinearMap.funLeft ℂ ℂ ![i,j,k])
private noncomputable def w := block 0 1 2 + block 3 4 5
private def e (i : Fin 6) : V := fun j => if j = i then 1 else 0
private lemma calcW (x y z : V) : w.curryLeft x ![y,z] =
 x 0 * y 1 * z 2 - x 0 * y 2 * z 1 - x 1 * y 0 * z 2 + x 1 * y 2 * z 0 + x 2 * y 0 * z 1 - x 2 * y 1 * z 0 +
 (x 3 * y 4 * z 5 - x 3 * y 5 * z 4 - x 4 * y 3 * z 5 + x 4 * y 5 * z 3 + x 5 * y 3 * z 4 - x 5 * y 4 * z 3) := by
 let row := Fin.cons (α := fun _ : Fin 3 => V) x ![y,z]
 change (Matrix.of (fun i j : Fin 3 => row i (![0,1,2] j))).det + (Matrix.of (fun i j : Fin 3 => row i (![3,4,5] j))).det = _
 rw [Matrix.det_fin_three, Matrix.det_fin_three]
 rfl

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_395052.main) := by
 intro h
 have hi : Function.Injective w.curryLeft := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  have H (i j : Fin 6) : w.curryLeft x ![e i,e j] = 0 := by rw [hx]; rfl
  simp only [calcW] at H
  funext a
  fin_cases a
  · simpa +decide [e] using H 1 2
  · simpa +decide [e] using H 2 0
  · simpa +decide [e] using H 0 1
  · simpa +decide [e] using H 4 5
  · simpa +decide [e] using H 5 3
  · simpa +decide [e] using H 3 4
 let t : V [⋀^Fin 2]→ₗ[ℂ] ℂ := Matrix.detRowAlternating.compLinearMap (LinearMap.funLeft ℂ ℂ ![(0 : Fin 6),3])
 obtain ⟨x,hx⟩ := h 6 2 (by decide) (by decide) (by decide) w hi t
 have H := congrArg (fun f : V [⋀^Fin 2]→ₗ[ℂ] ℂ => f ![e 0,e 3]) hx
 change w.curryLeft x ![e 0,e 3] = (Matrix.of (fun i j : Fin 2 => (![e 0,e 3] i) (![(0 : Fin 6),3] j))).det at H
 rw [calcW, Matrix.det_fin_two] at H
 simp +decide [e, Matrix.of_apply, Matrix.cons_val_one] at H
