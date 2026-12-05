import OMAStatements.S_mo_358657
import Mathlib

open OMA.S_mo_358657

def tri (a : ℝ) : Fin 3 → Point := ![(0,0), (a,0), (2*a,a)]

private theorem triX (a : ℝ) (ha : 0 < a) : Function.Injective (fun i => (tri a i).1) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [tri] at h ⊢ <;> linarith

private theorem triSimple (a : ℝ) (ha : 0 < a) : Simple (tri a) := by
  refine ⟨fun i j h => triX a ha (congrArg Prod.fst h), ?_⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [NonAdjacent] at hij ⊢

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_358657.main) := by
  intro h
  let p : Polygon 3 := ⟨tri 1, triSimple 1 (by norm_num), triX 1 (by norm_num)⟩
  let q : Polygon 3 := ⟨tri 2, triSimple 2 (by norm_num), triX 2 (by norm_num)⟩
  have scale (r : Rotation) (i : Fin 3) : proj r (q.val i) = 2 * proj r (p.val i) := by
    fin_cases i <;> simp [p,q,tri,proj] <;> ring
  have e : rotationOrder p = rotationOrder q := by
    funext r i j
    apply propext
    change proj r (p.val i) ≤ proj r (p.val j) ↔ proj r (q.val i) ≤ proj r (q.val j)
    rw [scale, scale]
    constructor <;> intro hh <;> linarith
  have he := h 3 (by omega) e
  have hx := congrArg (fun w : Polygon 3 => (w.val 1).1) he
  norm_num [p,q,tri] at hx
