import OMAStatements.S_mo_486794
import Mathlib
open OMA.S_mo_486794
namespace RouteExample
private def L := [4,4,4,4]
private def M := [1]
private def A (p : Cell) := 4*p.1+p.2
private def B (p : Cell) := 10*(p.1+p.2)+(p.2-(p.1+1))+((p.1+1)-p.2)
private theorem bounds {i j : ℕ} (h : skew L M (i,j) = true) : i < 4 ∧ j < 4 := by
  by_cases hi : i < 4
  · interval_cases i <;> simp_all [L,M,skew,inside]
  · have e : L[i]? = none := List.getElem?_eq_none (by simpa [L] using Nat.le_of_not_gt hi)
    simp [skew,inside,e] at h
private theorem ssA : SS (skew L M) A := by
  intro ⟨i,j⟩ hij
  have ⟨hi,hj⟩ := bounds hij
  interval_cases i <;> interval_cases j <;> decide
private theorem ssB : SS (skew L M) B := by
  intro ⟨i,j⟩ hij
  have ⟨hi,hj⟩ := bounds hij
  interval_cases i <;> interval_cases j <;> decide
private theorem onlyOne {x a b : Cell} {u v : List Cell} (hx : x ∈ u ++ [a] ++ v) (hy : x ∉ u ++ [b] ++ v) : x = a := by
  simp only [List.mem_append,List.mem_singleton] at *
  tauto
private theorem impossible {r s : List Cell} (h : near r s) {x y : Cell} (hne : x ≠ y) (hx : x ∈ r) (hy : y ∈ r) (hx' : x ∉ s) (hy' : y ∉ s) : False := by
  rcases h with rfl | ⟨u,v,p,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
  · exact hx' hx
  · exact hne ((onlyOne hx hx').trans (onlyOne hy hy').symm)
  · exact hne ((onlyOne hx hx').trans (onlyOne hy hy').symm)
end RouteExample
open RouteExample
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_486794.main) := by
  intro f
  have incl (i : ℕ) : M[i]?.getD 0 ≤ L[i]?.getD 0 := by cases i <;> simp [M,L]
  have x := (f L M (by decide) (by decide) incl A B (0,0) (by decide) (by decide) (by decide) ssA ssB (by decide)).2.2
  exact impossible x (x := (0,2)) (y := (0,3)) (by decide) (by decide) (by decide) (by decide) (by decide)
