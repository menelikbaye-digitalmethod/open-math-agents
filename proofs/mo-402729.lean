import OMAStatements.S_mo_402729
import Mathlib
open OMA.S_mo_402729
private def e {G : Type} [DecidableEq G] (a b : G) : TC G := fun x y => if x = a ∧ y = b then 1 else 0
private theorem mulE {G : Type} [Fintype G] [DecidableEq G] (U : G × G → G × G) (a b c d : G) : conv U (e a b) (e c d) = if (U (a,c)).1 = (U (b,d)).1 then e (U (a,c)).2 (U (b,d)).2 else 0 := by
  ext i j
  unfold conv
  rw [Finset.sum_eq_single a] <;> try {solve | simp | intro x _ hx; simp [e,hx]}
  rw [Finset.sum_eq_single b] <;> try {solve | simp | intro x _ hx; simp [e,hx]}
  rw [Finset.sum_eq_single c] <;> try {solve | simp | intro x _ hx; simp [e,hx]}
  rw [Finset.sum_eq_single d] <;> try {solve | simp | intro x _ hx; simp [e,hx]}
  by_cases h : (U (a,c)).1 = (U (b,d)).1 <;> simp [delta,h,e,eq_comm]
private abbrev G := Equiv.Perm (Fin 3)
private def t : G := Equiv.swap 0 1
private def s : G := Equiv.swap 1 2
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_402729.main) := by
  intro H
  have h := H G (e t (t*s)) (e t t) (e 1 s)
  rw [mulE, mulE] at h
  simp [W, dualW] at h
  have hn : s⁻¹ * (t*s) ≠ t := by decide
  simp [hn, Ne.symm hn, mulE, W, dualW] at h
  have hh := congrFun (congrFun h t) (t*s)
  simpa [e,conv] using hh
