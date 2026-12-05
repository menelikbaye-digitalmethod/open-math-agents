import OMAStatements.S_mo_266467
import Mathlib
open OMA.S_mo_266467 Polynomial
private def D : C where
  carrier := {p | p.1.coeff 0 = p.2.coeff 0}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' := by intro a b ha hb; change _ = _ at ha hb ⊢; simp [ha,hb]
  mul_mem' := by intro a b ha hb; change _ = _ at ha hb ⊢; simp [ha,hb]
  algebraMap_mem' := by intro r; rfl
private lemma ex (p : B) : extendsTo D p := by
  let d := max p.1.natDegree p.2.natDegree + 1
  let rev (a : R) := ∑ j ∈ Finset.range (d+1), monomial j (a.coeff (d-j))
  have cf (a : R) (j : ℕ) : (rev a).coeff j = if j ≤ d then a.coeff (d-j) else 0 := by classical simp [rev, coeff_monomial, Finset.mem_range]
  have h (a : R) (ha : a.natDegree < d) : flip d a (rev a) := by
    intro i
    split_ifs with h1 h2 h2
    · rw [cf, if_pos (by omega)]; congr 1; omega
    · rw [cf, if_neg (by omega)]
    · symm; apply coeff_eq_zero_of_natDegree_lt; omega
    · rfl
  have ha : p.1.natDegree < d := by dsimp [d]; omega
  have hb : p.2.natDegree < d := by dsimp [d]; omega
  refine ⟨d, (rev p.1, rev p.2), ?_, h _ ha, h _ hb⟩
  change (rev _).coeff 0 = (rev _).coeff 0
  simp [cf, coeff_eq_zero_of_natDegree_lt ha, coeff_eq_zero_of_natDegree_lt hb]
private lemma compatDTop : compatible D ⊤ := by
  constructor
  · intro p _; obtain ⟨d,q,_,h,k⟩ := ex p; exact ⟨d,q,trivial,h,k⟩
  · intro p _; exact ex p
private lemma gl (a : ℚ × ℚ) : a ∈ globals D ⊤ ↔ a.1 = a.2 := by
  change ((_ = _) ∧ True) ↔ _; simp
private lemma gr (a : ℚ × ℚ) : a ∈ globals ⊤ D ↔ a.1 = a.2 := by
  change (True ∧ (_ = _)) ↔ _; simp
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_266467.main) := by
  intro H
  obtain ⟨U,V,_,he,hm⟩ := H ⊥
  have diag (a : ℚ × ℚ) : a ∈ (⊥ : Subalgebra ℚ (ℚ × ℚ)) ↔ a.1 = a.2 := by
    rw [Algebra.mem_bot]; constructor
    · rintro ⟨r,rfl⟩; rfl
    · intro h; exact ⟨a.1, Prod.ext rfl h⟩
  have l := hm D ⊤ compatDTop (Set.ext fun a => (gl a).trans (diag a).symm)
  have r := hm ⊤ D ⟨compatDTop.2,compatDTop.1⟩ (Set.ext fun a => (gr a).trans (diag a).symm)
  have hx : ((0,1) : ℚ × ℚ) ∈ globals U V := ⟨r.1 trivial,l.2 trivial⟩
  rw [he] at hx
  exact zero_ne_one ((diag _).mp hx)
