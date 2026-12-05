import OMAStatements.S_mo_281856
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_281856.main := by
  classical
  intro P G X _ _ _ _ _ _ _ _ _ tf reg comm cont
  let x : X := Classical.ofNonempty
  refine ⟨x, fun p => ?_⟩
  obtain ⟨g,hg,uniq⟩ := reg x (p • x)
  have hf := (isCompact_range (cont x)).finite_of_discrete
  let f (n : ℕ) : ↑(Set.range (fun q : P => q • x)) := ⟨p^n • x, p^n, rfl⟩
  have := hf.to_subtype
  obtain ⟨i,j,hij,he⟩ := Finite.exists_ne_map_eq_of_infinite f
  have aux (n : ℕ) : p^n • x = g^n • x := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ' p, mul_smul, ih, comm, ← hg, ← mul_smul, ← pow_succ]
  have eqx : g^i • x = g^j • x := by simpa only [f, aux] using congrArg Subtype.val he
  have eqg : g^i = g^j := (reg x (g^j • x)).unique eqx rfl
  have gone : g = 1 := by
    apply tf g
    apply isOfFinOrder_iff_pow_eq_one.mpr
    rcases lt_or_gt_of_ne hij with h | h
    · refine ⟨j-i, by omega, ?_⟩
      apply mul_left_cancel (a := g^i)
      rw [← pow_add, Nat.add_sub_of_le h.le, mul_one, eqg]
    · refine ⟨i-j, by omega, ?_⟩
      apply mul_left_cancel (a := g^j)
      rw [← pow_add, Nat.add_sub_of_le h.le, mul_one, eqg]
  simpa [gone] using hg.symm
