import OMAReductions.R_OeisA87571_conjecture_R1
import Mathlib.Tactic

-- Rechecked against the pinned formal-conjectures parent: witness n=394,
-- prime concatenation 394393. Original solver attribution is preserved.

private lemma a_ne_zero_of_prime {n k : ℕ} (hk : k < n)
    (hp : (OeisA87571.concatNum n k).Prime) : OeisA87571.a n ≠ 0 := by
  have hmem : OeisA87571.concatNum n k ∈
      (List.range n).map (OeisA87571.concatNum n) := by
    apply List.mem_map.mpr
    exact ⟨k, List.mem_range.mpr hk, rfl⟩
  have hfound : (((List.range n).map (OeisA87571.concatNum n)).find? Nat.Prime).isSome = true := by
    exact List.find?_isSome.mpr ⟨_, hmem, decide_eq_true hp⟩
  unfold OeisA87571.a
  cases h : ((List.range n).map (OeisA87571.concatNum n)).find? Nat.Prime with
  | none => simpa [h] using hfound
  | some v =>
    have hvb : decide (Nat.Prime v) = true := List.find?_some (p := fun x : ℕ => decide (Nat.Prime x)) h
    have hv : Nat.Prime v := of_decide_eq_true hvb
    simpa [h] using hv.ne_zero

private lemma nonzero394 : OeisA87571.a 394 ≠ 0 := by
  apply a_ne_zero_of_prime (n := 394) (k := 1) (by omega)
  change Nat.Prime 394393
  norm_num

theorem OMA.solution : OMA.R_OeisA87571_conjecture_R1.H1 := by
  intro M hM
  refine ⟨394, by omega, by omega, by omega, ?_, nonzero394⟩
  norm_num
