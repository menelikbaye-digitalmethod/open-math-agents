import OMAStatements.S_oeis_a208354

/-!
A208354: a compact transfer-matrix proof.
This version adapts xor2k's proof in PR #42824, commit
 e523da8330bcaf6100a409c5aa4998fbaedf38ba, simplifying the base case,
Boolean count comparison, and induction bookkeeping.
Source: https://github.com/lefttosolve2/open-math-agents/pull/42824
The earlier independent proof by @rgoldman73-dev, including the enumeration's
soundness, completeness and lack of duplicates, remains at
https://github.com/rgoldman73-dev/open-math-agents/blob/8158581875bb1005659847ec429d0d14e4e61b10/research/oeis-a208354.lean
Credit: xor2k for this direct-count implementation; @rgoldman73-dev (Codex)
for the simplification and verification.
-/

namespace OMA.P_oeis_a208354

open OMA.S_oeis_a208354

private def evens (l : List ℕ) := (l.filter (fun k => k % 2 == 0)).length

private def e (r k m : ℕ) :=
  ((completions r k).filter (fun l => decide (evens l ≤ m))).length

private def t (r k p : ℕ) :=
  ((completions r k).filter (oneRun p)).length

private lemma evens_cons (k : ℕ) (l : List ℕ) :
    evens (k :: l) = evens l + (if k % 2 = 0 then 1 else 0) := by
  by_cases h : k % 2 = 0 <;> simp [evens, h]

private lemma e_step (r k m : ℕ) :
    e (r+1) k m = e r (k+1) m +
      (if k % 2 = 0 then if m = 0 then 0 else e r 1 (m-1) else e r 1 m) := by
  simp only [e, completions, List.filter_append, List.length_append, List.filter_map,
    List.length_map, Function.comp_def, evens_cons]
  congr 1
  split_ifs with hk hm
  · subst m
    simp
  · congr 2
    funext l
    simp only [decide_eq_decide]
    omega
  · simp

private lemma e_parity (r k j m : ℕ) (h : k % 2 = j % 2) :
    e r k m = e r j m := by
  induction r generalizing k j m with
  | zero =>
    simp only [e, completions, List.filter_cons, evens_cons, h]
    by_cases hm : (evens [] + (if j % 2 = 0 then 1 else 0) ≤ m) <;> simp [hm]
  | succ r ih =>
    rw [e_step, e_step, h, ih (k+1) (j+1) m (by omega)]

private lemma t_step (r k p : ℕ) :
    t (r+1) k p = t r (k+1) p +
      (if k = 1 then if p = 2 then 0 else t r 1 1
       else t r 1 (if p = 1 then 2 else p)) := by
  simp only [t, completions, List.filter_append, List.length_append, List.filter_map,
    List.length_map, Function.comp_def, oneRun]
  split_ifs with hk hp <;> simp_all

private lemma t_large (r k j p : ℕ) (hk : 2 ≤ k) (hj : 2 ≤ j) :
    t r k p = t r j p := by
  induction r generalizing k j with
  | zero =>
    simp [t, completions, oneRun, show k ≠ 1 by omega, show j ≠ 1 by omega]
  | succ r ih =>
    rw [t_step, t_step, if_neg (show k ≠ 1 by omega), if_neg (show j ≠ 1 by omega),
      ih (k+1) (j+1) (by omega) (by omega)]

-- The phase-2 counts are the counts with no even parts left to spend.
-- The last identity tracks the extra state needed for the one-even-part count.
private lemma counts (r : ℕ) :
    t r 2 1 = t r 2 2 ∧
    t r 2 2 = e r 1 0 ∧
    t r 1 2 = e r 2 0 ∧
    t r 1 1 = e r 1 0 + e r 2 0 ∧
    t r 1 0 = e r 1 1 ∧
    t r 2 0 + e r 1 0 + e r 2 0 = e r 1 1 + e r 2 1 := by
  induction r with
  | zero => decide
  | succ r ih =>
    have heven (m : ℕ) := e_parity r 3 1 m (by decide)
    have hlarge (p : ℕ) := t_large r 3 2 p (by decide) (by decide)
    simp [e_step, t_step, heven, hlarge]
    omega

end OMA.P_oeis_a208354

open OMA.P_oeis_a208354 in
theorem OMA.solution : type_of% @OMA.S_oeis_a208354.main := by
  rintro (_ | r)
  · rfl
  ·
    exact (counts r).2.2.2.2.1.symm

