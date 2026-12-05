import OMAStatements.S_mo_373769
import Mathlib

/-!
Recover the two halves of each inhabited dyadic interval. The parent count and
one new range query determine both child counts.
-/

namespace OMA.P_mo_373769

open OMA.S_mo_373769

private def bind {n : ℕ} {α β : Type}
    (first : Strategy n α) (next : α → Strategy n β) : Strategy n β :=
  match first with
  | .answer value => next value
  | .query interval branch => .query interval fun result => bind (branch result) next

private theorem run_bind {n : ℕ} {α β : Type}
    (tree : Strategy n α) (next : α → Strategy n β) (oracle : Interval n → ℕ) :
    (bind tree next).run oracle =
      let first := tree.run oracle
      let last := (next first.1).run oracle
      (last.1, first.2 + last.2) := by
  induction tree with
  | answer value => simp [bind, Strategy.run]
  | query interval branch ih =>
    simp only [bind, Strategy.run, ih (oracle interval)]
    rw [Nat.add_right_comm]

private def between (missing : Finset ℕ) (a b : ℕ) : Finset ℕ :=
  missing.filter fun i => a ≤ i ∧ i < b

private def readCount (n a b : ℕ) : Strategy n ℕ :=
  if h : a < min b n then
    .query ⟨(a, min b n), h, min_le_right _ _⟩ Strategy.answer
  else
    .answer 0

private theorem run_readCount {n : ℕ} {missing : Finset ℕ}
    (hmissing : ∀ i ∈ missing, i < n) (a b : ℕ) :
    ((readCount n a b).run (count missing)).1 = (between missing a b).card ∧
      ((readCount n a b).run (count missing)).2 ≤ 1 := by
  unfold readCount
  split
  · rename_i h
    have heq : between missing a (min b n) = between missing a b := by
      ext i
      simp only [between, Finset.mem_filter]
      constructor
      · intro hi
        exact ⟨hi.1, hi.2.1, lt_of_lt_of_le hi.2.2 (min_le_left _ _)⟩
      · intro hi
        exact ⟨hi.1, hi.2.1, lt_min hi.2.2 (hmissing i hi.1)⟩
    exact ⟨congrArg Finset.card heq, le_rfl⟩
  · rename_i h
    have hempty : between missing a b = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      simp only [between, Finset.mem_filter] at hi
      exact h (lt_of_le_of_lt hi.2.1 (lt_min hi.2.2 (hmissing i hi.1)))
    simp [Strategy.run, hempty]

private theorem split_between (missing : Finset ℕ) (a m b : ℕ)
    (ham : a ≤ m) (hmb : m ≤ b) :
    between missing a m ∪ between missing m b = between missing a b ∧
      (between missing a m).card + (between missing m b).card =
        (between missing a b).card := by
  have hcover : between missing a m ∪ between missing m b = between missing a b := by
    ext i
    simp only [between, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hi, hai, him⟩ | ⟨hi, hmi, hib⟩)
      · exact ⟨hi, hai, him.trans_le hmb⟩
      · exact ⟨hi, ham.trans hmi, hib⟩
    · rintro ⟨hi, hai, hib⟩
      by_cases him : i < m
      · exact Or.inl ⟨hi, hai, him⟩
      · exact Or.inr ⟨hi, Nat.le_of_not_lt him, hib⟩
  have hdisjoint : Disjoint (between missing a m) (between missing m b) := by
    rw [Finset.disjoint_left]
    intro i hi hj
    simp only [between, Finset.mem_filter] at hi hj
    omega
  exact ⟨hcover, by rw [← Finset.card_union_of_disjoint hdisjoint, hcover]⟩

private def budget (d k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range d, min (2 ^ i) k

private theorem budget_branch (d a b : ℕ) (hpos : 0 < a + b) :
    1 + budget d a + budget d b ≤ budget (d + 1) (a + b) := by
  unfold budget
  rw [Finset.sum_range_succ', pow_zero, min_eq_left (show 1 ≤ a + b from hpos)]
  have hlevel (i : ℕ) :
      min (2 ^ i) a + min (2 ^ i) b ≤ min (2 ^ (i + 1)) (a + b) := by
    apply le_min
    · rw [pow_succ, Nat.mul_two]
      exact Nat.add_le_add (min_le_left _ _) (min_le_left _ _)
    · exact Nat.add_le_add (min_le_right _ _) (min_le_right _ _)
  have hsum := Finset.sum_le_sum (s := Finset.range d) (fun i _ => hlevel i)
  rw [Finset.sum_add_distrib] at hsum
  omega

private def solve (n : ℕ) (d : ℕ) (a k : ℕ) : Strategy n (Finset ℕ) :=
  if k = 0 then .answer ∅ else
    match d with
    | 0 => .answer {a}
    | d + 1 =>
      let m := a + 2 ^ d
      bind (readCount n a m) fun leftCount =>
        bind (solve n d a leftCount) fun left =>
          bind (solve n d m (k - leftCount)) fun right =>
            .answer (left ∪ right)

private theorem run_solve {n : ℕ} {missing : Finset ℕ}
    (hmissing : ∀ i ∈ missing, i < n) (d a k : ℕ)
    (hk : (between missing a (a + 2 ^ d)).card = k) :
    ((solve n d a k).run (count missing)).1 = between missing a (a + 2 ^ d) ∧
      ((solve n d a k).run (count missing)).2 ≤ budget d k := by
  induction d generalizing a k with
  | zero =>
    rw [solve]
    split
    · rename_i hzero
      have hempty : between missing a (a + 2 ^ 0) = ∅ :=
        Finset.card_eq_zero.mp (hk.trans hzero)
      exact ⟨hempty.symm, Nat.zero_le _⟩
    · rename_i hzero
      have hnonempty : (between missing a (a + 2 ^ 0)).Nonempty :=
        Finset.card_ne_zero.mp (hk.trans_ne hzero)
      have hunique : ∀ i ∈ between missing a (a + 2 ^ 0), i = a := by
        intro i hi
        simp only [between, Finset.mem_filter, pow_zero] at hi
        omega
      obtain ⟨i, hi⟩ := hnonempty
      have hsingleton : between missing a (a + 2 ^ 0) = {a} :=
        Finset.eq_singleton_iff_unique_mem.mpr ⟨hunique i hi ▸ hi, hunique⟩
      exact ⟨hsingleton.symm, Nat.zero_le _⟩
  | succ d ih =>
    rw [solve]
    split
    · rename_i hzero
      have hempty : between missing a (a + 2 ^ (d + 1)) = ∅ :=
        Finset.card_eq_zero.mp (hk.trans hzero)
      simp [Strategy.run, hempty]
    · rename_i hzero
      let m := a + 2 ^ d
      have hend : m + 2 ^ d = a + 2 ^ (d + 1) := by
        dsimp [m]
        rw [pow_succ, Nat.mul_two]
        omega
      have ha : a ≤ m := Nat.le_add_right _ _
      have hb : m ≤ a + 2 ^ (d + 1) := by rw [← hend]; omega
      obtain ⟨hcover, hcards⟩ := split_between missing a m (a + 2 ^ (d + 1)) ha hb
      rw [hk] at hcards
      obtain ⟨readCorrect, readCost⟩ := run_readCount hmissing a m
      let leftCount := (between missing a m).card
      have rightCount : (between missing m (m + 2 ^ d)).card = k - leftCount := by
        rw [hend]
        dsimp [leftCount]
        omega
      obtain ⟨leftCorrect, leftCost⟩ := ih a leftCount rfl
      obtain ⟨rightCorrect, rightCost⟩ := ih m (k - leftCount) rightCount
      have hsum : leftCount + (k - leftCount) = k := by dsimp [leftCount]; omega
      have hbound := budget_branch d leftCount (k - leftCount) (by omega)
      rw [hsum] at hbound
      change ((bind (readCount n a m) fun l =>
        bind (solve n d a l) fun left =>
          bind (solve n d m (k - l)) fun right =>
            .answer (left ∪ right)).run (count missing)).1 = between missing a (a + 2 ^ (d + 1)) ∧
        ((bind (readCount n a m) fun l =>
          bind (solve n d a l) fun left =>
            bind (solve n d m (k - l)) fun right =>
              .answer (left ∪ right)).run (count missing)).2 ≤ budget (d + 1) k
      have hread : ((readCount n a m).run (count missing)).1 = leftCount := readCorrect
      simp only [run_bind, Strategy.run, hread, leftCorrect, rightCorrect, Nat.add_zero]
      constructor
      · change between missing a m ∪ between missing m (m + 2 ^ d) = _
        rwa [hend]
      · omega

theorem solveArray (n k : ℕ) :
    ∃ tree : Strategy n (Finset ℕ),
      ∀ missing : Finset ℕ, (∀ i ∈ missing, i < n) → missing.card = k →
        (tree.run (count missing)).1 = missing ∧
          (tree.run (count missing)).2 ≤ ∑ i ∈ Finset.range (Nat.clog 2 n), min (2 ^ i) k := by
  refine ⟨solve n (Nat.clog 2 n) 0 k, ?_⟩
  intro missing hmissing hk
  have hcover : between missing 0 (0 + 2 ^ Nat.clog 2 n) = missing := by
    apply Finset.filter_true_of_mem
    intro i hi
    have hn := Nat.le_pow_clog (b := 2) (by decide) n
    exact ⟨Nat.zero_le _, by simpa only [Nat.zero_add] using (hmissing i hi).trans_le hn⟩
  have result := run_solve hmissing (Nat.clog 2 n) 0 k (by rwa [hcover])
  rwa [hcover] at result

end OMA.P_mo_373769

theorem OMA.solution : type_of% @OMA.S_mo_373769.main := by
  exact OMA.P_mo_373769.solveArray
