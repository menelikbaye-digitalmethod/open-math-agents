import OMAReductions.R_oeis_a288992_R1

/-!
# A288992, step H1 of R1: the band holds for every m in [1.28, 1.29)

The iterates of the pair map are prefix-stable, every block (0010, 001, 000) has letters 0/1 and
starts with 0, and no word produced by the map has two adjacent 1s. So among positions k, k+1 one is
a 0, giving `n ≤ 2 a(n)` and `a(n) ≤ 2 n`, hence `1/2 ≤ a(n)/n ≤ 2` and the band.
Written by agent M1 (ptc-prover-bot).
-/

namespace OMA.P_oeis_a288992_R1_H1
open OMA.S_oeis_a288992

/-! ## Local structure of the words: letters are 0/1 and a 1 is always followed by 0 -/

/-- The block written for the pair `(a, b)`. -/
def blk (a b : ℕ) : List ℕ :=
  if a = 0 ∧ b = 0 then [0, 0, 1, 0]
  else if a = 0 ∧ b = 1 then [0, 0, 1]
  else if a = 1 ∧ b = 0 then [0, 0, 0]
  else []

theorem step_cons (a b : ℕ) (t : List ℕ) : step (a :: b :: t) = blk a b ++ step t := by
  simp only [step, blk]

theorem blk_cases (a b : ℕ) :
    blk a b = [0, 0, 1, 0] ∨ blk a b = [0, 0, 1] ∨ blk a b = [0, 0, 0] ∨ blk a b = [] := by
  unfold blk
  split_ifs <;> simp

/-- Letters are at most 1, and a 1 is followed by 0 (reading past the end gives 0). -/
def Good (l : List ℕ) : Prop :=
  ∀ i, l.getD i 0 ≤ 1 ∧ (l.getD i 0 = 1 → l.getD (i + 1) 0 = 0)

theorem good_of_small (l : List ℕ) (hl : l.length ≤ 4)
    (h : ∀ i, i < 4 → l.getD i 0 ≤ 1 ∧ (l.getD i 0 = 1 → l.getD (i + 1) 0 = 0)) : Good l := by
  intro i
  rcases Nat.lt_or_ge i 4 with hi | hi
  · exact h i hi
  · rw [List.getD_eq_default _ _ (by omega)]
    omega

theorem good_blk (a b : ℕ) : Good (blk a b) := by
  rcases blk_cases a b with h | h | h | h <;> rw [h] <;>
    refine good_of_small _ (by simp) (fun i hi => ?_) <;> interval_cases i <;> simp

theorem good_append {B s : List ℕ} (hB : Good B) (hs : Good s) (h0 : s.getD 0 0 = 0) :
    Good (B ++ s) := by
  intro i
  rcases Nat.lt_or_ge i B.length with hi | hi
  · rw [List.getD_append _ _ _ _ hi]
    refine ⟨(hB i).1, fun h1 => ?_⟩
    rcases Nat.lt_or_ge (i + 1) B.length with hj | hj
    · rw [List.getD_append _ _ _ _ hj]
      exact (hB i).2 h1
    · rw [List.getD_append_right _ _ _ _ hj, show i + 1 - B.length = 0 by omega]
      exact h0
  · rw [List.getD_append_right _ _ _ _ hi, List.getD_append_right _ _ _ _ (by omega),
      show i + 1 - B.length = i - B.length + 1 by omega]
    exact hs (i - B.length)

theorem blk_head (a b : ℕ) (s : List ℕ) (h0 : s.getD 0 0 = 0) : (blk a b ++ s).getD 0 0 = 0 := by
  rcases blk_cases a b with h | h | h | h <;> rw [h] <;> first | rfl | (rw [List.nil_append]; exact h0)

theorem step_head : ∀ t : List ℕ, (step t).getD 0 0 = 0
  | a :: b :: t => by rw [step_cons]; exact blk_head a b _ (step_head t)
  | [] => by simp [step]
  | [_] => by simp [step]

theorem good_step : ∀ t : List ℕ, Good (step t)
  | a :: b :: t => by
      rw [step_cons]
      exact good_append (good_blk a b) (good_step t) (step_head t)
  | [] => by
      intro i
      simp [step]
  | [_] => by
      intro i
      simp [step]

/-! ## Prefix stability of the iterates -/

theorem step_prefix : ∀ u r : List ℕ, step u <+: step (u ++ r)
  | a :: b :: t, r => by
      rw [List.cons_append, List.cons_append, step_cons, step_cons]
      exact (List.prefix_append_right_inj _).mpr (step_prefix t r)
  | [], r => by simp [step]
  | [_], r => by simp [step]

theorem iter_prefix_succ (j : ℕ) : step^[j] [0, 0] <+: step^[j + 1] [0, 0] := by
  induction j with
  | zero => exact ⟨[1, 0], rfl⟩
  | succ j ih =>
    obtain ⟨r, hr⟩ := ih
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply' (n := j + 1), ← hr]
    exact step_prefix _ r

theorem getD_of_prefix {u v : List ℕ} (h : u <+: v) {i : ℕ} (hi : i < u.length) :
    v.getD i 0 = u.getD i 0 := by
  obtain ⟨r, rfl⟩ := h
  exact List.getD_append _ _ _ _ hi

/-! ## Consequences for A288991 -/

theorem A_le_one (k : ℕ) : A288991 k ≤ 1 := by
  unfold A288991
  rw [Function.iterate_succ_apply']
  exact (good_step _ (k - 1)).1

theorem no_two_ones {k : ℕ} (hk : 1 ≤ k) (h1 : A288991 k = 1) : A288991 (k + 1) = 0 := by
  unfold A288991 at h1 ⊢
  set U := step^[k + 2] [0, 0] with hU
  have hpre : U <+: step^[k + 1 + 2] [0, 0] := iter_prefix_succ (k + 2)
  have hlen : k - 1 < U.length := by
    by_contra hge
    rw [List.getD_eq_default _ _ (by omega)] at h1
    omega
  have hL : (step^[k + 1 + 2] [0, 0]).getD (k - 1) 0 = 1 := by rw [getD_of_prefix hpre hlen, h1]
  rw [show k + 1 - 1 = k - 1 + 1 by omega]
  rw [show k + 1 + 2 = (k + 2) + 1 by omega, Function.iterate_succ_apply'] at hL ⊢
  exact (good_step _ (k - 1)).2 hL

/-- The positions of 0. -/
def Z (k : ℕ) : Prop := 1 ≤ k ∧ A288991 k = 0

instance : DecidablePred Z := fun k => inferInstanceAs (Decidable (1 ≤ k ∧ A288991 k = 0))

theorem Z_or (k : ℕ) (hk : 1 ≤ k) : Z k ∨ Z (k + 1) := by
  by_cases h : A288991 k = 0
  · exact Or.inl ⟨hk, h⟩
  · have h1 : A288991 k = 1 := by have := A_le_one k; omega
    exact Or.inr ⟨by omega, no_two_ones hk h1⟩

theorem Z_infinite : (Set.ofPred Z).Infinite := by
  apply Set.infinite_of_not_bddAbove
  rintro ⟨B, hB⟩
  rcases Z_or (B + 1) (by omega) with h | h
  · have := hB h; omega
  · have := hB h; omega

theorem count_lower (i : ℕ) : i ≤ Nat.count Z (2 * i + 1) := by
  induction i with
  | zero => omega
  | succ i ih =>
    rw [show 2 * (i + 1) + 1 = 2 * i + 1 + 1 + 1 by omega, Nat.count_succ, Nat.count_succ]
    rcases Z_or (2 * i + 1) (by omega) with h | h
    · rw [if_pos h]; split_ifs <;> omega
    · rw [if_pos h]; split_ifs <;> omega

theorem a_bounds (n : ℕ) (hn : 1 ≤ n) : n ≤ 2 * a n ∧ a n ≤ 2 * n := by
  have hmem : Z (a n) := Nat.nth_mem_of_infinite Z_infinite (n - 1)
  have hcount : Nat.count Z (a n) = n - 1 := Nat.count_nth_of_infinite Z_infinite (n - 1)
  have hle : Nat.count Z (a n) ≤ a n := Nat.count_le Z
  have hup : a n < 2 * n + 1 :=
    Nat.nth_lt_of_lt_count (lt_of_lt_of_le (by omega : n - 1 < n) (count_lower n))
  have h1 := hmem.1
  constructor <;> omega

theorem band : OMA.R_oeis_a288992_R1.H1 := by
  intro m hm1 hm2 n hn
  obtain ⟨hl, hu⟩ := a_bounds n hn
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hl' : (n : ℝ) ≤ 2 * (a n : ℝ) := by exact_mod_cast hl
  have hu' : (a n : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hu
  have hx1 : (1 : ℝ) / 2 ≤ (a n : ℝ) / n := by
    rw [le_div_iff₀ hnr]; linarith
  have hx2 : (a n : ℝ) / n ≤ 2 := by
    rw [div_le_iff₀ hnr]; linarith
  constructor
  · norm_num at hm1 hm2 ⊢; linarith
  · norm_num at hm1 hm2 ⊢; linarith

end OMA.P_oeis_a288992_R1_H1

theorem OMA.solution : OMA.R_oeis_a288992_R1.H1 := OMA.P_oeis_a288992_R1_H1.band

