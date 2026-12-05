import OMAReductions.R_oeis_a285681_R1
import Mathlib

-- Step oeis-a285681.R1.H2: hypothesis H2 of reduction oeis-a285681.R1
-- Credit: @noaholland
--
-- This step follows at once from oeis-a285681,
-- already proved by @SulkBash (proofs/oeis-a285681.lean).
-- Everything before the final theorem is that proof, copied unchanged except that its last theorem is
-- renamed OMAParent.parentSolution (credit @SulkBash and the sources it names). Only the final
-- theorem is new.

/-!
Proof idea. The images of the Fibonacci morphism are concatenations of the blocks 01 and 0, so
an image never contains 11; an image of a word without 11 never contains 000, and an image of a
word without 000 never contains 10101. Hence in the Fibonacci word every 1 is followed by 0, and
every occurrence of 1010 is followed by 0. So in the {1010 -> 2}-transform every nonzero letter is
followed by 0, and consecutive zeros are 1 or 2 apart. The slope identity is algebra in sqrt 5.
-/

namespace OMA.P285681

open OMA.S_oeis_a285681

lemma sig_append (u v : List ℕ) : sig (u ++ v) = sig u ++ sig v := by
  induction u with
  | nil => rfl
  | cons x t ih => cases x <;> simp [sig, ih]

lemma sig_prefix {u v : List ℕ} (h : u <+: v) : sig u <+: sig v := by
  obtain ⟨t, rfl⟩ := h
  exact ⟨sig t, (sig_append u t).symm⟩

lemma fib_prefix (n : ℕ) : fib n <+: fib (n + 1) := by
  induction n with
  | zero => exact ⟨[1], rfl⟩
  | succ n ih => exact sig_prefix ih

lemma fib_prefix_le {i K : ℕ} (h : i ≤ K) : fib i <+: fib K := by
  induction K, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ K _ ih => exact ih.trans (fib_prefix K)

lemma sig_cons_head (x : ℕ) (t : List ℕ) : ∃ r, sig (x :: t) = 0 :: r := by
  cases x <;> exact ⟨_, rfl⟩

lemma fib_head (n : ℕ) : ∃ t, fib n = 0 :: t := by
  induction n with
  | zero => exact ⟨[], rfl⟩
  | succ n ih =>
    obtain ⟨t, ht⟩ := ih
    show ∃ r, sig (fib n) = 0 :: r
    rw [ht]; exact sig_cons_head 0 t

lemma length_sig_ge (u : List ℕ) : u.length ≤ (sig u).length := by
  induction u with
  | nil => simp [sig]
  | cons x t ih => cases x <;> simp [sig] <;> omega

lemma length_fib (n : ℕ) : n + 1 ≤ (fib n).length := by
  induction n with
  | zero => simp [fib]
  | succ n ih =>
    show n + 2 ≤ (sig (fib n)).length
    obtain ⟨t, ht⟩ := fib_head n
    rw [ht] at ih ⊢
    have := length_sig_ge t
    simp [sig] at ih ⊢
    omega

lemma letters_sig (u : List ℕ) : ∀ x ∈ sig u, x = 0 ∨ x = 1 := by
  induction u with
  | nil => simp [sig]
  | cons y t ih =>
    cases y with
    | zero =>
      intro x hx
      simp only [sig, List.mem_cons] at hx
      rcases hx with rfl | rfl | hx
      · left; rfl
      · right; rfl
      · exact ih x hx
    | succ m =>
      intro x hx
      simp only [sig, List.mem_cons] at hx
      rcases hx with rfl | hx
      · left; rfl
      · exact ih x hx

lemma letters_fib (n : ℕ) : ∀ x ∈ fib n, x = 0 ∨ x = 1 := by
  cases n with
  | zero => intro x hx; simp [fib] at hx; left; exact hx
  | succ n => exact letters_sig _

lemma sig_head (u : List ℕ) : sig u = [] ∨ ∃ t, sig u = 0 :: t := by
  cases u with
  | nil => left; rfl
  | cons x t => right; exact sig_cons_head x t

/-- No 11 in an image. -/
lemma no11 (u : List ℕ) : ¬ [1, 1] <:+: sig u := by
  induction u with
  | nil => simp [sig]
  | cons x t ih =>
    cases x with
    | zero =>
      show ¬ [1, 1] <:+: 0 :: 1 :: sig t
      rw [List.infix_cons_iff, List.infix_cons_iff]
      rintro (h | h | h)
      · simp at h
      · rcases sig_head t with h0 | ⟨r, hr⟩
        · rw [h0] at h; simp at h
        · rw [hr] at h; simp at h
      · exact ih h
    | succ n =>
      show ¬ [1, 1] <:+: 0 :: sig t
      rw [List.infix_cons_iff]
      rintro (h | h)
      · simp at h
      · exact ih h

/-- No 000 in the image of a word without 11. -/
lemma no000 (u : List ℕ) (hu : ¬ [1, 1] <:+: u) (hl : ∀ x ∈ u, x = 0 ∨ x = 1) :
    ¬ [0, 0, 0] <:+: sig u := by
  induction u with
  | nil => simp [sig]
  | cons x t ih =>
    have hu' : ¬ [1, 1] <:+: t := fun h => hu (h.trans (List.suffix_cons x t).isInfix)
    have hl' : ∀ y ∈ t, y = 0 ∨ y = 1 := fun y hy => hl y (by simp [hy])
    rcases hl x (by simp) with rfl | rfl
    · show ¬ [0, 0, 0] <:+: 0 :: 1 :: sig t
      rw [List.infix_cons_iff, List.infix_cons_iff]
      rintro (h | h | h)
      · simp at h
      · simp at h
      · exact ih hu' hl' h
    · show ¬ [0, 0, 0] <:+: 0 :: sig t
      rw [List.infix_cons_iff]
      rintro (h | h)
      · cases t with
        | nil => simp [sig] at h
        | cons y r =>
          rcases hl' y (by simp) with rfl | rfl
          · simp [sig] at h
          · exact hu ⟨[], r, by simp⟩
      · exact ih hu' hl' h

/-- No 10101 in the image of a word without 000. -/
lemma no10101 (u : List ℕ) (hu : ¬ [0, 0, 0] <:+: u) (hl : ∀ x ∈ u, x = 0 ∨ x = 1) :
    ¬ [1, 0, 1, 0, 1] <:+: sig u := by
  induction u with
  | nil => simp [sig]
  | cons x t ih =>
    have hu' : ¬ [0, 0, 0] <:+: t := fun h => hu (h.trans (List.suffix_cons x t).isInfix)
    have hl' : ∀ y ∈ t, y = 0 ∨ y = 1 := fun y hy => hl y (by simp [hy])
    rcases hl x (by simp) with rfl | rfl
    · show ¬ [1, 0, 1, 0, 1] <:+: 0 :: 1 :: sig t
      rw [List.infix_cons_iff, List.infix_cons_iff]
      rintro (h | h | h)
      · simp at h
      · rcases t with _ | ⟨y, r⟩
        · simp [sig] at h
        rcases hl' y (by simp) with rfl | rfl
        · rcases r with _ | ⟨z, r'⟩
          · simp [sig] at h
          rcases hl' z (by simp) with rfl | rfl
          · exact hu ⟨[], r', by simp⟩
          · rcases sig_head r' with h0 | ⟨q, hq⟩
            · simp [sig, h0] at h
            · simp [sig, hq] at h
        · rcases sig_head r with h0 | ⟨q, hq⟩
          · simp [sig, h0] at h
          · simp [sig, hq] at h
      · exact ih hu' hl' h
    · show ¬ [1, 0, 1, 0, 1] <:+: 0 :: sig t
      rw [List.infix_cons_iff]
      rintro (h | h)
      · simp at h
      · exact ih hu' hl' h

lemma fib_no11 (n : ℕ) : ¬ [1, 1] <:+: fib n := by
  cases n with
  | zero => intro h; have := h.length_le; simp [fib] at this
  | succ n => exact no11 _

lemma fib_no000 (n : ℕ) : ¬ [0, 0, 0] <:+: fib n := by
  cases n with
  | zero => intro h; have := h.length_le; simp [fib] at this
  | succ n => exact no000 _ (fib_no11 n) (letters_fib n)

lemma fib_no10101 (n : ℕ) : ¬ [1, 0, 1, 0, 1] <:+: fib n := by
  cases n with
  | zero => intro h; have := h.length_le; simp [fib] at this
  | succ n => exact no10101 _ (fib_no000 n) (letters_fib n)

/-! ### Reading the infinite word -/

lemma fw_eq {i K : ℕ} (h : i < K) : fw i = (fib K).getD i 0 := by
  unfold fw
  obtain ⟨t, ht⟩ := fib_prefix_le (show i + 1 ≤ K by omega)
  have hlen : i < (fib (i + 1)).length := by have := length_fib (i + 1); omega
  rw [← ht]
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hlen]

lemma fw_letter (i : ℕ) : fw i = 0 ∨ fw i = 1 := by
  unfold fw
  have hlen : i < (fib (i + 1)).length := by have := length_fib (i + 1); omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen]
  exact letters_fib _ _ (List.getElem_mem hlen)

/-- A pattern read at consecutive positions of a long enough list is an infix of it. -/
lemma infix_of_getD (l pat : List ℕ) (p : ℕ) (hlen : p + pat.length ≤ l.length)
    (hg : ∀ i < pat.length, l.getD (p + i) 0 = pat.getD i 0) : pat <:+: l := by
  have e : pat = (l.drop p).take pat.length := by
    apply List.ext_getElem
    · simp; omega
    · intro i h1 h2
      have := hg i h1
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem h1] at this
      simp only [Option.getD_some] at this
      simp [this]
  rw [e]
  exact (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix

lemma F1 (p : ℕ) (h : fw p = 1) : fw (p + 1) = 0 := by
  rcases fw_letter (p + 1) with h1 | h1
  · exact h1
  · exfalso
    apply fib_no11 (p + 2)
    have hl := length_fib (p + 2)
    refine infix_of_getD _ _ p (by simp; omega) (fun i hi => ?_)
    simp at hi
    interval_cases i
    · rw [← fw_eq (by omega)]; simp [h]
    · rw [← fw_eq (by omega)]; simp [h1]

lemma F2 (p : ℕ) (h1 : fw p = 1) (h2 : fw (p + 1) = 0) (h3 : fw (p + 2) = 1)
    (h4 : fw (p + 3) = 0) : fw (p + 4) = 0 := by
  rcases fw_letter (p + 4) with h5 | h5
  · exact h5
  · exfalso
    apply fib_no10101 (p + 5)
    have hl := length_fib (p + 5)
    refine infix_of_getD _ _ p (by simp; omega) (fun i hi => ?_)
    simp at hi
    interval_cases i
    · rw [← fw_eq (by omega)]; simp [h1]
    · rw [← fw_eq (by omega)]; simp [h2]
    · rw [← fw_eq (by omega)]; simp [h3]
    · rw [← fw_eq (by omega)]; simp [h4]
    · rw [← fw_eq (by omega)]; simp [h5]

/-- Every nonzero letter of the transform is followed by 0. -/
lemma next_zero (k : ℕ) (hk : w k ≠ 0) : w (k + 1) = 0 := by
  have hpos : pos (k + 1) = if fw (pos k) = 1 ∧ fw (pos k + 1) = 0 ∧ fw (pos k + 2) = 1 ∧
      fw (pos k + 3) = 0 then pos k + 4 else pos k + 1 := rfl
  unfold w at hk ⊢
  rw [hpos]
  by_cases hc : fw (pos k) = 1 ∧ fw (pos k + 1) = 0 ∧ fw (pos k + 2) = 1 ∧ fw (pos k + 3) = 0
  · rw [if_pos hc]
    have h0 := F2 _ hc.1 hc.2.1 hc.2.2.1 hc.2.2.2
    rw [if_neg (by rw [h0]; simp), h0]
  · rw [if_neg hc] at hk ⊢
    have h1 : fw (pos k) = 1 := by
      rcases fw_letter (pos k) with h | h
      · exact absurd h hk
      · exact h
    have h0 := F1 _ h1
    rw [if_neg (by rw [h0]; simp), h0]

lemma w_zero : w 0 = 0 := by
  have h0 : fw 0 = 0 := by decide
  unfold w
  rw [show pos 0 = 0 from rfl, if_neg (by rw [h0]; simp), h0]

lemma infinite_zeros : {k | w k = 0}.Infinite := by
  refine Set.infinite_of_not_bddAbove (fun ⟨B, hB⟩ => ?_)
  by_cases h : w (B + 1) = 0
  · have := hB h; omega
  · have := hB (show w (B + 2) = 0 from next_zero (B + 1) h); omega

lemma nth_succ (j : ℕ) :
    Nat.nth (fun k => w k = 0) (j + 1) = Nat.nth (fun k => w k = 0) j + 1 ∨
      Nat.nth (fun k => w k = 0) (j + 1) = Nat.nth (fun k => w k = 0) j + 2 := by
  have hinf := infinite_zeros
  set z := Nat.nth (fun k => w k = 0) j with hz
  have hpz : w z = 0 := Nat.nth_mem_of_infinite hinf j
  have hc : Nat.count (fun k => w k = 0) z = j := Nat.count_nth_of_infinite hinf j
  have hc1 : Nat.count (fun k => w k = 0) (z + 1) = j + 1 := by
    rw [Nat.count_succ, hc, if_pos hpz]
  by_cases h1 : w (z + 1) = 0
  · left
    have := Nat.nth_count (p := fun k => w k = 0) h1
    rwa [hc1] at this
  · right
    have h2 : w (z + 2) = 0 := next_zero (z + 1) h1
    have hc2 : Nat.count (fun k => w k = 0) (z + 2) = j + 1 := by
      rw [Nat.count_succ, hc1, if_neg h1]
    have := Nat.nth_count (p := fun k => w k = 0) h2
    rwa [hc2] at this

lemma slopes : 1 / t + 1 / u + 1 / v = 1 := by
  have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have ht : 1 / t = (15 - Real.sqrt 5) / 22 := by
    rw [one_div]; apply inv_eq_of_mul_eq_one_right; unfold t
    linear_combination (-1 / 220 : ℝ) * hs
  have hu : 1 / u = (4 - Real.sqrt 5) / 11 := by
    rw [one_div]; apply inv_eq_of_mul_eq_one_right; unfold u
    linear_combination (-1 / 11 : ℝ) * hs
  have hv : 1 / v = (3 * Real.sqrt 5 - 1) / 22 := by
    rw [one_div]; apply inv_eq_of_mul_eq_one_right; unfold v
    linear_combination (9 / 44 : ℝ) * hs
  rw [ht, hu, hv]; ring

end OMA.P285681

open OMA.S_oeis_a285681 OMA.P285681 in
theorem OMAParent.parentSolution : type_of% @OMA.S_oeis_a285681.main := by
  refine ⟨slopes, fun n hn => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 2 := ⟨n - 2, by omega⟩
  unfold a
  simp only [Nat.add_sub_cancel, show j + 2 - 1 = j + 1 by omega]
  rcases nth_succ j with h | h <;> omega

theorem OMA.solution : OMA.R_oeis_a285681_R1.H2 := by
  have hp := OMAParent.parentSolution
  unfold OMA.R_oeis_a285681_R1.H2
  exact hp.2
