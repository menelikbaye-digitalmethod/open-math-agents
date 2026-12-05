import OMAStatements.S_oeis_a285143
import Mathlib

namespace OMA.S_oeis_a285143

/-- A chain of words, each a proper prefix of the next. -/
def Chain (w : ℕ → List ℕ) : Prop := ∀ k, ∃ t, t ≠ [] ∧ w (k + 1) = w k ++ t

theorem chain_of (g : List ℕ → List ℕ) (hg : ∀ u v, g (u ++ v) = g u ++ g v)
    (hne : ∀ u, u ≠ [] → g u ≠ []) (w : ℕ → List ℕ) (hw : ∀ k, w (k + 1) = g (w k))
    (t0 : List ℕ) (ht0 : t0 ≠ []) (h01 : w 1 = w 0 ++ t0) : Chain w := by
  intro k
  induction k with
  | zero => exact ⟨t0, ht0, h01⟩
  | succ k ih =>
    obtain ⟨t, ht, h⟩ := ih
    exact ⟨g t, hne t ht, by rw [hw (k + 1), h, hg, ← hw k, h]⟩

theorem chain_mono (w : ℕ → List ℕ) (hw : Chain w) {j k : ℕ} (h : j ≤ k) :
    ∃ t, w k = w j ++ t := by
  induction k, h using Nat.le_induction with
  | base => exact ⟨[], by simp⟩
  | succ k _ ih =>
    obtain ⟨t, ht⟩ := ih
    obtain ⟨s, _, hs⟩ := hw k
    exact ⟨t ++ s, by rw [hs, ht, List.append_assoc]⟩

theorem chain_len (w : ℕ → List ℕ) (hw : Chain w) (k : ℕ) : k ≤ (w k).length := by
  induction k with
  | zero => omega
  | succ k ih =>
    obtain ⟨t, ht, h⟩ := hw k
    have : 1 ≤ t.length := List.length_pos_iff.2 ht
    rw [h, List.length_append]
    omega

/-- Every word of the chain long enough to contain position i agrees with `w (i + 1)` there. -/
theorem chain_agree (w : ℕ → List ℕ) (hw : Chain w) (K i : ℕ) (h1 : 1 ≤ i)
    (h2 : i ≤ (w K).length) : (w i).getD (i - 1) 0 = (w K).getD (i - 1) 0 := by
  have hl := chain_len w hw i
  rcases le_total i K with h | h
  · obtain ⟨t, ht⟩ := chain_mono w hw h
    rw [ht, List.getD_append _ _ _ _ (by omega)]
  · obtain ⟨t, ht⟩ := chain_mono w hw h
    rw [ht, List.getD_append _ _ _ _ (by omega)]

theorem chain_count (w : ℕ → List ℕ) (hw : Chain w) (l K m : ℕ) (hm : m ≤ (w K).length) :
    Nat.count (fun i => 1 ≤ i ∧ (w i).getD (i - 1) 0 = l) (m + 1) = ((w K).take m).count l := by
  induction m with
  | zero => simp [Nat.count_succ]
  | succ m ih =>
    have hlt : m < (w K).length := by omega
    rw [Nat.count_succ, ih (by omega), List.take_add_one, List.getElem?_eq_getElem hlt,
      Option.toList_some, List.count_append, List.count_singleton]
    have hag := chain_agree w hw K (m + 1) (by omega) (by omega)
    rw [show (w K).getD (m + 1 - 1) 0 = (w K)[m] by
      rw [Nat.add_sub_cancel, List.getD_eq_getElem (w K) 0 hlt]] at hag
    rw [hag]
    by_cases h : (w K)[m] = l
    · simp [h]
    · simp [h]

theorem flatMap_ne (f : ℕ → List ℕ) (hf : ∀ x, f x ≠ []) (u : List ℕ) (hu : u ≠ []) :
    u.flatMap f ≠ [] := by
  cases u with
  | nil => exact absurd rfl hu
  | cons x u => rw [List.flatMap_cons]; simp [hf x]


theorem sig_ne : ∀ x, sigma x ≠ [] := by
  intro x
  rcases x with _ | x <;> simp [sigma]

theorem iter_succ (k : ℕ) : iter (k + 1) = (iter k).flatMap sigma := by
  unfold iter
  rw [Function.iterate_succ_apply']

/-- The word used for position i. -/
def w (k : ℕ) : List ℕ := iter (2 * k + 1)

theorem w_succ (k : ℕ) : w (k + 1) = ((w k).flatMap sigma).flatMap sigma := by
  show iter (2 * (k + 1) + 1) = ((iter (2 * k + 1)).flatMap sigma).flatMap sigma
  rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by ring, iter_succ, iter_succ]

theorem w_chain : Chain w :=
  chain_of (fun u => (u.flatMap sigma).flatMap sigma)
    (fun _ _ => by simp only [List.flatMap_append])
    (fun u hu => flatMap_ne sigma sig_ne _ (flatMap_ne sigma sig_ne u hu)) w w_succ
    [1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0] (by simp) (by rfl)

/-- a(n) = m + 1 when position m + 1 of `w K` holds the n-th 0. -/
theorem a_val (K m n : ℕ) (hm : m < (w K).length) (h1 : ((w K).take m).count 0 + 1 = n)
    (h2 : (w K).getD m 0 = 0) : a n = m + 1 := by
  have hp : 1 ≤ m + 1 ∧ (w (m + 1)).getD (m + 1 - 1) 0 = 0 := by
    refine ⟨by omega, ?_⟩
    rw [chain_agree w w_chain K (m + 1) (by omega) (by omega), Nat.add_sub_cancel]
    exact h2
  have hc := chain_count w w_chain 0 K m (by omega)
  have h3 := Nat.nth_count (p := fun i => 1 ≤ i ∧ (w i).getD (i - 1) 0 = 0) hp
  rw [hc] at h3
  show Nat.nth (fun i => 1 ≤ i ∧ (w i).getD (i - 1) 0 = 0) (n - 1) = m + 1
  rw [← h1, Nat.add_sub_cancel]
  exact h3

/-- The counterexample: a(12) = 20. -/
theorem a_ce : a 12 = 20 := a_val 2 19 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem s_lo : (1732050807 / 1000000000 : ℝ) < Real.sqrt 3 := by
  rw [Real.lt_sqrt (by norm_num)]
  norm_num

theorem s_hi : Real.sqrt 3 < (1732050808 / 1000000000 : ℝ) := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

end OMA.S_oeis_a285143

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a285143.main) := by
  intro h
  have h1 := h 12 (by norm_num)
  rw [OMA.S_oeis_a285143.a_ce] at h1
  have hlo := OMA.S_oeis_a285143.s_lo
  have hhi := OMA.S_oeis_a285143.s_hi
  obtain ⟨h2, h3⟩ := h1
  push_cast at h2 h3
  linarith
