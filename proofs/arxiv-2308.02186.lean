import OMAStatements.S_arxiv_2308_02186
import Mathlib

-- Lemma 5.1 of arXiv:2308.02186. With a = S_p and D = w_{p+1} + ... + w_l ≥ 0 one has S_l = a + D,
-- and all three claims are statements about the floor and fractional part of a and a + D.

open OMA.S_arxiv_2308_02186 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2308_02186.main := by
  intro M w hw hsum p l hp hpl hl
  have hD : 0 ≤ ∑ i ∈ Finset.Ioc p l, w i :=
    Finset.sum_nonneg fun i hi => (hw i (by
      rw [Finset.mem_Ioc] at hi; rw [Finset.mem_Icc]; omega)).le
  have hS : ∀ n, p ≤ n → partialSum w n = partialSum w p + ∑ i ∈ Finset.Ioc p n, w i := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      rw [Finset.sum_Ioc_succ_top hn, ← add_assoc, ← ih]
      unfold partialSum
      rw [Finset.sum_Icc_succ_top (by omega)]
  have hSl := hS l hpl.le
  generalize (∑ i ∈ Finset.Ioc p l, w i) = D at hD hSl ⊢
  unfold μ u
  rw [hSl]
  generalize partialSum w p = a
  have hmono : ⌊a⌋ ≤ ⌊a + D⌋ := Int.floor_mono (by linarith)
  have h1 : ⌊a⌋ + 1 < ⌊a + D⌋ + 1 ↔ 1 - Int.fract a ≤ D := by
    rw [add_lt_add_iff_right, ← Int.add_one_le_iff, Int.le_floor]
    have := Int.self_sub_floor a
    push_cast
    constructor <;> intro h <;> linarith
  refine ⟨h1, ?_, ?_⟩
  · rw [← not_le, ← h1]
    constructor
    · intro h; omega
    · intro h; omega
  · have e1 := Int.self_sub_floor a
    have e2 := Int.self_sub_floor (a + D)
    constructor
    · intro h
      have h' : ⌊a⌋ = ⌊a + D⌋ := by omega
      have : (⌊a⌋ : ℝ) = (⌊a + D⌋ : ℝ) := by exact_mod_cast h'
      linarith
    · intro h
      have : (⌊a⌋ : ℝ) = (⌊a + D⌋ : ℝ) := by linarith
      have h' : ⌊a⌋ = ⌊a + D⌋ := by exact_mod_cast this
      omega
