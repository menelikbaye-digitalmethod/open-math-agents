import OMAStatements.S_arxiv_2107_09775
import Mathlib

theorem OMA.seqLemma (a : ℕ → ℝ) (lam : ℝ) (hlam : 1 < lam) (ha : ∀ i, 0 ≤ a i)
    (hf : ∀ i, lam * a (i + 1) ≤ max (a (i + 2)) (a i)) :
    (∀ j : ℕ, lam * a (j + 1) ≤ a j → lam ^ (j + 1) * a (j + 1) ≤ a 0) ∧
    (∀ n m : ℕ, lam * a n ≤ a (n + 1) →
      lam * a (n + m) ≤ a (n + m + 1) ∧ lam ^ m * a n ≤ a (n + m)) := by
  have back : ∀ i, lam * a (i + 2) ≤ a (i + 1) → lam * a (i + 1) ≤ a i := by
    intro i h
    rcases le_max_iff.mp (hf i) with h1 | h1
    · have h2 := ha (i + 2)
      have h3 := ha (i + 1)
      have h4 := ha i
      have : a (i + 2) = 0 := by nlinarith
      have : a (i + 1) = 0 := by nlinarith
      nlinarith
    · exact h1
  have fwd : ∀ i, lam * a i ≤ a (i + 1) → lam * a (i + 1) ≤ a (i + 2) := by
    intro i h
    rcases le_max_iff.mp (hf i) with h1 | h1
    · exact h1
    · have h2 := ha (i + 2)
      have h3 := ha (i + 1)
      have h4 := ha i
      have : a i = 0 := by nlinarith
      have : a (i + 1) = 0 := by nlinarith
      nlinarith
  have hl0 : (0:ℝ) ≤ lam := by linarith
  refine ⟨?_, ?_⟩
  · intro j
    induction j with
    | zero => intro h; simpa using h
    | succ k ih =>
      intro h
      have h1 := back k h
      have h2 := ih h1
      have hp : 0 ≤ lam ^ (k + 1) := pow_nonneg hl0 _
      calc lam ^ (k + 1 + 1) * a (k + 1 + 1) = lam ^ (k + 1) * (lam * a (k + 2)) := by ring
        _ ≤ lam ^ (k + 1) * a (k + 1) := mul_le_mul_of_nonneg_left h hp
        _ ≤ a 0 := h2
  · intro n m h
    induction m with
    | zero => simpa using h
    | succ m ih =>
      obtain ⟨i1, i2⟩ := ih
      refine ⟨?_, ?_⟩
      · have := fwd (n + m) i1
        simpa [add_assoc] using this
      · calc lam ^ (m + 1) * a n = lam * (lam ^ m * a n) := by ring
          _ ≤ lam * a (n + m) := mul_le_mul_of_nonneg_left i2 hl0
          _ ≤ a (n + m + 1) := i1
          _ = a (n + (m + 1)) := by rw [add_assoc]

theorem OMA.solution : type_of% @OMA.S_arxiv_2107_09775.main := by
  intro E _ A S hS lam hlam flare x hx
  set a : ℕ → ℝ := fun i => ‖A^[i] x‖ with ha_def
  have ha : ∀ i, 0 ≤ a i := fun i => norm_nonneg _
  have hf : ∀ i, lam * a (i + 1) ≤ max (a (i + 2)) (a i) := by
    intro i
    have := flare (A^[i] x) (hS.iterate i hx)
    simp only [ha_def]
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact this
  obtain ⟨P1, P2⟩ := OMA.seqLemma a lam hlam ha hf
  have e0 : a 0 = ‖x‖ := by simp [ha_def]
  refine ⟨?_, ?_, ?_⟩
  · intro j hj h
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    have := P1 k (by simpa [ha_def] using h)
    simpa [ha_def] using this
  · intro j hj h
    have := (P2 0 j (by simpa [ha_def] using h)).2
    simpa [ha_def] using this
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rcases le_max_iff.mp (hf k) with h1 | h1
    · have := (P2 (k + 1) (k + 1) h1).2
      have e : k + 1 + (k + 1) = 2 * (k + 1) := by ring
      rw [e] at this
      exact le_max_of_le_left (by simpa [ha_def] using this)
    · have := P1 k h1
      rw [e0] at this
      exact le_max_of_le_right (by simpa [ha_def] using this)
