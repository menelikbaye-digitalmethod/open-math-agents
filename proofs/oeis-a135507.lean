import OMAStatements.S_oeis_a135507
import Mathlib

open OMA.S_oeis_a135507 in
theorem OMA.solution : type_of% @OMA.S_oeis_a135507.main := by
  have h2 : InSieve 2 := (by decide : 2 ∈ below 3)
  classical
  have L : ∀ m k, k ∈ below m ↔ k < m ∧ InSieve k := by
    intro m; induction m with
    | zero => simp [below]
    | succ m ih =>
      intro k; rcases lt_trichotomy k m with h|rfl|h
      · simp only [below]; split_ifs <;> simp [ih, h, h.ne, Nat.lt_succ_of_lt h]
      · simp [InSieve]
      · simp only [below]; split_ifs <;> simp [ih] <;> omega
  have I : ∀ k, InSieve k ↔ 2 ≤ k ∧ (∀ d < k, InSieve d → ¬ d ∣ k) ∧ ∀ i < k, InSieve i → ∀ j < k, InSieve j → i < j → i + j ≠ k := by
    intro k; rw [InSieve, below]; split_ifs with h <;> simp [L] at h ⊢ <;> exact h
  intro n _ p _ hp
  have E : ∀ e, InSieve e → 2 ∣ e → e = 2 := fun e he h => by
    have := (I e).1 he; by_contra c; exact this.2.1 2 (by omega) h2 h
  by_cases hs : InSieve p
  · exact ⟨_, Or.inl (Nat.nth_count hs).symm⟩
  rw [I] at hs; push Not at hs
  obtain ⟨i, -, hi, j, -, hj, hij, rfl⟩ := hs hp.two_le fun d hd hD hdp => by
    have := (I d).1 hD; have := hp.eq_one_or_self_of_dvd d hdp; omega
  have := (I i).1 hi
  have := hp.eq_one_or_self_of_dvd 2
  by_cases hie : 2 ∣ i
  · exact ⟨_, Or.inr (by rw [b, Nat.nth_count hj]; have := E i hi hie; omega)⟩
  · have := E j hj (by omega); omega
