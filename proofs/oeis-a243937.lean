import OMAStatements.S_oeis_a243937
import Mathlib

open OMA.S_oeis_a243937

private lemma lb {m k : ℕ} (hm : m ≠ 1) (h : ∀ p < k, p.Prime → m % p ≠ 0) : k ≤ m.minFac := by
  by_contra hc
  exact h _ (not_le.mp hc) (Nat.minFac_prime hm) (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd m))

private lemma ub {m k : ℕ} (hk : 2 ≤ k) (h : m % k = 0) : m.minFac ≤ k :=
  Nat.minFac_le_of_dvd hk (Nat.dvd_of_mod_eq_zero h)

private lemma mem0 {n : ℕ} (h : n % 6 = 0) (hn : 6 ≤ n) : n ∈ S := by
  refine ⟨hn, Nat.even_iff.mpr (by omega), ?_⟩
  have h1 := ub (m := n - 3) (k := 3) (by omega) (by omega)
  have h2 := lb (m := n - 1) (k := 5) (by omega) fun p hp hpp => by interval_cases p <;> first | omega | exact absurd hpp (by decide)
  omega

private lemma notmem4 {n : ℕ} (h : n % 6 = 4) : n ∉ S := by
  rintro ⟨hn, -, hlt⟩
  have h1 := ub (m := n - 1) (k := 3) (by omega) (by omega)
  have h2 := lb (m := n - 3) (k := 3) (by omega) fun p hp hpp => by interval_cases p <;> first | omega | exact absurd hpp (by decide)
  omega

private lemma mem8 {n : ℕ} (h : n % 30 = 8) : n ∈ S := by
  refine ⟨by omega, Nat.even_iff.mpr (by omega), ?_⟩
  have h1 := ub (m := n - 3) (k := 5) (by omega) (by omega)
  have h2 := lb (m := n - 1) (k := 7) (by omega) fun p hp hpp => by interval_cases p <;> first | omega | exact absurd hpp (by decide)
  omega

private lemma notmem26 {n : ℕ} (h : n % 30 = 26) : n ∉ S := by
  rintro ⟨hn, -, hlt⟩
  have h1 := ub (m := n - 1) (k := 5) (by omega) (by omega)
  have h2 := lb (m := n - 3) (k := 7) (by omega) fun p hp hpp => by interval_cases p <;> first | omega | exact absurd hpp (by decide)
  omega

private lemma infS : (Set.ofPred (· ∈ S)).Infinite :=
  Set.infinite_of_not_bddAbove fun ⟨B, hB⟩ => by have := hB (mem0 (n := 6 * (B + 1)) (by omega) (by omega)); omega

private noncomputable def b (i : ℕ) : ℕ := Nat.nth (· ∈ S) i

private lemma step (i : ℕ) :
    b (i + 1) ∈ S ∧ ((b i % 6 = 0 ∧ (b (i + 1) = b i + 2 ∨ (b (i + 1) = b i + 6 ∧ b i + 2 ∉ S))) ∨
      (b i % 6 = 2 ∧ b (i + 1) = b i + 4)) := by
  have hx : b i ∈ S := Nat.nth_mem_of_infinite infS i
  have hy : b (i + 1) ∈ S := Nat.nth_mem_of_infinite infS (i + 1)
  have hlt : b i < b (i + 1) := (Nat.nth_lt_nth infS).mpr (Nat.lt_succ_self i)
  have ex : b i % 2 = 0 := Nat.even_iff.mp hx.2.1
  have ey : b (i + 1) % 2 = 0 := Nat.even_iff.mp hy.2.1
  have hx6 : 6 ≤ b i := hx.1
  have n4x : b i % 6 ≠ 4 := fun h => notmem4 h hx
  have n4y : b (i + 1) % 6 ≠ 4 := fun h => notmem4 h hy
  have hl (z : ℕ) (hz : z ∈ S) (h : b i < z) : b (i + 1) ≤ z := by
    by_contra hc; have := Nat.le_nth_of_lt_nth_succ (p := (· ∈ S)) (k := i) (not_le.mp hc) hz; unfold b at h; omega
  refine ⟨hy, ?_⟩
  rcases (show b i % 6 = 0 ∨ b i % 6 = 2 by omega) with h | h
  · left
    have h6 := hl (b i + 6) (mem0 (by omega) (by omega)) (by omega)
    refine ⟨h, ?_⟩
    by_cases h2 : b i + 2 ∈ S
    · have := hl _ h2 (by omega); left; omega
    · rcases (show b (i + 1) = b i + 2 ∨ b (i + 1) = b i + 6 by omega) with e | e
      · exact Or.inl e
      · exact Or.inr ⟨e, h2⟩
  · right
    have h4 := hl (b i + 4) (mem0 (by omega) (by omega)) (by omega)
    exact ⟨h, by omega⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a243937.main := by
  have dv (m : ℕ) : d (m + 1) = b (m + 1) - b m := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n hn; obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [dv]; have := step m; omega
  · intro n hn; obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [dv, dv]; have := step m; have := step (m + 1); omega
  · intro n hn; obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [dv, dv]; have := step m; have := step (m + 1); omega
  · intro n hn h; obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h6 (i : ℕ) (hi : i < 5) : b (m + i + 1) - b (m + i) = 6 := by
      have := h i hi; rwa [show m + 1 + i = (m + i) + 1 by omega, dv] at this
    have hbm : ∀ i ≤ 5, b (m + i) = b m + 6 * i := by
      intro i; induction i with
      | zero => intro _; simp
      | succ i ih =>
        intro hi; have := ih (by omega); have := h6 i (by omega); have := step (m + i)
        rw [show m + (i + 1) = m + i + 1 by omega]; omega
    have h0 := (step m).2; have := h6 0 (by omega)
    set i := (6 - (b m / 6) % 5) % 5
    have hi : i < 5 := Nat.mod_lt _ (by omega)
    have hbi := hbm i (by omega)
    have hstep := (step (m + i)).2
    have h6i := h6 i hi
    have hm8 : (b (m + i) + 2) % 30 = 8 := by omega
    rcases hstep with ⟨-, e | ⟨-, e⟩⟩ | e
    · omega
    · exact e (mem8 hm8)
    · omega
  · intro n hn h; obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h24 (i : ℕ) (hi : i < 5) : b (m + 2 * i + 1) - b (m + 2 * i) = 2 ∧ b (m + 2 * i + 2) - b (m + 2 * i + 1) = 4 := by
      obtain ⟨h1, h2⟩ := h i hi
      rw [show m + 1 + 2 * i = (m + 2 * i) + 1 by omega, dv] at h1
      rw [show m + 1 + 2 * i + 1 = (m + 2 * i + 1) + 1 by omega, dv] at h2
      exact ⟨h1, h2⟩
    have hbm : ∀ i ≤ 5, b (m + 2 * i) = b m + 6 * i := by
      intro i; induction i with
      | zero => intro _; simp
      | succ i ih =>
        intro hi; have := ih (by omega); obtain ⟨a1, a2⟩ := h24 i (by omega)
        have := step (m + 2 * i); have := step (m + 2 * i + 1)
        rw [show m + 2 * (i + 1) = m + 2 * i + 2 by omega]; omega
    have h0 := (step m).2; obtain ⟨a1, _⟩ := h24 0 (by omega)
    set i := (9 - (b m / 6) % 5) % 5
    have hi : i < 5 := Nat.mod_lt _ (by omega)
    have hbi := hbm i (by omega)
    obtain ⟨t, _⟩ := step (m + 2 * i)
    obtain ⟨b1, _⟩ := h24 i hi
    have := (step (m + 2 * i)).2
    exact notmem26 (n := b (m + 2 * i + 1)) (by omega) t
