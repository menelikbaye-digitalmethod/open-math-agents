import OMAStatements.S_grid_prime_labeling

-- Reduction grid-prime-labeling.R1 of Prime labelings of grid graphs
-- Credit: @shunendo181-boop
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Proved here: grids with one row or one column (and the empty grids) are paths, and the labels
`1, 2, …, m·n` in reading order work, since consecutive integers are coprime; and a prime labeling
of the `n × m` grid transposes to one of the `m × n` grid. So it suffices to treat ladders `2 × n`
(`H1`, a theorem of Dean, also Ghorbani and Kamali) and the grids with `3 ≤ m ≤ n` (`H2`, open).
-/

namespace OMA.R_grid_prime_labeling_R1

open OMA.S_grid_prime_labeling

/-- Ladders (`m = 2`): proved by Dean and by Ghorbani and Kamali. -/
def H1 : Prop :=
  ∀ n : ℕ, ∃ f : Fin 2 × Fin n ≃ Fin (2 * n),
    ∀ p q : Fin 2 × Fin n, gridAdj 2 n p q → Nat.Coprime ((f p : ℕ) + 1) ((f q : ℕ) + 1)

/-- The remaining grids, `3 ≤ m ≤ n` (partial results: Sundaram, Ponraj and Somasundaram for a prime
`m` and `n ≤ m`; Curran for an odd prime `m` and `m < n ≤ m²`). -/
def H2 : Prop :=
  ∀ m n : ℕ, 3 ≤ m → m ≤ n → ∃ f : Fin m × Fin n ≃ Fin (m * n),
    ∀ p q : Fin m × Fin n, gridAdj m n p q → Nat.Coprime ((f p : ℕ) + 1) ((f q : ℕ) + 1)

lemma coprime_consecutive {a b : ℕ} (h : a + 1 = b ∨ b + 1 = a) : Nat.Coprime (a + 1) (b + 1) := by
  rcases h with rfl | rfl
  · simp [Nat.coprime_self_add_right]
  · simp [Nat.coprime_self_add_left]

/-- Grids with one row or one column are paths: label the cells in order. -/
lemma line_labeling (m n : ℕ) (h : m ≤ 1 ∨ n ≤ 1) : ∃ f : Fin m × Fin n ≃ Fin (m * n),
    ∀ p q : Fin m × Fin n, gridAdj m n p q → Nat.Coprime ((f p : ℕ) + 1) ((f q : ℕ) + 1) := by
  refine ⟨finProdFinEquiv, fun p q hpq => ?_⟩
  simp only [finProdFinEquiv_apply_val]
  apply coprime_consecutive
  rcases h with h | h
  · have hp : (p.1 : ℕ) = 0 := by have := p.1.isLt; omega
    have hq : (q.1 : ℕ) = 0 := by have := q.1.isLt; omega
    rw [hp, hq]
    rcases hpq with ⟨-, h2⟩ | ⟨-, h2⟩ <;> omega
  · have hp : (p.2 : ℕ) = 0 := by have := p.2.isLt; omega
    have hq : (q.2 : ℕ) = 0 := by have := q.2.isLt; omega
    rw [hp, hq]
    have hn : n = 1 := by have := p.2.isLt; omega
    subst hn
    rcases hpq with ⟨-, h2⟩ | ⟨-, h2⟩ <;> omega

/-- A labeling of the `n × m` grid gives one of the `m × n` grid. -/
lemma transpose_labeling (m n : ℕ) (h : ∃ f : Fin n × Fin m ≃ Fin (n * m),
    ∀ p q : Fin n × Fin m, gridAdj n m p q → Nat.Coprime ((f p : ℕ) + 1) ((f q : ℕ) + 1)) :
    ∃ f : Fin m × Fin n ≃ Fin (m * n),
      ∀ p q : Fin m × Fin n, gridAdj m n p q → Nat.Coprime ((f p : ℕ) + 1) ((f q : ℕ) + 1) := by
  obtain ⟨f, hf⟩ := h
  refine ⟨(Equiv.prodComm _ _).trans (f.trans (finCongr (Nat.mul_comm n m))), fun p q hpq => ?_⟩
  simp only [Equiv.trans_apply, Equiv.prodComm_apply, finCongr_apply, Fin.val_cast]
  apply hf
  unfold gridAdj at hpq ⊢
  simp only [Prod.fst_swap, Prod.snd_swap]
  exact hpq.symm

theorem main : H1 → H2 → type_of% @OMA.S_grid_prime_labeling.main := by
  intro h1 h2 m n
  rcases Nat.lt_or_ge m 2 with hm | hm
  · exact line_labeling m n (Or.inl (by omega))
  rcases Nat.lt_or_ge n 2 with hn | hn
  · exact line_labeling m n (Or.inr (by omega))
  rcases Nat.lt_or_ge m 3 with hm3 | hm3
  · obtain rfl : m = 2 := by omega
    exact h1 n
  rcases Nat.lt_or_ge n 3 with hn3 | hn3
  · obtain rfl : n = 2 := by omega
    exact transpose_labeling m 2 (h1 m)
  rcases le_total m n with hmn | hnm
  · exact h2 m n hm3 hmn
  · exact transpose_labeling m n (h2 n m hn3 hnm)

end OMA.R_grid_prime_labeling_R1
