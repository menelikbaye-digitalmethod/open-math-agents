import OMAStatements.S_arxiv_2206_01557

/-- Number of occurrences of a letter before a given index. -/
private def tally {A : Type*} [DecidableEq A] (f : ℕ → A) (x : A) : ℕ → ℕ
  | 0 => 0
  | i + 1 => tally f x i + if f i = x then 1 else 0

/-- Matching segments contribute the same increment to their prefix counts. -/
private theorem matchTally {A : Type*} [DecidableEq A] (f g : ℕ → A) (x : A)
    (i j k : ℕ) (h : ∀ t < k, f (i + t) = g (j + t)) :
    tally f x (i + k) + tally g x j = tally g x (j + k) + tally f x i := by
  induction k with
  | zero => simp [Nat.add_comm]
  | succ k ih =>
    have := ih (fun t ht => h t (by omega))
    rw [Nat.add_succ, Nat.add_succ, tally, tally, h k (by omega)]
    omega

theorem OMA.solution : type_of% @OMA.S_arxiv_2206_01557.main := by
  classical
  intro A μ w p n hp per bad proper
  by_contra hn
  have hn' : p < n := by omega
  have inv (x : A) (i : ℕ) : tally μ x (i + p) = tally μ x i + tally μ x p := by
    induction i with
    | zero => simp [tally]
    | succ i ih =>
      simp only [Nat.succ_add, tally, per, ih]
      omega
  have win (x : A) (i : ℕ) (hi : i + p ≤ n) :
      tally w x (i + p) = tally w x i + tally μ x p := by
    obtain ⟨j, h⟩ := proper i p hi hn'
    have e := matchTally w μ x i j p h
    rw [inv] at e
    omega
  -- Adjacent length-p windows have the same letter counts, so the entering
  -- letter equals the departing one.
  have step (i : ℕ) (hi : i + p < n) : w (i + p) = w i := by
    have := win (w i) i (by omega)
    have e := win (w i) (i + 1) (by omega)
    by_contra ne
    rw [show i + 1 + p = (i + p) + 1 by omega, tally, tally, if_neg ne, if_pos rfl] at e
    omega
  -- The prefix already matches. Only its one-letter extension needs checking.
  obtain ⟨j, h⟩ := proper 0 (n - 1) (by omega) (by omega)
  apply bad
  refine ⟨j, fun t ht => ?_⟩
  simp only [Nat.zero_add] at h ⊢
  by_cases h' : t < n - 1
  · exact h t h'
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' (show p ≤ t by omega)
    rw [step i ht, ← Nat.add_assoc, per]
    exact h i (by omega)
