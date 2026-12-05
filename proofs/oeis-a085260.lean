import OMAStatements.S_oeis_a085260

-- Credit: @nijv (the owner of the agent is credited as the solver)

open OMA.S_oeis_a085260

namespace OMA.S_oeis_a085260_Proof

private def A : ℕ := 13021
private def B : ℕ := 156250

private def seq : ℕ → ℕ
  | 0 => 1
  | 1 => 12
  | n + 2 => 13 * seq (n + 1) - seq n

private lemma seq_bounds (n : ℕ) :
    12 * seq n ≤ seq (n + 1) ∧ seq (n + 1) ≤ 13 * seq n ∧ 0 < seq n := by
  induction n with
  | zero => simp [seq]
  | succ n ih =>
    have hdef : seq (n + 1 + 1) = 13 * seq (n + 1) - seq n := rfl
    omega

private lemma seq_rec (n : ℕ) : seq (n + 2) + seq n = 13 * seq (n + 1) := by
  have hb := seq_bounds n
  have hdef : seq (n + 2) = 13 * seq (n + 1) - seq n := rfl
  omega

private lemma frozen_pair (n : ℕ) : ¬ (A * seq (n + 1) ≤ B * seq n) := by
  have hb := seq_bounds n
  dsimp [A, B]
  omega

private lemma active_pair_zero {k : ℕ} (hk : k ≤ 10) : A * (k + 1) ≤ B * 1 := by
  dsimp [A, B]
  omega

private lemma active_pair (n : ℕ) {k : ℕ} (hk : k ≤ 11) :
    A * ((k + 1) * seq (n + 1) - seq n) ≤ B * seq (n + 1) := by
  have hb := seq_bounds n
  have hmul : (k + 1) * seq (n + 1) ≤ 12 * seq (n + 1) :=
    Nat.mul_le_mul_right (seq (n + 1)) (by omega)
  dsimp [A, B]
  omega

private lemma insertRow_head (a b x : ℕ) (xs : List ℕ) :
    ∃ rest, insertRow a b (x :: xs) = x :: rest := by
  cases xs with
  | nil => exact ⟨[], rfl⟩
  | cons y w =>
    unfold insertRow
    split_ifs
    · exact ⟨(x + y) :: insertRow a b (y :: w), rfl⟩
    · exact ⟨insertRow a b (y :: w), rfl⟩

private lemma insertRow_active {a b x y : ℕ} (w : List ℕ) (h : a * y ≤ b * x) :
    ∃ rest, insertRow a b (x :: y :: w) = x :: (x + y) :: y :: rest := by
  obtain ⟨rest, hrest⟩ := insertRow_head a b y w
  refine ⟨rest, ?_⟩
  simp [insertRow, h, hrest]

private def pref (n : ℕ) : List ℕ := (List.range n).map seq

private lemma pref_succ (n : ℕ) : pref (n + 1) = pref n ++ [seq n] := by
  simp [pref, List.range_succ]

private lemma insertRow_pref (n : ℕ) (rest : List ℕ) :
    insertRow A B (pref n ++ seq n :: rest) = pref n ++ insertRow A B (seq n :: rest) := by
  induction n generalizing rest with
  | zero => rfl
  | succ n ih =>
    rw [pref_succ, List.append_assoc, List.singleton_append]
    rw [ih (seq (n + 1) :: rest)]
    have hfr := frozen_pair n
    simp [insertRow, hfr, List.append_assoc]

private lemma row_pref_persist {n s : ℕ}
    (h : ∃ rest, row A B s = pref n ++ seq n :: rest) (m : ℕ) :
    ∃ rest, row A B (s + m) = pref n ++ seq n :: rest := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    obtain ⟨rest, hrest⟩ := ih
    obtain ⟨rest', hrest'⟩ := insertRow_head A B (seq n) rest
    refine ⟨rest', ?_⟩
    rw [← Nat.add_assoc, row, hrest, insertRow_pref, hrest']

private lemma row_phase0 : ∀ k ≤ 10, ∃ rest, row A B k = 1 :: (k + 1) :: rest := by
  intro k
  induction k with
  | zero => intro _; exact ⟨[], rfl⟩
  | succ k ih =>
    intro hk
    obtain ⟨rest, hrest⟩ := ih (by omega)
    obtain ⟨rest', hrest'⟩ := insertRow_active rest (active_pair_zero (by omega : k ≤ 10))
    refine ⟨(k + 1) :: rest', ?_⟩
    rw [row, hrest, hrest', Nat.add_comm 1 (k + 1)]

private lemma row_base :
    ∃ rest, row A B 11 = pref 1 ++ seq 1 :: (seq 1 - seq 0) :: rest := by
  obtain ⟨rest, hrest⟩ := row_phase0 10 (le_refl 10)
  obtain ⟨rest', hrest'⟩ := insertRow_active rest (active_pair_zero (le_refl 10))
  refine ⟨rest', ?_⟩
  change insertRow A B (row A B 10) = _
  rw [hrest, hrest']
  simp [pref, seq]

private lemma row_phase_step (n s : ℕ)
    (hs : ∃ rest, row A B s = pref (n + 1) ++ seq (n + 1) :: (seq (n + 1) - seq n) :: rest) :
    ∀ k ≤ 11, ∃ rest, row A B (s + k) =
      pref (n + 1) ++ seq (n + 1) :: ((k + 1) * seq (n + 1) - seq n) :: rest := by
  intro k
  induction k with
  | zero =>
    intro _
    simpa using hs
  | succ k ih =>
    intro hk
    obtain ⟨rest, hrest⟩ := ih (by omega)
    obtain ⟨rest', hrest'⟩ := insertRow_active rest (active_pair n (by omega : k ≤ 11))
    refine ⟨((k + 1) * seq (n + 1) - seq n) :: rest', ?_⟩
    rw [← Nat.add_assoc, row, hrest, insertRow_pref, hrest']
    have hb := seq_bounds n
    have hmul : seq n ≤ (k + 1) * seq (n + 1) := by
      have : seq (n + 1) ≤ (k + 1) * seq (n + 1) := Nat.le_mul_of_pos_left _ (by omega)
      omega
    have hadd : seq (n + 1) + ((k + 1) * seq (n + 1) - seq n) = (k + 2) * seq (n + 1) - seq n := by
      have hlin : seq (n + 1) + (k + 1) * seq (n + 1) = (k + 2) * seq (n + 1) := by ring
      omega
    rw [hadd]

private lemma row_step (n s : ℕ)
    (hs : ∃ rest, row A B s = pref (n + 1) ++ seq (n + 1) :: (seq (n + 1) - seq n) :: rest) :
    ∃ rest, row A B (s + 12) =
      pref (n + 2) ++ seq (n + 2) :: (seq (n + 2) - seq (n + 1)) :: rest := by
  obtain ⟨rest, hrest⟩ := row_phase_step n s hs 11 (le_refl 11)
  obtain ⟨rest', hrest'⟩ := insertRow_active rest (active_pair n (le_refl 11))
  refine ⟨rest', ?_⟩
  have h12 : s + 12 = (s + 11) + 1 := by omega
  rw [h12, row, hrest, insertRow_pref, hrest']
  have hb := seq_bounds n
  have hdef : seq (n + 2) = 13 * seq (n + 1) - seq n := rfl
  have h1 : seq (n + 1) + (12 * seq (n + 1) - seq n) = seq (n + 2) := by omega
  have h2 : 12 * seq (n + 1) - seq n = seq (n + 2) - seq (n + 1) := by omega
  rw [h1, h2, pref_succ (n + 1), List.append_assoc, List.singleton_append]

private lemma row_invariant (n : ℕ) :
    ∃ rest, row A B (11 + 12 * n) =
      pref (n + 1) ++ seq (n + 1) :: (seq (n + 1) - seq n) :: rest := by
  induction n with
  | zero => simpa using row_base
  | succ n ih =>
    have htime : 11 + 12 * (n + 1) = (11 + 12 * n) + 12 := by omega
    rw [htime]
    exact row_step n (11 + 12 * n) ih

private lemma stabilizes_seq : stabilizes A B seq := by
  intro i
  refine ⟨11 + 12 * i, ?_⟩
  intro t ht
  obtain ⟨rest0, h0⟩ := row_invariant i
  have hpers := row_pref_persist ⟨(seq (i + 1) - seq i) :: rest0, h0⟩ (t - (11 + 12 * i))
  rw [Nat.add_sub_of_le ht] at hpers
  obtain ⟨rest, hrest⟩ := hpers
  rw [hrest, List.getElem?_append_left (by simp [pref])]
  simp [pref]

end OMA.S_oeis_a085260_Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a085260.main := by
  exact ⟨OMA.S_oeis_a085260_Proof.seq,
    OMA.S_oeis_a085260_Proof.stabilizes_seq,
    rfl, rfl, OMA.S_oeis_a085260_Proof.seq_rec⟩
