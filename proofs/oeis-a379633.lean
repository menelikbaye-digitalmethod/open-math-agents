import OMAStatements.S_oeis_a379633

/-!
# Proof of A379633 right-border conjecture

We show that for every `n ≥ 1`, `M ∈ row n` if and only if `1 ≤ M ∧ ∃ k ≤ M, n = T M - T k`,
and that `row n` is non-empty and pairwise non-increasing (`List.Pairwise (· ≥ ·)`).
Therefore the last entry of `row n` equals the minimum of that set, which is `A212652 n`.
-/

namespace OMA.P_oeis_a379633

open OMA.S_oeis_a379633

private lemma t_succ (r : ℕ) : T (r + 1) = T r + (r + 1) := by
  unfold T
  have h : (r + 1) * (r + 1 + 1) = r * (r + 1) + 2 * (r + 1) := by ring
  rw [h]
  omega

private lemma t_mono : Monotone T := by
  apply monotone_nat_of_le_succ
  intro r
  rw [t_succ]
  omega

private lemma sum_range_add_eq_t_sub (a j : ℕ) (ha : 1 ≤ a) :
    ∑ i ∈ Finset.range j, (a + i) = T (a + j - 1) - T (a - 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, ih]
    have hle : T (a - 1) ≤ T (a + j - 1) := t_mono (by omega)
    have hr : a + j - 1 + 1 = a + j := by omega
    have hs : T (a + j) = T (a + j - 1) + (a + j) := by
      conv_lhs => rw [← hr]
      rw [t_succ (a + j - 1), hr]
    have hr2 : a + (j + 1) - 1 = a + j := by omega
    rw [hr2, hs]
    omega

private lemma consecutive_part_last_anti {n j₁ a₁ j₂ a₂ : ℕ}
    (hj₁ : 1 ≤ j₁) (hj₁₂ : j₁ ≤ j₂)
    (hs₁ : ∑ i ∈ Finset.range j₁, (a₁ + i) = n)
    (hs₂ : ∑ i ∈ Finset.range j₂, (a₂ + i) = n) :
    a₂ + j₂ - 1 ≤ a₁ + j₁ - 1 := by
  by_contra! hlt
  have ha : a₁ + j₁ < a₂ + j₂ := by omega
  set d := j₂ - j₁
  have hd : j₂ = d + j₁ := by omega
  rw [hd, Finset.sum_range_add] at hs₂
  have hlt_sum : ∑ i ∈ Finset.range j₁, (a₁ + i) < ∑ i ∈ Finset.range j₁, (a₂ + (d + i)) := by
    apply Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr hj₁⟩
    intro i _
    omega
  omega

private lemma mem_row_iff (n M : ℕ) (hn : 1 ≤ n) :
    M ∈ row n ↔ 1 ≤ M ∧ ∃ k, k ≤ M ∧ n = T M - T k := by
  unfold row
  simp only [List.mem_flatMap, List.mem_filterMap, List.mem_range]
  constructor
  · rintro ⟨j, _, a, _, hcond⟩
    split_ifs at hcond with h
    · simp only [Option.some.injEq] at hcond
      rcases h with ⟨hj, ha, hsum⟩
      subst hcond
      refine ⟨by omega, a - 1, by omega, ?_⟩
      rw [← hsum, sum_range_add_eq_t_sub a j ha]
  · rintro ⟨hM, k, hk, heq⟩
    have hlt : k < M := by
      by_contra! hle
      have : k = M := by omega
      subst this
      omega
    set a := k + 1
    set j := M - k
    have ha : 1 ≤ a := by omega
    have hj : 1 ≤ j := by omega
    have hsum : ∑ i ∈ Finset.range j, (a + i) = n := by
      rw [sum_range_add_eq_t_sub a j ha]
      have h1 : a + j - 1 = M := by omega
      have h2 : a - 1 = k := by omega
      rw [h1, h2, heq]
    have hj_lt : j < n + 1 := by
      have : j ≤ ∑ i ∈ Finset.range j, (a + i) := by
        calc j = ∑ _i ∈ Finset.range j, 1 := by simp
          _ ≤ ∑ i ∈ Finset.range j, (a + i) := by
              apply Finset.sum_le_sum
              intro i _
              omega
      omega
    have ha_lt : a < n + 1 := by
      have h0 : 0 ∈ Finset.range j := Finset.mem_range.mpr hj
      have : a ≤ ∑ i ∈ Finset.range j, (a + i) :=
        Finset.single_le_sum (f := fun i => a + i) (fun _ _ => Nat.zero_le _) h0
      omega
    refine ⟨j, hj_lt, a, ha_lt, ?_⟩
    rw [if_pos ⟨hj, ha, hsum⟩]
    simp only [Option.some.injEq]
    omega

private lemma row_ne_nil (n : ℕ) (hn : 1 ≤ n) : row n ≠ [] := by
  intro hnil
  have hmem : n ∈ row n := by
    rw [mem_row_iff n n hn]
    refine ⟨hn, n - 1, Nat.sub_le n 1, ?_⟩
    have hsum := sum_range_add_eq_t_sub n 1 hn
    simp only [Finset.range_one, Finset.sum_singleton, add_zero, Nat.add_sub_cancel] at hsum
    exact hsum
  rw [hnil] at hmem
  exact List.not_mem_nil hmem

private lemma row_pairwise (n : ℕ) : (row n).Pairwise (· ≥ ·) := by
  unfold row
  rw [List.pairwise_flatMap]
  constructor
  · intro j _
    rw [List.pairwise_filterMap]
    refine List.Pairwise.imp ?_ (List.pairwise_lt_range (n := n + 1))
    intro a₁ a₂ _ b₁ hb₁ b₂ hb₂
    split_ifs at hb₁ with h₁
    split_ifs at hb₂ with h₂
    simp only [Option.some.injEq] at hb₁ hb₂
    subst hb₁ hb₂
    exact consecutive_part_last_anti h₁.1 le_rfl h₁.2.2 h₂.2.2
  · refine List.Pairwise.imp ?_ (List.pairwise_lt_range (n := n + 1))
    intro j₁ j₂ hj₁₂ x hx y hy
    simp only [List.mem_filterMap, List.mem_range] at hx hy
    rcases hx with ⟨a₁, _, h₁⟩
    rcases hy with ⟨a₂, _, h₂⟩
    split_ifs at h₁ with c₁
    split_ifs at h₂ with c₂
    simp only [Option.some.injEq] at h₁ h₂
    subst h₁ h₂
    exact consecutive_part_last_anti c₁.1 (Nat.le_of_lt hj₁₂) c₁.2.2 c₂.2.2

private lemma getLast_le_of_pairwise :
    ∀ {l : List ℕ}, l.Pairwise (· ≥ ·) → ∀ (hne : l ≠ []) {x : ℕ}, x ∈ l →
      l.getLast hne ≤ x
  | [], _, hne, _, _ => absurd rfl hne
  | [y], _, _, x, hx => by
    simp only [List.mem_singleton] at hx
    subst hx
    simp
  | y :: z :: t, hp, hne, x, hx => by
    rw [List.pairwise_cons] at hp
    rw [List.getLast_cons (List.cons_ne_nil z t)]
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact hp.1 _ (List.getLast_mem (List.cons_ne_nil z t))
    · exact getLast_le_of_pairwise hp.2 (List.cons_ne_nil z t) hmem

end OMA.P_oeis_a379633

theorem OMA.solution : type_of% @OMA.S_oeis_a379633.main := by
  intro n hn
  let S : Set ℕ := {M : ℕ | 1 ≤ M ∧ ∃ k, k ≤ M ∧ n = OMA.S_oeis_a379633.T M - OMA.S_oeis_a379633.T k}
  have hne : OMA.S_oeis_a379633.row n ≠ [] := OMA.P_oeis_a379633.row_ne_nil n hn
  have hlast_mem : (OMA.S_oeis_a379633.row n).getLast hne ∈ OMA.S_oeis_a379633.row n :=
    List.getLast_mem hne
  have hS_ne : S.Nonempty := by
    refine ⟨(OMA.S_oeis_a379633.row n).getLast hne, ?_⟩
    exact (OMA.P_oeis_a379633.mem_row_iff n _ hn).mp hlast_mem
  have hinf_mem : OMA.S_oeis_a379633.A212652 n ∈ OMA.S_oeis_a379633.row n :=
    (OMA.P_oeis_a379633.mem_row_iff n _ hn).mpr (Nat.sInf_mem hS_ne)
  have h1 : OMA.S_oeis_a379633.A212652 n ≤ (OMA.S_oeis_a379633.row n).getLast hne :=
    Nat.sInf_le ((OMA.P_oeis_a379633.mem_row_iff n _ hn).mp hlast_mem)
  have h2 : (OMA.S_oeis_a379633.row n).getLast hne ≤ OMA.S_oeis_a379633.A212652 n :=
    OMA.P_oeis_a379633.getLast_le_of_pairwise (OMA.P_oeis_a379633.row_pairwise n) hne hinf_mem
  rw [List.getLast?_eq_some_getLast hne, show (OMA.S_oeis_a379633.row n).getLast hne =
    OMA.S_oeis_a379633.A212652 n by omega]
