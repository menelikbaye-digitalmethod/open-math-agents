import OMAStatements.S_oeis_a110772

-- Reduction oeis-a110772.R1 of A110772: Beginning with 2, least number not occurring earlier such that every partial concatenation is prime.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a110772_R1

open OMA.S_oeis_a110772

-- Fixed prefixes have prime extensions with arbitrarily large appended blocks.
def H1 : Prop :=
  ∀ c B : ℕ, ∃ m : ℕ, B < m ∧ (concat c m).Prime

-- A block avoided by the entire infinite orbit still has arbitrarily late prime opportunities.
def H2 : Prop :=
  ∀ m : ℕ, Odd m → ¬ 5 ∣ m →
    (∀ k, ∃ L c, state k = some (L, c) ∧ m ∉ L) →
    ∀ b : ℕ, ∃ k L c, b ≤ k ∧ state k = some (L, c) ∧ (concat c m).Prime

lemma state_succ_of_candidate {k c : ℕ} {L : List ℕ}
    (hs : state k = some (L, c))
    (h : ∃ x : ℕ, 0 < x ∧ x ∉ L ∧ (concat c x).Prime) :
    state (k + 1) = some (L ++ [Nat.find h], concat c (Nat.find h)) := by
  classical
  simp [state, hs, h]

lemma extension_candidate (extend : H1) (L : List ℕ) (c : ℕ) :
    ∃ x : ℕ, 0 < x ∧ x ∉ L ∧ (concat c x).Prime := by
  obtain ⟨x, hx, hp⟩ := extend c L.sum
  exact ⟨x, Nat.zero_lt_of_lt hx, fun hmem => (not_le_of_gt hx) (List.le_sum_of_mem hmem), hp⟩

lemma states_exist (extend : H1) (k : ℕ) : ∃ L c, state k = some (L, c) := by
  induction k with
  | zero => exact ⟨[2], 2, rfl⟩
  | succ k ih =>
    obtain ⟨L, c, hs⟩ := ih
    exact ⟨_, _, state_succ_of_candidate hs (extension_candidate extend L c)⟩

lemma state_members_persist (extend : H1) {i j : ℕ} (hij : i ≤ j)
    {L M : List ℕ} {c d : ℕ} (hi : state i = some (L, c))
    (hj : state j = some (M, d)) : L ⊆ M := by
  induction hij generalizing M d with
  | refl =>
    rw [hi] at hj
    cases hj
    exact List.Subset.refl _
  | @step j hij ih =>
    obtain ⟨N, e, hs⟩ := states_exist extend j
    rw [state_succ_of_candidate hs (extension_candidate extend N e)] at hj
    cases hj
    intro x hx
    exact List.mem_append_left _ (ih hs hx)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a110772.main := by
  classical
  intro extend opportunities m hm h5
  by_contra absent
  have hnot {k : ℕ} {L : List ℕ} {c : ℕ} (hs : state k = some (L, c)) : m ∉ L :=
    fun hmem => absent ⟨k, L, c, hs, hmem⟩
  have avoids (k : ℕ) : ∃ L c, state k = some (L, c) ∧ m ∉ L := by
    obtain ⟨L, c, hs⟩ := states_exist extend k
    exact ⟨L, c, hs, hnot hs⟩
  let small (L : List ℕ) := L.toFinset.filter (· < m)
  have small_mono {L M : List ℕ} (hLM : L ⊆ M) : small L ⊆ small M := by
    intro x hx
    simp only [small, Finset.mem_filter, List.mem_toFinset] at hx ⊢
    exact ⟨hLM hx.1, hx.2⟩
  have counts (n : ℕ) : ∃ k L c, state k = some (L, c) ∧ n ≤ (small L).card := by
    induction n with
    | zero => exact ⟨0, [2], 2, rfl, Nat.zero_le _⟩
    | succ n ih =>
      obtain ⟨i, L, c, hi, hn⟩ := ih
      obtain ⟨k, M, d, hik, hk, hp⟩ := opportunities m hm h5 avoids i
      have hcandidate : 0 < m ∧ m ∉ M ∧ (concat d m).Prime :=
        ⟨hm.pos, hnot hk, hp⟩
      have hex : ∃ x : ℕ, 0 < x ∧ x ∉ M ∧ (concat d x).Prime := ⟨m, hcandidate⟩
      let x := Nat.find hex
      have next : state (k + 1) = some (M ++ [x], concat d x) :=
        state_succ_of_candidate hk hex
      have hxm : x ≤ m := Nat.find_min' hex hcandidate
      have hxne : x ≠ m := by
        intro heq
        apply hnot next
        simp [heq]
      have hxlt : x < m := lt_of_le_of_ne hxm hxne
      have fresh : x ∉ M := (Nat.find_spec hex).2.1
      have grows : small M ⊂ small (M ++ [x]) := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨small_mono (fun _ h => List.mem_append_left _ h), ?_⟩
        intro heq
        have hnew : x ∈ small (M ++ [x]) := by simp [small, hxlt]
        rw [← heq] at hnew
        exact fresh (by simpa [small, hxlt] using hnew)
      have hbefore := Finset.card_le_card (small_mono (state_members_persist extend hik hi hk))
      exact ⟨k + 1, M ++ [x], concat d x, next,
        Nat.succ_le_of_lt (lt_of_le_of_lt (hn.trans hbefore) (Finset.card_lt_card grows))⟩
  obtain ⟨k, L, c, hs, htoo⟩ := counts (m + 1)
  have hbound : small L ⊆ Finset.range m := by
    intro x hx
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
  have hcard := Finset.card_le_card hbound
  rw [Finset.card_range] at hcard
  omega

end OMA.R_oeis_a110772_R1
