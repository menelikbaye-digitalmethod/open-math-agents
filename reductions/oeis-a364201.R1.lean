import OMAStatements.S_oeis_a364201

/-!
The binary construction establishing that a fresh candidate always exists
is in the companion for H1. From this one gets a positive injective greedy
sequence. H2 is a recurrence condition on the binary word at a forever-missing
integer. Such an integer could be admissible only finitely many times because
each admissible time forces a distinct chosen term no greater than it.

Source: https://oeis.org/A364201. Thanks to Sudharsan Rajendiran for the
statement and its checked binary conventions.
-/

namespace A364201GreedyWellDefined

open OMA.S_oeis_a364201

private def Candidates (L : List ℕ) : Set ℕ :=
  {m | 0 < m ∧ m ∉ L ∧ List.IsInfix (bin (L.sum + m)) ((L ++ [m]).flatMap bin)}

variable (available : ∀ L : List ℕ, (∀ t ∈ L, 0 < t) → (Candidates L).Nonempty)

include available in
theorem greedy_candidate {L : List ℕ} (hL : ∀ t ∈ L, 0 < t) :
    next L ∈ Candidates L :=
  Nat.sInf_mem (available L hL)

include available in
theorem positive_terms (k : ℕ) : ∀ t ∈ terms k, 0 < t := by
  induction k with
  | zero => simp [terms]
  | succ k ih =>
    intro t ht
    simp only [terms, List.mem_append, List.mem_singleton] at ht
    rcases ht with h|rfl
    · exact ih _ h
    · exact (greedy_candidate available ih).1

include available in
theorem nodup_terms (k : ℕ) : (terms k).Nodup := by
  induction k with
  | zero => simp [terms]
  | succ k ih =>
    have hf := (greedy_candidate available (positive_terms available k)).2.1
    rw [terms, List.nodup_append_comm]
    simpa [hf] using ih

theorem length_terms (k : ℕ) : (terms k).length = k := by
  induction k with
  | zero => simp [terms]
  | succ k ih => simp [terms,ih]

theorem terms_prefix {i j : ℕ} (h : i ≤ j) : List.IsPrefix (terms i) (terms j) := by
  induction j, h using Nat.le_induction with
  | base => exact ⟨[], by simp⟩
  | succ j hj ih => exact ih.trans ⟨[next (terms j)],rfl⟩

theorem a_succ (k : ℕ) : a (k + 1) = next (terms k) := by
  rw [a, terms, Nat.add_sub_cancel, List.getD_append_right _ _ _ _ (by simp [length_terms])]
  simp [length_terms]

theorem a_mem_terms {i n : ℕ} (hi : 0 < i) (hin : i ≤ n) : a i ∈ terms n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  exact (terms_prefix hin).subset (by simp [a_succ,terms])

theorem occurs_of_mem_terms {m k : ℕ} (hm : m ∈ terms k) : ∃ i : ℕ, 0 < i ∧ a i = m := by
  induction k with
  | zero => simp [terms] at hm
  | succ k ih =>
    simp only [terms,List.mem_append,List.mem_singleton] at hm
    rcases hm with hm|rfl
    · exact ih hm
    · exact ⟨k + 1,by omega,a_succ k⟩

include available in
theorem injective_positive : Set.InjOn a {k : ℕ | 1 ≤ k} := by
  intro i hi j hj he
  change 1 ≤ i at hi
  change 1 ≤ j at hj
  have k_lt {i j : ℕ} (hi : 0 < i) (hlt : i < j) : a i ≠ a j := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    intro h
    have hm := a_mem_terms hi (show i ≤ k by omega)
    rw [h,a_succ] at hm
    exact (greedy_candidate available (positive_terms available k)).2.1 hm
  exact le_antisymm (le_of_not_gt (fun h => k_lt (by omega) h he.symm))
    (le_of_not_gt (fun h => k_lt (by omega) h he))

include available in
theorem bijective_of_recurrent_candidates
    (h : ∀ m : ℕ, 0 < m → (∀ k : ℕ, m ∉ terms k) →
      {k | List.IsInfix (bin ((terms k).sum + m)) ((terms k ++ [m]).flatMap bin)}.Infinite) :
    Set.BijOn a {k : ℕ | 1 ≤ k} {m : ℕ | 1 ≤ m} := by
  refine ⟨?_,injective_positive available,?_⟩
  · intro i hi
    exact positive_terms available i _ (a_mem_terms hi (le_refl i))
  · intro m hm
    by_contra hn
    have hn' : ∀ k : ℕ, m ∉ terms k := by
      intro k hk
      obtain ⟨i,hi,he⟩ := occurs_of_mem_terms hk
      exact hn ⟨i,hi,he⟩
    let S : Set ℕ := {k | List.IsInfix (bin ((terms k).sum + m)) ((terms k ++ [m]).flatMap bin)}
    have hmap : Set.MapsTo (fun k => a (k + 1)) S (Set.Iic m) := by
      intro k hk
      change a (k + 1) ≤ m
      rw [a_succ]
      apply Nat.sInf_le (s := Candidates (terms k))
      exact ⟨hm,hn' k,hk⟩
    have hinj : Set.InjOn (fun k => a (k + 1)) S := by
      intro i hi j hj he
      have he' : i + 1 = j + 1 := injective_positive available (by simp) (by simp) he
      omega
    exact (h m hm hn') (Set.Finite.of_injOn hmap hinj (Set.finite_Iic m))

end A364201GreedyWellDefined

namespace OMA.R_oeis_a364201_R1

open OMA.S_oeis_a364201

/-- Every positive prefix admits a fresh next term. -/
def H1 : Prop := ∀ L : List ℕ, (∀ t ∈ L, 0 < t) → ∃ m : ℕ,
  0 < m ∧ m ∉ L ∧ List.IsInfix (bin (L.sum + m)) ((L ++ [m]).flatMap bin)

/-- A permanently missing integer passes the binary test at infinitely many stages. -/
def H2 : Prop := ∀ m : ℕ, 0 < m → (∀ k : ℕ, m ∉ terms k) →
  {k | List.IsInfix (bin ((terms k).sum + m)) ((terms k ++ [m]).flatMap bin)}.Infinite

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a364201.main := by
  intro h₁ h₂
  exact A364201GreedyWellDefined.bijective_of_recurrent_candidates h₁ h₂

end OMA.R_oeis_a364201_R1
