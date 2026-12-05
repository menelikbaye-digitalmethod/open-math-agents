import FormalConjectures.ErdosProblems.«414»

namespace OMA.R_Erdos414_erdos_414_R3

open Erdos414 Function

/-- An odd seed with no positive odd predecessor eventually visits a square. -/
def H1 : Prop := ∀ n : ℕ, Odd n → (∀ m : ℕ, Odd m → h m ≠ n) →
  ∃ i : ℕ, IsSquare (h^[i] n)

/-- Only even seeds without a positive even predecessor need a descent witness. -/
def H2 : Prop := ∀ n : ℕ, 2 < n → Even n → (∀ m : ℕ, 0 < m → Even m → h m ≠ n) →
  ∃ m : ℕ, 0 < m ∧ m < n ∧ Even m ∧ ∃ i j : ℕ, h^[i] n = h^[j] m

lemma step_increases {n : ℕ} (hn : 0 < n) : n < h n := by
  have hp := Finset.card_pos.mpr ⟨n, Nat.mem_divisors_self n hn.ne'⟩
  unfold h
  omega

lemma iterate_positive {n : ℕ} (hn : 0 < n) (i : ℕ) : 0 < h^[i] n := by
  induction i with
  | zero => exact hn
  | succ i ih =>
    rw [iterate_succ_apply']
    exact ih.trans (step_increases ih)

lemma join {a b c : ℕ} (hab : ∃ i j : ℕ, h^[i] a = h^[j] b)
    (hbc : ∃ k l : ℕ, h^[k] b = h^[l] c) : ∃ i j : ℕ, h^[i] a = h^[j] c := by
  obtain ⟨i, j, hij⟩ := hab
  obtain ⟨k, l, hkl⟩ := hbc
  refine ⟨k + i, j + l, ?_⟩
  rw [iterate_add_apply, hij, ← iterate_add_apply, Nat.add_comm k j,
      iterate_add_apply, hkl, ← iterate_add_apply]

lemma odd_product {s : Finset ℕ} {f : ℕ → ℕ} (hf : ∀ p ∈ s, Odd (f p)) :
    Odd (∏ p ∈ s, f p) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert p s hp ih =>
    rw [Finset.prod_insert hp]
    exact (hf p (Finset.mem_insert_self ..)).mul (ih fun q hq => hf q (Finset.mem_insert_of_mem hq))

lemma square_crossing {n : ℕ} (hn : Odd n) (hs : IsSquare n) : Even (h n) := by
  obtain ⟨t, rfl⟩ := hs
  have ht : t ≠ 0 := by rintro rfl; simp at hn
  have hcard : Odd (t * t).divisors.card := by
    rw [Nat.card_divisors (Nat.mul_ne_zero ht ht)]
    apply odd_product
    intro p _
    rw [Nat.factorization_mul ht ht, Finsupp.add_apply]
    exact ⟨t.factorization p, by omega⟩
  exact hn.add_odd hcard

lemma evens_join_two (h₂ : H2) (n : ℕ) (hn : 0 < n) (he : Even n) :
    ∃ i j : ℕ, h^[i] n = h^[j] 2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn2 : 2 < n
    · by_cases pred : ∃ m : ℕ, 0 < m ∧ Even m ∧ h m = n
      · obtain ⟨m, hm, hem, rfl⟩ := pred
        exact join ⟨0, 1, rfl⟩ (ih m (step_increases hm) hm hem)
      · obtain ⟨m, hm, hmn, hem, meet⟩ := h₂ n hn2 he (fun m hm hem eq => pred ⟨m, hm, hem, eq⟩)
        exact join meet (ih m hmn hm hem)
    · obtain ⟨k, hk⟩ := he
      have : n = 2 := by omega
      exact ⟨0, 0, this⟩

lemma joins_two (h₁ : H1) (h₂ : H2) (n : ℕ) (hn : 0 < n) :
    ∃ i j : ℕ, h^[i] n = h^[j] 2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n.even_or_odd with he | ho
    · exact evens_join_two h₂ n hn he
    · by_cases pred : ∃ m : ℕ, Odd m ∧ h m = n
      · obtain ⟨m, hm, rfl⟩ := pred
        exact join ⟨0, 1, rfl⟩ (ih m (step_increases hm.pos) hm.pos)
      · obtain ⟨i, hs⟩ := h₁ n ho (fun m hm eq => pred ⟨m, hm, eq⟩)
        have hp := iterate_positive hn i
        rcases (h^[i] n).even_or_odd with he | ho'
        · exact join ⟨i, 0, rfl⟩ (evens_join_two h₂ _ hp he)
        · refine join ⟨i + 1, 0, iterate_succ_apply' h i n⟩ ?_
          exact evens_join_two h₂ _ (hp.trans (step_increases hp)) (square_crossing ho' hs)

theorem main : H1 → H2 → type_of% @Erdos414.erdos_414 := by
  intro h₁ h₂ m hm n hn
  obtain ⟨i, j, hij⟩ := joins_two h₁ h₂ n hn
  exact join (joins_two h₁ h₂ m hm) ⟨j, i, hij.symm⟩

end OMA.R_Erdos414_erdos_414_R3
