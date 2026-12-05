import OMAStatements.S_oeis_a339602

open OMA.S_oeis_a339602

namespace OMA.R_oeis_a339602_R1

/-- Each fixed even value appears at only finitely many indices. -/
def H1 : Prop :=
  ∀ x : ℕ, Even x → ∃ N, ∀ n ≥ N, term n ≠ x

/-- Every odd value occurs arbitrarily often in finite prefixes. -/
def H2 : Prop :=
  ∀ p : ℕ, Odd p → ∀ count : ℕ, ∃ m, count < prefixCount m p

private theorem prefixCount_mono (x : ℕ) : Monotone (fun m => prefixCount m x) := by
  intro a b hab
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
  exact ⟨hi.1.trans_le hab, hi.2⟩

private theorem prefixCount_stable {N x : ℕ} (h : ∀ n ≥ N, term n ≠ x) {m : ℕ}
    (hm : N ≤ m) : prefixCount m x = prefixCount N x := by
  unfold prefixCount
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  exact ⟨fun hi => ⟨lt_of_not_ge (fun hN => h i hN hi.2), hi.2⟩,
    fun hi => ⟨hi.1.trans_le hm, hi.2⟩⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a339602.main := by
  intro h1 h2 p hp
  have he : Even (p+1) := Nat.even_iff.mpr (by have := Nat.odd_iff.mp hp; omega)
  obtain ⟨N, hN⟩ := h1 (p+1) he
  obtain ⟨M, hM⟩ := h2 p hp (prefixCount N (p+1))
  refine ⟨max N M, fun m hm => ?_⟩
  rw [prefixCount_stable hN ((le_max_left N M).trans hm)]
  exact hM.trans_le (prefixCount_mono p ((le_max_right N M).trans hm))

end OMA.R_oeis_a339602_R1
