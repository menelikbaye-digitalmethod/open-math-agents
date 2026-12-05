import OMAStatements.S_arxiv_2201_09556

/-!
# Reduction of bounded prefix palindromic length to alphabets of size 2 and ≥ 3

For any finite alphabet `α` and infinite word `u : ℕ → α` with `BoundedPrefixPalLength u`:
* If `Fintype.card α ≤ 1`, then `α` is a subsingleton, so `u` is constant and `UltPeriodic u`.
* If the bound `C ≤ 1`, then every nonempty prefix `u[0..k]` is a single palindrome, forcing
  `u k = u 0` for all `k`, so `u` is constant and `UltPeriodic u`.

This reduces `OMA.S_arxiv_2201_09556.main` to `2 ≤ C` on binary alphabets (`Fintype.card α = 2`,
`H1`) and larger finite alphabets (`3 ≤ Fintype.card α`, `H2`).
-/

namespace OMA.R_arxiv_2201_09556_R1

open OMA.S_arxiv_2201_09556

private lemma ultPeriodic_of_card_le_one {α : Type} [Fintype α] (hcard : Fintype.card α ≤ 1)
    (u : ℕ → α) : UltPeriodic u := by
  have : Subsingleton α := Fintype.card_le_one_iff_subsingleton.mp hcard
  exact ⟨0, 1, Nat.zero_lt_one, fun n _ => Subsingleton.elim _ _⟩

private lemma ultPeriodic_of_bound_le_one {α : Type} (u : ℕ → α) {C : ℕ} (hC_le : C ≤ 1)
    (hC : ∀ n : ℕ, HasPalFactorization C (List.ofFn fun i : Fin n => u i)) :
    UltPeriodic u := by
  have hconst : ∀ k : ℕ, u k = u 0 := by
    intro k
    obtain ⟨L, hlen, hpal, hflat⟩ := hC (k + 1)
    have hL_ne : L ≠ [] := by
      intro hnil
      subst hnil
      have hlen0 : (List.ofFn fun i : Fin (k + 1) => u i).length = 0 := by
        rw [← hflat]
        simp
      rw [List.length_ofFn] at hlen0
      omega
    rcases List.exists_cons_of_ne_nil hL_ne with ⟨w, L', rfl⟩
    have hL' : L' = [] := by
      simp only [List.length_cons] at hlen
      exact List.eq_nil_of_length_eq_zero (by omega)
    subst hL'
    have hw : w = List.ofFn fun i : Fin (k + 1) => u i := by
      simpa using hflat
    have hrev : w.reverse = w := (hpal w (by simp)).2
    have hhead : w.head? = w.reverse.head? := by rw [hrev]
    rw [List.head?_reverse, List.head?_eq_getElem?, List.getLast?_eq_getElem?] at hhead
    have hlenw : w.length = k + 1 := by rw [hw, List.length_ofFn]
    rw [hlenw] at hhead
    simp only [Nat.add_sub_cancel] at hhead
    rw [hw, List.getElem?_ofFn, List.getElem?_ofFn] at hhead
    simp at hhead
    exact hhead.symm
  refine ⟨0, 1, Nat.zero_lt_one, fun n _ => ?_⟩
  rw [hconst (n + 1), hconst n]

/-- Bounded prefix palindromic length (`C ≥ 2`) implies ultimate periodicity for binary alphabets. -/
def H1 : Prop :=
  ∀ (α : Type) [Fintype α], Fintype.card α = 2 → ∀ (u : ℕ → α) (C : ℕ), 2 ≤ C →
    (∀ n : ℕ, HasPalFactorization C (List.ofFn fun i : Fin n => u i)) → UltPeriodic u

/-- Bounded prefix palindromic length (`C ≥ 2`) implies ultimate periodicity for alphabets of size ≥ 3. -/
def H2 : Prop :=
  ∀ (α : Type) [Fintype α], 3 ≤ Fintype.card α → ∀ (u : ℕ → α) (C : ℕ), 2 ≤ C →
    (∀ n : ℕ, HasPalFactorization C (List.ofFn fun i : Fin n => u i)) → UltPeriodic u

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2201_09556.main := by
  intro hH1 hH2 α _ u ⟨C, hC⟩
  by_cases hcard1 : Fintype.card α ≤ 1
  · exact ultPeriodic_of_card_le_one hcard1 u
  · by_cases hC1 : C ≤ 1
    · exact ultPeriodic_of_bound_le_one u hC1 hC
    · have hC2 : 2 ≤ C := by omega
      by_cases hcard2 : Fintype.card α = 2
      · exact hH1 α hcard2 u C hC2 hC
      · have hcard3 : 3 ≤ Fintype.card α := by omega
        exact hH2 α hcard3 u C hC2 hC

end OMA.R_arxiv_2201_09556_R1
