import OMAStatements.S_oeis_a289273

-- Reduction oeis-a289273.R1 of A289273: Complement of A242410.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
The counting conjecture is equivalent to the pointwise bound `a n ≤ 2 n - 1` on A242410. If
`a n ≥ 2 n` for some `n`, then up to `x = a n - 1` there are only `n - 1` terms but at least `n`
non-terms.

* `H1` (provable): A242410 is strictly increasing. The new term is the `sInf` of a set of
  numbers above the last term. A prime larger than every earlier term lies in that set: every
  modulus `a d` with `2 ≤ d` is at least `2` and at most the last term.
* `H2` (open): `a n ≤ 2 n - 1` for every `n ≥ 1`. Numerically `a n / n` is about `1.73` near
  `n = 3·10^5`.

`main` does the counting. Let `K` be the last index with `a K ≤ x`. Then `a 1, …, a K` are `K`
distinct terms in `[1, x]`, and `x < a (K + 1) ≤ 2 K + 1`, so the `x` numbers in `[1, x]`
contain at most `x - K ≤ K` non-terms.
-/

namespace OMA.R_oeis_a289273_R1

open OMA.S_oeis_a289273

/-- A242410 is strictly increasing. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → a n < a (n + 1)

/-- A242410 grows at most like `2 n`. -/
def H2 : Prop := ∀ n : ℕ, 1 ≤ n → a n ≤ 2 * n - 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a289273.main := by
  intro h1 h2 x
  classical
  have ha1 : a 1 = 1 := by simp [a, seqList]
  have hmono : ∀ i j : ℕ, 1 ≤ i → i < j → a i < a j := by
    intro i j hi hij
    induction j, hij using Nat.le_induction with
    | base => exact h1 i hi
    | succ j hj ih => exact ih.trans (h1 j (by omega))
  have hge : ∀ n : ℕ, 1 ≤ n → n ≤ a n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => omega
    | succ n hn ih => have := h1 n hn; omega
  rw [show {k : ℕ | k ∈ Set.Icc 1 x ∧ ¬ ∃ n : ℕ, 1 ≤ n ∧ a n = k} =
      ↑((Finset.Icc 1 x).filter (fun k => ¬ ∃ n : ℕ, 1 ≤ n ∧ a n = k)) by ext k; simp,
    show {k : ℕ | k ∈ Set.Icc 1 x ∧ ∃ n : ℕ, 1 ≤ n ∧ a n = k} =
      ↑((Finset.Icc 1 x).filter (fun k => ∃ n : ℕ, 1 ≤ n ∧ a n = k)) by ext k; simp,
    Set.ncard_coe_finset, Set.ncard_coe_finset]
  have hsum := Finset.card_filter_add_card_filter_not
    (s := Finset.Icc 1 x) (fun k => ∃ n : ℕ, 1 ≤ n ∧ a n = k)
  rw [Nat.card_Icc] at hsum
  obtain ⟨K, hK⟩ : ∃ K, Nat.findGreatest (fun n => a n ≤ x) x = K := ⟨_, rfl⟩
  rw [Nat.findGreatest_eq_iff] at hK
  obtain ⟨hKx, hPK, hmax⟩ := hK
  have hle : ∀ n : ℕ, 1 ≤ n → n ≤ K → a n ≤ x := by
    intro n hn hnK
    have hK0 : K ≠ 0 := by omega
    rcases hnK.lt_or_eq with h | h
    · exact (hmono n K hn h).le.trans (hPK hK0)
    · subst h; exact hPK hK0
  have hgt : x < a (K + 1) := by
    by_cases hc : K + 1 ≤ x
    · exact lt_of_not_ge (hmax (by omega) hc)
    · have := hge (K + 1) (by omega); omega
  have h2K := h2 (K + 1) (by omega)
  have hsub : (Finset.Icc 1 K).image a ⊆
      (Finset.Icc 1 x).filter (fun k => ∃ n : ℕ, 1 ≤ n ∧ a n = k) := by
    intro k hk
    simp only [Finset.mem_image, Finset.mem_Icc] at hk
    obtain ⟨n, ⟨hn1, hnK⟩, rfl⟩ := hk
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hn1.trans (hge n hn1), hle n hn1 hnK⟩, n, hn1, rfl⟩
  have hinj : Set.InjOn a ↑(Finset.Icc 1 K) := by
    intro i hi j hj hij
    simp only [Finset.coe_Icc, Set.mem_Icc] at hi hj
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact (hmono i j hi.1 h).ne hij
    · exact (hmono j i hj.1 h).ne hij.symm
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj, Nat.card_Icc] at hcard
  omega

end OMA.R_oeis_a289273_R1
