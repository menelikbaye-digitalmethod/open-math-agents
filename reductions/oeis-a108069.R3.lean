import OMAStatements.S_oeis_a108069

-- Reduction oeis-a108069.R3 of A108069: Number of ordered pairs (i,j) with i>=1, j>=1 and i!*j! = n.
-- Credit: @hafidh561
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- The file proves, by kernel computation, the whole finite part of the upper bound: for every
-- n < 21! we have a n <= 4.  Concretely, if n < (K+1)! then every pair with i! * j! = n has both
-- indices <= K (because i <= i! <= i! * j! = n < (K+1)! <= i! for i >= K+1), so a n equals the
-- number of pairs in the K x K grid with product n; for K = 20 that grid has 400 cells and the
-- largest multiplicity of a product among them is 4 (checked by `decide +kernel`).  What remains is
-- the tail n >= 21! (H1) together with the witness that 4 is actually attained (H2, at n = 720).

namespace OMA.R_oeis_a108069_R3

open OMA.S_oeis_a108069

private def grid (K : ℕ) : Finset (ℕ × ℕ) := Finset.Icc 1 K ×ˢ Finset.Icc 1 K

private def cnt (K n : ℕ) : ℕ :=
  ((grid K).filter (fun p => Nat.factorial p.1 * Nat.factorial p.2 = n)).card

private lemma le_of_mul_fact_lt {K a b n : ℕ} (hp : Nat.factorial a * Nat.factorial b = n)
    (hn : n < Nat.factorial (K + 1)) : a ≤ K := by
  by_contra h
  have h1 : K + 1 ≤ a := by omega
  have h2 : Nat.factorial (K + 1) ≤ Nat.factorial a := Nat.factorial_le h1
  have h3 : Nat.factorial a ≤ Nat.factorial a * Nat.factorial b :=
    Nat.le_mul_of_pos_right _ (Nat.factorial_pos b)
  omega

private lemma a_eq_cnt {K n : ℕ} (hn : n < Nat.factorial (K + 1)) : a n = cnt K n := by
  unfold a cnt
  congr 1
  ext p
  simp only [grid, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, hp⟩
    exact ⟨⟨⟨h1, le_of_mul_fact_lt hp hn⟩, h3,
      le_of_mul_fact_lt (by rw [Nat.mul_comm]; exact hp) hn⟩, hp⟩
  · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, hp⟩
    refine ⟨⟨⟨h1, ?_⟩, h3, ?_⟩, hp⟩
    · calc p.1 ≤ Nat.factorial p.1 := Nat.self_le_factorial p.1
        _ ≤ Nat.factorial p.1 * Nat.factorial p.2 :=
            Nat.le_mul_of_pos_right _ (Nat.factorial_pos p.2)
        _ = n := hp
    · calc p.2 ≤ Nat.factorial p.2 := Nat.self_le_factorial p.2
        _ ≤ Nat.factorial p.1 * Nat.factorial p.2 := by
            rw [Nat.mul_comm]
            exact Nat.le_mul_of_pos_right _ (Nat.factorial_pos p.1)
        _ = n := hp

private lemma cnt_le_four {K : ℕ}
    (h : ∀ p ∈ grid K,
      ((grid K).filter (fun q => Nat.factorial q.1 * Nat.factorial q.2
        = Nat.factorial p.1 * Nat.factorial p.2)).card ≤ 4) :
    ∀ n, cnt K n ≤ 4 := by
  intro n
  rcases Nat.eq_zero_or_pos (cnt K n) with h0 | hpos
  · rw [h0]
    exact Nat.zero_le 4
  · obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
    have hpn : Nat.factorial p.1 * Nat.factorial p.2 = n := (Finset.mem_filter.mp hp).2
    have hsub : p ∈ grid K := (Finset.mem_filter.mp hp).1
    have heq : (grid K).filter (fun q => Nat.factorial q.1 * Nat.factorial q.2
          = Nat.factorial p.1 * Nat.factorial p.2)
        = (grid K).filter (fun q => Nat.factorial q.1 * Nat.factorial q.2 = n) := by
      apply Finset.filter_congr
      intro q _
      rw [hpn]
    show ((grid K).filter (fun q => Nat.factorial q.1 * Nat.factorial q.2 = n)).card ≤ 4
    rw [← heq]
    exact h p hsub

private lemma grid_bound :
    ∀ p ∈ grid 20,
      ((grid 20).filter (fun q => Nat.factorial q.1 * Nat.factorial q.2
        = Nat.factorial p.1 * Nat.factorial p.2)).card ≤ 4 := by
  decide +kernel

private lemma finite_bound {n : ℕ} (hn : n < Nat.factorial 21) : a n ≤ 4 := by
  have h : a n = cnt 20 n := a_eq_cnt (K := 20) (by simpa using hn)
  rw [h]
  exact cnt_le_four grid_bound n

/-- Tail of the upper bound: every value a n with n >= 21! is at most 4. -/
def H1 : Prop := ∀ n : ℕ, Nat.factorial 21 ≤ n → a n ≤ 4

/-- The value 4 occurs in the sequence (it is attained at n = 720 = 3! * 5! = 6! * 1!). -/
def H2 : Prop := 4 ∈ Set.range a

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a108069.main := by
  intro h1 h2
  refine ⟨h2, ?_⟩
  rintro x ⟨n, rfl⟩
  by_cases hn : n < Nat.factorial 21
  · exact finite_bound hn
  · exact h1 n (by omega)

end OMA.R_oeis_a108069_R3
