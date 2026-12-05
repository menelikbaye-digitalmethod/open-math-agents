import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R1_H1_R1

-- Reduction Erdos396.erdos_396.R1.H2.R1.H2.R2.H2.R2.H1.R1.H1.R1.H1.R3 of step Erdos396.erdos_396.R1.H2.R1.H2.R2.H2.R2.H1.R1.H1.R1.H1
-- Credit: @muhuuh

/-!
# Removing the primes above N/4

The target asks for many eighteen-term windows below `N` in which the greatest prime factor
`p > 17` of every term `t` satisfies `p^2 ≤ 2t`.

* `H1` asks the same only for the primes `p` with `4p ≤ N` (and for every prime factor above 17,
  not just the greatest). It is weaker than the target (it follows from it by dropping the
  last nine windows), and it is word for word the statement of node
  `Erdos396.erdos_396.R1.H2.R1.H2.R2.H2.R2.H1.R2.H1.R1.H1`, so one proof closes both.
* `H2` is a Chebyshev-type count with no windows in it: the integers `t < N + 9` that have a
  prime factor `p > N/4` are `o(N)`. Such a `t` is `p`, `2p`, `3p` or `4p`, so there are at
  most `4 π(N+9)` of them.

`main` covers the windows that meet a prime above `N/4` by eighteen shifted copies of the set
in `H2`, and checks that every other `H1`-window passes the target test: its greatest prime
`p` has `4p ≤ N`, so `H1` gives `p^2 ≤ 2t`.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R1_H1_R1_H1_R3

open Finset

/-- Positive density of eighteen-term windows in which every prime `p > 17` with `4p ≤ N`
dividing a term `t` satisfies `p^2 ≤ 2t`. -/
def H1 : Prop := by
  classical
  exact ∃ C : ℕ, 2 ≤ C ∧ ∀ L : ℕ, ∃ N ≥ L,
    2 * N < C * ((range N).filter (fun m => 9 ≤ m ∧ m + 9 < N ∧
      ∀ t ∈ Icc (m - 8) (m + 9), ∀ p : ℕ, p.Prime → 17 < p →
        4 * p ≤ N → p ∣ t → p ^ 2 ≤ 2 * t)).card

/-- The integers below `N + 9` with a prime factor above `N/4` have density zero. -/
def H2 : Prop := by
  classical
  exact ∀ C : ℕ, 1 ≤ C → ∃ L₀ : ℕ, ∀ N ≥ L₀,
    C * ((range (N + 9)).filter (fun t => ∃ p : ℕ, p.Prime ∧ N < 4 * p ∧ p ∣ t)).card ≤ N

/-- Eighteen shifted copies of `T` have at most `18 * T.card` elements. -/
theorem shift_card (T : Finset ℕ) :
    ((range 18).biUnion (fun i => T.image (fun t => t + 8 - i))).card ≤ 18 * T.card := by
  calc _ ≤ ∑ i ∈ range 18, (T.image (fun t => t + 8 - i)).card := card_biUnion_le
    _ ≤ ∑ _i ∈ range 18, T.card := sum_le_sum (fun i _ => card_image_le)
    _ = 18 * T.card := by rw [sum_const, card_range, smul_eq_mul]

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R1_H1_R1.H1 := by
  classical
  rintro ⟨C, hC2, hC⟩ h2
  obtain ⟨L₀, hL₀⟩ := h2 (18 * C) (by omega)
  refine ⟨C, fun L => ?_⟩
  obtain ⟨N, hN, hg⟩ := hC (max L L₀)
  refine ⟨N, le_trans (le_max_left _ _) hN, ?_⟩
  let S := (range N).filter (fun m => 9 ≤ m ∧ m + 9 < N ∧
      ∀ t ∈ Icc (m - 8) (m + 9), ∀ p : ℕ, p.Prime → 17 < p →
        4 * p ≤ N → p ∣ t → p ^ 2 ≤ 2 * t)
  let T := (range (N + 9)).filter (fun t => ∃ p : ℕ, p.Prime ∧ N < 4 * p ∧ p ∣ t)
  let B := (range 18).biUnion (fun i => T.image (fun t => t + 8 - i))
  let G := (range N).filter (fun m => 9 ≤ m ∧
      ∀ t ∈ Icc (m-8) (m+9), ∀ p : ℕ, p.Prime → p ∣ t → 17 < p →
        (∀ q : ℕ, q.Prime → q ∣ t → q ≤ p) → p^2 ≤ 2*t)
  change 2 * N < C * S.card at hg
  change N < C * G.card
  have hT : C * (18 * T.card) ≤ N := by
    have := hL₀ N (le_trans (le_max_right _ _) hN)
    change 18 * C * T.card ≤ N at this
    calc C * (18 * T.card) = 18 * C * T.card := by ring
      _ ≤ N := this
  have hB : B.card ≤ 18 * T.card := shift_card T
  have sub : S ⊆ G ∪ B := by
    intro m hm
    obtain ⟨hmr, hm9, _, hS⟩ := mem_filter.mp hm
    by_cases hmB : m ∈ B
    · exact mem_union_right _ hmB
    apply mem_union_left
    refine mem_filter.mpr ⟨hmr, hm9, ?_⟩
    intro t ht p hp hpt h17 _
    have hti := mem_Icc.mp ht
    have hmN := mem_range.mp hmr
    -- a window meeting a prime above N/4 is a shift of one of its terms
    have h4 : 4 * p ≤ N := by
      by_contra hlt
      apply hmB
      rw [mem_biUnion]
      refine ⟨t + 8 - m, mem_range.mpr (by omega), ?_⟩
      rw [mem_image]
      exact ⟨t, mem_filter.mpr ⟨mem_range.mpr (by omega), p, hp, by omega, hpt⟩, by omega⟩
    exact hS t ht p hp h17 h4 hpt
  have hcard : S.card ≤ G.card + B.card := (card_le_card sub).trans (card_union_le _ _)
  have h1 : C * S.card ≤ C * G.card + C * B.card := by
    rw [← Nat.mul_add]; exact Nat.mul_le_mul_left C hcard
  have h2' : C * B.card ≤ N := le_trans (Nat.mul_le_mul_left C hB) hT
  omega

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R1_H1_R1_H1_R3
