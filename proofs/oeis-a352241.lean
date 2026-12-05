import OMAStatements.S_oeis_a352241

/-!
# The proposed value at n = 52 exceeds the maximum for black-square queens

Source: https://oeis.org/A352241. First proof: @physbuzz (shortened once by @colorcatalyst).

The five formulas predict 41 nonattacking queens on the black squares of the
52 x 52 board. Integer weights on rows, columns and diagonals give an upper
bound, because a nonattacking placement uses each line at most once: every
black square is covered with total weight at least 10000 and the weights sum
to 409918, so at most 40 queens fit. The upper bound alone refutes the
prediction; no placement is needed. Rows and columns carry the same weights.
-/
namespace OMA.BlackQueens
open OMA.S_oeis_a352241 Finset

lemma line_cap {α β : Type} [Fintype β] [DecidableEq β] (s : Finset α) (f : α → β)
    (w : β → ℕ) (h : Set.InjOn f (s : Set α)) :
    ∑ p ∈ s, w (f p) ≤ ∑ i, w i := by
  rw [← sum_image h]
  exact sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)

theorem weighted_cap {n D : ℕ} (row col : Fin n → ℕ) (up down : Fin (2*n) → ℕ)
    (cover : ∀ p : Square n, (p.1.val+p.2.val)%2 = 0 →
      D ≤ row p.1 + col p.2 + up (sumLine p) + down (diffLine p))
    {s : Finset (Square n)} (hs : valid s) :
    s.card*D ≤ (∑ i, row i) + (∑ i, col i) + (∑ i, up i) + (∑ i, down i) := by
  obtain ⟨hb,hr,hc,hu,hd⟩ := hs
  have hl := sum_le_sum (s := s) (f := fun _ => D)
    (fun p hp => cover p (hb p hp))
  have h1 := line_cap s Prod.fst row hr
  have h2 := line_cap s Prod.snd col hc
  have h3 := line_cap s sumLine up hu
  have h4 := line_cap s diffLine down hd
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id,sum_add_distrib] at hl
  omega

private def row52 (i : Fin 52) : ℕ :=
  (#[3860, 3478, 3115, 2773, 2450, 2157, 1863, 1600, 1356, 1132, 927, 742, 577, 432, 306, 200, 114, 47, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 47, 114, 200, 306, 432, 577, 742, 927, 1132, 1356, 1600, 1863, 2157, 2450, 2773, 3115, 3478, 3860] : Array ℕ)[i.val]!

private def up52 (i : Fin (2*52)) : ℕ :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 567, 0, 1095, 0, 1583, 0, 2031, 0, 2440, 0, 2810, 0, 3140, 0, 3431, 0, 3692, 0, 3985, 0, 4278, 0, 4572, 0, 4887, 0, 5163, 0, 5400, 0, 5597, 0, 5755, 0, 5873, 0, 5952, 0, 5991, 0, 5991, 0, 5952, 0, 5873, 0, 5755, 0, 5597, 0, 5400, 0, 5163, 0, 4887, 0, 4572, 0, 4278, 0, 3985, 0, 3692, 0, 3431, 0, 3140, 0, 2810, 0, 2440, 0, 2031, 0, 1583, 0, 1095, 0, 567, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[i.val]!

private def down52 (i : Fin (2*52)) : ℕ :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 548, 0, 1055, 0, 1523, 0, 1952, 0, 2342, 0, 2691, 0, 3002, 0, 3273, 0, 3566, 0, 3860, 0, 4153, 0, 4446, 0, 4742, 0, 4998, 0, 5215, 0, 5392, 0, 5530, 0, 5629, 0, 5688, 0, 5708, 0, 5688, 0, 5629, 0, 5530, 0, 5392, 0, 5215, 0, 4998, 0, 4742, 0, 4446, 0, 4153, 0, 3860, 0, 3566, 0, 3273, 0, 3002, 0, 2691, 0, 2342, 0, 1952, 0, 1523, 0, 1055, 0, 548, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array ℕ)[i.val]!

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem cover52 : ∀ p : Square 52, (p.1.val+p.2.val)%2=0 →
    10000 ≤ row52 p.1 + row52 p.2 + up52 (sumLine p) + down52 (diffLine p) := by decide +kernel

set_option maxRecDepth 10000 in
private theorem cost52 : (∑ i, row52 i) + (∑ i, row52 i) +
    (∑ i, up52 i) + (∑ i, down52 i) = 409918 := by decide +kernel

set_option maxRecDepth 10000 in
theorem cap52 {s : Finset (Square 52)} (hs : valid s) : s.card ≤ 40 := by
  have h := weighted_cap row52 row52 up52 down52 cover52 hs
  have hh := h.trans_eq cost52
  clear h
  omega

end OMA.BlackQueens

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a352241.main) := by
  intro h
  obtain ⟨s, hs, hc⟩ := (h 52 (by decide)).1
  have hcap := OMA.BlackQueens.cap52 hs
  have hp : OMA.S_oeis_a352241.proposed 52 = 41 := by decide
  omega
