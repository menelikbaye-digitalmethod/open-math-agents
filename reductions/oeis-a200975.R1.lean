import OMAStatements.S_oeis_a200975

-- Reduction oeis-a200975.R1 of A200975: Numbers on the diagonals in Ulam's spiral.
-- Credit: @hafidh561

/-!
# A200975: finite part of Selcoe's second conjecture

Selcoe's second conjecture (Conjecture 2 of the OEIS entry) says: for every `m ≥ 1` and every
`j` in `[(2m-1)^2+1, (2m+1)^2]` there is a prime `p` with `j - 2m - 1 ≤ p ≤ j`.

We verify the conjecture for `1 ≤ m ≤ 10` inside Lean (`decide +kernel` over the finite
product of the two integer intervals), and leave as `H2` the same statement for `m > 10`.
`H1` is Selcoe's first conjecture (a prime between consecutive diagonal numbers), which is
not attacked here.

`main` assembles the exact target from `H1` and `H2` plus the finite table.
-/

namespace OMA.R_oeis_a200975_R1

open OMA.S_oeis_a200975

/-- Selcoe's Conjecture 1: there is a prime in `[a n, a (n+1)]` for every `n ≥ 1`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ p : ℕ, p.Prime ∧ a n ≤ p ∧ p ≤ a (n + 1)

/-- Selcoe's Conjecture 2 beyond `m = 10`. -/
def H2 : Prop :=
  ∀ m : ℕ, 10 < m → ∀ j : ℕ, (2 * m - 1) ^ 2 + 1 ≤ j → j ≤ (2 * m + 1) ^ 2 →
    ∃ p : ℕ, p.Prime ∧ j - 2 * m - 1 ≤ p ∧ p ≤ j

/- The finitely many cases `1 ≤ m ≤ 10` of Conjecture 2, checked by computation. -/
set_option maxHeartbeats 4000000 in
private lemma table :
    ∀ m ∈ Finset.Icc 1 10, ∀ j ∈ Finset.Icc ((2 * m - 1) ^ 2 + 1) ((2 * m + 1) ^ 2),
      ∃ p ∈ Finset.Icc (j - 2 * m - 1) j, p.Prime := by
  intro m hm
  obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
  interval_cases m <;> decide +kernel

private lemma small (m j : ℕ) (hm1 : 1 ≤ m) (hm2 : m ≤ 10)
    (hj1 : (2 * m - 1) ^ 2 + 1 ≤ j) (hj2 : j ≤ (2 * m + 1) ^ 2) :
    ∃ p : ℕ, p.Prime ∧ j - 2 * m - 1 ≤ p ∧ p ≤ j := by
  have h := table m (Finset.mem_Icc.mpr ⟨hm1, hm2⟩) j (Finset.mem_Icc.mpr ⟨hj1, hj2⟩)
  obtain ⟨p, hp, hpp⟩ := h
  exact ⟨p, hpp, (Finset.mem_Icc.mp hp).1, (Finset.mem_Icc.mp hp).2⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a200975.main := by
  intro h1 h2
  refine ⟨h1, fun m hm j hj1 hj2 => ?_⟩
  by_cases hM : m ≤ 10
  · exact small m j hm hM hj1 hj2
  · exact h2 m (by omega) j hj1 hj2

end OMA.R_oeis_a200975_R1
