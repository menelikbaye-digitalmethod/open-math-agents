import OMAStatements.S_oeis_a288993

/-!
# A288993 split into the lower side of the band (proved) and the limit with the upper side (open)

In A288991 (pair map 00 -> 0010, 01 -> 001, 10 -> 000) every 1 is followed by two 0s, the first
1 is at position 3, and there are infinitely many 1s (a word of length L with this gap property
has at most (L+2)/3 ones, so at most a third of its pairs are 10, and the next iterate gains ones).
Hence `a(n) ≥ 3 n`, which gives `m - a(n)/n < 2` for every `m < 4.57` (H1, proved in the accompanying
step). H2, the open remainder, is Kimberling's conjecture that `a(n)/n` converges to some `m` in
`[4.56, 4.57)` together with the other side `-1 < m - a(n)/n`.
-/
namespace OMA.R_oeis_a288993_R1
open OMA.S_oeis_a288993

/-- Proved part: `m - a(n)/n < 2` for every `m < 4.57`. -/
def H1 : Prop := ∀ m : ℝ, m < 4.57 → ∀ n : ℕ, 1 ≤ n → m - (a n : ℝ) / n < 2

/-- Open part: the limit exists in `[4.56, 4.57)`, and `a(n)/n < m + 1` for all `n ≥ 1`. -/
def H2 : Prop := ∃ m : ℝ, 4.56 ≤ m ∧ m < 4.57 ∧
  Filter.Tendsto (fun n : ℕ => (a n : ℝ) / n) Filter.atTop (nhds m) ∧
  ∀ n : ℕ, 1 ≤ n → -1 < m - (a n : ℝ) / n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a288993.main := by
  rintro h1 ⟨m, hm1, hm2, ht, hb⟩
  exact ⟨m, hm1, hm2, ht, fun n hn => ⟨hb n hn, h1 m hm2 n hn⟩⟩

end OMA.R_oeis_a288993_R1

