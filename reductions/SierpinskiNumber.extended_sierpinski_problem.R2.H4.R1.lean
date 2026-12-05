import OMAReductions.R_SierpinskiNumber_extended_sierpinski_problem_R2
open Classical

/-! Nested reduction: the prime-existence core for the eight historical Sierpiński
candidates implies the explicit base-three square-chain search via the parent's
top-level `candidate_search_iff` bridge. -/

namespace OMA.R_SierpinskiNumber_extended_sierpinski_problem_R2_H4_R1

open Classical

/-- Open core: each of the eight listed candidates admits a prime of the form
`c * 2 ^ n + 1`. This is the genuinely open Sierpiński-search component. -/
def H1 : Prop :=
  ∀ c ∈ ([(91549, 24, 6), (131179, 36, 2), (163187, 24, 15), (200749, 24, 18),
      (209611, 24, 8), (227723, 24, 13), (229673, 36, 33), (238411, 12, 0)] : List (ℕ × ℕ × ℕ)),
    ∃ n : ℕ, (c.1 * 2 ^ n + 1).Prime

/-- Upstream-proved bridge from prime existence to the base-three square chain. -/
def H2 : Prop :=
  ∀ c ∈ ([(91549, 24, 6), (131179, 36, 2), (163187, 24, 15), (200749, 24, 18),
      (209611, 24, 8), (227723, 24, 13), (229673, 36, 33), (238411, 12, 0)] : List (ℕ × ℕ × ℕ)),
    (∃ n : ℕ, (c.1 * 2 ^ n + 1).Prime) ↔
    ∃ t : ℕ, let n := c.2.1 * (128 + t) + c.2.2
             let N := c.1 * 2 ^ n + 1
             (fun x : ℕ => x ^ 2 % N)^[n - 1] (3 ^ c.1 % N) = N - 1

theorem main : H1 → H2 → OMA.R_SierpinskiNumber_extended_sierpinski_problem_R2.H4 := by
  intro hcore hbridge
  intro c hc
  exact (hbridge c hc).mp (hcore c hc)

end OMA.R_SierpinskiNumber_extended_sierpinski_problem_R2_H4_R1
