import OMAReductions.R_oeis_a373611_R1

/-! The original finite certificate is due to @julianibarz. Scan candidate
divisors in order. As soon as their running total is less than the next
integer minus one, that total plus one is a gap. -/

namespace NonagonalGap
open OMA.S_oeis_a373611 Finset

private def scan (p : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, total => total + 1
  | fuel + 1, d, total =>
    if total + 1 < d then total + 1
    else scan p fuel (d+1) (if d ∣ p then total+d else total)

private def gap (k : ℕ) :=
  let p := 325808 - polygonal k
  scan p 512 1 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem checked : ∀ k : Fin 306, let p := 325808 - polygonal k
    gap k ≤ p ∧ (∑ d ∈ (range (gap k + 1)).filter (· ∣ p), d) < gap k := by decide +kernel

theorem solution : OMA.R_oeis_a373611_R1.H2 := fun k hk => ⟨gap k, checked ⟨k, hk⟩⟩

end NonagonalGap

theorem OMA.solution : OMA.R_oeis_a373611_R1.H2 := NonagonalGap.solution
