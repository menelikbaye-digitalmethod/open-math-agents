import OMAReductions.R_oeis_a051250_R1
import Mathlib

-- Credit: @RiverMint78

private lemma prime_isPrimePow {p : ℕ} (hp : Nat.Prime p) : IsPrimePow p :=
  hp.prime.isPrimePow

theorem OMA.solution : OMA.R_oeis_a051250_R1.H1 := by
  refine ⟨by norm_num, fun k hk1 hk2 hcop => ?_⟩
  interval_cases k <;>
    first
    | exact absurd hcop (by decide)
    | (apply prime_isPrimePow; norm_num; done)
    | (change IsPrimePow (7 ^ 2); exact (prime_isPrimePow (by norm_num : Nat.Prime 7)).pow (by decide : (2 : ℕ) ≠ 0))
