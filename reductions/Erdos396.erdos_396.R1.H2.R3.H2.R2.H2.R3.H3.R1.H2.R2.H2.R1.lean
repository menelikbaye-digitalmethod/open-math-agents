import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R3_H3_R1_H2_R2

-- Reduction Erdos396.erdos_396.R1.H2.R3.H2.R2.H2.R3.H3.R1.H2.R2.H2.R1 of step Erdos396.erdos_396.R1.H2.R3.H2.R2.H2.R3.H3.R1.H2.R2.H2
-- Credit: @idyllize

/-!
Small/medium versus large prime split. Choose `n` with `(2k)!^2 ∣ n + 1`.

`H1` (primes `p ≤ 2k`, elementary): with `e = 2 v_p((2k)!)`, `n ≡ -1 (mod p^e)`, so for `i ≤ k`
`v_p(n - i) = v_p(i + 1)` and the sum of the valuations is `v_p((k+1)!) ≤ v_p((2k)!) ≤ e`, while the
positions `j = 1, ..., e` are all carry positions (`n % p^j = p^j - 1`).

`H2` (primes `p > 2k`): some `n > k` with `(2k)!^2 ∣ n + 1` satisfying the large-prime carry bound.

`main` derives the first conjunct from `H1` (`p ≤ k ≤ 2k`), the second from `H1` by bounding a single
valuation by the whole sum, and the third from `H2`.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R3_H3_R1_H2_R2_H2_R1

open Finset

/-- Primes `p ≤ 2k` are handled by the divisibility `(2k)!^2 ∣ n + 1`. -/
def H1 : Prop :=
  ∀ p k n : ℕ, p.Prime → p ≤ 2 * k → k < n → (2 * k).factorial ^ 2 ∣ n + 1 →
    ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) ≤
      ((Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card

/-- Primes `p > 2k`, along `n` with `(2k)!^2 ∣ n + 1`. -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ n : ℕ, k < n ∧ (2 * k).factorial ^ 2 ∣ n + 1 ∧
    (∀ p : ℕ, p.Prime → 2 * k < p → ∀ i : ℕ, i ≤ k → p ∣ n - i →
      padicValNat p (n - i) ≤
        ((Finset.Ico 1 (2 * ((n - i) / p ^ padicValNat p (n - i)) + 1)).filter fun j =>
          p ^ j ≤ 2 * (((n - i) / p ^ padicValNat p (n - i)) % p ^ j)).card)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R3_H3_R1_H2_R2.H2 := by
  intro h1 h2 k hk
  obtain ⟨n, hkn, hdiv, hbig⟩ := h2 k hk
  refine ⟨n, hkn, fun p hp hpk => h1 p k n hp (by omega) hkn hdiv, ?_, hbig⟩
  intro p hp _ hp2 i hi _
  exact le_trans
    (Finset.single_le_sum (f := fun i => padicValNat p (n - i)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (by omega)))
    (h1 p k n hp hp2 hkn hdiv)

end OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R3_H3_R1_H2_R2_H2_R1
