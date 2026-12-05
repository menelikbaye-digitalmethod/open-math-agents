import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2
import Mathlib

/-!
# Interior digit tests indexed by the last digit (`Erdos396.R2.H2.R1.H2.R2.H3.R2.H2.R2`)

The step asks for a positive fraction of the smooth windows passing the interior digit tests:
with `n = M (t + 1) - 1`, every prime `B < p < 2 ^ (m - m / C)` dividing a factor `n - i`
(`i ≤ k`) has a base-`p` digit `(n / p ^ r) % p` of size at least `p / 2`.

When `i < p` and `i ≤ n`, the divisibility `p ∣ n - i` forces the last base-`p` digit of `n` to
be `i`: `n % p = i`. This is `H1` (here `i ≤ k < B < p` and `n ≥ M - 1 > k ≥ i`).

`H2` is the step with the hypothesis `p ∣ n - i` of the interior digit test replaced by
`n % p = i`. The smoothness predicate and the comparison with all smooth sets are unchanged.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H2_R2

open Finset Filter

/-- If `p ∣ n - i` with `i < p` and `i ≤ n`, then the last base-`p` digit of `n` is `i`. -/
def H1 : Prop :=
  ∀ n p i : ℕ, i < p → i ≤ n → p ∣ n - i → n % p = i

/-- The interior digit tests stated through the residue of `n` modulo `p`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ L B₀ : ℕ, 0 < L ∧ ∀ B ≥ B₀, 2 ≤ B → k < B →
    ∀ M : ℕ, k+1 < M → (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∀ C : ℕ, 2 ≤ C → ∃ H : ℕ, ∀ m ≥ H,
      let smooth (t : ℕ) := ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
        p ∣ M*(t+1)-1-i → p^2 ≤ 2*(M*(t+1)-1)
      ∃ I : Finset ℕ, I ⊆ range (4^m) ∧ (∀ t ∈ I, smooth t) ∧
        (∀ t ∈ I, ∀ p : ℕ, p.Prime → B < p → p < 2^(m-m/C) → ∀ i ≤ k,
          (M*(t+1)-1) % p = i → ∃ r : ℕ, p ≤ 2*(((M*(t+1)-1)/p^r)%p)) ∧
        ∀ A : Finset ℕ, A ⊆ range (4^m) → (∀ t ∈ A, smooth t) → A.card ≤ L*I.card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2.H2 := by
  intro h1 h2 k
  obtain ⟨L, B₀, hL, h⟩ := h2 k
  refine ⟨L, B₀, hL, fun B hB hB2 hkB M hM hs C hC => ?_⟩
  obtain ⟨H, hH⟩ := h B hB hB2 hkB M hM hs C hC
  refine ⟨H, fun m hm => ?_⟩
  obtain ⟨I, hI, hIs, hId, hA⟩ := hH m hm
  refine ⟨I, hI, hIs, fun t ht p hp hBp hpm i hi hdvd => ?_, hA⟩
  have hMle : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
  exact hId t ht p hp hBp hpm i hi (h1 _ p i (by omega) (by omega) hdvd)

end OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H2_R2
