import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R3
import Mathlib.NumberTheory.Bertrand
import Mathlib.Data.ZMod.Basic

-- Reduction Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R3.H1.R2 of Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R3.H1
-- Credit: @Salofe

/-!
# Erdős 142, doubly exponential scales: from the integers to a cyclic group of prime order

The step asks, for every `k ≥ 4` and all large `m`, that a set `S ⊆ [1, N]` with
`N = 4^(2^m)` and `N < 2^m · |S| · (m+1)^2` contains a `k`-term progression with positive step.

Density theorems for progressions (Gowers, Green and Tao for `k = 4`, Leng, Sah and Sawhney for
`k ≥ 5`) are proved in a cyclic group `ℤ/pℤ`, not in an interval. This reduction separates the
classical transfer from the open density bound.

* `H1` (known, proved separately): a progression in `ℤ/pℤ` with nonzero step whose terms are
  residues of elements of `S ⊆ [1, N]`, with `p > 2N`, comes from a genuine progression of `S`
  in the integers. Consecutive differences of the lifted terms lie in `[-N, N]` and agree modulo
  `p > 2N`, so they agree exactly; a negative common difference is handled by reading the
  progression backwards.
* `H2` (open): the same counting threshold in `ℤ/pℤ` for every prime `p` with `2N < p ≤ 4N`.
  By Bertrand's postulate such a prime exists, and the residues of `S` are distinct there.

What is known and what is open: `H2` asks for density about `1/(4 log N (log log N)^2)` in
`ℤ/pℤ`; the integer statement and `H2` imply each other up to a constant factor in the density
(cut `ℤ/pℤ` into four intervals of length at most `N`). The best known bounds (Green and Tao for
`k = 4`: density `(log N)^(-c)` with small `c`; Leng, Sah and Sawhney for `k ≥ 5`) do not reach
this threshold, so `H2` is open exactly as the step is.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R3_H1_R2

open Filter

/-- Lifting: a nonzero-step progression of residues of `S ⊆ [1, N]` modulo `p > 2N` comes from
a positive-step progression of `S` in the integers. -/
def H1 : Prop :=
  ∀ (k N p : ℕ) (S : Finset ℕ), 2 ≤ k → 2 * N < p → S ⊆ Finset.Icc 1 N →
    (∃ a d : ZMod p, d ≠ 0 ∧ ∀ i < k, a + (i : ZMod p) * d ∈ S.image (fun x : ℕ ↦ (x : ZMod p))) →
    ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S

/-- The counting threshold of the step in `ℤ/pℤ` for primes `p` between `2N` and `4N`. -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∀ᶠ m : ℕ in atTop, ∀ p : ℕ, p.Prime →
    2 * 4^(2^m) < p → p ≤ 4 * 4^(2^m) → ∀ A : Finset (ZMod p),
    4^(2^m) < 2^m * A.card * (m+1)^2 →
    ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i < k, a + (i : ZMod p) * d ∈ A

theorem main : H1 → H2 →
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R3.H1 := by
  intro h1 h2 k hk
  filter_upwards [h2 k hk] with m hm
  intro S hS hcard
  obtain ⟨p, hp, hlt, hle⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (2 * 4^(2^m)) (by positivity)
  have hinj : Set.InjOn (fun x : ℕ ↦ (x : ZMod p)) (S : Set ℕ) := by
    intro x hx y hy hxy
    have hx' := Finset.mem_Icc.mp (hS hx)
    have hy' := Finset.mem_Icc.mp (hS hy)
    have h := (ZMod.natCast_eq_natCast_iff' x y p).mp hxy
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
  have hc : (S.image (fun x : ℕ ↦ (x : ZMod p))).card = S.card :=
    Finset.card_image_of_injOn hinj
  obtain ⟨a, d, hd, hA⟩ := hm p hp hlt (by omega) _ (by rw [hc]; exact hcard)
  exact h1 k (4^(2^m)) p S (by omega) hlt hS ⟨a, d, hd, hA⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R3_H1_R2
