import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3

/-!
# Mod-3 Parity Lock and Lower-Bound Reduction for High-Jump Shift Chains (`R2.H2.R3.H2.R3.H2.R3`)

For any prime transition `q → r = ordCompl[2] (1 + q)` with `3 ≤ r` and `32 ∣ 1 + q`,
we have `95 ≤ q`, so `q` is a prime exceeding `5` (`q % 3 ≠ 0` and `q % 5 ≠ 0`).
Writing `1 + q = 2 ^ v * r` with `v = (1 + q).factorization 2`, if `r % 3 = 1` then `v`
cannot be even (otherwise `2 ^ v * r ≡ 1 [MOD 3]`, forcing `3 ∣ q`), so `Odd v` and `q % 3 = 1`.

We split `OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3.H2` into:
1. `H1`: local prime-transition invariants `95 ≤ q`, `q % 3 ≠ 0`, `q % 5 ≠ 0`, and
   `r % 3 = 1 → Odd ((1 + q).factorization 2) ∧ q % 3 = 1`.
2. `H2`: high-jump chain impossibility strengthened with these per-step modular invariants.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R3

/-- Local lower bound and mod-3/mod-5 parity lock for prime high-jump transitions. -/
def H1 : Prop :=
  ∀ q r : ℕ, q.Prime → 3 ≤ r → 32 ∣ 1 + q → ordCompl[2] (1 + q) = r →
    95 ≤ q ∧ q % 3 ≠ 0 ∧ q % 5 ≠ 0 ∧
      (r % 3 = 1 → Odd ((1 + q).factorization 2) ∧ q % 3 = 1)

/-- Uniform high-jump chain length impossibility strengthened with local modular locks. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ L : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      ∀ f : ℕ → ℕ, (∀ i ≤ L, f i ∈ S) →
      (∀ i < L, 32 ∣ 1 + f i ∧ ordCompl[2] (1 + f i) = f (i + 1)) →
      (∀ i < L, 95 ≤ f i ∧ f i % 3 ≠ 0 ∧ f i % 5 ≠ 0 ∧
        (f (i + 1) % 3 = 1 → Odd ((1 + f i).factorization 2) ∧ f i % 3 = 1)) → False

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3.H2 := by
  intro h1 h2 c hc hpow
  obtain ⟨L, hL⟩ := h2 c hc hpow
  refine ⟨L, fun a S ha hS4 hSsub hpS hbal f hf hstep => ?_⟩
  refine hL a S ha hS4 hSsub hpS hbal f hf hstep (fun i hi => ?_)
  have hqi := (hpS (f i) (hf i (by omega))).1
  have hr3 := (Finset.mem_Icc.mp (hSsub (hf (i + 1) (by omega)))).1
  obtain ⟨h32, heq⟩ := hstep i hi
  exact h1 (f i) (f (i + 1)) hqi hr3 h32 heq

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R3
