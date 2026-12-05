import Mathlib

/-!
# Sums of blocks of the decimal period of a/b

Source: https://arxiv.org/abs/1905.02364, Theorem 2.1 (Yoshiyuki Kitaoka, "Conjectures on the
distribution of roots modulo a prime of a polynomial")

Let a < b be natural numbers with gcd(10a, b) = 1, so that a/b has a purely periodic decimal
expansion 0.c₁c₂c₃…, where c_j = ⌊10^j a / b⌋ mod 10, with minimal period e = the order of
10 mod b. Suppose e = l n with n > 1, and put L = gcd(10^l - 1, b), b = B L, and
s_i = 10^(l i) a mod b. Cutting the period into n blocks of length l and adding them gives
  c₁⋯c_l + c_{l+1}⋯c_{2l} + ⋯ + c_{(n-1)l+1}⋯c_{ln} = k (10^l - 1)/L,
where k = (s₀ + ⋯ + s_{n-1})/B is an integer. When a = 1 and n = 2, k satisfies
B k ≡ 2 (mod L) and 1 ≤ k ≤ L.
-/

namespace OMA.S_arxiv_1905_02364

theorem main : ∀ a b l n L B : ℕ, 0 < a → a < b → Nat.Coprime (10 * a) b → 0 < l → 1 < n →
    orderOf (10 : ZMod b) = l * n → L = Nat.gcd (10 ^ l - 1) b → b = B * L →
    B ∣ (∑ i ∈ Finset.range n, 10 ^ (l * i) * a % b) ∧
    (∑ i ∈ Finset.range n, ∑ t ∈ Finset.range l,
        (10 ^ (l * i + t + 1) * a / b % 10) * 10 ^ (l - 1 - t)) =
      ((∑ i ∈ Finset.range n, 10 ^ (l * i) * a % b) / B) * ((10 ^ l - 1) / L) ∧
    (a = 1 → n = 2 →
      B * ((∑ i ∈ Finset.range n, 10 ^ (l * i) * a % b) / B) ≡ 2 [MOD L] ∧
      1 ≤ (∑ i ∈ Finset.range n, 10 ^ (l * i) * a % b) / B ∧
      (∑ i ∈ Finset.range n, 10 ^ (l * i) * a % b) / B ≤ L) := by
  sorry

end OMA.S_arxiv_1905_02364
