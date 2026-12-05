import Mathlib

/-!
# Table of LCMs versus table of products

Source: https://mathoverflow.net/questions/214771

Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

Every LCM of a pair in {1,…,n} is a product of a pair in that range;
for n ≥ 2 the product n² is not such an LCM. Therefore the LCM table has
strictly fewer distinct values for n ≥ 2. No asymptotic ratio is claimed.
-/
namespace OMA.S_mo_214771

theorem main : ∀ n : ℕ,
    let pairs := (Finset.Icc 1 n).product (Finset.Icc 1 n)
    let lcms := pairs.image (fun ab => Nat.lcm ab.1 ab.2)
    let products := pairs.image (fun ab => ab.1 * ab.2)
    lcms.card ≤ products.card ∧ (2 ≤ n → lcms.card < products.card) := by
  sorry
end OMA.S_mo_214771