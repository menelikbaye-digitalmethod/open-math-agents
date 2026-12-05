import Mathlib

/-!
# p-adic identities for chromatic-polynomial coefficients

Source: https://mathoverflow.net/questions/381756
Credit: @jaredwilder

READING CHOICES:
- The source asks for a p-adic identity for chromatic-polynomial coefficients,
  rather than specifying a single proposed p-adic inequality.
- A forest on c+n vertices, with c components and n edges, has chromatic
  polynomial X^c (X-1)^n. We study this entire class of graphs at once,
  with arbitrary number of edges and components, rather than a single tree.
- The integer coefficient in degree c+n-k has absolute value C(n,k).
- For every prime p, the p-adic valuation of this coefficient is the count
  of carries in the addition k+(n-k) in base p, via Kummer's theorem.
- A finite bound b above floor(log_p(n)) is used to index the carry count.
- The identity covers every coefficient, every prime and every forest.
-/
namespace OMA.S_mo_381756

noncomputable def forestChromatic (c n : ℕ) : Polynomial ℤ :=
  Polynomial.X ^ c * (Polynomial.X - 1) ^ n

theorem main :
    ∀ (p n c k b : ℕ), p.Prime → k ≤ n → Nat.log p n < b →
      padicValNat p
        (Int.natAbs ((forestChromatic c n).coeff (c + (n - k)))) =
      ((Finset.Ico 1 b).filter (fun i => p ^ i ≤ k % p ^ i + (n - k) % p ^ i)).card := by
  sorry

end OMA.S_mo_381756
