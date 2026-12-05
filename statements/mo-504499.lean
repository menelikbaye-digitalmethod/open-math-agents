import Mathlib

/-!
# A case of a conjecture of Shalev: SL_n over F_p[[T]] (MathOverflow 504499)

Source: https://mathoverflow.net/questions/504499
Credit: Sudharsan Rajendiran

For a pro-`p` group `G` and a positive integer `m`, `H(G, m)` means: there is a bound, depending
only on `m` (for the fixed group `G`), on the derived length of every finite quotient of `G` that
admits a fixed-point-free automorphism of order `m`. Following Shalev, it is conjectured that
`H(G, m)` holds for all pro-`p` groups `G` and all `m`. The question asks whether this is known
for `G = ker(SL_n(F_p[[T]]) → SL_n(F_p))` with `n ≥ 2`, `p ≥ 3`, for every `m`. We state the
affirmative answer predicted by Shalev's conjecture.

Conventions: `F_p[[T]]` is `PowerSeries (ZMod p)`; the `k`-th congruence subgroup `cong p n k`
is the kernel of reduction `SL_n(F_p[[T]]) → SL_n(F_p[[T]] / (T^k))`, and `G = cong p n 1`
(note `F_p[[T]] / (T) ≅ F_p`). The finite (continuous) quotients of the profinite group `G` are
the quotients `G / N` by normal subgroups `N` containing some `cong p n k`. A fixed-point-free
automorphism fixes only the identity. Derived length at most `c` means the `c`-th term of the
derived series is trivial.
-/

namespace OMA.S_mo_504499

/-- `SL_n(F_p[[T]])`. -/
abbrev SLT (p n : ℕ) := Matrix.SpecialLinearGroup (Fin n) (PowerSeries (ZMod p))

/-- The `k`-th congruence subgroup: kernel of reduction modulo `T^k`. -/
noncomputable def cong (p n k : ℕ) : Subgroup (SLT p n) :=
  (Matrix.SpecialLinearGroup.map
    (Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries (ZMod p)) ^ k}))).ker

theorem main :
    ∀ p n : ℕ, p.Prime → 3 ≤ p → 2 ≤ n → ∀ m : ℕ, 1 ≤ m →
      ∃ c : ℕ, ∀ (k : ℕ) (N : Subgroup (cong p n 1)) [N.Normal],
        (cong p n k).subgroupOf (cong p n 1) ≤ N →
        ∀ φ : MulAut (cong p n 1 ⧸ N), orderOf φ = m → (∀ x, φ x = x → x = 1) →
          derivedSeries (cong p n 1 ⧸ N) c = ⊥ := by
  sorry

end OMA.S_mo_504499
