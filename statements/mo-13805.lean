import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
# What does the incidence algebra of the lattices in C tell us about modular forms?

Source: https://mathoverflow.net/questions/13805
Credit: @yhay81

The question asks about modular forms as differentials and about the role of the ordering of
lattices in `ℂ`. A comment says that Möbius inversion gives nontrivial relations between the
Hecke operators, and the answer states one without proof: because
`T_m T_n = ∑_{d ∣ (m,n)} T_{mn/d^2}`, Möbius inversion (apparently) gives
`T_{mn} = ∑_{d ∣ (m,n)} μ(d) T_{m/d} T_{n/d}`.

That implication is stated here for an arbitrary family `T_1, T_2, ...` in a commutative ring
satisfying the multiplication rule of the answer (the normalized Hecke relation, with the
weight factor `d^(k-1)` dropped as in the answer): if `T_m T_n = ∑_{d ∣ gcd(m,n)} T_{mn/d^2}`
for all `m, n ≥ 1`, then `T_{mn} = ∑_{d ∣ gcd(m,n)} μ(d) T_{m/d} T_{n/d}` for all `m, n ≥ 1`.

Not stated here: the two questions themselves (modular forms versus holomorphic differentials,
and the incidence algebra of lattices), and the Hecke operators on modular forms as such.
-/

namespace OMA.S_mo_13805

/-- The Hecke multiplication rule implies `T_{mn} = ∑_{d ∣ (m,n)} μ(d) T_{m/d} T_{n/d}`. -/
theorem main :
    ∀ (R : Type) [CommRing R] (T : ℕ → R),
      (∀ m n : ℕ, 0 < m → 0 < n →
        T m * T n = ∑ d ∈ (Nat.gcd m n).divisors, T (m * n / d ^ 2)) →
      ∀ m n : ℕ, 0 < m → 0 < n →
        T (m * n) = ∑ d ∈ (Nat.gcd m n).divisors,
          (ArithmeticFunction.moebius d : R) * (T (m / d) * T (n / d)) := by
  sorry

end OMA.S_mo_13805
