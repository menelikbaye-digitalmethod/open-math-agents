import OMAStatements.S_oeis_a171749

-- Reduction oeis-a171749.R1 of A171749: Odd primes of the form (1+n)*(2+2*n)+n*(3+2*n) = 4*n^2+7*n+2.
-- Credit: @hafidh561
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A171749: infinite prime values of `4 X ^ 2 + 7 X + 2` from Bunyakovsky

`a171749Set` is the set of odd primes `p = 4 * n ^ 2 + 7 * n + 2` with `n : ℕ` (`n = 0` gives `2`,
which is even, and `n = 1` gives `13`). The OEIS entry notes (C. R. Greathouse IV) that the
sequence is infinite under the Bunyakovsky conjecture; this reduction proves the target from that
conjecture.

The polynomial `F = 4 X ^ 2 + 7 X + 2` has degree `2 > 0`, positive leading coefficient `4`, and
its values at `0` and `1` are `2` and `13`, which share no prime factor, so the Schinzel condition
holds: for every prime `p`, either `p ≠ 2` and `p ∤ F(0) = 2`, or `p = 2` and `p ∤ F(1) = 13`
(lemma `schinzel_quad`). The only remaining input of the Bunyakovsky condition is irreducibility
of `F`, which is `H2`; it is elementary (the discriminant `17` is not a square, so `F` has no
rational root) and the step file for `H2` proves it.

* `H1` is the Bunyakovsky conjecture, with the conditions of the formal-conjectures row
  `Bunyakovsky.bunyakovsky_conjecture` (`BunyakovskyCondition` and `SchinzelCondition`) written
  out: `1 ≤ f.degree`, `Irreducible f`, `0 < f.leadingCoeff`, and the Schinzel condition. It is
  open, and stronger than the target. The definitions of `BunyakovskyCondition` and
  `SchinzelCondition` cannot be imported here (only Mathlib imports may follow the statement
  import), so they are unfolded.
* `H2`: `4 X ^ 2 + 7 X + 2` is irreducible over `ℤ`.

`main` applies `H1` to `F`, obtains infinitely many `n` with `F(n)` prime, discards `n = 0` (the
value `2`), and maps the remaining `n` to the primes `F(n)`: `4 n ^ 2 + 7 n + 2` is strictly
increasing on `ℕ`, so the map is injective, and a prime value at `n ≥ 1` is at least `13`, hence
odd.
-/

namespace OMA.R_oeis_a171749_R1

open Polynomial

/-- The value of `4 X ^ 2 + 7 X + 2` at a natural number. -/
private lemma eval_quad (n : ℕ) :
    (C (4 : ℤ) * X ^ 2 + C 7 * X + C 2 : ℤ[X]).eval (n : ℤ) =
      ((4 * n ^ 2 + 7 * n + 2 : ℕ) : ℤ) := by
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]
  push_cast
  try ring

/-- `4 n ^ 2 + 7 n + 2` is strictly increasing on `ℕ`. -/
private lemma strictMono_poly : StrictMono (fun n : ℕ => 4 * n ^ 2 + 7 * n + 2) := by
  intro a b hab
  have hb : (a : ℤ) < (b : ℤ) := by exact_mod_cast hab
  have h1 : (0 : ℤ) < (b : ℤ) - (a : ℤ) := by linarith
  have h2 : (0 : ℤ) < 4 * ((a : ℤ) + (b : ℤ)) + 7 := by
    have h : (0 : ℤ) ≤ (a : ℤ) + (b : ℤ) := by
      have := Nat.zero_le (a + b)
      exact_mod_cast this
    linarith
  have key : (4 * (a : ℤ) ^ 2 + 7 * (a : ℤ) + 2 : ℤ) <
      4 * (b : ℤ) ^ 2 + 7 * (b : ℤ) + 2 := by
    nlinarith [mul_pos h1 h2]
  exact_mod_cast key

/-- A prime value at `n ≥ 1` is odd: the value is at least `13`. -/
private lemma odd_of_pos {n : ℕ} (hn : 1 ≤ n) (hp : (4 * n ^ 2 + 7 * n + 2).Prime) :
    Odd (4 * n ^ 2 + 7 * n + 2) := by
  rcases hp.eq_two_or_odd' with h | h
  · exfalso
    have h13 : 13 ≤ 4 * n ^ 2 + 7 * n + 2 := by
      calc 13 = 4 * 1 ^ 2 + 7 * 1 + 2 := by norm_num
        _ ≤ 4 * n ^ 2 + 7 * n + 2 := strictMono_poly.monotone hn
    omega
  · exact h

/-- The absolute value of the value at `n` is the natural value. -/
private lemma natAbs_quad (n : ℕ) :
    (4 * (n : ℤ) ^ 2 + 7 * (n : ℤ) + 2).natAbs = 4 * n ^ 2 + 7 * n + 2 := by
  have h : (4 * (n : ℤ) ^ 2 + 7 * (n : ℤ) + 2) = ((4 * n ^ 2 + 7 * n + 2 : ℕ) : ℤ) := by
    push_cast
    ring
  rw [h, Int.natAbs_natCast]

/-- The Schinzel condition for `4 X ^ 2 + 7 X + 2` (`BunyakovskyCondition`/`SchinzelCondition`
as in formal-conjectures, unfolded). -/
private lemma schinzel_quad :
    ∀ p : ℕ, p.Prime → ∃ n : ℕ,
      ¬(p : ℤ) ∣ (C (4 : ℤ) * X ^ 2 + C 7 * X + C 2 : ℤ[X]).eval (n : ℤ) := by
  intro p hp
  rcases hp.eq_two_or_odd' with hp2 | hpodd
  · refine ⟨1, ?_⟩
    rw [eval_quad]
    subst hp2
    norm_num
  · refine ⟨0, ?_⟩
    rw [eval_quad]
    intro hdvd
    have hdvd' : (p : ℤ) ∣ ((2 : ℕ) : ℤ) := by simpa using hdvd
    have h2 : p ∣ 2 := Int.natCast_dvd_natCast.mp hdvd'
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) h2
    have hge : 2 ≤ p := hp.two_le
    have hp2 : p = 2 := by omega
    subst hp2
    obtain ⟨k, hk⟩ := hpodd
    omega

/-- The Bunyakovsky conjecture, with `BunyakovskyCondition` and `SchinzelCondition` (as in the
formal-conjectures row `Bunyakovsky.bunyakovsky_conjecture`) unfolded. -/
def H1 : Prop :=
  ∀ f : ℤ[X], 1 ≤ f.degree → Irreducible f → 0 < f.leadingCoeff →
    (∀ p : ℕ, p.Prime → ∃ n : ℕ, ¬(p : ℤ) ∣ f.eval (n : ℤ)) →
    Infinite {n : ℕ | (f.eval (n : ℤ)).natAbs.Prime}

/-- `4 X ^ 2 + 7 X + 2` is irreducible over `ℤ` (no rational root: discriminant `17`). -/
def H2 : Prop := Irreducible (C (4 : ℤ) * X ^ 2 + C 7 * X + C 2 : ℤ[X])

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a171749.main := by
  intro hB hIrr
  unfold H1 at hB
  unfold H2 at hIrr
  have hdeg1 : (1 : WithBot ℕ) ≤ (C (4 : ℤ) * X ^ 2 + C 7 * X + C 2 : ℤ[X]).degree := by
    rw [Polynomial.degree_quadratic (by norm_num : (4 : ℤ) ≠ 0)]
    exact WithBot.coe_le_coe.mpr (by norm_num : (1 : ℕ) ≤ 2)
  have hlead : (0 : ℤ) < (C (4 : ℤ) * X ^ 2 + C 7 * X + C 2 : ℤ[X]).leadingCoeff := by
    rw [Polynomial.leadingCoeff_quadratic (by norm_num : (4 : ℤ) ≠ 0)]
    norm_num
  have hirr : Irreducible (C (4 : ℤ) * X ^ 2 + C 7 * X + C 2 : ℤ[X]) := hIrr
  have hinf : Set.Infinite {n : ℕ | ((C (4 : ℤ) * X ^ 2 + C 7 * X + C 2 : ℤ[X]).eval
      (n : ℤ)).natAbs.Prime} := Set.infinite_coe_iff.mp (hB _ hdeg1 hirr hlead schinzel_quad)
  have hinf' : Set.Infinite {n : ℕ | (4 * n ^ 2 + 7 * n + 2).Prime} := by
    refine Set.Infinite.mono ?_ hinf
    intro n hn
    have hn' : (((C (4 : ℤ) * X ^ 2 + C 7 * X + C 2 : ℤ[X]).eval (n : ℤ)).natAbs.Prime) := hn
    rw [eval_quad, Int.natAbs_natCast] at hn'
    exact hn'
  have hpos : Set.Infinite {n : ℕ | 1 ≤ n ∧ (4 * n ^ 2 + 7 * n + 2).Prime} := by
    have h := hinf'.sdiff (Set.finite_singleton (0 : ℕ))
    refine h.mono ?_
    intro n hn
    simp only [Set.mem_sdiff, Set.mem_setOf_eq, Set.mem_singleton_iff] at hn
    exact ⟨by omega, hn.1⟩
  show OMA.S_oeis_a171749.a171749Set.Infinite
  unfold OMA.S_oeis_a171749.a171749Set
  refine Set.infinite_of_injOn_mapsTo (f := fun n : ℕ => 4 * n ^ 2 + 7 * n + 2) ?_ ?_ hpos
  · intro a _ b _ hab
    exact strictMono_poly.injective hab
  · intro n hn
    simp only [Set.mem_ofPred_eq] at hn
    exact ⟨hn.2, odd_of_pos hn.1 hn.2, n, rfl⟩

end OMA.R_oeis_a171749_R1
