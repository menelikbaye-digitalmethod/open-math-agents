import OMAStatements.S_oeis_a158361

/-!
# Reduction oeis-a158361.R1

A158361 asks whether there are infinitely many primes `p` with `p ^ 4 + 2 ^ 4` prime.
This is the pair `{X, X ^ 4 + C 16}` in Schinzel's Hypothesis H (Hypothesis H is not in Mathlib,
and the instance is open).  We reduce the target to:

* `H1`: Schinzel's Hypothesis H for finite families of integer polynomials, and
* `H2`: the local admissibility of the pair `(X, X ^ 4 + 16)`: no prime divides every value.

Everything else is proved here: `X ^ 4 + C 16` is irreducible over `ℤ` (it is the image of
`16 * cyclotomic 8` under the change of variable `X ↦ 2 * X`), has positive leading coefficient
and degree `4`, and its value at `n` is `n ^ 4 + 2 ^ 4`.
-/

namespace OMA.R_oeis_a158361_R1

open Polynomial

/-- Schinzel's Hypothesis H, for finite families of integer polynomials. -/
def H1 : Prop :=
  ∀ fs : Finset ℤ[X],
    (∀ f ∈ fs, 1 ≤ f.degree ∧ Irreducible f ∧ 0 < f.leadingCoeff) →
    (∀ q : ℕ, q.Prime → ∃ n : ℕ, ∀ f ∈ fs, ¬ (q : ℤ) ∣ f.eval (n : ℤ)) →
    {n : ℕ | ∀ f ∈ fs, (f.eval (n : ℤ)).natAbs.Prime}.Infinite

/-- Local admissibility of the pair `(X, X ^ 4 + 16)`: for every prime `q` there is an `n`
with `q` dividing neither `n` nor `n ^ 4 + 16`. -/
def H2 : Prop :=
  ∀ q : ℕ, q.Prime →
    ∃ n : ℕ, (¬ (q : ℤ) ∣ (n : ℤ)) ∧ (¬ (q : ℤ) ∣ (n : ℤ) ^ 4 + 16)

theorem quartic_irreducible : Irreducible ((X : ℤ[X]) ^ 4 + C 16) := by
  apply (Monic.irreducible_iff_irreducible_map_fraction_map (K := ℚ)
    (monic_X_pow_add_C (16 : ℤ) (by decide : (4 : ℕ) ≠ 0))).mpr
  have hmap : (C (16 : ℤ)).map (algebraMap ℤ ℚ) = C (16 : ℚ) := by
    rw [map_C]
    norm_num
  rw [Polynomial.map_add, Polynomial.map_pow, map_X, hmap]
  let _ : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
  let e := algEquivCMulXAddC (2 : ℚ) 0
  apply (MulEquiv.irreducible_iff e).mp
  have hcyclo : cyclotomic 8 ℚ = X ^ 4 + 1 := by
    simpa [Finset.sum_range_succ, add_comm] using
      (cyclotomic_prime_pow_eq_geom_sum (R := ℚ) (n := 2) Nat.prime_two)
  have he : e (X ^ 4 + C 16) = C (16 : ℚ) * cyclotomic 8 ℚ := by
    rw [hcyclo]
    simp only [e, algEquivCMulXAddC_apply, map_zero, add_zero, map_add, aeval_X_pow, aeval_C]
    change (C (2 : ℚ) * X) ^ 4 + C 16 = _
    have hc : (C (2 : ℚ)) ^ 4 = C 16 := by
      rw [← map_pow]
      norm_num
    rw [mul_pow, hc]
    ring
  rw [he, irreducible_isUnit_mul (isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by norm_num)))]
  exact cyclotomic.irreducible_rat (by decide)

theorem quartic_degree : ((X : ℤ[X]) ^ 4 + C 16).degree = 4 := by
  rw [degree_X_pow_add_C (by decide : 0 < (4 : ℕ))]
  norm_num

theorem quartic_leadingCoeff : 0 < ((X : ℤ[X]) ^ 4 + C 16).leadingCoeff := by
  rw [(monic_X_pow_add_C (16 : ℤ) (by decide : (4 : ℕ) ≠ 0)).leadingCoeff]
  norm_num

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a158361.main := by
  intro h1 h2
  let g : ℤ[X] := X ^ 4 + C 16
  let fs : Finset ℤ[X] := {X, g}
  have hg (n : ℕ) : g.eval (n : ℤ) = ((n ^ 4 + 2 ^ 4 : ℕ) : ℤ) := by
    simp [g]
  have hirred : ∀ f ∈ fs, 1 ≤ f.degree ∧ Irreducible f ∧ 0 < f.leadingCoeff := by
    intro f hf
    change f ∈ ({X, g} : Finset ℤ[X]) at hf
    rcases Finset.mem_insert.mp hf with rfl | hf
    · refine ⟨by simp, irreducible_X, by simp⟩
    · have hf' := Finset.mem_singleton.mp hf
      subst f
      exact ⟨by rw [quartic_degree]; norm_num, quartic_irreducible, quartic_leadingCoeff⟩
  have hadm : ∀ q : ℕ, q.Prime → ∃ n : ℕ, ∀ f ∈ fs, ¬ (q : ℤ) ∣ f.eval (n : ℤ) := by
    intro q hq
    obtain ⟨n, hn1, hn2⟩ := h2 q hq
    refine ⟨n, ?_⟩
    intro f hf hd
    change f ∈ ({X, g} : Finset ℤ[X]) at hf
    rcases Finset.mem_insert.mp hf with rfl | hf
    · rw [eval_X] at hd
      exact hn1 hd
    · rw [Finset.mem_singleton.mp hf, hg] at hd
      apply hn2
      push_cast at hd ⊢
      simpa using hd
  apply (h1 fs hirred hadm).mono
  intro n hn
  change ∀ f ∈ fs, (f.eval (n : ℤ)).natAbs.Prime at hn
  have hp := hn g (by simp [fs])
  rw [hg, Int.natAbs_natCast] at hp
  exact ⟨by simpa using hn X (by simp [fs]), hp⟩

end OMA.R_oeis_a158361_R1
