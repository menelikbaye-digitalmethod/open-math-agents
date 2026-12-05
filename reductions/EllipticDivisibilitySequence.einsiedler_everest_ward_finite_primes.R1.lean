import FormalConjectures.Wikipedia.EllipticDivisibilitySequence

/-! Primitive divisors rule out prime terms at all sufficiently large composite indices. -/

-- Credit: @samuelkahessay
namespace OMA.R_EllipticDivisibilitySequence_einsiedler_everest_ward_finite_primes_R1

open EllipticDivisibilitySequence Filter

/-- Silverman's primitive divisor theorem. -/
def H1 : Prop :=
  ∀ W : ℤ → ℤ, IsNonsingularEDS W → (∀ n : ℤ, n ≠ 0 → W n ≠ 0) →
    ∀ᶠ n in atTop, HasPrimitivePrimeDivisor W n

/-- The prime-index case of the Einsiedler–Everest–Ward conjecture. -/
def H2 : Prop :=
  ∀ W : ℤ → ℤ, IsNonsingularEDS W → (∀ n : ℤ, n ≠ 0 → W n ≠ 0) →
    {p : ℕ | p.Prime ∧ (W p).natAbs.Prime}.Finite

/-- A composite index at least B² has a proper divisor at least B. -/
lemma exists_large_divisor {B n : ℕ} (hB : 2 ≤ B) (hsize : B ^ 2 ≤ n)
    (hcomp : ¬ n.Prime) : ∃ d : ℕ, B ≤ d ∧ d < n ∧ d ∣ n := by
  have hn : 4 ≤ n := (show 2 * 2 ≤ n from
    (Nat.mul_le_mul hB hB).trans (by simpa [pow_two] using hsize))
  let d := n / n.minFac
  have hprod : d * n.minFac = n := Nat.div_mul_cancel (Nat.minFac_dvd n)
  have hfac : n.minFac ≤ d := Nat.minFac_le_div (by omega) hcomp
  have htwo : 2 ≤ n.minFac := (Nat.minFac_prime (by omega : n ≠ 1)).two_le
  refine ⟨d, ?_, Nat.div_lt_self (by omega) (by omega), ⟨n.minFac, hprod.symm⟩⟩
  have hsq : n ≤ d * d := hprod ▸ Nat.mul_le_mul_left d hfac
  by_contra! hsmall
  exact (Nat.not_lt_of_ge ((by simpa [pow_two] using hsize : B * B ≤ n).trans hsq))
    (Nat.mul_self_lt_mul_self hsmall)

theorem main : H1 → H2 → type_of% @EllipticDivisibilitySequence.einsiedler_everest_ward_finite_primes := by
  intro primitive primeIndices W hW hzero
  obtain ⟨N, hN⟩ := eventually_atTop.mp (primitive W hW hzero)
  let B := max N 2
  have hB : 2 ≤ B := le_max_right _ _
  have hNB : N ≤ B := le_max_left _ _
  apply ((Set.finite_Iio (B ^ 2)).union (primeIndices W hW hzero)).subset
  intro n hn
  by_cases hsmall : n < B ^ 2
  · exact Or.inl hsmall
  refine Or.inr ⟨?_, hn.2⟩
  by_contra hcomp
  obtain ⟨d, hBd, hdn, hdvd⟩ := exists_large_divisor hB (le_of_not_gt hsmall) hcomp
  obtain ⟨p, hp⟩ := hN d (hNB.trans hBd)
  obtain ⟨q, hq⟩ := hN n ((hNB.trans hBd).trans hdn.le)
  have hterms : W d ∣ W n := hW.1.2 _ _ (by exact_mod_cast hdvd)
  have hneq := IsPrimitivePrimeDivisor.ne_of_lt (by omega : 1 ≤ d) hdn hp hq
  have heq (r : ℕ) (hr : r.Prime) (hd : (r : ℤ) ∣ W n) : r = (W n).natAbs :=
    (Nat.prime_dvd_prime_iff_eq hr hn.2).mp (Int.natCast_dvd.mp hd)
  exact hneq ((heq p hp.prime (hp.dvd.trans hterms)).trans (heq q hq.prime hq.dvd).symm)

end OMA.R_EllipticDivisibilitySequence_einsiedler_everest_ward_finite_primes_R1
