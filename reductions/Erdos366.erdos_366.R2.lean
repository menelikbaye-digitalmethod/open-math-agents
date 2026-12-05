import FormalConjectures.ErdosProblems.«366»
import Mathlib.Data.Nat.Factorization.Basic

/-! Consecutive powerful numbers have powerful product, hence product of the form
`d ^ 3 * t ^ 2` with squarefree `d`: put the odd-exponent primes into `d`.
For fixed `d` the search is on the Pell curve `X ^ 2 - d * Y ^ 2 = 1`, with
`X = 2 * n + 1` and `Y = 2 * d * t`. The orientation is decided by the primes
occurring exactly once in `t`, without factoring the upper neighbor. -/

namespace OMA.R_Erdos366_erdos_366_R2

/-- Find a Pell point whose simple prime factors in the scaled second coordinate
all divide the coefficient or the lower neighbor. -/
def H1 : Prop :=
  ∃ n d t : ℕ, 0 < n ∧ d ≠ 0 ∧ t ≠ 0 ∧ Squarefree d ∧
    (2 * n + 1) ^ 2 = 1 + 4 * d ^ 3 * t ^ 2 ∧
    ∀ p : ℕ, p.Prime → t.factorization p = 1 → p ∣ d ∨ p ∣ n

/-- For any coprime splitting of a powerful product, characterize cubefullness
of the chosen upper factor using only the coefficient, root and lower factor. -/
def H2 : Prop :=
  ∀ r s d t : ℕ, r ≠ 0 → s ≠ 0 → d ≠ 0 → t ≠ 0 → r.Coprime s →
    r * s = d ^ 3 * t ^ 2 →
    (2 : ℕ).Full r ∧ ((3 : ℕ).Full s ↔
      ∀ p : ℕ, p.Prime → t.factorization p = 1 → p ∣ d ∨ p ∣ r)

theorem coprime_split_criterion : H2 := by
  intro r s d t hr hs hd ht hc he
  have balance (p : ℕ) : r.factorization p + s.factorization p =
      3 * d.factorization p + 2 * t.factorization p := by
    have h := congrArg (fun z : ℕ => z.factorization p) he
    change (r * s).factorization p = (d ^ 3 * t ^ 2).factorization p at h
    rw [Nat.factorization_mul hr hs, Nat.factorization_mul (pow_ne_zero 3 hd) (pow_ne_zero 2 ht),
      Nat.factorization_pow, Nat.factorization_pow] at h
    exact h
  have separate {p : ℕ} (hp : p.Prime) (hpr : p ∣ r) (hps : p ∣ s) : False := by
    have h := Nat.dvd_gcd hpr hps
    have hg : r.gcd s = 1 := hc
    exact hp.not_dvd_one (hg ▸ h)
  constructor
  · intro p hmem
    obtain ⟨hp, hpr, _⟩ := Nat.mem_primeFactors.mp hmem
    have hz := Nat.factorization_eq_zero_of_not_dvd (separate hp hpr)
    have hlo := (hp.dvd_iff_one_le_factorization hr).mp hpr
    have hbal := balance p
    apply (hp.pow_dvd_iff_le_factorization hr).mpr
    omega
  constructor
  · intro hfull p hp hone
    by_cases hpd : p ∣ d
    · exact Or.inl hpd
    · right
      by_contra hpr
      have hdz := Nat.factorization_eq_zero_of_not_dvd hpd
      have hrz := Nat.factorization_eq_zero_of_not_dvd hpr
      have hbal := balance p
      have hps : p ∣ s := (hp.dvd_iff_one_le_factorization hs).mpr (by omega)
      have hthree := (hp.pow_dvd_iff_le_factorization hs).mp
        (hfull p (Nat.mem_primeFactors.mpr ⟨hp, hps, hs⟩))
      omega
  · intro hfilter p hmem
    obtain ⟨hp, hps, _⟩ := Nat.mem_primeFactors.mp hmem
    have hpr : ¬ p ∣ r := fun h => separate hp h hps
    have hrz := Nat.factorization_eq_zero_of_not_dvd hpr
    have hlo := (hp.dvd_iff_one_le_factorization hs).mp hps
    have hbal := balance p
    apply (hp.pow_dvd_iff_le_factorization hs).mpr
    by_cases hpd : p ∣ d
    · have := (hp.dvd_iff_one_le_factorization hd).mp hpd
      omega
    · have hdz := Nat.factorization_eq_zero_of_not_dvd hpd
      by_contra hbad
      have hone : t.factorization p = 1 := by omega
      exact (hfilter p hp hone).elim hpd hpr

theorem main : H1 → H2 → type_of% @Erdos366.erdos_366 := by
  rintro ⟨n, d, t, hn, hd, ht, _, hcurve, hfilter⟩ hsplit
  have he : n * (n + 1) = d ^ 3 * t ^ 2 := by nlinarith only [hcurve]
  have hc : n.Coprime (n + 1) := by
    rw [Nat.add_comm n 1, Nat.coprime_add_self_right]
    exact Nat.coprime_one_right n
  obtain ⟨hlo, hhi⟩ := hsplit n (n + 1) d t hn.ne' (by omega) hd ht hc he
  exact ⟨n, hn, hlo, hhi.mpr hfilter⟩

end OMA.R_Erdos366_erdos_366_R2
