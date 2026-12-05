import OMAReductions.R_Erdos366_erdos_366_variants_weaker_R1
import Mathlib.Algebra.GCDMonoid.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.FLT.Three
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Reduction Erdos366.erdos_366.variants.weaker.R1.H2.R1 of step Erdos366.erdos_366.variants.weaker.R1.H2
-- Credit: @wwise657

/-!
# Explicit `abc`-Quality-`3/2` Radical-Smoothness Reduction for `Erdos366.erdos_366.variants.weaker.R1.H2`

Factors `n * (n + 1) = R^3 * k` where `R = rad(n * (n + 1))` is the squarefree radical of
`n * (n + 1)` and `k` is `R`-smooth (`∀ p ∈ k.primeFactors, p ∣ R`). This makes explicit the
`abc`-conjecture quality `> 3/2` barrier `R^3 < (n + 1)^2` together with the `FLT(3)` non-cube
residual obstruction `∀ c, k ≠ c^3` (which forces `1 < k`, i.e., `n * (n + 1)` can never equal
`R^3` or `(R * c)^3`):

* `H1` (Radical-cube `R`-smoothness criterion for consecutive `3`-full integers, standalone
  provable theorem): if `n * (n + 1) = R^3 * k` with `n, R, k > 0` and every prime factor of `k`
  divides `R`, then both `n` and `n + 1` are `3`-full.
* `H2` (Explicit `abc`-quality-`> 3/2` radical-smoothness system with `Squarefree R`, `2 ∣ R`,
  `R^3 < (n + 1)^2`, and `∀ c, k ≠ c^3`).

We prove the full converse `abc_radical_of_r1h2` inside this module, certifying `R1.H2 ↔ H2`.
-/

open Finset

namespace OMA.R_Erdos366_erdos_366_variants_weaker_R1_H2_R1

/-- Radical-cube `R`-smoothness criterion for consecutive `3`-full integers: whenever
`n * (n + 1) = R^3 * k` with `n, R, k > 0` and every prime factor of `k` divides `R`, both `n`
and `n + 1` are `3`-full. -/
def H1 : Prop :=
  ∀ n R k : ℕ, 0 < n → 0 < R → 0 < k →
    n * (n + 1) = R ^ 3 * k →
    (∀ p ∈ k.primeFactors, p ∣ R) →
    Nat.Full 3 n ∧ Nat.Full 3 (n + 1)

/-- Explicit `abc`-quality-`> 3/2` radical-smoothness characterization of `R1.H2` with `FLT(3)`
non-cube residual `∀ c, k ≠ c^3`. -/
def H2 : Prop :=
  ∃ n R k : ℕ,
    100000 < n ∧ 1 < R ∧ 1 < k ∧
    Squarefree R ∧ 2 ∣ R ∧
    n * (n + 1) = R ^ 3 * k ∧
    R ^ 3 < (n + 1) ^ 2 ∧
    (∀ p ∈ k.primeFactors, p ∣ R) ∧
    (∀ c : ℕ, k ≠ c ^ 3)

lemma no_consecutive_cubes (x y : ℕ) (hx : 0 < x) : x ^ 3 + 1 ≠ y ^ 3 := by
  intro h
  have hy : y ≠ 0 := by
    intro hy0
    rw [hy0] at h
    norm_num at h
  exact fermatLastTheoremThree (a := x) (b := 1) (c := y) hx.ne' one_ne_zero hy (by simpa using h)

lemma squarefree_prod_primes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    Squarefree (∏ p ∈ S, p) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Nat.squarefree_mul_iff]
    have haP : a.Prime := hS a (Finset.mem_insert_self a s)
    have hsP : ∀ p ∈ s, p.Prime := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    refine ⟨?_, haP.squarefree, ih hsP⟩
    refine Nat.Coprime.prod_right fun p hp => ?_
    exact (Nat.coprime_primes haP (hsP p hp)).mpr (fun heq => ha (heq ▸ hp))

/-- Converse certifying losslessness: every witness to `R1.H2` yields a radical-smoothness triple
`(n, R, k)` satisfying `H2` and the `abc`-quality-`> 3/2` inequality `R^3 < (n + 1)^2`. -/
theorem abc_radical_of_r1h2
    (h : OMA.R_Erdos366_erdos_366_variants_weaker_R1.H2) : H2 := by
  obtain ⟨n, hn100k, hfn, hfn1⟩ := h
  have hn : 0 < n := by omega
  let M := n * (n + 1)
  have hMpos : 0 < M := mul_pos hn (by positivity)
  let P := M.primeFactors
  let e := M.factorization
  have hpP : ∀ p ∈ P, p.Prime := fun p hp => (Nat.mem_primeFactors.mp hp).1
  have hMfull : Nat.Full 3 M := by
    intro p hp
    obtain ⟨hpPrime, hpDvd, _⟩ := Nat.mem_primeFactors.mp hp
    rcases hpPrime.dvd_mul.mp hpDvd with hpn | hpn1
    · exact dvd_mul_of_dvd_left (hfn p (hpPrime.mem_primeFactors hpn hn.ne')) (n + 1)
    · exact dvd_mul_of_dvd_right (hfn1 p (hpPrime.mem_primeFactors hpn1 (by positivity))) n
  let R := ∏ p ∈ P, p
  let k := ∏ p ∈ P, p ^ (e p - 3)
  have hRpos : 0 < R := Finset.prod_pos fun p hp => (hpP p hp).pos
  have hkpos : 0 < k := Finset.prod_pos fun p hp => pow_pos (hpP p hp).pos _
  have hR_sf : Squarefree R := squarefree_prod_primes P hpP
  have hEq : n * (n + 1) = R ^ 3 * k := by
    dsimp [R, k]
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    change M = _
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hMpos.ne']
    change (∏ p ∈ P, p ^ e p) = _
    refine Finset.prod_congr rfl fun p hp => ?_
    have he3 : 3 ≤ e p := (hpP p hp).pow_dvd_iff_le_factorization hMpos.ne' |>.mp (hMfull p hp)
    rw [← pow_add]
    congr 1
    omega
  have h2M : 2 ∣ M := by
    change 2 ∣ n * (n + 1)
    by_cases h2n : 2 ∣ n
    · exact dvd_mul_of_dvd_left h2n (n + 1)
    · exact dvd_mul_of_dvd_right (show 2 ∣ n + 1 by omega) n
  have h2R : 2 ∣ R :=
    Finset.dvd_prod_of_mem _ (Nat.prime_two.mem_primeFactors h2M hMpos.ne')
  have hR1 : 1 < R := by
    have : 2 ≤ R := Nat.le_of_dvd hRpos h2R
    omega
  have hnot_cube : ∀ c : ℕ, k ≠ c ^ 3 := by
    intro c hc
    have hprod_cube : n * (n + 1) = (R * c) ^ 3 := by
      calc
        n * (n + 1) = R ^ 3 * k := hEq
        _ = R ^ 3 * c ^ 3 := by rw [hc]
        _ = (R * c) ^ 3 := by ring
    have hcop_nn1 : Nat.Coprime n (n + 1) :=
      Nat.coprime_self_add_right.mpr (Nat.coprime_one_right n)
    have hunit : IsUnit (GCDMonoid.gcd n (n + 1)) := by
      change IsUnit (Nat.gcd n (n + 1))
      simp [hcop_nn1.gcd_eq_one]
    have hunit_symm : IsUnit (GCDMonoid.gcd (n + 1) n) := by
      change IsUnit (Nat.gcd (n + 1) n)
      simp [hcop_nn1.symm.gcd_eq_one]
    obtain ⟨x, hx⟩ := exists_eq_pow_of_mul_eq_pow hunit hprod_cube
    obtain ⟨y, hy⟩ := exists_eq_pow_of_mul_eq_pow hunit_symm
      (show (n + 1) * n = (R * c) ^ 3 by rw [mul_comm]; exact hprod_cube)
    have hx_pos : 0 < x := by
      by_contra hx0
      have hx0' : x = 0 := by omega
      rw [hx0'] at hx
      norm_num at hx
      omega
    exact no_consecutive_cubes x y hx_pos (by omega)
  have hk1 : 1 < k := by
    have hne0 : k ≠ 0 := hkpos.ne'
    have hne1 : k ≠ 1 := by simpa using hnot_cube 1
    omega
  have habc : R ^ 3 < (n + 1) ^ 2 := by
    have hle : R ^ 3 ≤ R ^ 3 * k := Nat.le_mul_of_pos_right _ hkpos
    rw [← hEq] at hle
    nlinarith
  have hsmooth : ∀ p ∈ k.primeFactors, p ∣ R := by
    intro p hp
    obtain ⟨hpPrime, hpDvd, _⟩ := Nat.mem_primeFactors.mp hp
    have hpM : p ∣ M := by
      change p ∣ n * (n + 1)
      rw [hEq]
      exact dvd_mul_of_dvd_right hpDvd (R ^ 3)
    exact Finset.dvd_prod_of_mem _ (hpPrime.mem_primeFactors hpM hMpos.ne')
  exact ⟨n, R, k, hn100k, hR1, hk1, hR_sf, h2R, hEq, habc, hsmooth, hnot_cube⟩

theorem main : H1 → H2 → OMA.R_Erdos366_erdos_366_variants_weaker_R1.H2 := by
  rintro hCrit ⟨n, R, k, hn100k, hR1, hk1, _, _, hEq, _, hsmooth, _⟩
  obtain ⟨hfn, hfn1⟩ := hCrit n R k (by omega) (by omega) (by omega) hEq hsmooth
  exact ⟨n, hn100k, hfn, hfn1⟩

end OMA.R_Erdos366_erdos_366_variants_weaker_R1_H2_R1
