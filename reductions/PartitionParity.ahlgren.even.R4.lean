import FormalConjectures.Paper.PartitionParity
import Mathlib

/-!
# Reduction R4 of `PartitionParity.ahlgren.even`

Ahlgren's quantitative partition parity bound via a base case modulo sixteen and one-prime
refinements, with the base certificate **proved** here.

The counting argument (Section C, taken from the R3 reduction, PR #112597 by @romius) shows: if the dilated Euler
series times the partition series has a zero coefficient at some index in every block of `m`
consecutive indices of the progression `d * B + r`, then the progression `r` modulo `d` contains
`>> sqrt X` even partition values up to `X`.

The base case `d = 16` needs one congruence: the coefficient at every `n = 2 mod 9` of
`E(q^16) * sum p(k) q^k` vanishes, where `E(q) = prod (1 - q^n)` is the Euler series. We prove it
from the classical inputs, all formalized in this file:
* Jacobi's cube identity modulo two: `E^3 = sum over m of q^(m(m+1)/2)` (triangular support);
* the partition generating function is the inverse of `E` (`Kolberg`'s inverse, via
  `Nat.Partition.hasProd_genFun`);
* Frobenius in characteristic two: `expand 2^r E = E^(2^r)`.
Hence `E(q^16) * sum p(k) q^k = E^15 = E^3 * (E^3)^4`, whose support is contained in
`T_i + 4 T_j`; triangular numbers are `0, 1, 3, 6` modulo nine, so `T_i + 4 T_j` is never
`2` modulo nine.

What is left (hypotheses `H1`, `H2`) is the refinement of an established progression by one prime.

Credits: the counting argument is @romius's R3 (PR #112597); Jacobi's cube identity mod 2, the
partition-series inverse and the Frobenius expansion lemmas are from the merged proof of
`PartitionParity.bellaiche_nicolas.even.R2.H1` by @hafidh561 (PR #148804), copied here with the
namespace renamed.

Credit: @joe-salamy
-/

namespace OMA.R_PartitionParity_ahlgren_even_R4

open Finset Filter Real PowerSeries Asymptotics
open scoped Classical PowerSeries.WithPiTopology

/- ### Section 1: Finite Jacobi triple product over `ℤ[q][z]` -/

private abbrev QPoly := Polynomial ℤ
private abbrev ZPoly := Polynomial QPoly
private noncomputable abbrev qVar : QPoly := Polynomial.X
private noncomputable abbrev zVar : ZPoly := Polynomial.X

private noncomputable def P (N : ℕ) : ZPoly :=
  ∏ k ∈ Finset.range N,
    ((1 + Polynomial.C (qVar ^ (2 * k + 1)) * zVar) *
      (zVar + Polynomial.C (qVar ^ (2 * k + 1))))

private noncomputable def sigma : ZPoly →+* ZPoly :=
  Polynomial.eval₂RingHom Polynomial.C (Polynomial.C (qVar ^ 2) * zVar)

private lemma sigma_C (a : QPoly) : sigma (Polynomial.C a) = Polynomial.C a := by
  simp [sigma]

private lemma sigma_zVar : sigma zVar = Polynomial.C (qVar ^ 2) * zVar := by
  simp [sigma, zVar]

private lemma sigma_coeff (f : ZPoly) (r : ℕ) :
    (sigma f).coeff r = qVar ^ (2 * r) * f.coeff r := by
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ ih₁ ih₂ =>
    rw [map_add, Polynomial.coeff_add, Polynomial.coeff_add, ih₁, ih₂, mul_add]
  | monomial n a =>
    have hmon : Polynomial.monomial n a = Polynomial.C a * zVar ^ n := by
      simp [zVar, Polynomial.C_mul_X_pow_eq_monomial]
    rw [hmon, map_mul, map_pow, sigma_C, sigma_zVar, mul_pow, ← Polynomial.C_pow,
      ← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_C_mul_X_pow]
    split_ifs with h
    · subst h; rw [← pow_mul]; ring
    · simp

private lemma P_func_eq (N : ℕ) :
    (Polynomial.C qVar * zVar + Polynomial.C (qVar ^ (2 * N))) * sigma (P N) =
      Polynomial.C (qVar ^ (2 * N)) *
        (1 + Polynomial.C (qVar ^ (2 * N + 1)) * zVar) * P N := by
  induction N with
  | zero =>
    simp [P]
    ring
  | succ N ih =>
    have hP : P (N + 1) = P N * ((1 + Polynomial.C (qVar ^ (2 * N + 1)) * zVar) *
        (zVar + Polynomial.C (qVar ^ (2 * N + 1)))) := by
      unfold P
      rw [Finset.prod_range_succ]
    rw [hP, map_mul, map_mul, map_add, map_add, map_one, map_mul, sigma_C, sigma_zVar]
    have hq2 : Polynomial.C (qVar ^ 2) * zVar + Polynomial.C (qVar ^ (2 * N + 1)) =
        Polynomial.C qVar * (Polynomial.C qVar * zVar + Polynomial.C (qVar ^ (2 * N))) := by
      have h1 : qVar ^ 2 = qVar * qVar := by ring
      have h2 : qVar ^ (2 * N + 1) = qVar * qVar ^ (2 * N) := by ring
      rw [h1, h2, Polynomial.C_mul, Polynomial.C_mul]
      ring
    have hq1 : 1 + Polynomial.C (qVar ^ (2 * N + 1)) * (Polynomial.C (qVar ^ 2) * zVar) =
        1 + Polynomial.C (qVar ^ (2 * (N + 1) + 1)) * zVar := by
      have h1 : qVar ^ (2 * (N + 1) + 1) = qVar ^ (2 * N + 1) * qVar ^ 2 := by ring
      rw [h1, Polynomial.C_mul]
      ring
    have hq3 : (Polynomial.C qVar * zVar + Polynomial.C (qVar ^ (2 * (N + 1)))) * Polynomial.C qVar =
        Polynomial.C (qVar ^ 2) * (zVar + Polynomial.C (qVar ^ (2 * N + 1))) := by
      have h1 : qVar ^ 2 = qVar * qVar := by ring
      have h2 : qVar ^ (2 * (N + 1)) = qVar * qVar ^ (2 * N + 1) := by ring
      rw [h1, h2, Polynomial.C_mul, Polynomial.C_mul]
      ring
    have hq4 : Polynomial.C (qVar ^ (2 * (N + 1))) =
        Polynomial.C (qVar ^ 2) * Polynomial.C (qVar ^ (2 * N)) := by
      have h1 : qVar ^ (2 * (N + 1)) = qVar ^ 2 * qVar ^ (2 * N) := by ring
      rw [h1, Polynomial.C_mul]
    rw [hq1, hq2]
    calc (Polynomial.C qVar * zVar + Polynomial.C (qVar ^ (2 * (N + 1)))) *
            (sigma (P N) * ((1 + Polynomial.C (qVar ^ (2 * (N + 1) + 1)) * zVar) *
              (Polynomial.C qVar * (Polynomial.C qVar * zVar + Polynomial.C (qVar ^ (2 * N))))))
        = ((Polynomial.C qVar * zVar + Polynomial.C (qVar ^ (2 * (N + 1)))) * Polynomial.C qVar) *
            (1 + Polynomial.C (qVar ^ (2 * (N + 1) + 1)) * zVar) *
            ((Polynomial.C qVar * zVar + Polynomial.C (qVar ^ (2 * N))) * sigma (P N)) := by ring
      _ = (Polynomial.C (qVar ^ 2) * (zVar + Polynomial.C (qVar ^ (2 * N + 1)))) *
            (1 + Polynomial.C (qVar ^ (2 * (N + 1) + 1)) * zVar) *
            (Polynomial.C (qVar ^ (2 * N)) * (1 + Polynomial.C (qVar ^ (2 * N + 1)) * zVar) * P N) := by
          rw [hq3, ih]
      _ = Polynomial.C (qVar ^ (2 * (N + 1))) *
            (1 + Polynomial.C (qVar ^ (2 * (N + 1) + 1)) * zVar) *
            (P N * ((1 + Polynomial.C (qVar ^ (2 * N + 1)) * zVar) *
              (zVar + Polynomial.C (qVar ^ (2 * N + 1))))) := by
          rw [hq4]; ring

private lemma P_coeff_of_gt (N : ℕ) : ∀ r : ℕ, 2 * N < r → (P N).coeff r = 0 := by
  induction N with
  | zero =>
    intro r hr
    simp [P, Polynomial.coeff_one, Nat.ne_of_gt hr]
  | succ N ih =>
    intro r hr
    have hP : P (N + 1) = P N * (Polynomial.C (qVar ^ (2 * N + 1)) +
        Polynomial.C (1 + qVar ^ (2 * (2 * N + 1))) * zVar +
        Polynomial.C (qVar ^ (2 * N + 1)) * zVar ^ 2) := by
      unfold P
      rw [Finset.prod_range_succ]
      have hsq : qVar ^ (2 * (2 * N + 1)) = qVar ^ (2 * N + 1) * qVar ^ (2 * N + 1) := by ring
      rw [hsq, map_add, map_one, map_mul]
      ring
    rw [hP, mul_add, mul_add, Polynomial.coeff_add, Polynomial.coeff_add]
    have h0 : (P N * Polynomial.C (qVar ^ (2 * N + 1))).coeff r = 0 := by
      rw [Polynomial.coeff_mul_C, ih r (by omega), zero_mul]
    have h1 : (P N * (Polynomial.C (1 + qVar ^ (2 * (2 * N + 1))) * zVar)).coeff r = 0 := by
      rw [mul_left_comm, Polynomial.coeff_C_mul]
      have hr1 : r = (r - 1) + 1 := by omega
      rw [hr1, Polynomial.coeff_mul_X, ih (r - 1) (by omega), mul_zero]
    have h2 : (P N * (Polynomial.C (qVar ^ (2 * N + 1)) * zVar ^ 2)).coeff r = 0 := by
      rw [mul_left_comm, Polynomial.coeff_C_mul]
      have hr2 : r = (r - 2) + 2 := by omega
      rw [hr2, Polynomial.coeff_mul_X_pow, ih (r - 2) (by omega), mul_zero]
    rw [h0, h1, h2, add_zero, add_zero]

private lemma P_coeff_top (N : ℕ) : (P N).coeff (2 * N) = qVar ^ (N ^ 2) := by
  induction N with
  | zero => simp [P]
  | succ N ih =>
    have hP : P (N + 1) = P N * (Polynomial.C (qVar ^ (2 * N + 1)) +
        Polynomial.C (1 + qVar ^ (2 * (2 * N + 1))) * zVar +
        Polynomial.C (qVar ^ (2 * N + 1)) * zVar ^ 2) := by
      unfold P
      rw [Finset.prod_range_succ]
      have hsq : qVar ^ (2 * (2 * N + 1)) = qVar ^ (2 * N + 1) * qVar ^ (2 * N + 1) := by ring
      rw [hsq, map_add, map_one, map_mul]
      ring
    rw [hP, mul_add, mul_add, Polynomial.coeff_add, Polynomial.coeff_add]
    have h0 : (P N * Polynomial.C (qVar ^ (2 * N + 1))).coeff (2 * (N + 1)) = 0 := by
      rw [Polynomial.coeff_mul_C, P_coeff_of_gt N _ (by omega), zero_mul]
    have h1 : (P N * (Polynomial.C (1 + qVar ^ (2 * (2 * N + 1))) * zVar)).coeff (2 * (N + 1)) = 0 := by
      rw [mul_left_comm, Polynomial.coeff_C_mul, show 2 * (N + 1) = (2 * N + 1) + 1 by omega,
        Polynomial.coeff_mul_X, P_coeff_of_gt N _ (by omega), mul_zero]
    have h2 : (P N * (Polynomial.C (qVar ^ (2 * N + 1)) * zVar ^ 2)).coeff (2 * (N + 1)) =
        qVar ^ ((N + 1) ^ 2) := by
      rw [mul_left_comm, Polynomial.coeff_C_mul, show 2 * (N + 1) = 2 * N + 2 by omega,
        Polynomial.coeff_mul_X_pow, ih, ← pow_add]
      congr 1; ring
    rw [h0, h1, h2, zero_add, zero_add]

private lemma P_coeff_symm (N : ℕ) : ∀ r : ℕ, r ≤ 2 * N → (P N).coeff (2 * N - r) = (P N).coeff r := by
  induction N with
  | zero =>
    intro r hr
    have : r = 0 := by omega
    subst this; rfl
  | succ N ih =>
    intro r hr
    set a : QPoly := qVar ^ (2 * N + 1)
    set b : QPoly := 1 + qVar ^ (2 * (2 * N + 1))
    have hP : P (N + 1) = P N * (Polynomial.C a + Polynomial.C b * zVar + Polynomial.C a * zVar ^ 2) := by
      unfold P
      rw [Finset.prod_range_succ]
      have hsq : qVar ^ (2 * (2 * N + 1)) = qVar ^ (2 * N + 1) * qVar ^ (2 * N + 1) := by ring
      dsimp only [a, b]
      rw [hsq, map_add, map_one, map_mul]
      ring
    have hexpand : ∀ m : ℕ, (P (N + 1)).coeff m =
        a * (P N).coeff m + b * (if 1 ≤ m then (P N).coeff (m - 1) else 0) +
          a * (if 2 ≤ m then (P N).coeff (m - 2) else 0) := by
      intro m
      rw [hP, mul_add, mul_add, Polynomial.coeff_add, Polynomial.coeff_add]
      congr 1
      · congr 1
        · rw [Polynomial.coeff_mul_C, mul_comm]
        · rw [mul_left_comm, Polynomial.coeff_C_mul]
          congr 1
          change (P N * Polynomial.X).coeff m = _
          rcases m with _ | m
          · simp
          · simp
      · rw [mul_left_comm, Polynomial.coeff_C_mul]
        congr 1
        change (P N * Polynomial.X ^ 2).coeff m = _
        rw [Polynomial.coeff_mul_X_pow']
    rw [hexpand (2 * (N + 1) - r), hexpand r]
    have hterm1 : (P N).coeff (2 * (N + 1) - r) = if 2 ≤ r then (P N).coeff (r - 2) else 0 := by
      split_ifs with h2
      · have hle : r - 2 ≤ 2 * N := by omega
        have heq : 2 * (N + 1) - r = 2 * N - (r - 2) := by omega
        rw [heq, ih (r - 2) hle]
      · exact P_coeff_of_gt N _ (by omega)
    have hterm2 : (if 1 ≤ 2 * (N + 1) - r then (P N).coeff (2 * (N + 1) - r - 1) else 0) =
        if 1 ≤ r then (P N).coeff (r - 1) else 0 := by
      split_ifs with h1 h2
      · by_cases hle : r - 1 ≤ 2 * N
        · have heq : 2 * (N + 1) - r - 1 = 2 * N - (r - 1) := by omega
          rw [heq, ih (r - 1) hle]
        · rw [P_coeff_of_gt N (r - 1) (by omega), P_coeff_of_gt N _ (by omega)]
      · exact P_coeff_of_gt N _ (by omega)
      · exact (P_coeff_of_gt N _ (by omega)).symm
      · rfl
    have hterm3 : (if 2 ≤ 2 * (N + 1) - r then (P N).coeff (2 * (N + 1) - r - 2) else 0) =
        (P N).coeff r := by
      split_ifs with h2
      · have hle : r ≤ 2 * N := by omega
        have heq : 2 * (N + 1) - r - 2 = 2 * N - r := by omega
        rw [heq, ih r hle]
      · exact (P_coeff_of_gt N _ (by omega)).symm
    rw [hterm1, hterm2, hterm3]
    ring

private lemma P_coeff_recurrence (N m : ℕ) (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    (P N).coeff (N + m) * (1 - qVar ^ (2 * N + 2 * m)) =
      qVar ^ (2 * m - 1) * (1 - qVar ^ (2 * N - 2 * m + 2)) * (P N).coeff (N + m - 1) := by
  have hfe := congrArg (fun f : ZPoly => f.coeff (N + m)) (P_func_eq N)
  have hsucc : N + m = (N + m - 1) + 1 := by omega
  have hlhs : ((Polynomial.C qVar * zVar + Polynomial.C (qVar ^ (2 * N))) * sigma (P N)).coeff (N + m) =
      qVar * (qVar ^ (2 * (N + m - 1)) * (P N).coeff (N + m - 1)) +
        qVar ^ (2 * N) * (qVar ^ (2 * (N + m)) * (P N).coeff (N + m)) := by
    rw [add_mul, Polynomial.coeff_add, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
      sigma_coeff (P N) (N + m),
      show (zVar * sigma (P N)).coeff (N + m) = (sigma (P N)).coeff (N + m - 1) by
        nth_rw 1 [hsucc]; rw [Polynomial.coeff_X_mul],
      sigma_coeff (P N) (N + m - 1)]
  have hrhs : (Polynomial.C (qVar ^ (2 * N)) *
      (1 + Polynomial.C (qVar ^ (2 * N + 1)) * zVar) * P N).coeff (N + m) =
      qVar ^ (2 * N) * ((P N).coeff (N + m) + qVar ^ (2 * N + 1) * (P N).coeff (N + m - 1)) := by
    rw [mul_assoc, Polynomial.coeff_C_mul, add_mul, one_mul, Polynomial.coeff_add,
      mul_assoc, Polynomial.coeff_C_mul,
      show (zVar * P N).coeff (N + m) = (P N).coeff (N + m - 1) by
        nth_rw 1 [hsucc]; rw [Polynomial.coeff_X_mul]]
  rw [hlhs, hrhs] at hfe
  have hq_ne : qVar ^ (2 * N) ≠ 0 := pow_ne_zero _ Polynomial.X_ne_zero
  apply mul_left_cancel₀ hq_ne
  have he1 : qVar * qVar ^ (2 * (N + m - 1)) = qVar ^ (2 * N) * qVar ^ (2 * m - 1) := by
    rw [← pow_succ', ← pow_add]; congr 1; omega
  have he2 : 2 * (N + m) = 2 * N + 2 * m := by omega
  have he3 : qVar ^ (2 * N + 1) = qVar ^ (2 * m - 1) * qVar ^ (2 * N - 2 * m + 2) := by
    rw [← pow_add]; congr 1; omega
  calc qVar ^ (2 * N) * ((P N).coeff (N + m) * (1 - qVar ^ (2 * N + 2 * m)))
      = qVar ^ (2 * N) * (P N).coeff (N + m) -
          qVar ^ (2 * N) * (qVar ^ (2 * (N + m)) * (P N).coeff (N + m)) := by rw [he2]; ring
    _ = qVar * (qVar ^ (2 * (N + m - 1)) * (P N).coeff (N + m - 1)) -
          qVar ^ (2 * N) * (qVar ^ (2 * N + 1) * (P N).coeff (N + m - 1)) := by
        linear_combination -hfe
    _ = (qVar ^ (2 * N) * qVar ^ (2 * m - 1)) * (P N).coeff (N + m - 1) -
          (qVar ^ (2 * N) * (qVar ^ (2 * m - 1) * qVar ^ (2 * N - 2 * m + 2))) *
            (P N).coeff (N + m - 1) := by
        rw [← mul_assoc qVar, he1, he3]; ring
    _ = qVar ^ (2 * N) * (qVar ^ (2 * m - 1) * (1 - qVar ^ (2 * N - 2 * m + 2)) *
          (P N).coeff (N + m - 1)) := by ring

private lemma P_coeff_product (N t : ℕ) (ht : t ≤ N) :
    (P N).coeff (2 * N - t) * (∏ j ∈ Finset.range t, (1 - qVar ^ (2 * (j + 1)))) =
      qVar ^ ((N - t) ^ 2) * (∏ j ∈ Finset.range t, (1 - qVar ^ (4 * N - 2 * j))) := by
  induction t with
  | zero =>
    simpa using P_coeff_top N
  | succ t ih =>
    have ht' : t ≤ N := by omega
    have hrec := P_coeff_recurrence N (N - t) (by omega) (by omega)
    have hidx1 : N + (N - t) = 2 * N - t := by omega
    have hidx2 : 2 * N - t - 1 = 2 * N - (t + 1) := by omega
    have hexp1 : 2 * N + 2 * (N - t) = 4 * N - 2 * t := by omega
    have hexp2 : 2 * N - 2 * (N - t) + 2 = 2 * (t + 1) := by omega
    rw [hidx1, hidx2, hexp1, hexp2] at hrec
    have hsq : (N - t) ^ 2 = (2 * (N - t) - 1) + (N - (t + 1)) ^ 2 := by
      have h1 : N - t = (N - (t + 1)) + 1 := by omega
      have h2 : 2 * (N - t) - 1 = 2 * (N - (t + 1)) + 1 := by omega
      rw [h2, h1]; ring
    have hq_ne : qVar ^ (2 * (N - t) - 1) ≠ 0 := pow_ne_zero _ Polynomial.X_ne_zero
    apply mul_left_cancel₀ hq_ne
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    calc qVar ^ (2 * (N - t) - 1) *
            ((P N).coeff (2 * N - (t + 1)) *
              ((∏ j ∈ Finset.range t, (1 - qVar ^ (2 * (j + 1)))) * (1 - qVar ^ (2 * (t + 1)))))
        = (qVar ^ (2 * (N - t) - 1) * (1 - qVar ^ (2 * (t + 1))) * (P N).coeff (2 * N - (t + 1))) *
            (∏ j ∈ Finset.range t, (1 - qVar ^ (2 * (j + 1)))) := by ring
      _ = ((P N).coeff (2 * N - t) * (1 - qVar ^ (4 * N - 2 * t))) *
            (∏ j ∈ Finset.range t, (1 - qVar ^ (2 * (j + 1)))) := by rw [← hrec]
      _ = ((P N).coeff (2 * N - t) * (∏ j ∈ Finset.range t, (1 - qVar ^ (2 * (j + 1))))) *
            (1 - qVar ^ (4 * N - 2 * t)) := by ring
      _ = (qVar ^ ((N - t) ^ 2) * (∏ j ∈ Finset.range t, (1 - qVar ^ (4 * N - 2 * j)))) *
            (1 - qVar ^ (4 * N - 2 * t)) := by rw [ih ht']
      _ = qVar ^ (2 * (N - t) - 1) *
            (qVar ^ ((N - (t + 1)) ^ 2) *
              ((∏ j ∈ Finset.range t, (1 - qVar ^ (4 * N - 2 * j))) *
                (1 - qVar ^ (4 * N - 2 * t)))) := by
          rw [hsq, pow_add]; ring

private lemma coeff_mul_prod_one_sub_q_pow {ι : Type*} (s : Finset ι) (e : ι → ℕ) (n : ℕ)
    (he : ∀ i ∈ s, n < e i) (g : QPoly) :
    (g * ∏ i ∈ s, (1 - qVar ^ (e i))).coeff n = g.coeff n := by
  induction s using Finset.induction_on generalizing g with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, ← mul_assoc]
    have hrest : ∀ j ∈ s, n < e j := fun j hj => he j (Finset.mem_insert_of_mem hj)
    rw [ih hrest (g * (1 - qVar ^ e i)), mul_sub, mul_one, Polynomial.coeff_sub]
    have hgt : (g * qVar ^ e i).coeff n = 0 := by
      change (g * Polynomial.X ^ e i).coeff n = 0
      rw [Polynomial.coeff_mul_X_pow']
      rw [if_neg (not_le.mpr (he i (Finset.mem_insert_self i s)))]
    rw [hgt, sub_zero]

/-- Sharp coefficient matching for `(P N).coeff (N + k) * ∏_{j=1}^N (1 - q^{2j})`:
holds whenever either `m < k^2` or `m < 2 * (N - k + 1)`. -/
private lemma P_coeff_mul_even_prod_coeff (N k m : ℕ) (hk : k ≤ N)
    (hcond : m < k ^ 2 ∨ m < 2 * (N - k + 1)) :
    ((P N).coeff (N + k) * (∏ j ∈ Finset.range N, (1 - qVar ^ (2 * (j + 1))))).coeff m =
      (qVar ^ (k ^ 2)).coeff m := by
  have hsplit : Finset.range N = Finset.range (N - k) ∪ Finset.Ico (N - k) N := by
    ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range (N - k)) (Finset.Ico (N - k) N) :=
    Finset.disjoint_left.mpr fun j hj1 hj2 => by
      simp only [Finset.mem_range, Finset.mem_Ico] at hj1 hj2; omega
  rw [hsplit, Finset.prod_union hdisj, ← mul_assoc]
  have hidx : N + k = 2 * N - (N - k) := by omega
  rw [hidx, P_coeff_product N (N - k) (by omega), show N - (N - k) = k by omega]
  rcases hcond with hksq | hsmall
  · have hmul0 : ∀ h : QPoly, (qVar ^ (k ^ 2) * h).coeff m = 0 := by
      intro h
      change (Polynomial.X ^ (k ^ 2) * h).coeff m = 0
      rw [Polynomial.coeff_X_pow_mul']
      rw [if_neg (not_le.mpr hksq)]
    rw [mul_assoc, hmul0]
    change 0 = (Polynomial.X ^ (k ^ 2) : QPoly).coeff m
    rw [Polynomial.coeff_X_pow, if_neg (by omega)]
  · rw [coeff_mul_prod_one_sub_q_pow (Finset.Ico (N - k) N) (fun j => 2 * (j + 1)) m
      (fun j hj => by simp only [Finset.mem_Ico] at hj; omega)]
    rw [coeff_mul_prod_one_sub_q_pow (Finset.range (N - k)) (fun j => 4 * N - 2 * j) m
      (fun j hj => by simp only [Finset.mem_range] at hj; omega)]

private lemma P_coeff_mul_even_prod_coeff_any (N r m : ℕ) (hr : r ≤ 2 * N)
    (hcond : m < ((r : ℤ) - N).natAbs ^ 2 ∨ m < 2 * (N - ((r : ℤ) - N).natAbs + 1)) :
    ((P N).coeff r * (∏ j ∈ Finset.range N, (1 - qVar ^ (2 * (j + 1))))).coeff m =
      (qVar ^ (((r : ℤ) - N).natAbs ^ 2)).coeff m := by
  by_cases hle : N ≤ r
  · set k := r - N
    have hkr : r = N + k := by omega
    have habs : ((r : ℤ) - N).natAbs = k := by omega
    rw [habs] at hcond ⊢
    rw [hkr]
    exact P_coeff_mul_even_prod_coeff N k m (by omega) hcond
  · set k := N - r
    have hkr : r = 2 * N - (N + k) := by omega
    have habs : ((r : ℤ) - N).natAbs = k := by omega
    rw [habs] at hcond ⊢
    rw [hkr, P_coeff_symm N (N + k) (by omega)]
    exact P_coeff_mul_even_prod_coeff N k m (by omega) hcond

/- ### Section 2: Euler's pentagonal theorem and Jacobi's cube identity mod 2 -/

private def pentNat (i : ℕ) : ℕ :=
  if i % 2 = 0 then (i / 2) * (3 * (i / 2) + 1) / 2
  else ((i + 1) / 2) * (3 * ((i + 1) / 2) - 1) / 2

private lemma two_mul_pentNat_even (j : ℕ) : 2 * pentNat (2 * j) = j * (3 * j + 1) := by
  have hev : 2 ∣ j * (3 * j + 1) := by
    rcases Nat.even_or_odd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨m * (3 * (m + m) + 1), by ring⟩
    · exact ⟨(2 * m + 1) * (3 * m + 2), by ring⟩
  unfold pentNat
  rw [if_pos (by omega), show 2 * j / 2 = j by omega]
  exact Nat.mul_div_cancel' hev

private lemma two_mul_pentNat_odd (j : ℕ) : 2 * pentNat (2 * j + 1) = (j + 1) * (3 * j + 2) := by
  have hev : 2 ∣ (j + 1) * (3 * j + 2) := by
    rcases Nat.even_or_odd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨(m + m + 1) * (3 * m + 1), by ring⟩
    · exact ⟨(m + 1) * (3 * (2 * m + 1) + 2), by ring⟩
  unfold pentNat
  rw [if_neg (by omega), show (2 * j + 1 + 1) / 2 = j + 1 by omega,
    show 3 * (j + 1) - 1 = 3 * j + 2 by omega]
  exact Nat.mul_div_cancel' hev

private lemma pentNat_step_even (j : ℕ) : pentNat (2 * j + 1) = pentNat (2 * j) + (2 * j + 1) := by
  have h1 := two_mul_pentNat_even j
  have h2 := two_mul_pentNat_odd j
  nlinarith

private lemma pentNat_step_odd (j : ℕ) : pentNat (2 * j + 2) = pentNat (2 * j + 1) + (j + 1) := by
  have h1 := two_mul_pentNat_odd j
  have h2 := two_mul_pentNat_even (j + 1)
  rw [show 2 * (j + 1) = 2 * j + 2 by omega] at h2
  nlinarith

private lemma pentNat_strictMono : StrictMono pentNat := by
  refine strictMono_nat_of_lt_succ fun i => ?_
  rcases Nat.even_or_odd i with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [show j + j = 2 * j by omega, pentNat_step_even]; omega
  · rw [show 2 * j + 1 + 1 = 2 * j + 2 by omega, pentNat_step_odd]; omega

private lemma le_pentNat (i : ℕ) : i ≤ pentNat i :=
  pentNat_strictMono.id_le i

private lemma pentNat_zero : pentNat 0 = 0 := by
  have h := two_mul_pentNat_even 0
  simpa using h

private lemma pentNat_iff_int (d : ℕ) :
    (∃ i : ℕ, pentNat i = d) ↔ ∃ k : ℤ, k * (3 * k + 1) = 2 * (d : ℤ) := by
  constructor
  · rintro ⟨i, rfl⟩
    rcases Nat.even_or_odd i with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · refine ⟨(j : ℤ), ?_⟩
      have h := two_mul_pentNat_even j
      rw [show j + j = 2 * j by omega]
      exact_mod_cast h.symm
    · refine ⟨-((j + 1 : ℕ) : ℤ), ?_⟩
      have h := two_mul_pentNat_odd j
      have hz : ((j + 1) * (3 * j + 2) : ℤ) = 2 * (pentNat (2 * j + 1) : ℤ) := by
        exact_mod_cast h.symm
      push_cast at hz ⊢
      linarith
  · rintro ⟨k, hk⟩
    by_cases h0 : 0 ≤ k
    · lift k to ℕ using h0
      refine ⟨2 * k, ?_⟩
      have h := two_mul_pentNat_even k
      have hk' : k * (3 * k + 1) = 2 * d := by exact_mod_cast hk
      omega
    · set j : ℕ := (-k).toNat - 1
      have hkj : k = -((j + 1 : ℕ) : ℤ) := by omega
      rw [hkj] at hk
      refine ⟨2 * j + 1, ?_⟩
      have h := two_mul_pentNat_odd j
      have hz : (2 * pentNat (2 * j + 1) : ℤ) = ((j + 1) * (3 * j + 2) : ℤ) := by
        exact_mod_cast h
      push_cast at hk hz
      have : (2 * pentNat (2 * j + 1) : ℤ) = 2 * (d : ℤ) := by linarith
      omega

private noncomputable def eulerPS : PowerSeries (ZMod 2) :=
  PowerSeries.mk fun n => if ∃ i : ℕ, pentNat i = n then 1 else 0

private noncomputable def triPS : PowerSeries (ZMod 2) :=
  PowerSeries.mk fun n => if ∃ m : ℕ, m * (m + 1) / 2 = n then 1 else 0

private noncomputable def partPS : PowerSeries (ZMod 2) :=
  PowerSeries.mk fun n => (Nat.partitionNumber n : ZMod 2)

private lemma coeff_map_int_zmod2 (f : QPoly) (n : ℕ) :
    ((f.map (Int.castRingHom (ZMod 2)) : Polynomial (ZMod 2)).coeff n) = (f.coeff n : ZMod 2) := by
  simp

private lemma coeff_coe_poly_ps {R : Type*} [Semiring R] (f : Polynomial R) (n : ℕ) :
    (f : PowerSeries R).coeff n = f.coeff n := by
  simp

private lemma P_eq_sum (N : ℕ) :
    P N = ∑ r ∈ Finset.range (2 * N + 1), Polynomial.C ((P N).coeff r) * zVar ^ r := by
  apply Polynomial.ext
  intro r
  rw [Polynomial.finsetSum_coeff]
  by_cases hr : r < 2 * N + 1
  · rw [Finset.sum_eq_single r]
    · simp [zVar]
    · intro b _ hb
      change (Polynomial.C ((P N).coeff b) * Polynomial.X ^ b).coeff r = 0
      rw [Polynomial.coeff_C_mul_X_pow, if_neg (Ne.symm hb)]
    · intro h; exact absurd (Finset.mem_range.mpr hr) h
  · rw [P_coeff_of_gt N r (by omega)]
    symm
    refine Finset.sum_eq_zero fun b hb => ?_
    have hbr : r ≠ b := by have := Finset.mem_range.mp hb; omega
    change (Polynomial.C ((P N).coeff b) * Polynomial.X ^ b).coeff r = 0
    rw [Polynomial.coeff_C_mul_X_pow, if_neg hbr]

/-- Finite Euler pentagonal theorem over `ℤ[q]`: for `d : ℕ` and `N = 4 * d + 3`,
the coefficient of `q^d` in `∏_{m=1}^{3N} (1 - q^m)` matches the signed pentagonal indicator. -/
private lemma euler_pentagonal_fin_int (d : ℕ) :
    let N := 4 * d + 3
    ((∏ m ∈ Finset.range (3 * N), (1 - qVar ^ (m + 1))).coeff d : ZMod 2) =
      if ∃ i : ℕ, pentNat i = d then 1 else 0 := by
  intro N
  set φ : ZPoly →+* QPoly :=
    Polynomial.eval₂RingHom (Polynomial.expand ℤ 3) (-qVar)
  have hφ_C (a : QPoly) : φ (Polynomial.C a) = Polynomial.expand ℤ 3 a := by
    simp [φ]
  have hφ_z : φ zVar = -qVar := by
    simp [φ, zVar]
  have hφ_P : φ (P N) = (-qVar) ^ N *
      ∏ k ∈ Finset.range N, ((1 - qVar ^ (6 * k + 4)) * (1 - qVar ^ (6 * k + 2))) := by
    unfold P
    rw [map_prod, show (-qVar : QPoly) ^ N = ∏ _k ∈ Finset.range N, (-qVar) by simp,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [map_mul, map_add, map_add, map_one, map_mul, hφ_C, hφ_z]
    have hexp : Polynomial.expand ℤ 3 (qVar ^ (2 * k + 1)) = qVar ^ (6 * k + 3) := by
      rw [map_pow, Polynomial.expand_X, ← pow_mul]
      congr 1; ring
    rw [hexp]
    have h1 : qVar ^ (6 * k + 4) = qVar ^ (6 * k + 3) * qVar := by rw [← pow_succ]
    have h2 : qVar ^ (6 * k + 3) = qVar * qVar ^ (6 * k + 2) := by rw [← pow_succ']
    rw [h1, h2]; ring
  set evenProd : QPoly := ∏ j ∈ Finset.range N, (1 - qVar ^ (2 * (j + 1)))
  have hexp_even : Polynomial.expand ℤ 3 evenProd =
      ∏ j ∈ Finset.range N, (1 - qVar ^ (6 * j + 6)) := by
    dsimp only [evenProd]
    rw [map_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [map_sub, map_one, map_pow, Polynomial.expand_X, ← pow_mul]
    congr 2; ring
  have hLHS : Polynomial.expand ℤ 3 evenProd * φ (P N) =
      (-qVar) ^ N * Polynomial.expand ℤ 2 (∏ m ∈ Finset.range (3 * N), (1 - qVar ^ (m + 1))) := by
    rw [hexp_even, hφ_P]
    have hmerge : (∏ j ∈ Finset.range N, (1 - qVar ^ (6 * j + 6))) *
        (∏ k ∈ Finset.range N, ((1 - qVar ^ (6 * k + 4)) * (1 - qVar ^ (6 * k + 2)))) =
        ∏ m ∈ Finset.range (3 * N), (1 - qVar ^ (2 * (m + 1))) := by
      have h3 : ∀ M : ℕ,
          (∏ j ∈ Finset.range M, (1 - qVar ^ (6 * j + 6))) *
          (∏ k ∈ Finset.range M, ((1 - qVar ^ (6 * k + 4)) * (1 - qVar ^ (6 * k + 2)))) =
          ∏ m ∈ Finset.range (3 * M), (1 - qVar ^ (2 * (m + 1))) := by
        intro M
        induction M with
        | zero => simp
        | succ M ih =>
          rw [Finset.prod_range_succ, Finset.prod_range_succ,
            show 3 * (M + 1) = 3 * M + 3 by omega,
            Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ]
          calc _ = ((∏ j ∈ Finset.range M, (1 - qVar ^ (6 * j + 6))) *
                    (∏ k ∈ Finset.range M, ((1 - qVar ^ (6 * k + 4)) * (1 - qVar ^ (6 * k + 2))))) *
                    ((1 - qVar ^ (6 * M + 2)) * (1 - qVar ^ (6 * M + 4)) *
                      (1 - qVar ^ (6 * M + 6))) := by ring
            _ = _ := by
                rw [ih]
                have e1 : 2 * (3 * M + 1) = 6 * M + 2 := by omega
                have e2 : 2 * (3 * M + 1 + 1) = 6 * M + 4 := by omega
                have e3 : 2 * (3 * M + 2 + 1) = 6 * M + 6 := by omega
                rw [e1, e2, e3]; ring
      exact h3 N
    have hexp2 : Polynomial.expand ℤ 2 (∏ m ∈ Finset.range (3 * N), (1 - qVar ^ (m + 1))) =
        ∏ m ∈ Finset.range (3 * N), (1 - qVar ^ (2 * (m + 1))) := by
      rw [map_prod]
      refine Finset.prod_congr rfl fun m _ => ?_
      rw [map_sub, map_one, map_pow, Polynomial.expand_X, ← pow_mul]
    rw [hexp2, ← hmerge]; ring
  have hRHS : Polynomial.expand ℤ 3 evenProd * φ (P N) =
      ∑ r ∈ Finset.range (2 * N + 1),
        Polynomial.expand ℤ 3 ((P N).coeff r * evenProd) * (-qVar) ^ r := by
    conv_lhs => rw [P_eq_sum N]
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_mul, map_pow, hφ_C, hφ_z, map_mul]; ring
  have hcoeff := congrArg (fun f : QPoly => f.coeff (N + 2 * d)) (hLHS.symm.trans hRHS)
  have hLHS_c : ((-qVar) ^ N *
      Polynomial.expand ℤ 2 (∏ m ∈ Finset.range (3 * N), (1 - qVar ^ (m + 1)))).coeff (N + 2 * d) =
      (-1 : ℤ) ^ N * (∏ m ∈ Finset.range (3 * N), (1 - qVar ^ (m + 1))).coeff d := by
    have hpow : (-qVar) ^ N = Polynomial.C ((-1 : ℤ) ^ N) * qVar ^ N := by
      rw [show (-qVar : QPoly) = Polynomial.C (-1 : ℤ) * qVar by simp, mul_pow, map_pow]
    rw [hpow, mul_assoc, Polynomial.coeff_C_mul]
    congr 1
    change (Polynomial.X ^ N * _).coeff (N + 2 * d) = _
    rw [Polynomial.coeff_X_pow_mul']
    rw [if_pos (by omega), show N + 2 * d - N = 2 * d by omega,
      Polynomial.coeff_expand_mul' (by omega)]
  have hRHS_c : (∑ r ∈ Finset.range (2 * N + 1),
      Polynomial.expand ℤ 3 ((P N).coeff r * evenProd) * (-qVar) ^ r).coeff (N + 2 * d) =
      ∑ r ∈ Finset.range (2 * N + 1),
        (-1 : ℤ) ^ r * (if 3 * ((r : ℤ) - N).natAbs ^ 2 + r = N + 2 * d then 1 else 0) := by
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrle : r ≤ 2 * N := by have := Finset.mem_range.mp hr; omega
    have hpow : (-qVar) ^ r = Polynomial.C ((-1 : ℤ) ^ r) * qVar ^ r := by
      rw [show (-qVar : QPoly) = Polynomial.C (-1 : ℤ) * qVar by simp, mul_pow, map_pow]
    rw [hpow, ← mul_assoc, mul_comm _ (Polynomial.C _), mul_assoc, Polynomial.coeff_C_mul]
    congr 1
    change (_ * Polynomial.X ^ r).coeff (N + 2 * d) = _
    rw [Polynomial.coeff_mul_X_pow']
    by_cases hle : r ≤ N + 2 * d
    · rw [if_pos hle]
      rw [Polynomial.coeff_expand (by omega : 0 < 3)]
      by_cases hdvd : 3 ∣ (N + 2 * d - r)
      · rw [if_pos hdvd]
        set m := (N + 2 * d - r) / 3
        have hm3 : 3 * m = N + 2 * d - r := Nat.mul_div_cancel' hdvd
        set k := ((r : ℤ) - N).natAbs
        have hcond : m < k ^ 2 ∨ m < 2 * (N - k + 1) := by
          by_cases hk : k ≤ 2 * d + 1
          · right; omega
          · left
            have hm_le : m ≤ 2 * d + 1 := by omega
            have hk_ge : 2 * d + 2 ≤ k := by omega
            nlinarith
        have hmatch := P_coeff_mul_even_prod_coeff_any N r m hrle hcond
        change ((P N).coeff r * evenProd).coeff m = (Polynomial.X ^ (k ^ 2) : QPoly).coeff m at hmatch
        rw [hmatch, Polynomial.coeff_X_pow]
        split_ifs with h1 h2 h2
        · rfl
        · exfalso; apply h2; omega
        · exfalso; apply h1; omega
        · rfl
      · rw [if_neg hdvd]
        rw [if_neg]
        intro heq
        apply hdvd
        exact ⟨((r : ℤ) - N).natAbs ^ 2, by omega⟩
    · rw [if_neg hle, if_neg (by omega)]
  rw [hLHS_c, hRHS_c] at hcoeff
  have hzmod := congrArg (Int.cast : ℤ → ZMod 2) hcoeff
  have hneg1 : ∀ a : ℕ, (((-1 : ℤ) ^ a : ℤ) : ZMod 2) = 1 := fun a => by
    rw [Int.cast_pow]
    simp [show ((-1 : ℤ) : ZMod 2) = 1 by decide]
  rw [Int.cast_mul, hneg1 N, one_mul, Int.cast_sum] at hzmod
  rw [hzmod]
  have hsimp : (∑ r ∈ Finset.range (2 * N + 1),
      (((-1 : ℤ) ^ r * if 3 * ((r : ℤ) - N).natAbs ^ 2 + r = N + 2 * d then 1 else 0 : ℤ) : ZMod 2)) =
      ∑ r ∈ Finset.range (2 * N + 1),
        (if 3 * ((r : ℤ) - N).natAbs ^ 2 + r = N + 2 * d then (1 : ZMod 2) else 0) := by
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Int.cast_mul, hneg1 r, one_mul]
    split_ifs <;> simp
  rw [hsimp]
  by_cases hex : ∃ i : ℕ, pentNat i = d
  · rw [if_pos hex]
    obtain ⟨k, hk⟩ := (pentNat_iff_int d).mp hex
    have hkbound : k.natAbs ≤ N := by
      have h2 : (k.natAbs : ℤ) ^ 2 = k ^ 2 := Int.natAbs_sq k
      have h0 : (0 : ℤ) ≤ (k.natAbs : ℤ) := Int.natCast_nonneg _
      have hle1 : k ≤ (k.natAbs : ℤ) := Int.le_natAbs
      have hle2 : -k ≤ (k.natAbs : ℤ) := by
        have := Int.le_natAbs (a := -k)
        rwa [Int.natAbs_neg] at this
      have hN : (N : ℤ) = 4 * (d : ℤ) + 3 := by dsimp only [N]; push_cast; ring
      have hbound : (k.natAbs : ℤ) ≤ (N : ℤ) := by nlinarith only [hk, h2, h0, hle1, hle2, hN]
      exact_mod_cast hbound
    set r₀ : ℕ := (N + k).toNat
    have hr₀_eq : (r₀ : ℤ) = (N : ℤ) + k := by omega
    have hr₀_mem : r₀ ∈ Finset.range (2 * N + 1) := by
      rw [Finset.mem_range]; omega
    have hr₀_cond : 3 * ((r₀ : ℤ) - N).natAbs ^ 2 + r₀ = N + 2 * d := by
      have h1 : ((r₀ : ℤ) - N).natAbs = k.natAbs := by
        rw [hr₀_eq]; simp
      rw [h1]
      zify
      rw [sq_abs, hr₀_eq]
      linarith
    rw [Finset.sum_eq_single r₀]
    · rw [if_pos hr₀_cond]
    · intro r hr hne
      rw [if_neg]
      intro hcond
      apply hne
      set k' : ℤ := (r : ℤ) - N
      have hk'_eq : k' * (3 * k' + 1) = 2 * (d : ℤ) := by
        have hz : (3 * k'.natAbs ^ 2 + r : ℤ) = (N + 2 * d : ℤ) := by exact_mod_cast hcond
        dsimp only [k'] at hz ⊢
        nlinarith [Int.natAbs_sq ((r : ℤ) - N)]
      have hdiff : (k' - k) * (3 * (k' + k) + 1) = 0 := by linarith
      rcases mul_eq_zero.mp hdiff with h1 | h2
      · omega
      · omega
    · intro h; exact absurd hr₀_mem h
  · rw [if_neg hex]
    refine Finset.sum_eq_zero fun r hr => ?_
    rw [if_neg]
    intro hcond
    apply hex
    rw [pentNat_iff_int]
    refine ⟨(r : ℤ) - N, ?_⟩
    have hz : (3 * ((r : ℤ) - N).natAbs ^ 2 + r : ℤ) = (N + 2 * d : ℤ) := by
      exact_mod_cast hcond
    nlinarith [Int.natAbs_sq ((r : ℤ) - N)]

/-- Finite Jacobi cube identity over `ℤ[q]`: for `d : ℕ` and `N = 6 * d + 5`,
the coefficient of `q^d` in `(∏_{m=1}^N (1 - q^m))^3` mod 2 is the triangular number indicator. -/
private lemma jacobi_cube_fin_int (d : ℕ) :
    let N := 6 * d + 5
    (((∏ m ∈ Finset.range N, (1 - qVar ^ (m + 1))) ^ 3).coeff d : ZMod 2) =
      if ∃ m : ℕ, m * (m + 1) / 2 = d then 1 else 0 := by
  intro N
  set ψ : ZPoly →+* ZPoly :=
    Polynomial.eval₂RingHom Polynomial.C (Polynomial.C (-qVar) * zVar)
  have hψ_C (a : QPoly) : ψ (Polynomial.C a) = Polynomial.C a := by simp [ψ]
  have hψ_z : ψ zVar = Polynomial.C (-qVar) * zVar := by simp [ψ, zVar]
  set R : ZPoly :=
    Polynomial.C (qVar ^ N) *
      (∏ k ∈ Finset.range N, (1 - Polynomial.C (qVar ^ (2 * k + 2)) * zVar)) *
      (∏ k ∈ Finset.Ico 1 N, (Polynomial.C (qVar ^ (2 * k)) - zVar))
  have hψ_P : ψ (P N) = (1 - zVar) * R := by
    unfold P
    rw [map_prod]
    have hsplit : Finset.range N = insert 0 (Finset.Ico 1 N) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    have h0not : (0 : ℕ) ∉ Finset.Ico 1 N := by simp
    have hfac (k : ℕ) :
        ψ ((1 + Polynomial.C (qVar ^ (2 * k + 1)) * zVar) *
          (zVar + Polynomial.C (qVar ^ (2 * k + 1)))) =
        Polynomial.C qVar * (1 - Polynomial.C (qVar ^ (2 * k + 2)) * zVar) *
          (Polynomial.C (qVar ^ (2 * k)) - zVar) := by
      rw [map_mul, map_add, map_add, map_one, map_mul, hψ_C, hψ_z]
      have h1 : qVar ^ (2 * k + 2) = qVar * qVar * qVar ^ (2 * k) := by
        rw [pow_add, pow_two]; ring
      have h2 : qVar ^ (2 * k + 1) = qVar * qVar ^ (2 * k) := by rw [pow_succ']
      rw [h1, h2]
      simp only [Polynomial.C_mul, Polynomial.C_neg]
      ring
    simp_rw [hfac, Finset.prod_mul_distrib]
    rw [Finset.prod_const, Finset.card_range, ← Polynomial.C_pow]
    conv_lhs =>
      arg 2
      rw [hsplit, Finset.prod_insert h0not]
    simp only [mul_zero, pow_zero, map_one, R]
    ring
  have hderiv_eval1 : (Polynomial.derivative (ψ (P N))).eval 1 = -R.eval 1 := by
    rw [hψ_P, Polynomial.derivative_mul]
    simp [zVar]
  have hR_eval1 : R.eval 1 =
      (-1 : QPoly) ^ (N - 1) * qVar ^ N *
        (∏ j ∈ Finset.range N, (1 - qVar ^ (2 * (j + 1)))) *
        (∏ j ∈ Finset.range (N - 1), (1 - qVar ^ (2 * (j + 1)))) := by
    dsimp only [R]
    rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_prod, Polynomial.eval_prod]
    have h1 : (∏ k ∈ Finset.range N,
        Polynomial.eval 1 (1 - Polynomial.C (qVar ^ (2 * k + 2)) * zVar)) =
        ∏ j ∈ Finset.range N, (1 - qVar ^ (2 * (j + 1))) := by
      refine Finset.prod_congr rfl fun k _ => ?_
      simp [zVar, show 2 * (k + 1) = 2 * k + 2 by omega]
    have h2 : (∏ k ∈ Finset.Ico 1 N, Polynomial.eval 1 (Polynomial.C (qVar ^ (2 * k)) - zVar)) =
        (-1 : QPoly) ^ (N - 1) * ∏ j ∈ Finset.range (N - 1), (1 - qVar ^ (2 * (j + 1))) := by
      have hbij : Finset.Ico 1 N = (Finset.range (N - 1)).image (· + 1) := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
        constructor
        · intro ⟨h1, h2⟩; exact ⟨k - 1, by omega, by omega⟩
        · rintro ⟨j, hj, rfl⟩; omega
      rw [hbij, Finset.prod_image (fun a _ b _ h => by omega)]
      have hterm : ∀ j ∈ Finset.range (N - 1),
          Polynomial.eval 1 (Polynomial.C (qVar ^ (2 * (j + 1))) - zVar) =
          (-1 : QPoly) * (1 - qVar ^ (2 * (j + 1))) := by
        intro j _; simp [zVar]
      rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_range]
    rw [h1, h2]; ring
  set evenProd : QPoly := ∏ j ∈ Finset.range N, (1 - qVar ^ (2 * (j + 1)))
  have hRHS_eval1 : (Polynomial.derivative (ψ (P N))).eval 1 =
      ∑ r ∈ Finset.range (2 * N + 1), (r : QPoly) * (P N).coeff r * (-qVar) ^ r := by
    conv_lhs => rw [P_eq_sum N]
    rw [map_sum, map_sum, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_mul, map_pow, hψ_C, hψ_z, mul_pow, ← Polynomial.C_pow, ← mul_assoc,
      ← Polynomial.C_mul, Polynomial.derivative_C_mul_X_pow]
    simp
    ring
  have hEq : evenProd * (-R.eval 1) =
      ∑ r ∈ Finset.range (2 * N + 1), (r : QPoly) * ((P N).coeff r * evenProd) * (-qVar) ^ r := by
    rw [← hderiv_eval1, hRHS_eval1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => by ring
  have hcoeff := congrArg (fun f : QPoly => f.coeff (N + 2 * d)) hEq
  have hLHS_c : (evenProd * (-R.eval 1)).coeff (N + 2 * d) =
      (-1 : ℤ) ^ N * ((∏ m ∈ Finset.range N, (1 - qVar ^ (m + 1))) ^ 3).coeff d := by
    have hN1 : N - 1 + 1 = N := by omega
    have hprod_rel : evenProd * (-R.eval 1) =
        Polynomial.C ((-1 : ℤ) ^ N) * (qVar ^ N *
          (evenProd ^ 2 * ∏ j ∈ Finset.range (N - 1), (1 - qVar ^ (2 * (j + 1))))) := by
      rw [hR_eval1]
      have hneg : -((-1 : QPoly) ^ (N - 1)) = Polynomial.C ((-1 : ℤ) ^ N) := by
        conv_rhs => rw [← hN1]
        rw [map_pow, map_neg, map_one, pow_succ']
        ring
      calc evenProd * -((-1 : QPoly) ^ (N - 1) * qVar ^ N * evenProd *
              ∏ j ∈ Finset.range (N - 1), (1 - qVar ^ (2 * (j + 1))))
          = -((-1 : QPoly) ^ (N - 1)) * (qVar ^ N *
              (evenProd ^ 2 * ∏ j ∈ Finset.range (N - 1), (1 - qVar ^ (2 * (j + 1))))) := by ring
        _ = _ := by rw [hneg]
    rw [hprod_rel, Polynomial.coeff_C_mul]
    congr 1
    change (Polynomial.X ^ N * _).coeff (N + 2 * d) = _
    rw [Polynomial.coeff_X_pow_mul', if_pos (by omega), show N + 2 * d - N = 2 * d by omega]
    have hdrop : (evenProd ^ 2 * ∏ j ∈ Finset.range (N - 1), (1 - qVar ^ (2 * (j + 1)))).coeff (2 * d) =
        (evenProd ^ 3).coeff (2 * d) := by
      have hlast : evenProd =
          (∏ j ∈ Finset.range (N - 1), (1 - qVar ^ (2 * (j + 1)))) * (1 - qVar ^ (2 * N)) := by
        dsimp only [evenProd]
        conv_lhs => rw [← hN1]
        rw [Finset.prod_range_succ, hN1]
      have he3 : evenProd ^ 3 =
          (evenProd ^ 2 * ∏ j ∈ Finset.range (N - 1), (1 - qVar ^ (2 * (j + 1)))) *
            (1 - qVar ^ (2 * N)) := by
        calc evenProd ^ 3 = evenProd ^ 2 * evenProd := by ring
          _ = evenProd ^ 2 * ((∏ j ∈ Finset.range (N - 1), (1 - qVar ^ (2 * (j + 1)))) *
                (1 - qVar ^ (2 * N))) := by rw [hlast]
          _ = _ := by ring
      rw [he3, mul_sub, mul_one, Polynomial.coeff_sub]
      have h0 : ((evenProd ^ 2 * ∏ j ∈ Finset.range (N - 1), (1 - qVar ^ (2 * (j + 1)))) *
          qVar ^ (2 * N)).coeff (2 * d) = 0 := by
        change (_ * Polynomial.X ^ (2 * N)).coeff (2 * d) = 0
        rw [Polynomial.coeff_mul_X_pow', if_neg (by omega)]
      rw [h0, sub_zero]
    rw [hdrop]
    have hexp2 : evenProd ^ 3 =
        Polynomial.expand ℤ 2 ((∏ m ∈ Finset.range N, (1 - qVar ^ (m + 1))) ^ 3) := by
      rw [map_pow, map_prod]
      congr 1
      refine Finset.prod_congr rfl fun m _ => ?_
      rw [map_sub, map_one, map_pow, Polynomial.expand_X, ← pow_mul]
    rw [hexp2, Polynomial.coeff_expand_mul' (by omega)]
  have hRHS_c : (∑ r ∈ Finset.range (2 * N + 1),
      (r : QPoly) * ((P N).coeff r * evenProd) * (-qVar) ^ r).coeff (N + 2 * d) =
      ∑ r ∈ Finset.range (2 * N + 1),
        (r : ℤ) * (-1 : ℤ) ^ r * (if ((r : ℤ) - N).natAbs ^ 2 + r = N + 2 * d then 1 else 0) := by
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrle : r ≤ 2 * N := by have := Finset.mem_range.mp hr; omega
    have hpow : (r : QPoly) * ((P N).coeff r * evenProd) * (-qVar) ^ r =
        Polynomial.C ((r : ℤ) * (-1 : ℤ) ^ r) * (((P N).coeff r * evenProd) * qVar ^ r) := by
      have h1 : (-qVar : QPoly) ^ r = Polynomial.C ((-1 : ℤ) ^ r) * qVar ^ r := by
        rw [show (-qVar : QPoly) = Polynomial.C (-1 : ℤ) * qVar by simp, mul_pow, map_pow]
      rw [h1, map_mul, Polynomial.C_eq_natCast]; ring
    rw [hpow, Polynomial.coeff_C_mul]
    congr 1
    change (_ * Polynomial.X ^ r).coeff (N + 2 * d) = _
    rw [Polynomial.coeff_mul_X_pow']
    by_cases hle : r ≤ N + 2 * d
    · rw [if_pos hle]
      set m := N + 2 * d - r
      set k := ((r : ℤ) - N).natAbs
      have hcond : m < k ^ 2 ∨ m < 2 * (N - k + 1) := by
        by_cases hk : k ≤ 2 * d + 1
        · right; omega
        · left
          have hm_le : m ≤ 2 * d + k := by omega
          have hk_ge : 2 * d + 2 ≤ k := by omega
          nlinarith
      have hmatch := P_coeff_mul_even_prod_coeff_any N r m hrle hcond
      change ((P N).coeff r * evenProd).coeff m = (Polynomial.X ^ (k ^ 2) : QPoly).coeff m at hmatch
      rw [hmatch, Polynomial.coeff_X_pow]
      split_ifs with h1 h2 h2
      · rfl
      · exfalso; apply h2; omega
      · exfalso; apply h1; omega
      · rfl
    · rw [if_neg hle, if_neg (by omega)]
  rw [hLHS_c, hRHS_c] at hcoeff
  have hzmod := congrArg (Int.cast : ℤ → ZMod 2) hcoeff
  have hneg1 : ∀ a : ℕ, (((-1 : ℤ) ^ a : ℤ) : ZMod 2) = 1 := fun a => by
    rw [Int.cast_pow]
    simp [show ((-1 : ℤ) : ZMod 2) = 1 by decide]
  rw [Int.cast_mul, hneg1 N, one_mul, Int.cast_sum] at hzmod
  rw [hzmod]
  have hsimp : (∑ r ∈ Finset.range (2 * N + 1),
      (((r : ℤ) * (-1 : ℤ) ^ r *
        if ((r : ℤ) - N).natAbs ^ 2 + r = N + 2 * d then 1 else 0 : ℤ) : ZMod 2)) =
      ∑ r ∈ Finset.range (2 * N + 1),
        (if ((r : ℤ) - N).natAbs ^ 2 + r = N + 2 * d then (r : ZMod 2) else 0) := by
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Int.cast_mul, Int.cast_mul, hneg1 r, mul_one, Int.cast_natCast]
    split_ifs <;> simp
  rw [hsimp]
  by_cases hex : ∃ m : ℕ, m * (m + 1) / 2 = d
  · rw [if_pos hex]
    obtain ⟨m, hm⟩ := hex
    have hev : 2 * (m * (m + 1) / 2) = m * (m + 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_succ_self m).two_dvd
    have hm2d : m * (m + 1) = 2 * d := by omega
    have hmle : m + 1 ≤ N := by dsimp only [N]; nlinarith only [hm2d]
    set r₁ : ℕ := N + m
    set r₂ : ℕ := N - (m + 1)
    have hr₁_mem : r₁ ∈ Finset.range (2 * N + 1) := by rw [Finset.mem_range]; omega
    have hr₂_mem : r₂ ∈ Finset.range (2 * N + 1) := by rw [Finset.mem_range]; omega
    have hne12 : r₁ ≠ r₂ := by omega
    have hc1 : ((r₁ : ℤ) - N).natAbs ^ 2 + r₁ = N + 2 * d := by
      have ha : ((r₁ : ℤ) - N).natAbs = m := by omega
      rw [ha]; dsimp only [r₁]; nlinarith only [hm2d]
    have hc2 : ((r₂ : ℤ) - N).natAbs ^ 2 + r₂ = N + 2 * d := by
      have ha : ((r₂ : ℤ) - N).natAbs = m + 1 := by omega
      have hr2_add : r₂ + (m + 1) = N := Nat.sub_add_cancel hmle
      rw [ha]; nlinarith only [hm2d, hr2_add]
    have honly : ∀ r ∈ Finset.range (2 * N + 1), r ≠ r₁ → r ≠ r₂ →
        (if ((r : ℤ) - N).natAbs ^ 2 + r = N + 2 * d then (r : ZMod 2) else 0) = 0 := by
      intro r _ h1 h2
      rw [if_neg]
      intro hcond
      set k : ℤ := (r : ℤ) - N
      have hkeq : k * (k + 1) = (m : ℤ) * ((m : ℤ) + 1) := by
        have hz : (k.natAbs : ℤ) ^ 2 + (r : ℤ) = (N : ℤ) + 2 * (d : ℤ) := by exact_mod_cast hcond
        have hm' : (m : ℤ) * ((m : ℤ) + 1) = 2 * (d : ℤ) := by exact_mod_cast hm2d
        have hsq : (k.natAbs : ℤ) ^ 2 = k ^ 2 := Int.natAbs_sq k
        have hkdef : k = (r : ℤ) - (N : ℤ) := rfl
        nlinarith only [hz, hm', hsq, hkdef]
      have hfac : (k - m) * (k + m + 1) = 0 := by linarith only [hkeq]
      rcases mul_eq_zero.mp hfac with ha | hb
      · apply h1; omega
      · apply h2; omega
    have hpair : ∑ r ∈ Finset.range (2 * N + 1),
        (if ((r : ℤ) - N).natAbs ^ 2 + r = N + 2 * d then (r : ZMod 2) else 0) =
        (r₁ : ZMod 2) + (r₂ : ZMod 2) := by
      have hsub : ({r₁, r₂} : Finset ℕ) ⊆ Finset.range (2 * N + 1) := by
        intro r hr
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl <;> assumption
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_pair hne12, if_pos hc1, if_pos hc2]
      · intro r hr hnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        exact honly r hr hnot.1 hnot.2
    rw [hpair]
    have hodd : r₁ + r₂ = 2 * (N - 1) + 1 := by omega
    rw [← Nat.cast_add, hodd, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    have h2 : (2 : ZMod 2) = 0 := by decide
    simp [h2]
  · rw [if_neg hex]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [if_neg]
    intro hcond
    apply hex
    set k : ℤ := (r : ℤ) - N
    have hkeq : k * (k + 1) = 2 * (d : ℤ) := by
      have hz : (k.natAbs ^ 2 + r : ℤ) = (N + 2 * d : ℤ) := by exact_mod_cast hcond
      nlinarith [Int.natAbs_sq k]
    by_cases h0 : 0 ≤ k
    · set m : ℕ := k.toNat
      have hkm : k = (m : ℤ) := by omega
      rw [hkm] at hkeq
      refine ⟨m, ?_⟩
      have hm' : m * (m + 1) = 2 * d := by exact_mod_cast hkeq
      omega
    · set m : ℕ := (-k).toNat - 1
      have hkm : k = -((m + 1 : ℕ) : ℤ) := by omega
      rw [hkm] at hkeq
      refine ⟨m, ?_⟩
      have hm' : (m : ℤ) * ((m : ℤ) + 1) = 2 * (d : ℤ) := by push_cast at hkeq; linarith
      have hm'' : m * (m + 1) = 2 * d := by exact_mod_cast hm'
      omega

private lemma eulerPS_eq_prod_coeff (d M : ℕ) (hM : d ≤ M) :
    (∏ m ∈ Finset.range M, (1 - (PowerSeries.X : PowerSeries (ZMod 2)) ^ (m + 1))).coeff d =
      eulerPS.coeff d := by
  set N := 4 * d + 3
  set L := max M (3 * N)
  have hpoly : ∀ K : ℕ,
      (∏ m ∈ Finset.range K, (1 - (PowerSeries.X : PowerSeries (ZMod 2)) ^ (m + 1))) =
      ((∏ m ∈ Finset.range K, (1 - qVar ^ (m + 1))).map (Int.castRingHom (ZMod 2)) :
        PowerSeries (ZMod 2)) := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ, Polynomial.map_mul,
        Polynomial.coe_mul, ih]
      simp [qVar]
  have htrim : ∀ K₁ K₂ : ℕ, d ≤ K₁ → K₁ ≤ K₂ →
      ((∏ m ∈ Finset.range K₂, (1 - qVar ^ (m + 1))).coeff d) =
      ((∏ m ∈ Finset.range K₁, (1 - qVar ^ (m + 1))).coeff d) := by
    intro K₁ K₂ hd h12
    have hsplit : Finset.range K₂ = Finset.range K₁ ∪ Finset.Ico K₁ K₂ := by
      ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range K₁) (Finset.Ico K₁ K₂) :=
      Finset.disjoint_left.mpr fun j hj1 hj2 => by
        simp only [Finset.mem_range, Finset.mem_Ico] at hj1 hj2; omega
    rw [hsplit, Finset.prod_union hdisj]
    exact coeff_mul_prod_one_sub_q_pow (Finset.Ico K₁ K₂) (fun m => m + 1) d
      (fun m hm => by simp only [Finset.mem_Ico] at hm; omega) _
  rw [hpoly M, coeff_coe_poly_ps, coeff_map_int_zmod2]
  have h1 := htrim M L hM (le_max_left _ _)
  have h2 := htrim (3 * N) L (by omega) (le_max_right _ _)
  rw [← h1, h2]
  simpa [eulerPS] using euler_pentagonal_fin_int d

private lemma coeff_mul_eq_of_le {R : Type*} [Semiring R] {f f' g g' : PowerSeries R} {d : ℕ}
    (hf : ∀ m ≤ d, f.coeff m = f'.coeff m) (hg : ∀ m ≤ d, g.coeff m = g'.coeff m) :
    (f * g).coeff d = (f' * g').coeff d := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [hf p.1 (by omega), hg p.2 (by omega)]

private lemma eulerPS_cube_eq_triPS : eulerPS ^ 3 = triPS := by
  apply PowerSeries.ext
  intro d
  set N := 6 * d + 5
  set P_N : PowerSeries (ZMod 2) :=
    ∏ m ∈ Finset.range N, (1 - (PowerSeries.X : PowerSeries (ZMod 2)) ^ (m + 1))
  have hagree : ∀ m ≤ d, eulerPS.coeff m = P_N.coeff m := fun m hm =>
    (eulerPS_eq_prod_coeff m N (by omega)).symm
  have h2 : ∀ m ≤ d, (eulerPS * eulerPS).coeff m = (P_N * P_N).coeff m := fun m hm =>
    coeff_mul_eq_of_le (fun j hj => hagree j (by omega)) (fun j hj => hagree j (by omega))
  have h3 : (eulerPS ^ 3).coeff d = (P_N ^ 3).coeff d := by
    rw [pow_succ, pow_succ, pow_one, pow_succ, pow_succ, pow_one]
    exact coeff_mul_eq_of_le h2 hagree
  rw [h3]
  have hpoly : P_N ^ 3 =
      (((∏ m ∈ Finset.range N, (1 - qVar ^ (m + 1))) ^ 3).map (Int.castRingHom (ZMod 2)) :
        PowerSeries (ZMod 2)) := by
    have hbase : P_N =
        ((∏ m ∈ Finset.range N, (1 - qVar ^ (m + 1))).map (Int.castRingHom (ZMod 2)) :
          PowerSeries (ZMod 2)) := by
      dsimp only [P_N]
      induction N with
      | zero => simp
      | succ K ih =>
        rw [Finset.prod_range_succ, Finset.prod_range_succ, Polynomial.map_mul,
          Polynomial.coe_mul, ih]
        simp [qVar]
    rw [hbase, Polynomial.map_pow, Polynomial.coe_pow]
  rw [hpoly, coeff_coe_poly_ps, coeff_map_int_zmod2]
  simpa [triPS] using jacobi_cube_fin_int d

private lemma partPS_mul_eulerPS : partPS * eulerPS = 1 := by
  let _ : TopologicalSpace (ZMod 2) := ⊥
  have _ : DiscreteTopology (ZMod 2) := ⟨rfl⟩
  have hgen : partPS = Nat.Partition.genFun (fun _ _ => (1 : ZMod 2)) := by
    apply PowerSeries.ext
    intro n
    simp [partPS, Nat.Partition.coeff_genFun, Nat.partitionNumber]
  let f : ℕ → PowerSeries (ZMod 2) :=
    fun i => 1 + ∑' j, (1 : ZMod 2) • (PowerSeries.X : PowerSeries (ZMod 2)) ^ ((i + 1) * (j + 1))
  have hf_coeff (i m : ℕ) : (f i).coeff m = if (i + 1) ∣ m then 1 else 0 := by
    dsimp only [f]
    rw [map_add, (Nat.Partition.summable_genFun_term (fun _ _ => (1 : ZMod 2)) i).map_tsum _
      (PowerSeries.WithPiTopology.continuous_coeff _ _)]
    rcases m with _ | m
    · simp only [PowerSeries.coeff_one, ↓reduceIte, dvd_zero]
      simp
    · simp only [PowerSeries.coeff_one, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        zero_add]
      by_cases hd : (i + 1) ∣ (m + 1)
      · rw [if_pos hd]
        obtain ⟨q, hq⟩ := hd
        have hqpos : 1 ≤ q := by
          rcases q with _ | q
          · simp at hq
          · omega
        rw [tsum_eq_single (q - 1)]
        · rw [map_smul, one_smul, PowerSeries.coeff_X_pow, if_pos]
          rw [Nat.sub_add_cancel hqpos, ← hq]
        · intro b hb
          rw [map_smul, one_smul, PowerSeries.coeff_X_pow, if_neg]
          intro heq
          apply hb
          have : (i + 1) * q = (i + 1) * (b + 1) := by omega
          have hqb := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos i) this
          omega
      · rw [if_neg hd]
        have h0 : ∀ j : ℕ, ((1 : ZMod 2) •
            (PowerSeries.X : PowerSeries (ZMod 2)) ^ ((i + 1) * (j + 1))).coeff (m + 1) = 0 := by
          intro j
          rw [map_smul, one_smul, PowerSeries.coeff_X_pow, if_neg]
          intro heq
          exact hd ⟨j + 1, heq⟩
        rw [tsum_congr h0, tsum_zero]
  have hf_inv (i : ℕ) : f i * (1 - (PowerSeries.X : PowerSeries (ZMod 2)) ^ (i + 1)) = 1 := by
    apply PowerSeries.ext
    intro m
    rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mul_X_pow', hf_coeff]
    by_cases hm : i + 1 ≤ m
    · rw [if_pos hm, hf_coeff]
      have hdvd : (i + 1) ∣ m ↔ (i + 1) ∣ (m - (i + 1)) := by
        constructor
        · rintro ⟨q, hq⟩
          refine ⟨q - 1, ?_⟩
          have hq1 : 1 ≤ q := by
            rcases q with _ | q
            · omega
            · omega
          rw [Nat.mul_sub, mul_one, ← hq]
        · rintro ⟨q, hq⟩
          exact ⟨q + 1, by rw [mul_add, mul_one, ← hq, Nat.sub_add_cancel hm]⟩
      simp only [hdvd, sub_self, PowerSeries.coeff_one, if_neg (by omega : m ≠ 0)]
    · rw [if_neg hm, sub_zero, PowerSeries.coeff_one]
      have hdvd : (i + 1) ∣ m ↔ m = 0 := by
        constructor
        · intro h
          rcases m with _ | m
          · rfl
          · exfalso; exact hm (Nat.le_of_dvd (Nat.succ_pos m) h)
        · rintro rfl; exact dvd_zero _
      simp only [hdvd]
  have hprod := Nat.Partition.hasProd_genFun (fun _ _ => (1 : ZMod 2))
  rw [← hgen] at hprod
  rw [HasProd, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto] at hprod
  apply PowerSeries.ext
  intro d
  have hev : ∀ m ∈ Finset.range (d + 1),
      ∃ s₀ : Finset ℕ, ∀ s : Finset ℕ, s₀ ⊆ s → (∏ i ∈ s, f i).coeff m = partPS.coeff m := by
    intro m _
    have hm := (tendsto_nhds.mp (hprod m)) {partPS.coeff m} (isOpen_discrete _) (Set.mem_singleton _)
    obtain ⟨s₀, hs₀⟩ := Filter.eventually_atTop.mp hm
    exact ⟨s₀, fun s hs => Set.mem_singleton_iff.mp (hs₀ s hs)⟩
  choose s₀ hs₀ using hev
  let S : Finset ℕ := (Finset.range (d + 1)).attach.biUnion (fun m => s₀ m.1 m.2)
  let N : ℕ := max d (S.sup id + 1)
  have hrange : ∀ (m : ℕ) (hm : m ∈ Finset.range (d + 1)), s₀ m hm ⊆ Finset.range N := by
    intro m hm x hx
    rw [Finset.mem_range]
    have hxS : x ∈ S := Finset.mem_biUnion.mpr ⟨⟨m, hm⟩, Finset.mem_attach _ _, hx⟩
    have hxle : x ≤ S.sup id := Finset.le_sup (f := id) hxS
    omega
  have hP_agree : ∀ m ≤ d, partPS.coeff m = (∏ i ∈ Finset.range N, f i).coeff m := by
    intro m hm
    have hm' : m ∈ Finset.range (d + 1) := Finset.mem_range.mpr (by omega)
    exact (hs₀ m hm' (Finset.range N) (hrange m hm')).symm
  have hE_agree : ∀ m ≤ d, eulerPS.coeff m =
      (∏ i ∈ Finset.range N, (1 - (PowerSeries.X : PowerSeries (ZMod 2)) ^ (i + 1))).coeff m := by
    intro m hm
    exact (eulerPS_eq_prod_coeff m N (by omega)).symm
  rw [coeff_mul_eq_of_le hP_agree hE_agree, ← Finset.prod_mul_distrib]
  have hone : ∏ i ∈ Finset.range N, (f i * (1 - (PowerSeries.X : PowerSeries (ZMod 2)) ^ (i + 1))) = 1 :=
    Finset.prod_eq_one fun i _ => hf_inv i
  rw [hone]

/- ### Section 3: Frobenius, expansion, and the mod-2 partition convolution -/

private noncomputable def expandPS (s : ℕ) (f : PowerSeries (ZMod 2)) : PowerSeries (ZMod 2) :=
  PowerSeries.mk fun n => if s ∣ n then f.coeff (n / s) else 0

private lemma coeff_expandPS (s : ℕ) (f : PowerSeries (ZMod 2)) (n : ℕ) :
    (expandPS s f).coeff n = if s ∣ n then f.coeff (n / s) else 0 := by
  simp [expandPS]

private lemma expandPS_one (s : ℕ) (hs : 0 < s) : expandPS s 1 = 1 := by
  apply PowerSeries.ext
  intro n
  rw [coeff_expandPS, PowerSeries.coeff_one, PowerSeries.coeff_one]
  rcases n with _ | n
  · simp
  · rw [if_neg (Nat.succ_ne_zero n)]
    split_ifs with hd hdiv0
    · exfalso
      obtain ⟨q, hq⟩ := hd
      have hqne : q ≠ 0 := by rintro rfl; simp at hq
      have hdiv : (n + 1) / s = q := by rw [hq, Nat.mul_div_cancel_left q hs]
      omega
    · rfl
    · rfl

private lemma expandPS_mul (s : ℕ) (hs : 0 < s) (f g : PowerSeries (ZMod 2)) :
    expandPS s (f * g) = expandPS s f * expandPS s g := by
  apply PowerSeries.ext
  intro n
  rw [coeff_expandPS]
  by_cases hd : s ∣ n
  · rw [if_pos hd, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    obtain ⟨q, rfl⟩ := hd
    rw [Nat.mul_div_cancel_left q hs]
    let emb : ℕ × ℕ → ℕ × ℕ := fun p => (s * p.1, s * p.2)
    have hemb_inj : Function.Injective emb := by
      intro p₁ p₂ h
      have h1 : s * p₁.1 = s * p₂.1 := congrArg Prod.fst h
      have h2 : s * p₁.2 = s * p₂.2 := congrArg Prod.snd h
      exact Prod.ext (Nat.eq_of_mul_eq_mul_left hs h1) (Nat.eq_of_mul_eq_mul_left hs h2)
    have hsub : (Finset.HasAntidiagonal.antidiagonal q).image emb ⊆
        Finset.HasAntidiagonal.antidiagonal (s * q) := by
      intro p hp
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hp
      have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hr
      rw [Finset.HasAntidiagonal.mem_antidiagonal]
      dsimp only [emb]
      rw [← mul_add, hsum]
    symm
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_image (fun a _ b _ h => hemb_inj h)]
      refine Finset.sum_congr rfl fun p _ => ?_
      dsimp only [emb]
      rw [coeff_expandPS, coeff_expandPS, if_pos (dvd_mul_right s p.1),
        if_pos (dvd_mul_right s p.2), Nat.mul_div_cancel_left p.1 hs,
        Nat.mul_div_cancel_left p.2 hs]
    · intro p hp hnot
      rw [coeff_expandPS, coeff_expandPS]
      by_cases h1 : s ∣ p.1
      · by_cases h2 : s ∣ p.2
        · exfalso
          apply hnot
          obtain ⟨a, ha⟩ := h1
          obtain ⟨b, hb⟩ := h2
          have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
          have hab : a + b = q := Nat.eq_of_mul_eq_mul_left hs (by rw [mul_add, ← ha, ← hb, hsum])
          exact Finset.mem_image.mpr ⟨(a, b), Finset.HasAntidiagonal.mem_antidiagonal.mpr hab,
            Prod.ext ha.symm hb.symm⟩
        · rw [if_neg h2, mul_zero]
      · rw [if_neg h1, zero_mul]
  · rw [if_neg hd, PowerSeries.coeff_mul]
    symm
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [coeff_expandPS, coeff_expandPS]
    by_cases h1 : s ∣ p.1
    · have h2 : ¬ s ∣ p.2 := by
        intro h2
        apply hd
        rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hp]
        exact dvd_add h1 h2
      rw [if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]

private lemma expandPS_pow (s : ℕ) (hs : 0 < s) (f : PowerSeries (ZMod 2)) (m : ℕ) :
    expandPS s (f ^ m) = (expandPS s f) ^ m := by
  induction m with
  | zero => simp [expandPS_one s hs]
  | succ m ih => rw [pow_succ, pow_succ, expandPS_mul s hs, ih]

private lemma expandPS_comp (r s : ℕ) (hs : 0 < s) (f : PowerSeries (ZMod 2)) :
    expandPS s (expandPS r f) = expandPS (r * s) f := by
  apply PowerSeries.ext
  intro n
  rw [coeff_expandPS, coeff_expandPS, coeff_expandPS]
  by_cases h1 : s ∣ n
  · rw [if_pos h1]
    by_cases h2 : r ∣ n / s
    · rw [if_pos h2]
      have h12 : r * s ∣ n := by
        obtain ⟨a, ha⟩ := h1
        obtain ⟨b, hb⟩ := h2
        rw [ha, Nat.mul_div_cancel_left a hs] at hb
        exact ⟨b, by rw [ha, hb]; ring⟩
      rw [if_pos h12, Nat.div_div_eq_div_mul, mul_comm s r]
    · rw [if_neg h2]
      have hnot : ¬ r * s ∣ n := by
        intro h12
        apply h2
        obtain ⟨c, hc⟩ := h12
        refine ⟨c, ?_⟩
        have : n = s * (r * c) := by rw [hc]; ring
        rw [this, Nat.mul_div_cancel_left _ hs]
      rw [if_neg hnot]
  · rw [if_neg h1]
    have hnot : ¬ r * s ∣ n := fun h => h1 (dvd_of_mul_left_dvd h)
    rw [if_neg hnot]

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> rfl

private lemma zmod2_mul_self (a : ZMod 2) : a * a = a := by
  fin_cases a <;> rfl

private lemma pow_two_eq_expandPS (f : PowerSeries (ZMod 2)) : f ^ 2 = expandPS 2 f := by
  apply PowerSeries.ext
  intro n
  rw [sq, PowerSeries.coeff_mul, coeff_expandPS]
  let S := Finset.HasAntidiagonal.antidiagonal n
  let Slt := S.filter (fun p => p.1 < p.2)
  let Sgt := S.filter (fun p => p.2 < p.1)
  let Seq := S.filter (fun p => p.1 = p.2)
  have hpart : S = (Slt ∪ Sgt) ∪ Seq := by
    ext p
    simp only [Slt, Sgt, Seq, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hp
      rcases lt_trichotomy p.1 p.2 with h | h | h
      · exact Or.inl (Or.inl ⟨hp, h⟩)
      · exact Or.inr ⟨hp, h⟩
      · exact Or.inl (Or.inr ⟨hp, h⟩)
    · rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
  have hd1 : Disjoint Slt Sgt := Finset.disjoint_left.mpr fun p h1 h2 => by
    simp only [Slt, Sgt, Finset.mem_filter] at h1 h2; omega
  have hd2 : Disjoint (Slt ∪ Sgt) Seq := Finset.disjoint_left.mpr fun p h1 h2 => by
    simp only [Slt, Sgt, Seq, Finset.mem_union, Finset.mem_filter] at h1 h2
    rcases h1 with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  change (∑ p ∈ S, f.coeff p.1 * f.coeff p.2) = _
  rw [hpart, Finset.sum_union hd2, Finset.sum_union hd1]
  have hswap : (∑ p ∈ Sgt, f.coeff p.1 * f.coeff p.2) = ∑ p ∈ Slt, f.coeff p.1 * f.coeff p.2 := by
    refine Finset.sum_nbij Prod.swap ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Sgt, Slt, S, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal,
        Prod.fst_swap, Prod.snd_swap] at hp ⊢
      exact ⟨by omega, hp.2⟩
    · intro p₁ _ p₂ _ h
      exact Prod.swap_injective h
    · intro p hp
      refine ⟨p.swap, ?_, by simp⟩
      simp only [Finset.mem_coe, Sgt, Slt, S, Finset.mem_filter,
        Finset.HasAntidiagonal.mem_antidiagonal, Prod.fst_swap, Prod.snd_swap] at hp ⊢
      exact ⟨by omega, hp.2⟩
    · intro p _
      simp [mul_comm]
  rw [hswap, zmod2_add_self, zero_add]
  by_cases h2 : 2 ∣ n
  · rw [if_pos h2]
    obtain ⟨q, rfl⟩ := h2
    rw [Nat.mul_div_cancel_left q (by omega)]
    have hseq : Seq = {(q, q)} := by
      ext p
      simp only [Seq, S, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal,
        Finset.mem_singleton, Prod.ext_iff]
      omega
    rw [hseq, Finset.sum_singleton, zmod2_mul_self]
  · rw [if_neg h2]
    have hseq : Seq = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      simp only [Seq, S, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hp
      exact h2 ⟨p.1, by omega⟩
    rw [hseq, Finset.sum_empty]

private lemma pow_two_pow_eq_expandPS (f : PowerSeries (ZMod 2)) (r : ℕ) :
    f ^ (2 ^ r) = expandPS (2 ^ r) f := by
  induction r with
  | zero =>
    apply PowerSeries.ext
    intro n
    simp [expandPS]
  | succ r ih =>
    rw [pow_succ, pow_mul, ih, pow_two_eq_expandPS, expandPS_comp (2 ^ r) 2 (by omega)]

/- ### Section B: the mod-nine certificate -/

/-- The conclusion shape: `sqrt X` is dominated by the number of even partition values up to `X`
in the progression `r` modulo `t`. -/
private def bound (t r : ℕ) : Prop :=
  (fun X : ℝ => Real.sqrt X) =O[atTop]
    (fun X : ℝ => ({n : ℕ | (n:ℝ) ≤ X ∧ n ≡ r [MOD t] ∧ Even (Nat.partitionNumber n)}.ncard : ℝ))

/-- The quadratic form of `pentNat_iff_int` versus generalized pentagonal numbers. -/
private lemma exists_pentagonal_iff (d : ℕ) :
    (∃ k : ℤ, k * (3 * k + 1) = 2 * (d : ℤ)) ↔ ∃ j : ℤ, pentagonal j = d := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨-k, ?_⟩
    have h := two_mul_natCast_pentagonal (-k)
    have h3 : (-k) * (3 * (-k) - 1) = k * (3 * k + 1) := by ring
    rw [h3, hk] at h
    have hh : (pentagonal (-k) : ℤ) = (d : ℤ) := by omega
    exact_mod_cast hh
  · rintro ⟨j, hj⟩
    refine ⟨-j, ?_⟩
    have h := two_mul_natCast_pentagonal j
    have h3 : (-j) * (3 * (-j) + 1) = j * (3 * j - 1) := by ring
    rw [h3, ← h, hj]

/-- Triangular numbers are `0, 1, 3` or `6` modulo nine. -/
private lemma tri_zmod9 (m : ℕ) :
    ((m * (m + 1) / 2 : ℕ) : ZMod 9) = 0 ∨ ((m * (m + 1) / 2 : ℕ) : ZMod 9) = 1 ∨
      ((m * (m + 1) / 2 : ℕ) : ZMod 9) = 3 ∨ ((m * (m + 1) / 2 : ℕ) : ZMod 9) = 6 := by
  have h2dvd : 2 ∣ m * (m + 1) := by
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (2 * k + 1), by ring⟩
    · exact ⟨(2 * k + 1) * (k + 1), by ring⟩
  have h2 : 2 * (m * (m + 1) / 2) = m * (m + 1) := by
    rw [Nat.mul_comm]
    exact Nat.div_mul_cancel h2dvd
  have hZ : ((m * (m + 1) / 2 : ℕ) : ZMod 9) = 5 * ((m : ZMod 9) * ((m : ZMod 9) + 1)) := by
    have hc : (2 : ZMod 9) * ((m * (m + 1) / 2 : ℕ) : ZMod 9) =
        (m : ZMod 9) * ((m : ZMod 9) + 1) := by
      have h3 : ((2 * (m * (m + 1) / 2) : ℕ) : ZMod 9) = ((m * (m + 1) : ℕ) : ZMod 9) := by
        rw [h2]
      push_cast at h3
      exact h3
    have h5 : (5 : ZMod 9) * (2 : ZMod 9) = 1 := by decide
    calc ((m * (m + 1) / 2 : ℕ) : ZMod 9)
        = ((5 : ZMod 9) * 2) * ((m * (m + 1) / 2 : ℕ) : ZMod 9) := by rw [h5, one_mul]
      _ = 5 * ((2 : ZMod 9) * ((m * (m + 1) / 2 : ℕ) : ZMod 9)) := by ring
      _ = 5 * ((m : ZMod 9) * ((m : ZMod 9) + 1)) := by rw [hc]
  rw [hZ]
  have hcheck : ∀ x : ZMod 9, 5 * (x * (x + 1)) = 0 ∨ 5 * (x * (x + 1)) = 1 ∨
      5 * (x * (x + 1)) = 3 ∨ 5 * (x * (x + 1)) = 6 := by decide
  exact hcheck (m : ZMod 9)

/-- `T a + 4 T b` is never `2` modulo nine. -/
private lemma no_shift_two (a b : ℕ) :
    (a * (a + 1) / 2 + 4 * (b * (b + 1) / 2)) % 9 ≠ 2 := by
  intro h
  have hZ : ((a * (a + 1) / 2 + 4 * (b * (b + 1) / 2) : ℕ) : ZMod 9) = 2 := by
    have h9 : ((a * (a + 1) / 2 + 4 * (b * (b + 1) / 2) : ℕ) : ZMod 9) = ((2 : ℕ) : ZMod 9) := by
      rw [ZMod.natCast_eq_natCast_iff']
      simpa using h
    simpa using h9
  push_cast at hZ
  rcases tri_zmod9 a with h1 | h1 | h1 | h1 <;> rcases tri_zmod9 b with h2 | h2 | h2 | h2 <;>
    rw [h1, h2] at hZ <;> revert hZ <;> decide

/-- The Euler pentagonal series modulo two is the pentagonal indicator. -/
private lemma eulerPS_eq_pentagonalSeries (n : ℕ) :
    eulerPS.coeff n = (pentagonalSeries (ZMod 2)).coeff n := by
  have hiff : (∃ i : ℕ, pentNat i = n) ↔ (∃ j : ℤ, pentagonal j = n) :=
    (pentNat_iff_int n).trans (exists_pentagonal_iff n)
  have hneg : (-1 : ZMod 2) = 1 := by decide
  simp only [eulerPS, pentagonalSeries, PowerSeries.coeff_mk]
  by_cases h : ∃ i : ℕ, pentNat i = n
  · obtain ⟨j, hj⟩ := hiff.mp h
    rw [if_pos h, dif_pos ⟨j, hj⟩, Int.cast_negOnePow, hneg, one_zpow]
  · have h' : ¬ ∃ j : ℤ, pentagonal j = n := fun hh => h (hiff.mpr hh)
    rw [if_neg h, dif_neg h']

private lemma coeff_expand_eq (n : ℕ) :
    (PowerSeries.expand 16 (by decide) (pentagonalSeries (ZMod 2))).coeff n =
      (expandPS 16 eulerPS).coeff n := by
  rw [PowerSeries.coeff_expand, coeff_expandPS]
  split_ifs with h
  · exact (eulerPS_eq_pentagonalSeries _).symm
  · rfl

private lemma triPS_coeff_ne (i : ℕ) (h : triPS.coeff i ≠ 0) :
    ∃ m : ℕ, m * (m + 1) / 2 = i := by
  by_contra hc
  exact h (by simp [triPS, PowerSeries.coeff_mk, hc])

private lemma expandPS_coeff_ne (j : ℕ) (h : (expandPS 4 triPS).coeff j ≠ 0) :
    ∃ m : ℕ, 4 * (m * (m + 1) / 2) = j := by
  by_cases h4 : 4 ∣ j
  · rw [coeff_expandPS, if_pos h4] at h
    obtain ⟨m, hm⟩ := triPS_coeff_ne (j / 4) h
    exact ⟨m, by rw [hm, Nat.mul_comm, Nat.div_mul_cancel h4]⟩
  · rw [coeff_expandPS, if_neg h4] at h
    exact absurd rfl h

private lemma tri_conv_coeff_zero (n : ℕ) (hn : n % 9 = 2) :
    (triPS * expandPS 4 triPS).coeff n = 0 := by
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  have hsum : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  by_cases h1 : triPS.coeff p.1 = 0
  · rw [h1, zero_mul]
  · obtain ⟨a, ha⟩ := triPS_coeff_ne p.1 h1
    by_cases h2 : (expandPS 4 triPS).coeff p.2 = 0
    · rw [h2, mul_zero]
    · obtain ⟨b, hb⟩ := expandPS_coeff_ne p.2 h2
      exact absurd (by rw [← hsum, ← ha, ← hb] at hn; exact hn) (no_shift_two a b)

/-- The base certificate: the sixteenth dilation of the Euler series times the partition series
has zero coefficients at every index congruent to two modulo nine. -/
theorem certificate (n : ℕ) (hn : n % 9 = 2) :
    coeff n (PowerSeries.expand 16 (by decide) (pentagonalSeries (ZMod 2)) *
      (PowerSeries.mk fun i => (Nat.partitionNumber i : ZMod 2))) = 0 := by
  have hprod : coeff n (PowerSeries.expand 16 (by decide) (pentagonalSeries (ZMod 2)) *
      (PowerSeries.mk fun i => (Nat.partitionNumber i : ZMod 2))) =
      coeff n (expandPS 16 eulerPS * partPS) := by
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    exact Finset.sum_congr rfl fun p _ => by rw [coeff_expand_eq p.1]; rfl
  rw [hprod]
  have h16 : expandPS 16 eulerPS = eulerPS ^ 16 := by
    have h : (16 : ℕ) = 2 ^ 4 := by norm_num
    rw [h]
    exact (pow_two_pow_eq_expandPS eulerPS 4).symm
  have hstep : expandPS 16 eulerPS * partPS = triPS * expandPS 4 triPS := by
    rw [h16]
    have hsplit : eulerPS ^ 16 * partPS = eulerPS ^ 15 := by
      calc eulerPS ^ 16 * partPS = eulerPS ^ 15 * (eulerPS * partPS) := by ring
        _ = eulerPS ^ 15 * 1 := by rw [mul_comm eulerPS partPS, partPS_mul_eulerPS]
        _ = eulerPS ^ 15 := by ring
    rw [hsplit]
    have h4 : (eulerPS ^ 3) ^ 4 = expandPS 4 (eulerPS ^ 3) := by
      have h : (4 : ℕ) = 2 ^ 2 := by norm_num
      rw [h]
      exact pow_two_pow_eq_expandPS (eulerPS ^ 3) 2
    have hEq : triPS * expandPS 4 triPS = eulerPS ^ 15 := by
      rw [← eulerPS_cube_eq_triPS, ← h4]
      ring
    exact hEq.symm
  rw [hstep]
  exact tri_conv_coeff_zero n hn

private lemma pentagonWindow (k j : ℕ) (hj : j ≤ k) (z : ℤ) :
    pentagonal z ≤ pentagonal (-(k:ℤ))+j ↔ -(k:ℤ) ≤ z ∧ z ≤ (k:ℤ) := by
  have hk : 0 ≤ (k:ℤ) := by positivity
  have e := two_mul_natCast_pentagonal_neg (k:ℤ)
  have f := two_mul_natCast_pentagonal ((k:ℤ)+1)
  have gap : pentagonal (-(k:ℤ))+j < pentagonal ((k:ℤ)+1) := by
    zify [Nat.cast_add] at hj ⊢
    nlinarith
  have direct : pentagonal (k:ℤ) ≤ pentagonal (-(k:ℤ)) := by
    rcases hk.eq_or_lt with h | h
    · simp [← h]
    · exact (pentagonal_lt_pentagonal_neg h).le
  constructor
  · intro h
    constructor
    · by_contra! hl
      have step : z ≤ -((k:ℤ)+1) := by omega
      have anti := pentagonal_strictAntiOn.antitoneOn (show z ∈ Set.Iic 0 by simpa using (by omega : z ≤ 0))
        (show -((k:ℤ)+1) ∈ Set.Iic 0 by simp) step
      have g := pentagonal_lt_pentagonal_neg (show 0 < (k:ℤ)+1 by omega)
      omega
    · by_contra! hh
      have step : (k:ℤ)+1 ≤ z := by omega
      have inc := pentagonal_strictMonoOn.monotoneOn (show (k:ℤ)+1 ∈ Set.Ici 0 by change 0 ≤ (k:ℤ)+1; omega)
        (show z ∈ Set.Ici 0 by simpa using (by omega : 0 ≤ z)) step
      omega
  · rintro ⟨h1,h2⟩
    by_cases hz : 0 ≤ z
    · have inc := pentagonal_strictMonoOn.monotoneOn hz hk h2
      omega
    · have dec := pentagonal_strictAntiOn.antitoneOn (show -(k:ℤ) ≤ 0 by omega)
        (show z ≤ 0 by omega) h1
      omega

private lemma pentOne (z : ℤ) :
    coeff (pentagonal z) (pentagonalSeries (ZMod 2)) = 1 := by
  have nz : coeff (pentagonal z) (pentagonalSeries (ZMod 2)) ≠ 0 := by simp
  exact (show ∀ a : ZMod 2, a ≠ 0 → a = 1 by decide) _ nz

set_option maxHeartbeats 1400000 in
private lemma witnessAt (d r k j : ℕ) (hd : 0 < d) (hr : r < d) (hj : j ≤ k)
    (hn : coeff (d*(pentagonal (-(k:ℤ))+j)+r)
      (expand d hd.ne' (pentagonalSeries (ZMod 2)) *
      (PowerSeries.mk fun i => (Nat.partitionNumber i : ZMod 2))) = 0) :
    ∃ z ∈ Finset.Icc (-(k:ℤ)) (k:ℤ),
      Even (Nat.partitionNumber (d*(pentagonal (-(k:ℤ))+j)+r-d*pentagonal z)) := by
  classical
  let N := d*(pentagonal (-(k:ℤ))+j)+r
  let D := expand d hd.ne' (pentagonalSeries (ZMod 2))
  let S := (Finset.Icc (-(k:ℤ)) (k:ℤ)).image (fun z => d*pentagonal z)
  have sub : S ⊆ Finset.range (N+1) := by
    intro a ha
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp ha
    have h := (pentagonWindow k j hj z).mpr (Finset.mem_Icc.mp hz)
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.mul_le_mul_left d h).trans (Nat.le_add_right _ _)))
  have inS : ∀ a ∈ S, coeff a D = 1 := by
    intro a ha
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp ha
    simp [D]
  have outS : ∀ a ∈ Finset.range (N+1), a ∉ S → coeff a D = 0 := by
    intro a ha hnot
    change coeff a (expand d _ _) = 0
    rw [coeff_expand]
    split_ifs with hd
    · apply coeff_pentagonalSeries_eq_zero (ZMod 2)
      rintro ⟨z,hz⟩
      apply hnot
      have hx := Nat.mul_div_cancel' hd
      have bound := Finset.mem_range.mp ha
      dsimp [N] at bound
      have eq : d*pentagonal z = a := by rw [hz]; exact hx
      have ple : pentagonal z ≤ pentagonal (-(k:ℤ))+j := by
        by_contra! h
        have lb := Nat.mul_le_mul_left d h
        rw [Nat.mul_succ] at lb
        omega
      exact Finset.mem_image.mpr ⟨z,Finset.mem_Icc.mpr ((pentagonWindow k j hj z).mp ple),eq⟩
    · rfl
  have count : S.card = 2*k+1 := by
    dsimp only [S]
    rw [Finset.card_image_of_injective _ (fun _ _ h => pentagonal_injective (Nat.eq_of_mul_eq_mul_left hd h)), Int.card_Icc]
    omega
  have identity := hn
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at identity
  simp only [PowerSeries.coeff_mk] at identity
  change ∑ a ∈ Finset.range (N+1), coeff a D * (Nat.partitionNumber (N-a) : ZMod 2) = 0 at identity
  rw [← Finset.sum_subset sub (fun a ha hnot => by rw [outS a ha hnot,zero_mul])] at identity
  by_contra! bad
  have all : ∀ a ∈ S, coeff a D * (Nat.partitionNumber (N-a) : ZMod 2) = 1 := by
    intro a ha
    rw [inS a ha,one_mul]
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp ha
    have odd := bad z hz
    apply (ZMod.natCast_eq_natCast_iff _ 1 2).mpr
    change _ % 2 = 1 % 2
    simpa [Nat.odd_iff, N] using (Nat.not_even_iff_odd.mp odd)
  rw [Finset.sum_congr rfl all,Finset.sum_const,nsmul_one,count] at identity
  have divides : 2 ∣ 2*k+1 := (ZMod.natCast_eq_zero_iff _ _).mp identity
  omega

private lemma genericLayerBound (d m K k j r : ℕ) (hd : 0 < d)
    (hk : k < (m+1)*K) (hj : j ≤ k) (hr : r < d) :
    d*(pentagonal (-(k:ℤ))+j)+r < (2*d*(m+1)*K)^2 := by
  have gp : pentagonal (-(k:ℤ))+j+1 ≤ 4*(k+1)^2 := by
    have g := two_mul_natCast_pentagonal_neg (k:ℤ)
    zify [Nat.cast_mul,Nat.cast_add,Nat.cast_pow] at hj ⊢
    nlinarith [sq_nonneg (k:ℤ)]
  have d2 : d ≤ d*d := Nat.le_mul_of_pos_left d hd
  have sq := Nat.pow_le_pow_left (show k+1 ≤ (m+1)*K by omega) 2
  calc
    d*(pentagonal (-(k:ℤ))+j)+r < d*(pentagonal (-(k:ℤ))+j+1) := by rw [Nat.mul_succ]; omega
    _ ≤ d*(4*(k+1)^2) := Nat.mul_le_mul_left _ gp
    _ ≤ (d*d)*(4*(((m+1)*K)^2)) := Nat.mul_le_mul d2 (Nat.mul_le_mul_left 4 sq)
    _ = (2*d*(m+1)*K)^2 := by ring

/-- Bounded gaps between zero coefficients in one progression imply a square-root
lower count of even partition values in that progression. -/
theorem boundedGapCount (d r m K : ℕ) (hd : 0 < d) (hr : r < d) (hm : 0 < m) (hK : 0 < K)
    (cover : ∀ B : ℕ, ∃ s < m, coeff (d*(B+s)+r)
      (expand d hd.ne' (pentagonalSeries (ZMod 2)) *
        (PowerSeries.mk fun i => (Nat.partitionNumber i : ZMod 2))) = 0) :
    K ≤ (2*(m+1)+1) * ((Finset.range ((2*d*(m+1)*K)^2)).filter
      (fun u => u%d = r ∧ Even u.partitionNumber)).card := by
  classical
  choose s hs hz using cover
  let k (a : ℕ) := m*K+a
  let base (a b : ℕ) := pentagonal (-(↑(k a):ℤ))+m*b
  let j (a b : ℕ) := m*b+s (base a b)
  let f (p : ℕ × ℕ) := d*(pentagonal (-(↑(k p.1):ℤ))+j p.1 p.2)+r
  let E := (Finset.range ((2*d*(m+1)*K)^2)).filter (fun u => u%d=r ∧ Even u.partitionNumber)
  let Z := Finset.Icc (-(↑((m+1)*K):ℤ)) (↑((m+1)*K):ℤ)
  let domain := (Finset.range K).product (Finset.range K)
  let grid := domain.image f
  let pairs := (E.product Z).image (fun p : ℕ × ℤ => p.1+d*pentagonal p.2)
  have jl (a b : ℕ) (hb : b < K) : j a b ≤ k a := by
    have h := Nat.mul_le_mul_left m (show b+1 ≤ K by omega)
    rw [Nat.mul_succ] at h
    have h0 := hs (base a b)
    dsimp [k,j]; omega
  have kl (a : ℕ) (ha : a < K) : k a < (m+1)*K := by dsimp [k]; rw [Nat.succ_mul]; omega
  have getB (a b : ℕ) : j a b / m = b := by
    dsimp [j]
    rw [add_comm, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt (hs _),zero_add]
  have inject : Set.InjOn f (domain : Set (ℕ × ℕ)) := by
    rintro ⟨a,b⟩ hab ⟨c,e⟩ hce eq
    obtain ⟨_,hb⟩ := Finset.mem_product.mp hab
    obtain ⟨_,he⟩ := Finset.mem_product.mp hce
    have jb := jl a b (Finset.mem_range.mp hb)
    have je := jl c e (Finset.mem_range.mp he)
    change d*(_+j a b)+r = d*(_+j c e)+r at eq
    have eq' : pentagonal (-(↑(k a):ℤ))+j a b = pentagonal (-(↑(k c):ℤ))+j c e :=
      Nat.eq_of_mul_eq_mul_left hd (Nat.add_right_cancel eq)
    have h₁ := ((pentagonWindow (k a) (j a b) jb (-(↑(k c):ℤ))).mp (by omega)).1
    have h₂ := ((pentagonWindow (k c) (j c e) je (-(↑(k a):ℤ))).mp (by omega)).1
    have kk : k a = k c := by omega
    have ac : a = c := by dsimp [k] at kk; omega
    subst c
    have jj : j a b = j a e := by omega
    exact Prod.ext rfl (by rw [← getB a b,← getB a e,jj])
  have sub : grid ⊆ pairs := by
    intro u hu
    obtain ⟨⟨a,b⟩,hp,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hp
    have kval := kl a (Finset.mem_range.mp ha)
    have jval := jl a b (Finset.mem_range.mp hb)
    have h0 := hz (base a b)
    have hzero : coeff (d*(pentagonal (-(↑(k a):ℤ))+j a b)+r)
        (expand d hd.ne' (pentagonalSeries (ZMod 2)) *
        (PowerSeries.mk fun i => (Nat.partitionNumber i : ZMod 2))) = 0 := by
      simpa [base,j,add_assoc] using h0
    obtain ⟨z,hz',he⟩ := witnessAt d r (k a) (j a b) hd hr jval hzero
    let v := f (a,b) - d*pentagonal z
    have bound := genericLayerBound d m K (k a) (j a b) r hd kval jval hr
    have pw := (pentagonWindow (k a) (j a b) jval z).mpr (Finset.mem_Icc.mp hz')
    have diff : v + d*pentagonal z = f (a,b) := by
      exact Nat.sub_add_cancel ((Nat.mul_le_mul_left d pw).trans (Nat.le_add_right _ r))
    have vm : v%d = r := by
      have e := congrArg (fun u : ℕ => u%d) diff
      simpa [f, Nat.mul_add_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr] using e
    have vE : v ∈ E := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (lt_of_le_of_lt (Nat.sub_le _ _) bound),vm,he⟩
    have zZ : z ∈ Z := by
      obtain ⟨lb,ub⟩ := Finset.mem_Icc.mp hz'
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    exact Finset.mem_image.mpr ⟨(v,z),Finset.mem_product.mpr ⟨vE,zZ⟩,diff⟩
  have gridcard : grid.card = K*K := (Finset.card_image_of_injOn inject).trans
    ((Finset.card_product (Finset.range K) (Finset.range K)).trans (by simp))
  have zcard : Z.card = 2*((m+1)*K)+1 := by dsimp only [Z]; rw [Int.card_Icc]; omega
  have pc : pairs.card ≤ E.card*(2*((m+1)*K)+1) := Finset.card_image_le.trans_eq
    ((Finset.card_product E Z).trans (by rw [zcard]))
  have total := (Finset.card_le_card sub).trans pc
  rw [gridcard] at total
  have inz : 2*((m+1)*K)+1 ≤ (2*(m+1)+1)*K := by
    calc 2*((m+1)*K)+1 ≤ 2*((m+1)*K)+K := Nat.add_le_add_left hK _
         _ = (2*(m+1)+1)*K := by ring
  have mul := total.trans (Nat.mul_le_mul_left E.card inz)
  rw [show E.card*((2*(m+1)+1)*K) = K*((2*(m+1)+1)*E.card) by ring] at mul
  exact Nat.le_of_mul_le_mul_left mul hK

open Real Asymptotics in
private lemma squareToReal (r d C Q : ℕ) (hC : 0 < C)
    (count : ∀ K : ℕ, 0 < K → K ≤ Q * ((Finset.range ((C*K)^2)).filter
       (fun u => u%d = r%d ∧ Even u.partitionNumber)).card) :
    (fun X : ℝ => Real.sqrt X) =O[atTop]
      (fun X : ℝ => ({n : ℕ | (n:ℝ) ≤ X ∧ n ≡ r [MOD d] ∧ Even (Nat.partitionNumber n)}.ncard : ℝ)) := by
  classical
  have cpos : 0 < (C:ℝ) := by exact_mod_cast hC
  refine Asymptotics.IsBigO.of_bound (2*(C:ℝ)*Q) ?_
  filter_upwards [eventually_ge_atTop ((C:ℝ)^2)] with X hX
  let K := ⌊Real.sqrt X / C⌋₊
  have hs0 := Real.sqrt_nonneg X
  have hs := Real.sq_sqrt (show 0 ≤ X by nlinarith [sq_nonneg (C:ℝ)])
  have hsc : (C:ℝ) ≤ Real.sqrt X := by simpa [abs_of_pos cpos] using Real.sqrt_le_sqrt hX
  have hK : 0 < K := by
    apply (show 1 ≤ K → 0 < K from id)
    apply Nat.le_floor
    rw [Nat.cast_one,le_div_iff₀ cpos,one_mul]
    exact hsc
  have hk1 : (K:ℝ) ≤ Real.sqrt X / C := Nat.floor_le (by positivity)
  have hk2 : Real.sqrt X / C < (K:ℝ)+1 := Nat.lt_floor_add_one _
  have b := (le_div_iff₀ cpos).mp hk1
  have upper := (div_lt_iff₀ cpos).mp hk2
  have bound : ((C:ℝ)*K)^2 ≤ X := by
    have hmul := mul_self_le_mul_self (show 0 ≤ (K:ℝ)*C by positivity) b
    nlinarith
  let S : Set ℕ := {n : ℕ | (n:ℝ) ≤ X ∧ n ≡ r [MOD d] ∧ Even (Nat.partitionNumber n)}
  let A := (Finset.range ((C*K)^2)).filter (fun u => u%d = r%d ∧ Even u.partitionNumber)
  have fin : S.Finite := (Set.finite_Iic ⌊X⌋₊).subset (fun u hu => Nat.le_floor hu.1)
  have hcount : A.card ≤ S.ncard := by
    rw [Set.ncard_eq_toFinset_card S fin]
    apply Finset.card_le_card
    intro u hu
    obtain ⟨hl,hm,he⟩ := Finset.mem_filter.mp hu
    have hu' : u ≤ (C*K)^2 := le_of_lt (Finset.mem_range.mp hl)
    have hur : (u:ℝ) ≤ ((C:ℝ)*K)^2 := by exact_mod_cast hu'
    exact fin.mem_toFinset.mpr ⟨hur.trans bound,hm,he⟩
  have hkn := (count K hK).trans (Nat.mul_le_mul_left Q hcount)
  have hkr : (K:ℝ) ≤ (Q:ℝ)*(S.ncard:ℝ) := by exact_mod_cast hkn
  have one : (1:ℝ) ≤ (K:ℝ) := by exact_mod_cast hK
  change ‖Real.sqrt X‖ ≤ 2*(C:ℝ)*Q * ‖(S.ncard:ℝ)‖
  rw [Real.norm_of_nonneg hs0,Real.norm_of_nonneg (Nat.cast_nonneg _)]
  nlinarith [mul_le_mul_of_nonneg_left hkr (by positivity : 0 ≤ 2*(C:ℝ)),
    mul_le_mul_of_nonneg_right one cpos.le]

open Asymptotics in
theorem boundedGapReal (d r m : ℕ) (hd : 0 < d) (hr : r < d) (hm : 0 < m)
    (cover : ∀ B : ℕ, ∃ s < m, coeff (d*(B+s)+r)
      (expand d hd.ne' (pentagonalSeries (ZMod 2)) *
        (PowerSeries.mk fun i => (Nat.partitionNumber i : ZMod 2))) = 0) :
    (fun X : ℝ => Real.sqrt X) =O[atTop]
      (fun X : ℝ => ({n : ℕ | (n:ℝ) ≤ X ∧ n ≡ r [MOD d] ∧ Even (Nat.partitionNumber n)}.ncard : ℝ)) := by
  apply squareToReal r d (2*d*(m+1)) (2*(m+1)+1) (by positivity)
  rw [Nat.mod_eq_of_lt hr]
  exact fun K hK => boundedGapCount d r m K hd hr hm hK cover
open Asymptotics in
theorem sixteen_of_certificate (r : ℕ) : bound 16 r := by
  have key := boundedGapReal 16 (r%16) 9 (by decide) (Nat.mod_lt _ (by decide)) (by decide) (by
    intro B
    refine ⟨(4*(11-((16*B+r%16)%9)))%9,Nat.mod_lt _ (by decide),certificate _ ?_⟩
    omega)
  simpa [Nat.ModEq, bound] using key

private lemma restrictModulus (r d M : ℕ) (hd : d ∣ M)
    (h : (fun X : ℝ => Real.sqrt X) =O[atTop]
      (fun X : ℝ => ({n : ℕ | (n:ℝ) ≤ X ∧ n ≡ r [MOD M] ∧ Even (Nat.partitionNumber n)}.ncard : ℝ))) :
    (fun X : ℝ => Real.sqrt X) =O[atTop]
      (fun X : ℝ => ({n : ℕ | (n:ℝ) ≤ X ∧ n ≡ r [MOD d] ∧ Even (Nat.partitionNumber n)}.ncard : ℝ)) := by
  apply h.trans
  refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun X => ?_)
  let S (t : ℕ) : Set ℕ := {n : ℕ | (n:ℝ) ≤ X ∧ n ≡ r [MOD t] ∧ Even (Nat.partitionNumber n)}
  have fs : (S d).Finite := (Set.finite_Iic ⌊X⌋₊).subset (fun u hu => Nat.le_floor hu.1)
  have hsub : S M ⊆ S d := fun _ a => ⟨a.1,a.2.1.of_dvd hd,a.2.2⟩
  change ‖((S M).ncard:ℝ)‖ ≤ 1*‖((S d).ncard:ℝ)‖
  rw [one_mul,Real.norm_of_nonneg (Nat.cast_nonneg _),Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast Set.ncard_le_ncard hsub fs


/- ### Section D: hypotheses and main theorem -/

/-- Refinement by the prime two: a progression modulo `t` (with `16 ∣ t`) spreads to `2 * t`. -/
def H1 : Prop :=
  ∀ t r : ℕ, 0 < t → 16 ∣ t →
    ((fun X : ℝ => Real.sqrt X) =O[atTop]
      (fun X : ℝ => ({n : ℕ | (n:ℝ) ≤ X ∧ n ≡ r [MOD t] ∧ Even (Nat.partitionNumber n)}.ncard : ℝ))) →
    ((fun X : ℝ => Real.sqrt X) =O[atTop]
      (fun X : ℝ =>
        ({n : ℕ | (n:ℝ) ≤ X ∧ n ≡ r [MOD t * 2] ∧ Even (Nat.partitionNumber n)}.ncard : ℝ)))

/-- Refinement by an odd prime: a progression modulo `t` (with `16 ∣ t`) spreads to `t * p`. -/
def H2 : Prop :=
  ∀ t p r : ℕ, 0 < t → 16 ∣ t → p.Prime → p ≠ 2 →
    ((fun X : ℝ => Real.sqrt X) =O[atTop]
      (fun X : ℝ => ({n : ℕ | (n:ℝ) ≤ X ∧ n ≡ r [MOD t] ∧ Even (Nat.partitionNumber n)}.ncard : ℝ))) →
    ((fun X : ℝ => Real.sqrt X) =O[atTop]
      (fun X : ℝ =>
        ({n : ℕ | (n:ℝ) ≤ X ∧ n ≡ r [MOD t * p] ∧ Even (Nat.partitionNumber n)}.ncard : ℝ)))

theorem main : H1 → H2 → type_of% @PartitionParity.ahlgren.even := by
  intro refineTwo refineOdd r t ht
  have lift : ∀ m : ℕ, 0 < m → bound (16 * m) r := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm
      by_cases h1 : m = 1
      · simpa [h1] using sixteen_of_certificate r
      let p := m.minFac
      have hp : p.Prime := Nat.minFac_prime h1
      have h2 := hp.two_le
      obtain ⟨a, ha⟩ := Nat.minFac_dvd m
      change m = p * a at ha
      have hapos : 0 < a := by
        by_contra! hh
        have az : a = 0 := by omega
        rw [az, Nat.mul_zero] at ha
        omega
      have halt : a < m := by
        rw [ha]
        have h := Nat.mul_le_mul_right a h2
        omega
      by_cases hp2 : p = 2
      · have z := refineTwo (16 * a) r (by positivity) (dvd_mul_right _ _) (ih a halt hapos)
        rwa [show (16 * a) * 2 = 16 * m by rw [ha, hp2]; ring] at z
      · have z := refineOdd (16 * a) p r (by positivity) (dvd_mul_right _ _) hp hp2 (ih a halt hapos)
        rwa [show (16 * a) * p = 16 * m by rw [ha]; ring] at z
  exact restrictModulus r t (16 * t) (dvd_mul_left _ _) (lift t ht)

end OMA.R_PartitionParity_ahlgren_even_R4
