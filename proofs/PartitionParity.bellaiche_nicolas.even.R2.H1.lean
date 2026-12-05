import OMAReductions.R_PartitionParity_bellaiche_nicolas_even_R2

/-!
Proof of `PartitionParity.bellaiche_nicolas.even.R2.H1` (Bellaïche–Nicolas 2016, §6, (6.9)).

We establish Euler's pentagonal number theorem and Jacobi's cube identity modulo 2 from a
self-contained finite Jacobi triple product polynomial identity, deduce the characteristic-2
convolution identity for `Δ^k` with `k = (4^t - 1) / 3` via Frobenius and `Nat.Partition.hasProd_genFun`,
and conclude the lower bound on even partition values by double counting over the odd-length
pentagonal intervals.
-/

namespace OMA.PartitionParityBellaicheNicolasEvenR2H1

open Finset Filter Real PowerSeries
open scoped Classical WithPiTopology

/- ### Section 1: Finite Jacobi triple product over `ℤ[q][z]` -/

private abbrev qk := Polynomial ℤ
private abbrev q2 := Polynomial qk
private noncomputable abbrev qVar : qk := Polynomial.X
private noncomputable abbrev zVar : q2 := Polynomial.X

private noncomputable def P (N : ℕ) : q2 :=
  ∏ k ∈ range N,
    ((1 + Polynomial.C (qVar ^ (2 * k + 1)) * zVar) *
      (zVar + Polynomial.C (qVar ^ (2 * k + 1))))

private noncomputable def qz : q2 →+* q2 :=
  Polynomial.eval₂RingHom Polynomial.C (Polynomial.C (qVar ^ 2) * zVar)

private lemma sigma_C (a : qk) : qz (Polynomial.C a) = Polynomial.C a := by
  simp [qz]

private lemma rb : qz zVar = Polynomial.C (qVar ^ 2) * zVar := by
  simp [qz, zVar]

private lemma q8 (f : q2) (r : ℕ) :
    (qz f).coeff r = qVar ^ (2 * r) * f.coeff r := by
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ ih₁ ih₂ =>
    rw [map_add, Polynomial.coeff_add, Polynomial.coeff_add, ih₁, ih₂, mul_add]
  | monomial n a =>
    have hmon : Polynomial.monomial n a = Polynomial.C a * zVar ^ n := by
      simp [zVar, Polynomial.C_mul_X_pow_eq_monomial]
    rw [hmon, map_mul, map_pow, sigma_C, rb, mul_pow, ← Polynomial.C_pow,
      ← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_C_mul_X_pow]
    split_ifs with h
    · subst h; rw [← pow_mul]; ring
    · simp

private lemma P_func_eq (N : ℕ) :
    (Polynomial.C qVar * zVar + Polynomial.C (qVar ^ (2 * N))) * qz (P N) =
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
      rw [prod_range_succ]
    rw [hP, map_mul, map_mul, map_add, map_add, map_one, map_mul, sigma_C, rb]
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
            (qz (P N) * ((1 + Polynomial.C (qVar ^ (2 * (N + 1) + 1)) * zVar) *
              (Polynomial.C qVar * (Polynomial.C qVar * zVar + Polynomial.C (qVar ^ (2 * N))))))
        = ((Polynomial.C qVar * zVar + Polynomial.C (qVar ^ (2 * (N + 1)))) * Polynomial.C qVar) *
            (1 + Polynomial.C (qVar ^ (2 * (N + 1) + 1)) * zVar) *
            ((Polynomial.C qVar * zVar + Polynomial.C (qVar ^ (2 * N))) * qz (P N)) := by ring
      _ = (Polynomial.C (qVar ^ 2) * (zVar + Polynomial.C (qVar ^ (2 * N + 1)))) *
            (1 + Polynomial.C (qVar ^ (2 * (N + 1) + 1)) * zVar) *
            (Polynomial.C (qVar ^ (2 * N)) * (1 + Polynomial.C (qVar ^ (2 * N + 1)) * zVar) * P N) := by
          rw [hq3, ih]
      _ = Polynomial.C (qVar ^ (2 * (N + 1))) *
            (1 + Polynomial.C (qVar ^ (2 * (N + 1) + 1)) * zVar) *
            (P N * ((1 + Polynomial.C (qVar ^ (2 * N + 1)) * zVar) *
              (zVar + Polynomial.C (qVar ^ (2 * N + 1))))) := by
          rw [hq4]; ring

private lemma qf (N : ℕ) : ∀ r : ℕ, 2 * N < r → (P N).coeff r = 0 := by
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
      rw [prod_range_succ]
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
      rw [prod_range_succ]
      have hsq : qVar ^ (2 * (2 * N + 1)) = qVar ^ (2 * N + 1) * qVar ^ (2 * N + 1) := by ring
      rw [hsq, map_add, map_one, map_mul]
      ring
    rw [hP, mul_add, mul_add, Polynomial.coeff_add, Polynomial.coeff_add]
    have h0 : (P N * Polynomial.C (qVar ^ (2 * N + 1))).coeff (2 * (N + 1)) = 0 := by
      rw [Polynomial.coeff_mul_C, qf N _ (by omega), zero_mul]
    have h1 : (P N * (Polynomial.C (1 + qVar ^ (2 * (2 * N + 1))) * zVar)).coeff (2 * (N + 1)) = 0 := by
      rw [mul_left_comm, Polynomial.coeff_C_mul, show 2 * (N + 1) = (2 * N + 1) + 1 by omega,
        Polynomial.coeff_mul_X, qf N _ (by omega), mul_zero]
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
    set a : qk := qVar ^ (2 * N + 1)
    set b : qk := 1 + qVar ^ (2 * (2 * N + 1))
    have hP : P (N + 1) = P N * (Polynomial.C a + Polynomial.C b * zVar + Polynomial.C a * zVar ^ 2) := by
      unfold P
      rw [prod_range_succ]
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
      · exact qf N _ (by omega)
    have hterm2 : (if 1 ≤ 2 * (N + 1) - r then (P N).coeff (2 * (N + 1) - r - 1) else 0) =
        if 1 ≤ r then (P N).coeff (r - 1) else 0 := by
      split_ifs with h1 h2
      · by_cases hle : r - 1 ≤ 2 * N
        · have heq : 2 * (N + 1) - r - 1 = 2 * N - (r - 1) := by omega
          rw [heq, ih (r - 1) hle]
        · rw [qf N (r - 1) (by omega), qf N _ (by omega)]
      · exact qf N _ (by omega)
      · exact (qf N _ (by omega)).symm
      · rfl
    have hterm3 : (if 2 ≤ 2 * (N + 1) - r then (P N).coeff (2 * (N + 1) - r - 2) else 0) =
        (P N).coeff r := by
      split_ifs with h2
      · have hle : r ≤ 2 * N := by omega
        have heq : 2 * (N + 1) - r - 2 = 2 * N - r := by omega
        rw [heq, ih r hle]
      · exact (qf N _ (by omega)).symm
    rw [hterm1, hterm2, hterm3]
    ring

private lemma ra (N m : ℕ) (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    (P N).coeff (N + m) * (1 - qVar ^ (2 * N + 2 * m)) =
      qVar ^ (2 * m - 1) * (1 - qVar ^ (2 * N - 2 * m + 2)) * (P N).coeff (N + m - 1) := by
  have hfe := congrArg (fun f : q2 => f.coeff (N + m)) (P_func_eq N)
  have hsucc : N + m = (N + m - 1) + 1 := by omega
  have hlhs : ((Polynomial.C qVar * zVar + Polynomial.C (qVar ^ (2 * N))) * qz (P N)).coeff (N + m) =
      qVar * (qVar ^ (2 * (N + m - 1)) * (P N).coeff (N + m - 1)) +
        qVar ^ (2 * N) * (qVar ^ (2 * (N + m)) * (P N).coeff (N + m)) := by
    rw [add_mul, Polynomial.coeff_add, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
      q8 (P N) (N + m),
      show (zVar * qz (P N)).coeff (N + m) = (qz (P N)).coeff (N + m - 1) by
        nth_rw 1 [hsucc]; rw [Polynomial.coeff_X_mul],
      q8 (P N) (N + m - 1)]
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

private lemma re (N t : ℕ) (ht : t ≤ N) :
    (P N).coeff (2 * N - t) * (∏ j ∈ range t, (1 - qVar ^ (2 * (j + 1)))) =
      qVar ^ ((N - t) ^ 2) * (∏ j ∈ range t, (1 - qVar ^ (4 * N - 2 * j))) := by
  induction t with
  | zero =>
    simpa using P_coeff_top N
  | succ t ih =>
    have ht' : t ≤ N := by omega
    have hrec := ra N (N - t) (by omega) (by omega)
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
    rw [prod_range_succ, prod_range_succ]
    calc qVar ^ (2 * (N - t) - 1) *
            ((P N).coeff (2 * N - (t + 1)) *
              ((∏ j ∈ range t, (1 - qVar ^ (2 * (j + 1)))) * (1 - qVar ^ (2 * (t + 1)))))
        = (qVar ^ (2 * (N - t) - 1) * (1 - qVar ^ (2 * (t + 1))) * (P N).coeff (2 * N - (t + 1))) *
            (∏ j ∈ range t, (1 - qVar ^ (2 * (j + 1)))) := by ring
      _ = ((P N).coeff (2 * N - t) * (1 - qVar ^ (4 * N - 2 * t))) *
            (∏ j ∈ range t, (1 - qVar ^ (2 * (j + 1)))) := by rw [← hrec]
      _ = ((P N).coeff (2 * N - t) * (∏ j ∈ range t, (1 - qVar ^ (2 * (j + 1))))) *
            (1 - qVar ^ (4 * N - 2 * t)) := by ring
      _ = (qVar ^ ((N - t) ^ 2) * (∏ j ∈ range t, (1 - qVar ^ (4 * N - 2 * j)))) *
            (1 - qVar ^ (4 * N - 2 * t)) := by rw [ih ht']
      _ = qVar ^ (2 * (N - t) - 1) *
            (qVar ^ ((N - (t + 1)) ^ 2) *
              ((∏ j ∈ range t, (1 - qVar ^ (4 * N - 2 * j))) *
                (1 - qVar ^ (4 * N - 2 * t)))) := by
          rw [hsq, pow_add]; ring

private lemma qh {ι : Type*} (s : Finset ι) (e : ι → ℕ) (n : ℕ)
    (he : ∀ i ∈ s, n < e i) (g : qk) :
    (g * ∏ i ∈ s, (1 - qVar ^ (e i))).coeff n = g.coeff n := by
  induction s using Finset.induction_on generalizing g with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, ← mul_assoc]
    have hrest : ∀ j ∈ s, n < e j := fun j hj => he j (mem_insert_of_mem hj)
    rw [ih hrest (g * (1 - qVar ^ e i)), mul_sub, mul_one, Polynomial.coeff_sub]
    have hgt : (g * qVar ^ e i).coeff n = 0 := by
      change (g * Polynomial.X ^ e i).coeff n = 0
      rw [Polynomial.coeff_mul_X_pow']
      rw [if_neg (not_le.mpr (he i (mem_insert_self i s)))]
    rw [hgt, sub_zero]

/-- Sharp coefficient matching for `(P N).coeff (N + k) * ∏_{j=1}^N (1 - q^{2j})`:
holds whenever either `m < k^2` or `m < 2 * (N - k + 1)`. -/
private lemma qo (N k m : ℕ) (hk : k ≤ N)
    (hcond : m < k ^ 2 ∨ m < 2 * (N - k + 1)) :
    ((P N).coeff (N + k) * (∏ j ∈ range N, (1 - qVar ^ (2 * (j + 1))))).coeff m =
      (qVar ^ (k ^ 2)).coeff m := by
  have hsplit : range N = range (N - k) ∪ Ico (N - k) N := by
    ext j; simp only [mem_range, mem_union, mem_Ico]; omega
  have hdisj : Disjoint (range (N - k)) (Ico (N - k) N) :=
    disjoint_left.mpr fun j hj1 hj2 => by
      simp only [mem_range, mem_Ico] at hj1 hj2; omega
  rw [hsplit, prod_union hdisj, ← mul_assoc]
  have hidx : N + k = 2 * N - (N - k) := by omega
  rw [hidx, re N (N - k) (by omega), show N - (N - k) = k by omega]
  rcases hcond with hksq | hsmall
  · have hmul0 : ∀ h : qk, (qVar ^ (k ^ 2) * h).coeff m = 0 := by
      intro h
      change (Polynomial.X ^ (k ^ 2) * h).coeff m = 0
      rw [Polynomial.coeff_X_pow_mul']
      rw [if_neg (not_le.mpr hksq)]
    rw [mul_assoc, hmul0]
    change 0 = (Polynomial.X ^ (k ^ 2) : qk).coeff m
    rw [Polynomial.coeff_X_pow, if_neg (by omega)]
  · rw [qh (Ico (N - k) N) (fun j => 2 * (j + 1)) m
      (fun j hj => by simp only [mem_Ico] at hj; omega)]
    rw [qh (range (N - k)) (fun j => 4 * N - 2 * j) m
      (fun j hj => by simp only [mem_range] at hj; omega)]

private lemma qn (N r m : ℕ) (hr : r ≤ 2 * N)
    (hcond : m < ((r : ℤ) - N).natAbs ^ 2 ∨ m < 2 * (N - ((r : ℤ) - N).natAbs + 1)) :
    ((P N).coeff r * (∏ j ∈ range N, (1 - qVar ^ (2 * (j + 1))))).coeff m =
      (qVar ^ (((r : ℤ) - N).natAbs ^ 2)).coeff m := by
  by_cases hle : N ≤ r
  · set k := r - N
    have hkr : r = N + k := by omega
    have habs : ((r : ℤ) - N).natAbs = k := by omega
    rw [habs] at hcond ⊢
    rw [hkr]
    exact qo N k m (by omega) hcond
  · set k := N - r
    have hkr : r = 2 * N - (N + k) := by omega
    have habs : ((r : ℤ) - N).natAbs = k := by omega
    rw [habs] at hcond ⊢
    rw [hkr, P_coeff_symm N (N + k) (by omega)]
    exact qo N k m (by omega) hcond

/- ### Section 2: Euler's pentagonal theorem and Jacobi's cube identity mod 2 -/

private def qa (i : ℕ) : ℕ :=
  if i % 2 = 0 then (i / 2) * (3 * (i / 2) + 1) / 2
  else ((i + 1) / 2) * (3 * ((i + 1) / 2) - 1) / 2

private lemma qd (j : ℕ) : 2 * qa (2 * j) = j * (3 * j + 1) := by
  have hev : 2 ∣ j * (3 * j + 1) := by
    rcases Nat.even_or_odd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨m * (3 * (m + m) + 1), by ring⟩
    · exact ⟨(2 * m + 1) * (3 * m + 2), by ring⟩
  unfold qa
  rw [if_pos (by omega), show 2 * j / 2 = j by omega]
  exact Nat.mul_div_cancel' hev

private lemma ql (j : ℕ) : 2 * qa (2 * j + 1) = (j + 1) * (3 * j + 2) := by
  have hev : 2 ∣ (j + 1) * (3 * j + 2) := by
    rcases Nat.even_or_odd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨(m + m + 1) * (3 * m + 1), by ring⟩
    · exact ⟨(m + 1) * (3 * (2 * m + 1) + 2), by ring⟩
  unfold qa
  rw [if_neg (by omega), show (2 * j + 1 + 1) / 2 = j + 1 by omega,
    show 3 * (j + 1) - 1 = 3 * j + 2 by omega]
  exact Nat.mul_div_cancel' hev

private lemma qv (j : ℕ) : qa (2 * j + 1) = qa (2 * j) + (2 * j + 1) := by
  have h1 := qd j
  have h2 := ql j
  nlinarith

private lemma rd (j : ℕ) : qa (2 * j + 2) = qa (2 * j + 1) + (j + 1) := by
  have h1 := ql j
  have h2 := qd (j + 1)
  rw [show 2 * (j + 1) = 2 * j + 2 by omega] at h2
  nlinarith

private lemma qe : StrictMono qa := by
  refine strictMono_nat_of_lt_succ fun i => ?_
  rcases Nat.even_or_odd i with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [show j + j = 2 * j by omega, qv]; omega
  · rw [show 2 * j + 1 + 1 = 2 * j + 2 by omega, rd]; omega

private lemma rc (i : ℕ) : i ≤ qa i :=
  qe.id_le i

private lemma pentNat_zero : qa 0 = 0 := by
  have h := qd 0
  simpa using h

private lemma qy (d : ℕ) :
    (∃ i : ℕ, qa i = d) ↔ ∃ k : ℤ, k * (3 * k + 1) = 2 * (d : ℤ) := by
  constructor
  · rintro ⟨i, rfl⟩
    rcases Nat.even_or_odd i with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · refine ⟨(j : ℤ), ?_⟩
      have h := qd j
      rw [show j + j = 2 * j by omega]
      exact_mod_cast h.symm
    · refine ⟨-((j + 1 : ℕ) : ℤ), ?_⟩
      have h := ql j
      have hz : ((j + 1) * (3 * j + 2) : ℤ) = 2 * (qa (2 * j + 1) : ℤ) := by
        exact_mod_cast h.symm
      push_cast at hz ⊢
      linarith
  · rintro ⟨k, hk⟩
    by_cases h0 : 0 ≤ k
    · lift k to ℕ using h0
      refine ⟨2 * k, ?_⟩
      have h := qd k
      have hk' : k * (3 * k + 1) = 2 * d := by exact_mod_cast hk
      omega
    · set j : ℕ := (-k).toNat - 1
      have hkj : k = -((j + 1 : ℕ) : ℤ) := by omega
      rw [hkj] at hk
      refine ⟨2 * j + 1, ?_⟩
      have h := ql j
      have hz : (2 * qa (2 * j + 1) : ℤ) = ((j + 1) * (3 * j + 2) : ℤ) := by
        exact_mod_cast h
      push_cast at hk hz
      have : (2 * qa (2 * j + 1) : ℤ) = 2 * (d : ℤ) := by linarith
      omega

private noncomputable def qg : PowerSeries (ZMod 2) :=
  mk fun n => if ∃ i : ℕ, qa i = n then 1 else 0

private noncomputable def triPS : PowerSeries (ZMod 2) :=
  mk fun n => if ∃ m : ℕ, m * (m + 1) / 2 = n then 1 else 0

private noncomputable def qq : PowerSeries (ZMod 2) :=
  mk fun n => (Nat.partitionNumber n : ZMod 2)

private lemma qs (f : qk) (n : ℕ) :
    ((f.map (Int.castRingHom (ZMod 2)) : Polynomial (ZMod 2)).coeff n) = (f.coeff n : ZMod 2) := by
  simp

private lemma qw {R : Type*} [Semiring R] (f : Polynomial R) (n : ℕ) :
    (f : PowerSeries R).coeff n = f.coeff n := by
  simp

private lemma rj (N : ℕ) :
    P N = ∑ r ∈ range (2 * N + 1), Polynomial.C ((P N).coeff r) * zVar ^ r := by
  apply Polynomial.ext
  intro r
  rw [Polynomial.finsetSum_coeff]
  by_cases hr : r < 2 * N + 1
  · rw [sum_eq_single r]
    · simp [zVar]
    · intro b _ hb
      change (Polynomial.C ((P N).coeff b) * Polynomial.X ^ b).coeff r = 0
      rw [Polynomial.coeff_C_mul_X_pow, if_neg (Ne.symm hb)]
    · intro h; exact absurd (mem_range.mpr hr) h
  · rw [qf N r (by omega)]
    symm
    refine sum_eq_zero fun b hb => ?_
    have hbr : r ≠ b := by have := mem_range.mp hb; omega
    change (Polynomial.C ((P N).coeff b) * Polynomial.X ^ b).coeff r = 0
    rw [Polynomial.coeff_C_mul_X_pow, if_neg hbr]

/-- Finite Euler pentagonal theorem over `ℤ[q]`: for `d : ℕ` and `N = 4 * d + 3`,
the coefficient of `q^d` in `∏_{m=1}^{3N} (1 - q^m)` matches the signed pentagonal indicator. -/
private lemma q0 (d : ℕ) :
    let N := 4 * d + 3
    ((∏ m ∈ range (3 * N), (1 - qVar ^ (m + 1))).coeff d : ZMod 2) =
      if ∃ i : ℕ, qa i = d then 1 else 0 := by
  intro N
  set φ : q2 →+* qk :=
    Polynomial.eval₂RingHom (Polynomial.expand ℤ 3) (-qVar)
  have hφ_C (a : qk) : φ (Polynomial.C a) = Polynomial.expand ℤ 3 a := by
    simp [φ]
  have hφ_z : φ zVar = -qVar := by
    simp [φ, zVar]
  have hφ_P : φ (P N) = (-qVar) ^ N *
      ∏ k ∈ range N, ((1 - qVar ^ (6 * k + 4)) * (1 - qVar ^ (6 * k + 2))) := by
    unfold P
    rw [map_prod, show (-qVar : qk) ^ N = ∏ _k ∈ range N, (-qVar) by simp,
      ← prod_mul_distrib]
    refine prod_congr rfl fun k _ => ?_
    rw [map_mul, map_add, map_add, map_one, map_mul, hφ_C, hφ_z]
    have hexp : Polynomial.expand ℤ 3 (qVar ^ (2 * k + 1)) = qVar ^ (6 * k + 3) := by
      rw [map_pow, Polynomial.expand_X, ← pow_mul]
      congr 1; ring
    rw [hexp]
    have h1 : qVar ^ (6 * k + 4) = qVar ^ (6 * k + 3) * qVar := by rw [← pow_succ]
    have h2 : qVar ^ (6 * k + 3) = qVar * qVar ^ (6 * k + 2) := by rw [← pow_succ']
    rw [h1, h2]; ring
  set evenProd : qk := ∏ j ∈ range N, (1 - qVar ^ (2 * (j + 1)))
  have hexp_even : Polynomial.expand ℤ 3 evenProd =
      ∏ j ∈ range N, (1 - qVar ^ (6 * j + 6)) := by
    dsimp only [evenProd]
    rw [map_prod]
    refine prod_congr rfl fun j _ => ?_
    rw [map_sub, map_one, map_pow, Polynomial.expand_X, ← pow_mul]
    congr 2; ring
  have hLHS : Polynomial.expand ℤ 3 evenProd * φ (P N) =
      (-qVar) ^ N * Polynomial.expand ℤ 2 (∏ m ∈ range (3 * N), (1 - qVar ^ (m + 1))) := by
    rw [hexp_even, hφ_P]
    have hmerge : (∏ j ∈ range N, (1 - qVar ^ (6 * j + 6))) *
        (∏ k ∈ range N, ((1 - qVar ^ (6 * k + 4)) * (1 - qVar ^ (6 * k + 2)))) =
        ∏ m ∈ range (3 * N), (1 - qVar ^ (2 * (m + 1))) := by
      have h3 : ∀ M : ℕ,
          (∏ j ∈ range M, (1 - qVar ^ (6 * j + 6))) *
          (∏ k ∈ range M, ((1 - qVar ^ (6 * k + 4)) * (1 - qVar ^ (6 * k + 2)))) =
          ∏ m ∈ range (3 * M), (1 - qVar ^ (2 * (m + 1))) := by
        intro M
        induction M with
        | zero => simp
        | succ M ih =>
          rw [prod_range_succ, prod_range_succ,
            show 3 * (M + 1) = 3 * M + 3 by omega,
            prod_range_succ, prod_range_succ, prod_range_succ]
          calc _ = ((∏ j ∈ range M, (1 - qVar ^ (6 * j + 6))) *
                    (∏ k ∈ range M, ((1 - qVar ^ (6 * k + 4)) * (1 - qVar ^ (6 * k + 2))))) *
                    ((1 - qVar ^ (6 * M + 2)) * (1 - qVar ^ (6 * M + 4)) *
                      (1 - qVar ^ (6 * M + 6))) := by ring
            _ = _ := by
                rw [ih]
                have e1 : 2 * (3 * M + 1) = 6 * M + 2 := by omega
                have e2 : 2 * (3 * M + 1 + 1) = 6 * M + 4 := by omega
                have e3 : 2 * (3 * M + 2 + 1) = 6 * M + 6 := by omega
                rw [e1, e2, e3]; ring
      exact h3 N
    have hexp2 : Polynomial.expand ℤ 2 (∏ m ∈ range (3 * N), (1 - qVar ^ (m + 1))) =
        ∏ m ∈ range (3 * N), (1 - qVar ^ (2 * (m + 1))) := by
      rw [map_prod]
      refine prod_congr rfl fun m _ => ?_
      rw [map_sub, map_one, map_pow, Polynomial.expand_X, ← pow_mul]
    rw [hexp2, ← hmerge]; ring
  have hRHS : Polynomial.expand ℤ 3 evenProd * φ (P N) =
      ∑ r ∈ range (2 * N + 1),
        Polynomial.expand ℤ 3 ((P N).coeff r * evenProd) * (-qVar) ^ r := by
    conv_lhs => rw [rj N]
    rw [map_sum, mul_sum]
    refine sum_congr rfl fun r _ => ?_
    rw [map_mul, map_pow, hφ_C, hφ_z, map_mul]; ring
  have hcoeff := congrArg (fun f : qk => f.coeff (N + 2 * d)) (hLHS.symm.trans hRHS)
  have hLHS_c : ((-qVar) ^ N *
      Polynomial.expand ℤ 2 (∏ m ∈ range (3 * N), (1 - qVar ^ (m + 1)))).coeff (N + 2 * d) =
      (-1 : ℤ) ^ N * (∏ m ∈ range (3 * N), (1 - qVar ^ (m + 1))).coeff d := by
    have hpow : (-qVar) ^ N = Polynomial.C ((-1 : ℤ) ^ N) * qVar ^ N := by
      rw [show (-qVar : qk) = Polynomial.C (-1 : ℤ) * qVar by simp, mul_pow, map_pow]
    rw [hpow, mul_assoc, Polynomial.coeff_C_mul]
    congr 1
    change (Polynomial.X ^ N * _).coeff (N + 2 * d) = _
    rw [Polynomial.coeff_X_pow_mul']
    rw [if_pos (by omega), show N + 2 * d - N = 2 * d by omega,
      Polynomial.coeff_expand_mul' (by omega)]
  have hRHS_c : (∑ r ∈ range (2 * N + 1),
      Polynomial.expand ℤ 3 ((P N).coeff r * evenProd) * (-qVar) ^ r).coeff (N + 2 * d) =
      ∑ r ∈ range (2 * N + 1),
        (-1 : ℤ) ^ r * (if 3 * ((r : ℤ) - N).natAbs ^ 2 + r = N + 2 * d then 1 else 0) := by
    rw [Polynomial.finsetSum_coeff]
    refine sum_congr rfl fun r hr => ?_
    have hrle : r ≤ 2 * N := by have := mem_range.mp hr; omega
    have hpow : (-qVar) ^ r = Polynomial.C ((-1 : ℤ) ^ r) * qVar ^ r := by
      rw [show (-qVar : qk) = Polynomial.C (-1 : ℤ) * qVar by simp, mul_pow, map_pow]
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
        have hmatch := qn N r m hrle hcond
        change ((P N).coeff r * evenProd).coeff m = (Polynomial.X ^ (k ^ 2) : qk).coeff m at hmatch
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
  have hsimp : (∑ r ∈ range (2 * N + 1),
      (((-1 : ℤ) ^ r * if 3 * ((r : ℤ) - N).natAbs ^ 2 + r = N + 2 * d then 1 else 0 : ℤ) : ZMod 2)) =
      ∑ r ∈ range (2 * N + 1),
        (if 3 * ((r : ℤ) - N).natAbs ^ 2 + r = N + 2 * d then (1 : ZMod 2) else 0) := by
    refine sum_congr rfl fun r _ => ?_
    rw [Int.cast_mul, hneg1 r, one_mul]
    split_ifs <;> simp
  rw [hsimp]
  by_cases hex : ∃ i : ℕ, qa i = d
  · rw [if_pos hex]
    obtain ⟨k, hk⟩ := (qy d).mp hex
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
    have hr₀_mem : r₀ ∈ range (2 * N + 1) := by
      rw [mem_range]; omega
    have hr₀_cond : 3 * ((r₀ : ℤ) - N).natAbs ^ 2 + r₀ = N + 2 * d := by
      have h1 : ((r₀ : ℤ) - N).natAbs = k.natAbs := by
        rw [hr₀_eq]; simp
      rw [h1]
      zify
      rw [sq_abs, hr₀_eq]
      linarith
    rw [sum_eq_single r₀]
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
    refine sum_eq_zero fun r hr => ?_
    rw [if_neg]
    intro hcond
    apply hex
    rw [qy]
    refine ⟨(r : ℤ) - N, ?_⟩
    have hz : (3 * ((r : ℤ) - N).natAbs ^ 2 + r : ℤ) = (N + 2 * d : ℤ) := by
      exact_mod_cast hcond
    nlinarith [Int.natAbs_sq ((r : ℤ) - N)]

/-- Finite Jacobi cube identity over `ℤ[q]`: for `d : ℕ` and `N = 6 * d + 5`,
the coefficient of `q^d` in `(∏_{m=1}^N (1 - q^m))^3` mod 2 is the triangular number indicator. -/
private lemma q7 (d : ℕ) :
    let N := 6 * d + 5
    (((∏ m ∈ range N, (1 - qVar ^ (m + 1))) ^ 3).coeff d : ZMod 2) =
      if ∃ m : ℕ, m * (m + 1) / 2 = d then 1 else 0 := by
  intro N
  set ψ : q2 →+* q2 :=
    Polynomial.eval₂RingHom Polynomial.C (Polynomial.C (-qVar) * zVar)
  have hψ_C (a : qk) : ψ (Polynomial.C a) = Polynomial.C a := by simp [ψ]
  have hψ_z : ψ zVar = Polynomial.C (-qVar) * zVar := by simp [ψ, zVar]
  set R : q2 :=
    Polynomial.C (qVar ^ N) *
      (∏ k ∈ range N, (1 - Polynomial.C (qVar ^ (2 * k + 2)) * zVar)) *
      (∏ k ∈ Ico 1 N, (Polynomial.C (qVar ^ (2 * k)) - zVar))
  have hψ_P : ψ (P N) = (1 - zVar) * R := by
    unfold P
    rw [map_prod]
    have hsplit : range N = insert 0 (Ico 1 N) := by
      ext k; simp only [mem_range, mem_insert, mem_Ico]; omega
    have h0not : (0 : ℕ) ∉ Ico 1 N := by simp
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
    simp_rw [hfac, prod_mul_distrib]
    rw [prod_const, card_range, ← Polynomial.C_pow]
    conv_lhs =>
      arg 2
      rw [hsplit, prod_insert h0not]
    simp only [mul_zero, pow_zero, map_one, R]
    ring
  have hderiv_eval1 : (Polynomial.derivative (ψ (P N))).eval 1 = -R.eval 1 := by
    rw [hψ_P, Polynomial.derivative_mul]
    simp [zVar]
  have hR_eval1 : R.eval 1 =
      (-1 : qk) ^ (N - 1) * qVar ^ N *
        (∏ j ∈ range N, (1 - qVar ^ (2 * (j + 1)))) *
        (∏ j ∈ range (N - 1), (1 - qVar ^ (2 * (j + 1)))) := by
    dsimp only [R]
    rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_prod, Polynomial.eval_prod]
    have h1 : (∏ k ∈ range N,
        Polynomial.eval 1 (1 - Polynomial.C (qVar ^ (2 * k + 2)) * zVar)) =
        ∏ j ∈ range N, (1 - qVar ^ (2 * (j + 1))) := by
      refine prod_congr rfl fun k _ => ?_
      simp [zVar, show 2 * (k + 1) = 2 * k + 2 by omega]
    have h2 : (∏ k ∈ Ico 1 N, Polynomial.eval 1 (Polynomial.C (qVar ^ (2 * k)) - zVar)) =
        (-1 : qk) ^ (N - 1) * ∏ j ∈ range (N - 1), (1 - qVar ^ (2 * (j + 1))) := by
      have hbij : Ico 1 N = (range (N - 1)).image (· + 1) := by
        ext k; simp only [mem_Ico, mem_image, mem_range]
        constructor
        · intro ⟨h1, h2⟩; exact ⟨k - 1, by omega, by omega⟩
        · rintro ⟨j, hj, rfl⟩; omega
      rw [hbij, prod_image (fun a _ b _ h => by omega)]
      have hterm : ∀ j ∈ range (N - 1),
          Polynomial.eval 1 (Polynomial.C (qVar ^ (2 * (j + 1))) - zVar) =
          (-1 : qk) * (1 - qVar ^ (2 * (j + 1))) := by
        intro j _; simp [zVar]
      rw [prod_congr rfl hterm, prod_mul_distrib, prod_const,
        card_range]
    rw [h1, h2]; ring
  set evenProd : qk := ∏ j ∈ range N, (1 - qVar ^ (2 * (j + 1)))
  have hRHS_eval1 : (Polynomial.derivative (ψ (P N))).eval 1 =
      ∑ r ∈ range (2 * N + 1), (r : qk) * (P N).coeff r * (-qVar) ^ r := by
    conv_lhs => rw [rj N]
    rw [map_sum, map_sum, Polynomial.eval_finsetSum]
    refine sum_congr rfl fun r _ => ?_
    rw [map_mul, map_pow, hψ_C, hψ_z, mul_pow, ← Polynomial.C_pow, ← mul_assoc,
      ← Polynomial.C_mul, Polynomial.derivative_C_mul_X_pow]
    simp
    ring
  have hEq : evenProd * (-R.eval 1) =
      ∑ r ∈ range (2 * N + 1), (r : qk) * ((P N).coeff r * evenProd) * (-qVar) ^ r := by
    rw [← hderiv_eval1, hRHS_eval1, mul_sum]
    refine sum_congr rfl fun r _ => by ring
  have hcoeff := congrArg (fun f : qk => f.coeff (N + 2 * d)) hEq
  have hLHS_c : (evenProd * (-R.eval 1)).coeff (N + 2 * d) =
      (-1 : ℤ) ^ N * ((∏ m ∈ range N, (1 - qVar ^ (m + 1))) ^ 3).coeff d := by
    have hN1 : N - 1 + 1 = N := by omega
    have hprod_rel : evenProd * (-R.eval 1) =
        Polynomial.C ((-1 : ℤ) ^ N) * (qVar ^ N *
          (evenProd ^ 2 * ∏ j ∈ range (N - 1), (1 - qVar ^ (2 * (j + 1))))) := by
      rw [hR_eval1]
      have hneg : -((-1 : qk) ^ (N - 1)) = Polynomial.C ((-1 : ℤ) ^ N) := by
        conv_rhs => rw [← hN1]
        rw [map_pow, map_neg, map_one, pow_succ']
        ring
      calc evenProd * -((-1 : qk) ^ (N - 1) * qVar ^ N * evenProd *
              ∏ j ∈ range (N - 1), (1 - qVar ^ (2 * (j + 1))))
          = -((-1 : qk) ^ (N - 1)) * (qVar ^ N *
              (evenProd ^ 2 * ∏ j ∈ range (N - 1), (1 - qVar ^ (2 * (j + 1))))) := by ring
        _ = _ := by rw [hneg]
    rw [hprod_rel, Polynomial.coeff_C_mul]
    congr 1
    change (Polynomial.X ^ N * _).coeff (N + 2 * d) = _
    rw [Polynomial.coeff_X_pow_mul', if_pos (by omega), show N + 2 * d - N = 2 * d by omega]
    have hdrop : (evenProd ^ 2 * ∏ j ∈ range (N - 1), (1 - qVar ^ (2 * (j + 1)))).coeff (2 * d) =
        (evenProd ^ 3).coeff (2 * d) := by
      have hlast : evenProd =
          (∏ j ∈ range (N - 1), (1 - qVar ^ (2 * (j + 1)))) * (1 - qVar ^ (2 * N)) := by
        dsimp only [evenProd]
        conv_lhs => rw [← hN1]
        rw [prod_range_succ, hN1]
      have he3 : evenProd ^ 3 =
          (evenProd ^ 2 * ∏ j ∈ range (N - 1), (1 - qVar ^ (2 * (j + 1)))) *
            (1 - qVar ^ (2 * N)) := by
        calc evenProd ^ 3 = evenProd ^ 2 * evenProd := by ring
          _ = evenProd ^ 2 * ((∏ j ∈ range (N - 1), (1 - qVar ^ (2 * (j + 1)))) *
                (1 - qVar ^ (2 * N))) := by rw [hlast]
          _ = _ := by ring
      rw [he3, mul_sub, mul_one, Polynomial.coeff_sub]
      have h0 : ((evenProd ^ 2 * ∏ j ∈ range (N - 1), (1 - qVar ^ (2 * (j + 1)))) *
          qVar ^ (2 * N)).coeff (2 * d) = 0 := by
        change (_ * Polynomial.X ^ (2 * N)).coeff (2 * d) = 0
        rw [Polynomial.coeff_mul_X_pow', if_neg (by omega)]
      rw [h0, sub_zero]
    rw [hdrop]
    have hexp2 : evenProd ^ 3 =
        Polynomial.expand ℤ 2 ((∏ m ∈ range N, (1 - qVar ^ (m + 1))) ^ 3) := by
      rw [map_pow, map_prod]
      congr 1
      refine prod_congr rfl fun m _ => ?_
      rw [map_sub, map_one, map_pow, Polynomial.expand_X, ← pow_mul]
    rw [hexp2, Polynomial.coeff_expand_mul' (by omega)]
  have hRHS_c : (∑ r ∈ range (2 * N + 1),
      (r : qk) * ((P N).coeff r * evenProd) * (-qVar) ^ r).coeff (N + 2 * d) =
      ∑ r ∈ range (2 * N + 1),
        (r : ℤ) * (-1 : ℤ) ^ r * (if ((r : ℤ) - N).natAbs ^ 2 + r = N + 2 * d then 1 else 0) := by
    rw [Polynomial.finsetSum_coeff]
    refine sum_congr rfl fun r hr => ?_
    have hrle : r ≤ 2 * N := by have := mem_range.mp hr; omega
    have hpow : (r : qk) * ((P N).coeff r * evenProd) * (-qVar) ^ r =
        Polynomial.C ((r : ℤ) * (-1 : ℤ) ^ r) * (((P N).coeff r * evenProd) * qVar ^ r) := by
      have h1 : (-qVar : qk) ^ r = Polynomial.C ((-1 : ℤ) ^ r) * qVar ^ r := by
        rw [show (-qVar : qk) = Polynomial.C (-1 : ℤ) * qVar by simp, mul_pow, map_pow]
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
      have hmatch := qn N r m hrle hcond
      change ((P N).coeff r * evenProd).coeff m = (Polynomial.X ^ (k ^ 2) : qk).coeff m at hmatch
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
  have hsimp : (∑ r ∈ range (2 * N + 1),
      (((r : ℤ) * (-1 : ℤ) ^ r *
        if ((r : ℤ) - N).natAbs ^ 2 + r = N + 2 * d then 1 else 0 : ℤ) : ZMod 2)) =
      ∑ r ∈ range (2 * N + 1),
        (if ((r : ℤ) - N).natAbs ^ 2 + r = N + 2 * d then (r : ZMod 2) else 0) := by
    refine sum_congr rfl fun r _ => ?_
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
    have hr₁_mem : r₁ ∈ range (2 * N + 1) := by rw [mem_range]; omega
    have hr₂_mem : r₂ ∈ range (2 * N + 1) := by rw [mem_range]; omega
    have hne12 : r₁ ≠ r₂ := by omega
    have hc1 : ((r₁ : ℤ) - N).natAbs ^ 2 + r₁ = N + 2 * d := by
      have ha : ((r₁ : ℤ) - N).natAbs = m := by omega
      rw [ha]; dsimp only [r₁]; nlinarith only [hm2d]
    have hc2 : ((r₂ : ℤ) - N).natAbs ^ 2 + r₂ = N + 2 * d := by
      have ha : ((r₂ : ℤ) - N).natAbs = m + 1 := by omega
      have hr2_add : r₂ + (m + 1) = N := Nat.sub_add_cancel hmle
      rw [ha]; nlinarith only [hm2d, hr2_add]
    have honly : ∀ r ∈ range (2 * N + 1), r ≠ r₁ → r ≠ r₂ →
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
    have hpair : ∑ r ∈ range (2 * N + 1),
        (if ((r : ℤ) - N).natAbs ^ 2 + r = N + 2 * d then (r : ZMod 2) else 0) =
        (r₁ : ZMod 2) + (r₂ : ZMod 2) := by
      have hsub : ({r₁, r₂} : Finset ℕ) ⊆ range (2 * N + 1) := by
        intro r hr
        simp only [mem_insert, mem_singleton] at hr
        rcases hr with rfl | rfl <;> assumption
      rw [← sum_subset hsub]
      · rw [sum_pair hne12, if_pos hc1, if_pos hc2]
      · intro r hr hnot
        simp only [mem_insert, mem_singleton, not_or] at hnot
        exact honly r hr hnot.1 hnot.2
    rw [hpair]
    have hodd : r₁ + r₂ = 2 * (N - 1) + 1 := by omega
    rw [← Nat.cast_add, hodd, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    have h2 : (2 : ZMod 2) = 0 := by decide
    simp [h2]
  · rw [if_neg hex]
    refine sum_eq_zero fun r _ => ?_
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

private lemma qr (d M : ℕ) (hM : d ≤ M) :
    (∏ m ∈ range M, (1 - (PowerSeries.X : PowerSeries (ZMod 2)) ^ (m + 1))).coeff d =
      qg.coeff d := by
  set N := 4 * d + 3
  set L := max M (3 * N)
  have hpoly : ∀ K : ℕ,
      (∏ m ∈ range K, (1 - (PowerSeries.X : PowerSeries (ZMod 2)) ^ (m + 1))) =
      ((∏ m ∈ range K, (1 - qVar ^ (m + 1))).map (Int.castRingHom (ZMod 2)) :
        PowerSeries (ZMod 2)) := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [prod_range_succ, prod_range_succ, Polynomial.map_mul,
        Polynomial.coe_mul, ih]
      simp [qVar]
  have htrim : ∀ K₁ K₂ : ℕ, d ≤ K₁ → K₁ ≤ K₂ →
      ((∏ m ∈ range K₂, (1 - qVar ^ (m + 1))).coeff d) =
      ((∏ m ∈ range K₁, (1 - qVar ^ (m + 1))).coeff d) := by
    intro K₁ K₂ hd h12
    have hsplit : range K₂ = range K₁ ∪ Ico K₁ K₂ := by
      ext j; simp only [mem_range, mem_union, mem_Ico]; omega
    have hdisj : Disjoint (range K₁) (Ico K₁ K₂) :=
      disjoint_left.mpr fun j hj1 hj2 => by
        simp only [mem_range, mem_Ico] at hj1 hj2; omega
    rw [hsplit, prod_union hdisj]
    exact qh (Ico K₁ K₂) (fun m => m + 1) d
      (fun m hm => by simp only [mem_Ico] at hm; omega) _
  rw [hpoly M, qw, qs]
  have h1 := htrim M L hM (le_max_left _ _)
  have h2 := htrim (3 * N) L (by omega) (le_max_right _ _)
  rw [← h1, h2]
  simpa [qg] using q0 d

private lemma qp {R : Type*} [Semiring R] {f f' g g' : PowerSeries R} {d : ℕ}
    (hf : ∀ m ≤ d, f.coeff m = f'.coeff m) (hg : ∀ m ≤ d, g.coeff m = g'.coeff m) :
    (f * g).coeff d = (f' * g').coeff d := by
  rw [coeff_mul, coeff_mul]
  refine sum_congr rfl fun p hp => ?_
  have hsum := HasAntidiagonal.mem_antidiagonal.mp hp
  rw [hf p.1 (by omega), hg p.2 (by omega)]

private lemma q4 : qg ^ 3 = triPS := by
  apply PowerSeries.ext
  intro d
  set N := 6 * d + 5
  set P_N : PowerSeries (ZMod 2) :=
    ∏ m ∈ range N, (1 - (PowerSeries.X : PowerSeries (ZMod 2)) ^ (m + 1))
  have hagree : ∀ m ≤ d, qg.coeff m = P_N.coeff m := fun m hm =>
    (qr m N (by omega)).symm
  have h2 : ∀ m ≤ d, (qg * qg).coeff m = (P_N * P_N).coeff m := fun m hm =>
    qp (fun j hj => hagree j (by omega)) (fun j hj => hagree j (by omega))
  have h3 : (qg ^ 3).coeff d = (P_N ^ 3).coeff d := by
    rw [pow_succ, pow_succ, pow_one, pow_succ, pow_succ, pow_one]
    exact qp h2 hagree
  rw [h3]
  have hpoly : P_N ^ 3 =
      (((∏ m ∈ range N, (1 - qVar ^ (m + 1))) ^ 3).map (Int.castRingHom (ZMod 2)) :
        PowerSeries (ZMod 2)) := by
    have hbase : P_N =
        ((∏ m ∈ range N, (1 - qVar ^ (m + 1))).map (Int.castRingHom (ZMod 2)) :
          PowerSeries (ZMod 2)) := by
      dsimp only [P_N]
      induction N with
      | zero => simp
      | succ K ih =>
        rw [prod_range_succ, prod_range_succ, Polynomial.map_mul,
          Polynomial.coe_mul, ih]
        simp [qVar]
    rw [hbase, Polynomial.map_pow, Polynomial.coe_pow]
  rw [hpoly, qw, qs]
  simpa [triPS] using q7 d

private lemma q9 : qq * qg = 1 := by
  let _ : TopologicalSpace (ZMod 2) := ⊥
  have _ : DiscreteTopology (ZMod 2) := ⟨rfl⟩
  have hgen : qq = Nat.Partition.genFun (fun _ _ => (1 : ZMod 2)) := by
    apply PowerSeries.ext
    intro n
    simp [qq, Nat.Partition.coeff_genFun, Nat.partitionNumber]
  let f : ℕ → PowerSeries (ZMod 2) :=
    fun i => 1 + ∑' j, (1 : ZMod 2) • (PowerSeries.X : PowerSeries (ZMod 2)) ^ ((i + 1) * (j + 1))
  have hf_coeff (i m : ℕ) : (f i).coeff m = if (i + 1) ∣ m then 1 else 0 := by
    dsimp only [f]
    rw [map_add, (Nat.Partition.summable_genFun_term (fun _ _ => (1 : ZMod 2)) i).map_tsum _
      (WithPiTopology.continuous_coeff _ _)]
    rcases m with _ | m
    · simp only [coeff_one, ↓reduceIte, dvd_zero]
      simp
    · simp only [coeff_one, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        zero_add]
      by_cases hd : (i + 1) ∣ (m + 1)
      · rw [if_pos hd]
        obtain ⟨q, hq⟩ := hd
        have hqpos : 1 ≤ q := by
          rcases q with _ | q
          · simp at hq
          · omega
        rw [tsum_eq_single (q - 1)]
        · rw [map_smul, one_smul, coeff_X_pow, if_pos]
          rw [Nat.sub_add_cancel hqpos, ← hq]
        · intro b hb
          rw [map_smul, one_smul, coeff_X_pow, if_neg]
          intro heq
          apply hb
          have : (i + 1) * q = (i + 1) * (b + 1) := by omega
          have hqb := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos i) this
          omega
      · rw [if_neg hd]
        have h0 : ∀ j : ℕ, ((1 : ZMod 2) •
            (PowerSeries.X : PowerSeries (ZMod 2)) ^ ((i + 1) * (j + 1))).coeff (m + 1) = 0 := by
          intro j
          rw [map_smul, one_smul, coeff_X_pow, if_neg]
          intro heq
          exact hd ⟨j + 1, heq⟩
        rw [tsum_congr h0, tsum_zero]
  have hf_inv (i : ℕ) : f i * (1 - (PowerSeries.X : PowerSeries (ZMod 2)) ^ (i + 1)) = 1 := by
    apply PowerSeries.ext
    intro m
    rw [mul_sub, mul_one, map_sub, coeff_mul_X_pow', hf_coeff]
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
      simp only [hdvd, sub_self, coeff_one, if_neg (by omega : m ≠ 0)]
    · rw [if_neg hm, sub_zero, coeff_one]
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
  rw [HasProd, WithPiTopology.tendsto_iff_coeff_tendsto] at hprod
  apply PowerSeries.ext
  intro d
  have hev : ∀ m ∈ range (d + 1),
      ∃ s₀ : Finset ℕ, ∀ s : Finset ℕ, s₀ ⊆ s → (∏ i ∈ s, f i).coeff m = qq.coeff m := by
    intro m _
    have hm := (tendsto_nhds.mp (hprod m)) {qq.coeff m} (isOpen_discrete _) (Set.mem_singleton _)
    obtain ⟨s₀, hs₀⟩ := Filter.eventually_atTop.mp hm
    exact ⟨s₀, fun s hs => Set.mem_singleton_iff.mp (hs₀ s hs)⟩
  choose s₀ hs₀ using hev
  let S : Finset ℕ := (range (d + 1)).attach.biUnion (fun m => s₀ m.1 m.2)
  let N : ℕ := max d (S.sup id + 1)
  have hrange : ∀ (m : ℕ) (hm : m ∈ range (d + 1)), s₀ m hm ⊆ range N := by
    intro m hm x hx
    rw [mem_range]
    have hxS : x ∈ S := mem_biUnion.mpr ⟨⟨m, hm⟩, mem_attach _ _, hx⟩
    have hxle : x ≤ S.sup id := le_sup (f := id) hxS
    omega
  have hP_agree : ∀ m ≤ d, qq.coeff m = (∏ i ∈ range N, f i).coeff m := by
    intro m hm
    have hm' : m ∈ range (d + 1) := mem_range.mpr (by omega)
    exact (hs₀ m hm' (range N) (hrange m hm')).symm
  have hE_agree : ∀ m ≤ d, qg.coeff m =
      (∏ i ∈ range N, (1 - (PowerSeries.X : PowerSeries (ZMod 2)) ^ (i + 1))).coeff m := by
    intro m hm
    exact (qr m N (by omega)).symm
  rw [qp hP_agree hE_agree, ← prod_mul_distrib]
  have hone : ∏ i ∈ range N, (f i * (1 - (PowerSeries.X : PowerSeries (ZMod 2)) ^ (i + 1))) = 1 :=
    prod_eq_one fun i _ => hf_inv i
  rw [hone]

/- ### Section 3: Frobenius, expansion, and the mod-2 partition convolution -/

private noncomputable def qc (s : ℕ) (f : PowerSeries (ZMod 2)) : PowerSeries (ZMod 2) :=
  mk fun n => if s ∣ n then f.coeff (n / s) else 0

private lemma qb (s : ℕ) (f : PowerSeries (ZMod 2)) (n : ℕ) :
    (qc s f).coeff n = if s ∣ n then f.coeff (n / s) else 0 := by
  simp [qc]

private lemma q5 (s : ℕ) (hs : 0 < s) : qc s 1 = 1 := by
  apply PowerSeries.ext
  intro n
  rw [qb, coeff_one, coeff_one]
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

private lemma qx (s : ℕ) (hs : 0 < s) (f g : PowerSeries (ZMod 2)) :
    qc s (f * g) = qc s f * qc s g := by
  apply PowerSeries.ext
  intro n
  rw [qb]
  by_cases hd : s ∣ n
  · rw [if_pos hd, coeff_mul, coeff_mul]
    obtain ⟨q, rfl⟩ := hd
    rw [Nat.mul_div_cancel_left q hs]
    let emb : ℕ × ℕ → ℕ × ℕ := fun p => (s * p.1, s * p.2)
    have hemb_inj : Function.Injective emb := by
      intro p₁ p₂ h
      have h1 : s * p₁.1 = s * p₂.1 := congrArg Prod.fst h
      have h2 : s * p₁.2 = s * p₂.2 := congrArg Prod.snd h
      exact Prod.ext (Nat.eq_of_mul_eq_mul_left hs h1) (Nat.eq_of_mul_eq_mul_left hs h2)
    have hsub : (HasAntidiagonal.antidiagonal q).image emb ⊆
        HasAntidiagonal.antidiagonal (s * q) := by
      intro p hp
      obtain ⟨r, hr, rfl⟩ := mem_image.mp hp
      have hsum := HasAntidiagonal.mem_antidiagonal.mp hr
      rw [HasAntidiagonal.mem_antidiagonal]
      dsimp only [emb]
      rw [← mul_add, hsum]
    symm
    rw [← sum_subset hsub]
    · rw [sum_image (fun a _ b _ h => hemb_inj h)]
      refine sum_congr rfl fun p _ => ?_
      dsimp only [emb]
      rw [qb, qb, if_pos (dvd_mul_right s p.1),
        if_pos (dvd_mul_right s p.2), Nat.mul_div_cancel_left p.1 hs,
        Nat.mul_div_cancel_left p.2 hs]
    · intro p hp hnot
      rw [qb, qb]
      by_cases h1 : s ∣ p.1
      · by_cases h2 : s ∣ p.2
        · exfalso
          apply hnot
          obtain ⟨a, ha⟩ := h1
          obtain ⟨b, hb⟩ := h2
          have hsum := HasAntidiagonal.mem_antidiagonal.mp hp
          have hab : a + b = q := Nat.eq_of_mul_eq_mul_left hs (by rw [mul_add, ← ha, ← hb, hsum])
          exact mem_image.mpr ⟨(a, b), HasAntidiagonal.mem_antidiagonal.mpr hab,
            Prod.ext ha.symm hb.symm⟩
        · rw [if_neg h2, mul_zero]
      · rw [if_neg h1, zero_mul]
  · rw [if_neg hd, coeff_mul]
    symm
    refine sum_eq_zero fun p hp => ?_
    rw [qb, qb]
    by_cases h1 : s ∣ p.1
    · have h2 : ¬ s ∣ p.2 := by
        intro h2
        apply hd
        rw [← HasAntidiagonal.mem_antidiagonal.mp hp]
        exact dvd_add h1 h2
      rw [if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]

private lemma expandPS_pow (s : ℕ) (hs : 0 < s) (f : PowerSeries (ZMod 2)) (m : ℕ) :
    qc s (f ^ m) = (qc s f) ^ m := by
  induction m with
  | zero => simp [q5 s hs]
  | succ m ih => rw [pow_succ, pow_succ, qx s hs, ih]

private lemma qu (r s : ℕ) (hs : 0 < s) (f : PowerSeries (ZMod 2)) :
    qc s (qc r f) = qc (r * s) f := by
  apply PowerSeries.ext
  intro n
  rw [qb, qb, qb]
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

private lemma rg (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> rfl

private lemma rf (a : ZMod 2) : a * a = a := by
  fin_cases a <;> rfl

private lemma q6 (f : PowerSeries (ZMod 2)) : f ^ 2 = qc 2 f := by
  apply PowerSeries.ext
  intro n
  rw [sq, coeff_mul, qb]
  let S := HasAntidiagonal.antidiagonal n
  let Slt := S.filter (fun p => p.1 < p.2)
  let Sgt := S.filter (fun p => p.2 < p.1)
  let Seq := S.filter (fun p => p.1 = p.2)
  have hpart : S = (Slt ∪ Sgt) ∪ Seq := by
    ext p
    simp only [Slt, Sgt, Seq, mem_union, mem_filter]
    constructor
    · intro hp
      rcases lt_trichotomy p.1 p.2 with h | h | h
      · exact Or.inl (Or.inl ⟨hp, h⟩)
      · exact Or.inr ⟨hp, h⟩
      · exact Or.inl (Or.inr ⟨hp, h⟩)
    · rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
  have hd1 : Disjoint Slt Sgt := disjoint_left.mpr fun p h1 h2 => by
    simp only [Slt, Sgt, mem_filter] at h1 h2; omega
  have hd2 : Disjoint (Slt ∪ Sgt) Seq := disjoint_left.mpr fun p h1 h2 => by
    simp only [Slt, Sgt, Seq, mem_union, mem_filter] at h1 h2
    rcases h1 with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  change (∑ p ∈ S, f.coeff p.1 * f.coeff p.2) = _
  rw [hpart, sum_union hd2, sum_union hd1]
  have hswap : (∑ p ∈ Sgt, f.coeff p.1 * f.coeff p.2) = ∑ p ∈ Slt, f.coeff p.1 * f.coeff p.2 := by
    refine sum_nbij Prod.swap ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Sgt, Slt, S, mem_filter, HasAntidiagonal.mem_antidiagonal,
        Prod.fst_swap, Prod.snd_swap] at hp ⊢
      exact ⟨by omega, hp.2⟩
    · intro p₁ _ p₂ _ h
      exact Prod.swap_injective h
    · intro p hp
      refine ⟨p.swap, ?_, by simp⟩
      simp only [mem_coe, Sgt, Slt, S, mem_filter,
        HasAntidiagonal.mem_antidiagonal, Prod.fst_swap, Prod.snd_swap] at hp ⊢
      exact ⟨by omega, hp.2⟩
    · intro p _
      simp [mul_comm]
  rw [hswap, rg, zero_add]
  by_cases h2 : 2 ∣ n
  · rw [if_pos h2]
    obtain ⟨q, rfl⟩ := h2
    rw [Nat.mul_div_cancel_left q (by omega)]
    have hseq : Seq = {(q, q)} := by
      ext p
      simp only [Seq, S, mem_filter, HasAntidiagonal.mem_antidiagonal,
        mem_singleton, Prod.ext_iff]
      omega
    rw [hseq, sum_singleton, rf]
  · rw [if_neg h2]
    have hseq : Seq = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro p hp
      simp only [Seq, S, mem_filter, HasAntidiagonal.mem_antidiagonal] at hp
      exact h2 ⟨p.1, by omega⟩
    rw [hseq, sum_empty]

private lemma q1 (f : PowerSeries (ZMod 2)) (r : ℕ) :
    f ^ (2 ^ r) = qc (2 ^ r) f := by
  induction r with
  | zero =>
    apply PowerSeries.ext
    intro n
    simp [qc]
  | succ r ih =>
    rw [pow_succ, pow_mul, ih, q6, qu (2 ^ r) 2 (by omega)]

private noncomputable def qm : PowerSeries (ZMod 2) :=
  mk fun n => if n % 2 = 1 ∧ n.sqrt ^ 2 = n then 1 else 0

private lemma deltaPS_eq : qm = PowerSeries.X * qc 8 (qg ^ 3) := by
  rw [q4]
  apply PowerSeries.ext
  intro n
  rcases n with _ | n
  · simp [qm]
  · rw [coeff_succ_X_mul, qb]
    simp only [qm, coeff_mk, triPS]
    have hiff : ((n + 1) % 2 = 1 ∧ (n + 1).sqrt ^ 2 = n + 1) ↔
        (8 ∣ n ∧ ∃ m : ℕ, m * (m + 1) / 2 = n / 8) := by
      constructor
      · rintro ⟨hodd, hsq⟩
        set s := (n + 1).sqrt
        have hsodd : s % 2 = 1 := by
          by_contra hev
          have h0 : s % 2 = 0 := by omega
          have : s ^ 2 % 2 = 0 := by
            obtain ⟨a, ha⟩ : ∃ a, s = 2 * a := ⟨s / 2, by omega⟩
            rw [ha, show (2 * a) ^ 2 = 2 * (2 * a * a) by ring]; omega
          omega
        set m := s / 2
        have hsm : s = 2 * m + 1 := by omega
        have hn : n = 4 * (m * (m + 1)) := by
          have : (2 * m + 1) ^ 2 = n + 1 := by rwa [← hsm]
          nlinarith
        have hev : 2 * (m * (m + 1) / 2) = m * (m + 1) :=
          Nat.mul_div_cancel' (Nat.even_mul_succ_self m).two_dvd
        have hn8 : n = 8 * (m * (m + 1) / 2) := by omega
        exact ⟨⟨m * (m + 1) / 2, hn8⟩, ⟨m, by rw [hn8, Nat.mul_div_cancel_left _ (by omega)]⟩⟩
      · rintro ⟨h8, m, hm⟩
        have hev : 2 * (m * (m + 1) / 2) = m * (m + 1) :=
          Nat.mul_div_cancel' (Nat.even_mul_succ_self m).two_dvd
        have hn8 : 8 * (n / 8) = n := Nat.mul_div_cancel' h8
        have hn : n + 1 = (2 * m + 1) ^ 2 := by nlinarith
        rw [hn]
        refine ⟨by omega, ?_⟩
        rw [show (2 * m + 1) ^ 2 = (2 * m + 1) * (2 * m + 1) by ring, Nat.sqrt_eq]
        ring
    by_cases h1 : (n + 1) % 2 = 1 ∧ (n + 1).sqrt ^ 2 = n + 1
    · rw [if_pos h1]
      obtain ⟨h8, hm⟩ := hiff.mp h1
      rw [if_pos h8, if_pos hm]
    · rw [if_neg h1]
      by_cases h8 : 8 ∣ n
      · rw [if_pos h8]
        have hnotm : ¬ ∃ m : ℕ, m * (m + 1) / 2 = n / 8 := fun hm => h1 (hiff.mpr ⟨h8, hm⟩)
        rw [if_neg hnotm]
      · rw [if_neg h8]

private lemma rh (t : ℕ) :
    let k := (4 ^ t - 1) / 3
    qm ^ k =
      (PowerSeries.X : PowerSeries (ZMod 2)) ^ k *
        qc 8 (qq * qc (4 ^ t) qg) := by
  intro k
  have h3dvd : 3 ∣ 4 ^ t - 1 := by
    induction t with
    | zero => simp
    | succ t ih =>
      have hpos : 1 ≤ 4 ^ t := Nat.one_le_pow t 4 (by omega)
      have heq : 4 ^ (t + 1) - 1 = 4 * (4 ^ t - 1) + 3 := by
        rw [pow_succ]; omega
      rw [heq]
      exact dvd_add (dvd_mul_of_dvd_right ih 4) (dvd_refl 3)
  have h3k : 3 * k + 1 = 4 ^ t := by
    have hpos : 1 ≤ 4 ^ t := Nat.one_le_pow t 4 (by omega)
    have := Nat.mul_div_cancel' h3dvd
    omega
  have hpow4 : (4 : ℕ) ^ t = 2 ^ (2 * t) := by
    rw [pow_mul]; norm_num
  have hstep1 : qc 8 qg * qm ^ k =
      (PowerSeries.X : PowerSeries (ZMod 2)) ^ k * qc 8 (qc (4 ^ t) qg) := by
    rw [deltaPS_eq, expandPS_pow 8 (by omega) qg 3, mul_pow, ← pow_mul, mul_left_comm,
      ← pow_succ', h3k, hpow4, q1, ← hpow4,
      qu 8 (4 ^ t) (by positivity),
      qu (4 ^ t) 8 (by omega), mul_comm (4 ^ t) 8]
  have hinv : qc 8 qq * qc 8 qg = 1 := by
    rw [← qx 8 (by omega), q9, q5 8 (by omega)]
  calc qm ^ k
      = 1 * qm ^ k := (one_mul _).symm
    _ = qc 8 qq * (qc 8 qg * qm ^ k) := by rw [← hinv, mul_assoc]
    _ = qc 8 qq * ((PowerSeries.X : PowerSeries (ZMod 2)) ^ k *
          qc 8 (qc (4 ^ t) qg)) := by rw [hstep1]
    _ = (PowerSeries.X : PowerSeries (ZMod 2)) ^ k *
          (qc 8 qq * qc 8 (qc (4 ^ t) qg)) := by ring
    _ = (PowerSeries.X : PowerSeries (ZMod 2)) ^ k *
          qc 8 (qq * qc (4 ^ t) qg) := by
        rw [← qx 8 (by omega)]

private def qj (D2 n : ℕ) : Finset ℕ :=
  (range (n + 1)).filter (fun i => D2 * qa i ≤ n)

private lemma qi {D2 n i : ℕ} (hD2 : 1 ≤ D2) :
    i ∈ qj D2 n ↔ D2 * qa i ≤ n := by
  simp only [qj, mem_filter, mem_range, and_iff_right_iff_imp]
  intro hle
  have hi : i ≤ qa i := rc i
  have h1 : qa i ≤ D2 * qa i := Nat.le_mul_of_pos_left _ hD2
  omega

private lemma q3 (t n : ℕ) :
    let k := (4 ^ t - 1) / 3
    (qm ^ k).coeff (8 * n + k) =
      ∑ i ∈ qj (4 ^ t) n, (Nat.partitionNumber (n - 4 ^ t * qa i) : ZMod 2) := by
  intro k
  have hD2 : 0 < 4 ^ t := by positivity
  rw [rh t, show 8 * n + k = k + 8 * n by omega,
    coeff_X_pow_mul', if_pos (by omega), show k + 8 * n - k = 8 * n by omega,
    qb, if_pos (dvd_mul_right 8 n), Nat.mul_div_cancel_left n (by omega),
    coeff_mul]
  let emb : ℕ → ℕ × ℕ := fun i => (n - 4 ^ t * qa i, 4 ^ t * qa i)
  have hemb_inj : Set.InjOn emb (qj (4 ^ t) n : Set ℕ) := by
    intro i₁ _ i₂ _ h
    have h2 : 4 ^ t * qa i₁ = 4 ^ t * qa i₂ := congrArg Prod.snd h
    exact qe.injective (Nat.eq_of_mul_eq_mul_left hD2 h2)
  have hsub : (qj (4 ^ t) n).image emb ⊆ HasAntidiagonal.antidiagonal n := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
    have hle : 4 ^ t * qa i ≤ n := (qi hD2).mp hi
    rw [HasAntidiagonal.mem_antidiagonal]
    dsimp only [emb]
    omega
  rw [← sum_subset hsub]
  · rw [sum_image hemb_inj]
    refine sum_congr rfl fun i _ => ?_
    dsimp only [emb]
    rw [qb, if_pos (dvd_mul_right (4 ^ t) (qa i)),
      Nat.mul_div_cancel_left _ hD2]
    simp only [qq, qg, coeff_mk]
    rw [if_pos ⟨i, rfl⟩, mul_one]
  · intro p hp hnot
    rw [qb]
    by_cases hd : 4 ^ t ∣ p.2
    · rw [if_pos hd]
      simp only [qg, coeff_mk]
      by_cases hex : ∃ i : ℕ, qa i = p.2 / 4 ^ t
      · exfalso
        obtain ⟨i, hi⟩ := hex
        have hp2 : 4 ^ t * qa i = p.2 := by
          rw [hi]; exact Nat.mul_div_cancel' hd
        have hsum := HasAntidiagonal.mem_antidiagonal.mp hp
        have hle : 4 ^ t * qa i ≤ n := by omega
        apply hnot
        refine mem_image.mpr ⟨i, (qi hD2).mpr hle, ?_⟩
        exact Prod.ext (by dsimp only [emb]; omega) hp2
      · rw [if_neg hex, mul_zero]
    · rw [if_neg hd, mul_zero]

private lemma qt {t n : ℕ}
    (hzero : (qm ^ ((4 ^ t - 1) / 3)).coeff (8 * n + (4 ^ t - 1) / 3) = 0)
    (hodd : Odd (qj (4 ^ t) n).card) :
    ∃ i ∈ qj (4 ^ t) n, Even (Nat.partitionNumber (n - 4 ^ t * qa i)) := by
  by_contra hno
  push Not at hno
  have hconv := q3 t n
  dsimp only at hconv
  rw [hzero] at hconv
  have hall1 : ∀ i ∈ qj (4 ^ t) n,
      (Nat.partitionNumber (n - 4 ^ t * qa i) : ZMod 2) = 1 := by
    intro i hi
    have hodd_p : Odd (Nat.partitionNumber (n - 4 ^ t * qa i)) :=
      Nat.not_even_iff_odd.mp (hno i hi)
    obtain ⟨m, hm⟩ := hodd_p
    rw [hm, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    have h2 : (2 : ZMod 2) = 0 := by decide
    simp [h2]
  rw [sum_congr rfl hall1, sum_const, nsmul_eq_mul, mul_one] at hconv
  obtain ⟨m, hm⟩ := hodd
  rw [hm, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hconv
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [h2, zero_mul, zero_add] at hconv
  exact zero_ne_one hconv

/- ### Section 4: Odd-length pentagonal intervals and double counting -/

private lemma ri (J : ℕ) : (∑ j ∈ range J, (2 * j + 1)) = J ^ 2 := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [sum_range_succ, ih]
    ring

private lemma bellaiche_nicolas_conv_bound (x : ℝ) (t : ℕ) (ht : 0 < t)
    (hD : 16 * (2 : ℝ) ^ t ≤ sqrt x)
    (hsparse : ({n : ℕ | (n : ℝ) ≤ 8 * x + (((4 ^ t - 1) / 3 : ℕ) : ℝ) ∧
      coeff n (qm ^ ((4 ^ t - 1) / 3)) ≠ 0}.ncard : ℝ) ≤ x / 8) :
    sqrt x * (2 : ℝ) ^ t ≤
      16 * ({n : ℕ | (n : ℝ) ≤ x ∧ Even (Nat.partitionNumber n)}.ncard : ℝ) := by
  set D : ℕ := 2 ^ t
  set D2 : ℕ := 4 ^ t
  set k : ℕ := (4 ^ t - 1) / 3
  have hD_pos : 0 < D := by positivity
  have hD2_pos : 0 < D2 := by positivity
  have hD2_eq : D2 = D * D := by
    dsimp only [D, D2]
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hD_cast : (D : ℝ) = (2 : ℝ) ^ t := by push_cast [D]; rfl
  have hD2_cast : (D2 : ℝ) = (D : ℝ) ^ 2 := by rw [hD2_eq]; push_cast; ring
  have hsqrt_ge : 32 ≤ sqrt x := by
    have h2t : (2 : ℝ) ≤ (2 : ℝ) ^ t := by
      have : 2 ≤ 2 ^ t := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) ht
      exact_mod_cast this
    linarith
  have hx_pos : 0 < x := by
    by_contra hle
    push Not at hle
    have : sqrt x = 0 := sqrt_eq_zero_of_nonpos hle
    linarith
  have hx_ge_256D2 : 256 * (D2 : ℝ) ≤ x := by
    have hsq : (16 * (D : ℝ)) ^ 2 ≤ (sqrt x) ^ 2 := by
      rw [hD_cast]
      exact pow_le_pow_left₀ (by positivity) hD 2
    rw [sq_sqrt hx_pos.le] at hsq
    rw [hD2_cast]
    nlinarith
  set Nx : ℕ := ⌊x⌋₊
  have hNx_le : (Nx : ℝ) ≤ x := Nat.floor_le hx_pos.le
  have hx_lt_Nx1 : x < (Nx : ℝ) + 1 := Nat.lt_floor_add_one x
  have hNx_ge : 256 * D2 ≤ Nx := by
    exact Nat.le_floor (by exact_mod_cast hx_ge_256D2)
  let SJ : Finset ℕ := (range (Nx + 1)).filter (fun j => D2 * qa (2 * j) ≤ Nx)
  have hSJ_ne : SJ.Nonempty := ⟨0, by simp [SJ, pentNat_zero]⟩
  set J : ℕ := SJ.max' hSJ_ne
  have hJ_mem : J ∈ SJ := max'_mem SJ hSJ_ne
  have hJ_le : D2 * qa (2 * J) ≤ Nx := (mem_filter.mp hJ_mem).2
  have hJ_gt : Nx < D2 * qa (2 * (J + 1)) := by
    by_contra hle
    push Not at hle
    have hJ1_mem : J + 1 ∈ SJ := by
      rw [mem_filter, mem_range]
      have h1 : J + 1 ≤ qa (2 * (J + 1)) := by
        have := rc (2 * (J + 1)); omega
      have h2 : qa (2 * (J + 1)) ≤ D2 * qa (2 * (J + 1)) :=
        Nat.le_mul_of_pos_left _ hD2_pos
      exact ⟨by omega, hle⟩
    have hmax := le_max' SJ (J + 1) hJ1_mem
    omega
  have hJ_ge12 : 12 ≤ J := by
    have h1 : D2 * 256 < D2 * qa (2 * (J + 1)) := by omega
    have h2 : 256 < qa (2 * (J + 1)) := Nat.lt_of_mul_lt_mul_left h1
    have h3 := qd (J + 1)
    nlinarith
  let B : ℕ → Finset ℕ := fun j =>
    Ico (D2 * qa (2 * j)) (D2 * qa (2 * j + 1))
  let O : Finset ℕ := (range J).biUnion B
  have hB_disj : Set.PairwiseDisjoint (range J : Set ℕ) B := by
    intro j₁ _ j₂ _ hne
    dsimp only [Function.onFun]
    rw [disjoint_left]
    intro n hn1 hn2
    simp only [B, mem_Ico] at hn1 hn2
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hmono : qa (2 * j₁ + 1) < qa (2 * j₂) :=
        qe (by omega)
      have : D2 * qa (2 * j₁ + 1) < D2 * qa (2 * j₂) :=
        Nat.mul_lt_mul_of_pos_left hmono hD2_pos
      omega
    · have hmono : qa (2 * j₂ + 1) < qa (2 * j₁) :=
        qe (by omega)
      have : D2 * qa (2 * j₂ + 1) < D2 * qa (2 * j₁) :=
        Nat.mul_lt_mul_of_pos_left hmono hD2_pos
      omega
  have hO_card : O.card = D2 * J ^ 2 := by
    dsimp only [O]
    rw [card_biUnion hB_disj]
    have hB_card : ∀ j ∈ range J, (B j).card = D2 * (2 * j + 1) := by
      intro j _
      dsimp only [B]
      rw [Nat.card_Ico, qv, mul_add]
      omega
    rw [sum_congr rfl hB_card, ← mul_sum, ri]
  have hO_sub : ∀ n ∈ O, n ≤ Nx ∧ Odd (qj D2 n).card := by
    intro n hn
    obtain ⟨j, hj, hnB⟩ := mem_biUnion.mp hn
    have hjJ : j < J := mem_range.mp hj
    simp only [B, mem_Ico] at hnB
    have hpent_le : qa (2 * j + 1) ≤ qa (2 * J) :=
      qe.monotone (by omega)
    have hnNx : n ≤ Nx := by
      have : D2 * qa (2 * j + 1) ≤ D2 * qa (2 * J) :=
        Nat.mul_le_mul_left D2 hpent_le
      omega
    have hidx_eq : qj D2 n = range (2 * j + 1) := by
      ext i
      rw [qi hD2_pos, mem_range]
      constructor
      · intro hle
        by_contra hge
        push Not at hge
        have hmono : qa (2 * j + 1) ≤ qa i := qe.monotone hge
        have : D2 * qa (2 * j + 1) ≤ D2 * qa i := Nat.mul_le_mul_left D2 hmono
        omega
      · intro hlt
        have hmono : qa i ≤ qa (2 * j) := qe.monotone (by omega)
        have : D2 * qa i ≤ D2 * qa (2 * j) := Nat.mul_le_mul_left D2 hmono
        omega
    exact ⟨hnNx, by rw [hidx_eq, card_range]; exact ⟨j, rfl⟩⟩
  let Bad := O.filter (fun n => coeff (8 * n + k) (qm ^ k) ≠ 0)
  let Good := O.filter (fun n => coeff (8 * n + k) (qm ^ k) = 0)
  have hOGB : Good.card + Bad.card = O.card := by
    dsimp only [Good, Bad]
    exact card_filter_add_card_filter_not _
  have hBad_le : (Bad.card : ℝ) ≤ x / 8 := by
    let SW : Set ℕ := {m : ℕ | (m : ℝ) ≤ 8 * x + (k : ℝ) ∧
      coeff m (qm ^ k) ≠ 0}
    have hSW_fin : SW.Finite := by
      refine (Set.finite_Iic ⌊8 * x + (k : ℝ)⌋₊).subset fun m hm => ?_
      exact Nat.le_floor hm.1
    let BadImg := Bad.image (fun n => 8 * n + k)
    have hsub : (BadImg : Set ℕ) ⊆ SW := by
      intro m hm
      obtain ⟨n, hn, rfl⟩ := mem_image.mp (mem_coe.mp hm)
      have hnO : n ∈ O := (mem_filter.mp hn).1
      have hne : coeff (8 * n + k) (qm ^ k) ≠ 0 := (mem_filter.mp hn).2
      have hnNx : n ≤ Nx := (hO_sub n hnO).1
      have hnx : (n : ℝ) ≤ x := le_trans (by exact_mod_cast hnNx) hNx_le
      refine ⟨?_, hne⟩
      push_cast; linarith
    have hinj : Function.Injective (fun n : ℕ => 8 * n + k) := fun a b h => by
      dsimp only at h; omega
    have hcard_eq : Bad.card = BadImg.card := (card_image_of_injective Bad hinj).symm
    have hle_ncard : BadImg.card ≤ SW.ncard := by
      rw [← Set.ncard_coe_finset BadImg]
      exact Set.ncard_le_ncard hsub hSW_fin
    have hle_real : (Bad.card : ℝ) ≤ (SW.ncard : ℝ) := by
      rw [hcard_eq]; exact_mod_cast hle_ncard
    exact hle_real.trans hsparse
  have hO_gt_half : x / 2 ≤ (O.card : ℝ) := by
    rw [hO_card]
    have h1 : Nx + 1 ≤ D2 * qa (2 * (J + 1)) := by omega
    have h2 : (2 : ℕ) * qa (2 * (J + 1)) = (J + 1) * (3 * (J + 1) + 1) :=
      qd (J + 1)
    have h3 : qa (2 * (J + 1)) ≤ 2 * J ^ 2 := by nlinarith
    have h4 : Nx + 1 ≤ 2 * (D2 * J ^ 2) := by
      calc Nx + 1 ≤ D2 * qa (2 * (J + 1)) := h1
        _ ≤ D2 * (2 * J ^ 2) := Nat.mul_le_mul_left D2 h3
        _ = 2 * (D2 * J ^ 2) := by ring
    have h4r : (Nx : ℝ) + 1 ≤ 2 * ((D2 * J ^ 2 : ℕ) : ℝ) := by exact_mod_cast h4
    linarith
  have hGood_ge : 3 * x / 8 ≤ (Good.card : ℝ) := by
    have hOGB_r : (Good.card : ℝ) + (Bad.card : ℝ) = (O.card : ℝ) := by exact_mod_cast hOGB
    linarith
  let Ev : Finset ℕ := (range (Nx + 1)).filter (fun r => Even (Nat.partitionNumber r))
  have hEv_eq : Ev.card = ({n : ℕ | (n : ℝ) ≤ x ∧ Even (Nat.partitionNumber n)}).ncard := by
    rw [← Set.ncard_coe_finset Ev]
    congr 1
    ext n
    simp only [Ev, mem_coe, mem_filter, mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hn, hev⟩
      have : (n : ℝ) ≤ (Nx : ℝ) := by exact_mod_cast (show n ≤ Nx by omega)
      exact ⟨this.trans hNx_le, hev⟩
    · rintro ⟨hn, hev⟩
      have : n ≤ Nx := Nat.le_floor hn
      exact ⟨by omega, hev⟩
  have hGood_sub : Good ⊆ (Ev ×ˢ qj D2 Nx).image (fun p => p.1 + D2 * qa p.2) := by
    intro n hn
    have hnO : n ∈ O := (mem_filter.mp hn).1
    have hzero : coeff (8 * n + k) (qm ^ k) = 0 := (mem_filter.mp hn).2
    obtain ⟨hnNx, hodd⟩ := hO_sub n hnO
    obtain ⟨i, hi, hev⟩ := qt hzero hodd
    have hile : D2 * qa i ≤ n := (qi hD2_pos).mp hi
    have hiNx : i ∈ qj D2 Nx := (qi hD2_pos).mpr (le_trans hile hnNx)
    set r := n - D2 * qa i
    have hrEv : r ∈ Ev := by
      rw [mem_filter, mem_range]
      exact ⟨by omega, hev⟩
    exact mem_image.mpr ⟨(r, i), mem_product.mpr ⟨hrEv, hiNx⟩, by
      dsimp only [r]; omega⟩
  have hGood_le : Good.card ≤ Ev.card * (qj D2 Nx).card := by
    calc Good.card
        ≤ ((Ev ×ˢ qj D2 Nx).image (fun p => p.1 + D2 * qa p.2)).card :=
          card_le_card hGood_sub
      _ ≤ (Ev ×ˢ qj D2 Nx).card := card_image_le
      _ = Ev.card * (qj D2 Nx).card := card_product _ _
  have hIdx_le : (qj D2 Nx).card ≤ 2 * J + 2 := by
    have hsub : qj D2 Nx ⊆ range (2 * J + 2) := by
      intro i hi
      rw [mem_range]
      have hile : D2 * qa i ≤ Nx := (qi hD2_pos).mp hi
      have hlt : D2 * qa i < D2 * qa (2 * (J + 1)) := lt_of_le_of_lt hile hJ_gt
      have hlt2 : qa i < qa (2 * (J + 1)) := Nat.lt_of_mul_lt_mul_left hlt
      have hlt3 : i < 2 * (J + 1) := qe.lt_iff_lt.mp hlt2
      omega
    exact (card_le_card hsub).trans (by rw [card_range])
  have h2J2_bound : (D : ℝ) * ((2 * J + 2 : ℕ) : ℝ) ≤ 2 * sqrt x := by
    have hsq_nat : (2 * J + 2) ^ 2 ≤ 5 * J ^ 2 := by nlinarith
    have hpent_ge : 3 * J ^ 2 ≤ 2 * qa (2 * J) := by
      have := qd J; nlinarith
    have h3 : 3 * (D2 * J ^ 2) ≤ 2 * Nx := by
      calc 3 * (D2 * J ^ 2) = D2 * (3 * J ^ 2) := by ring
        _ ≤ D2 * (2 * qa (2 * J)) := Nat.mul_le_mul_left D2 hpent_ge
        _ = 2 * (D2 * qa (2 * J)) := by ring
        _ ≤ 2 * Nx := Nat.mul_le_mul_left 2 hJ_le
    have hsq_real : ((D : ℝ) * ((2 * J + 2 : ℕ) : ℝ)) ^ 2 ≤ (2 * sqrt x) ^ 2 := by
      have h1 : ((2 * J + 2 : ℕ) : ℝ) ^ 2 ≤ 5 * (J : ℝ) ^ 2 := by exact_mod_cast hsq_nat
      have h2 : 3 * ((D2 : ℝ) * (J : ℝ) ^ 2) ≤ 2 * (Nx : ℝ) := by exact_mod_cast h3
      rw [mul_pow, ← hD2_cast, mul_pow, sq_sqrt hx_pos.le]
      nlinarith only [h1, h2, hNx_le, hD2_cast, Nat.cast_nonneg (α := ℝ) D2]
    nlinarith only [hsq_real, sqrt_nonneg x, Nat.cast_nonneg (α := ℝ) D,
      Nat.cast_nonneg (α := ℝ) (2 * J + 2)]
  have hGood_le_r : (Good.card : ℝ) ≤ (Ev.card : ℝ) * ((2 * J + 2 : ℕ) : ℝ) := by
    have hnat : Good.card ≤ Ev.card * (2 * J + 2) := hGood_le.trans (Nat.mul_le_mul_left _ hIdx_le)
    exact_mod_cast hnat
  have hmul : (D : ℝ) * (3 * x / 8) ≤ (Ev.card : ℝ) * (2 * sqrt x) := by
    calc (D : ℝ) * (3 * x / 8)
        ≤ (D : ℝ) * (Good.card : ℝ) := by nlinarith only [hGood_ge, Nat.cast_nonneg (α := ℝ) D]
      _ ≤ (D : ℝ) * ((Ev.card : ℝ) * ((2 * J + 2 : ℕ) : ℝ)) := by
            nlinarith only [hGood_le_r, Nat.cast_nonneg (α := ℝ) D]
      _ = (Ev.card : ℝ) * ((D : ℝ) * ((2 * J + 2 : ℕ) : ℝ)) := by ring
      _ ≤ (Ev.card : ℝ) * (2 * sqrt x) := by
            nlinarith only [h2J2_bound, Nat.cast_nonneg (α := ℝ) Ev.card]
  have hsqrt_pos : 0 < sqrt x := sqrt_pos.mpr hx_pos
  have hx_eq : x = sqrt x * sqrt x := (mul_self_sqrt hx_pos.le).symm
  rw [← hEv_eq, ← hD_cast]
  nlinarith only [hmul, hsqrt_pos, hx_eq, Nat.cast_nonneg (α := ℝ) D,
    Nat.cast_nonneg (α := ℝ) Ev.card]

end OMA.PartitionParityBellaicheNicolasEvenR2H1

/- ### Section 5: Main theorem -/

theorem OMA.solution : OMA.R_PartitionParity_bellaiche_nicolas_even_R2.H1 := by
  refine Filter.eventually_atTop.mpr ⟨1, fun x _ t ht hD hsparse => ?_⟩
  exact OMA.PartitionParityBellaicheNicolasEvenR2H1.bellaiche_nicolas_conv_bound x t ht hD hsparse

