import OMAStatements.S_oeis_a207386
import Mathlib

namespace QDual

open Polynomial

section
variable {R : Type*} [CommRing R] (b c A a : R) (N : ℕ)

/-- `(A; b)_n`. -/
def poc (n : ℕ) : R := ∏ i ∈ Finset.range n, (1 - A * b ^ i)

/-- `(z; c)_n` as a polynomial in `z`. -/
noncomputable def pz (n : ℕ) : R[X] := ∏ i ∈ Finset.range n, (1 - X * C (c ^ i))

/-- the dual series -/
noncomputable def g : R[X] :=
  ∑ k ∈ Finset.range N, C (a * c ^ k * poc c a k) * (pz c k).comp (C c * X)

lemma pz_succ (n : ℕ) : pz c (n+1) = (1 - X) * (pz c n).comp (C c * X) := by
  unfold pz
  rw [Finset.prod_range_succ', mul_comm, prod_comp]
  congr 1
  · simp
  · refine Finset.prod_congr rfl fun i _ => ?_
    simp [pow_succ]
    ring

lemma pz_succ' (n : ℕ) : pz c (n+1) = pz c n * (1 - X * C (c ^ n)) :=
  Finset.prod_range_succ _ _

include b in
lemma g_comp (hbc : b * c = 1) :
    (g c a N).comp (C b * X) = ∑ k ∈ Finset.range N, C (a * c ^ k * poc c a k) * pz c k := by
  unfold g
  rw [← coe_compRingHom_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [coe_compRingHom_apply, mul_comp, C_comp, comp_assoc]
  congr 1
  have : (C c * X : R[X]).comp (C b * X) = X := by
    rw [mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul, mul_comm c b, hbc, C_1, one_mul]
  rw [this, comp_X]

lemma g_eq (hbc : b * c = 1) (hA : A * a = 1) (h0 : poc c a N = 0) :
    (1 - X) * g c a N = 1 - C A * X * (g c a N).comp (C b * X) := by
  have key : ∀ n, ∑ k ∈ Finset.range n, (C (a * c ^ k * poc c a k) * pz c (k+1)
      + C A * X * (C (a * c ^ k * poc c a k) * pz c k)) = 1 - C (poc c a n) * pz c n := by
    intro n
    induction n with
    | zero => simp [poc, pz]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      have e : poc c a (n+1) = poc c a n * (1 - a * c ^ n) := Finset.prod_range_succ _ _
      rw [e, pz_succ']
      have hA' : (C A * C a : R[X]) = 1 := by rw [← C_mul, hA, C_1]
      simp only [C_mul, C_sub, C_1]
      linear_combination (C (c ^ n) * C (poc c a n) * pz c n * X) * hA'
  have h := key N
  rw [h0, C_0, zero_mul, sub_zero, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← g_comp b c a N hbc] at h
  refine eq_sub_of_add_eq (Eq.trans ?_ h)
  congr 1
  unfold g
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pz_succ]
  exact mul_left_comm (1 - X : R[X]) _ _

lemma g_coeff (hbc : b * c = 1) (hA : A * a = 1) (h0 : poc c a N = 0) (n : ℕ) :
    (g c a N).coeff n = poc b A n := by
  have h := g_eq b c A a N hbc hA h0
  induction n with
  | zero =>
    have := congrArg (fun f => coeff f 0) h
    simp [sub_mul, mul_assoc] at this
    simpa [poc] using this
  | succ n ih =>
    have := congrArg (fun f => coeff f (n+1)) h
    simp only [sub_mul, one_mul, coeff_sub, coeff_X_mul, mul_assoc, coeff_C_mul,
      coeff_one, comp_C_mul_X_coeff] at this
    rw [ih] at this
    have e : poc b A (n+1) = poc b A n * (1 - A * b ^ n) := Finset.prod_range_succ _ _
    rw [e]
    simp at this
    linear_combination this

/-- The duality, at `z = 1`. -/
lemma dual (hbc : b * c = 1) (hA : A * a = 1) (h0 : poc c a N = 0)
    (hN : ∀ n, N ≤ n → poc b A n = 0) :
    ∑ n ∈ Finset.range N, poc b A n =
      ∑ k ∈ Finset.range N, a * c ^ k * poc c a k * poc c c k := by
  have h1 : g c a N = ∑ n ∈ Finset.range N, C (poc b A n) * X ^ n := by
    ext n
    rw [g_coeff b c A a N hbc hA h0, finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    split_ifs with h
    · rfl
    · exact hN n (by simpa using h)
  have h2 := congrArg (eval 1) h1
  rw [eval_finsetSum] at h2
  simp only [eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one] at h2
  rw [← h2]
  unfold g
  rw [eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [eval_mul, eval_C, eval_comp]
  congr 1
  simp only [pz, poc, eval_prod, eval_mul, eval_C, eval_X, mul_one, eval_sub, eval_one, eval_pow]

/-- With `A = p`, `b = p²`, `a = q`, `c = q²`. -/
lemma main_ring (p q : R) (hpq : p * q = 1)
    (h1 : ∀ n, N ≤ n → ∏ k ∈ Finset.range n, (1 - p ^ (2*k+1)) = 0)
    (h2 : ∀ n, N ≤ n → ∏ k ∈ Finset.range n, (1 - q ^ (k+1)) = 0)
    (h3 : ∏ k ∈ Finset.range N, (1 - q ^ (2*k+1)) = 0) :
    ∑ n ∈ Finset.range N, ∏ k ∈ Finset.range n, (1 - p ^ (2*k+1)) =
      ∑ n ∈ Finset.range N, (-1) ^ n * ∏ k ∈ Finset.range n, (1 - q ^ (k+1)) := by
  have e1 : ∀ (x : R) n, poc (x^2) x n = ∏ k ∈ Finset.range n, (1 - x ^ (2*k+1)) := by
    intro x n
    refine Finset.prod_congr rfl fun i _ => ?_
    ring
  have hd := dual (p^2) (q^2) p q N (by rw [← mul_pow, hpq, one_pow]) hpq (by rw [e1, h3])
    (fun n hn => by rw [e1, h1 n hn])
  simp only [e1] at hd
  rw [hd]
  have e2 : ∀ k, (∏ i ∈ Finset.range k, (1 - q ^ (2*i+1))) * poc (q^2) (q^2) k =
      ∏ i ∈ Finset.range (2*k), (1 - q ^ (i+1)) := by
    intro k
    induction k with
    | zero => simp [poc]
    | succ k ih =>
      rw [show 2 * (k+1) = 2*k+1+1 by ring, Finset.prod_range_succ, Finset.prod_range_succ,
        Finset.prod_range_succ, ← ih]
      have e : poc (q^2) (q^2) (k+1) = poc (q^2) (q^2) k * (1 - q^2 * (q^2) ^ k) :=
        Finset.prod_range_succ _ _
      rw [e]; ring
  have e3 : ∀ m, ∑ k ∈ Finset.range m, q * (q^2) ^ k *
      (∏ i ∈ Finset.range k, (1 - q ^ (2*i+1))) * poc (q^2) (q^2) k =
      ∑ n ∈ Finset.range (2*m), (-1) ^ n * ∏ k ∈ Finset.range n, (1 - q ^ (k+1)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, show 2 * (m+1) = 2*m+1+1 by ring, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.prod_range_succ _ (2*m), mul_assoc, e2]
      have s1 : (-1 : R) ^ (2*m) = 1 := by rw [pow_mul]; simp
      rw [pow_succ (-1 : R), s1, ← pow_mul]
      generalize ∏ x ∈ Finset.range (2*m), (1 - q ^ (x+1)) = P
      ring
  rw [e3]
  symm
  refine Finset.sum_subset (fun x hx => ?_) (fun x _ hx => ?_)
  · simp only [Finset.mem_range] at hx ⊢; omega
  · rw [h2 x (by simpa using hx), mul_zero]
end

end QDual
namespace QDual
open PowerSeries
lemma final (q : ℚ⟦X⟧) (hq : PowerSeries.constantCoeff q = 1) (n : ℕ) :
    coeff n (∑ m ∈ Finset.range (n + 1), q⁻¹ ^ (m ^ 2) * ∏ k ∈ Finset.Icc 1 m, (q ^ (2 * k - 1) - 1))
    = coeff n (∑ m ∈ Finset.range (n + 1), ∏ k ∈ Finset.Icc 1 m, (q ^ k - 1)) := by
  have hpq : q⁻¹ * q = 1 := PowerSeries.inv_mul_cancel q (by rw [hq]; exact one_ne_zero)
  have hp : PowerSeries.constantCoeff q⁻¹ = 1 := by
    have := congrArg (PowerSeries.constantCoeff (R := ℚ)) hpq
    simpa [hq] using this
  set p := q⁻¹ with hpdef
  have icc : ∀ (f : ℕ → ℚ⟦X⟧) m, ∏ k ∈ Finset.Icc 1 m, f k = ∏ k ∈ Finset.range m, f (k+1) := by
    intro f m
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.prod_Icc_succ_top (by omega), ih, Finset.prod_range_succ]
  have e1 : ∀ m, p ^ (m^2) * ∏ k ∈ Finset.Icc 1 m, (q ^ (2 * k - 1) - 1) =
      ∏ k ∈ Finset.range m, (1 - p ^ (2*k+1)) := by
    intro m
    rw [icc]
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ, ← ih,
        show 2 * (m+1) - 1 = 2*m+1 by omega, show (m+1)^2 = m^2 + (2*m+1) by ring, pow_add]
      have : p ^ (2*m+1) * q ^ (2*m+1) = 1 := by rw [← mul_pow, hpq, one_pow]
      linear_combination (p ^ (m^2) * ∏ k ∈ Finset.range m, (q ^ (2 * (k + 1) - 1) - 1)) * this
  have e2 : ∀ m, ∏ k ∈ Finset.Icc 1 m, (q ^ k - 1) =
      (-1) ^ m * ∏ k ∈ Finset.range m, (1 - q ^ (k+1)) := by
    intro m
    rw [icc, ← Finset.card_range m, ← Finset.prod_const, Finset.card_range,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    ring
  simp only [e1, e2]
  have dv : ∀ (x : ℚ⟦X⟧) (e : ℕ → ℕ), PowerSeries.constantCoeff x = 1 → ∀ m, n + 1 ≤ m →
      (X : ℚ⟦X⟧) ^ (n+1) ∣ ∏ k ∈ Finset.range m, (1 - x ^ e k) := by
    intro x e hx m hm
    refine (pow_dvd_pow X hm).trans ?_
    have := Finset.prod_dvd_prod_of_dvd (s := Finset.range m) (fun _ => (X : ℚ⟦X⟧))
      (fun k => 1 - x ^ e k) (fun i _ => by rw [X_dvd_iff]; simp [hx])
    simpa using this
  let I := Ideal.span {(X : ℚ⟦X⟧) ^ (n+1)}
  let π := Ideal.Quotient.mk I
  have zr : ∀ y, (X : ℚ⟦X⟧) ^ (n+1) ∣ y → π y = 0 := fun y hy =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hy)
  have h := main_ring (n+1) (π p) (π q) (by rw [← map_mul, hpq, map_one])
    (fun m hm => by simpa using zr _ (dv p (fun k => 2*k+1) hp m hm))
    (fun m hm => by simpa using zr _ (dv q (fun k => k+1) hq m hm))
    (by simpa using zr _ (dv q (fun k => 2*k+1) hq (n+1) le_rfl))
  have h' : π (∑ m ∈ Finset.range (n+1), ∏ k ∈ Finset.range m, (1 - p ^ (2*k+1))) =
      π (∑ m ∈ Finset.range (n+1), (-1) ^ m * ∏ k ∈ Finset.range m, (1 - q ^ (k+1))) := by
    simpa using h
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, X_pow_dvd_iff] at h'
  have := h' n (Nat.lt_succ_self n)
  rwa [map_sub, sub_eq_zero] at this

end QDual

theorem OMA.solution : type_of% @OMA.S_oeis_a207386.main := by
  intro n
  refine QDual.final _ ?_ n
  simp [OMA.S_oeis_a207386.q]
