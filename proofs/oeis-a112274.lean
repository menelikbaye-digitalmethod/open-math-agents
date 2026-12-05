import OMAStatements.S_oeis_a112274
import Mathlib

-- Problem: OEIS A112274, Cesaro mean of the partial sums tends to 0 (DISPROOF).
-- Skeleton by opus-c2-lead; lemmas by opus-c2-p1a, opus-c2-p1b, opus-c2-p2, sonnet-c2-p3; argument by codex-terra.
--
-- Argument. Let zeta = exp(3 pi i / 5) and z = zeta * x with 0 <= x < 1.
-- (Part 1, bridge) P K L := X * prod_{k=1..K} numP k * denP k L in Z[X], where denP uses the
--   truncated geometric sums tgeo e L = sum_{i<=L} X^(e i). Its coefficients agree with a n for
--   n <= min K L; its value at z times the denominators equals z * prod (numerators * corrections);
--   its coefficients are dominated by the majorant majP (signs flipped to +), whose value at
--   0 <= y < 1 is at most exp (8 / (1 - y)^2) uniformly in K, L.
-- (Part 2, blocks) In block k the numerator residues 9,8,2,1 have Re zeta^e <= 0, the denominator
--   residues 7,3 have Re >= 1/2 and residues 6,4 have Re >= 0. Pairing 10k-9 with 10k-6 and 10k-8
--   with 10k-4 gives |den k| <= |num k|, and |den k| * 11/10 <= |num k| when x^(10k-2) >= 1/2.
-- (Part 3, Cesaro) S n / n -> 0 gives |a n| <= C (n+1), so the truncated sum is at most C/(1-x)^2.
--   With x = 1 - 1/(20N): x^(10N) >= 1/2 and 1/(1-x)^2 = 400 N^2, so (11/10)^N/4 <= 400 C N^2 + 1,
--   false for large N.

namespace OMA.A112274Lead

open Polynomial Finset

/-! ## Shared definitions -/

/-- The tenth root of unity exp(3 pi i / 5). -/
noncomputable def zeta : ℂ := Complex.exp ((3 * Real.pi / 5 : ℝ) * Complex.I)

/-- The numerator of block k evaluated at z. -/
noncomputable def numC (k : ℕ) (z : ℂ) : ℂ :=
  (1 - z ^ (10 * k - 1)) * (1 - z ^ (10 * k - 2)) * (1 - z ^ (10 * k - 8)) * (1 - z ^ (10 * k - 9))

/-- The denominator of block k evaluated at z. -/
noncomputable def denC (k : ℕ) (z : ℂ) : ℂ :=
  (1 - z ^ (10 * k - 3)) * (1 - z ^ (10 * k - 4)) * (1 - z ^ (10 * k - 6)) * (1 - z ^ (10 * k - 7))

/-- The correction factors produced by truncating the four geometric series of block k. -/
noncomputable def corrC (k L : ℕ) (z : ℂ) : ℂ :=
  (1 - z ^ ((10 * k - 3) * (L + 1))) * (1 - z ^ ((10 * k - 4) * (L + 1))) *
    (1 - z ^ ((10 * k - 6) * (L + 1))) * (1 - z ^ ((10 * k - 7) * (L + 1)))

/-- Truncated geometric series sum_{i=0..L} X^(e i). -/
noncomputable def tgeo (e L : ℕ) : ℤ[X] := ∑ i ∈ range (L + 1), (X : ℤ[X]) ^ (e * i)

/-- Numerator polynomial of block k. -/
noncomputable def numP (k : ℕ) : ℤ[X] :=
  (1 - X ^ (10 * k - 1)) * (1 - X ^ (10 * k - 2)) * (1 - X ^ (10 * k - 8)) * (1 - X ^ (10 * k - 9))

/-- Majorant of the numerator polynomial of block k (all signs +). -/
noncomputable def majNumP (k : ℕ) : ℤ[X] :=
  (1 + X ^ (10 * k - 1)) * (1 + X ^ (10 * k - 2)) * (1 + X ^ (10 * k - 8)) * (1 + X ^ (10 * k - 9))

/-- Truncated denominator expansion of block k. -/
noncomputable def denP (k L : ℕ) : ℤ[X] :=
  tgeo (10 * k - 3) L * tgeo (10 * k - 4) L * tgeo (10 * k - 6) L * tgeo (10 * k - 7) L

/-- The polynomial approximation of the generating function. -/
noncomputable def P (K L : ℕ) : ℤ[X] := X * ∏ k ∈ Icc 1 K, (numP k * denP k L)

/-- Its coefficientwise majorant. -/
noncomputable def majP (K L : ℕ) : ℤ[X] := X * ∏ k ∈ Icc 1 K, (majNumP k * denP k L)

/-! ## Part 1: the formal-to-analytic bridge -/

theorem p1a_mk_eq_iff (n : ℕ) (f g : PowerSeries ℤ) :
    Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries ℤ) ^ (n + 1)}) f =
      Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries ℤ) ^ (n + 1)}) g ↔
    ∀ m ≤ n, PowerSeries.coeff m f = PowerSeries.coeff m g := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]
  constructor
  · intro h m hm
    have := h m (Nat.lt_succ_of_le hm)
    rw [map_sub, sub_eq_zero] at this
    exact this
  · intro h m hm
    rw [map_sub, sub_eq_zero]
    exact h m (Nat.le_of_lt_succ hm)

theorem p1a_coeff_tgeo (e L m : ℕ) (he : 1 ≤ e) (hm : m ≤ L) :
    PowerSeries.coeff m ((tgeo e L : ℤ[X]) : PowerSeries ℤ) = if e ∣ m then 1 else 0 := by
  rw [Polynomial.coeff_coe, tgeo, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_X_pow]
  split_ifs with hd
  · obtain ⟨q, rfl⟩ := hd
    have hq : q ∈ range (L + 1) := by
      rw [mem_range]; nlinarith
    rw [Finset.sum_eq_single q]
    · simp
    · intro b _ hb
      rw [if_neg]
      intro h
      exact hb ((Nat.eq_of_mul_eq_mul_left he h).symm)
    · intro h
      exact absurd hq h
  · apply Finset.sum_eq_zero
    intro i _
    rw [if_neg]
    rintro rfl
    exact hd (dvd_mul_right e i)

theorem p1a_mk_tgeo (n e L : ℕ) (he : 1 ≤ e) (hL : n ≤ L) :
    Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries ℤ) ^ (n + 1)})
      ((tgeo e L : ℤ[X]) : PowerSeries ℤ) =
    Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries ℤ) ^ (n + 1)})
      (OMA.S_oeis_a112274.geo e) := by
  rw [p1a_mk_eq_iff]
  intro m hm
  rw [p1a_coeff_tgeo e L m he (hm.trans hL), OMA.S_oeis_a112274.geo, PowerSeries.coeff_mk]

theorem p1a_mk_geo_big (n e : ℕ) (he : n < e) :
    Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries ℤ) ^ (n + 1)})
      (OMA.S_oeis_a112274.geo e) = 1 := by
  have h : Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries ℤ) ^ (n + 1)})
      (OMA.S_oeis_a112274.geo e) =
      Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries ℤ) ^ (n + 1)}) 1 := by
    rw [p1a_mk_eq_iff]
    intro m hm
    rw [OMA.S_oeis_a112274.geo, PowerSeries.coeff_mk, PowerSeries.coeff_one]
    by_cases h0 : m = 0
    · simp [h0]
    · rw [if_neg h0, if_neg]
      intro hd
      exact h0 (Nat.eq_zero_of_dvd_of_lt hd (by omega))
  rw [h, map_one]

theorem p1a_mk_one_sub_big (n e : ℕ) (he : n < e) :
    Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries ℤ) ^ (n + 1)})
      (1 - PowerSeries.X ^ e) = 1 := by
  have h : Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries ℤ) ^ (n + 1)})
      (1 - PowerSeries.X ^ e) =
      Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries ℤ) ^ (n + 1)}) 1 := by
    rw [p1a_mk_eq_iff]
    intro m hm
    rw [map_sub, PowerSeries.coeff_X_pow, if_neg (by omega), sub_zero]
  rw [h, map_one]

theorem p1a_mk_factor_big (n k : ℕ) (hk : n < k) :
    Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries ℤ) ^ (n + 1)})
      (OMA.S_oeis_a112274.factor k) = 1 := by
  simp only [OMA.S_oeis_a112274.factor, map_mul]
  rw [p1a_mk_one_sub_big n (10 * k - 1) (by omega), p1a_mk_one_sub_big n (10 * k - 2) (by omega),
    p1a_mk_one_sub_big n (10 * k - 8) (by omega), p1a_mk_one_sub_big n (10 * k - 9) (by omega),
    p1a_mk_geo_big n (10 * k - 3) (by omega), p1a_mk_geo_big n (10 * k - 4) (by omega),
    p1a_mk_geo_big n (10 * k - 6) (by omega), p1a_mk_geo_big n (10 * k - 7) (by omega)]
  simp

theorem p1a_coe_block (k L : ℕ) :
    ((numP k * denP k L : ℤ[X]) : PowerSeries ℤ) =
      (1 - PowerSeries.X ^ (10 * k - 1)) * (1 - PowerSeries.X ^ (10 * k - 2)) *
        (1 - PowerSeries.X ^ (10 * k - 8)) * (1 - PowerSeries.X ^ (10 * k - 9)) *
      (((tgeo (10 * k - 3) L : ℤ[X]) : PowerSeries ℤ) * ((tgeo (10 * k - 4) L : ℤ[X]) : PowerSeries ℤ) *
        ((tgeo (10 * k - 6) L : ℤ[X]) : PowerSeries ℤ) *
        ((tgeo (10 * k - 7) L : ℤ[X]) : PowerSeries ℤ)) := by
  simp only [numP, denP, Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_one,
    Polynomial.coe_pow, Polynomial.coe_X]

theorem p1a_mk_block (n k L : ℕ) (hk : 1 ≤ k) (hL : n ≤ L) :
    Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries ℤ) ^ (n + 1)})
      ((numP k * denP k L : ℤ[X]) : PowerSeries ℤ) =
    Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries ℤ) ^ (n + 1)})
      (OMA.S_oeis_a112274.factor k) := by
  rw [p1a_coe_block, OMA.S_oeis_a112274.factor]
  simp only [map_mul]
  rw [p1a_mk_tgeo n (10 * k - 3) L (by omega) hL, p1a_mk_tgeo n (10 * k - 4) L (by omega) hL,
    p1a_mk_tgeo n (10 * k - 6) L (by omega) hL, p1a_mk_tgeo n (10 * k - 7) L (by omega) hL]

/-- Coefficients of `P K L` are the sequence values in the stable range.
Paper proof: work in `PowerSeries ℤ` modulo `X^(n+1)` (e.g. with `PowerSeries.trunc` or
`coeff_mul` and induction over the product). `tgeo e L` agrees with `geo e` below degree
`L + 1` when `e ≥ 1` (here e ≥ 1 for k ≥ 1). Each `factor k` is `1 + X^(10k-9) * (...)`, so
factors with `k > n` do not change coefficients of degree `≤ n - 1`; hence the products over
`Icc 1 K` and `Icc 1 n` agree up to degree `n - 1`, and the extra `X` shifts by one. -/
theorem coeff_P (K L n : ℕ) (hK : n ≤ K) (hL : n ≤ L) :
    (P K L).coeff n = OMA.S_oeis_a112274.a n := by
  have hc : ((∏ k ∈ Icc 1 K, (numP k * denP k L) : ℤ[X]) : PowerSeries ℤ) =
      ∏ k ∈ Icc 1 K, ((numP k * denP k L : ℤ[X]) : PowerSeries ℤ) := by
    have h0 := map_prod Polynomial.coeToPowerSeries.ringHom (fun k => numP k * denP k L) (Icc 1 K)
    simpa only [Polynomial.coeToPowerSeries.ringHom_apply] using h0
  have key : Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries ℤ) ^ (n + 1)})
      ((P K L : ℤ[X]) : PowerSeries ℤ) =
      Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries ℤ) ^ (n + 1)})
      (PowerSeries.X * ∏ k ∈ Icc 1 n, OMA.S_oeis_a112274.factor k) := by
    rw [P, Polynomial.coe_mul, Polynomial.coe_X, map_mul, map_mul, hc, map_prod, map_prod]
    congr 1
    rw [Finset.prod_congr rfl (fun k hk => p1a_mk_block n k L (mem_Icc.1 hk).1 hL)]
    symm
    apply Finset.prod_subset
    · intro k hk
      simp only [mem_Icc] at hk ⊢
      omega
    · intro k hk hk'
      simp only [mem_Icc] at hk hk'
      exact p1a_mk_factor_big n k (by omega)
  have h := (p1a_mk_eq_iff n _ _).1 key n le_rfl
  rw [Polynomial.coeff_coe] at h
  rw [h, OMA.S_oeis_a112274.a]

theorem p1b_aeval_tgeo {R : Type*} [CommRing R] (e L : ℕ) (z : R) :
    aeval z (tgeo e L) = ∑ i ∈ range (L + 1), (z ^ e) ^ i := by
  simp only [tgeo, map_sum, map_pow, aeval_X, pow_mul]

theorem p1b_tgeo_mul {R : Type*} [CommRing R] (e L : ℕ) (z : R) :
    aeval z (tgeo e L) * (1 - z ^ e) = 1 - z ^ (e * (L + 1)) := by
  rw [p1b_aeval_tgeo, geom_sum_mul_neg, pow_mul]

theorem p1b_block_mul (k L : ℕ) (z : ℂ) :
    aeval z (numP k * denP k L) * denC k z = numC k z * corrC k L z := by
  simp only [numP, denP, numC, denC, corrC, map_mul, map_sub, map_one, map_pow, aeval_X]
  rw [← p1b_tgeo_mul (10 * k - 3) L z, ← p1b_tgeo_mul (10 * k - 4) L z,
    ← p1b_tgeo_mul (10 * k - 6) L z, ← p1b_tgeo_mul (10 * k - 7) L z]
  ring

/-- Evaluation identity, a pure ring computation.
Paper proof: `aeval` is a ring hom; `(1 - z^e) * sum_{i ≤ L} (z^e)^i = 1 - z^(e(L+1))`
(`mul_neg_geom_sum`, after `pow_mul`); regroup with `Finset.prod_mul_distrib`. -/
theorem aeval_P_mul_den (K L : ℕ) (z : ℂ) :
    aeval z (P K L) * ∏ k ∈ Icc 1 K, denC k z = z * ∏ k ∈ Icc 1 K, (numC k z * corrC k L z) := by
  rw [P, map_mul, aeval_X, map_prod, mul_assoc, ← prod_mul_distrib]
  congr 1
  exact prod_congr rfl (fun k _ => p1b_block_mul k L z)

theorem p1b_dom_mul {f F g G : ℤ[X]} (hf : ∀ n, |f.coeff n| ≤ F.coeff n)
    (hg : ∀ n, |g.coeff n| ≤ G.coeff n) : ∀ n, |(f * g).coeff n| ≤ (F * G).coeff n := by
  intro n
  rw [coeff_mul, coeff_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  rw [abs_mul]
  exact mul_le_mul (hf _) (hg _) (abs_nonneg _) ((abs_nonneg _).trans (hf _))

theorem p1b_dom_prod (s : Finset ℕ) (f F : ℕ → ℤ[X])
    (h : ∀ i ∈ s, ∀ n, |(f i).coeff n| ≤ (F i).coeff n) :
    ∀ n, |(∏ i ∈ s, f i).coeff n| ≤ (∏ i ∈ s, F i).coeff n := by
  induction s using Finset.induction_on with
  | empty => intro n; simp only [prod_empty, coeff_one]; split_ifs <;> norm_num
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    exact p1b_dom_mul (h a (mem_insert_self a s)) (ih (fun i hi => h i (mem_insert_of_mem hi)))

theorem p1b_dom_self (p : ℤ[X]) (hp : ∀ n, 0 ≤ p.coeff n) : ∀ n, |p.coeff n| ≤ p.coeff n :=
  fun n => (abs_of_nonneg (hp n)).le

theorem p1b_tgeo_nonneg (e L : ℕ) : ∀ n, 0 ≤ (tgeo e L).coeff n := by
  intro n
  rw [tgeo, finsetSum_coeff]
  exact sum_nonneg (fun i _ => by rw [coeff_X_pow]; split_ifs <;> norm_num)

theorem p1b_dom_one_sub (e : ℕ) :
    ∀ n, |((1 : ℤ[X]) - X ^ e).coeff n| ≤ ((1 : ℤ[X]) + X ^ e).coeff n := by
  intro n
  simp only [coeff_sub, coeff_add, coeff_one, coeff_X_pow]
  split_ifs <;> norm_num

theorem p1b_dom_denP (k L : ℕ) : ∀ n, |(denP k L).coeff n| ≤ (denP k L).coeff n := by
  unfold denP
  exact p1b_dom_mul (p1b_dom_mul (p1b_dom_mul (p1b_dom_self _ (p1b_tgeo_nonneg _ _))
    (p1b_dom_self _ (p1b_tgeo_nonneg _ _))) (p1b_dom_self _ (p1b_tgeo_nonneg _ _)))
    (p1b_dom_self _ (p1b_tgeo_nonneg _ _))

theorem p1b_dom_numP (k : ℕ) : ∀ n, |(numP k).coeff n| ≤ (majNumP k).coeff n := by
  unfold numP majNumP
  exact p1b_dom_mul (p1b_dom_mul (p1b_dom_mul (p1b_dom_one_sub _) (p1b_dom_one_sub _))
    (p1b_dom_one_sub _)) (p1b_dom_one_sub _)

/-- The majorant dominates the coefficients.
Paper proof: if `|p.coeff n| ≤ p'.coeff n` and `|q.coeff n| ≤ q'.coeff n` for all `n` (so p', q'
have nonnegative coefficients) then the same holds for `p * q` and `p' * q'` by `coeff_mul` and
the triangle inequality. Base cases: `1 - X^e` versus `1 + X^e` (true also for e = 0), `X`, and
`tgeo` against itself. Induct over `Finset.prod`. -/
theorem abs_coeff_P_le (K L n : ℕ) : |(P K L).coeff n| ≤ (majP K L).coeff n := by
  rw [P, majP]
  exact p1b_dom_mul (p1b_dom_self X (fun m => by rw [coeff_X]; split_ifs <;> norm_num))
    (p1b_dom_prod _ _ _ (fun k _ => p1b_dom_mul (p1b_dom_numP k) (p1b_dom_denP k L))) n

theorem p1b_tgeo_le {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) (e L : ℕ) (he : 1 ≤ e) :
    aeval y (tgeo e L) ≤ 1 + y ^ e / (1 - y) := by
  have hu0 : 0 ≤ y ^ e := pow_nonneg hy0 e
  have hu1 : y ^ e ≤ y := pow_le_of_le_one hy0 hy1.le (by omega)
  have h1y : 0 < 1 - y := by linarith
  have h1u : 0 < 1 - y ^ e := by linarith
  have hS : aeval y (tgeo e L) * (1 - y ^ e) = 1 - y ^ (e * (L + 1)) := p1b_tgeo_mul e L y
  have hp : 0 ≤ y ^ (e * (L + 1)) := pow_nonneg hy0 _
  have hq : y ^ e ≤ y ^ e * (1 - y ^ e) / (1 - y) := by
    rw [le_div_iff₀ h1y]; nlinarith [mul_le_mul_of_nonneg_left hu1 hu0]
  have hR : (1 + y ^ e / (1 - y)) * (1 - y ^ e) =
      (1 - y ^ e) + y ^ e * (1 - y ^ e) / (1 - y) := by ring
  refine le_of_mul_le_mul_right ?_ h1u
  rw [hS, hR]; linarith

theorem p1b_one_add_le_exp {u w : ℝ} (huw : u ≤ w) : 1 + u ≤ Real.exp w := by
  have h1 := Real.add_one_le_exp u
  have h2 := Real.exp_le_exp.2 huw
  linarith

theorem p1b_prod4 {a b c d E : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (ha' : a ≤ E) (hb' : b ≤ E) (hc' : c ≤ E) (hd' : d ≤ E) :
    a * b * c * d ≤ E ^ 4 ∧ 0 ≤ a * b * c * d := by
  have hE : 0 ≤ E := ha.trans ha'
  refine ⟨?_, mul_nonneg (mul_nonneg (mul_nonneg ha hb) hc) hd⟩
  calc a * b * c * d ≤ E * E * E * E :=
        mul_le_mul (mul_le_mul (mul_le_mul ha' hb' hb hE) hc' hc (mul_nonneg hE hE)) hd' hd
          (mul_nonneg (mul_nonneg hE hE) hE)
    _ = E ^ 4 := by ring

theorem p1b_block_le (k L : ℕ) (hk : 1 ≤ k) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    0 ≤ aeval y (majNumP k * denP k L) ∧
      aeval y (majNumP k * denP k L) ≤ Real.exp (8 * (y ^ k / (1 - y))) := by
  have h1y : 0 < 1 - y := by linarith
  have hyk : y ^ k ≤ y ^ k / (1 - y) := by
    rw [le_div_iff₀ h1y]; nlinarith [pow_nonneg hy0 k]
  have hpe : ∀ e, k ≤ e → y ^ e ≤ y ^ k := fun e he => pow_le_pow_of_le_one hy0 hy1.le he
  have hnum : ∀ e, k ≤ e → 0 ≤ 1 + y ^ e ∧ 1 + y ^ e ≤ Real.exp (y ^ k / (1 - y)) :=
    fun e he => ⟨by positivity, p1b_one_add_le_exp ((hpe e he).trans hyk)⟩
  have hden : ∀ e, k ≤ e →
      0 ≤ aeval y (tgeo e L) ∧ aeval y (tgeo e L) ≤ Real.exp (y ^ k / (1 - y)) := by
    intro e he
    refine ⟨?_, (p1b_tgeo_le hy0 hy1 e L (by omega)).trans (p1b_one_add_le_exp ?_)⟩
    · rw [p1b_aeval_tgeo]; exact sum_nonneg (fun i _ => by positivity)
    · exact div_le_div_of_nonneg_right (hpe e he) h1y.le
  obtain ⟨n1, b1⟩ := hnum (10 * k - 1) (by omega)
  obtain ⟨n2, b2⟩ := hnum (10 * k - 2) (by omega)
  obtain ⟨n3, b3⟩ := hnum (10 * k - 8) (by omega)
  obtain ⟨n4, b4⟩ := hnum (10 * k - 9) (by omega)
  obtain ⟨d1, c1⟩ := hden (10 * k - 3) (by omega)
  obtain ⟨d2, c2⟩ := hden (10 * k - 4) (by omega)
  obtain ⟨d3, c3⟩ := hden (10 * k - 6) (by omega)
  obtain ⟨d4, c4⟩ := hden (10 * k - 7) (by omega)
  have hE : Real.exp (8 * (y ^ k / (1 - y))) = Real.exp (y ^ k / (1 - y)) ^ 8 := by
    rw [← Real.exp_nat_mul]; norm_num
  simp only [majNumP, denP, map_mul, map_add, map_one, map_pow, aeval_X]
  rw [hE]
  obtain ⟨A, nA⟩ := p1b_prod4 n1 n2 n3 n4 b1 b2 b3 b4
  obtain ⟨B, nB⟩ := p1b_prod4 d1 d2 d3 d4 c1 c2 c3 c4
  refine ⟨mul_nonneg nA nB, ?_⟩
  calc _ ≤ Real.exp (y ^ k / (1 - y)) ^ 4 * Real.exp (y ^ k / (1 - y)) ^ 4 :=
        mul_le_mul A B nB (by positivity)
    _ = Real.exp (y ^ k / (1 - y)) ^ 8 := by ring

/-- Uniform bound for the majorant on [0, 1).
Paper proof: `aeval y (majP K L) = y * prod_k prod_{4 num e} (1 + y^e) * prod_{4 den e} tgeo_e(y)`.
`1 + u ≤ exp u`, and `tgeo_e(y) ≤ 1/(1 - y^e) = 1 + y^e/(1 - y^e) ≤ exp (y^e/(1-y))` for e ≥ 1.
All eight exponents of block k are ≥ k, so the exponent sum is at most
`8 * sum_k y^k / (1 - y) ≤ 8 / (1 - y)^2`; finally `y ≤ 1`. -/
theorem aeval_majP_le (K L : ℕ) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    aeval y (majP K L) ≤ Real.exp (8 / (1 - y) ^ 2) := by
  have h1y : 0 < 1 - y := by linarith
  rw [majP, map_mul, aeval_X, map_prod]
  have hB := fun k (hk : k ∈ Icc 1 K) => p1b_block_le k L (mem_Icc.1 hk).1 hy0 hy1
  have hI : Icc 1 K = Ico 1 (K + 1) := by ext; simp only [mem_Icc, mem_Ico]; omega
  have hg : ∑ k ∈ Icc 1 K, y ^ k ≤ 1 / (1 - y) := by
    rw [hI]
    refine (geom_sum_Ico_le_of_lt_one hy0 hy1).trans ?_
    rw [pow_one]
    exact div_le_div_of_nonneg_right hy1.le h1y.le
  calc y * ∏ k ∈ Icc 1 K, aeval y (majNumP k * denP k L)
      ≤ 1 * ∏ k ∈ Icc 1 K, Real.exp (8 * (y ^ k / (1 - y))) :=
        mul_le_mul hy1.le (prod_le_prod (fun k hk => (hB k hk).1) (fun k hk => (hB k hk).2))
          (prod_nonneg (fun k hk => (hB k hk).1)) zero_le_one
    _ = Real.exp (∑ k ∈ Icc 1 K, 8 * (y ^ k / (1 - y))) := by rw [one_mul, Real.exp_sum]
    _ ≤ Real.exp (8 / (1 - y) ^ 2) := by
        apply Real.exp_le_exp.2
        rw [← mul_sum, ← sum_div]
        calc 8 * ((∑ k ∈ Icc 1 K, y ^ k) / (1 - y)) ≤ 8 * ((1 / (1 - y)) / (1 - y)) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hg h1y.le) (by norm_num)
          _ = 8 / (1 - y) ^ 2 := by rw [div_div, sq, one_div, ← div_eq_mul_inv]

/-- Tail bound for a polynomial with nonnegative coefficients.
Paper proof: for `n > L`, `x^n = (x/y)^n y^n ≤ (x/y)^(L+1) y^n` since `0 ≤ x/y ≤ 1`; sum, then
`sum_{n < D} p.coeff n * y^n ≤ aeval y p` (nonnegative terms; `aeval_eq_sum_range`, and
coefficients vanish beyond `natDegree`). -/
theorem tail_le (p : ℤ[X]) (hp : ∀ n, 0 ≤ p.coeff n) (L D : ℕ) {x y : ℝ} (hx : 0 ≤ x)
    (hxy : x ≤ y) (hy : 0 < y) :
    ∑ n ∈ (range D).filter (fun n => L < n), (p.coeff n : ℝ) * x ^ n ≤
      (x / y) ^ (L + 1) * aeval y p := by
  have hq0 : 0 ≤ x / y := div_nonneg hx hy.le
  have hq1 : x / y ≤ 1 := (div_le_one hy).2 hxy
  have hc : ∀ n, (0 : ℝ) ≤ p.coeff n := fun n => by exact_mod_cast hp n
  have hterm : ∀ n, L < n →
      (p.coeff n : ℝ) * x ^ n ≤ (x / y) ^ (L + 1) * ((p.coeff n : ℝ) * y ^ n) := by
    intro n hn
    have h1 : x ^ n ≤ (x / y) ^ (L + 1) * y ^ n :=
      calc x ^ n = (x / y) ^ n * y ^ n := by
            rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hy.ne')]
        _ ≤ (x / y) ^ (L + 1) * y ^ n :=
            mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hq0 hq1 hn) (pow_nonneg hy.le _)
    calc (p.coeff n : ℝ) * x ^ n ≤ (p.coeff n : ℝ) * ((x / y) ^ (L + 1) * y ^ n) :=
          mul_le_mul_of_nonneg_left h1 (hc n)
      _ = (x / y) ^ (L + 1) * ((p.coeff n : ℝ) * y ^ n) := by ring
  have hD : D ≤ max D (p.natDegree + 1) := le_max_left _ _
  have hN : p.natDegree < max D (p.natDegree + 1) :=
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
  calc ∑ n ∈ (range D).filter (fun n => L < n), (p.coeff n : ℝ) * x ^ n
      ≤ ∑ n ∈ (range D).filter (fun n => L < n), (x / y) ^ (L + 1) * ((p.coeff n : ℝ) * y ^ n) :=
        sum_le_sum (fun n hn => hterm n (mem_filter.1 hn).2)
    _ = (x / y) ^ (L + 1) * ∑ n ∈ (range D).filter (fun n => L < n), (p.coeff n : ℝ) * y ^ n := by
        rw [mul_sum]
    _ ≤ (x / y) ^ (L + 1) * ∑ n ∈ range (max D (p.natDegree + 1)), (p.coeff n : ℝ) * y ^ n := by
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg hq0 _)
        apply sum_le_sum_of_subset_of_nonneg
        · intro n hn
          simp only [mem_filter, mem_range] at hn ⊢
          exact lt_of_lt_of_le hn.1 hD
        · intro n _ _
          exact mul_nonneg (hc n) (pow_nonneg hy.le n)
    _ = (x / y) ^ (L + 1) * aeval y p := by
        rw [aeval_eq_sum_range' hN]
        simp only [zsmul_eq_mul]

/-! ## Part 2: the block inequalities at zeta * x -/

/-- Paper proof: `‖exp (t * I)‖ = 1` for real t (`Complex.norm_exp_ofReal_mul_I`). -/
theorem norm_zeta : ‖zeta‖ = 1 := by
  unfold zeta
  exact Complex.norm_exp_ofReal_mul_I _

theorem p2_zeta_pow (m : ℕ) :
    zeta ^ m = Complex.exp (((m : ℝ) * (3 * Real.pi / 5) : ℝ) * Complex.I) := by
  unfold zeta
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem p2_zeta_ten : zeta ^ 10 = 1 := by
  rw [p2_zeta_pow]
  convert Complex.exp_nat_mul_two_pi_mul_I 3 using 2
  push_cast
  ring

theorem p2_zeta_pow_red (k j r : ℕ) (h : 10 * k - j = 10 * (k - 1) + r) :
    zeta ^ (10 * k - j) = zeta ^ r := by
  rw [h, pow_add, pow_mul, p2_zeta_ten, one_pow, one_mul]

theorem p2_re_val (r : ℕ) (a : ℝ) (n : ℕ)
    (h : (r : ℝ) * (3 * Real.pi / 5) = a + n * (2 * Real.pi)) :
    (zeta ^ r).re = Real.cos a := by
  rw [p2_zeta_pow, Complex.exp_ofReal_mul_I_re, h, Real.cos_add_nat_mul_two_pi]

/-- Signs of the real parts. With `ζ^m = exp(3 pi m i / 5)` (`Complex.exp_nat_mul`) and
`ζ^10 = 1`, the residues of the exponents are 9, 8, 2, 1 (numerator) and 7, 6, 4, 3
(denominator); `cos(3π/5) = -cos(2π/5)`, `cos(6π/5) = -cos(π/5)`, `cos(π/5) = (1+√5)/4 > 1/2`
(`Real.cos_pi_div_five`), `cos(2π/5) = 2cos²(π/5) - 1 > 0`. -/
theorem re_zeta_pow (k : ℕ) (hk : 1 ≤ k) :
    (zeta ^ (10 * k - 1)).re ≤ 0 ∧ (zeta ^ (10 * k - 2)).re ≤ 0 ∧
    (zeta ^ (10 * k - 8)).re ≤ 0 ∧ (zeta ^ (10 * k - 9)).re ≤ 0 ∧
    1 / 2 ≤ (zeta ^ (10 * k - 3)).re ∧ 0 ≤ (zeta ^ (10 * k - 4)).re ∧
    0 ≤ (zeta ^ (10 * k - 6)).re ∧ 1 / 2 ≤ (zeta ^ (10 * k - 7)).re := by
  have hc1 : Real.cos (Real.pi / 5) = (1 + Real.sqrt 5) / 4 := Real.cos_pi_div_five
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5n : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have h52 : 2 ≤ Real.sqrt 5 := by nlinarith
  have hc2 : Real.cos (2 * Real.pi / 5) = 2 * Real.cos (Real.pi / 5) ^ 2 - 1 := by
    rw [show 2 * Real.pi / 5 = 2 * (Real.pi / 5) by ring, Real.cos_two_mul]
  have hA : 1 / 2 ≤ Real.cos (Real.pi / 5) := by rw [hc1]; linarith
  have hB : 0 ≤ Real.cos (2 * Real.pi / 5) := by rw [hc2, hc1]; nlinarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [p2_zeta_pow_red k 1 9 (by omega),
      p2_re_val 9 (2 * Real.pi / 5 + Real.pi) 2 (by push_cast; ring), Real.cos_add_pi]
    linarith
  · rw [p2_zeta_pow_red k 2 8 (by omega),
      p2_re_val 8 (Real.pi - Real.pi / 5) 2 (by push_cast; ring), Real.cos_pi_sub]
    linarith
  · rw [p2_zeta_pow_red k 8 2 (by omega),
      p2_re_val 2 (Real.pi / 5 + Real.pi) 0 (by push_cast; ring), Real.cos_add_pi]
    linarith
  · rw [p2_zeta_pow_red k 9 1 (by omega),
      p2_re_val 1 (Real.pi - 2 * Real.pi / 5) 0 (by push_cast; ring), Real.cos_pi_sub]
    linarith
  · rw [p2_zeta_pow_red k 3 7 (by omega),
      p2_re_val 7 (Real.pi / 5) 2 (by push_cast; ring)]
    exact hA
  · rw [p2_zeta_pow_red k 4 6 (by omega),
      p2_re_val 6 (-(2 * Real.pi / 5)) 2 (by push_cast; ring), Real.cos_neg]
    exact hB
  · rw [p2_zeta_pow_red k 6 4 (by omega),
      p2_re_val 4 (2 * Real.pi / 5) 1 (by push_cast; ring)]
    exact hB
  · rw [p2_zeta_pow_red k 7 3 (by omega),
      p2_re_val 3 (-(Real.pi / 5)) 1 (by push_cast; ring), Real.cos_neg]
    exact hA

/-- Paper proof: `‖1 - w s‖^2 = normSq = (1 - s Re w)^2 + (s Im w)^2` and `Re² + Im² = 1`. -/
theorem norm_one_sub_sq (w : ℂ) (hw : ‖w‖ = 1) (s : ℝ) :
    ‖1 - w * s‖ ^ 2 = 1 - 2 * s * w.re + s ^ 2 := by
  have h1 : w.re * w.re + w.im * w.im = 1 := by
    have h := Complex.sq_norm w
    rw [hw, Complex.normSq_apply] at h
    linarith
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.sub_im, Complex.one_im, Complex.mul_im]
  linear_combination s ^ 2 * h1

/-- Every block has ratio at least one.
Paper proof: with `s_e = x^e` and `(ζ x)^e = ζ^e * s_e`, by `norm_one_sub_sq` and `re_zeta_pow`:
numerator factors have squared norm ≥ 1 + s_e²; denominator factors with exponents 10k-3, 10k-7
have squared norm ≤ 1 - s + s² ≤ 1 (0 ≤ s ≤ 1); those with 10k-4, 10k-6 have squared norm
≤ 1 + s². Pair 10k-9 with 10k-6 and 10k-8 with 10k-4 (`s` decreasing in the exponent). Compare
squares of the products (norms are nonnegative). -/
theorem p2_sq (e : ℕ) (x : ℝ) :
    ‖1 - (zeta * (x : ℂ)) ^ e‖ ^ 2 = 1 - 2 * x ^ e * (zeta ^ e).re + (x ^ e) ^ 2 := by
  rw [mul_pow, ← Complex.ofReal_pow]
  exact norm_one_sub_sq _ (by rw [norm_pow, norm_zeta, one_pow]) _

theorem p2_real_block {a1 a2 a8 a9 b3 b4 b6 b7 t : ℝ} (ht : 0 ≤ t)
    (h1 : 1 ≤ a1 ^ 2) (h2 : 1 + t ≤ a2 ^ 2) (h8 : b4 ^ 2 ≤ a8 ^ 2) (h9 : b6 ^ 2 ≤ a9 ^ 2)
    (h3 : b3 ^ 2 ≤ 1) (h7 : b7 ^ 2 ≤ 1) :
    (1 + t) * (b3 * b4 * b6 * b7) ^ 2 ≤ (a1 * a2 * a8 * a9) ^ 2 := by
  have P1 : b3 ^ 2 ≤ a1 ^ 2 := h3.trans h1
  have hc : 0 ≤ b7 ^ 2 * (1 + t) := mul_nonneg (sq_nonneg _) (by linarith)
  have P2 : b7 ^ 2 * (1 + t) ≤ a2 ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 h7) (show (0 : ℝ) ≤ 1 + t by linarith)]
  calc (1 + t) * (b3 * b4 * b6 * b7) ^ 2 = b3 ^ 2 * (b7 ^ 2 * (1 + t)) * b4 ^ 2 * b6 ^ 2 := by
        ring
    _ ≤ a1 ^ 2 * a2 ^ 2 * a8 ^ 2 * a9 ^ 2 :=
        mul_le_mul (mul_le_mul (mul_le_mul P1 P2 hc (by positivity)) h8 (by positivity)
          (by positivity)) h9 (by positivity) (by positivity)
    _ = (a1 * a2 * a8 * a9) ^ 2 := by ring

theorem p2_block_sq (k : ℕ) (hk : 1 ≤ k) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (1 + (x ^ (10 * k - 2)) ^ 2) * ‖denC k (zeta * x)‖ ^ 2 ≤ ‖numC k (zeta * x)‖ ^ 2 := by
  obtain ⟨r1, r2, r8, r9, r3, r4, r6, r7⟩ := re_zeta_pow k hk
  have q0 : ∀ e : ℕ, 0 ≤ x ^ e := fun e => pow_nonneg hx0 e
  have q1 : ∀ e : ℕ, x ^ e ≤ 1 := fun e => pow_le_one₀ hx0 hx1
  have qq : ∀ e : ℕ, (x ^ e) ^ 2 ≤ x ^ e := fun e => by nlinarith [q0 e, q1 e]
  have m84 : x ^ (10 * k - 4) ≤ x ^ (10 * k - 8) := pow_le_pow_of_le_one hx0 hx1 (by omega)
  have m96 : x ^ (10 * k - 6) ≤ x ^ (10 * k - 9) := pow_le_pow_of_le_one hx0 hx1 (by omega)
  have e1 := p2_sq (10 * k - 1) x
  have e2 := p2_sq (10 * k - 2) x
  have e8 := p2_sq (10 * k - 8) x
  have e9 := p2_sq (10 * k - 9) x
  have e3 := p2_sq (10 * k - 3) x
  have e4 := p2_sq (10 * k - 4) x
  have e6 := p2_sq (10 * k - 6) x
  have e7 := p2_sq (10 * k - 7) x
  have n1 := mul_nonpos_of_nonneg_of_nonpos (q0 (10 * k - 1)) r1
  have n2 := mul_nonpos_of_nonneg_of_nonpos (q0 (10 * k - 2)) r2
  have n8 := mul_nonpos_of_nonneg_of_nonpos (q0 (10 * k - 8)) r8
  have n9 := mul_nonpos_of_nonneg_of_nonpos (q0 (10 * k - 9)) r9
  have d3 := mul_le_mul_of_nonneg_left r3 (q0 (10 * k - 3))
  have d7 := mul_le_mul_of_nonneg_left r7 (q0 (10 * k - 7))
  have d4 := mul_nonneg (q0 (10 * k - 4)) r4
  have d6 := mul_nonneg (q0 (10 * k - 6)) r6
  have s84 : (x ^ (10 * k - 4)) ^ 2 ≤ (x ^ (10 * k - 8)) ^ 2 :=
    pow_le_pow_left₀ (q0 _) m84 2
  have s96 : (x ^ (10 * k - 6)) ^ 2 ≤ (x ^ (10 * k - 9)) ^ 2 :=
    pow_le_pow_left₀ (q0 _) m96 2
  have qq3 := qq (10 * k - 3)
  have qq7 := qq (10 * k - 7)
  simp only [numC, denC, norm_mul]
  apply p2_real_block (sq_nonneg _)
  · rw [e1]; nlinarith [sq_nonneg (x ^ (10 * k - 1))]
  · rw [e2]; linarith
  · rw [e4, e8]; linarith
  · rw [e6, e9]; linarith
  · rw [e3]; linarith
  · rw [e7]; linarith

theorem block_ge_one (k : ℕ) (hk : 1 ≤ k) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ‖denC k (zeta * x)‖ ≤ ‖numC k (zeta * x)‖ := by
  have h := p2_block_sq k hk hx0 hx1
  have hs := sq_nonneg (x ^ (10 * k - 2))
  have hd := sq_nonneg ‖denC k (zeta * x)‖
  have h2 : ‖denC k (zeta * x)‖ ^ 2 ≤ ‖numC k (zeta * x)‖ ^ 2 := by nlinarith
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2

/-- Early blocks gain a factor 11/10.
Paper proof: as in `block_ge_one`, keeping the factor of exponent `10k-2` (residue 8):
its squared norm is ≥ 1 + s² ≥ 5/4 > (11/10)^2 when `s = x^(10k-2) ≥ 1/2`. -/
theorem block_ge (k : ℕ) (hk : 1 ≤ k) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hs : 1 / 2 ≤ x ^ (10 * k - 2)) :
    11 / 10 * ‖denC k (zeta * x)‖ ≤ ‖numC k (zeta * x)‖ := by
  have h := p2_block_sq k hk hx0 hx1
  have hs2 : (1 : ℝ) / 4 ≤ (x ^ (10 * k - 2)) ^ 2 := by nlinarith
  have hd := sq_nonneg ‖denC k (zeta * x)‖
  have h2 : (11 / 10 * ‖denC k (zeta * x)‖) ^ 2 ≤ ‖numC k (zeta * x)‖ ^ 2 := by nlinarith
  exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).1 h2

theorem p2_one_sub_pow_ne_zero (z : ℂ) (hz : ‖z‖ < 1) (e : ℕ) (he : 1 ≤ e) :
    1 - z ^ e ≠ 0 := by
  intro h
  have h1 : z ^ e = 1 := (sub_eq_zero.1 h).symm
  have h2 : ‖z ^ e‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hz (by omega)
  rw [h1, norm_one] at h2
  exact lt_irrefl _ h2

/-- Paper proof: `‖z^e‖ < 1` for e ≥ 1, so each factor `1 - z^e ≠ 0`; here e ≥ 3. -/
theorem denC_ne_zero (k : ℕ) (hk : 1 ≤ k) (z : ℂ) (hz : ‖z‖ < 1) : denC k z ≠ 0 := by
  unfold denC
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_ <;>
    exact p2_one_sub_pow_ne_zero z hz _ (by omega)

theorem p2_corr_factor (z : ℂ) {x : ℝ} (hz : ‖z‖ = x) (hx1 : x < 1) (e L : ℕ) (he : 1 ≤ e) :
    1 - x ^ (L + 1) ≤ ‖1 - z ^ (e * (L + 1))‖ := by
  have hx0 : 0 ≤ x := hz ▸ norm_nonneg z
  have h1 : ‖(1 : ℂ)‖ - ‖z ^ (e * (L + 1))‖ ≤ ‖1 - z ^ (e * (L + 1))‖ := norm_sub_norm_le _ _
  rw [norm_one, norm_pow, hz] at h1
  have h2 : x ^ (e * (L + 1)) ≤ x ^ (L + 1) := pow_le_pow_of_le_one hx0 hx1.le (by nlinarith)
  linarith

/-- Paper proof: `‖1 - w‖ ≥ 1 - ‖w‖` and `‖z^(e(L+1))‖ = x^(e(L+1)) ≤ x^(L+1)` for e ≥ 1,
`0 ≤ x < 1`; multiply the four bounds (`1 - x^(L+1) ≥ 0`). -/
theorem corrC_ge (k L : ℕ) (hk : 1 ≤ k) (z : ℂ) {x : ℝ} (hz : ‖z‖ = x) (hx1 : x < 1) :
    (1 - x ^ (L + 1)) ^ 4 ≤ ‖corrC k L z‖ := by
  have hx0 : 0 ≤ x := hz ▸ norm_nonneg z
  have ha : 0 ≤ 1 - x ^ (L + 1) := sub_nonneg.2 (pow_le_one₀ hx0 hx1.le)
  have h3 := p2_corr_factor z hz hx1 (10 * k - 3) L (by omega)
  have h4 := p2_corr_factor z hz hx1 (10 * k - 4) L (by omega)
  have h6 := p2_corr_factor z hz hx1 (10 * k - 6) L (by omega)
  have h7 := p2_corr_factor z hz hx1 (10 * k - 7) L (by omega)
  simp only [corrC, norm_mul]
  calc (1 - x ^ (L + 1)) ^ 4
      = (1 - x ^ (L + 1)) * (1 - x ^ (L + 1)) * (1 - x ^ (L + 1)) * (1 - x ^ (L + 1)) := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul (mul_le_mul h3 h4 ha (norm_nonneg _)) h6 ha (by positivity))
        h7 ha (by positivity)

/-! ## Part 3: elementary real analysis -/

theorem p3_closed {x : ℝ} (L : ℕ) :
    (∑ n ∈ range (L + 1), ((n : ℝ) + 1) * x ^ n) * (1 - x) ^ 2
      = 1 - ((L : ℝ) + 2) * x ^ (L + 1) + ((L : ℝ) + 1) * x ^ (L + 2) := by
  induction L with
  | zero => simp; ring
  | succ k ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    push_cast
    ring

/-- Paper proof: `sum_{n ≤ L} (n+1) x^n ≤ sum_n (n+1) x^n = 1/(1-x)^2`
(`hasSum_coe_mul_geometric_of_norm_lt_one` plus `hasSum_geometric_of_lt_one`, and
`sum_le_hasSum`), or by induction: `(1-x)^2 * sum_{n≤L} (n+1) x^n = 1 - (L+2) x^(L+1) + (L+1) x^(L+2)`. -/
theorem sum_lin_geom_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (L : ℕ) :
    ∑ n ∈ range (L + 1), ((n : ℝ) + 1) * x ^ n ≤ 1 / (1 - x) ^ 2 := by
  have hpos : 0 < (1 - x) ^ 2 := by have : 0 < 1 - x := by linarith
                                    positivity
  rw [le_div_iff₀ hpos, p3_closed]
  have h1 : 0 ≤ x ^ (L + 1) := pow_nonneg hx0 _
  have : x ^ (L + 2) = x ^ (L + 1) * x := pow_succ _ _
  have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  rw [this]
  nlinarith [mul_nonneg h1 (sub_nonneg.2 hx1.le), mul_nonneg (mul_nonneg h1 (sub_nonneg.2 hx1.le)) hL]

/-- Bernoulli: `(1 + a)^m ≥ 1 + m a` with `a = -1/(20N)`, `m = 10N` (`one_add_mul_le_pow`). -/
theorem half_le_pow (N : ℕ) (hN : 1 ≤ N) : (1 : ℝ) / 2 ≤ (1 - 1 / (20 * (N : ℝ))) ^ (10 * N) := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hpos : (0 : ℝ) < 20 * N := by linarith
  have h := one_add_mul_le_pow (a := -(1 / (20 * (N : ℝ)))) (by
    have : 1 / (20 * (N : ℝ)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hpos (by norm_num)]; linarith
    linarith) (10 * N)
  have e : (1 : ℝ) + (↑(10 * N) : ℝ) * -(1 / (20 * (N : ℝ))) = 1 / 2 := by
    push_cast; field_simp; ring
  rw [e] at h
  simpa [sub_eq_add_neg] using h

/-- For fixed `0 ≤ x < y`, both truncation errors are small for large L.
Paper proof: `(x/y)^(L+1) → 0` (`tendsto_pow_atTop_nhds_zero_of_lt_one`), and by Bernoulli
`(1 - t)^(4L) ≥ 1 - 4 L t` with `t = x^(L+1)`, where `4 L x^(L+1) → 0`
(`tendsto_self_mul_const_pow_of_lt_one`). Combine `Filter.Eventually`s with `eventually_ge_atTop N`
and take `.exists`. -/
theorem exists_large_L {x y : ℝ} (hx0 : 0 ≤ x) (hxy : x < y) (hx1 : x < 1) (B : ℝ) (N : ℕ) :
    ∃ L : ℕ, N ≤ L ∧ (x / y) ^ (L + 1) * B ≤ 1 ∧ (1 : ℝ) / 2 ≤ (1 - x ^ (L + 1)) ^ (4 * L) := by
  have hy : 0 < y := lt_of_le_of_lt hx0 hxy
  have hr0 : 0 ≤ x / y := div_nonneg hx0 hy.le
  have hr1 : x / y < 1 := (div_lt_one hy).2 hxy
  have t1 : Filter.Tendsto (fun L : ℕ => (x / y) ^ (L + 1) * B) Filter.atTop (nhds 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).comp (Filter.tendsto_add_atTop_nat 1)
    simpa using this.mul_const B
  have t2 : Filter.Tendsto (fun L : ℕ => 4 * x * ((L : ℝ) * x ^ L)) Filter.atTop (nhds 0) := by
    have := (tendsto_self_mul_const_pow_of_lt_one hx0 hx1).const_mul (4 * x)
    simpa using this
  have e1 := t1.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))
  have e2 := t2.eventually (gt_mem_nhds (show (0:ℝ) < 1 / 2 by norm_num))
  obtain ⟨L, hL⟩ := Filter.eventually_atTop.1 (((Filter.eventually_ge_atTop N).and e1).and e2)
  obtain ⟨⟨hN, h1⟩, h2⟩ := hL L le_rfl
  refine ⟨L, hN, h1.le, ?_⟩
  have hb := one_add_mul_le_pow (a := -(x ^ (L + 1))) (by
    have : x ^ (L + 1) ≤ 1 := pow_le_one₀ hx0 hx1.le
    linarith) (4 * L)
  have e : (↑(4 * L) : ℝ) * -(x ^ (L + 1)) = -(4 * x * ((L : ℝ) * x ^ L)) := by
    push_cast; ring
  rw [e] at hb
  have : (1 : ℝ) + -(4 * x * ((L : ℝ) * x ^ L)) = 1 - 4 * x * ((L : ℝ) * x ^ L) := by ring
  rw [this] at hb
  have h3 : (1 : ℝ) + -x ^ (L + 1) = 1 - x ^ (L + 1) := by ring
  rw [h3] at hb
  linarith

/-! ## Glue proved here -/

/-- Cesaro hypothesis gives a linear coefficient bound. -/
theorem cesaro_bound
    (h : Filter.Tendsto
      (fun n : ℕ => ((∑ i ∈ Finset.Icc 1 n, OMA.S_oeis_a112274.a i : ℤ) : ℝ) / (n : ℝ))
      Filter.atTop (nhds 0)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, |(OMA.S_oeis_a112274.a n : ℝ)| ≤ C * ((n : ℝ) + 1) := by
  set S : ℕ → ℝ := fun n => ((∑ i ∈ Finset.Icc 1 n, OMA.S_oeis_a112274.a i : ℤ) : ℝ) with hS
  have h1 : ∀ᶠ n : ℕ in Filter.atTop, |S n / n| < 1 := by
    have := h.eventually (Metric.ball_mem_nhds (0 : ℝ) one_pos)
    filter_upwards [this] with n hn
    simp only [Real.dist_eq, sub_zero] at hn
    exact hn
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.1 h1
  set M : ℝ := ∑ n ∈ range N0, |S n| with hM
  have hM0 : 0 ≤ M := sum_nonneg (fun i _ => abs_nonneg _)
  have hSb : ∀ n : ℕ, |S n| ≤ M + n := by
    intro n
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    by_cases hn : n < N0
    · have := Finset.single_le_sum (f := fun n => |S n|) (fun i _ => abs_nonneg _)
        (mem_range.2 hn)
      linarith
    · have h2 := hN0 n (not_lt.1 hn)
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · simp [S]
        exact hM0
      · have hnpos : (0 : ℝ) < n := by exact_mod_cast hpos
        rw [abs_div, abs_of_pos hnpos, div_lt_one hnpos] at h2
        linarith
  refine ⟨2 * M + 2 + |(OMA.S_oeis_a112274.a 0 : ℝ)|, by positivity, ?_⟩
  intro n
  cases n with
  | zero => simp; linarith
  | succ m =>
    have hdiff : (OMA.S_oeis_a112274.a (m + 1) : ℝ) = S (m + 1) - S m := by
      simp only [S]
      rw [Finset.sum_Icc_succ_top (by omega)]
      push_cast
      ring
    have hA := abs_le.1 (hSb (m + 1))
    have hB := abs_le.1 (hSb m)
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have ha0 := abs_nonneg (OMA.S_oeis_a112274.a 0 : ℝ)
    rw [hdiff, abs_le]
    push_cast at hA hB ⊢
    constructor <;> nlinarith

/-- Exponential beats quadratic. -/
theorem exp_beats_poly (C : ℝ) (hC : 0 ≤ C) :
    ∃ N : ℕ, 1 ≤ N ∧ 4 * (400 * C * (N : ℝ) ^ 2 + 1) < (11 / 10 : ℝ) ^ N := by
  have ht := tendsto_pow_const_div_const_pow_of_one_lt 2 (show (1 : ℝ) < 11 / 10 by norm_num)
  have hpos : (0 : ℝ) < 1 / (1600 * C + 4) := by positivity
  have hev := ht.eventually (gt_mem_nhds hpos)
  obtain ⟨N, hN⟩ := (hev.and (Filter.eventually_ge_atTop 1)).exists
  refine ⟨N, hN.2, ?_⟩
  have h1 := hN.1
  have hp : (0 : ℝ) < (11 / 10) ^ N := by positivity
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN.2
  have hsq : (1 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
  have hc : (0 : ℝ) < 1600 * C + 4 := by positivity
  rw [div_lt_iff₀ hp] at h1
  have h2 : (1600 * C + 4) * (N : ℝ) ^ 2 < (11 / 10) ^ N := by
    have := mul_lt_mul_of_pos_left h1 hc
    rwa [← mul_assoc, mul_one_div_cancel (ne_of_gt hc), one_mul] at this
  nlinarith

/-- Product of the block inequalities over `Icc 1 K`, with gain on the first N blocks. -/
theorem prod_block_ge (K N : ℕ) (hNK : N ≤ K) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hN : 1 / 2 ≤ x ^ (10 * N)) :
    (11 / 10 : ℝ) ^ N * ∏ k ∈ Icc 1 K, ‖denC k (zeta * x)‖ ≤
      ∏ k ∈ Icc 1 K, ‖numC k (zeta * x)‖ := by
  have hc : ∏ k ∈ Icc 1 K, (if k ≤ N then (11 / 10 : ℝ) else 1) = (11 / 10 : ℝ) ^ N := by
    rw [prod_ite, prod_const_one, mul_one, prod_const]
    congr 1
    have : (Icc 1 K).filter (fun k => k ≤ N) = Icc 1 N := by
      ext k; simp only [mem_filter, mem_Icc]; omega
    rw [this, Nat.card_Icc]; omega
  rw [← hc, ← prod_mul_distrib]
  apply prod_le_prod
  · intro k _; split_ifs <;> positivity
  · intro k hk
    have hk1 := (mem_Icc.1 hk).1
    split_ifs with hkN
    · apply block_ge k hk1 hx0 hx1
      calc (1 : ℝ) / 2 ≤ x ^ (10 * N) := hN
        _ ≤ x ^ (10 * k - 2) := pow_le_pow_of_le_one hx0 hx1 (by omega)
    · rw [one_mul]; exact block_ge_one k hk1 hx0 hx1

/-- Upper bound for `P` at z, assembled from Part 1. -/
theorem norm_aeval_P_le (K L : ℕ) (hLK : L ≤ K) (z : ℂ) {x y : ℝ} (hz : ‖z‖ = x) (hx : 0 ≤ x)
    (hxy : x ≤ y) (hy0 : 0 < y) (hy1 : y < 1) :
    ‖aeval z (P K L)‖ ≤ ∑ n ∈ range (L + 1), |(OMA.S_oeis_a112274.a n : ℝ)| * x ^ n +
      (x / y) ^ (L + 1) * Real.exp (8 / (1 - y) ^ 2) := by
  rw [aeval_eq_sum_range, ← sum_filter_add_sum_filter_not _ (fun n => n ≤ L)]
  have hterm : ∀ n, ‖(P K L).coeff n • z ^ n‖ = |((P K L).coeff n : ℝ)| * x ^ n := by
    intro n
    rw [zsmul_eq_mul, norm_mul, Complex.norm_intCast, norm_pow, hz]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_sum_le _ _).trans ?_
    simp_rw [hterm]
    refine (sum_le_sum_of_subset_of_nonneg
      (t := (range (L + 1)).filter (fun n => n ≤ (P K L).natDegree)) ?_ ?_).trans (le_of_eq ?_)
    · intro n hn
      simp only [mem_filter, mem_range] at hn ⊢
      omega
    · intro n _ _; positivity
    · rw [sum_filter]
      apply sum_congr rfl
      intro n hn
      have hnL : n ≤ L := Nat.lt_succ_iff.1 (mem_range.1 hn)
      rw [coeff_P K L n (hnL.trans hLK) hnL]
      split_ifs with hd
      · rfl
      · have h0 : (P K L).coeff n = 0 := coeff_eq_zero_of_natDegree_lt (not_le.1 hd)
        rw [coeff_P K L n (hnL.trans hLK) hnL] at h0
        simp [h0]
  · refine (norm_sum_le _ _).trans ?_
    simp_rw [hterm]
    have hmaj : ∀ n, |((P K L).coeff n : ℝ)| ≤ ((majP K L).coeff n : ℝ) := by
      intro n
      have := abs_coeff_P_le K L n
      exact_mod_cast this
    have hnn : ∀ n, 0 ≤ (majP K L).coeff n := fun n => (abs_nonneg _).trans (abs_coeff_P_le K L n)
    calc ∑ n ∈ (range ((P K L).natDegree + 1)).filter (fun n => ¬ n ≤ L),
          |((P K L).coeff n : ℝ)| * x ^ n
        ≤ ∑ n ∈ (range ((P K L).natDegree + 1)).filter (fun n => L < n),
          ((majP K L).coeff n : ℝ) * x ^ n := by
          rw [show ((range ((P K L).natDegree + 1)).filter (fun n => ¬ n ≤ L)) =
            (range ((P K L).natDegree + 1)).filter (fun n => L < n) by
              ext n; simp only [mem_filter, not_le]]
          exact sum_le_sum (fun n _ => mul_le_mul_of_nonneg_right (hmaj n) (pow_nonneg hx n))
      _ ≤ (x / y) ^ (L + 1) * aeval y (majP K L) :=
          tail_le (majP K L) hnn L _ hx hxy hy0
      _ ≤ (x / y) ^ (L + 1) * Real.exp (8 / (1 - y) ^ 2) :=
          mul_le_mul_of_nonneg_left (aeval_majP_le K L hy0.le hy1)
            (pow_nonneg (div_nonneg hx hy0.le) _)

/-- The contradiction at a fixed radius x. -/
theorem contra_at (C : ℝ) (hC0 : 0 ≤ C)
    (hC : ∀ n : ℕ, |(OMA.S_oeis_a112274.a n : ℝ)| ≤ C * ((n : ℝ) + 1))
    (N : ℕ) (x : ℝ) (hxhalf : 1 / 2 ≤ x) (hx1 : x < 1) (hpow : 1 / 2 ≤ x ^ (10 * N))
    (hgeo : 1 / (1 - x) ^ 2 ≤ 400 * (N : ℝ) ^ 2)
    (hbig : 4 * (400 * C * (N : ℝ) ^ 2 + 1) < (11 / 10 : ℝ) ^ N) : False := by
  have hx0 : 0 ≤ x := by linarith
  have hy0 : 0 < (1 + x) / 2 := by linarith
  have hxy : x < (1 + x) / 2 := by linarith
  have hy1 : (1 + x) / 2 < 1 := by linarith
  obtain ⟨L, hNL, htail, hcorr⟩ :=
    exists_large_L hx0 hxy hx1 (Real.exp (8 / (1 - (1 + x) / 2) ^ 2)) N
  have hz : ‖zeta * (x : ℂ)‖ = x := by
    rw [norm_mul, norm_zeta, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx0, one_mul]
  -- upper bound
  have hup := norm_aeval_P_le L L le_rfl (zeta * (x : ℂ)) hz hx0 hxy.le hy0 hy1
  have hsum : ∑ n ∈ range (L + 1), |(OMA.S_oeis_a112274.a n : ℝ)| * x ^ n ≤
      C * (400 * (N : ℝ) ^ 2) := by
    calc ∑ n ∈ range (L + 1), |(OMA.S_oeis_a112274.a n : ℝ)| * x ^ n
        ≤ ∑ n ∈ range (L + 1), C * (((n : ℝ) + 1) * x ^ n) := by
          apply sum_le_sum
          intro n _
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (hC n) (pow_nonneg hx0 n)
      _ = C * ∑ n ∈ range (L + 1), ((n : ℝ) + 1) * x ^ n := by rw [mul_sum]
      _ ≤ C * (1 / (1 - x) ^ 2) := mul_le_mul_of_nonneg_left (sum_lin_geom_le hx0 hx1 L) hC0
      _ ≤ C * (400 * (N : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hgeo hC0
  -- lower bound
  have hkey := congrArg norm (aeval_P_mul_den L L (zeta * (x : ℂ)))
  rw [norm_mul, norm_mul, norm_prod, norm_prod, hz] at hkey
  simp_rw [norm_mul] at hkey
  rw [prod_mul_distrib] at hkey
  have hden_pos : 0 < ∏ k ∈ Icc 1 L, ‖denC k (zeta * (x : ℂ))‖ :=
    prod_pos (fun k hk => norm_pos_iff.2
      (denC_ne_zero k (mem_Icc.1 hk).1 _ (by rw [hz]; exact hx1)))
  have hblock := prod_block_ge L N hNL hx0 hx1.le hpow
  have hcorrprod : (1 - x ^ (L + 1)) ^ (4 * L) ≤
      ∏ k ∈ Icc 1 L, ‖corrC k L (zeta * (x : ℂ))‖ := by
    calc (1 - x ^ (L + 1)) ^ (4 * L) = ∏ k ∈ Icc 1 L, (1 - x ^ (L + 1)) ^ 4 := by
          rw [prod_const, Nat.card_Icc, ← pow_mul, Nat.add_sub_cancel]
      _ ≤ _ := prod_le_prod
          (fun k _ => pow_nonneg (sub_nonneg.2 (pow_le_one₀ hx0 hx1.le)) 4)
          (fun k hk => corrC_ge k L (mem_Icc.1 hk).1 _ hz hx1)
  have hCo : 1 / 2 ≤ ∏ k ∈ Icc 1 L, ‖corrC k L (zeta * (x : ℂ))‖ := hcorr.trans hcorrprod
  have hNu0 : 0 ≤ ∏ k ∈ Icc 1 L, ‖numC k (zeta * (x : ℂ))‖ :=
    prod_nonneg (fun k _ => norm_nonneg _)
  have hlow : (11 / 10 : ℝ) ^ N / 4 * ∏ k ∈ Icc 1 L, ‖denC k (zeta * (x : ℂ))‖ ≤
      ‖aeval (zeta * (x : ℂ)) (P L L)‖ * ∏ k ∈ Icc 1 L, ‖denC k (zeta * (x : ℂ))‖ := by
    rw [hkey]
    calc (11 / 10 : ℝ) ^ N / 4 * ∏ k ∈ Icc 1 L, ‖denC k (zeta * (x : ℂ))‖
        = 1 / 2 * (((11 / 10 : ℝ) ^ N * ∏ k ∈ Icc 1 L, ‖denC k (zeta * (x : ℂ))‖) * (1 / 2)) := by
          ring
      _ ≤ x * ((∏ k ∈ Icc 1 L, ‖numC k (zeta * (x : ℂ))‖) *
            ∏ k ∈ Icc 1 L, ‖corrC k L (zeta * (x : ℂ))‖) :=
          mul_le_mul hxhalf (mul_le_mul hblock hCo (by norm_num) hNu0) (by positivity) hx0
  have hlow' := le_of_mul_le_mul_right hlow hden_pos
  have htail' : (x / ((1 + x) / 2)) ^ (L + 1) * Real.exp (8 / (1 - (1 + x) / 2) ^ 2) ≤ 1 := htail
  linarith

/-- The Cesaro hypothesis is contradictory. -/
theorem not_tendsto
    (h : Filter.Tendsto
      (fun n : ℕ => ((∑ i ∈ Finset.Icc 1 n, OMA.S_oeis_a112274.a i : ℤ) : ℝ) / (n : ℝ))
      Filter.atTop (nhds 0)) : False := by
  obtain ⟨C, hC0, hC⟩ := cesaro_bound h
  obtain ⟨N, hN1, hbig⟩ := exp_beats_poly C hC0
  have hNpos : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hd : 0 < 20 * (N : ℝ) := by positivity
  have hsmall : 1 / (20 * (N : ℝ)) ≤ 1 / 20 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hpos : 0 < 1 / (20 * (N : ℝ)) := by positivity
  refine contra_at C hC0 hC N (1 - 1 / (20 * (N : ℝ))) (by linarith) (by linarith)
    (half_le_pow N hN1) ?_ hbig
  rw [sub_sub_cancel, div_pow, one_pow, one_div_one_div]
  nlinarith

end OMA.A112274Lead

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a112274.main) :=
  fun h => OMA.A112274Lead.not_tendsto h
