import OMAStatements.S_mo_268014

open Polynomial
open scoped BigOperators

namespace BoundedProducts

open OMA.S_mo_268014 (SmallCoeffs)

/-- A bounded polynomial supported on the even positions of a block. -/
private structure EvenBlock (N : ℕ) (p : ℤ[X]) : Prop where
  small : SmallCoeffs p
  tail : ∀ i, 2 * N ≤ i → p.coeff i = 0
  odd : ∀ i, i % 2 = 1 → p.coeff i = 0
  unit : p.coeff 0 = 1 ∨ p.coeff 0 = -1

private noncomputable def join (N : ℕ) (p q : ℤ[X]) : ℤ[X] := p + X ^ (2 * N) * q

private theorem coeff_join {N i : ℕ} {p q : ℤ[X]} (hp : EvenBlock N p) :
    (join N p q).coeff i = if i < 2 * N then p.coeff i else q.coeff (i - 2 * N) := by
  rw [join, coeff_add, coeff_X_pow_mul']
  by_cases h : i < 2 * N
  · simp [h, Nat.not_le.mpr h]
  · have hh : 2 * N ≤ i := Nat.le_of_not_gt h
    simp [h, hh, hp.tail i hh]

private theorem EvenBlock.neg {N : ℕ} {p : ℤ[X]} (h : EvenBlock N p) : EvenBlock N (-p) := by
  constructor
  · intro i
    rcases h.small i with hi | hi | hi <;> rw [coeff_neg, hi] <;> norm_num
  · intro i hi
    simp [h.tail i hi]
  · intro i hi
    simp [h.odd i hi]
  · rcases h.unit with hi | hi <;> simp [hi]

private theorem EvenBlock.join {N : ℕ} {p q : ℤ[X]} (hN : 0 < N)
    (hp : EvenBlock N p) (hq : EvenBlock N q) : EvenBlock (2 * N) (join N p q) := by
  constructor
  · intro i
    rw [coeff_join hp]
    split
    · exact hp.small i
    · exact hq.small _
  · intro i hi
    rw [coeff_join hp, if_neg (by omega)]
    exact hq.tail _ (by omega)
  · intro i hi
    rw [coeff_join hp]
    split
    · exact hp.odd i hi
    · exact hq.odd _ (by omega)
  · simpa only [coeff_join hp, if_pos (show 0 < 2 * N by omega)] using hp.unit

private theorem one_block : EvenBlock 1 (1 : ℤ[X]) := by
  constructor
  · intro i
    by_cases h : i = 0 <;> simp [Polynomial.coeff_one, h]
  · intro i hi
    have h : i ≠ 0 := by omega
    simp [Polynomial.coeff_one, h]
  · intro i hi
    have h : i ≠ 0 := by omega
    simp [Polynomial.coeff_one, h]
  · simp

/-- The complementary-pair identity, with all four factors spaced by two. -/
private theorem complementary (n : ℕ) :
    ∃ A B R S : ℤ[X], EvenBlock (2 ^ n) A ∧ EvenBlock (2 ^ n) B ∧
      EvenBlock (2 ^ n) R ∧ EvenBlock (2 ^ n) S ∧
      A * R + B * S = C (2 * ((2 ^ n : ℕ) : ℤ)) * X ^ (2 * (2 ^ n - 1)) := by
  induction n with
  | zero =>
    exact ⟨1, 1, 1, 1, one_block, one_block, one_block, one_block, by norm_num⟩
  | succ n ih =>
    obtain ⟨A, B, R, S, hA, hB, hR, hS, hid⟩ := ih
    let N := 2 ^ n
    have hN : 0 < N := pow_pos (by decide) _
    have hnext : (2 : ℕ) ^ (n + 1) = 2 * N := by rw [pow_succ']
    rw [hnext]
    refine ⟨join N A B, join N A (-B), join N S R, join N (-S) R,
      hA.join hN hB, hA.join hN hB.neg, hS.join hN hR, hS.neg.join hN hR, ?_⟩
    change A * R + B * S = C (2 * (N : ℤ)) * X ^ (2 * (N - 1)) at hid
    calc
      _ = C 2 * X ^ (2 * N) * (A * R + B * S) := by
        simp only [join, C_ofNat]
        ring
      _ = (C 2 * C (2 * (N : ℤ))) * (X ^ (2 * N) * X ^ (2 * (N - 1))) := by
        rw [hid]
        ring
      _ = _ := by
        rw [← C_mul, ← pow_add, show 2*N+2*(N-1)=2*(2*N-1) by omega]
        congr 2

private theorem geometric_bound (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1 / 2) (n : ℕ) :
    (∑ i ∈ Finset.range n, t ^ i) ≤ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ']
    simp only [pow_zero, pow_succ']
    rw [← Finset.mul_sum]
    have h := mul_le_mul_of_nonneg_left ih ht
    linarith

private theorem bounded_eval {p : ℤ[X]} (hp : SmallCoeffs p) {t : ℝ}
    (ht : 0 ≤ t) (hu : t ≤ 1 / 2) : |aeval t p| ≤ 2 := by
  rw [← eval_map_algebraMap, eval_eq_sum_range]
  calc
    _ ≤ ∑ i ∈ Finset.range ((p.map (algebraMap ℤ ℝ)).natDegree + 1),
        |(p.map (algebraMap ℤ ℝ)).coeff i * t ^ i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range ((p.map (algebraMap ℤ ℝ)).natDegree + 1), t ^ i := by
      apply Finset.sum_le_sum
      intro i _
      rw [coeff_map, abs_mul, abs_of_nonneg (pow_nonneg ht _)]
      have h := pow_nonneg ht i
      rcases hp i with hi | hi | hi <;> simp [hi, h]
    _ ≤ _ := geometric_bound t ht hu _

end BoundedProducts

open BoundedProducts OMA.S_mo_268014

/-- Golay complementary pairs yield positive roots tending to zero. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_268014.main) := by
  rintro ⟨K, hK, hbound⟩
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 + 1 / K) (show (1 : ℝ) < 2 by norm_num)
  let N : ℕ := 2 ^ n
  have hn' : 2 + 1 / K < (N : ℝ) := by simpa [N] using hn
  have hN' : (2 : ℝ) < N := by linarith [div_pos (show (0 : ℝ) < 1 by norm_num) hK]
  have hN : 2 < N := by exact_mod_cast hN'
  obtain ⟨A, B, R, S, hA, hB, hR, hS, hid⟩ := complementary n
  change A * R + B * S = C (2 * (N : ℤ)) * X ^ (2 * (N - 1)) at hid
  let d := 2 * (N - 1) - 1
  let c := R.coeff 0
  let A' := A - C c * X ^ d
  let q := C (2 * (N : ℤ)) * X - C c * R
  have hd : d + 1 = 2 * (N - 1) := by dsimp [d]; omega
  have hpar : d % 2 = 1 := by dsimp [d]; omega
  have hc : c = 1 ∨ c = -1 := hR.unit
  have hcc : c * c = 1 := by rcases hc with h | h <;> simp [h]
  have hcabs : |(c : ℝ)| = 1 := by rcases hc with h | h <;> simp [h]
  have hA' : SmallCoeffs A' := by
    intro i
    rw [show A'.coeff i = A.coeff i - (C c * X ^ d).coeff i by simp [A']]
    rw [coeff_C_mul, coeff_X_pow]
    by_cases he : i = d
    · subst i
      rw [hA.odd d hpar]
      rcases hc with h | h <;> simp [h]
    · simp [he, hA.small i]
  have hq0 : q.coeff 0 = -1 := by
    simp [q, c, show R.coeff 0 * R.coeff 0 = 1 from hcc]
  have hq : q ≠ 0 := by
    intro h
    rw [h, coeff_zero] at hq0
    norm_num at hq0
  have hf : A' * R - (-B) * S = X ^ d * q := by
    calc
      _ = A * R + B * S - C c * X ^ d * R := by simp only [A']; ring
      _ = _ := by
        rw [hid, ← hd, pow_add, pow_one]
        simp only [q]
        ring
  let y : ℝ := 1 / (N : ℝ)
  have hy : 0 < y := div_pos (by norm_num) (by linarith)
  have hy' : y ≤ 1 / 2 := by
    dsimp [y]
    apply (div_le_iff₀ (by linarith : 0 < (N : ℝ))).mpr
    linarith
  have hyK : y < K := by
    have hNK : 1 / K < (N : ℝ) := by linarith
    have := (div_lt_iff₀ hK).mp hNK
    exact (div_lt_iff₀ (by linarith : 0 < (N : ℝ))).mpr (by nlinarith)
  have hzero : aeval (0 : ℝ) q = -1 := by
    rw [← eval_map_algebraMap, ← coeff_zero_eq_eval_zero, coeff_map, hq0]
    norm_num
  have hyq : 0 ≤ aeval y q := by
    have hRval := bounded_eval hR.small hy.le hy'
    have hprod : (2 : ℝ) * N * y = 2 := by
      dsimp [y]
      field_simp
    have hmul : |(c : ℝ) * aeval y R| ≤ 2 := by
      rw [abs_mul, hcabs, one_mul]
      exact hRval
    have heval : aeval y q = ((2 * (N : ℤ) : ℤ) : ℝ) * y - (c : ℝ) * aeval y R := by
      dsimp only [q]
      rw [map_sub, map_mul (aeval y) (C (2 * (N : ℤ))) X,
        map_mul (aeval y) (C c) R, aeval_C, aeval_C, aeval_X]
      rfl
    rw [heval]
    push_cast
    linarith [le_abs_self ((c : ℝ) * aeval y R)]
  obtain ⟨x, hx, hroot⟩ := intermediate_value_Icc hy.le q.continuousOn_aeval
    (show (0 : ℝ) ∈ Set.Icc (aeval (0 : ℝ) q) (aeval y q) from
      ⟨by rw [hzero]; norm_num, hyq⟩)
  change aeval x q = 0 at hroot
  have hxpos : 0 < x := by
    by_contra! h
    have he : x = 0 := le_antisymm h hx.1
    rw [he, hzero] at hroot
    norm_num at hroot
  have hg : A' * R - (-B) * S ≠ 0 := by
    rw [hf]
    exact mul_ne_zero (pow_ne_zero _ X_ne_zero) hq
  have hz : aeval x (A' * R - (-B) * S) = 0 := by rw [hf, map_mul, hroot, mul_zero]
  have hk := hbound A' R (-B) S hA' hR.small hB.neg.small hS.small hg x hxpos hz
  exact (not_lt_of_ge hk) (lt_of_le_of_lt hx.2 hyK)

