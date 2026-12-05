import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R5_H1_R1_H2_R1
import Mathlib

/-!
Tent localization of a bracket-polynomial chart (reduction by @bennybuoy).
The Lipschitz cutoff is interpolated on the grid of mesh 1/B by tensor products of tents;
one grid vertex keeps a correlation by averaging. Classical partition of unity argument.
-/

namespace OMATent

open Real MvPolynomial Set
open scoped NNReal BigOperators

/-- Integer translates of the tent sum to one. -/
lemma pou (s : ℝ) (N : ℤ) (h : |s| + 1 ≤ N) :
    ∑ v ∈ Finset.Icc (-N) N, max 0 (1 - |s - (v : ℝ)|) = 1 := by
  obtain ⟨h1, h2⟩ := abs_le.mp (show |s| ≤ N - 1 by linarith)
  have hf1 := Int.floor_le s
  have hf2 := Int.lt_floor_add_one s
  have hsub : ({⌊s⌋, ⌊s⌋ + 1} : Finset ℤ) ⊆ Finset.Icc (-N) N := by
    intro v hv
    have a1 : -N ≤ ⌊s⌋ := Int.le_floor.mpr (by push_cast; linarith)
    have a2 : ⌊s⌋ + 1 ≤ N := by
      have : ((⌊s⌋ + 1 : ℤ) : ℝ) ≤ N := by push_cast; linarith
      exact_mod_cast this
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rw [Finset.mem_Icc]
    omega
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_pair (by omega)]
    push_cast
    rw [abs_of_nonneg (by linarith : 0 ≤ s - (⌊s⌋ : ℝ)),
      abs_of_nonpos (by linarith : s - ((⌊s⌋ : ℝ) + 1) ≤ 0),
      max_eq_right (by linarith), max_eq_right (by linarith)]
    ring
  · intro v _ hv
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
    apply max_eq_left
    rcases lt_or_ge v ⌊s⌋ with hl | hl
    · have : (v : ℝ) + 1 ≤ ⌊s⌋ := by exact_mod_cast hl
      linarith [le_abs_self (s - v)]
    · have hl' : ⌊s⌋ + 2 ≤ v := by omega
      have : (⌊s⌋ : ℝ) + 2 ≤ v := by exact_mod_cast hl'
      linarith [neg_abs_le (s - v)]

lemma pouProd {r : ℕ} (s : Fin r → ℝ) (N : ℤ) (h : ∀ i, |s i| + 1 ≤ N) :
    ∑ v ∈ Fintype.piFinset (fun _ : Fin r => Finset.Icc (-N) N),
      ∏ i, max 0 (1 - |s i - (v i : ℝ)|) = 1 := by
  rw [← Finset.prod_univ_sum (fun _ : Fin r => Finset.Icc (-N) N)
    (fun i (v : ℤ) => max 0 (1 - |s i - (v : ℝ)|))]
  exact Finset.prod_eq_one fun i _ => pou _ _ (h i)

/-- Scaled tent. -/
lemma tent_eq (B y v : ℝ) (hB : 0 < B) : B * |y - v / B| = |B * y - v| := by
  rw [← abs_of_pos hB, ← abs_mul, abs_of_pos hB]
  congr 1
  field_simp

lemma tent_prod {r : ℕ} (B : ℝ) (hB : 0 < B) (y v : Fin r → ℝ)
    (h : ∏ i, max 0 (1 - B * |y i - v i / B|) ≠ 0) (i : Fin r) : |y i - v i / B| < 1 / B := by
  have := Finset.prod_ne_zero_iff.mp h i (Finset.mem_univ i)
  by_contra hc
  apply this
  apply max_eq_left
  have h2 := (div_le_iff₀ hB).mp (not_lt.mp hc)
  linarith

lemma uniq {r : ℕ} (Q : (Fin r → ℤ) → Fin r → ℝ)
    (hQ : ∀ z z' i, (∀ j < i, z j = z' j) → Q z i = Q z' i) (z z' : Fin r → ℤ)
    (h : ∀ i, |(z i : ℝ) - Q z i| < 1 / 2) (h' : ∀ i, |(z' i : ℝ) - Q z' i| < 1 / 2) :
    z = z' := by
  funext i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have e := hQ z z' i ih
    have a := abs_lt.mp (h i)
    have b := abs_lt.mp (h' i)
    rw [e] at a
    have h1 : (z i : ℝ) < z' i + 1 := by linarith
    have h2 : (z' i : ℝ) < z i + 1 := by linarith
    have h1' : z i < z' i + 1 := by exact_mod_cast h1
    have h2' : z' i < z i + 1 := by exact_mod_cast h2
    omega

/-- Interpolation error. -/
lemma interp {r : ℕ} (φ : (Fin r → ℝ) → ℝ) (L : ℝ≥0) (hL : LipschitzWith L φ)
    (B : ℝ) (hB : 4 ≤ B) (N : ℤ) (hN : B / 2 + 1 ≤ N) (y : Fin r → ℝ)
    (hy : ∀ i, |y i| < 1 / 2) :
    |φ y - ∑ v ∈ Fintype.piFinset (fun _ : Fin r => Finset.Icc (-N) N),
      φ (fun i => (v i : ℝ) / B) * ∏ i, max 0 (1 - B * |y i - (v i : ℝ) / B|)| ≤ L / B := by
  have hB0 : 0 < B := by linarith
  have h1 : ∑ v ∈ Fintype.piFinset (fun _ : Fin r => Finset.Icc (-N) N),
      ∏ i, max 0 (1 - B * |y i - (v i : ℝ) / B|) = 1 := by
    simp only [tent_eq _ _ _ hB0]
    refine pouProd (fun i => B * y i) N fun i => ?_
    rw [abs_mul, abs_of_pos hB0]
    nlinarith [hy i]
  have h2 : φ y = ∑ v ∈ Fintype.piFinset (fun _ : Fin r => Finset.Icc (-N) N),
      φ y * ∏ i, max 0 (1 - B * |y i - (v i : ℝ) / B|) := by
    rw [← Finset.mul_sum, h1, mul_one]
  rw [h2, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ v ∈ Fintype.piFinset (fun _ : Fin r => Finset.Icc (-N) N),
        (L / B) * ∏ i, max 0 (1 - B * |y i - (v i : ℝ) / B|) := by
        refine Finset.sum_le_sum fun v _ => ?_
        have hp : 0 ≤ ∏ i, max 0 (1 - B * |y i - (v i : ℝ) / B|) :=
          Finset.prod_nonneg fun i _ => le_max_left _ _
        rw [← sub_mul, abs_mul, abs_of_nonneg hp]
        by_cases h0 : ∏ i, max 0 (1 - B * |y i - (v i : ℝ) / B|) = 0
        · rw [h0]; simp
        refine mul_le_mul_of_nonneg_right ?_ hp
        have hd : dist y (fun i => (v i : ℝ) / B) ≤ 1 / B := by
          refine (dist_pi_le_iff (by positivity)).mpr fun i => ?_
          rw [Real.dist_eq]
          exact (tent_prod B hB0 y (fun i => (v i : ℝ)) h0 i).le
        have hl := hL.dist_le_mul y (fun i => (v i : ℝ) / B)
        rw [Real.dist_eq] at hl
        refine hl.trans ?_
        calc (L : ℝ) * dist y (fun i => (v i : ℝ) / B) ≤ L * (1 / B) :=
              mul_le_mul_of_nonneg_left hd L.coe_nonneg
          _ = L / B := by ring
    _ = L / B := by rw [← Finset.mul_sum, h1, mul_one]

/-- The chart is uniformly close to a combination of tent charts. -/
lemma pointwise {r : ℕ} (φ : (Fin r → ℝ) → ℝ) (L : ℝ≥0) (hL : LipschitzWith L φ)
    (hs : ∀ y, φ y ≠ 0 → ∀ i, |y i| ≤ 1 / 4)
    (B : ℝ) (hB : 4 ≤ B) (N : ℤ) (hN : B / 2 + 1 ≤ N)
    (Q : (Fin r → ℤ) → Fin r → ℝ)
    (hQ : ∀ z z' i, (∀ j < i, z j = z' j) → Q z i = Q z' i) :
    |(∑' z : Fin r → ℤ, φ (fun i => (z i : ℝ) - Q z i)) -
      ∑ v ∈ Fintype.piFinset (fun _ : Fin r => Finset.Icc (-N) N), φ (fun i => (v i : ℝ) / B) *
        ∑' z : Fin r → ℤ, ∏ i, max 0 (1 - B * |(z i : ℝ) - (Q z i + (v i : ℝ) / B)|)| ≤ L / B := by
  have hB0 : 0 < B := by linarith
  have hq : 1 / B ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hB
  have T1 : ∀ z : Fin r → ℤ, φ (fun i => (z i : ℝ) - Q z i) ≠ 0 →
      ∀ i, |(z i : ℝ) - Q z i| < 1 / 2 := fun z hz i => by
    linarith [hs _ hz i]
  have T2 : ∀ v : Fin r → ℤ, φ (fun i => (v i : ℝ) / B) ≠ 0 → ∀ z : Fin r → ℤ,
      ∏ i, max 0 (1 - B * |(z i : ℝ) - (Q z i + (v i : ℝ) / B)|) ≠ 0 →
      ∀ i, |(z i : ℝ) - Q z i| < 1 / 2 := fun v hv z hz i => by
    have a := hs _ hv i
    simp only [← sub_sub] at hz
    have b := tent_prod B hB0 (fun i => (z i : ℝ) - Q z i) (fun i => (v i : ℝ)) hz i
    have c := abs_add_le ((z i : ℝ) - Q z i - (v i : ℝ) / B) ((v i : ℝ) / B)
    rw [sub_add_cancel] at c
    linarith
  by_cases hS : ∃ z0 : Fin r → ℤ, ∀ i, |(z0 i : ℝ) - Q z0 i| < 1 / 2
  · obtain ⟨z0, h0⟩ := hS
    rw [tsum_eq_single z0 (fun z hz => by
      by_contra hc
      exact hz (uniq Q hQ z z0 (T1 z hc) h0))]
    refine le_of_eq_of_le ?_ (interp φ L hL B hB N hN (fun i => (z0 i : ℝ) - Q z0 i) h0)
    congr 2
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : φ (fun i => (v i : ℝ) / B) = 0
    · rw [hv, zero_mul, zero_mul]
    rw [tsum_eq_single z0 (fun z hz => by
      by_contra hc
      exact hz (uniq Q hQ z z0 (T2 v hv z hc) h0))]
    simp only [← sub_sub]
  · have e1 : (∑' z : Fin r → ℤ, φ (fun i => (z i : ℝ) - Q z i)) = 0 := by
      refine (tsum_congr fun z => ?_).trans tsum_zero
      by_contra hc
      exact hS ⟨z, T1 z hc⟩
    rw [e1, Finset.sum_eq_zero, sub_zero, abs_zero]
    · positivity
    intro v _
    by_cases hv : φ (fun i => (v i : ℝ) / B) = 0
    · rw [hv, zero_mul]
    rw [mul_eq_zero]
    right
    refine (tsum_congr fun z => ?_).trans tsum_zero
    by_contra hc
    exact hS ⟨z, T2 v hv z hc⟩

/-- Averaging over the grid vertices. -/
lemma averaging {ι : Type*} (V : Finset ι) (c : ι → ℝ) (hc : ∀ v, c v ∈ Icc (0 : ℝ) 1)
    (M : ℕ) (F g : ℕ → ℝ) (h : ι → ℕ → ℝ) (d a e : ℝ) (he : 0 ≤ e) (ha : 0 < a)
    (hF : ∀ i < M, |F i| ≤ 1)
    (hg : ∀ t, |g t - ∑ v ∈ V, c v * h v t| ≤ d)
    (hcor : a ≤ 𝔼 i : Fin M, F i.val * g i.val) (hnum : V.card * e + d < a) :
    ∃ v, e ≤ 𝔼 i : Fin M, F i.val * h v i.val := by
  by_contra hno
  push Not at hno
  have hM : Nonempty (Fin M) := by
    rcases Nat.eq_zero_or_pos M with rfl | hp
    · simp at hcor
      linarith
    · exact ⟨⟨0, hp⟩⟩
  have h1 : (𝔼 i : Fin M, F i.val * g i.val) ≤
      𝔼 i : Fin M, ((∑ v ∈ V, c v * (F i.val * h v i.val)) + d) := by
    refine Finset.expect_le_expect fun i _ => ?_
    have hb : F i.val * (g i.val - ∑ v ∈ V, c v * h v i.val) ≤ d := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hF i.val i.isLt)).trans (hg _)
    have hs : ∑ v ∈ V, c v * (F i.val * h v i.val) = F i.val * ∑ v ∈ V, c v * h v i.val := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ => by ring
    rw [hs]
    linarith
  rw [Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty,
    Finset.expect_sum_comm] at h1
  have h2 : ∑ v ∈ V, 𝔼 i : Fin M, c v * (F i.val * h v i.val) ≤ ∑ _v ∈ V, e := by
    refine Finset.sum_le_sum fun v _ => ?_
    rw [← Finset.mul_expect]
    have := hc v
    nlinarith [hno v, this.1, this.2]
  rw [Finset.sum_const, nsmul_eq_mul] at h2
  linarith

lemma exp_two_gt : (7 : ℝ) ≤ exp 2 := by
  have h := Real.exp_one_gt_d9
  have e : exp 2 = exp 1 * exp 1 := by rw [← Real.exp_add]; norm_num
  rw [e]
  nlinarith

lemma nums (x L : ℝ) (r : ℕ) (hx : 2 ≤ x) (hL0 : 0 ≤ L) (hL : L + 1 ≤ exp (x - r)) :
    ∃ (B : ℝ) (N : ℕ), 4 ≤ B ∧ B ≤ exp ((2 + x) ^ 3) ∧ B / 2 + 1 ≤ N ∧
      L / B ≤ exp (-x) / 2 ∧
      ((2 * N + 1) ^ r : ℝ) * exp (-((2 + x) ^ 3)) + L / B < exp (-x) := by
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hrx : (r : ℝ) ≤ x := by
    have : 1 ≤ exp (x - r) := by linarith
    linarith [Real.one_le_exp_iff.mp this]
  have hLx : L ≤ exp x := by
    have : exp (x - r) ≤ exp x := exp_le_exp.mpr (by linarith)
    linarith
  have hex : 0 < exp x := exp_pos x
  have hprod : exp x * exp (-x) = 1 := by rw [← Real.exp_add]; simp
  set B := 4 + 2 * L * exp x with hBdef
  have hB4 : 4 ≤ B := by have := mul_nonneg hL0 hex.le; linarith
  have hB0 : 0 < B := by linarith
  have e2 : exp (2 * x) = exp x * exp x := by rw [← Real.exp_add]; ring_nf
  have hBle : B ≤ 4 + 2 * exp (2 * x) := by
    rw [e2]
    nlinarith
  have h7 := exp_two_gt
  have h49 : 49 ≤ exp (2 * x) := by
    have a : exp 4 ≤ exp (2 * x) := exp_le_exp.mpr (by linarith)
    have b : exp 4 = exp 2 * exp 2 := by rw [← Real.exp_add]; norm_num
    nlinarith
  have hbig : 11 + 4 * exp (2 * x) ≤ exp (2 * x + 2) := by
    rw [Real.exp_add]
    nlinarith
  have hdiv : L / B ≤ exp (-x) / 2 := by
    rw [div_le_iff₀ hB0, hBdef]
    have : exp (-x) / 2 * (4 + 2 * L * exp x) = 2 * exp (-x) + L * (exp x * exp (-x)) := by ring
    rw [this, hprod]
    linarith [exp_pos (-x)]
  refine ⟨B, ⌈B⌉₊, hB4, ?_, ?_, hdiv, ?_⟩
  · refine (hBle.trans (by linarith : _ ≤ exp (2 * x + 2))).trans (exp_le_exp.mpr ?_)
    nlinarith [pow_pos (by linarith : 0 < x) 3, sq_nonneg x]
  · linarith [Nat.le_ceil B]
  · have hc := Nat.ceil_lt_add_one hB0.le
    have hb : (2 * (⌈B⌉₊ : ℝ) + 1) ≤ exp (2 * x + 2) := by linarith
    have hp : ((2 * (⌈B⌉₊ : ℝ) + 1) ^ r : ℝ) ≤ exp ((2 * x + 2) * x) := by
      refine (pow_le_pow_left₀ (by positivity) hb r).trans ?_
      rw [← Real.exp_nat_mul]
      refine exp_le_exp.mpr ?_
      nlinarith
    have hm : ((2 * (⌈B⌉₊ : ℝ) + 1) ^ r : ℝ) * exp (-((2 + x) ^ 3)) ≤ exp (-x - 2) := by
      refine (mul_le_mul_of_nonneg_right hp (exp_pos _).le).trans ?_
      rw [← Real.exp_add]
      refine exp_le_exp.mpr ?_
      nlinarith [pow_pos (by linarith : 0 < x) 3, sq_nonneg x]
    have hl : exp (-x - 2) * 7 ≤ exp (-x) := by
      have : exp (-x - 2) * exp 2 = exp (-x) := by rw [← Real.exp_add]; ring_nf
      rw [← this]
      exact mul_le_mul_of_nonneg_left h7 (exp_pos _).le
    linarith [exp_pos (-x - 2)]

end OMATent

open Real MvPolynomial Set in
open scoped NNReal BigOperators in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R5_H1_R1_H2_R1.H1 := by
  intro k chart x r M φ L g F hx hφ hs hLip hL hch hF hcor
  obtain ⟨w, P, hw, hwi, hP, hg⟩ := hch
  obtain ⟨B, N, hB4, hBu, hN, hdiv, hnum⟩ := OMATent.nums x L r hx L.coe_nonneg hL
  let Q : ℕ → (Fin r → ℤ) → Fin r → ℝ := fun t z i => aeval
    (Sum.elim (fun _ => (t : ℝ)) (fun j : Fin i.val => (z (j.castLE i.isLt.le) : ℝ))) (P i)
  have hQ : ∀ t z z' i, (∀ j < i, z j = z' j) → Q t z i = Q t z' i := by
    intro t z z' i h
    have e : (fun j : Fin i.val => (z (j.castLE i.isLt.le) : ℝ)) =
        fun j : Fin i.val => (z' (j.castLE i.isLt.le) : ℝ) := by
      funext j
      rw [h _ (Fin.lt_def.mpr j.isLt)]
    simp only [Q, e]
  let V := Fintype.piFinset (fun _ : Fin r => Finset.Icc (-(N : ℤ)) N)
  let h : (Fin r → ℤ) → ℕ → ℝ := fun v t =>
    ∑' z : Fin r → ℤ, ∏ i, max 0 (1 - B * |(z i : ℝ) - (Q t z i + (v i : ℝ) / B)|)
  have hcard : (V.card : ℝ) = (2 * N + 1) ^ r := by
    have : (V.card : ℕ) = (2 * N + 1) ^ r := by
      simp only [V, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      congr 1
      omega
    rw [this]
    push_cast
    ring
  obtain ⟨v, hv⟩ := OMATent.averaging V (fun v => φ (fun i => (v i : ℝ) / B)) (fun v => hφ _)
    M F g h (L / B) (exp (-x)) (exp (-((2 + x) ^ 3))) (exp_pos _).le (exp_pos _) hF
    (fun t => by
      rw [hg t]
      exact OMATent.pointwise φ L hLip hs B hB4 N (by exact_mod_cast hN) (Q t) (hQ t)) hcor
    (by rw [hcard]; exact hnum)
  refine ⟨B, h v, hB4, hBu, ⟨w, fun i => P i + C ((v i : ℝ) / B), hw, hwi, fun i => ?_,
    fun t => ?_⟩, hv⟩
  · refine Submodule.add_mem _ (hP i) ?_
    rw [mem_restrictSupport_iff]
    intro m hm
    have hm0 : m = 0 := by
      have hm' := Finset.mem_coe.mp hm
      rw [mem_support_iff, coeff_C] at hm'
      by_contra hne
      exact hm' (if_neg (Ne.symm hne))
    rw [hm0]
    simp
  · simp only [h, Q, map_add, aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
