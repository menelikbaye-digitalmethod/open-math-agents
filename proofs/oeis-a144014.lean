import OMAStatements.S_oeis_a144014
import Mathlib

namespace OMA.S_oeis_a144014

open Finset Set Filter Topology

/-!
## Module 1: Pure-Integer Bernstein Polynomial Engine & 1D ODE Comparison
-/

def evalZ : List ℤ → ℝ → ℝ
  | [], _ => 0
  | c :: cs, x => (c : ℝ) + x * evalZ cs x

def polyAddZ : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => (a + b) :: polyAddZ as bs

def polyScaleZ (k : ℤ) (p : List ℤ) : List ℤ :=
  p.map (fun c => k * c)

def polyNegZ (p : List ℤ) : List ℤ :=
  p.map (fun c => -c)

def polyMulZ : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: as, q => polyAddZ (polyScaleZ a q) (0 :: polyMulZ as q)

def polyDerivGo (k : ℤ) : List ℤ → List ℤ
  | [] => []
  | c :: cs => (k * c) :: polyDerivGo (k + 1) cs

def polyDerivZ : List ℤ → List ℤ
  | [] => []
  | _ :: cs => polyDerivGo 1 cs

def polyEval1Z (p : List ℤ) : ℤ :=
  p.foldl (· + ·) 0

def polyEval0Z : List ℤ → ℤ
  | [] => 0
  | c :: _ => c

def toBernsteinZ (q : List ℤ) : List ℤ :=
  let D := q.length - 1
  (List.range (D + 1)).map fun k =>
    ((List.range (k + 1)).foldl (fun acc i =>
      acc + q.getD i 0 * (Nat.choose (D - i) (k - i) : ℤ)) 0)

lemma evalZ_add (p q : List ℤ) (x : ℝ) :
    evalZ (polyAddZ p q) x = evalZ p x + evalZ q x := by
  induction p generalizing q with
  | nil => simp [polyAddZ, evalZ]
  | cons a as ih =>
    cases q with
    | nil => simp [polyAddZ, evalZ]
    | cons b bs =>
      simp only [polyAddZ, evalZ, Int.cast_add, ih]
      ring

lemma evalZ_scale (k : ℤ) (p : List ℤ) (x : ℝ) :
    evalZ (polyScaleZ k p) x = (k : ℝ) * evalZ p x := by
  induction p with
  | nil => simp [polyScaleZ, evalZ]
  | cons a as ih =>
    rw [polyScaleZ, List.map_cons, evalZ, evalZ]
    change (k * a : ℤ) + x * evalZ (polyScaleZ k as) x = (k : ℝ) * ((a : ℝ) + x * evalZ as x)
    rw [ih, Int.cast_mul]
    ring

lemma evalZ_neg (p : List ℤ) (x : ℝ) :
    evalZ (polyNegZ p) x = -evalZ p x := by
  induction p with
  | nil => simp [polyNegZ, evalZ]
  | cons a as ih =>
    rw [polyNegZ, List.map_cons, evalZ, evalZ]
    change (-a : ℤ) + x * evalZ (polyNegZ as) x = -((a : ℝ) + x * evalZ as x)
    rw [ih, Int.cast_neg]
    ring

lemma evalZ_mul (p q : List ℤ) (x : ℝ) :
    evalZ (polyMulZ p q) x = evalZ p x * evalZ q x := by
  induction p with
  | nil => simp [polyMulZ, evalZ]
  | cons a as ih =>
    simp only [polyMulZ, evalZ_add, evalZ_scale, evalZ, Int.cast_zero, zero_add, ih]
    ring

lemma evalZ_zero (p : List ℤ) : evalZ p 0 = (polyEval0Z p : ℝ) := by
  cases p <;> simp [evalZ, polyEval0Z]

lemma evalZ_one (p : List ℤ) : evalZ p 1 = (polyEval1Z p : ℝ) := by
  have hgo : ∀ (acc : ℤ) (l : List ℤ),
      ((l.foldl (· + ·) acc : ℤ) : ℝ) = (acc : ℝ) + evalZ l 1 := by
    intro acc l
    induction l generalizing acc with
    | nil => simp [evalZ]
    | cons c cs ih =>
      simp only [List.foldl_cons, evalZ, one_mul, ih, Int.cast_add]
      ring
  have h := hgo 0 p
  simp only [Int.cast_zero, zero_add] at h
  exact h.symm

lemma hasDerivAt_evalZ_go : ∀ (p : List ℤ) (k : ℕ) (x : ℝ),
    evalZ (polyDerivGo ((k : ℤ) + 1) p) x =
      (k : ℝ) * evalZ p x + evalZ (polyDerivGo 1 p) x := by
  intro p
  induction p with
  | nil => intro k x; simp [polyDerivGo, evalZ]
  | cons c cs ih =>
    intro k x
    simp only [polyDerivGo, evalZ]
    have h1 : (k : ℤ) + 1 + 1 = ((k + 1 : ℕ) : ℤ) + 1 := by push_cast; ring
    rw [h1, ih (k + 1) x]
    have h2 : (1 : ℤ) + 1 = ((1 : ℕ) : ℤ) + 1 := by norm_num
    rw [h2, ih 1 x]
    push_cast
    ring

lemma hasDerivAt_evalZ (p : List ℤ) (x : ℝ) :
    HasDerivAt (fun t => evalZ p t) (evalZ (polyDerivZ p) x) x := by
  induction p with
  | nil =>
    simpa [evalZ, polyDerivZ] using hasDerivAt_const x (0 : ℝ)
  | cons c cs ih =>
    simp only [evalZ, polyDerivZ]
    have hmul := (hasDerivAt_id x).fun_mul ih
    have hadd := (hasDerivAt_const x (c : ℝ)).fun_add hmul
    apply hadd.congr_deriv
    simp only [id_eq, one_mul, zero_add]
    cases cs with
    | nil => simp [polyDerivGo, polyDerivZ, evalZ]
    | cons d ds =>
      simp only [polyDerivGo, polyDerivZ, evalZ]
      have h2 : (1 : ℤ) + 1 = ((1 : ℕ) : ℤ) + 1 := by norm_num
      rw [h2, hasDerivAt_evalZ_go ds 1 x]
      push_cast
      ring

lemma evalZ_eq_sum (p : List ℤ) (x : ℝ) :
    evalZ p x = ∑ i ∈ Finset.range p.length, (p.getD i 0 : ℝ) * x ^ i := by
  induction p with
  | nil => simp [evalZ]
  | cons c cs ih =>
    simp only [evalZ, List.length_cons, Finset.sum_range_succ', pow_zero, mul_one,
      List.getD_cons_zero, List.getD_cons_succ, ih, Finset.mul_sum]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_succ']
    ring

lemma evalZ_eq_bernstein (q : List ℤ) (hq : q ≠ []) (u : ℝ) :
    let D := q.length - 1
    evalZ q u = ∑ k ∈ Finset.range (D + 1),
      ((toBernsteinZ q).getD k 0 : ℝ) * u ^ k * (1 - u) ^ (D - k) := by
  intro D
  have hlen : q.length = D + 1 := by
    have : 0 < q.length := List.length_pos_iff.mpr hq
    omega
  rw [evalZ_eq_sum, hlen]
  have hfold : ∀ (k : ℕ), k < D + 1 →
      ((toBernsteinZ q).getD k 0 : ℝ) =
        ∑ i ∈ Finset.range (k + 1), (q.getD i 0 : ℝ) * (Nat.choose (D - i) (k - i) : ℝ) := by
    intro k hk
    have hget : (toBernsteinZ q).getD k 0 =
        (List.range (k + 1)).foldl (fun acc i =>
          acc + q.getD i 0 * (Nat.choose (D - i) (k - i) : ℤ)) 0 := by
      have hk' : k < q.length - 1 + 1 := hk
      simp only [toBernsteinZ, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range hk', Option.map_some, Option.getD_some]
      rfl
    rw [hget]
    have hsum_fold : ∀ (m : ℕ),
        (((List.range m).foldl (fun acc i =>
          acc + q.getD i 0 * (Nat.choose (D - i) (k - i) : ℤ)) 0 : ℤ) : ℝ) =
        ∑ i ∈ Finset.range m, (q.getD i 0 : ℝ) * (Nat.choose (D - i) (k - i) : ℝ) := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          Finset.sum_range_succ, Int.cast_add, ihm, Int.cast_mul, Int.cast_natCast]
    exact hsum_fold (k + 1)
  have hrhs : ∑ k ∈ Finset.range (D + 1),
      ((toBernsteinZ q).getD k 0 : ℝ) * u ^ k * (1 - u) ^ (D - k) =
      ∑ k ∈ Finset.range (D + 1), ∑ i ∈ Finset.range (k + 1),
        (q.getD i 0 : ℝ) * (Nat.choose (D - i) (k - i) : ℝ) * u ^ k * (1 - u) ^ (D - k) := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [hfold k (Finset.mem_range.mp hk), Finset.sum_mul, Finset.sum_mul]
  rw [hrhs]
  -- Swap sums: k ∈ [0, D], i ∈ [0, k] <-> i ∈ [0, D], k ∈ [i, D]
  have hswap :
      ∑ i ∈ Finset.range (D + 1), (q.getD i 0 : ℝ) * u ^ i =
      ∑ i ∈ Finset.range (D + 1), ∑ j ∈ Finset.range (D - i + 1),
        (q.getD i 0 : ℝ) * (Nat.choose (D - i) j : ℝ) * u ^ (i + j) * (1 - u) ^ (D - (i + j)) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hiD : i ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hbin : (1 : ℝ) = ∑ j ∈ Finset.range (D - i + 1),
        u ^ j * (1 - u) ^ (D - i - j) * (Nat.choose (D - i) j : ℝ) := by
      have := add_pow u (1 - u) (D - i)
      rw [show u + (1 - u) = (1 : ℝ) by ring, one_pow] at this
      exact this
    calc (q.getD i 0 : ℝ) * u ^ i = (q.getD i 0 : ℝ) * u ^ i * 1 := (mul_one _).symm
      _ = (q.getD i 0 : ℝ) * u ^ i * ∑ j ∈ Finset.range (D - i + 1),
            u ^ j * (1 - u) ^ (D - i - j) * (Nat.choose (D - i) j : ℝ) := by rw [← hbin]
      _ = ∑ j ∈ Finset.range (D - i + 1),
            (q.getD i 0 : ℝ) * (Nat.choose (D - i) j : ℝ) * u ^ (i + j) * (1 - u) ^ (D - (i + j)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          rw [pow_add, Nat.sub_sub]
          ring
  rw [hswap]
  -- Reindex both sides as sums over pairs (i, k) with i ≤ k ≤ D
  have h1 : ∑ i ∈ Finset.range (D + 1), ∑ j ∈ Finset.range (D - i + 1),
      (q.getD i 0 : ℝ) * (Nat.choose (D - i) j : ℝ) * u ^ (i + j) * (1 - u) ^ (D - (i + j)) =
      ∑ x ∈ ((Finset.range (D + 1)) ×ˢ (Finset.range (D + 1))).filter (fun x => x.1 ≤ x.2),
        (q.getD x.1 0 : ℝ) * (Nat.choose (D - x.1) (x.2 - x.1) : ℝ) * u ^ x.2 * (1 - u) ^ (D - x.2) := by
    rw [Finset.sum_sigma']
    refine Finset.sum_nbij (fun x => (x.1, x.1 + x.2)) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_sigma, Finset.mem_range] at hx
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      omega
    · rintro ⟨a, b⟩ _ ⟨a', b'⟩ _ hxy
      simp only [Prod.mk.injEq] at hxy
      rcases hxy with ⟨rfl, hb⟩
      have : b = b' := by omega
      subst this; rfl
    · intro y hy
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hy
      refine ⟨⟨y.1, y.2 - y.1⟩, ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range]; omega
      · apply Prod.ext
        · rfl
        · dsimp only; omega
    · intro x _
      simp
  have h2 : ∑ k ∈ Finset.range (D + 1), ∑ i ∈ Finset.range (k + 1),
      (q.getD i 0 : ℝ) * (Nat.choose (D - i) (k - i) : ℝ) * u ^ k * (1 - u) ^ (D - k) =
      ∑ x ∈ ((Finset.range (D + 1)) ×ˢ (Finset.range (D + 1))).filter (fun x => x.1 ≤ x.2),
        (q.getD x.1 0 : ℝ) * (Nat.choose (D - x.1) (x.2 - x.1) : ℝ) * u ^ x.2 * (1 - u) ^ (D - x.2) := by
    rw [Finset.sum_sigma']
    refine Finset.sum_nbij (fun x => (x.2, x.1)) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_sigma, Finset.mem_range] at hx
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      omega
    · rintro ⟨a, b⟩ _ ⟨a', b'⟩ _ hxy
      simp only [Prod.mk.injEq] at hxy
      rcases hxy with ⟨rfl, rfl⟩
      rfl
    · intro y hy
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hy
      refine ⟨⟨y.2, y.1⟩, ?_, by rfl⟩
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range]; omega
    · intro x _; rfl
  rw [h1, h2]

lemma evalZ_nonneg_of_bernstein (q : List ℤ) (hq : q ≠ [])
    (hall : (toBernsteinZ q).all (fun c => decide (0 ≤ c)) = true)
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : 0 ≤ evalZ q u := by
  rw [evalZ_eq_bernstein q hq u]
  apply Finset.sum_nonneg
  intro k hk
  have hlen : (toBernsteinZ q).length = q.length - 1 + 1 := by simp [toBernsteinZ]
  have hk' : k < (toBernsteinZ q).length := by rw [hlen]; exact Finset.mem_range.mp hk
  have hc : (0 : ℤ) ≤ (toBernsteinZ q).getD k 0 := by
    rw [List.getD_eq_getElem _ _ hk']
    have := List.all_eq_true.mp hall _ (List.getElem_mem hk')
    exact of_decide_eq_true this
  have hcr : (0 : ℝ) ≤ ((toBernsteinZ q).getD k 0 : ℝ) := by exact_mod_cast hc
  exact mul_nonneg (mul_nonneg hcr (pow_nonneg hu0 k)) (pow_nonneg (by linarith) _)

lemma evalZ_pos_of_bernstein (q : List ℤ) (hq : q ≠ [])
    (hall : (toBernsteinZ q).all (fun c => decide (0 < c)) = true)
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : 0 < evalZ q u := by
  rw [evalZ_eq_bernstein q hq u]
  set D := q.length - 1
  have hlen : (toBernsteinZ q).length = D + 1 := by simp [toBernsteinZ, D]
  have hterm_nonneg : ∀ k ∈ Finset.range (D + 1),
      0 ≤ ((toBernsteinZ q).getD k 0 : ℝ) * u ^ k * (1 - u) ^ (D - k) := by
    intro k hk
    have hk' : k < (toBernsteinZ q).length := by rw [hlen]; exact Finset.mem_range.mp hk
    have hc : (0 : ℤ) < (toBernsteinZ q).getD k 0 := by
      rw [List.getD_eq_getElem _ _ hk']
      exact of_decide_eq_true (List.all_eq_true.mp hall _ (List.getElem_mem hk'))
    have hcr : (0 : ℝ) ≤ ((toBernsteinZ q).getD k 0 : ℝ) := le_of_lt (Int.cast_pos.mpr hc)
    exact mul_nonneg (mul_nonneg hcr (pow_nonneg hu0 k)) (pow_nonneg (by linarith) _)
  by_cases hu : u = 0
  · subst hu
    have h0mem : 0 ∈ Finset.range (D + 1) := Finset.mem_range.mpr (Nat.succ_pos D)
    have h0pos : 0 < ((toBernsteinZ q).getD 0 0 : ℝ) * (0 : ℝ) ^ 0 * (1 - 0) ^ (D - 0) := by
      have hk' : 0 < (toBernsteinZ q).length := by rw [hlen]; omega
      have hc : (0 : ℤ) < (toBernsteinZ q).getD 0 0 := by
        rw [List.getD_eq_getElem _ _ hk']
        exact of_decide_eq_true (List.all_eq_true.mp hall _ (List.getElem_mem hk'))
      have hcr : (0 : ℝ) < ((toBernsteinZ q).getD 0 0 : ℝ) := Int.cast_pos.mpr hc
      simpa using hcr
    exact Finset.sum_pos' hterm_nonneg ⟨0, h0mem, h0pos⟩
  · have hu_pos : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hu)
    have hDmem : D ∈ Finset.range (D + 1) := Finset.mem_range.mpr (Nat.lt_succ_self D)
    have hDpos : 0 < ((toBernsteinZ q).getD D 0 : ℝ) * u ^ D * (1 - u) ^ (D - D) := by
      have hk' : D < (toBernsteinZ q).length := by rw [hlen]; omega
      have hc : (0 : ℤ) < (toBernsteinZ q).getD D 0 := by
        rw [List.getD_eq_getElem _ _ hk']
        exact of_decide_eq_true (List.all_eq_true.mp hall _ (List.getElem_mem hk'))
      have hcr : (0 : ℝ) < ((toBernsteinZ q).getD D 0 : ℝ) := Int.cast_pos.mpr hc
      rw [Nat.sub_self, pow_zero, mul_one]
      exact mul_pos hcr (pow_pos hu_pos D)
    exact Finset.sum_pos' hterm_nonneg ⟨D, hDmem, hDpos⟩

/-!
## 1D ODE Comparison Lemma
-/

lemma comparison_le {a b : ℝ} (_hab : a ≤ b) {f g f' g' : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hfd : ∀ x ∈ Ico a b, HasDerivWithinAt f (f' x) (Ici x) x)
    (hgd : ∀ x ∈ Ico a b, HasDerivWithinAt g (g' x) (Ici x) x)
    (h0 : f a ≤ g a)
    (hcross : ∀ x ∈ Ico a b, f x = g x → f' x < g' x) :
    ∀ x ∈ Icc a b, f x ≤ g x := by
  by_contra hnot
  push_neg at hnot
  rcases hnot with ⟨x, ⟨hax, hxb⟩, hgx⟩
  set S : Set ℝ := {t ∈ Icc a x | f t ≤ g t}
  have hS_ne : S.Nonempty := ⟨a, ⟨le_rfl, hax⟩, h0⟩
  have hS_bdd : BddAbove S := ⟨x, fun t ht => ht.1.2⟩
  set t0 := sSup S
  have ht0_ge : a ≤ t0 := le_csSup hS_bdd ⟨⟨le_rfl, hax⟩, h0⟩
  have ht0_le : t0 ≤ x := csSup_le hS_ne (fun t ht => ht.1.2)
  have hS_closed : IsClosed S := by
    have hcont : ContinuousOn (fun t => f t - g t) (Icc a x) :=
      (hf.mono (Icc_subset_Icc_right hxb)).sub (hg.mono (Icc_subset_Icc_right hxb))
    have hpre : S = (Icc a x) ∩ (fun t => f t - g t) ⁻¹' Set.Iic 0 := by
      ext t
      simp only [S, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, sub_nonpos]
    rw [hpre]
    exact hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have ht0_mem : t0 ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have ht0_lt : t0 < x := by
    rcases eq_or_lt_of_le ht0_le with h | hlt
    · rw [h] at ht0_mem; linarith [ht0_mem.2]
    · exact hlt
  have ht0_Ico : t0 ∈ Ico a b := ⟨ht0_ge, lt_of_lt_of_le ht0_lt hxb⟩
  have hfeq : f t0 = g t0 := by
    rcases eq_or_lt_of_le ht0_mem.2 with heq | hlt
    · exact heq
    · exfalso
      have hcont_at : ContinuousWithinAt (fun t => g t - f t) (Icc a x) t0 :=
        ((hg.mono (Icc_subset_Icc_right hxb)).sub (hf.mono (Icc_subset_Icc_right hxb)))
          t0 ⟨ht0_ge, ht0_le⟩
      have hnhds : ∀ᶠ t in 𝓝[Icc a x] t0, 0 < g t - f t :=
        hcont_at.eventually (Ioi_mem_nhds (by linarith))
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hnhds
      rcases hnhds with ⟨ε, hε, hball⟩
      let t1 := min x (t0 + ε / 2)
      have ht1_gt : t0 < t1 := lt_min ht0_lt (by linarith)
      have ht1_mem : t1 ∈ Icc a x := ⟨le_trans ht0_ge (le_of_lt ht1_gt), min_le_left _ _⟩
      have ht1_dist : dist t1 t0 < ε := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht1_gt)]
        have : t1 ≤ t0 + ε / 2 := min_le_right _ _
        linarith
      have hpos := hball ht1_dist ht1_mem
      have ht1_S : t1 ∈ S := ⟨ht1_mem, by linarith⟩
      linarith [le_csSup hS_bdd ht1_S]
  have hderiv : HasDerivWithinAt (fun t => g t - f t) (g' t0 - f' t0) (Ici t0) t0 :=
    (hgd t0 ht0_Ico).sub (hfd t0 ht0_Ico)
  have hdpos : 0 < g' t0 - f' t0 := sub_pos.mpr (hcross t0 ht0_Ico hfeq)
  have hslope : Tendsto (fun h => h⁻¹ • ((g (t0 + h) - f (t0 + h)) - (g t0 - f t0)))
      (𝓝[>] (0 : ℝ)) (𝓝 (g' t0 - f' t0)) := by
    have h1 := hasDerivWithinAt_iff_tendsto_slope.mp hderiv
    have h2 : Tendsto (fun h : ℝ => t0 + h) (𝓝[>] 0) (𝓝[>] t0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have h0 : Tendsto (fun h : ℝ => t0 + h) (𝓝[>] (0 : ℝ)) (𝓝 (t0 + 0)) :=
          (tendsto_const_nhds (x := t0)).add (tendsto_id.mono_left nhdsWithin_le_nhds)
        simpa using h0
      · filter_upwards [self_mem_nhdsWithin] with h hh
        exact lt_add_of_pos_right t0 hh
    have h3 : (𝓝[>] t0) ≤ 𝓝[Ici t0 \ {t0}] t0 := by
      apply nhdsWithin_mono
      intro t ht
      rw [Set.mem_Ioi] at ht
      exact ⟨le_of_lt ht, ne_of_gt ht⟩
    have h4 := h1.comp (h2.mono_right h3)
    simpa [Function.comp_def, slope_def_module, add_sub_cancel_left] using h4
  have hev : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h⁻¹ • ((g (t0 + h) - f (t0 + h)) - (g t0 - f t0)) :=
    hslope.eventually (Ioi_mem_nhds hdpos)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  rcases hev with ⟨ε, hε, hball⟩
  let h := min ((x - t0) / 2) (ε / 2)
  have hh_pos : 0 < h := lt_min (by linarith) (by linarith)
  have hh_dist : dist h 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hh_pos]
    exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hpos := hball hh_dist hh_pos
  simp only [smul_eq_mul, hfeq, sub_self, sub_zero] at hpos
  have hgf : 0 < g (t0 + h) - f (t0 + h) := by
    have hinv : 0 < h⁻¹ := inv_pos.mpr hh_pos
    nlinarith
  have ht1_S : t0 + h ∈ S := by
    refine ⟨⟨by linarith, ?_⟩, by linarith⟩
    have : h ≤ (x - t0) / 2 := min_le_left _ _
    linarith
  linarith [le_csSup hS_bdd ht1_S]

/-!
## Bernstein Certificate Data & Decidable Check
-/

def certScale : ℤ := 1000000000000000000

def loPolys : List (List ℤ) := [
  [0, 99999999999999896, 5000000000000313, -833333333342481, -229166666526964, -10250001279196, 5740285380665, 1205504953426, -34509914229, -52990331399, -6353987588, 1007676517, 631259532, -30022589, -18002606],
  [103934103525863297, 106574165059480863, 1130853119118974, -1702357848456645, -161941012173817, 40187601874372, 8370259325719, -1021395534438, -411396606581, 21011402142, 19579219337, 891990439, -1464621267, 127958736, 14799760],
  [209821988073640891, 103322131329298532, -4451803804494721, -1835646336450851, 106439027896951, 52949467619003, -5099217140899, -1802043882954, 290004902986, 63907442848, -16118174434, -2708490225, 1360301045, -147992127, -1003923],
  [307009492793472122, 89561597167345964, -8895320483390436, -1025967434375542, 256267165436136, 4375638418015, -7861344468640, 810702617416, 172909105456, -54415631297, 788359720, 2305143214, -499291253, 31251060, 1910671],
  [386903515325902606, 69699428816635826, -10489744412262758, -80507948333618, 194550410620687, -22028884296598, -1087335546850, 755042667882, -102226919035, -3519453038, 3957545541, -700245325, 24044534, 12166415, -1817593],
  [446204778560708676, 49144417457082000, -9787555881149899, 476431764876309, 87541899133701, -18160309227785, 1585183669331, 88037115996, -49243507243, 7908915559, -474987944, -98922522, 34512497, -5220057, 370305],
  [486109084833368924, 31267766147263365, -7990104757601481, 677620867915803, 21030215067407, -8705582955430, 1365568415033, -91185868978, -4283104108, 2319618566, -409772030, 42111349, -1572219, -309383, 45958],
  [510077963772622776, 17368550245701202, -5899600738007008, 698718113732725, -5286333082151, -2460016082102, 733746056615, -78838766084, 4063495430, 62567210, -93362058, 15285338, -1843086, 162341, -6165],
  [522238543998474983, 7635940588616913, -3850301419210813, 665111953632477, -9062615603609, 504556835840, 286921056910, -51439973930, 2225478305, -332102683, -6609233, 3595503, -289095, 79286, -3831],
  [526680974433977023, 1898322165249874, -1901021862386944, 637941569617362, -3922767785019, 1228486576718, -38611384925, -45304483022, -520199883, -214973723, 32597796, 4992806, 305742, 50508, -17339]
]

def hiPolys : List (List ℤ) := [
  [0, 100000000000000096, 5000000000000313, -833333333342481, -229166666526964, -10250001279196, 5740285380665, 1205504953426, -34509914229, -52990331399, -6353987588, 1007676517, 631259532, -30022589, -18002606],
  [103934103525863497, 106574165059481063, 1130853119118974, -1702357848456645, -161941012173817, 40187601874372, 8370259325719, -1021395534438, -411396606581, 21011402142, 19579219337, 891990439, -1464621267, 127958736, 14799760],
  [209821988073641291, 103322131329298732, -4451803804494721, -1835646336450851, 106439027896951, 52949467619003, -5099217140899, -1802043882954, 290004902986, 63907442848, -16118174434, -2708490225, 1360301045, -147992127, -1003923],
  [307009492793472722, 89561597167346164, -8895320483390436, -1025967434375542, 256267165436136, 4375638418015, -7861344468640, 810702617416, 172909105456, -54415631297, 788359720, 2305143214, -499291253, 31251060, 1910671],
  [386903515325903406, 69699428816636026, -10489744412262758, -80507948333618, 194550410620687, -22028884296598, -1087335546850, 755042667882, -102226919035, -3519453038, 3957545541, -700245325, 24044534, 12166415, -1817593],
  [446204778560709676, 49144417457082200, -9787555881149899, 476431764876309, 87541899133701, -18160309227785, 1585183669331, 88037115996, -49243507243, 7908915559, -474987944, -98922522, 34512497, -5220057, 370305],
  [486109084833370124, 31267766147263565, -7990104757601481, 677620867915803, 21030215067407, -8705582955430, 1365568415033, -91185868978, -4283104108, 2319618566, -409772030, 42111349, -1572219, -309383, 45958],
  [510077963772624176, 17368550245701402, -5899600738007008, 698718113732725, -5286333082151, -2460016082102, 733746056615, -78838766084, 4063495430, 62567210, -93362058, 15285338, -1843086, 162341, -6165],
  [522238543998476583, 7635940588617113, -3850301419210813, 665111953632477, -9062615603609, 504556835840, 286921056910, -51439973930, 2225478305, -332102683, -6609233, 3595503, -289095, 79286, -3831],
  [526680974433978823, 1898322165250074, -1901021862386944, 637941569617362, -3922767785019, 1228486576718, -38611384925, -45304483022, -520199883, -214973723, 32597796, 4992806, 305742, 50508, -17339]
]

def residualZ (idx : ℕ) (p : List ℤ) : List ℤ :=
  let lin : List ℤ := [10 - (idx : ℤ), -1]
  let sq := polyMulZ lin lin
  let q4 := polyMulZ sq sq
  let lhs := polyMulZ (polyAddZ (polyScaleZ certScale q4) (polyScaleZ 10000 p)) (polyDerivZ p)
  let rhs := polyScaleZ (-10 * certScale * certScale) sq
  polyAddZ lhs rhs

def checkOneSub (idx : ℕ) : Bool :=
  let plo := loPolys.getD idx []
  let phi := hiPolys.getD idx []
  let rlo := polyNegZ (residualZ idx plo)
  let rhi := residualZ idx phi
  (plo != []) && (phi != []) && (rlo != []) && (rhi != []) &&
  (toBernsteinZ plo).all (fun c => decide (0 ≤ c)) &&
  (toBernsteinZ phi).all (fun c => decide (0 ≤ c)) &&
  (toBernsteinZ rlo).all (fun c => decide (0 < c)) &&
  (toBernsteinZ rhi).all (fun c => decide (0 < c)) &&
  (idx == 0 || (toBernsteinZ plo).all (fun c => decide (0 < c)))

def checkChain : Bool :=
  (polyEval0Z (loPolys.getD 0 []) == 0) &&
  (polyEval0Z (hiPolys.getD 0 []) == 0) &&
  ((List.range 9).all fun i =>
    decide (polyEval0Z (loPolys.getD (i + 1) []) ≤ polyEval1Z (loPolys.getD i [])) &&
    decide (polyEval1Z (hiPolys.getD i []) ≤ polyEval0Z (hiPolys.getD (i + 1) []))) &&
  decide (527313437412130000 ≤ polyEval1Z (loPolys.getD 9 [])) &&
  decide (polyEval1Z (hiPolys.getD 9 []) < 527313437412140000)

lemma checkOneSub_ok : (List.range 10).all checkOneSub = true := by decide
lemma checkChain_ok : checkChain = true := by decide

/-!
## Real Power Series `A(x)`, Radius of Convergence `r`, Inverse ODE, and 14-Digit Enclosure
-/

noncomputable def cA (A : PowerSeries ℚ) (n : ℕ) : ℝ := (A.coeff n : ℝ)

lemma cA_zero {A : PowerSeries ℚ} (h0 : A.coeff 0 = 1) : cA A 0 = 1 := by
  simp [cA, h0]

lemma coeff_derivPS (A : PowerSeries ℚ) (m : ℕ) :
    (derivPS A).coeff m = ((m + 1 : ℕ) : ℚ) * A.coeff (m + 1) := by
  simp [derivPS]

lemma cA_one {A : PowerSeries ℚ} (hode : derivPS A = 1 + PowerSeries.X * A ^ 4) :
    cA A 1 = 1 := by
  have h := congrArg (fun P => P.coeff 0) hode
  simp only [coeff_derivPS, Nat.zero_add, Nat.cast_one, one_mul, map_add,
    PowerSeries.coeff_one, ↓reduceIte, PowerSeries.coeff_zero_X_mul, add_zero] at h
  simp [cA, h]

lemma cA_succ_succ {A : PowerSeries ℚ} (hode : derivPS A = 1 + PowerSeries.X * A ^ 4) (n : ℕ) :
    ((n + 2 : ℕ) : ℝ) * cA A (n + 2) =
      ∑ x ∈ HasAntidiagonal.antidiagonal n,
        (∑ y ∈ HasAntidiagonal.antidiagonal x.1, cA A y.1 * cA A y.2) *
        (∑ y ∈ HasAntidiagonal.antidiagonal x.2, cA A y.1 * cA A y.2) := by
  have h := congrArg (fun P => P.coeff (n + 1)) hode
  simp only [coeff_derivPS, map_add, PowerSeries.coeff_one, Nat.succ_ne_zero, ↓reduceIte,
    zero_add, PowerSeries.coeff_succ_X_mul] at h
  have hpow : A ^ 4 = (A * A) * (A * A) := by ring
  rw [hpow, PowerSeries.coeff_mul] at h
  have hcast : (((n + 2 : ℕ) : ℚ) * A.coeff (n + 2) : ℝ) =
      ((∑ p ∈ HasAntidiagonal.antidiagonal n, (A * A).coeff p.1 * (A * A).coeff p.2 : ℚ) : ℝ) := by
    exact_mod_cast h
  simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_sum, PowerSeries.coeff_mul] at hcast
  simpa [cA] using hcast

lemma cA_pos {A : PowerSeries ℚ} (h0 : A.coeff 0 = 1)
    (hode : derivPS A = 1 + PowerSeries.X * A ^ 4) :
    ∀ n : ℕ, 0 < cA A n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => rw [cA_zero h0]; norm_num
    | 1 => rw [cA_one hode]; norm_num
    | m + 2 =>
      have hrec := cA_succ_succ hode m
      have hterm_nonneg : ∀ x ∈ HasAntidiagonal.antidiagonal m,
          0 ≤ (∑ y ∈ HasAntidiagonal.antidiagonal x.1, cA A y.1 * cA A y.2) *
              (∑ y ∈ HasAntidiagonal.antidiagonal x.2, cA A y.1 * cA A y.2) := by
        intro x hx
        have hx1 : x.1 < m + 2 := by have := HasAntidiagonal.mem_antidiagonal.mp hx; omega
        have hx2 : x.2 < m + 2 := by have := HasAntidiagonal.mem_antidiagonal.mp hx; omega
        refine mul_nonneg (Finset.sum_nonneg ?_) (Finset.sum_nonneg ?_)
        · intro y hy
          have := HasAntidiagonal.mem_antidiagonal.mp hy
          exact mul_nonneg (le_of_lt (ih y.1 (by omega))) (le_of_lt (ih y.2 (by omega)))
        · intro y hy
          have := HasAntidiagonal.mem_antidiagonal.mp hy
          exact mul_nonneg (le_of_lt (ih y.1 (by omega))) (le_of_lt (ih y.2 (by omega)))
      have h0mem : (m, 0) ∈ HasAntidiagonal.antidiagonal m := HasAntidiagonal.mem_antidiagonal.mpr (add_zero m)
      have h0pos : 0 < (∑ y ∈ HasAntidiagonal.antidiagonal m, cA A y.1 * cA A y.2) *
          (∑ y ∈ HasAntidiagonal.antidiagonal 0, cA A y.1 * cA A y.2) := by
        apply mul_pos
        · refine Finset.sum_pos' ?_ ⟨(m, 0), HasAntidiagonal.mem_antidiagonal.mpr (add_zero m), ?_⟩
          · intro y hy; have := HasAntidiagonal.mem_antidiagonal.mp hy
            exact mul_nonneg (le_of_lt (ih y.1 (by omega))) (le_of_lt (ih y.2 (by omega)))
          · exact mul_pos (ih m (by omega)) (ih 0 (by omega))
        · simp [cA_zero h0]
      have hsum_pos : 0 < ((m + 2 : ℕ) : ℝ) * cA A (m + 2) := by
        rw [hrec]
        exact Finset.sum_pos' hterm_nonneg ⟨(m, 0), h0mem, h0pos⟩
      have hm2 : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
      nlinarith

lemma cA_nonneg {A : PowerSeries ℚ} (h0 : A.coeff 0 = 1)
    (hode : derivPS A = 1 + PowerSeries.X * A ^ 4) (n : ℕ) :
    0 ≤ cA A n :=
  le_of_lt (cA_pos h0 hode n)

noncomputable def partialA (A : PowerSeries ℚ) (N : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.range (N + 1), cA A n * x ^ n

lemma partialA_zero {A : PowerSeries ℚ} (h0 : A.coeff 0 = 1) (N : ℕ) :
    partialA A N 0 = 1 := by
  rw [partialA, Finset.sum_range_succ']
  simp [cA_zero h0]

lemma hasDerivAt_partialA (A : PowerSeries ℚ) (N : ℕ) (x : ℝ) :
    HasDerivAt (partialA A N)
      (∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℝ) * cA A (n + 1) * x ^ n) x := by
  have hterm : ∀ n ∈ Finset.range (N + 1),
      HasDerivAt (fun t => cA A n * t ^ n) (cA A n * ((n : ℝ) * x ^ (n - 1))) x := by
    intro n _
    exact (hasDerivAt_pow n x).const_mul (cA A n)
  have hsum := HasDerivAt.fun_sum hterm
  apply hsum.congr_deriv
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, Nat.add_sub_cancel]
  apply Finset.sum_congr rfl
  intro n _
  ring

lemma sum_antidiagonal_le_mul_clean {f g : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) (hg : ∀ j, 0 ≤ g j)
    {M N : ℕ} (hMN : M ≤ N) :
    ∑ m ∈ Finset.range M, ∑ p ∈ HasAntidiagonal.antidiagonal m, f p.1 * g p.2 ≤
      (∑ i ∈ Finset.range N, f i) * (∑ j ∈ Finset.range N, g j) := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  have hsub : ((Finset.range M).biUnion HasAntidiagonal.antidiagonal) ⊆
      Finset.range N ×ˢ Finset.range N := by
    intro p hp
    simp only [Finset.mem_biUnion, Finset.mem_range, HasAntidiagonal.mem_antidiagonal] at hp
    rcases hp with ⟨m, hm, hsum⟩
    simp only [Finset.mem_product, Finset.mem_range]
    omega
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range M) : Set ℕ) HasAntidiagonal.antidiagonal := by
    intro m1 _ m2 _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [HasAntidiagonal.mem_antidiagonal] at hp1 hp2
    exact hne (by omega)
  rw [← Finset.sum_biUnion hdisj]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => mul_nonneg (hf p.1) (hg p.2))

lemma partialA_deriv_le {A : PowerSeries ℚ} (h0 : A.coeff 0 = 1)
    (hode : derivPS A = 1 + PowerSeries.X * A ^ 4) (N : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℝ) * cA A (n + 1) * x ^ n ≤
      1 + x * (partialA A N x) ^ 4 := by
  cases N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    have hp : 0 ≤ (partialA A 0 x) ^ 4 := by positivity
    nlinarith
  | succ N =>
    rw [Finset.sum_range_succ']
    simp only [Nat.zero_add, Nat.cast_one, one_mul, pow_zero, mul_one, cA_one hode]
    rw [add_comm]
    gcongr
    have hpull : ∑ n ∈ Finset.range N, ((n + 1 + 1 : ℕ) : ℝ) * cA A (n + 1 + 1) * x ^ (n + 1) =
        x * ∑ n ∈ Finset.range N,
          ∑ p ∈ HasAntidiagonal.antidiagonal n,
            (∑ y ∈ HasAntidiagonal.antidiagonal p.1, (cA A y.1 * x ^ y.1) * (cA A y.2 * x ^ y.2)) *
            (∑ y ∈ HasAntidiagonal.antidiagonal p.2, (cA A y.1 * x ^ y.1) * (cA A y.2 * x ^ y.2)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n _
      rw [show n + 1 + 1 = n + 2 by omega, cA_succ_succ hode n, pow_succ']
      rw [show (∑ y ∈ HasAntidiagonal.antidiagonal n,
            (∑ y_1 ∈ HasAntidiagonal.antidiagonal y.1, cA A y_1.1 * cA A y_1.2) *
            (∑ y_1 ∈ HasAntidiagonal.antidiagonal y.2, cA A y_1.1 * cA A y_1.2)) * (x * x ^ n) =
          x * ((∑ y ∈ HasAntidiagonal.antidiagonal n,
            (∑ y_1 ∈ HasAntidiagonal.antidiagonal y.1, cA A y_1.1 * cA A y_1.2) *
            (∑ y_1 ∈ HasAntidiagonal.antidiagonal y.2, cA A y_1.1 * cA A y_1.2)) * x ^ n) by ring]
      congr 1
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro p hp
      have hp_eq : p.1 + p.2 = n := HasAntidiagonal.mem_antidiagonal.mp hp
      rw [← hp_eq, pow_add]
      have h1 : (∑ y ∈ HasAntidiagonal.antidiagonal p.1, cA A y.1 * cA A y.2) * x ^ p.1 =
          ∑ y ∈ HasAntidiagonal.antidiagonal p.1, (cA A y.1 * x ^ y.1) * (cA A y.2 * x ^ y.2) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro y hy
        rw [← HasAntidiagonal.mem_antidiagonal.mp hy, pow_add]; ring
      have h2 : (∑ y ∈ HasAntidiagonal.antidiagonal p.2, cA A y.1 * cA A y.2) * x ^ p.2 =
          ∑ y ∈ HasAntidiagonal.antidiagonal p.2, (cA A y.1 * x ^ y.1) * (cA A y.2 * x ^ y.2) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro y hy
        rw [← HasAntidiagonal.mem_antidiagonal.mp hy, pow_add]; ring
      calc (∑ y ∈ HasAntidiagonal.antidiagonal p.1, cA A y.1 * cA A y.2) *
            (∑ y ∈ HasAntidiagonal.antidiagonal p.2, cA A y.1 * cA A y.2) * (x ^ p.1 * x ^ p.2)
          = ((∑ y ∈ HasAntidiagonal.antidiagonal p.1, cA A y.1 * cA A y.2) * x ^ p.1) *
            ((∑ y ∈ HasAntidiagonal.antidiagonal p.2, cA A y.1 * cA A y.2) * x ^ p.2) := by ring
        _ = _ := by rw [h1, h2]
    rw [hpull]
    apply mul_le_mul_of_nonneg_left _ hx
    let f : ℕ → ℝ := fun k => cA A k * x ^ k
    have hf : ∀ k, 0 ≤ f k := fun k => mul_nonneg (le_of_lt (cA_pos h0 hode k)) (pow_nonneg hx k)
    let g : ℕ → ℝ := fun m => ∑ y ∈ HasAntidiagonal.antidiagonal m, f y.1 * f y.2
    have hg : ∀ m, 0 ≤ g m := fun m => Finset.sum_nonneg (fun y _ => mul_nonneg (hf y.1) (hf y.2))
    have hstep1 : ∑ n ∈ Finset.range N, ∑ p ∈ HasAntidiagonal.antidiagonal n, g p.1 * g p.2 ≤
        (∑ m ∈ Finset.range (N + 1), g m) * (∑ m ∈ Finset.range (N + 1), g m) :=
      sum_antidiagonal_le_mul_clean hg hg (by omega)
    have hstep2 : ∑ m ∈ Finset.range (N + 1), g m ≤
        (∑ i ∈ Finset.range (N + 2), f i) * (∑ j ∈ Finset.range (N + 2), f j) :=
      sum_antidiagonal_le_mul_clean hf hf (by omega)
    have hstep2_nn : 0 ≤ ∑ m ∈ Finset.range (N + 1), g m := Finset.sum_nonneg (fun m _ => hg m)
    have hmul2 : (∑ m ∈ Finset.range (N + 1), g m) * (∑ m ∈ Finset.range (N + 1), g m) ≤
        ((∑ i ∈ Finset.range (N + 2), f i) * (∑ j ∈ Finset.range (N + 2), f j)) *
        ((∑ i ∈ Finset.range (N + 2), f i) * (∑ j ∈ Finset.range (N + 2), f j)) :=
      mul_le_mul hstep2 hstep2 hstep2_nn (mul_nonneg (Finset.sum_nonneg (fun i _ => hf i))
        (Finset.sum_nonneg (fun j _ => hf j)))
    calc ∑ n ∈ Finset.range N, ∑ p ∈ HasAntidiagonal.antidiagonal n, g p.1 * g p.2
        ≤ ((∑ i ∈ Finset.range (N + 2), f i) * (∑ j ∈ Finset.range (N + 2), f j)) *
          ((∑ i ∈ Finset.range (N + 2), f i) * (∑ j ∈ Finset.range (N + 2), f j)) :=
          le_trans hstep1 hmul2
      _ = (partialA A (N + 1) x) ^ 4 := by
          simp only [partialA, f]; ring

noncomputable def radA (A : PowerSeries ℚ) : ℝ :=
  sSup {x : ℝ | 0 ≤ x ∧ Summable (fun n => cA A n * x ^ n)}

noncomputable def Areal (A : PowerSeries ℚ) (x : ℝ) : ℝ :=
  ∑' n : ℕ, cA A n * x ^ n

noncomputable def Acomp (A : PowerSeries ℚ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, (cA A n : ℂ) * z ^ n

lemma summable_Areal_of_eighth {A : PowerSeries ℚ} (h0 : A.coeff 0 = 1)
    (hode : derivPS A = 1 + PowerSeries.X * A ^ 4) :
    Summable (fun n => cA A n * ((1 : ℝ) / 8) ^ n) := by
  have hle : ∀ N : ℕ, partialA A N (1 / 8) ≤ 4 / 3 := by
    intro N
    have hcomp := comparison_le (a := (0 : ℝ)) (b := 1 / 8) (by norm_num)
      (f := partialA A N) (g := fun t => (1 - 2 * t)⁻¹)
      (f' := fun t => ∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℝ) * cA A (n + 1) * t ^ n)
      (g' := fun t => 2 / (1 - 2 * t) ^ 2)
      (fun t _ => (hasDerivAt_partialA A N t).continuousAt.continuousWithinAt)
      (by
        apply ContinuousOn.inv₀
          (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn
        intro t ht; simp only [Set.mem_Icc] at ht
        change 1 - 2 * t ≠ 0; linarith)
      (fun t _ => (hasDerivAt_partialA A N t).hasDerivWithinAt)
      (by
        intro t ht
        have hne : 1 - 2 * t ≠ 0 := by simp only [Set.mem_Ico] at ht; linarith
        have hd1 : HasDerivAt (fun s : ℝ => 1 - 2 * s) (-2) t := by
          have h := (hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_id t).const_mul 2)
          simpa using h
        have hd2 := hd1.inv hne
        exact (hd2.congr_deriv (by field_simp [hne])).hasDerivWithinAt)
      (by rw [partialA_zero h0]; norm_num)
      (by
        intro t ht heq
        have ht0 : 0 ≤ t := ht.1
        have ht8 : t < 1 / 8 := ht.2
        have hpos : 3 / 4 ≤ 1 - 2 * t := by linarith
        have hle1 : (1 - 2 * t)⁻¹ ≤ 4 / 3 := by
          rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
        have hle_d := partialA_deriv_le h0 hode N ht0
        rw [heq] at hle_d
        have h4 : ((1 - 2 * t)⁻¹) ^ 4 ≤ (4 / 3 : ℝ) ^ 4 :=
          pow_le_pow_left₀ (inv_nonneg.mpr (by linarith)) hle1 4
        have hg' : (2 : ℝ) ≤ 2 / (1 - 2 * t) ^ 2 := by
          rw [le_div_iff₀ (by positivity)]
          have hsq : (1 - 2 * t) ^ 2 ≤ 1 := by nlinarith
          linarith
        nlinarith)
      (1 / 8) ⟨by norm_num, le_rfl⟩
    convert hcomp using 1; norm_num
  refine summable_of_sum_range_le (fun n => mul_nonneg (le_of_lt (cA_pos h0 hode n)) (by positivity))
    (c := 4 / 3) (fun N => ?_)
  cases N with
  | zero => simp; norm_num
  | succ N => exact hle N

lemma summable_of_lt_summable {A : PowerSeries ℚ} (h0 : A.coeff 0 = 1)
    (hode : derivPS A = 1 + PowerSeries.X * A ^ 4) {x ρ : ℝ}
    (hx : 0 ≤ x) (hρ0 : 0 ≤ ρ) (hρx : ρ < x)
    (hs : Summable (fun n => cA A n * x ^ n)) :
    Summable (fun n => cA A n * ρ ^ n) ∧
    Summable (fun n => ((n + 1 : ℕ) : ℝ) * cA A (n + 1) * ρ ^ n) := by
  have hxpos : 0 < x := lt_of_le_of_lt hρ0 hρx
  constructor
  · refine Summable.of_nonneg_of_le (fun n => mul_nonneg (le_of_lt (cA_pos h0 hode n)) (pow_nonneg hρ0 n))
      (fun n => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ0 (le_of_lt hρx) n) (le_of_lt (cA_pos h0 hode n))) hs
  · have hq : ρ / x < 1 := (div_lt_one hxpos).mpr hρx
    have hq0 : 0 ≤ ρ / x := div_nonneg hρ0 (le_of_lt hxpos)
    have hlim : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * (ρ / x) ^ n) atTop (𝓝 0) := by
      have h1 := tendsto_pow_const_div_const_pow_of_one_lt 1 (r := x / ρ)
      by_cases hρz : ρ = 0
      · subst hρz
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with n hn
        simp [zero_pow (by omega : n ≠ 0)]
      · have hρpos : 0 < ρ := lt_of_le_of_ne hρ0 (Ne.symm hρz)
        have hgt : 1 < x / ρ := (one_lt_div hρpos).mpr hρx
        have h2 := tendsto_pow_const_div_const_pow_of_one_lt 1 hgt
        have h3 : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) / (x / ρ) ^ (n + 1)) atTop (𝓝 0) := by
          simpa [Function.comp_def, pow_one] using h2.comp (tendsto_add_atTop_nat 1)
        have h4 := h3.const_mul (x / ρ)
        rw [mul_zero] at h4
        refine h4.congr fun n => ?_
        rw [pow_succ, div_pow, div_pow]
        field_simp [ne_of_gt hxpos, ne_of_gt hρpos]
    have hbdd : ∃ C : ℝ, ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) * (ρ / x) ^ n ≤ C := by
      rcases (hlim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))).exists_forall_of_atTop with ⟨N, hN⟩
      let M : ℝ := 1 + ∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℝ) * (ρ / x) ^ n
      refine ⟨M, fun n => ?_⟩
      by_cases hn : n < N
      · have hle := Finset.single_le_sum (f := fun k => ((k + 1 : ℕ) : ℝ) * (ρ / x) ^ k)
          (fun k _ => by positivity) (Finset.mem_range.mpr hn)
        linarith
      · have hlt : ((n + 1 : ℕ) : ℝ) * (ρ / x) ^ n < 1 := hN n (by omega)
        have hsum_nn : 0 ≤ ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) * (ρ / x) ^ k :=
          Finset.sum_nonneg (fun k _ => by positivity)
        linarith
    rcases hbdd with ⟨C, hC⟩
    have hs_shift : Summable (fun n => (C / x) * (cA A (n + 1) * x ^ (n + 1))) :=
      ((summable_nat_add_iff 1).mpr hs).mul_left (C / x)
    refine Summable.of_nonneg_of_le
      (fun n => by positivity [cA_pos h0 hode (n + 1)])
      (fun n => ?_) hs_shift
    have hterm : ((n + 1 : ℕ) : ℝ) * cA A (n + 1) * ρ ^ n =
        (((n + 1 : ℕ) : ℝ) * (ρ / x) ^ n) / x * (cA A (n + 1) * x ^ (n + 1)) := by
      rw [div_pow, pow_succ]
      field_simp [ne_of_gt hxpos]
    rw [hterm]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (hC n) (le_of_lt hxpos))
      (mul_nonneg (le_of_lt (cA_pos h0 hode (n + 1))) (pow_nonneg (le_of_lt hxpos) _))

lemma cauchy_prod_tsum {f g : ℕ → ℂ} (hf : Summable (fun n => ‖f n‖))
    (hg : Summable (fun n => ‖g n‖)) :
    (∑' n, f n) * (∑' n, g n) = ∑' m : ℕ, ∑ p ∈ HasAntidiagonal.antidiagonal m, f p.1 * g p.2 ∧
    Summable (fun m : ℕ => ‖∑ p ∈ HasAntidiagonal.antidiagonal m, f p.1 * g p.2‖) := by
  let e : (Σ m : ℕ, HasAntidiagonal.antidiagonal m) ≃ ℕ × ℕ :=
    { toFun := fun x => x.2.1
      invFun := fun p => ⟨p.1 + p.2, ⟨p, HasAntidiagonal.mem_antidiagonal.mpr rfl⟩⟩
      left_inv := fun ⟨m, ⟨p, hp⟩⟩ => by
        have hm : p.1 + p.2 = m := HasAntidiagonal.mem_antidiagonal.mp hp
        subst hm; rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  have hprod_norm : Summable (fun p : ℕ × ℕ => ‖f p.1 * g p.2‖) := by
    have h := hf.mul_of_nonneg hg (fun n => norm_nonneg (f n)) (fun n => norm_nonneg (g n))
    simpa only [norm_mul] using h
  have hprod : Summable (fun p : ℕ × ℕ => f p.1 * g p.2) := hprod_norm.of_norm
  have hsig_norm : Summable (fun x : Σ m : ℕ, HasAntidiagonal.antidiagonal m => ‖f x.2.1.1 * g x.2.1.2‖) :=
    (e.summable_iff).mpr hprod_norm
  have hsig : Summable (fun x : Σ m : ℕ, HasAntidiagonal.antidiagonal m => f x.2.1.1 * g x.2.1.2) :=
    hsig_norm.of_norm
  have hsum_norm : Summable (fun m : ℕ => ∑ p ∈ HasAntidiagonal.antidiagonal m, ‖f p.1 * g p.2‖) := by
    have := hsig_norm.sigma
    refine this.congr fun m => ?_
    rw [tsum_fintype]
    exact (Finset.sum_coe_sort (HasAntidiagonal.antidiagonal m) (fun p => ‖f p.1 * g p.2‖))
  have hnorm_le : Summable (fun m : ℕ => ‖∑ p ∈ HasAntidiagonal.antidiagonal m, f p.1 * g p.2‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => norm_sum_le _ _) hsum_norm
  refine ⟨?_, hnorm_le⟩
  rw [tsum_mul_tsum_of_summable_norm hf hg, ← e.tsum_eq]
  have hstep : (∑' c : Σ m : ℕ, HasAntidiagonal.antidiagonal m, f (e c).1 * g (e c).2) =
      ∑' c : Σ m : ℕ, HasAntidiagonal.antidiagonal m, f c.2.1.1 * g c.2.1.2 := rfl
  rw [hstep, hsig.tsum_sigma' (fun _ => Summable.of_finite)]
  congr 1; ext m
  rw [tsum_fintype]
  exact (Finset.sum_coe_sort (HasAntidiagonal.antidiagonal m) (fun p => f p.1 * g p.2))

lemma Acomp_hasDerivAt_of_summable {A : PowerSeries ℚ} (h0 : A.coeff 0 = 1)
    (hode : derivPS A = 1 + PowerSeries.X * A ^ 4) {R : ℝ} (hR : 0 < R)
    (hSR : Summable (fun n => cA A n * R ^ n))
    {z : ℂ} (hz : ‖z‖ < R) :
    HasDerivAt (Acomp A) (1 + z * (Acomp A z) ^ 4) z := by
  let ρ : ℝ := (‖z‖ + R) / 2
  have hρ_gt : ‖z‖ < ρ := by dsimp [ρ]; linarith
  have hρ_lt : ρ < R := by dsimp [ρ]; linarith
  have hρ0 : 0 ≤ ρ := le_trans (norm_nonneg z) (le_of_lt hρ_gt)
  have ⟨hsρ, hsdρ⟩ := summable_of_lt_summable h0 hode (le_of_lt hR) hρ0 hρ_lt hSR
  have hsz_norm : Summable (fun n => ‖(cA A n : ℂ) * z ^ n‖) := by
    have hEq : (fun n => ‖(cA A n : ℂ) * z ^ n‖) = (fun n => cA A n * ‖z‖ ^ n) := by
      ext n; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt (cA_pos h0 hode n)), norm_pow]
    rw [hEq]
    exact (summable_of_lt_summable h0 hode (le_of_lt hR) (norm_nonneg z) hz hSR).1
  have hsz : Summable (fun n => (cA A n : ℂ) * z ^ n) := hsz_norm.of_norm
  have hsd_norm : Summable (fun n => ‖((n + 1 : ℕ) : ℂ) * (cA A (n + 1) : ℂ) * z ^ n‖) := by
    have hEq : (fun n => ‖((n + 1 : ℕ) : ℂ) * (cA A (n + 1) : ℂ) * z ^ n‖) =
        (fun n => ((n + 1 : ℕ) : ℝ) * cA A (n + 1) * ‖z‖ ^ n) := by
      ext n
      rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt (cA_pos h0 hode (n + 1))), norm_pow]
    rw [hEq]
    exact (summable_of_lt_summable h0 hode (le_of_lt hR) (norm_nonneg z) hz hSR).2
  -- Term-by-term differentiation on ball 0 ρ
  have hderiv_tsum : HasDerivAt (Acomp A)
      (∑' n : ℕ, ((n : ℂ) * (cA A n : ℂ) * z ^ (n - 1))) z := by
    have hu : Summable (fun n : ℕ => (n : ℝ) * cA A n * ρ ^ (n - 1)) := by
      rw [← summable_nat_add_iff 1]
      simpa using hsdρ
    have hstep := hasDerivAt_tsum_of_isPreconnected
      (g := fun (n : ℕ) (w : ℂ) => (cA A n : ℂ) * w ^ n)
      (g' := fun (n : ℕ) (w : ℂ) => (n : ℂ) * (cA A n : ℂ) * w ^ (n - 1))
      (u := fun (n : ℕ) => (n : ℝ) * cA A n * ρ ^ (n - 1))
      (t := Metric.ball (0 : ℂ) ρ) (y₀ := z) (y := z)
      hu Metric.isOpen_ball (convex_ball (0 : ℂ) ρ).isPreconnected
      (fun n w _ => ((hasDerivAt_pow n w).const_mul (cA A n : ℂ)).congr_deriv (by ring))
      (fun n w hw => by
        rw [Metric.mem_ball, dist_zero_right] at hw
        rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real,
          Real.norm_of_nonneg (le_of_lt (cA_pos h0 hode n)), norm_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) (le_of_lt hw) _)
          (mul_nonneg (Nat.cast_nonneg n) (le_of_lt (cA_pos h0 hode n))))
      (by simpa using hρ_gt) hsz (by simpa using hρ_gt)
    exact hstep
  -- Rewrite the tsum derivative as 1 + z * (Acomp A z) ^ 4
  have hval : (∑' n : ℕ, ((n : ℂ) * (cA A n : ℂ) * z ^ (n - 1))) = 1 + z * (Acomp A z) ^ 4 := by
    have hshift : (∑' n : ℕ, ((n : ℂ) * (cA A n : ℂ) * z ^ (n - 1))) =
        ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) * (cA A (n + 1) : ℂ) * z ^ n := by
      have h0_summ : Summable (fun n : ℕ => (n : ℂ) * (cA A n : ℂ) * z ^ (n - 1)) := by
        rw [← summable_nat_add_iff 1]
        simpa using hsd_norm.of_norm
      rw [h0_summ.tsum_eq_zero_add]
      simp
    rw [hshift, hsd_norm.of_norm.tsum_eq_zero_add]
    simp only [Nat.zero_add, Nat.cast_one, pow_zero, mul_one, cA_one hode, Complex.ofReal_one]
    congr 1
    -- Cauchy product for (Acomp A z) ^ 4
    have ⟨hA2_eq, hA2_norm⟩ := cauchy_prod_tsum hsz_norm hsz_norm
    have hA2_simp : ∀ m : ℕ,
        ∑ y ∈ HasAntidiagonal.antidiagonal m, ((cA A y.1 : ℂ) * z ^ y.1) * ((cA A y.2 : ℂ) * z ^ y.2) =
        (∑ y ∈ HasAntidiagonal.antidiagonal m, (cA A y.1 : ℂ) * (cA A y.2 : ℂ)) * z ^ m := by
      intro m
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro y hy
      rw [← HasAntidiagonal.mem_antidiagonal.mp hy, pow_add]; ring
    have ⟨hA4_eq, _⟩ := cauchy_prod_tsum hA2_norm hA2_norm
    have hA4 : (Acomp A z) ^ 4 =
        ∑' m : ℕ, (∑ x ∈ HasAntidiagonal.antidiagonal m,
          (∑ y ∈ HasAntidiagonal.antidiagonal x.1, (cA A y.1 : ℂ) * (cA A y.2 : ℂ)) *
          (∑ y ∈ HasAntidiagonal.antidiagonal x.2, (cA A y.1 : ℂ) * (cA A y.2 : ℂ))) * z ^ m := by
      rw [show (Acomp A z) ^ 4 = ((Acomp A z) * (Acomp A z)) * ((Acomp A z) * (Acomp A z)) by ring,
        Acomp, hA2_eq, hA4_eq]
      congr 1; ext m
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x hx
      rw [hA2_simp x.1, hA2_simp x.2, ← HasAntidiagonal.mem_antidiagonal.mp hx, pow_add]; ring
    rw [hA4, ← tsum_mul_left]
    congr 1; ext m
    have hrec := congrArg ((↑) : ℝ → ℂ) (cA_succ_succ hode m)
    simp only [Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sum] at hrec
    rw [show m + 1 + 1 = m + 2 by omega, hrec, pow_succ']
    ring
  rwa [hval] at hderiv_tsum

lemma Acomp_ofReal (A : PowerSeries ℚ) (x : ℝ) : Acomp A (x : ℂ) = (Areal A x : ℂ) := by
  simp only [Acomp, Areal, Complex.ofReal_tsum, Complex.ofReal_mul, Complex.ofReal_pow]

lemma Areal_hasDerivAt_of_summable {A : PowerSeries ℚ} (h0 : A.coeff 0 = 1)
    (hode : derivPS A = 1 + PowerSeries.X * A ^ 4) {R : ℝ} (hR : 0 < R)
    (hSR : Summable (fun n => cA A n * R ^ n))
    {x : ℝ} (hx : |x| < R) :
    HasDerivAt (Areal A) (1 + x * (Areal A x) ^ 4) x := by
  have hz : ‖(x : ℂ)‖ < R := by simpa [Complex.norm_real] using hx
  have hc := Acomp_hasDerivAt_of_summable h0 hode hR hSR hz
  have hcomp : HasDerivAt (fun t : ℝ => Acomp A (t : ℂ)) (1 + (x : ℂ) * (Acomp A (x : ℂ)) ^ 4) x := by
    simpa using hc.comp_ofReal
  have hre : HasDerivAt (fun t : ℝ => (Acomp A (t : ℂ)).re)
      ((1 + (x : ℂ) * (Acomp A (x : ℂ)) ^ 4).re) x := by
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hcomp
  have heq : (fun t : ℝ => (Acomp A (t : ℂ)).re) = Areal A := by
    ext t; rw [Acomp_ofReal, Complex.ofReal_re]
  rw [heq] at hre
  convert hre using 1
  rw [Acomp_ofReal]
  norm_cast

lemma Areal_zero {A : PowerSeries ℚ} (h0 : A.coeff 0 = 1) : Areal A 0 = 1 := by
  rw [Areal, tsum_eq_single 0]
  · simp [cA_zero h0]
  · intro n hn; simp [zero_pow hn]

lemma Areal_ge_one {A : PowerSeries ℚ} (h0 : A.coeff 0 = 1)
    (hode : derivPS A = 1 + PowerSeries.X * A ^ 4) {x : ℝ} (hx : 0 ≤ x)
    (hs : Summable (fun n => cA A n * x ^ n)) : 1 ≤ Areal A x := by
  rw [Areal]
  have h0_le := hs.le_tsum 0 (fun n _ => mul_nonneg (le_of_lt (cA_pos h0 hode n)) (pow_nonneg hx n))
  simpa [cA_zero h0] using h0_le

lemma radA_mem_le_one {A : PowerSeries ℚ} (h0 : A.coeff 0 = 1)
    (hode : derivPS A = 1 + PowerSeries.X * A ^ 4) {x : ℝ}
    (hx : x ∈ {x : ℝ | 0 ≤ x ∧ Summable (fun n => cA A n * x ^ n)}) : x ≤ 1 := by
  rcases hx with ⟨hx0, hsx⟩
  by_contra hx1
  push Not at hx1
  have hpos : 0 < x := by linarith
  have hderiv_g : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => -(1 / (3 * (Areal A s) ^ 3)) - s ^ 2 / 2) ((Areal A t ^ 4)⁻¹) t := by
    intro t ht
    have ht_lt : |t| < x := by rw [abs_of_nonneg ht.1]; linarith [ht.2]
    have hd := Areal_hasDerivAt_of_summable h0 hode hpos hsx ht_lt
    have hge1 : 1 ≤ Areal A t := Areal_ge_one h0 hode ht.1
      (summable_of_lt_summable h0 hode hx0 ht.1 (by linarith [ht.2]) hsx).1
    have hne : 3 * (Areal A t) ^ 3 ≠ 0 := by positivity
    have hd1 : HasDerivAt (fun s => 3 * (Areal A s) ^ 3)
        (3 * (3 * (Areal A t) ^ 2 * (1 + t * (Areal A t) ^ 4))) t := by
      simpa using (hd.pow 3).const_mul 3
    have hd2 : HasDerivAt (fun s => -(1 / (3 * (Areal A s) ^ 3)) - s ^ 2 / 2)
        (-((0 * (3 * Areal A t ^ 3) - 1 * (3 * (3 * Areal A t ^ 2 * (1 + t * Areal A t ^ 4)))) /
          (3 * Areal A t ^ 3) ^ 2) - 2 * t ^ (2 - 1) / 2) t :=
      (((hasDerivAt_const t (1 : ℝ)).fun_div hd1 hne).fun_neg).fun_sub
        ((hasDerivAt_pow 2 t).div_const 2)
    convert hd2 using 1
    have ha : Areal A t ≠ 0 := by linarith
    field_simp [ha]; ring
  have hmono : MonotoneOn (fun t : ℝ => -(1 / (3 * (Areal A t) ^ 3)) - t ^ 2 / 2) (Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    · exact fun t ht => (hderiv_g t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hderiv_g t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hderiv_g t (interior_subset ht)).deriv]
      positivity
  have hle := hmono ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num : (0 : ℝ) ≤ 1)
  dsimp only at hle
  rw [Areal_zero h0] at hle
  have hge1 : 1 ≤ Areal A 1 := Areal_ge_one h0 hode (by norm_num)
    (summable_of_lt_summable h0 hode hx0 (by norm_num) hx1 hsx).1
  have hpos3 : 0 < 1 / (3 * (Areal A 1) ^ 3) := by positivity
  linarith

lemma radA_bddAbove {A : PowerSeries ℚ} (h0 : A.coeff 0 = 1)
    (hode : derivPS A = 1 + PowerSeries.X * A ^ 4) :
    BddAbove {x : ℝ | 0 ≤ x ∧ Summable (fun n => cA A n * x ^ n)} :=
  ⟨1, fun _ hx => radA_mem_le_one h0 hode hx⟩

lemma radA_pos_and_le_one {A : PowerSeries ℚ} (h0 : A.coeff 0 = 1)
    (hode : derivPS A = 1 + PowerSeries.X * A ^ 4) :
    1 / 8 ≤ radA A ∧ radA A ≤ 1 := by
  have hne : {x : ℝ | 0 ≤ x ∧ Summable (fun n => cA A n * x ^ n)}.Nonempty :=
    ⟨1 / 8, by norm_num, summable_Areal_of_eighth h0 hode⟩
  have hbdd := radA_bddAbove h0 hode
  exact ⟨le_csSup hbdd ⟨by norm_num, summable_Areal_of_eighth h0 hode⟩,
    csSup_le hne (fun _ hx => radA_mem_le_one h0 hode hx)⟩

lemma summable_of_lt_radA {A : PowerSeries ℚ} (h0 : A.coeff 0 = 1)
    (hode : derivPS A = 1 + PowerSeries.X * A ^ 4) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < radA A) :
    Summable (fun n => cA A n * ρ ^ n) ∧
    Summable (fun n => ((n + 1 : ℕ) : ℝ) * cA A (n + 1) * ρ ^ n) := by
  have hne : {x : ℝ | 0 ≤ x ∧ Summable (fun n => cA A n * x ^ n)}.Nonempty :=
    ⟨1 / 8, by norm_num, summable_Areal_of_eighth h0 hode⟩
  rcases exists_lt_of_lt_csSup hne hρ with ⟨R, ⟨hR0, hSR⟩, hρR⟩
  exact summable_of_lt_summable h0 hode hR0 hρ0 hρR hSR

lemma Acomp_hasDerivAt {A : PowerSeries ℚ} (h0 : A.coeff 0 = 1)
    (hode : derivPS A = 1 + PowerSeries.X * A ^ 4) {z : ℂ} (hz : ‖z‖ < radA A) :
    HasDerivAt (Acomp A) (1 + z * (Acomp A z) ^ 4) z := by
  have hne : {x : ℝ | 0 ≤ x ∧ Summable (fun n => cA A n * x ^ n)}.Nonempty :=
    ⟨1 / 8, by norm_num, summable_Areal_of_eighth h0 hode⟩
  rcases exists_lt_of_lt_csSup hne hz with ⟨R, ⟨hR0, hSR⟩, hzR⟩
  exact Acomp_hasDerivAt_of_summable h0 hode (lt_of_le_of_lt (norm_nonneg z) hzR) hSR hzR

lemma Areal_hasDerivAt {A : PowerSeries ℚ} (h0 : A.coeff 0 = 1)
    (hode : derivPS A = 1 + PowerSeries.X * A ^ 4) {x : ℝ} (hx : |x| < radA A) :
    HasDerivAt (Areal A) (1 + x * (Areal A x) ^ 4) x := by
  have hne : {x : ℝ | 0 ≤ x ∧ Summable (fun n => cA A n * x ^ n)}.Nonempty :=
    ⟨1 / 8, by norm_num, summable_Areal_of_eighth h0 hode⟩
  rcases exists_lt_of_lt_csSup hne hx with ⟨R, ⟨hR0, hSR⟩, hxR⟩
  exact Areal_hasDerivAt_of_summable h0 hode (lt_of_le_of_lt (abs_nonneg x) hxR) hSR hxR

lemma Areal_strictMonoOn {A : PowerSeries ℚ} (h0 : A.coeff 0 = 1)
    (hode : derivPS A = 1 + PowerSeries.X * A ^ 4) :
    StrictMonoOn (Areal A) (Ico 0 (radA A)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ico 0 (radA A))
  · intro x hx
    exact (Areal_hasDerivAt h0 hode (by rw [abs_of_nonneg hx.1]; exact hx.2)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ico] at hx
    have hd := Areal_hasDerivAt h0 hode (by rw [abs_of_nonneg (le_of_lt hx.1)]; exact hx.2)
    rw [hd.deriv]
    have hge1 : 1 ≤ Areal A x := Areal_ge_one h0 hode (le_of_lt hx.1)
      (summable_of_lt_radA h0 hode (le_of_lt hx.1) hx.2).1
    have hx0 : 0 ≤ x := le_of_lt hx.1
    have hpos : 0 ≤ x * Areal A x ^ 4 := by positivity
    linarith

lemma Areal_continuousOn {A : PowerSeries ℚ} (h0 : A.coeff 0 = 1)
    (hode : derivPS A = 1 + PowerSeries.X * A ^ 4) :
    ContinuousOn (Areal A) (Ico 0 (radA A)) := fun x hx =>
  (Areal_hasDerivAt h0 hode (by rw [abs_of_nonneg hx.1]; exact hx.2)).continuousAt.continuousWithinAt

lemma tendsto_Areal_atTop {A : PowerSeries ℚ} (h0 : A.coeff 0 = 1)
    (hode : derivPS A = 1 + PowerSeries.X * A ^ 4) :
    Tendsto (Areal A) (𝓝[<] (radA A)) atTop := by
  have ⟨hr_lo, hr_hi⟩ := radA_pos_and_le_one h0 hode
  have hr_pos : 0 < radA A := by linarith
  have hmono := Areal_strictMonoOn h0 hode
  rw [tendsto_atTop]
  intro M
  by_contra hnot
  have hbdd : ∀ x ∈ Ico 0 (radA A), Areal A x ≤ max M 1 := by
    intro x hx
    by_contra hgt
    push Not at hgt
    have hev : ∀ᶠ t in 𝓝[<] (radA A), M ≤ Areal A t := by
      have hopen : Ioo x (radA A) ∈ 𝓝[<] (radA A) := Ioo_mem_nhdsLT hx.2
      filter_upwards [hopen] with t ht
      have hlt := hmono hx ⟨le_trans hx.1 (le_of_lt ht.1), ht.2⟩ ht.1
      have : M ≤ max M 1 := le_max_left M 1
      linarith
    exact hnot hev
  let B : ℝ := max M 1
  have hB1 : 1 ≤ B := le_max_right M 1
  have hSN_r : ∀ N : ℕ, partialA A N (radA A) ≤ B := by
    intro N
    have hlim : Tendsto (partialA A N) (𝓝[<] (radA A)) (𝓝 (partialA A N (radA A))) :=
      (hasDerivAt_partialA A N (radA A)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hle_ev : ∀ᶠ t in 𝓝[<] (radA A), partialA A N t ≤ B := by
      filter_upwards [Ioo_mem_nhdsLT hr_pos] with t ht
      have hs := (summable_of_lt_radA h0 hode (le_of_lt ht.1) ht.2).1
      have hle_tsum : partialA A N t ≤ Areal A t :=
        hs.sum_le_tsum (Finset.range (N + 1)) (fun n _ => mul_nonneg (le_of_lt (cA_pos h0 hode n)) (pow_nonneg (le_of_lt ht.1) n))
      exact le_trans hle_tsum (hbdd t ⟨le_of_lt ht.1, ht.2⟩)
    exact le_of_tendsto hlim hle_ev
  let C : ℝ := 1 + 16 * (1 + (radA A + 1) * (B + 1) ^ 4)
  have hC_pos : 1 ≤ C := by
    have : 0 ≤ (radA A + 1) * (B + 1) ^ 4 := by positivity
    dsimp [C]; linarith
  let δ : ℝ := 1 / (2 * C)
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hδ_le : δ ≤ 1 := by dsimp [δ]; rw [div_le_one (by linarith)]; linarith
  have hSN_ext : ∀ N : ℕ, partialA A N (radA A + δ) ≤ 2 * (B + 1) := by
    intro N
    have hcomp := comparison_le (a := radA A) (b := radA A + δ) (by linarith)
      (f := partialA A N) (g := fun t => (B + 1) / (1 - C * (t - radA A)))
      (f' := fun t => ∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℝ) * cA A (n + 1) * t ^ n)
      (g' := fun t => (B + 1) * C / (1 - C * (t - radA A)) ^ 2)
      (fun t _ => (hasDerivAt_partialA A N t).continuousAt.continuousWithinAt)
      (by
        apply ContinuousOn.div continuousOn_const
          (continuous_const.sub (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
        intro t ht
        have : C * (t - radA A) ≤ C * δ := mul_le_mul_of_nonneg_left (by linarith [ht.2]) (by linarith)
        have hCd : C * δ = 1 / 2 := by dsimp [δ]; field_simp [ne_of_gt (by linarith : 0 < C)]
        change 1 - C * (t - radA A) ≠ 0; linarith)
      (fun t _ => (hasDerivAt_partialA A N t).hasDerivWithinAt)
      (by
        intro t ht
        have hCd : C * δ = 1 / 2 := by dsimp [δ]; field_simp [ne_of_gt (by linarith : 0 < C)]
        have hle_c : C * (t - radA A) ≤ 1 / 2 := by
          have := mul_le_mul_of_nonneg_left (le_of_lt (show t - radA A < δ by linarith [ht.2])) (by linarith : 0 ≤ C)
          linarith
        have hne : 1 - C * (t - radA A) ≠ 0 := by linarith
        have hd1 : HasDerivAt (fun s : ℝ => 1 - C * (s - radA A)) (-C) t := by
          have h := (hasDerivAt_const t (1 : ℝ)).fun_sub
            (((hasDerivAt_id t).fun_sub (hasDerivAt_const t (radA A))).const_mul C)
          simpa using h
        have hd2 := (hasDerivAt_const t (B + 1)).fun_div hd1 hne
        exact (hd2.congr_deriv (by field_simp [hne]; ring)).hasDerivWithinAt)
      (by simp only [sub_self, mul_zero, sub_zero, div_one]; linarith [hSN_r N])
      (by
        intro t ht heq
        have ht0 : 0 ≤ t := by linarith [ht.1]
        have hCd : C * δ = 1 / 2 := by dsimp [δ]; field_simp [ne_of_gt (by linarith : 0 < C)]
        have hden_ge : 1 / 2 ≤ 1 - C * (t - radA A) := by
          have := mul_le_mul_of_nonneg_left (le_of_lt (show t - radA A < δ by linarith [ht.2])) (by linarith : 0 ≤ C)
          linarith
        have hden_le : 1 - C * (t - radA A) ≤ 1 := by
          have := mul_nonneg (by linarith : 0 ≤ C) (sub_nonneg.mpr ht.1)
          linarith
        have hg_le : (B + 1) / (1 - C * (t - radA A)) ≤ 2 * (B + 1) := by
          rw [div_le_iff₀ (by linarith)]; linarith [mul_le_mul_of_nonneg_left hden_ge (by linarith : 0 ≤ 2 * (B + 1))]
        have hle_d := partialA_deriv_le h0 hode N ht0
        rw [heq] at hle_d
        have h4 : ((B + 1) / (1 - C * (t - radA A))) ^ 4 ≤ (2 * (B + 1)) ^ 4 :=
          pow_le_pow_left₀ (by positivity) hg_le 4
        have ht_le : t ≤ radA A + 1 := by linarith [ht.2, hδ_le]
        have hprod_le : t * ((B + 1) / (1 - C * (t - radA A))) ^ 4 ≤ (radA A + 1) * (2 * (B + 1)) ^ 4 :=
          mul_le_mul ht_le h4 (by positivity) (by linarith)
        have hden_sq : (1 - C * (t - radA A)) ^ 2 ≤ 1 := by nlinarith
        have hg'_ge : C ≤ (B + 1) * C / (1 - C * (t - radA A)) ^ 2 := by
          rw [le_div_iff₀ (by positivity)]
          have h1 : C * (1 - C * (t - radA A)) ^ 2 ≤ C := mul_le_of_le_one_right (by linarith) hden_sq
          have h2 : C ≤ (B + 1) * C := le_mul_of_one_le_left (by linarith) (by linarith)
          linarith
        have h24 : (2 * (B + 1)) ^ 4 = 16 * (B + 1) ^ 4 := by ring
        have hC_gt : 1 + (radA A + 1) * (2 * (B + 1)) ^ 4 < C := by
          rw [h24]; dsimp [C]; linarith
        linarith)
      (radA A + δ) ⟨by linarith, le_rfl⟩
    have hCd : C * δ = 1 / 2 := by dsimp [δ]; field_simp [ne_of_gt (by linarith : 0 < C)]
    have hval : (B + 1) / (1 - C * (radA A + δ - radA A)) = 2 * (B + 1) := by
      rw [add_sub_cancel_left, hCd]; ring
    rwa [hval] at hcomp
  have hsumm_ext : Summable (fun n => cA A n * (radA A + δ) ^ n) := by
    refine summable_of_sum_range_le
      (fun n => mul_nonneg (le_of_lt (cA_pos h0 hode n)) (pow_nonneg (by linarith) n))
      (c := 2 * (B + 1)) (fun N => ?_)
    cases N with
    | zero => simp; linarith
    | succ N => exact hSN_ext N
  have hle_sup : radA A + δ ≤ radA A :=
    le_csSup (radA_bddAbove h0 hode) ⟨by linarith, hsumm_ext⟩
  linarith

lemma exists_Areal_eq {A : PowerSeries ℚ} (h0 : A.coeff 0 = 1)
    (hode : derivPS A = 1 + PowerSeries.X * A ^ 4) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    ∃ x ∈ Ico 0 (radA A), Areal A x = (1 - s)⁻¹ := by
  have ⟨hr_lo, _⟩ := radA_pos_and_le_one h0 hode
  have hr_pos : 0 < radA A := by linarith
  have htarget : 1 ≤ (1 - s)⁻¹ := by
    rw [one_le_inv₀ (by linarith)]; linarith
  have hev : ∀ᶠ t in 𝓝[<] (radA A), (1 - s)⁻¹ ≤ Areal A t :=
    (tendsto_Areal_atTop h0 hode).eventually (Ici_mem_atTop ((1 - s)⁻¹))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  rcases hev with ⟨ε, hε, hball⟩
  let b := max (radA A / 2) (radA A - ε / 2)
  have hb_pos : 0 < b := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hb_lt : b < radA A := max_lt (by linarith) (by linarith)
  have hb_dist : dist b (radA A) < ε := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hb_lt)]
    have : radA A - ε / 2 ≤ b := le_max_right _ _
    linarith
  have hAb : (1 - s)⁻¹ ≤ Areal A b := hball hb_dist hb_lt
  have hcont : ContinuousOn (Areal A) (Icc 0 b) :=
    (Areal_continuousOn h0 hode).mono (fun t ht => ⟨ht.1, lt_of_le_of_lt ht.2 hb_lt⟩)
  have hmem : (1 - s)⁻¹ ∈ Icc (Areal A 0) (Areal A b) := by
    rw [Areal_zero h0]; exact ⟨htarget, hAb⟩
  rcases intermediate_value_Icc (le_of_lt hb_pos) hcont hmem with ⟨x, hx, hAx⟩
  exact ⟨x, ⟨hx.1, lt_of_le_of_lt hx.2 hb_lt⟩, hAx⟩

noncomputable def xinv (A : PowerSeries ℚ) (h0 : A.coeff 0 = 1)
    (hode : derivPS A = 1 + PowerSeries.X * A ^ 4) (s : ℝ) : ℝ :=
  if h : 0 ≤ s ∧ s < 1 then (exists_Areal_eq h0 hode h.1 h.2).choose else radA A

lemma xinv_spec {A : PowerSeries ℚ} (h0 : A.coeff 0 = 1)
    (hode : derivPS A = 1 + PowerSeries.X * A ^ 4) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    xinv A h0 hode s ∈ Ico 0 (radA A) ∧ Areal A (xinv A h0 hode s) = (1 - s)⁻¹ := by
  simp only [xinv, dif_pos (And.intro hs0 hs1)]
  exact (exists_Areal_eq h0 hode hs0 hs1).choose_spec

lemma xinv_zero {A : PowerSeries ℚ} (h0 : A.coeff 0 = 1)
    (hode : derivPS A = 1 + PowerSeries.X * A ^ 4) :
    xinv A h0 hode 0 = 0 := by
  have ⟨hx, hAx⟩ := xinv_spec h0 hode le_rfl (by norm_num)
  have ⟨hr_lo, _⟩ := radA_pos_and_le_one h0 hode
  have h0mem : (0 : ℝ) ∈ Ico 0 (radA A) := ⟨le_rfl, by linarith⟩
  have hEq : Areal A (xinv A h0 hode 0) = Areal A 0 := by
    rw [hAx, Areal_zero h0]; norm_num
  exact (Areal_strictMonoOn h0 hode).injOn hx h0mem hEq

lemma xinv_one {A : PowerSeries ℚ} (h0 : A.coeff 0 = 1)
    (hode : derivPS A = 1 + PowerSeries.X * A ^ 4) :
    xinv A h0 hode 1 = radA A := by
  simp [xinv]

lemma xinv_strictMonoOn {A : PowerSeries ℚ} (h0 : A.coeff 0 = 1)
    (hode : derivPS A = 1 + PowerSeries.X * A ^ 4) :
    StrictMonoOn (xinv A h0 hode) (Icc 0 1) := by
  intro s1 hs1 s2 hs2 hlt
  rcases eq_or_lt_of_le hs2.2 with rfl | hs2_lt
  · rw [xinv_one]
    exact (xinv_spec h0 hode hs1.1 hlt).1.2
  · have ⟨hx1, hA1⟩ := xinv_spec h0 hode hs1.1 (lt_trans hlt hs2_lt)
    have ⟨hx2, hA2⟩ := xinv_spec h0 hode hs2.1 hs2_lt
    have hinv_lt : (1 - s1)⁻¹ < (1 - s2)⁻¹ := inv_strictAnti₀ (by linarith) (by linarith)
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with hEq | hgt
    · rw [← hEq] at hA1; linarith
    · have := Areal_strictMonoOn h0 hode hx2 hx1 hgt; linarith

lemma xinv_continuousOn {A : PowerSeries ℚ} (h0 : A.coeff 0 = 1)
    (hode : derivPS A = 1 + PowerSeries.X * A ^ 4) :
    ContinuousOn (xinv A h0 hode) (Icc 0 1) := by
  have ⟨hr_lo, _⟩ := radA_pos_and_le_one h0 hode
  have hr_pos : 0 < radA A := by linarith
  have hmono := xinv_strictMonoOn h0 hode
  intro s hs
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  rcases eq_or_lt_of_le hs.2 with rfl | hs_lt
  · -- Continuity at s = 1 from the left
    let x0 := max 0 (radA A - ε / 2)
    have hx0_ge : 0 ≤ x0 := le_max_left _ _
    have hx0_lt : x0 < radA A := max_lt hr_pos (by linarith)
    have hAx0 : 1 ≤ Areal A x0 :=
      Areal_ge_one h0 hode hx0_ge (summable_of_lt_radA h0 hode hx0_ge hx0_lt).1
    let s0 := 1 - (Areal A x0)⁻¹
    have hs0_ge : 0 ≤ s0 := by
      have : (Areal A x0)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hAx0
      dsimp [s0]; linarith
    have hs0_lt : s0 < 1 := by
      have : 0 < (Areal A x0)⁻¹ := inv_pos.mpr (by linarith)
      dsimp [s0]; linarith
    have hxinv_s0 : xinv A h0 hode s0 = x0 := by
      have ⟨hx, hAx⟩ := xinv_spec h0 hode hs0_ge hs0_lt
      have hEq : Areal A (xinv A h0 hode s0) = Areal A x0 := by
        rw [hAx]; dsimp [s0]; simp
      exact (Areal_strictMonoOn h0 hode).injOn hx ⟨hx0_ge, hx0_lt⟩ hEq
    refine ⟨1 - s0, by linarith, fun t ht htd => ?_⟩
    rw [Real.dist_eq] at htd ⊢
    rw [xinv_one]
    have ht_gt : s0 < t := by
      have := abs_lt.mp htd; linarith [ht.2]
    have hle_r : xinv A h0 hode t ≤ radA A := by
      rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
      · rw [xinv_one]
      · exact le_of_lt (xinv_spec h0 hode ht.1 ht_lt).1.2
    have hgt_x0 : x0 < xinv A h0 hode t := by
      rw [← hxinv_s0]; exact hmono ⟨hs0_ge, le_of_lt hs0_lt⟩ ht ht_gt
    rw [abs_of_nonpos (by linarith)]
    have : radA A - ε / 2 ≤ x0 := le_max_right _ _
    linarith
  · -- Continuity at s ∈ [0, 1)
    have ⟨hx, hAx⟩ := xinv_spec h0 hode hs.1 hs_lt
    have hd_pos : 0 < 1 + xinv A h0 hode s * (Areal A (xinv A h0 hode s)) ^ 4 := by
      have hge1 : 1 ≤ Areal A (xinv A h0 hode s) :=
        Areal_ge_one h0 hode hx.1 (summable_of_lt_radA h0 hode hx.1 hx.2).1
      have hx0 : 0 ≤ xinv A h0 hode s := hx.1
      have : 0 ≤ xinv A h0 hode s * (Areal A (xinv A h0 hode s)) ^ 4 := by positivity
      linarith
    -- Use strict monotonicity + Areal continuity: image of (x-ε', x+ε') contains a neighborhood of (1-s)⁻¹
    let x_hi := min (xinv A h0 hode s + ε / 2) ((xinv A h0 hode s + radA A) / 2)
    have hx_hi_gt : xinv A h0 hode s < x_hi := lt_min (by linarith) (by linarith [hx.2])
    have hx_hi_lt : x_hi < radA A := lt_of_le_of_lt (min_le_right _ _) (by linarith [hx.2])
    have hA_hi : Areal A (xinv A h0 hode s) < Areal A x_hi :=
      Areal_strictMonoOn h0 hode hx ⟨le_trans hx.1 (le_of_lt hx_hi_gt), hx_hi_lt⟩ hx_hi_gt
    let s_hi := 1 - (Areal A x_hi)⁻¹
    have hs_hi_gt : s < s_hi := by
      have h1 : (Areal A x_hi)⁻¹ < (Areal A (xinv A h0 hode s))⁻¹ :=
        inv_strictAnti₀ (by rw [hAx]; positivity) hA_hi
      rw [hAx, inv_inv] at h1
      dsimp [s_hi]; linarith
    have hs_hi_lt : s_hi < 1 := by
      have : 0 < (Areal A x_hi)⁻¹ := inv_pos.mpr (lt_trans (by rw [hAx]; positivity) hA_hi)
      dsimp [s_hi]; linarith
    have hxinv_hi : xinv A h0 hode s_hi = x_hi := by
      have ⟨hxh, hAxh⟩ := xinv_spec h0 hode (le_trans hs.1 (le_of_lt hs_hi_gt)) hs_hi_lt
      have hEq : Areal A (xinv A h0 hode s_hi) = Areal A x_hi := by
        rw [hAxh]; dsimp [s_hi]; simp
      exact (Areal_strictMonoOn h0 hode).injOn hxh ⟨le_trans hx.1 (le_of_lt hx_hi_gt), hx_hi_lt⟩ hEq
    by_cases hs0 : s = 0
    · subst hs0
      refine ⟨s_hi, hs_hi_gt, fun t ht htd => ?_⟩
      rw [Real.dist_eq] at htd ⊢
      have ht_lt : t < s_hi := by have := (abs_lt.mp htd).2; linarith
      have h1 : xinv A h0 hode 0 ≤ xinv A h0 hode t :=
        hmono.monotoneOn ⟨le_rfl, by norm_num⟩ ht ht.1
      have h2 : xinv A h0 hode t < x_hi := by
        rw [← hxinv_hi]; exact hmono ht ⟨le_of_lt hs_hi_gt, le_of_lt hs_hi_lt⟩ ht_lt
      rw [abs_of_nonneg (by linarith)]
      have : x_hi ≤ xinv A h0 hode 0 + ε / 2 := min_le_left _ _
      linarith
    · have hs_pos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
      have hx_pos : 0 < xinv A h0 hode s := by
        rw [← xinv_zero h0 hode]; exact hmono ⟨le_rfl, by norm_num⟩ hs hs_pos
      let x_lo := max (xinv A h0 hode s - ε / 2) (xinv A h0 hode s / 2)
      have hx_lo_pos : 0 < x_lo := lt_of_lt_of_le (by linarith) (le_max_right _ _)
      have hx_lo_lt : x_lo < xinv A h0 hode s := max_lt (by linarith) (by linarith)
      have hA_lo : Areal A x_lo < Areal A (xinv A h0 hode s) :=
        Areal_strictMonoOn h0 hode ⟨le_of_lt hx_lo_pos, lt_trans hx_lo_lt hx.2⟩ hx hx_lo_lt
      have hA_lo_ge1 : 1 ≤ Areal A x_lo :=
        Areal_ge_one h0 hode (le_of_lt hx_lo_pos)
          (summable_of_lt_radA h0 hode (le_of_lt hx_lo_pos) (lt_trans hx_lo_lt hx.2)).1
      let s_lo := 1 - (Areal A x_lo)⁻¹
      have hs_lo_ge : 0 ≤ s_lo := by
        have : (Areal A x_lo)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hA_lo_ge1
        dsimp [s_lo]; linarith
      have hs_lo_lt : s_lo < s := by
        have h1 : (Areal A (xinv A h0 hode s))⁻¹ < (Areal A x_lo)⁻¹ :=
          inv_strictAnti₀ (by linarith) hA_lo
        rw [hAx, inv_inv] at h1
        dsimp [s_lo]; linarith
      have hxinv_lo : xinv A h0 hode s_lo = x_lo := by
        have ⟨hxl, hAxl⟩ := xinv_spec h0 hode hs_lo_ge (lt_trans hs_lo_lt hs_lt)
        have hEq : Areal A (xinv A h0 hode s_lo) = Areal A x_lo := by
          rw [hAxl]; dsimp [s_lo]; simp
        exact (Areal_strictMonoOn h0 hode).injOn hxl ⟨le_of_lt hx_lo_pos, lt_trans hx_lo_lt hx.2⟩ hEq
      refine ⟨min (s_hi - s) (s - s_lo), lt_min (by linarith) (by linarith), fun t ht htd => ?_⟩
      rw [Real.dist_eq] at htd ⊢
      have htd' := abs_lt.mp htd
      have ht_gt : s_lo < t := by have : min (s_hi - s) (s - s_lo) ≤ s - s_lo := min_le_right _ _; linarith
      have ht_lt : t < s_hi := by have : min (s_hi - s) (s - s_lo) ≤ s_hi - s := min_le_left _ _; linarith
      have h1 : x_lo < xinv A h0 hode t := by
        rw [← hxinv_lo]; exact hmono ⟨hs_lo_ge, le_of_lt (lt_trans hs_lo_lt hs_lt)⟩ ht ht_gt
      have h2 : xinv A h0 hode t < x_hi := by
        rw [← hxinv_hi]; exact hmono ht ⟨le_trans hs.1 (le_of_lt hs_hi_gt), le_of_lt hs_hi_lt⟩ ht_lt
      have : xinv A h0 hode s - ε / 2 ≤ x_lo := le_max_left _ _
      have : x_hi ≤ xinv A h0 hode s + ε / 2 := min_le_left _ _
      rw [abs_lt]; constructor <;> linarith

lemma xinv_hasDerivWithinAt {A : PowerSeries ℚ} (h0 : A.coeff 0 = 1)
    (hode : derivPS A = 1 + PowerSeries.X * A ^ 4) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    HasDerivWithinAt (xinv A h0 hode) ((1 - s) ^ 2 / ((1 - s) ^ 4 + xinv A h0 hode s)) (Ici s) s := by
  have ⟨hx, hAx⟩ := xinv_spec h0 hode hs0 hs1
  have hA_d : HasDerivAt (Areal A) (1 + xinv A h0 hode s * (Areal A (xinv A h0 hode s)) ^ 4)
      (xinv A h0 hode s) :=
    Areal_hasDerivAt h0 hode (by rw [abs_of_nonneg hx.1]; exact hx.2)
  have h1s_pos : 0 < 1 - s := by linarith
  have hA_val : 1 + xinv A h0 hode s * (Areal A (xinv A h0 hode s)) ^ 4 =
      ((1 - s) ^ 4 + xinv A h0 hode s) / (1 - s) ^ 4 := by
    rw [hAx]; field_simp [ne_of_gt h1s_pos]
  have hden_pos : 0 < (1 - s) ^ 4 + xinv A h0 hode s := by
    have : 0 ≤ xinv A h0 hode s := hx.1
    positivity
  have hA_d_pos : 0 < 1 + xinv A h0 hode s * (Areal A (xinv A h0 hode s)) ^ 4 := by
    rw [hA_val]; positivity
  -- Direct slope calculation via Areal (xinv t) - Areal (xinv s) = (1-t)⁻¹ - (1-s)⁻¹
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hcont_at : Tendsto (xinv A h0 hode) (𝓝[Ici s \ {s}] s) (𝓝 (xinv A h0 hode s)) := by
    have h1 := xinv_continuousOn h0 hode s ⟨hs0, le_of_lt hs1⟩
    have hsub : 𝓝[Ici s \ {s}] s ≤ 𝓝[Icc 0 1] s := by
      rw [nhdsWithin_le_iff]
      have hmem : Iio (1 : ℝ) ∈ 𝓝 s := Iio_mem_nhds hs1
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hmem] with t ht ht1
      exact ⟨le_trans hs0 ht.1, le_of_lt ht1⟩
    exact h1.tendsto.mono_left hsub
  have hslope_A : Tendsto (fun t => slope (Areal A) (xinv A h0 hode s) (xinv A h0 hode t))
      (𝓝[Ici s \ {s}] s) (𝓝 (1 + xinv A h0 hode s * (Areal A (xinv A h0 hode s)) ^ 4)) := by
    have hA_sl := hasDerivAt_iff_tendsto_slope.mp hA_d
    have hmaps : Tendsto (xinv A h0 hode) (𝓝[Ici s \ {s}] s) (𝓝[≠] (xinv A h0 hode s)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨hcont_at, ?_⟩
      have hmem : Iio (1 : ℝ) ∈ 𝓝 s := Iio_mem_nhds hs1
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hmem] with t ht ht1
      have hgt : s < t := lt_of_le_of_ne ht.1 (Ne.symm ht.2)
      exact ne_of_gt (xinv_strictMonoOn h0 hode ⟨hs0, le_of_lt hs1⟩ ⟨le_trans hs0 ht.1, le_of_lt ht1⟩ hgt)
    exact hA_sl.comp hmaps
  have hinv_d : HasDerivAt (fun t : ℝ => (1 - t)⁻¹) ((1 - s) ^ 2)⁻¹ s := by
    have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) s := by
      simpa using (hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id s)
    exact (h1.inv (ne_of_gt h1s_pos)).congr_deriv (by field_simp [ne_of_gt h1s_pos])
  have hslope_inv : Tendsto (fun t => slope (fun u => (1 - u)⁻¹) s t)
      (𝓝[Ici s \ {s}] s) (𝓝 ((1 - s) ^ 2)⁻¹) := by
    have h1 := hasDerivAt_iff_tendsto_slope.mp hinv_d
    exact h1.mono_left (nhdsWithin_mono s (fun t ht => ht.2))
  have hquot := hslope_inv.div hslope_A (ne_of_gt hA_d_pos)
  have htarget_eq : ((1 - s) ^ 2)⁻¹ / (1 + xinv A h0 hode s * (Areal A (xinv A h0 hode s)) ^ 4) =
      (1 - s) ^ 2 / ((1 - s) ^ 4 + xinv A h0 hode s) := by
    rw [hA_val]; field_simp [ne_of_gt h1s_pos, ne_of_gt hden_pos]
  rw [htarget_eq] at hquot
  refine hquot.congr' ?_
  have hmem : Iio (1 : ℝ) ∈ 𝓝 s := Iio_mem_nhds hs1
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hmem] with t ht ht1
  have ht1' : t < 1 := ht1
  have hgt : s < t := lt_of_le_of_ne ht.1 (Ne.symm ht.2)
  have hxgt : xinv A h0 hode s < xinv A h0 hode t :=
    xinv_strictMonoOn h0 hode ⟨hs0, le_of_lt hs1⟩ ⟨le_trans hs0 ht.1, le_of_lt ht1'⟩ hgt
  have hAt := (xinv_spec h0 hode (le_trans hs0 ht.1) ht1').2
  dsimp only [Pi.div_apply]
  simp only [slope_def_field, hAt, hAx]
  have hts : t - s ≠ 0 := ne_of_gt (sub_pos.mpr hgt)
  have hxs : xinv A h0 hode t - xinv A h0 hode s ≠ 0 := ne_of_gt (sub_pos.mpr hxgt)
  have hnum : (1 - t)⁻¹ - (1 - s)⁻¹ ≠ 0 := by
    have := inv_strictAnti₀ (by linarith : 0 < 1 - t) (by linarith : 1 - t < 1 - s)
    linarith
  field_simp [hts, hxs, hnum]
  exact div_self (by
    have h1t : 0 < 1 - t := by linarith
    intro hzero
    have h1 : (1 - s) / (1 - t) = 1 := by linarith
    rw [div_eq_one_iff_eq (ne_of_gt h1t)] at h1
    linarith)

lemma radA_bounds {A : PowerSeries ℚ} (h0 : A.coeff 0 = 1)
    (hode : derivPS A = 1 + PowerSeries.X * A ^ 4) :
    (0.52731343741213 : ℝ) ≤ radA A ∧ radA A < 0.52731343741214 := by
  have hstep : ∀ idx : ℕ, idx < 10 →
      evalZ (loPolys.getD idx []) 0 / (certScale : ℝ) ≤ xinv A h0 hode ((idx : ℝ) / 10) →
      xinv A h0 hode ((idx : ℝ) / 10) ≤ evalZ (hiPolys.getD idx []) 0 / (certScale : ℝ) →
      evalZ (loPolys.getD idx []) 1 / (certScale : ℝ) ≤ xinv A h0 hode (((idx + 1 : ℕ) : ℝ) / 10) ∧
      xinv A h0 hode (((idx + 1 : ℕ) : ℝ) / 10) ≤ evalZ (hiPolys.getD idx []) 1 / (certScale : ℝ) := by
    intro idx hidx hlo0 hhi0
    have hchk : checkOneSub idx = true :=
      List.all_eq_true.mp checkOneSub_ok idx (List.mem_range.mpr hidx)
    simp only [checkOneSub, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true, beq_iff_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨hplo_ne, hphi_ne⟩, hrlo_ne⟩, hrhi_ne⟩, hplo_nn⟩, hphi_nn⟩, hrlo_pos⟩, hrhi_pos⟩, hplo_pos_nz⟩
    set plo := loPolys.getD idx []
    set phi := hiPolys.getD idx []
    have hSpos : (0 : ℝ) < (certScale : ℝ) := by norm_num [certScale]
    have hres_eval : ∀ (p : List ℤ) (u : ℝ),
        evalZ (residualZ idx p) u =
          ((certScale : ℝ) * (10 - (idx : ℝ) - u) ^ 4 + 10000 * evalZ p u) * evalZ (polyDerivZ p) u -
          10 * (certScale : ℝ) ^ 2 * (10 - (idx : ℝ) - u) ^ 2 := by
      intro p u
      simp only [residualZ, evalZ_add, evalZ_mul, evalZ_scale, evalZ]
      push_cast; ring
    have hden_pos : ∀ (p : List ℤ) (u : ℝ), u ∈ Ico (0 : ℝ) 1 → 0 ≤ evalZ p u →
        0 < (1 - ((idx : ℝ) + u) / 10) ^ 4 + evalZ p u / (certScale : ℝ) := by
      intro p u hu hp
      have h1u : 0 < 1 - ((idx : ℝ) + u) / 10 := by
        have : (idx : ℝ) ≤ 9 := by exact_mod_cast (show idx ≤ 9 by omega)
        linarith [hu.2]
      have : 0 ≤ evalZ p u / (certScale : ℝ) := div_nonneg hp (le_of_lt hSpos)
      positivity
    have hxs_cont : ContinuousOn (fun u => xinv A h0 hode (((idx : ℝ) + u) / 10)) (Icc 0 1) := by
      refine (xinv_continuousOn h0 hode).comp
        ((continuous_const.add continuous_id).div_const 10).continuousOn ?_
      intro u hu
      have hidx9 : (idx : ℝ) ≤ 9 := by exact_mod_cast (show idx ≤ 9 by omega)
      have hidx0 : (0 : ℝ) ≤ (idx : ℝ) := Nat.cast_nonneg idx
      exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hxs_deriv : ∀ u ∈ Ico (0 : ℝ) 1,
        HasDerivWithinAt (fun t => xinv A h0 hode (((idx : ℝ) + t) / 10))
          ((1 - ((idx : ℝ) + u) / 10) ^ 2 /
            ((1 - ((idx : ℝ) + u) / 10) ^ 4 + xinv A h0 hode (((idx : ℝ) + u) / 10)) / 10) (Ici u) u := by
      intro u hu
      have hidx9 : (idx : ℝ) ≤ 9 := by exact_mod_cast (show idx ≤ 9 by omega)
      have hidx0 : (0 : ℝ) ≤ (idx : ℝ) := Nat.cast_nonneg idx
      have hs0 : 0 ≤ ((idx : ℝ) + u) / 10 := by linarith [hu.1]
      have hs1 : ((idx : ℝ) + u) / 10 < 1 := by linarith [hu.2]
      have hd1 : HasDerivWithinAt (fun t : ℝ => ((idx : ℝ) + t) / 10) (1 / 10) (Ici u) u := by
        have h := ((hasDerivAt_const u (idx : ℝ)).fun_add (hasDerivAt_id u)).div_const 10
        simpa using h.hasDerivWithinAt
      have hd2 := xinv_hasDerivWithinAt h0 hode hs0 hs1
      have hmaps : MapsTo (fun t : ℝ => ((idx : ℝ) + t) / 10) (Ici u) (Ici (((idx : ℝ) + u) / 10)) := by
        intro t ht; simp only [Set.mem_Ici] at ht ⊢; linarith
      have hc := hd2.comp u hd1 hmaps
      exact hc.congr_deriv (by ring)
    have hlo_bound : evalZ plo 1 / (certScale : ℝ) ≤ xinv A h0 hode (((idx + 1 : ℕ) : ℝ) / 10) := by
      have hcomp := comparison_le (a := (0 : ℝ)) (b := 1) (by norm_num)
        (f := fun u => evalZ plo u / (certScale : ℝ))
        (g := fun u => xinv A h0 hode (((idx : ℝ) + u) / 10))
        (f' := fun u => evalZ (polyDerivZ plo) u / (certScale : ℝ))
        (g' := fun u => (1 - ((idx : ℝ) + u) / 10) ^ 2 /
          ((1 - ((idx : ℝ) + u) / 10) ^ 4 + xinv A h0 hode (((idx : ℝ) + u) / 10)) / 10)
        (fun u _ => ((hasDerivAt_evalZ plo u).div_const (certScale : ℝ)).continuousAt.continuousWithinAt)
        hxs_cont
        (fun u _ => ((hasDerivAt_evalZ plo u).div_const (certScale : ℝ)).hasDerivWithinAt)
        hxs_deriv
        (by simpa using hlo0)
        (by
          intro u hu heq
          have hp_nn : 0 ≤ evalZ plo u :=
            evalZ_nonneg_of_bernstein plo hplo_ne hplo_nn hu.1 (le_of_lt hu.2)
          have hneg_pos : 0 < evalZ (polyNegZ (residualZ idx plo)) u :=
            evalZ_pos_of_bernstein _ hrlo_ne hrlo_pos hu.1 (le_of_lt hu.2)
          rw [evalZ_neg, hres_eval] at hneg_pos
          have hdpos := hden_pos plo u hu hp_nn
          rw [← heq]
          rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 10), lt_div_iff₀ hdpos]
          have halg : (evalZ (polyDerivZ plo) u / (certScale : ℝ) * 10 *
              ((1 - ((idx : ℝ) + u) / 10) ^ 4 + evalZ plo u / (certScale : ℝ)) -
              (1 - ((idx : ℝ) + u) / 10) ^ 2) * (1000 * (certScale : ℝ) ^ 2) =
              ((certScale : ℝ) * (10 - (idx : ℝ) - u) ^ 4 + 10000 * evalZ plo u) *
                evalZ (polyDerivZ plo) u -
              10 * (certScale : ℝ) ^ 2 * (10 - (idx : ℝ) - u) ^ 2 := by
            field_simp [ne_of_gt hSpos]; ring
          have hfac : (0 : ℝ) < 1000 * (certScale : ℝ) ^ 2 := by positivity
          nlinarith)
        1 ⟨by norm_num, le_rfl⟩
      convert hcomp using 2; push_cast; ring
    have hhi_bound : xinv A h0 hode (((idx + 1 : ℕ) : ℝ) / 10) ≤ evalZ phi 1 / (certScale : ℝ) := by
      have hcomp := comparison_le (a := (0 : ℝ)) (b := 1) (by norm_num)
        (f := fun u => xinv A h0 hode (((idx : ℝ) + u) / 10))
        (g := fun u => evalZ phi u / (certScale : ℝ))
        (f' := fun u => (1 - ((idx : ℝ) + u) / 10) ^ 2 /
          ((1 - ((idx : ℝ) + u) / 10) ^ 4 + xinv A h0 hode (((idx : ℝ) + u) / 10)) / 10)
        (g' := fun u => evalZ (polyDerivZ phi) u / (certScale : ℝ))
        hxs_cont
        (fun u _ => ((hasDerivAt_evalZ phi u).div_const (certScale : ℝ)).continuousAt.continuousWithinAt)
        hxs_deriv
        (fun u _ => ((hasDerivAt_evalZ phi u).div_const (certScale : ℝ)).hasDerivWithinAt)
        (by simpa using hhi0)
        (by
          intro u hu heq
          have hp_nn : 0 ≤ evalZ phi u :=
            evalZ_nonneg_of_bernstein phi hphi_ne hphi_nn hu.1 (le_of_lt hu.2)
          have hpos : 0 < evalZ (residualZ idx phi) u :=
            evalZ_pos_of_bernstein _ hrhi_ne hrhi_pos hu.1 (le_of_lt hu.2)
          rw [hres_eval] at hpos
          have hdpos := hden_pos phi u hu hp_nn
          rw [heq]
          rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 10), div_lt_iff₀ hdpos]
          have halg : (evalZ (polyDerivZ phi) u / (certScale : ℝ) * 10 *
              ((1 - ((idx : ℝ) + u) / 10) ^ 4 + evalZ phi u / (certScale : ℝ)) -
              (1 - ((idx : ℝ) + u) / 10) ^ 2) * (1000 * (certScale : ℝ) ^ 2) =
              ((certScale : ℝ) * (10 - (idx : ℝ) - u) ^ 4 + 10000 * evalZ phi u) *
                evalZ (polyDerivZ phi) u -
              10 * (certScale : ℝ) ^ 2 * (10 - (idx : ℝ) - u) ^ 2 := by
            field_simp [ne_of_gt hSpos]; ring
          have hfac : (0 : ℝ) < 1000 * (certScale : ℝ) ^ 2 := by positivity
          nlinarith)
        1 ⟨by norm_num, le_rfl⟩
      convert hcomp using 1; congr 1; push_cast; ring
    exact ⟨hlo_bound, hhi_bound⟩
  have hch := checkChain_ok
  simp only [checkChain, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hch
  rcases hch with ⟨⟨⟨⟨hlo_init, hhi_init⟩, hlink⟩, hlo_end⟩, hhi_end⟩
  have hSpos : (0 : ℝ) < (certScale : ℝ) := by norm_num [certScale]
  have hwalk : ∀ k : ℕ, k ≤ 10 →
      (if k = 0 then (0 : ℝ) else evalZ (loPolys.getD (k - 1) []) 1 / (certScale : ℝ)) ≤
        xinv A h0 hode ((k : ℝ) / 10) ∧
      xinv A h0 hode ((k : ℝ) / 10) ≤
        (if k = 0 then (0 : ℝ) else evalZ (hiPolys.getD (k - 1) []) 1 / (certScale : ℝ)) := by
    intro k hk
    induction k with
    | zero => simp [xinv_zero h0 hode]
    | succ k ih =>
      have hk10 : k < 10 := by omega
      have ⟨ih_lo, ih_hi⟩ := ih (by omega)
      have hstart_lo : evalZ (loPolys.getD k []) 0 / (certScale : ℝ) ≤ xinv A h0 hode ((k : ℝ) / 10) := by
        cases k with
        | zero =>
          rw [evalZ_zero, hlo_init]; simpa using ih_lo
        | succ m =>
          have hlm := List.all_eq_true.mp hlink m (List.mem_range.mpr (by omega))
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hlm
          have hle : evalZ (loPolys.getD (m + 1) []) 0 ≤ evalZ (loPolys.getD m []) 1 := by
            rw [evalZ_zero, evalZ_one]; exact_mod_cast hlm.1
          have hdiv : evalZ (loPolys.getD (m + 1) []) 0 / (certScale : ℝ) ≤
              evalZ (loPolys.getD m []) 1 / (certScale : ℝ) :=
            div_le_div_of_nonneg_right hle (le_of_lt hSpos)
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at ih_lo
          exact le_trans hdiv ih_lo
      have hstart_hi : xinv A h0 hode ((k : ℝ) / 10) ≤ evalZ (hiPolys.getD k []) 0 / (certScale : ℝ) := by
        cases k with
        | zero =>
          rw [evalZ_zero, hhi_init]; simpa using ih_hi
        | succ m =>
          have hlm := List.all_eq_true.mp hlink m (List.mem_range.mpr (by omega))
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hlm
          have hle : evalZ (hiPolys.getD m []) 1 ≤ evalZ (hiPolys.getD (m + 1) []) 0 := by
            rw [evalZ_zero, evalZ_one]; exact_mod_cast hlm.2
          have hdiv : evalZ (hiPolys.getD m []) 1 / (certScale : ℝ) ≤
              evalZ (hiPolys.getD (m + 1) []) 0 / (certScale : ℝ) :=
            div_le_div_of_nonneg_right hle (le_of_lt hSpos)
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at ih_hi
          exact le_trans ih_hi hdiv
      have hres := hstep k hk10 hstart_lo hstart_hi
      simpa using hres
  have ⟨h10_lo, h10_hi⟩ := hwalk 10 le_rfl
  simp only [Nat.reduceEqDiff, ↓reduceIte, Nat.cast_ofNat,
    show (10 : ℝ) / 10 = 1 by norm_num, xinv_one h0 hode, evalZ_one] at h10_lo h10_hi
  have hlo_r : (0.52731343741213 : ℝ) ≤ (polyEval1Z (loPolys.getD 9 []) : ℝ) / (certScale : ℝ) := by
    rw [le_div_iff₀ hSpos]
    have : ((527313437412130000 : ℤ) : ℝ) ≤ (polyEval1Z (loPolys.getD 9 []) : ℝ) := by
      exact_mod_cast hlo_end
    norm_num [certScale] at this ⊢
    linarith
  have hhi_r : (polyEval1Z (hiPolys.getD 9 []) : ℝ) / (certScale : ℝ) < 0.52731343741214 := by
    rw [div_lt_iff₀ hSpos]
    have : (polyEval1Z (hiPolys.getD 9 []) : ℝ) < ((527313437412140000 : ℤ) : ℝ) := by
      exact_mod_cast hhi_end
    norm_num [certScale] at this ⊢
    linarith
  exact ⟨le_trans hlo_r h10_lo, lt_of_le_of_lt h10_hi hhi_r⟩

/-!
## Module 2: Region 1 Uniform Bound Away from `z = r`
-/

lemma norm_Acomp_le_Areal {A : PowerSeries ℚ} (h0 : A.coeff 0 = 1)
    (hode : derivPS A = 1 + PowerSeries.X * A ^ 4) {z : ℂ} (hz : ‖z‖ < radA A) :
    ‖Acomp A z‖ ≤ Areal A ‖z‖ := by
  have hs := (summable_of_lt_radA h0 hode (norm_nonneg z) hz).1
  have hsn : Summable (fun n => ‖(cA A n : ℂ) * z ^ n‖) := by
    refine hs.congr fun n => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt (cA_pos h0 hode n)), norm_pow]
  calc ‖Acomp A z‖ ≤ ∑' n, ‖(cA A n : ℂ) * z ^ n‖ := norm_tsum_le_tsum_norm hsn
    _ = Areal A ‖z‖ := by
      congr 1; ext n
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt (cA_pos h0 hode n)), norm_pow]

lemma norm_Acomp_strict_drop {A : PowerSeries ℚ} (h0 : A.coeff 0 = 1)
    (hode : derivPS A = 1 + PowerSeries.X * A ^ 4) {t0 δ : ℝ}
    (ht0_pos : 0 < t0) (ht0_lt : t0 < radA A) (hδ : 0 < δ) (hδπ : δ ≤ Real.pi) :
    ∃ η : ℝ, 0 < η ∧ ∀ θ ∈ Icc (-Real.pi) Real.pi, δ ≤ |θ| →
      ‖Acomp A ((t0 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤ Areal A t0 - η := by
  have hcos_lt : Real.cos δ < 1 := by
    have h1 := Real.strictAntiOn_cos (⟨le_rfl, Real.pi_pos.le⟩ : (0 : ℝ) ∈ Icc 0 Real.pi)
      ⟨le_of_lt hδ, hδπ⟩ hδ
    simpa [Real.cos_zero] using h1
  let η : ℝ := min (t0 / 2) (t0 * (1 - Real.cos δ) / (2 * (1 + t0)))
  have hη_pos : 0 < η := lt_min (by linarith) (div_pos (mul_pos ht0_pos (by linarith)) (by linarith))
  refine ⟨η, hη_pos, fun θ hθ hθδ => ?_⟩
  let z : ℂ := (t0 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hz_norm : ‖z‖ = t0 := by
    dsimp [z]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht0_pos),
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hs := (summable_of_lt_radA h0 hode (le_of_lt ht0_pos) ht0_lt).1
  have hsn : Summable (fun n => ‖(cA A n : ℂ) * z ^ n‖) := by
    refine hs.congr fun n => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt (cA_pos h0 hode n)), norm_pow, hz_norm]
  have hsc : Summable (fun n => (cA A n : ℂ) * z ^ n) := hsn.of_norm
  have hsplit_c : Acomp A z = (1 + z) + ∑' n, (cA A (n + 2) : ℂ) * z ^ (n + 2) := by
    rw [Acomp, hsc.tsum_eq_zero_add]
    have hsc1 : Summable (fun n => (cA A (n + 1) : ℂ) * z ^ (n + 1)) :=
      (summable_nat_add_iff (f := fun n => (cA A n : ℂ) * z ^ n) 1).mpr hsc
    rw [hsc1.tsum_eq_zero_add]
    simp only [cA_zero h0, cA_one hode, Complex.ofReal_one, pow_zero, mul_one, pow_one, one_mul,
      Nat.zero_add]
    rw [← add_assoc]
  have hsplit_r : Areal A t0 = (1 + t0) + ∑' n, cA A (n + 2) * t0 ^ (n + 2) := by
    rw [Areal, hs.tsum_eq_zero_add]
    have hs1 : Summable (fun n => cA A (n + 1) * t0 ^ (n + 1)) :=
      (summable_nat_add_iff (f := fun n => cA A n * t0 ^ n) 1).mpr hs
    rw [hs1.tsum_eq_zero_add]
    simp only [cA_zero h0, cA_one hode, pow_zero, mul_one, pow_one, one_mul, Nat.zero_add]
    rw [← add_assoc]
  have htail_le : ‖∑' n, (cA A (n + 2) : ℂ) * z ^ (n + 2)‖ ≤ ∑' n, cA A (n + 2) * t0 ^ (n + 2) := by
    have hsn2 : Summable (fun n => ‖(cA A (n + 2) : ℂ) * z ^ (n + 2)‖) := (summable_nat_add_iff 2).mpr hsn
    calc ‖∑' n, (cA A (n + 2) : ℂ) * z ^ (n + 2)‖
        ≤ ∑' n, ‖(cA A (n + 2) : ℂ) * z ^ (n + 2)‖ := norm_tsum_le_tsum_norm hsn2
      _ = ∑' n, cA A (n + 2) * t0 ^ (n + 2) := by
        congr 1; ext n
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt (cA_pos h0 hode (n + 2))),
          norm_pow, hz_norm]
  have hcos_θ : Real.cos θ ≤ Real.cos δ := by
    rw [← Real.cos_abs θ]
    have habs_le : |θ| ≤ Real.pi := abs_le.mpr ⟨hθ.1, hθ.2⟩
    exact Real.strictAntiOn_cos.antitoneOn ⟨le_of_lt hδ, hδπ⟩ ⟨le_trans (le_of_lt hδ) hθδ, habs_le⟩ hθδ
  have h1z_sq : ‖1 + z‖ ^ 2 = (1 + t0) ^ 2 - 2 * t0 * (1 - Real.cos θ) := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hre : (1 + z).re = 1 + t0 * Real.cos θ := by
      simp [z, Complex.exp_ofReal_mul_I_re]
    have him : (1 + z).im = t0 * Real.sin θ := by
      simp [z, Complex.exp_ofReal_mul_I_im]
    rw [hre, him]
    have hsc2 := Real.sin_sq_add_cos_sq θ
    nlinarith
  have h1z_le : ‖1 + z‖ ≤ 1 + t0 - η := by
    have hη_le1 : η ≤ t0 / 2 := min_le_left _ _
    have hη_le2 : η ≤ t0 * (1 - Real.cos δ) / (2 * (1 + t0)) := min_le_right _ _
    have hrhs_nn : 0 ≤ 1 + t0 - η := by linarith
    have hsq_le : ‖1 + z‖ ^ 2 ≤ (1 + t0 - η) ^ 2 := by
      rw [h1z_sq]
      have hmul : 2 * (1 + t0) * η ≤ t0 * (1 - Real.cos δ) := by
        have := (le_div_iff₀ (by linarith : 0 < 2 * (1 + t0))).mp hη_le2
        linarith
      nlinarith
    nlinarith [norm_nonneg (1 + z)]
  calc ‖Acomp A z‖ = ‖(1 + z) + ∑' n, (cA A (n + 2) : ℂ) * z ^ (n + 2)‖ := by rw [hsplit_c]
    _ ≤ ‖1 + z‖ + ‖∑' n, (cA A (n + 2) : ℂ) * z ^ (n + 2)‖ := norm_add_le _ _
    _ ≤ (1 + t0 - η) + ∑' n, cA A (n + 2) * t0 ^ (n + 2) := add_le_add h1z_le htail_le
    _ = Areal A t0 - η := by rw [hsplit_r]; ring

lemma region1_bound {A : PowerSeries ℚ} (h0 : A.coeff 0 = 1)
    (hode : derivPS A = 1 + PowerSeries.X * A ^ 4) {δ : ℝ} (hδ : 0 < δ) (hδπ : δ ≤ Real.pi) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ρ ∈ Ico (0 : ℝ) (radA A), ∀ θ ∈ Icc (-Real.pi) Real.pi,
      δ ≤ |θ| → ‖Acomp A ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤ M := by
  have ⟨hr_lo, hr_hi⟩ := radA_pos_and_le_one h0 hode
  set r := radA A
  have hr_pos : 0 < r := by linarith
  let t0 : ℝ := 2 * r / 3
  have ht0_pos : 0 < t0 := by dsimp [t0]; linarith
  have ht0_lt : t0 < r := by dsimp [t0]; linarith
  rcases norm_Acomp_strict_drop h0 hode ht0_pos ht0_lt hδ hδπ with ⟨η, hη_pos, hdrop⟩
  -- Choose τ > 0 small enough that Y(t0) = c * Areal ((t0 - τ) / c^3) > Areal t0 - η
  let gτ : ℝ → ℝ := fun τ =>
    (1 - 2 * τ / (3 * r)) ^ ((1 : ℝ) / 3) * Areal A ((t0 - τ) / (1 - 2 * τ / (3 * r)))
  have hgτ_cont : ContinuousAt gτ 0 := by
    have h1 : ContinuousAt (fun τ : ℝ => 1 - 2 * τ / (3 * r)) 0 :=
      continuousAt_const.sub ((continuousAt_const.mul continuousAt_id).div_const _)
    have h1_val : (1 : ℝ) - 2 * 0 / (3 * r) = 1 := by ring
    have h2 : ContinuousAt (fun τ : ℝ => (1 - 2 * τ / (3 * r)) ^ ((1 : ℝ) / 3)) 0 :=
      h1.rpow_const (Or.inl (by rw [h1_val]; norm_num))
    have h3 : ContinuousAt (fun τ : ℝ => (t0 - τ) / (1 - 2 * τ / (3 * r))) 0 :=
      (continuousAt_const.sub continuousAt_id).div h1 (by rw [h1_val]; norm_num)
    have h3_val : (t0 - 0) / (1 - 2 * 0 / (3 * r)) = t0 := by ring
    have hA_cont : ContinuousAt (Areal A) t0 :=
      (Areal_hasDerivAt h0 hode (by rw [abs_of_nonneg (le_of_lt ht0_pos)]; exact ht0_lt)).continuousAt
    have h4 : ContinuousAt (fun τ => Areal A ((t0 - τ) / (1 - 2 * τ / (3 * r)))) 0 :=
      ContinuousAt.comp (g := Areal A) (f := fun τ : ℝ => (t0 - τ) / (1 - 2 * τ / (3 * r)))
        (by rw [h3_val]; exact hA_cont) h3
    exact h2.mul h4
  have hgτ_zero : gτ 0 = Areal A t0 := by
    simp [gτ]
  have hev := hgτ_cont.eventually (Ioi_mem_nhds (show Areal A t0 - η < gτ 0 by rw [hgτ_zero]; linarith))
  rw [Metric.eventually_nhds_iff] at hev
  rcases hev with ⟨ε, hε, hball⟩
  let τ : ℝ := min (ε / 2) (r / 12)
  have hτ_pos : 0 < τ := lt_min (by linarith) (by linarith)
  have hτ_le1 : τ ≤ ε / 2 := min_le_left _ _
  have hτ_le2 : τ ≤ r / 12 := min_le_right _ _
  have hgτ_gt : Areal A t0 - η < gτ τ := hball (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hτ_pos]; linarith)
  set α : ℝ := 1 - 2 * τ / (3 * r)
  have hα_pos : 0 < α := by
    dsimp [α]
    have : 2 * τ / (3 * r) ≤ 1 / 18 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    linarith
  have hα_lt1 : α < 1 := by
    dsimp [α]
    have : 0 < 2 * τ / (3 * r) := div_pos (by linarith) (by linarith)
    linarith
  set c : ℝ := α ^ ((1 : ℝ) / 3)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hα_pos _
  have hc_lt1 : c < 1 := Real.rpow_lt_one (le_of_lt hα_pos) hα_lt1 (by norm_num)
  have hc3 : c ^ 3 = α := by
    dsimp [c]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hα_pos),
      show ((1 : ℝ) / 3) * ((3 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
  have hα3_le : α ^ 3 ≤ 1 - 3 * τ / (2 * r) := by
    set u : ℝ := τ / r
    have hu_pos : 0 < u := div_pos hτ_pos hr_pos
    have hu_le : u ≤ 1 / 12 := (div_le_iff₀ hr_pos).mpr (by linarith)
    have hαu : α = 1 - 2 / 3 * u := by dsimp [α, u]; ring
    have hrhs : 1 - 3 * τ / (2 * r) = 1 - 3 / 2 * u := by dsimp [u]; ring
    rw [hαu, hrhs]
    have hexp : (1 - 2 / 3 * u) ^ 3 = 1 - 2 * u + 4 / 3 * u ^ 2 - 8 / 27 * u ^ 3 := by ring
    have hu3 : 0 ≤ u ^ 3 := pow_nonneg (le_of_lt hu_pos) 3
    rw [hexp]
    nlinarith [sq_nonneg u]
  have hc9 : c ^ 9 ≤ 1 - 3 * τ / (2 * r) := by
    rw [show c ^ 9 = (c ^ 3) ^ 3 by ring, hc3]
    exact hα3_le
  -- Define supersolution Y(t) = c * Areal A ((t - τ) / α) on [t0, r]
  let Y : ℝ → ℝ := fun t => c * Areal A ((t - τ) / α)
  have hdom : ∀ t ∈ Icc t0 r, 0 < (t - τ) / α ∧ (t - τ) / α < r := by
    intro t ht
    have h1 : 0 < t - τ := by dsimp [t0] at ht; linarith [ht.1]
    have h2 : t - τ < r * α := by
      have : r * α = r - 2 * τ / 3 := by dsimp [α]; field_simp [ne_of_gt hr_pos]
      linarith [ht.2]
    exact ⟨div_pos h1 hα_pos, (div_lt_iff₀ hα_pos).mpr h2⟩
  have hY_deriv : ∀ t ∈ Icc t0 r,
      HasDerivAt Y (c / α + (t - τ) / (α ^ 2 * c ^ 3) * (Y t) ^ 4) t := by
    intro t ht
    have ⟨hd1, hd2⟩ := hdom t ht
    have hA_d := Areal_hasDerivAt h0 hode (by rw [abs_of_nonneg (le_of_lt hd1)]; exact hd2)
    have hlin : HasDerivAt (fun s : ℝ => (s - τ) / α) (1 / α) t := by
      have h := ((hasDerivAt_id t).fun_sub (hasDerivAt_const t τ)).div_const α
      simpa using h
    have hcomp := (hA_d.comp t hlin).const_mul c
    apply hcomp.congr_deriv
    dsimp [Y]
    have hc_ne : c ≠ 0 := ne_of_gt hc_pos
    have hα_ne : α ≠ 0 := ne_of_gt hα_pos
    field_simp [hc_ne, hα_ne]
  have hY_gt_ode : ∀ t ∈ Icc t0 r, 1 + t * (Y t) ^ 4 < c / α + (t - τ) / (α ^ 2 * c ^ 3) * (Y t) ^ 4 := by
    intro t ht
    have h1 : 1 < c / α := by
      rw [one_lt_div hα_pos, ← hc3]
      have hc2 : c ^ 2 < 1 := by nlinarith
      calc c ^ 3 = c * c ^ 2 := by ring
        _ < c * 1 := mul_lt_mul_of_pos_left hc2 hc_pos
        _ = c := by ring
    have h2 : t ≤ (t - τ) / (α ^ 2 * c ^ 3) := by
      rw [le_div_iff₀ (by positivity), hc3]
      have h_eq : t * (α ^ 2 * α) = t * α ^ 3 := by ring
      rw [h_eq]
      have ht_ge : t0 ≤ t := ht.1
      have h1_sub : 1 - 3 * τ / (2 * r) ≤ 1 - τ / t := by
        have ht_pos : 0 < t := lt_of_lt_of_le ht0_pos ht_ge
        have : τ / t ≤ 3 * τ / (2 * r) := by
          rw [div_le_div_iff₀ ht_pos (by linarith)]
          dsimp [t0] at ht_ge; nlinarith
        linarith
      have hle_t : t * α ^ 3 ≤ t * (1 - τ / t) :=
        mul_le_mul_of_nonneg_left (le_trans hα3_le h1_sub) (le_of_lt (lt_of_lt_of_le ht0_pos ht_ge))
      have hmul_eq : t * (1 - τ / t) = t - τ := by
        have ht_ne : t ≠ 0 := ne_of_gt (lt_of_lt_of_le ht0_pos ht_ge)
        field_simp [ht_ne]
      linarith
    have hY4_nn : 0 ≤ (Y t) ^ 4 := by positivity
    have hmul := mul_le_mul_of_nonneg_right h2 hY4_nn
    linarith
  have hY_pos : ∀ t ∈ Icc t0 r, 0 < Y t := by
    intro t ht
    have ⟨hd1, hd2⟩ := hdom t ht
    have hge1 := Areal_ge_one h0 hode (le_of_lt hd1) (summable_of_lt_radA h0 hode (le_of_lt hd1) hd2).1
    dsimp [Y]; nlinarith
  have hA0_ge1 := Areal_ge_one h0 hode (le_of_lt ht0_pos)
    (summable_of_lt_radA h0 hode (le_of_lt ht0_pos) ht0_lt).1
  refine ⟨max (Areal A t0) (Y r), le_trans (by linarith) (le_max_left _ _), ?_⟩
  intro ρ hρ θ hθ hθδ
  by_cases hρ_le : ρ ≤ t0
  · have h1 := norm_Acomp_le_Areal h0 hode (z := (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.1, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hρ.2)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.1, Complex.norm_exp_ofReal_mul_I, mul_one] at h1
    have h2 : Areal A ρ ≤ Areal A t0 :=
      (Areal_strictMonoOn h0 hode).monotoneOn hρ ⟨le_of_lt ht0_pos, ht0_lt⟩ hρ_le
    exact le_trans (le_trans h1 h2) (le_max_left _ _)
  · push Not at hρ_le
    let eθ : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    have heθ_norm : ‖eθ‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
    let f : ℝ → ℂ := fun t => Acomp A ((t : ℂ) * eθ)
    have hf_deriv : ∀ t ∈ Icc t0 ρ, HasDerivAt f (eθ * (1 + (t : ℂ) * eθ * (f t) ^ 4)) t := by
      intro t ht
      have ht_norm : ‖(t : ℂ) * eθ‖ < r := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_trans (le_of_lt ht0_pos) ht.1),
          heθ_norm, mul_one]
        exact lt_of_le_of_lt ht.2 hρ.2
      have hA_d := Acomp_hasDerivAt h0 hode ht_norm
      have hlin : HasDerivAt (fun s : ℝ => (s : ℂ) * eθ) eθ t := by
        have h := (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const eθ
        simpa using h
      have hc := hA_d.comp t hlin
      apply hc.congr_deriv
      dsimp [f]; ring
    -- Compare ‖f t‖^2 vs (Y t)^2 on [t0, ρ]
    let nsq : ℝ → ℝ := fun t => (f t).re ^ 2 + (f t).im ^ 2
    have hnsq_eq : ∀ t, nsq t = ‖f t‖ ^ 2 := by
      intro t; rw [Complex.sq_norm, Complex.normSq_apply]; dsimp [nsq]; ring
    have hnsq_deriv : ∀ t ∈ Icc t0 ρ,
        HasDerivAt nsq (2 * ((f t).re * (eθ * (1 + (t : ℂ) * eθ * (f t) ^ 4)).re +
          (f t).im * (eθ * (1 + (t : ℂ) * eθ * (f t) ^ 4)).im)) t := by
      intro t ht
      have hfd := hf_deriv t ht
      have hre : HasDerivAt (fun s => (f s).re) (eθ * (1 + (t : ℂ) * eθ * (f t) ^ 4)).re t :=
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hfd
      have him : HasDerivAt (fun s => (f s).im) (eθ * (1 + (t : ℂ) * eθ * (f t) ^ 4)).im t :=
        Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hfd
      have hre2 : HasDerivAt (fun s => (f s).re ^ 2)
          (2 * (f t).re * (eθ * (1 + (t : ℂ) * eθ * (f t) ^ 4)).re) t := by
        have h := hre.fun_mul hre
        have heq : (fun s => (f s).re * (f s).re) = (fun s => (f s).re ^ 2) := by ext s; ring
        rw [heq] at h
        exact h.congr_deriv (by ring)
      have him2 : HasDerivAt (fun s => (f s).im ^ 2)
          (2 * (f t).im * (eθ * (1 + (t : ℂ) * eθ * (f t) ^ 4)).im) t := by
        have h := him.fun_mul him
        have heq : (fun s => (f s).im * (f s).im) = (fun s => (f s).im ^ 2) := by ext s; ring
        rw [heq] at h
        exact h.congr_deriv (by ring)
      exact (hre2.fun_add him2).congr_deriv (by ring)
    have hYsq_deriv : ∀ t ∈ Icc t0 ρ,
        HasDerivAt (fun s => (Y s) ^ 2)
          (2 * Y t * (c / α + (t - τ) / (α ^ 2 * c ^ 3) * (Y t) ^ 4)) t := by
      intro t ht
      have hd := hY_deriv t ⟨ht.1, le_trans ht.2 (le_of_lt hρ.2)⟩
      have h := hd.fun_mul hd
      have heq : (fun s => Y s * Y s) = (fun s => (Y s) ^ 2) := by ext s; ring
      rw [heq] at h
      exact h.congr_deriv (by ring)
    have hcomp := comparison_le (a := t0) (b := ρ) (le_of_lt hρ_le)
      (f := nsq) (g := fun s => (Y s) ^ 2)
      (f' := fun t => 2 * ((f t).re * (eθ * (1 + (t : ℂ) * eθ * (f t) ^ 4)).re +
        (f t).im * (eθ * (1 + (t : ℂ) * eθ * (f t) ^ 4)).im))
      (g' := fun t => 2 * Y t * (c / α + (t - τ) / (α ^ 2 * c ^ 3) * (Y t) ^ 4))
      (fun t ht => (hnsq_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hYsq_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hnsq_deriv t ⟨ht.1, le_of_lt ht.2⟩).hasDerivWithinAt)
      (fun t ht => (hYsq_deriv t ⟨ht.1, le_of_lt ht.2⟩).hasDerivWithinAt)
      (by
        rw [hnsq_eq]
        have h1 : ‖f t0‖ ≤ Areal A t0 - η := hdrop θ hθ hθδ
        have h2 : Areal A t0 - η < Y t0 := hgτ_gt
        have h3 : ‖f t0‖ ≤ Y t0 := le_of_lt (lt_of_le_of_lt h1 h2)
        exact pow_le_pow_left₀ (norm_nonneg _) h3 2)
      (by
        intro t ht heq
        have ht_r : t ∈ Icc t0 r := ⟨ht.1, le_of_lt (lt_trans ht.2 hρ.2)⟩
        have hYt_pos := hY_pos t ht_r
        rw [hnsq_eq] at heq
        have hft_eq : ‖f t‖ = Y t := by
          have := congr_arg Real.sqrt heq
          rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (le_of_lt hYt_pos)] at this
        set w : ℂ := eθ * (1 + (t : ℂ) * eθ * (f t) ^ 4)
        have hcs : (f t).re * w.re + (f t).im * w.im ≤ ‖f t‖ * ‖w‖ := by
          have h1 : ((f t).re * w.re + (f t).im * w.im) ^ 2 ≤
              ((f t).re ^ 2 + (f t).im ^ 2) * (w.re ^ 2 + w.im ^ 2) := by
            have hsq : 0 ≤ ((f t).re * w.im - (f t).im * w.re) ^ 2 := sq_nonneg _
            have hid : ((f t).re ^ 2 + (f t).im ^ 2) * (w.re ^ 2 + w.im ^ 2) -
                ((f t).re * w.re + (f t).im * w.im) ^ 2 =
                ((f t).re * w.im - (f t).im * w.re) ^ 2 := by ring
            linarith
          have h2 : (f t).re ^ 2 + (f t).im ^ 2 = ‖f t‖ ^ 2 := by
            rw [Complex.sq_norm, Complex.normSq_apply]; ring
          have h3 : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
            rw [Complex.sq_norm, Complex.normSq_apply]; ring
          rw [h2, h3, ← mul_pow] at h1
          by_contra hgt
          push Not at hgt
          have hprod : 0 ≤ ‖f t‖ * ‖w‖ := mul_nonneg (norm_nonneg (f t)) (norm_nonneg w)
          have hsq_lt : (‖f t‖ * ‖w‖) ^ 2 < ((f t).re * w.re + (f t).im * w.im) ^ 2 :=
            sq_lt_sq' (by linarith) hgt
          linarith
        have hw_le : ‖w‖ ≤ 1 + t * (Y t) ^ 4 := by
          dsimp [w]
          rw [norm_mul, heθ_norm, one_mul]
          calc ‖(1 : ℂ) + (t : ℂ) * eθ * (f t) ^ 4‖
              ≤ ‖(1 : ℂ)‖ + ‖(t : ℂ) * eθ * (f t) ^ 4‖ := norm_add_le _ _
            _ = 1 + t * (Y t) ^ 4 := by
              rw [norm_one, norm_mul, norm_mul, Complex.norm_real,
                Real.norm_of_nonneg (le_trans (le_of_lt ht0_pos) ht.1), heθ_norm, mul_one,
                norm_pow, hft_eq]
        have hgt := hY_gt_ode t ht_r
        rw [hft_eq] at hcs
        have hlt_mul : Y t * ‖w‖ < Y t * (c / α + (t - τ) / (α ^ 2 * c ^ 3) * (Y t) ^ 4) :=
          mul_lt_mul_of_pos_left (lt_of_le_of_lt hw_le hgt) hYt_pos
        linarith)
      ρ ⟨le_of_lt hρ_le, le_rfl⟩
    rw [hnsq_eq] at hcomp
    have hYρ_le : Y ρ ≤ Y r := by
      dsimp [Y]
      have ⟨hd1, hd2⟩ := hdom ρ ⟨le_of_lt hρ_le, le_of_lt hρ.2⟩
      have ⟨hd3, hd4⟩ := hdom r ⟨le_of_lt ht0_lt, le_rfl⟩
      exact mul_le_mul_of_nonneg_left
        ((Areal_strictMonoOn h0 hode).monotoneOn ⟨le_of_lt hd1, hd2⟩ ⟨le_of_lt hd3, hd4⟩
          (div_le_div_of_nonneg_right (by linarith [hρ.2]) (le_of_lt hα_pos)))
        (le_of_lt hc_pos)
    have hfρ_le : ‖f ρ‖ ≤ Y ρ := by
      have hYρ_pos := hY_pos ρ ⟨le_of_lt hρ_le, le_of_lt hρ.2⟩
      have := Real.sqrt_le_sqrt hcomp
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (le_of_lt hYρ_pos)] at this
    exact le_trans (le_trans hfρ_le hYρ_le) (le_max_right _ _)

/-!
## Module 3: Real Tail Expansion & Complex Vertical-Segment Bootstrap near `z = r`
-/

lemma real_u_asymp {A : PowerSeries ℚ} (h0 : A.coeff 0 = 1)
    (hode : derivPS A = 1 + PowerSeries.X * A ^ 4) {x : ℝ}
    (hx_lo : radA A / 2 ≤ x) (hx_hi : x < radA A) :
    0 ≤ (Areal A x)⁻¹ ^ 3 - (3 / 2) * ((radA A) ^ 2 - x ^ 2) ∧
    (Areal A x)⁻¹ ^ 3 - (3 / 2) * ((radA A) ^ 2 - x ^ 2) ≤ 18 * (radA A - x) ^ 2 := by
  have ⟨hr_lo, hr_hi⟩ := radA_pos_and_le_one h0 hode
  set r := radA A
  have hr_pos : 0 < r := by linarith
  let u : ℝ → ℝ := fun t => (Areal A t)⁻¹ ^ 3
  have hu_tendsto : Tendsto u (𝓝[<] r) (𝓝 0) := by
    have h1 := tendsto_inv_atTop_zero.comp (tendsto_Areal_atTop h0 hode)
    have h2 := h1.pow 3
    simpa [u] using h2
  have hu_deriv : ∀ t ∈ Ico (r / 2) r, HasDerivAt u (-3 * t - 3 * (Areal A t)⁻¹ ^ 4) t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le (by linarith) ht.1
    have hA_d := Areal_hasDerivAt h0 hode (by rw [abs_of_nonneg (le_of_lt ht_pos)]; exact ht.2)
    have hA_ge1 := Areal_ge_one h0 hode (le_of_lt ht_pos) (summable_of_lt_radA h0 hode (le_of_lt ht_pos) ht.2).1
    have hA_ne : Areal A t ≠ 0 := by linarith
    have hd := (hA_d.inv hA_ne).pow 3
    apply hd.congr_deriv
    simp only [Pi.inv_apply, Nat.cast_ofNat, Nat.reduceSub, inv_pow]
    field_simp [hA_ne]; ring
  -- Step 1: Upper bound u t ≤ 6 * (r - t) on [r / 2, r) via monotonicity of u t + 6 * t
  have hu_le_6 : ∀ t ∈ Ico (r / 2) r, u t ≤ 6 * (r - t) := by
    intro t ht
    have hmono : MonotoneOn (fun s => u s + 6 * s) (Ico (r / 2) r) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ico (r / 2) r)
      · exact fun s hs => ((hu_deriv s hs).fun_add ((hasDerivAt_id s).const_mul 6)).continuousAt.continuousWithinAt
      · exact fun s hs => ((hu_deriv s (interior_subset hs)).fun_add
          ((hasDerivAt_id s).const_mul 6)).differentiableAt.differentiableWithinAt
      · intro s hs
        have hs' := interior_subset hs
        have hd : HasDerivAt (fun i => u i + 6 * i) (-3 * s - 3 * (Areal A s)⁻¹ ^ 4 + 6 * 1) s := by
          simpa only [id_eq] using (hu_deriv s hs').fun_add ((hasDerivAt_id s).const_mul 6)
        rw [hd.deriv]
        have hs_pos : 0 < s := lt_of_lt_of_le (by linarith) hs'.1
        have hA_ge1 := Areal_ge_one h0 hode (le_of_lt hs_pos)
          (summable_of_lt_radA h0 hode (le_of_lt hs_pos) hs'.2).1
        have hinv_le1 : (Areal A s)⁻¹ ^ 4 ≤ 1 := by
          have : (Areal A s)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hA_ge1
          have : 0 ≤ (Areal A s)⁻¹ := by positivity
          exact pow_le_one₀ this (by linarith)
        linarith [hs'.2]
    have hlim : Tendsto (fun s => u s + 6 * s) (𝓝[<] r) (𝓝 (0 + 6 * r)) :=
      hu_tendsto.add (tendsto_const_nhds.mul (tendsto_id.mono_left nhdsWithin_le_nhds))
    have hev : ∀ᶠ s in 𝓝[<] r, u t + 6 * t ≤ u s + 6 * s := by
      filter_upwards [Ioo_mem_nhdsLT ht.2] with s hs
      exact hmono ht ⟨le_trans ht.1 (le_of_lt hs.1), hs.2⟩ (le_of_lt hs.1)
    have hle := ge_of_tendsto hlim hev
    linarith
  -- Step 2: (Areal A s)⁻¹ ^ 4 ≤ 12 * (r - s) on [r / 2, r)
  have hinv4_le : ∀ s ∈ Ico (r / 2) r, (Areal A s)⁻¹ ^ 4 ≤ 12 * (r - s) := by
    intro s hs
    have h1 := hu_le_6 s hs
    have hs_pos : 0 < s := lt_of_lt_of_le (by linarith) hs.1
    have hA_ge1 := Areal_ge_one h0 hode (le_of_lt hs_pos)
      (summable_of_lt_radA h0 hode (le_of_lt hs_pos) hs.2).1
    have hd_pos : 0 ≤ r - s := by linarith [hs.2]
    have hd_le1 : r - s ≤ 1 := by linarith [hs.1]
    have hpow3 : ((Areal A s)⁻¹ ^ 4) ^ 3 ≤ (12 * (r - s)) ^ 3 := by
      have hl : ((Areal A s)⁻¹ ^ 4) ^ 3 = (u s) ^ 4 := by dsimp [u]; ring
      rw [hl]
      have h4 : (u s) ^ 4 ≤ (6 * (r - s)) ^ 4 :=
        pow_le_pow_left₀ (by dsimp [u]; positivity) h1 4
      have h64 : (6 * (r - s)) ^ 4 ≤ (12 * (r - s)) ^ 3 := by
        have h_eq1 : (6 * (r - s)) ^ 4 = 1296 * (r - s) ^ 3 * (r - s) := by ring
        have h_eq2 : (12 * (r - s)) ^ 3 = 1728 * (r - s) ^ 3 := by ring
        rw [h_eq1, h_eq2]
        have h3_nn : 0 ≤ (r - s) ^ 3 := pow_nonneg hd_pos 3
        nlinarith
      exact le_trans h4 h64
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 3 ≠ 0)).mp hpow3
  -- Step 3: Compare u s + (3/2) * s^2 (antitone) and u s + (3/2) * s^2 + 18 * (r - s)^2 (monotone)
  constructor
  · have hanti : AntitoneOn (fun s => u s + 3 / 2 * s ^ 2) (Ico (r / 2) r) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ico (r / 2) r)
      · exact fun s hs => ((hu_deriv s hs).fun_add ((hasDerivAt_pow 2 s).const_mul (3 / 2))).continuousAt.continuousWithinAt
      · exact fun s hs => ((hu_deriv s (interior_subset hs)).fun_add
          ((hasDerivAt_pow 2 s).const_mul (3 / 2))).differentiableAt.differentiableWithinAt
      · intro s hs
        have hs' := interior_subset hs
        have hd := (hu_deriv s hs').fun_add ((hasDerivAt_pow 2 s).const_mul (3 / 2))
        rw [hd.deriv]
        have hs_pos : 0 < s := lt_of_lt_of_le (by linarith) hs'.1
        have hA_ge1 := Areal_ge_one h0 hode (le_of_lt hs_pos)
          (summable_of_lt_radA h0 hode (le_of_lt hs_pos) hs'.2).1
        have hinv4_nn : 0 ≤ (Areal A s)⁻¹ ^ 4 := by positivity
        nlinarith
    have hlim : Tendsto (fun s => u s + 3 / 2 * s ^ 2) (𝓝[<] r) (𝓝 (0 + 3 / 2 * r ^ 2)) :=
      hu_tendsto.add (tendsto_const_nhds.mul ((tendsto_id.mono_left nhdsWithin_le_nhds).pow 2))
    have hev : ∀ᶠ s in 𝓝[<] r, u s + 3 / 2 * s ^ 2 ≤ u x + 3 / 2 * x ^ 2 := by
      filter_upwards [Ioo_mem_nhdsLT hx_hi] with s hs
      exact hanti ⟨hx_lo, hx_hi⟩ ⟨le_trans hx_lo (le_of_lt hs.1), hs.2⟩ (le_of_lt hs.1)
    have hle := le_of_tendsto hlim hev
    linarith
  · have hmono : MonotoneOn (fun s => u s + 3 / 2 * s ^ 2 - 18 * (r - s) ^ 2) (Ico (r / 2) r) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ico (r / 2) r)
      · intro s hs
        have hd1 := (hu_deriv s hs).fun_add ((hasDerivAt_pow 2 s).const_mul (3 / 2))
        have hd2 := (((hasDerivAt_const s r).fun_sub (hasDerivAt_id s)).pow 2).const_mul 18
        exact (hd1.fun_sub hd2).continuousAt.continuousWithinAt
      · intro s hs
        have hs' := interior_subset hs
        have hd1 := (hu_deriv s hs').fun_add ((hasDerivAt_pow 2 s).const_mul (3 / 2))
        have hd2 := (((hasDerivAt_const s r).fun_sub (hasDerivAt_id s)).pow 2).const_mul 18
        exact (hd1.fun_sub hd2).differentiableAt.differentiableWithinAt
      · intro s hs
        have hs' := interior_subset hs
        have hd1 := (hu_deriv s hs').fun_add ((hasDerivAt_pow 2 s).const_mul (3 / 2))
        have hd2 : HasDerivAt (fun y => 18 * (r - y) ^ 2)
            (18 * ((2 : ℕ) * (r - s) ^ (2 - 1) * (0 - 1))) s := by
          simpa only [Pi.pow_apply, id_eq] using
            (((hasDerivAt_const s r).fun_sub (hasDerivAt_id s)).pow 2).const_mul 18
        rw [(hd1.fun_sub hd2).deriv]
        have h4 := hinv4_le s hs'
        simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
        linarith
    have hlim : Tendsto (fun s => u s + 3 / 2 * s ^ 2 - 18 * (r - s) ^ 2) (𝓝[<] r)
        (𝓝 (0 + 3 / 2 * r ^ 2 - 18 * (r - r) ^ 2)) :=
      (hu_tendsto.add (tendsto_const_nhds.mul ((tendsto_id.mono_left nhdsWithin_le_nhds).pow 2))).sub
        (tendsto_const_nhds.mul ((tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds)).pow 2))
    have hev : ∀ᶠ s in 𝓝[<] r, u x + 3 / 2 * x ^ 2 - 18 * (r - x) ^ 2 ≤
        u s + 3 / 2 * s ^ 2 - 18 * (r - s) ^ 2 := by
      filter_upwards [Ioo_mem_nhdsLT hx_hi] with s hs
      exact hmono ⟨hx_lo, hx_hi⟩ ⟨le_trans hx_lo (le_of_lt hs.1), hs.2⟩ (le_of_lt hs.1)
    have hge := ge_of_tendsto hlim hev
    linarith

lemma vertical_bootstrap {A : PowerSeries ℚ} (h0 : A.coeff 0 = 1)
    (hode : derivPS A = 1 + PowerSeries.X * A ^ 4) {z : ℂ}
    (hz_disk : ‖z‖ < radA A) (hz_near : ‖(radA A : ℂ) - z‖ < radA A / 100) :
    Acomp A z ≠ 0 ∧
    ‖(Acomp A z)⁻¹ ^ 3 - 3 * (radA A : ℂ) * ((radA A : ℂ) - z)‖ ≤ 50 * ‖(radA A : ℂ) - z‖ ^ 2 := by
  have ⟨hr_lo, hr_hi⟩ := radA_pos_and_le_one h0 hode
  set r := radA A
  have hr_pos : 0 < r := by linarith
  let x0 : ℝ := z.re
  let y : ℝ := z.im
  let γ : ℝ → ℂ := fun t => (x0 : ℂ) + ((t * y : ℝ) : ℂ) * Complex.I
  have hre_dist : r - x0 ≤ ‖(r : ℂ) - z‖ := by
    have h1 : ((r : ℂ) - z).re = r - x0 := by simp [x0]
    rw [← h1]
    exact Complex.re_le_norm _
  have hx0_lo : r / 2 ≤ x0 := by linarith
  have hx0_lt : x0 < r := by
    have h1 : x0 ≤ ‖z‖ := Complex.re_le_norm z
    linarith
  have hγ_disk : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t‖ < r := by
    intro t ht
    have hsq : ‖γ t‖ ^ 2 ≤ ‖z‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      have hre : (γ t).re = x0 := by simp [γ]
      have him : (γ t).im = t * y := by simp [γ]
      rw [hre, him]
      have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
      have hy2 : (t * y) ^ 2 ≤ y ^ 2 := by
        rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg y) ht2
      dsimp [x0, y] at hy2 ⊢; nlinarith
    nlinarith [norm_nonneg (γ t), norm_nonneg z]
  have hγ_dist_mono : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → ‖(r : ℂ) - γ s‖ ≤ ‖(r : ℂ) - γ t‖ := by
    intro s t hs hst
    have hsq : ‖(r : ℂ) - γ s‖ ^ 2 ≤ ‖(r : ℂ) - γ t‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      have hre_s : ((r : ℂ) - γ s).re = r - x0 := by simp [γ]
      have him_s : ((r : ℂ) - γ s).im = -(s * y) := by simp [γ]
      have hre_t : ((r : ℂ) - γ t).re = r - x0 := by simp [γ]
      have him_t : ((r : ℂ) - γ t).im = -(t * y) := by simp [γ]
      rw [hre_s, him_s, hre_t, him_t]
      have hst2 : s ^ 2 ≤ t ^ 2 := by nlinarith
      nlinarith [sq_nonneg y]
    nlinarith [norm_nonneg ((r : ℂ) - γ s), norm_nonneg ((r : ℂ) - γ t)]
  have hγ_1 : γ 1 = z := by
    apply Complex.ext <;> simp [γ, x0, y]
  have hγ_0 : γ 0 = (x0 : ℂ) := by simp [γ]
  have hγ_dist_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < ‖(r : ℂ) - γ t‖ := by
    intro t ht
    have h1 : 0 < r - x0 := by linarith
    have h2 : r - x0 ≤ ‖(r : ℂ) - γ t‖ := by
      have : ((r : ℂ) - γ t).re = r - x0 := by simp [γ]
      rw [← this]; exact Complex.re_le_norm _
    linarith
  have hγ_ty_le : ∀ t ∈ Icc (0 : ℝ) 1, |t * y| ≤ ‖(r : ℂ) - γ t‖ := by
    intro t _
    have : ((r : ℂ) - γ t).im = -(t * y) := by simp [γ]
    calc |t * y| = |-(t * y)| := (abs_neg _).symm
      _ = |((r : ℂ) - γ t).im| := by rw [this]
      _ ≤ ‖(r : ℂ) - γ t‖ := Complex.abs_im_le_norm _
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ ((y : ℂ) * Complex.I) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    have h2 : HasDerivAt (fun s : ℝ => (s : ℂ) * ((y : ℂ) * Complex.I)) ((y : ℂ) * Complex.I) t := by
      simpa using h1.mul_const ((y : ℂ) * Complex.I)
    have h3 : (fun s : ℝ => (x0 : ℂ) + (s : ℂ) * ((y : ℂ) * Complex.I)) = γ := by
      ext s; dsimp [γ]; push_cast; ring
    rw [← h3]
    exact (hasDerivAt_const t (x0 : ℂ)).fun_add h2 |>.congr_deriv (by ring)
  -- Key integral estimate: if on [0, t], A(γ s) ≠ 0 and ‖u(γ s)‖ ≤ 5 * r * ‖r - γ s‖,
  -- then ‖u(γ t) - 3 r (r - γ t)‖ ≤ 50 * ‖r - γ t‖^2
  have hkey : ∀ t ∈ Icc (0 : ℝ) 1,
      (∀ s ∈ Icc (0 : ℝ) t, Acomp A (γ s) ≠ 0 ∧ ‖(Acomp A (γ s))⁻¹ ^ 3‖ ≤ 5 * r * ‖(r : ℂ) - γ s‖) →
      ‖(Acomp A (γ t))⁻¹ ^ 3 - 3 * (r : ℂ) * ((r : ℂ) - γ t)‖ ≤ 50 * ‖(r : ℂ) - γ t‖ ^ 2 := by
    intro t ht hgood
    let uγ : ℝ → ℂ := fun s => (Acomp A (γ s))⁻¹ ^ 3
    have huγ_deriv : ∀ s ∈ Icc (0 : ℝ) t,
        HasDerivAt uγ ((-3 * γ s - 3 * (Acomp A (γ s))⁻¹ ^ 4) * ((y : ℂ) * Complex.I)) s := by
      intro s hs
      have hs1 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, le_trans hs.2 ht.2⟩
      have hAd := (Acomp_hasDerivAt h0 hode (hγ_disk s hs1)).comp s (hγ_deriv s)
      have hne := (hgood s hs).1
      have hud := (hAd.inv hne).pow 3
      apply hud.congr_deriv
      simp only [Pi.inv_apply, Function.comp_apply, Nat.cast_ofNat, Nat.reduceSub, inv_pow]
      field_simp [hne]; ring
    have hcont_inv4 : ContinuousOn (fun s => (Acomp A (γ s))⁻¹ ^ 4 * ((y : ℂ) * Complex.I)) (Icc 0 t) := by
      intro s hs
      have hs1 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, le_trans hs.2 ht.2⟩
      have hAc := ((Acomp_hasDerivAt h0 hode (hγ_disk s hs1)).comp s (hγ_deriv s)).continuousAt
      exact (((hAc.inv₀ (hgood s hs).1).pow 4).mul continuousAt_const).continuousWithinAt
    have hftc1 : ∫ s in (0 : ℝ)..t,
        ((-3 * γ s - 3 * (Acomp A (γ s))⁻¹ ^ 4) * ((y : ℂ) * Complex.I)) = uγ t - uγ 0 := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      · intro s hs
        rw [uIcc_of_le ht.1] at hs
        exact huγ_deriv s hs
      · apply ContinuousOn.intervalIntegrable
        rw [uIcc_of_le ht.1]
        have hcγ : ContinuousOn (fun s => -3 * γ s * ((y : ℂ) * Complex.I)) (Icc 0 t) :=
          fun s _ => ((continuousAt_const.mul (hγ_deriv s).continuousAt).mul continuousAt_const).continuousWithinAt
        have hc2 : ContinuousOn (fun s => -3 * ((Acomp A (γ s))⁻¹ ^ 4 * ((y : ℂ) * Complex.I))) (Icc 0 t) :=
          continuousOn_const.mul hcont_inv4
        refine (hcγ.add hc2).congr fun s _ => by simp only [Pi.add_apply]; ring
    have hftc2 : ∫ s in (0 : ℝ)..t, (-3 * γ s * ((y : ℂ) * Complex.I)) =
        -(3 / 2 : ℂ) * ((γ t) ^ 2 - (γ 0) ^ 2) := by
      have hd : ∀ s ∈ uIcc (0 : ℝ) t,
          HasDerivAt (fun w => -(3 / 2 : ℂ) * (γ w) ^ 2) (-3 * γ s * ((y : ℂ) * Complex.I)) s := by
        intro s _
        have h := ((hγ_deriv s).pow 2).const_mul (-(3 / 2 : ℂ))
        apply h.congr_deriv; ring
      have hint : IntervalIntegrable (fun s => -3 * γ s * ((y : ℂ) * Complex.I)) MeasureTheory.volume 0 t :=
        ContinuousOn.intervalIntegrable (fun s _ =>
          ((continuousAt_const.mul (hγ_deriv s).continuousAt).mul continuousAt_const).continuousWithinAt)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
      ring
    have hint_inv4 : IntervalIntegrable (fun s => (Acomp A (γ s))⁻¹ ^ 4 * ((y : ℂ) * Complex.I))
        MeasureTheory.volume 0 t := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le ht.1]
      exact hcont_inv4
    have hsplit : uγ t - uγ 0 =
        -(3 / 2 : ℂ) * ((γ t) ^ 2 - (γ 0) ^ 2) -
        3 * ∫ s in (0 : ℝ)..t, (Acomp A (γ s))⁻¹ ^ 4 * ((y : ℂ) * Complex.I) := by
      rw [← hftc1, ← hftc2]
      have h_eq : (fun s => (-3 * γ s - 3 * (Acomp A (γ s))⁻¹ ^ 4) * ((y : ℂ) * Complex.I)) =
          (fun s => (-3 * γ s * ((y : ℂ) * Complex.I)) -
            (3 : ℂ) * ((Acomp A (γ s))⁻¹ ^ 4 * ((y : ℂ) * Complex.I))) := by
        ext s; ring
      have hint1 : IntervalIntegrable (fun s => -3 * γ s * ((y : ℂ) * Complex.I))
          MeasureTheory.volume 0 t :=
        ContinuousOn.intervalIntegrable (fun s _ =>
          ((continuousAt_const.mul (hγ_deriv s).continuousAt).mul continuousAt_const).continuousWithinAt)
      rw [h_eq, intervalIntegral.integral_sub hint1 (hint_inv4.const_mul 3),
        intervalIntegral.integral_const_mul]
    -- Bound the integral of A⁻¹^4
    have hbound_int : ‖∫ s in (0 : ℝ)..t, (Acomp A (γ s))⁻¹ ^ 4 * ((y : ℂ) * Complex.I)‖ ≤
        10 * ‖(r : ℂ) - γ t‖ ^ 2 := by
      have hpt : ∀ s ∈ uIoc (0 : ℝ) t,
          ‖(Acomp A (γ s))⁻¹ ^ 4 * ((y : ℂ) * Complex.I)‖ ≤ 10 * ‖(r : ℂ) - γ t‖ * |y| := by
        intro s hs
        rw [uIoc_of_le ht.1] at hs
        have hs_Icc : s ∈ Icc (0 : ℝ) t := ⟨le_of_lt hs.1, hs.2⟩
        have hu_le : ‖(Acomp A (γ s))⁻¹ ^ 3‖ ≤ 5 * ‖(r : ℂ) - γ t‖ := by
          calc ‖(Acomp A (γ s))⁻¹ ^ 3‖ ≤ 5 * r * ‖(r : ℂ) - γ s‖ := (hgood s hs_Icc).2
            _ ≤ 5 * 1 * ‖(r : ℂ) - γ t‖ := by
              have h1 := hγ_dist_mono hs_Icc.1 hs_Icc.2
              have : 5 * r ≤ 5 * 1 := by linarith
              exact mul_le_mul this h1 (norm_nonneg _) (by positivity)
            _ = 5 * ‖(r : ℂ) - γ t‖ := by ring
        have hdt_le1 : ‖(r : ℂ) - γ t‖ ≤ 1 := by
          have := hγ_dist_mono ht.1 ht.2
          rw [hγ_1] at this; linarith
        have hinv4 : ‖(Acomp A (γ s))⁻¹ ^ 4‖ ≤ 10 * ‖(r : ℂ) - γ t‖ := by
          have hpow3 : ‖(Acomp A (γ s))⁻¹ ^ 4‖ ^ 3 ≤ (10 * ‖(r : ℂ) - γ t‖) ^ 3 := by
            have hl : ‖(Acomp A (γ s))⁻¹ ^ 4‖ ^ 3 = ‖(Acomp A (γ s))⁻¹ ^ 3‖ ^ 4 := by
              simp only [norm_pow]; ring
            rw [hl]
            have h4 := pow_le_pow_left₀ (norm_nonneg _) hu_le 4
            have h54 : (5 * ‖(r : ℂ) - γ t‖) ^ 4 ≤ (10 * ‖(r : ℂ) - γ t‖) ^ 3 := by
              have e1 : (5 * ‖(r : ℂ) - γ t‖) ^ 4 = 625 * ‖(r : ℂ) - γ t‖ ^ 3 * ‖(r : ℂ) - γ t‖ := by ring
              have e2 : (10 * ‖(r : ℂ) - γ t‖) ^ 3 = 1000 * ‖(r : ℂ) - γ t‖ ^ 3 := by ring
              rw [e1, e2]
              have h3nn : 0 ≤ ‖(r : ℂ) - γ t‖ ^ 3 := pow_nonneg (norm_nonneg _) 3
              nlinarith
            exact le_trans h4 h54
          exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num : 3 ≠ 0)).mp hpow3
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right hinv4 (abs_nonneg y)
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const hpt
      rw [abs_of_nonneg (sub_nonneg.mpr ht.1), sub_zero] at hle
      have hty : t * |y| ≤ ‖(r : ℂ) - γ t‖ := by
        have := hγ_ty_le t ht
        rwa [abs_mul, abs_of_nonneg ht.1] at this
      calc ‖∫ s in (0 : ℝ)..t, (Acomp A (γ s))⁻¹ ^ 4 * ((y : ℂ) * Complex.I)‖
          ≤ 10 * ‖(r : ℂ) - γ t‖ * |y| * t := hle
        _ = 10 * ‖(r : ℂ) - γ t‖ * (t * |y|) := by ring
        _ ≤ 10 * ‖(r : ℂ) - γ t‖ * ‖(r : ℂ) - γ t‖ :=
            mul_le_mul_of_nonneg_left hty (by positivity)
        _ = 10 * ‖(r : ℂ) - γ t‖ ^ 2 := by ring
    -- Combine with real error at x0
    have ⟨hre_lo, hre_hi⟩ := real_u_asymp h0 hode hx0_lo hx0_lt
    have hu0_eq : uγ 0 = ((Areal A x0)⁻¹ ^ 3 : ℝ) := by
      dsimp [uγ]; rw [hγ_0, Acomp_ofReal]; push_cast; rfl
    have he0_norm : ‖uγ 0 - (3 / 2 : ℂ) * ((r : ℂ) ^ 2 - (γ 0) ^ 2)‖ ≤ 18 * ‖(r : ℂ) - γ t‖ ^ 2 := by
      rw [hu0_eq, hγ_0]
      have hcast : (((Areal A x0)⁻¹ ^ 3 : ℝ) : ℂ) - (3 / 2 : ℂ) * ((r : ℂ) ^ 2 - (x0 : ℂ) ^ 2) =
          (((Areal A x0)⁻¹ ^ 3 - (3 / 2) * (r ^ 2 - x0 ^ 2) : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, Complex.norm_real, Real.norm_of_nonneg hre_lo]
      have hrx : r - x0 ≤ ‖(r : ℂ) - γ t‖ := by
        have : ((r : ℂ) - γ t).re = r - x0 := by simp [γ]
        rw [← this]; exact Complex.re_le_norm _
      have hsq : (r - x0) ^ 2 ≤ ‖(r : ℂ) - γ t‖ ^ 2 :=
        pow_le_pow_left₀ (by linarith) hrx 2
      linarith
    have hid : uγ t - 3 * (r : ℂ) * ((r : ℂ) - γ t) =
        (uγ 0 - (3 / 2 : ℂ) * ((r : ℂ) ^ 2 - (γ 0) ^ 2)) -
        (3 / 2 : ℂ) * ((r : ℂ) - γ t) ^ 2 -
        3 * ∫ s in (0 : ℝ)..t, (Acomp A (γ s))⁻¹ ^ 4 * ((y : ℂ) * Complex.I) := by
      linear_combination hsplit
    rw [show (Acomp A (γ t))⁻¹ ^ 3 - 3 * (r : ℂ) * ((r : ℂ) - γ t) =
      uγ t - 3 * (r : ℂ) * ((r : ℂ) - γ t) from rfl, hid]
    have h1 := norm_sub_le ((uγ 0 - (3 / 2 : ℂ) * ((r : ℂ) ^ 2 - (γ 0) ^ 2)) -
      (3 / 2 : ℂ) * ((r : ℂ) - γ t) ^ 2)
      (3 * ∫ s in (0 : ℝ)..t, (Acomp A (γ s))⁻¹ ^ 4 * ((y : ℂ) * Complex.I))
    have h2 := norm_sub_le (uγ 0 - (3 / 2 : ℂ) * ((r : ℂ) ^ 2 - (γ 0) ^ 2))
      ((3 / 2 : ℂ) * ((r : ℂ) - γ t) ^ 2)
    have h3 : ‖(3 / 2 : ℂ) * ((r : ℂ) - γ t) ^ 2‖ = 3 / 2 * ‖(r : ℂ) - γ t‖ ^ 2 := by
      rw [norm_mul, norm_pow]; norm_num
    have h4 : ‖(3 : ℂ) * ∫ s in (0 : ℝ)..t, (Acomp A (γ s))⁻¹ ^ 4 * ((y : ℂ) * Complex.I)‖ ≤
        30 * ‖(r : ℂ) - γ t‖ ^ 2 := by
      rw [norm_mul, Complex.norm_ofNat]; linarith
    linarith [sq_nonneg ‖(r : ℂ) - γ t‖]
  -- Continuity bootstrap: prove Acomp A (γ t) ≠ 0 and ‖u(γ t)‖ ≤ 4 r ‖r - γ t‖ for all t ∈ [0, 1]
  have hboot : ∀ t ∈ Icc (0 : ℝ) 1,
      Acomp A (γ t) ≠ 0 ∧ ‖(Acomp A (γ t))⁻¹ ^ 3‖ ≤ 4 * r * ‖(r : ℂ) - γ t‖ := by
    by_contra hnot
    push Not at hnot
    let Bad : Set ℝ := {t ∈ Icc (0 : ℝ) 1 |
      Acomp A (γ t) = 0 ∨ 4 * r * ‖(r : ℂ) - γ t‖ < ‖(Acomp A (γ t))⁻¹ ^ 3‖}
    have hBad_ne : Bad.Nonempty := by
      rcases hnot with ⟨t, ht, hbad⟩
      by_cases hA0 : Acomp A (γ t) = 0
      · exact ⟨t, ht, Or.inl hA0⟩
      · exact ⟨t, ht, Or.inr (hbad hA0)⟩
    have hBad_bdd : BddBelow Bad := ⟨0, fun t ht => ht.1.1⟩
    set tstar := sInf Bad
    have htstar_0 : 0 ≤ tstar := le_csInf hBad_ne (fun t ht => ht.1.1)
    have htstar_1 : tstar ≤ 1 := by
      rcases hBad_ne with ⟨t, ht⟩
      exact le_trans (csInf_le hBad_bdd ht) ht.1.2
    have hgood_lt : ∀ s ∈ Ico (0 : ℝ) tstar,
        Acomp A (γ s) ≠ 0 ∧ ‖(Acomp A (γ s))⁻¹ ^ 3‖ ≤ 4 * r * ‖(r : ℂ) - γ s‖ := by
      intro s hs
      have hnot_bad : s ∉ Bad := fun hmem => not_lt_of_ge (csInf_le hBad_bdd hmem) hs.2
      simp only [Bad, Set.mem_ofPred_eq, not_and, not_or, not_lt] at hnot_bad
      exact hnot_bad ⟨hs.1, le_trans (le_of_lt hs.2) htstar_1⟩
    -- At t = 0: A(x0) ≥ 1 ≠ 0 and u(x0) < 4 r (r - x0)
    have h0_ok : Acomp A (γ 0) ≠ 0 ∧ ‖(Acomp A (γ 0))⁻¹ ^ 3‖ < 4 * r * ‖(r : ℂ) - γ 0‖ := by
      rw [hγ_0, Acomp_ofReal]
      have hA_ge1 := Areal_ge_one h0 hode (by linarith) (summable_of_lt_radA h0 hode (by linarith) hx0_lt).1
      refine ⟨by exact_mod_cast (show Areal A x0 ≠ 0 by linarith), ?_⟩
      have ⟨hlo, hhi⟩ := real_u_asymp h0 hode hx0_lo hx0_lt
      have hd0 : ‖(r : ℂ) - (x0 : ℂ)‖ = r - x0 := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      rw [hd0]
      have hu0 : ‖((Areal A x0 : ℂ))⁻¹ ^ 3‖ = (Areal A x0)⁻¹ ^ 3 := by
        rw [norm_pow, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      rw [hu0]
      have hrx_lt : r - x0 < r / 100 := lt_of_le_of_lt hre_dist hz_near
      have h1 : (3 / 2) * (r ^ 2 - x0 ^ 2) ≤ 3 * r * (r - x0) := by nlinarith
      nlinarith
    have htstar_pos : 0 < tstar := by
      by_contra hle0
      push Not at hle0
      have ht0 : tstar = 0 := le_antisymm hle0 htstar_0
      have hcontA : ContinuousAt (fun s => Acomp A (γ s)) 0 :=
        ((Acomp_hasDerivAt h0 hode (hγ_disk 0 ⟨le_rfl, by norm_num⟩)).comp 0 (hγ_deriv 0)).continuousAt
      have hev1 : ∀ᶠ s in 𝓝 (0 : ℝ), Acomp A (γ s) ≠ 0 :=
        hcontA.eventually_ne h0_ok.1
      have hcont_diff : ContinuousAt (fun s => 4 * r * ‖(r : ℂ) - γ s‖ - ‖(Acomp A (γ s))⁻¹ ^ 3‖) 0 :=
        ((continuousAt_const.mul (continuousAt_const.sub (hγ_deriv 0).continuousAt).norm).sub
          (((hcontA.inv₀ h0_ok.1).pow 3).norm))
      have hev2 : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < 4 * r * ‖(r : ℂ) - γ s‖ - ‖(Acomp A (γ s))⁻¹ ^ 3‖ :=
        hcont_diff.eventually (Ioi_mem_nhds (by linarith [h0_ok.2]))
      rw [Metric.eventually_nhds_iff] at hev1 hev2
      rcases hev1 with ⟨ε1, hε1, hb1⟩
      rcases hev2 with ⟨ε2, hε2, hb2⟩
      have hlt_inf : ∃ s ∈ Bad, s < min ε1 ε2 := by
        have := Real.lt_sInf_add_pos hBad_ne (lt_min hε1 hε2)
        rcases this with ⟨s, hs, hlt⟩
        exact ⟨s, hs, by linarith⟩
      rcases hlt_inf with ⟨s, hs, hslt⟩
      have hs_d1 : dist s 0 < ε1 := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1.1]
        exact lt_of_lt_of_le hslt (min_le_left _ _)
      have hs_d2 : dist s 0 < ε2 := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1.1]
        exact lt_of_lt_of_le hslt (min_le_right _ _)
      rcases hs.2 with hA0 | hgt
      · exact hb1 hs_d1 hA0
      · linarith [hb2 hs_d2]
    -- Show Acomp A (γ tstar) ≠ 0 by continuity from below
    have hAtstar_ne : Acomp A (γ tstar) ≠ 0 := by
      intro hzero
      have hcontA : ContinuousAt (fun s => Acomp A (γ s)) tstar :=
        ((Acomp_hasDerivAt h0 hode (hγ_disk tstar ⟨htstar_0, htstar_1⟩)).comp tstar (hγ_deriv tstar)).continuousAt
      have hM : 0 < 4 * r * ‖(r : ℂ) - z‖ := by
        have : 0 < ‖(r : ℂ) - γ 1‖ := hγ_dist_pos 1 ⟨by norm_num, le_rfl⟩
        rw [hγ_1] at this; positivity
      have hlim : Tendsto (fun s => ‖Acomp A (γ s)‖ ^ 3) (𝓝[<] tstar) (𝓝 0) := by
        have h1 := ((hcontA.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio tstar))).norm).pow 3
        simpa [hzero] using h1
      have hev : ∀ᶠ s in 𝓝[<] tstar, (4 * r * ‖(r : ℂ) - z‖)⁻¹ ≤ ‖Acomp A (γ s)‖ ^ 3 := by
        filter_upwards [Ioo_mem_nhdsLT htstar_pos] with s hs
        have ⟨hne, hle⟩ := hgood_lt s ⟨le_of_lt hs.1, hs.2⟩
        have hle_z : ‖(Acomp A (γ s))⁻¹ ^ 3‖ ≤ 4 * r * ‖(r : ℂ) - z‖ := by
          have := hγ_dist_mono (le_of_lt hs.1) (le_trans (le_of_lt hs.2) htstar_1)
          rw [hγ_1] at this
          exact le_trans hle (mul_le_mul_of_nonneg_left this (by positivity))
        rw [norm_pow, norm_inv] at hle_z
        rw [inv_pow] at hle_z
        have hpos_a : 0 < ‖Acomp A (γ s)‖ ^ 3 := pow_pos (norm_pos_iff.mpr hne) 3
        rwa [inv_le_comm₀ hM hpos_a]
      have hge := ge_of_tendsto hlim hev
      have : 0 < (4 * r * ‖(r : ℂ) - z‖)⁻¹ := inv_pos.mpr hM
      linarith
    -- Now on ALL of [0, tstar], ‖u(γ s)‖ ≤ 5 r ‖r - γ s‖
    have hgood_closed : ∀ s ∈ Icc (0 : ℝ) tstar,
        Acomp A (γ s) ≠ 0 ∧ ‖(Acomp A (γ s))⁻¹ ^ 3‖ ≤ 5 * r * ‖(r : ℂ) - γ s‖ := by
      intro s hs
      rcases eq_or_lt_of_le hs.2 with rfl | hlt
      · refine ⟨hAtstar_ne, ?_⟩
        have hcontA : ContinuousAt (fun w => Acomp A (γ w)) tstar :=
          ((Acomp_hasDerivAt h0 hode (hγ_disk tstar ⟨htstar_0, htstar_1⟩)).comp tstar (hγ_deriv tstar)).continuousAt
        have hlim : Tendsto (fun w => ‖(Acomp A (γ w))⁻¹ ^ 3‖ - 4 * r * ‖(r : ℂ) - γ w‖)
            (𝓝[<] tstar) (𝓝 (‖(Acomp A (γ tstar))⁻¹ ^ 3‖ - 4 * r * ‖(r : ℂ) - γ tstar‖)) :=
          ((((hcontA.inv₀ hAtstar_ne).pow 3).norm).sub
            (continuousAt_const.mul (continuousAt_const.sub (hγ_deriv tstar).continuousAt).norm)).tendsto.mono_left
              nhdsWithin_le_nhds
        have hev : ∀ᶠ w in 𝓝[<] tstar, ‖(Acomp A (γ w))⁻¹ ^ 3‖ - 4 * r * ‖(r : ℂ) - γ w‖ ≤ 0 := by
          filter_upwards [Ioo_mem_nhdsLT htstar_pos] with w hw
          linarith [(hgood_lt w ⟨le_of_lt hw.1, hw.2⟩).2]
        have hle := le_of_tendsto hlim hev
        have hpos_d := hγ_dist_pos tstar ⟨htstar_0, htstar_1⟩
        nlinarith
      · have ⟨hne, hle⟩ := hgood_lt s ⟨hs.1, hlt⟩
        have hpos_d := hγ_dist_pos s ⟨hs.1, le_trans hs.2 htstar_1⟩
        exact ⟨hne, by nlinarith⟩
    -- Apply hkey at tstar to get STRICT bound < 4 r ‖r - γ tstar‖!
    have h50 := hkey tstar ⟨htstar_0, htstar_1⟩ hgood_closed
    have hdt_lt : ‖(r : ℂ) - γ tstar‖ < r / 100 := by
      have := hγ_dist_mono htstar_0 htstar_1
      rw [hγ_1] at this; linarith
    have hdt_pos := hγ_dist_pos tstar ⟨htstar_0, htstar_1⟩
    have hstrict : ‖(Acomp A (γ tstar))⁻¹ ^ 3‖ < 4 * r * ‖(r : ℂ) - γ tstar‖ := by
      have htri : ‖(Acomp A (γ tstar))⁻¹ ^ 3‖ - ‖3 * (r : ℂ) * ((r : ℂ) - γ tstar)‖ ≤
          ‖(Acomp A (γ tstar))⁻¹ ^ 3 - 3 * (r : ℂ) * ((r : ℂ) - γ tstar)‖ := norm_sub_norm_le _ _
      have h3r : ‖3 * (r : ℂ) * ((r : ℂ) - γ tstar)‖ = 3 * r * ‖(r : ℂ) - γ tstar‖ := by
        rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr_pos)]
      rw [h3r] at htri
      nlinarith
    -- Continuity at tstar contradicts tstar = sInf Bad
    have hcontA : ContinuousAt (fun s => Acomp A (γ s)) tstar :=
      ((Acomp_hasDerivAt h0 hode (hγ_disk tstar ⟨htstar_0, htstar_1⟩)).comp tstar (hγ_deriv tstar)).continuousAt
    have hev1 : ∀ᶠ s in 𝓝 tstar, Acomp A (γ s) ≠ 0 := hcontA.eventually_ne hAtstar_ne
    have hcont_diff : ContinuousAt (fun s => 4 * r * ‖(r : ℂ) - γ s‖ - ‖(Acomp A (γ s))⁻¹ ^ 3‖) tstar :=
      ((continuousAt_const.mul (continuousAt_const.sub (hγ_deriv tstar).continuousAt).norm).sub
        (((hcontA.inv₀ hAtstar_ne).pow 3).norm))
    have hev2 : ∀ᶠ s in 𝓝 tstar, 0 < 4 * r * ‖(r : ℂ) - γ s‖ - ‖(Acomp A (γ s))⁻¹ ^ 3‖ :=
      hcont_diff.eventually (Ioi_mem_nhds (by linarith))
    rw [Metric.eventually_nhds_iff] at hev1 hev2
    rcases hev1 with ⟨ε1, hε1, hb1⟩
    rcases hev2 with ⟨ε2, hε2, hb2⟩
    rcases Real.lt_sInf_add_pos hBad_ne (lt_min hε1 hε2) with ⟨s, hs, hslt⟩
    have hs_ge : tstar ≤ s := csInf_le hBad_bdd hs
    have hs_d1 : dist s tstar < ε1 := by
      rw [Real.dist_eq, abs_of_nonneg (by linarith)]
      exact lt_of_lt_of_le (by linarith) (min_le_left _ _)
    have hs_d2 : dist s tstar < ε2 := by
      rw [Real.dist_eq, abs_of_nonneg (by linarith)]
      exact lt_of_lt_of_le (by linarith) (min_le_right _ _)
    rcases hs.2 with hA0 | hgt
    · exact hb1 hs_d1 hA0
    · linarith [hb2 hs_d2]
  have hgood_all : ∀ s ∈ Icc (0 : ℝ) 1,
      Acomp A (γ s) ≠ 0 ∧ ‖(Acomp A (γ s))⁻¹ ^ 3‖ ≤ 5 * r * ‖(r : ℂ) - γ s‖ := by
    intro s hs
    have ⟨hne, hle⟩ := hboot s hs
    have hpos := hγ_dist_pos s hs
    exact ⟨hne, by nlinarith⟩
  have hres := hkey 1 ⟨by norm_num, le_rfl⟩ hgood_all
  rw [hγ_1] at hres
  exact ⟨by simpa [hγ_1] using (hboot 1 ⟨by norm_num, le_rfl⟩).1, hres⟩

/-!
## Module 3b: Principal Cube-Root Identification & Near-Singularity Derivative Estimate
-/

lemma norm_cpow_ofReal {w : ℂ} (hw : w ≠ 0) (x : ℝ) :
    ‖w ^ (x : ℂ)‖ = ‖w‖ ^ x := by
  rw [Complex.cpow_def_of_ne_zero hw, Complex.norm_exp,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    Complex.log_re, Real.rpow_def_of_pos (norm_pos_iff.mpr hw)]

lemma hasDerivAt_cpow_const_re_pos {z : ℂ} (hz : 0 < z.re) (c : ℂ) :
    HasDerivAt (fun w : ℂ => w ^ c) (c * z ^ (c - 1)) z := by
  have hne : z ≠ 0 := fun h => by rw [h, Complex.zero_re] at hz; linarith
  have hlog : HasDerivAt Complex.log z⁻¹ z := Complex.hasDerivAt_log (Or.inl hz)
  have hexp : HasDerivAt (fun w : ℂ => Complex.exp (Complex.log w * c))
      (Complex.exp (Complex.log z * c) * (z⁻¹ * c)) z := (hlog.mul_const c).cexp
  have hev : (fun w : ℂ => w ^ c) =ᶠ[𝓝 z] (fun w : ℂ => Complex.exp (Complex.log w * c)) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz] with w hw
    have hw0 : w ≠ 0 := fun h => by rw [h, Complex.zero_re] at hw; linarith
    exact Complex.cpow_def_of_ne_zero hw0 c
  have hder : Complex.exp (Complex.log z * c) * (z⁻¹ * c) = c * z ^ (c - 1) := by
    rw [← Complex.cpow_def_of_ne_zero hne, Complex.cpow_sub _ _ hne, Complex.cpow_one]
    field_simp [hne]
  exact (hexp.congr_of_eventuallyEq hev).congr_deriv hder

lemma cpow_one_third_cube {w : ℂ} (hw : w ≠ 0) :
    (w ^ ((1 : ℂ) / 3)) ^ 3 = w := by
  rw [Complex.cpow_def_of_ne_zero hw, ← Complex.exp_nat_mul]
  have h : (3 : ℕ) * (Complex.log w * ((1 : ℂ) / 3)) = Complex.log w := by push_cast; ring
  rw [h, Complex.exp_log hw]

lemma cpow_one_third_inv_pow4 {w : ℂ} (hw : w ≠ 0) :
    ((w ^ ((1 : ℂ) / 3))⁻¹) ^ 4 = w ^ (-(4 : ℂ) / 3) := by
  rw [Complex.cpow_def_of_ne_zero hw, Complex.cpow_def_of_ne_zero hw,
    ← Complex.exp_neg, ← Complex.exp_nat_mul]
  congr 1; push_cast; ring

lemma mul_cpow_pos_real {a : ℝ} (ha : 0 < a) {w : ℂ} (hw : 0 < w.re) (c : ℂ) :
    ((a : ℂ) * w) ^ c = (a : ℂ) ^ c * w ^ c := by
  have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ha)
  have hw0 : w ≠ 0 := fun h => by rw [h, Complex.zero_re] at hw; linarith
  have hlog : Complex.log ((a : ℂ) * w) = Complex.log (a : ℂ) + Complex.log w := by
    apply Complex.ext
    · simp only [Complex.add_re, Complex.log_re, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt ha)]
      exact Real.log_mul (ne_of_gt ha) (norm_ne_zero_iff.mpr hw0)
    · simp only [Complex.add_im, Complex.log_im, Complex.arg_real_mul w ha,
        Complex.arg_ofReal_of_nonneg (le_of_lt ha), zero_add]
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero ha0 hw0),
    Complex.cpow_def_of_ne_zero ha0, Complex.cpow_def_of_ne_zero hw0,
    hlog, add_mul, Complex.exp_add]

lemma cpow_neg_four_thirds_sub_one_le {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1 / 2) :
    ‖(1 + ζ) ^ (-(4 : ℂ) / 3) - 1‖ ≤ 11 * ‖ζ‖ := by
  let φ : ℝ → ℂ := fun t => (1 + (t : ℂ) * ζ) ^ (-(4 : ℂ) / 3)
  have hre_pos : ∀ t ∈ Icc (0 : ℝ) 1, 1 / 2 ≤ (1 + (t : ℂ) * ζ).re := by
    intro t ht
    have hnorm : ‖(t : ℂ) * ζ‖ ≤ 1 / 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      nlinarith [ht.2, norm_nonneg ζ]
    have hre_le : |((t : ℂ) * ζ).re| ≤ 1 / 2 := le_trans (Complex.abs_re_le_norm _) hnorm
    have hre_add : (1 + (t : ℂ) * ζ).re = 1 + ((t : ℂ) * ζ).re := by simp
    linarith [(abs_le.mp hre_le).1]
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt φ ((-(4 : ℂ) / 3) * (1 + (t : ℂ) * ζ) ^ (-(7 : ℂ) / 3) * ζ) t := by
    intro t ht
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    have hlin : HasDerivAt (fun s : ℝ => 1 + (s : ℂ) * ζ) ζ t := by
      have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
      simpa using (hasDerivAt_const t (1 : ℂ)).fun_add (h1.mul_const ζ)
    have hre_p : 0 < (1 + (t : ℂ) * ζ).re := by linarith [hre_pos t ht]
    have hcp : HasDerivAt (fun w : ℂ => w ^ (-(4 : ℂ) / 3))
        ((-(4 : ℂ) / 3) * (1 + (t : ℂ) * ζ) ^ (-(4 : ℂ) / 3 - 1)) (1 + (t : ℂ) * ζ) :=
      hasDerivAt_cpow_const_re_pos hre_p (-(4 : ℂ) / 3)
    have hcomp := hcp.comp t hlin
    have hexp : -(4 : ℂ) / 3 - 1 = -(7 : ℂ) / 3 := by ring
    rw [hexp] at hcomp
    exact hcomp
  have hcont : ContinuousOn (fun t : ℝ => (-(4 : ℂ) / 3) * (1 + (t : ℂ) * ζ) ^ (-(7 : ℂ) / 3) * ζ) (Icc 0 1) := by
    intro t ht
    have hre_p : 0 < (1 + (t : ℂ) * ζ).re := by linarith [hre_pos t ht]
    have hlin : ContinuousAt (fun s : ℝ => 1 + (s : ℂ) * ζ) t :=
      continuousAt_const.add (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)
    have hcp : ContinuousAt (fun w : ℂ => w ^ (-(7 : ℂ) / 3)) (1 + (t : ℂ) * ζ) :=
      (hasDerivAt_cpow_const_re_pos hre_p (-(7 : ℂ) / 3)).continuousAt
    exact ((continuousAt_const.mul
      (ContinuousAt.comp (f := fun s : ℝ => 1 + (s : ℂ) * ζ) hcp hlin)).mul
        continuousAt_const).continuousWithinAt
  have hftc : ∫ t in (0 : ℝ)..1, (-(4 : ℂ) / 3) * (1 + (t : ℂ) * ζ) ^ (-(7 : ℂ) / 3) * ζ = φ 1 - φ 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact hcont
  have hφ1 : φ 1 = (1 + ζ) ^ (-(4 : ℂ) / 3) := by simp [φ]
  have hφ0 : φ 0 = 1 := by simp [φ]
  rw [← hφ1, ← hφ0, ← hftc]
  have hpt : ∀ t ∈ uIoc (0 : ℝ) 1,
      ‖(-(4 : ℂ) / 3) * (1 + (t : ℂ) * ζ) ^ (-(7 : ℂ) / 3) * ζ‖ ≤ 11 * ‖ζ‖ := by
    intro t ht
    rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    have hre := hre_pos t ⟨le_of_lt ht.1, ht.2⟩
    have hge : 1 / 2 ≤ ‖1 + (t : ℂ) * ζ‖ := le_trans hre (Complex.re_le_norm _)
    have hne : 1 + (t : ℂ) * ζ ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hge; linarith
    have hcp_norm : ‖(1 + (t : ℂ) * ζ) ^ (-(7 : ℂ) / 3)‖ ≤ 8 := by
      have hcast : (-(7 : ℂ) / 3) = ((-(7 : ℝ) / 3 : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, norm_cpow_ofReal hne]
      have h1 : ‖1 + (t : ℂ) * ζ‖ ^ (-(7 : ℝ) / 3) ≤ (1 / 2 : ℝ) ^ (-(7 : ℝ) / 3) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) hge (by norm_num)
      have h2 : (1 / 2 : ℝ) ^ (-(7 : ℝ) / 3) = (2 : ℝ) ^ ((7 : ℝ) / 3) := by
        rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]; norm_num
      have h3 : (2 : ℝ) ^ ((7 : ℝ) / 3) ≤ (2 : ℝ) ^ (3 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      have h4 : (2 : ℝ) ^ (3 : ℝ) = 8 := by norm_num
      linarith
    rw [norm_mul, norm_mul]
    have hc43 : ‖(-(4 : ℂ) / 3)‖ = 4 / 3 := by
      rw [norm_div, norm_neg, Complex.norm_ofNat, Complex.norm_ofNat]
    rw [hc43]
    have hmul : (4 / 3 : ℝ) * ‖(1 + (t : ℂ) * ζ) ^ (-(7 : ℂ) / 3)‖ ≤ 11 := by linarith
    exact mul_le_mul_of_nonneg_right hmul (norm_nonneg ζ)
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  simpa using hle

lemma near_singularity_Rderiv_bound {A : PowerSeries ℚ} (h0 : A.coeff 0 = 1)
    (hode : derivPS A = 1 + PowerSeries.X * A ^ 4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, ‖z‖ < radA A → ‖(radA A : ℂ) - z‖ < radA A / 100 →
      ‖1 + z * (Acomp A z) ^ 4 -
        (1 / 3 : ℂ) * ((3 * radA A : ℝ) : ℂ) ^ (-(1 : ℂ) / 3) * ((radA A : ℂ) - z) ^ (-(4 : ℂ) / 3)‖
      ≤ 1 + C * ‖(radA A : ℂ) - z‖ ^ (-(1 : ℝ) / 3) := by
  have ⟨hr_lo, hr_hi⟩ := radA_pos_and_le_one h0 hode
  set r := radA A
  have hr_pos : 0 < r := by linarith
  let U : Set ℂ := {z : ℂ | ‖z‖ < r ∧ ‖(r : ℂ) - z‖ < r / 100}
  let ζ : ℂ → ℂ := fun z => (Acomp A z)⁻¹ ^ 3 / (3 * (r : ℂ) * ((r : ℂ) - z)) - 1
  have hζ_bound : ∀ z ∈ U, Acomp A z ≠ 0 ∧ 0 < ((r : ℂ) - z).re ∧
      ‖ζ z‖ ≤ (50 / (3 * r)) * ‖(r : ℂ) - z‖ ∧ ‖ζ z‖ ≤ 1 / 6 := by
    intro z hz
    have ⟨hAne, hu50⟩ := vertical_bootstrap h0 hode hz.1 hz.2
    have hre : 0 < ((r : ℂ) - z).re := by
      have : ((r : ℂ) - z).re = r - z.re := by simp
      have hle : z.re ≤ ‖z‖ := Complex.re_le_norm z
      linarith [hz.1]
    have hdz_ne : (r : ℂ) - z ≠ 0 := fun h => by rw [h, Complex.zero_re] at hre; linarith
    have h3r_ne : (3 : ℂ) * (r : ℂ) * ((r : ℂ) - z) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (by norm_num) ?_) hdz_ne
      exact Complex.ofReal_ne_zero.mpr (ne_of_gt hr_pos)
    have hζ_eq : ζ z = ((Acomp A z)⁻¹ ^ 3 - 3 * (r : ℂ) * ((r : ℂ) - z)) /
        (3 * (r : ℂ) * ((r : ℂ) - z)) := by
      dsimp [ζ]; rw [sub_div, div_self h3r_ne]
    have hden_norm : ‖3 * (r : ℂ) * ((r : ℂ) - z)‖ = 3 * r * ‖(r : ℂ) - z‖ := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt hr_pos)]
    have hdz_pos : 0 < ‖(r : ℂ) - z‖ := norm_pos_iff.mpr hdz_ne
    have hζ_le : ‖ζ z‖ ≤ (50 / (3 * r)) * ‖(r : ℂ) - z‖ := by
      rw [hζ_eq, norm_div, hden_norm, div_le_iff₀ (by positivity)]
      calc ‖(Acomp A z)⁻¹ ^ 3 - 3 * (r : ℂ) * ((r : ℂ) - z)‖
          ≤ 50 * ‖(r : ℂ) - z‖ ^ 2 := hu50
        _ = (50 / (3 * r)) * ‖(r : ℂ) - z‖ * (3 * r * ‖(r : ℂ) - z‖) := by
            field_simp [ne_of_gt hr_pos]
    have hζ_sixth : ‖ζ z‖ ≤ 1 / 6 := by
      have h1 : (50 / (3 * r)) * ‖(r : ℂ) - z‖ ≤ (50 / (3 * r)) * (r / 100) :=
        mul_le_mul_of_nonneg_left (le_of_lt hz.2) (by positivity)
      have h2 : (50 / (3 * r)) * (r / 100) = 1 / 6 := by field_simp [ne_of_gt hr_pos]; ring
      linarith
    exact ⟨hAne, hre, hζ_le, hζ_sixth⟩
  -- Principal branch cube-root identification on convex U
  let h : ℂ → ℂ := fun z =>
    Acomp A z * (3 * (r : ℂ) * ((r : ℂ) - z)) ^ ((1 : ℂ) / 3) * (1 + ζ z) ^ ((1 : ℂ) / 3)
  have hh_cube : ∀ z ∈ U, (h z) ^ 3 = 1 := by
    intro z hz
    have ⟨hAne, hre, _, hζ6⟩ := hζ_bound z hz
    have hdz_ne : (r : ℂ) - z ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hre; linarith
    have h3r_ne : 3 * (r : ℂ) * ((r : ℂ) - z) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr (ne_of_gt hr_pos))) hdz_ne
    have h1ζ_ne : 1 + ζ z ≠ 0 := by
      intro h0
      have : ‖ζ z‖ = 1 := by
        have h1 : ζ z = -1 := eq_neg_of_add_eq_zero_right h0
        rw [h1, norm_neg, norm_one]
      linarith
    have h1ζ_eq : 1 + ζ z = (Acomp A z)⁻¹ ^ 3 / (3 * (r : ℂ) * ((r : ℂ) - z)) := by
      dsimp [ζ]; ring
    dsimp [h]
    rw [mul_pow, mul_pow, cpow_one_third_cube h3r_ne, cpow_one_third_cube h1ζ_ne, h1ζ_eq]
    field_simp [h3r_ne, hAne, Complex.ofReal_ne_zero.mpr (ne_of_gt hr_pos)]
  have hh_cont : ∀ z ∈ U, ContinuousAt h z := by
    intro z hz
    have ⟨hAne, hre, _, hζ6⟩ := hζ_bound z hz
    have hAc : ContinuousAt (Acomp A) z := (Acomp_hasDerivAt h0 hode hz.1).continuousAt
    have h3r_re : 0 < (3 * (r : ℂ) * ((r : ℂ) - z)).re := by
      have : (3 * (r : ℂ) * ((r : ℂ) - z)).re = 3 * r * ((r : ℂ) - z).re := by
        have hcast : (3 : ℂ) * (r : ℂ) = ((3 * r : ℝ) : ℂ) := by push_cast; ring
        rw [hcast, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [this]; positivity
    have h1ζ_re : 0 < (1 + ζ z).re := by
      have hre1 : (1 + ζ z).re = 1 + (ζ z).re := by simp
      have hle : |(ζ z).re| ≤ 1 / 6 := le_trans (Complex.abs_re_le_norm _) hζ6
      linarith [(abs_le.mp hle).1]
    have h3r_cont : ContinuousAt (fun w => 3 * (r : ℂ) * ((r : ℂ) - w)) z :=
      continuousAt_const.mul (continuousAt_const.sub continuousAt_id)
    have h3r_ne : 3 * (r : ℂ) * ((r : ℂ) - z) ≠ 0 :=
      fun h0 => by rw [h0, Complex.zero_re] at h3r_re; linarith
    have hζ_cont : ContinuousAt ζ z :=
      ((((hAc.inv₀ hAne).pow 3).div h3r_cont h3r_ne).sub continuousAt_const)
    have hc1 : ContinuousAt (fun w => (3 * (r : ℂ) * ((r : ℂ) - w)) ^ ((1 : ℂ) / 3)) z :=
      ContinuousAt.comp (f := fun w : ℂ => 3 * (r : ℂ) * ((r : ℂ) - w))
        (hasDerivAt_cpow_const_re_pos h3r_re ((1 : ℂ) / 3)).continuousAt h3r_cont
    have hc2 : ContinuousAt (fun w => (1 + ζ w) ^ ((1 : ℂ) / 3)) z :=
      ContinuousAt.comp (f := fun w : ℂ => 1 + ζ w)
        (hasDerivAt_cpow_const_re_pos h1ζ_re ((1 : ℂ) / 3)).continuousAt
        (continuousAt_const.add hζ_cont)
    exact (hAc.mul hc1).mul hc2
  -- Anchor point z0 = r - r/200 ∈ U where h z0 = 1
  let x0 : ℝ := r - r / 200
  let z0 : ℂ := (x0 : ℂ)
  have hz0_U : z0 ∈ U := by
    refine ⟨?_, ?_⟩
    · rw [Complex.norm_real, Real.norm_of_nonneg (by dsimp [x0]; linarith)]
      dsimp [x0]; linarith
    · have : (r : ℂ) - z0 = ((r / 200 : ℝ) : ℂ) := by dsimp [z0, x0]; push_cast; ring
      rw [this, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
  have hh_z0 : h z0 = 1 := by
    have hAx0_pos : 0 < Areal A x0 := by
      have hx0_nn : 0 ≤ x0 := by dsimp [x0]; linarith
      have hx0_lt : x0 < r := by dsimp [x0]; linarith
      linarith [Areal_ge_one h0 hode hx0_nn (summable_of_lt_radA h0 hode hx0_nn hx0_lt).1]
    have ha_pos : 0 < 3 * r * (r / 200) := by positivity
    have hb_pos : 0 < (Areal A x0)⁻¹ ^ 3 / (3 * r * (r / 200)) := by positivity
    have hAz0 : Acomp A z0 = (Areal A x0 : ℂ) := Acomp_ofReal A x0
    have h3z0 : 3 * (r : ℂ) * ((r : ℂ) - z0) = ((3 * r * (r / 200) : ℝ) : ℂ) := by
      dsimp [z0, x0]; push_cast; ring
    have h1ζz0 : 1 + ζ z0 = (((Areal A x0)⁻¹ ^ 3 / (3 * r * (r / 200)) : ℝ) : ℂ) := by
      dsimp [ζ]; rw [hAz0, h3z0]; push_cast; ring
    have hreal : h z0 = ((Areal A x0 * (3 * r * (r / 200)) ^ ((1 : ℝ) / 3) *
        ((Areal A x0)⁻¹ ^ 3 / (3 * r * (r / 200))) ^ ((1 : ℝ) / 3) : ℝ) : ℂ) := by
      dsimp [h]
      rw [hAz0, h3z0, h1ζz0]
      have hc1 : (((3 * r * (r / 200) : ℝ) : ℂ)) ^ ((1 : ℂ) / 3) =
          (((3 * r * (r / 200)) ^ ((1 : ℝ) / 3) : ℝ) : ℂ) := by
        rw [Complex.ofReal_cpow (le_of_lt ha_pos)]; push_cast; rfl
      have hc2 : ((((Areal A x0)⁻¹ ^ 3 / (3 * r * (r / 200)) : ℝ) : ℂ)) ^ ((1 : ℂ) / 3) =
          ((((Areal A x0)⁻¹ ^ 3 / (3 * r * (r / 200))) ^ ((1 : ℝ) / 3) : ℝ) : ℂ) := by
        rw [Complex.ofReal_cpow (le_of_lt hb_pos)]; push_cast; rfl
      rw [hc1, hc2]; push_cast; rfl
    set val : ℝ := Areal A x0 * (3 * r * (r / 200)) ^ ((1 : ℝ) / 3) *
        ((Areal A x0)⁻¹ ^ 3 / (3 * r * (r / 200))) ^ ((1 : ℝ) / 3)
    have hval_pos : 0 < val := by positivity
    have hval3 : val ^ 3 = 1 := by
      have h3 := hh_cube z0 hz0_U
      rw [hreal] at h3
      exact_mod_cast h3
    have hval1 : val = 1 := by nlinarith [sq_nonneg (val - 1)]
    rw [hreal, hval1, Complex.ofReal_one]
  -- Deduce h z = 1 on all of U along segment σ t = (1 - t) z0 + t z
  have hh_one : ∀ z ∈ U, h z = 1 := by
    intro z hz
    let σ : ℝ → ℂ := fun t => ((1 - t : ℝ) : ℂ) * z0 + (t : ℂ) * z
    have hσ_U : ∀ t ∈ Icc (0 : ℝ) 1, σ t ∈ U := by
      intro t ht
      refine ⟨?_, ?_⟩
      · calc ‖σ t‖ ≤ ‖((1 - t : ℝ) : ℂ) * z0‖ + ‖(t : ℂ) * z‖ := norm_add_le _ _
          _ = (1 - t) * ‖z0‖ + t * ‖z‖ := by
              simp only [norm_mul, Complex.norm_real,
                Real.norm_of_nonneg (by linarith [ht.2] : 0 ≤ 1 - t),
                Real.norm_of_nonneg ht.1]
          _ < (1 - t) * r + t * r := by
              rcases eq_or_lt_of_le ht.1 with rfl | htpos
              · linarith [hz0_U.1]
              · have h1 : (1 - t) * ‖z0‖ ≤ (1 - t) * r :=
                  mul_le_mul_of_nonneg_left (le_of_lt hz0_U.1) (by linarith [ht.2])
                have h2 : t * ‖z‖ < t * r := mul_lt_mul_of_pos_left hz.1 htpos
                linarith
          _ = r := by ring
      · have hsub : (r : ℂ) - σ t = ((1 - t : ℝ) : ℂ) * ((r : ℂ) - z0) + (t : ℂ) * ((r : ℂ) - z) := by
          dsimp [σ]; push_cast; ring
        rw [hsub]
        calc ‖((1 - t : ℝ) : ℂ) * ((r : ℂ) - z0) + (t : ℂ) * ((r : ℂ) - z)‖
            ≤ ‖((1 - t : ℝ) : ℂ) * ((r : ℂ) - z0)‖ + ‖(t : ℂ) * ((r : ℂ) - z)‖ := norm_add_le _ _
          _ = (1 - t) * ‖(r : ℂ) - z0‖ + t * ‖(r : ℂ) - z‖ := by
              rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
                Real.norm_of_nonneg (by linarith [ht.2]), Real.norm_of_nonneg ht.1]
          _ < (1 - t) * (r / 100) + t * (r / 100) := by
              rcases eq_or_lt_of_le ht.1 with rfl | htpos
              · linarith [hz0_U.2]
              · have h1 : (1 - t) * ‖(r : ℂ) - z0‖ ≤ (1 - t) * (r / 100) :=
                  mul_le_mul_of_nonneg_left (le_of_lt hz0_U.2) (by linarith [ht.2])
                have h2 : t * ‖(r : ℂ) - z‖ < t * (r / 100) := mul_lt_mul_of_pos_left hz.2 htpos
                linarith
          _ = r / 100 := by ring
    have hσ_cont : Continuous σ :=
      ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul continuous_const).add
        (Complex.continuous_ofReal.mul continuous_const)
    -- Any cube root of 1 with ‖w - 1‖ < 1/2 must equal 1
    have hcube_gap : ∀ w : ℂ, w ^ 3 = 1 → ‖w - 1‖ < 1 / 2 → w = 1 := by
      intro w hw3 hlt
      by_contra hne
      have hfac : (w - 1) * (w ^ 2 + w + 1) = 0 := by linear_combination hw3
      have hq : w ^ 2 + w + 1 = 0 := (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne)
      have h3 : (3 : ℂ) = -(w - 1) * (w + 2) := by linear_combination hq
      have h3norm : (3 : ℝ) = ‖w - 1‖ * ‖w + 2‖ := by
        have := congr_arg norm h3
        simpa [norm_mul, norm_neg, norm_sub_rev] using this
      have hw2 : ‖w + 2‖ ≤ 7 / 2 := by
        have : w + 2 = (w - 1) + 3 := by ring
        rw [this]
        have := norm_add_le (w - 1) 3
        simp only [Complex.norm_ofNat] at this
        linarith
      nlinarith [norm_nonneg (w - 1), norm_nonneg (w + 2)]
    by_contra hne1
    let B : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | h (σ t) ≠ 1}
    have hB_ne : B.Nonempty := ⟨1, ⟨by norm_num, le_rfl⟩, by simpa [σ] using hne1⟩
    have hB_bdd : BddBelow B := ⟨0, fun t ht => ht.1.1⟩
    set t0 := sInf B
    have ht0_mem : t0 ∈ Icc (0 : ℝ) 1 :=
      ⟨le_csInf hB_ne (fun t ht => ht.1.1),
        by rcases hB_ne with ⟨t, ht⟩; exact le_trans (csInf_le hB_bdd ht) ht.1.2⟩
    have hc : ContinuousAt (fun t => h (σ t)) t0 :=
      (hh_cont (σ t0) (hσ_U t0 ht0_mem)).comp hσ_cont.continuousAt
    have ht0_eq1 : h (σ t0) = 1 := by
      rcases eq_or_lt_of_le ht0_mem.1 with heq0 | hpos0
      · rw [← heq0]; simpa [σ] using hh_z0
      · have hlim : Tendsto (fun t => h (σ t)) (𝓝[<] t0) (𝓝 (h (σ t0))) :=
          hc.tendsto.mono_left nhdsWithin_le_nhds
        have hev : ∀ᶠ t in 𝓝[<] t0, h (σ t) = 1 := by
          filter_upwards [Ioo_mem_nhdsLT hpos0] with t ht
          have hnotB : t ∉ B := fun hm => not_lt_of_ge (csInf_le hB_bdd hm) ht.2
          simp only [B, Set.mem_ofPred_eq, not_and, not_not] at hnotB
          exact hnotB ⟨le_of_lt ht.1, le_trans (le_of_lt ht.2) ht0_mem.2⟩
        exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hev.mono fun _ ht => ht.symm))
    have hev_near : ∀ᶠ t in 𝓝 t0, ‖h (σ t) - 1‖ < 1 / 2 := by
      have hcn : ContinuousAt (fun t => ‖h (σ t) - 1‖) t0 :=
        (hc.sub continuousAt_const).norm
      exact hcn.eventually (Iio_mem_nhds (by dsimp only; rw [ht0_eq1, sub_self, norm_zero]; norm_num))
    rw [Metric.eventually_nhds_iff] at hev_near
    rcases hev_near with ⟨ε, hε, hball⟩
    rcases Real.lt_sInf_add_pos hB_ne hε with ⟨s, hs, hslt⟩
    have hs_ge : t0 ≤ s := csInf_le hB_bdd hs
    have hdist : dist s t0 < ε := by
      rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith
    exact hs.2 (hcube_gap (h (σ s)) (hh_cube (σ s) (hσ_U s hs.1)) (hball hdist))
  -- Now derive the R'(z) bound on U!
  have h3r_pos : 0 < 3 * r := by positivity
  refine ⟨11 * (50 / (3 * r)) * (r * (3 * r) ^ (-(4 : ℝ) / 3)) + 3 * (3 * r) ^ (-(4 : ℝ) / 3),
    by positivity, ?_⟩
  intro z hz_disk hz_near
  have hzU : z ∈ U := ⟨hz_disk, hz_near⟩
  have ⟨hAne, hre, hζ_le, hζ6⟩ := hζ_bound z hzU
  have hdz_ne : (r : ℂ) - z ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hre; linarith
  have h3r_ne : 3 * (r : ℂ) * ((r : ℂ) - z) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr (ne_of_gt hr_pos))) hdz_ne
  have h1ζ_ne : 1 + ζ z ≠ 0 := by
    intro h0
    have : ‖ζ z‖ = 1 := by
      have h1 : ζ z = -1 := eq_neg_of_add_eq_zero_right h0
      rw [h1, norm_neg, norm_one]
    linarith
  have hA_eq : Acomp A z =
      ((3 * (r : ℂ) * ((r : ℂ) - z)) ^ ((1 : ℂ) / 3))⁻¹ * ((1 + ζ z) ^ ((1 : ℂ) / 3))⁻¹ := by
    have h1 := hh_one z hzU
    dsimp [h] at h1
    have hc1 : (3 * (r : ℂ) * ((r : ℂ) - z)) ^ ((1 : ℂ) / 3) ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero h3r_ne]; exact Complex.exp_ne_zero _
    have hc2 : (1 + ζ z) ^ ((1 : ℂ) / 3) ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero h1ζ_ne]; exact Complex.exp_ne_zero _
    apply mul_right_cancel₀ (mul_ne_zero hc1 hc2)
    calc Acomp A z * ((3 * (r : ℂ) * ((r : ℂ) - z)) ^ ((1 : ℂ) / 3) * (1 + ζ z) ^ ((1 : ℂ) / 3))
        = Acomp A z * (3 * (r : ℂ) * ((r : ℂ) - z)) ^ ((1 : ℂ) / 3) * (1 + ζ z) ^ ((1 : ℂ) / 3) := by ring
      _ = 1 := h1
      _ = ((3 * (r : ℂ) * ((r : ℂ) - z)) ^ ((1 : ℂ) / 3))⁻¹ * ((1 + ζ z) ^ ((1 : ℂ) / 3))⁻¹ *
          ((3 * (r : ℂ) * ((r : ℂ) - z)) ^ ((1 : ℂ) / 3) * (1 + ζ z) ^ ((1 : ℂ) / 3)) := by
            field_simp [hc1, hc2]
  have hA4 : (Acomp A z) ^ 4 =
      ((3 * r : ℝ) : ℂ) ^ (-(4 : ℂ) / 3) * ((r : ℂ) - z) ^ (-(4 : ℂ) / 3) * (1 + ζ z) ^ (-(4 : ℂ) / 3) := by
    rw [hA_eq, mul_pow, cpow_one_third_inv_pow4 h3r_ne, cpow_one_third_inv_pow4 h1ζ_ne]
    have hsplit : (3 * (r : ℂ) * ((r : ℂ) - z)) ^ (-(4 : ℂ) / 3) =
        ((3 * r : ℝ) : ℂ) ^ (-(4 : ℂ) / 3) * ((r : ℂ) - z) ^ (-(4 : ℂ) / 3) := by
      have hcast : 3 * (r : ℂ) * ((r : ℂ) - z) = ((3 * r : ℝ) : ℂ) * ((r : ℂ) - z) := by
        push_cast; ring
      rw [hcast]
      exact mul_cpow_pos_real h3r_pos hre (-(4 : ℂ) / 3)
    rw [hsplit]
  have hcoeff_id : (r : ℂ) * ((3 * r : ℝ) : ℂ) ^ (-(4 : ℂ) / 3) =
      (1 / 3 : ℂ) * ((3 * r : ℝ) : ℂ) ^ (-(1 : ℂ) / 3) := by
    have h3r_c_ne : ((3 * r : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt h3r_pos)
    have hpow : ((3 * r : ℝ) : ℂ) ^ (-(1 : ℂ) / 3) =
        ((3 * r : ℝ) : ℂ) ^ (1 : ℂ) * ((3 * r : ℝ) : ℂ) ^ (-(4 : ℂ) / 3) := by
      rw [← Complex.cpow_add _ _ h3r_c_ne]
      congr 1; ring
    rw [hpow, Complex.cpow_one]
    push_cast; ring
  have hdecomp : 1 + z * (Acomp A z) ^ 4 -
      (1 / 3 : ℂ) * ((3 * r : ℝ) : ℂ) ^ (-(1 : ℂ) / 3) * ((r : ℂ) - z) ^ (-(4 : ℂ) / 3) =
      1 +
      ((r : ℂ) * ((3 * r : ℝ) : ℂ) ^ (-(4 : ℂ) / 3) * ((r : ℂ) - z) ^ (-(4 : ℂ) / 3) *
        ((1 + ζ z) ^ (-(4 : ℂ) / 3) - 1)) -
      (((3 * r : ℝ) : ℂ) ^ (-(4 : ℂ) / 3) * ((r : ℂ) - z) * ((r : ℂ) - z) ^ (-(4 : ℂ) / 3) *
        (1 + ζ z) ^ (-(4 : ℂ) / 3)) := by
    rw [hA4, ← hcoeff_id]; ring
  rw [hdecomp]
  have hnorm_3r : ‖((3 * r : ℝ) : ℂ) ^ (-(4 : ℂ) / 3)‖ = (3 * r) ^ (-(4 : ℝ) / 3) := by
    have hcast : (-(4 : ℂ) / 3) = ((-(4 : ℝ) / 3 : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, norm_cpow_ofReal (Complex.ofReal_ne_zero.mpr (ne_of_gt h3r_pos)),
      Complex.norm_real, Real.norm_of_nonneg (le_of_lt h3r_pos)]
  have hnorm_dz43 : ‖((r : ℂ) - z) ^ (-(4 : ℂ) / 3)‖ = ‖(r : ℂ) - z‖ ^ (-(4 : ℝ) / 3) := by
    have hcast : (-(4 : ℂ) / 3) = ((-(4 : ℝ) / 3 : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, norm_cpow_ofReal hdz_ne]
  have hdz_pos : 0 < ‖(r : ℂ) - z‖ := norm_pos_iff.mpr hdz_ne
  have hpow_mul : ‖(r : ℂ) - z‖ ^ (-(4 : ℝ) / 3) * ‖(r : ℂ) - z‖ = ‖(r : ℂ) - z‖ ^ (-(1 : ℝ) / 3) := by
    conv_lhs => rhs; rw [← Real.rpow_one ‖(r : ℂ) - z‖]
    rw [← Real.rpow_add hdz_pos]
    congr 1; norm_num
  have hζ_diff : ‖(1 + ζ z) ^ (-(4 : ℂ) / 3) - 1‖ ≤ 11 * (50 / (3 * r)) * ‖(r : ℂ) - z‖ := by
    have h1 := cpow_neg_four_thirds_sub_one_le (by linarith : ‖ζ z‖ ≤ 1 / 2)
    have h2 : 11 * ‖ζ z‖ ≤ 11 * ((50 / (3 * r)) * ‖(r : ℂ) - z‖) := by linarith
    linarith
  have h1ζ_norm : ‖(1 + ζ z) ^ (-(4 : ℂ) / 3)‖ ≤ 3 := by
    have h1 := cpow_neg_four_thirds_sub_one_le (by linarith : ‖ζ z‖ ≤ 1 / 2)
    have h2 : ‖(1 + ζ z) ^ (-(4 : ℂ) / 3)‖ - ‖(1 : ℂ)‖ ≤ ‖(1 + ζ z) ^ (-(4 : ℂ) / 3) - 1‖ :=
      norm_sub_norm_le _ _
    simp only [norm_one] at h2
    linarith
  have hT1 : ‖(r : ℂ) * ((3 * r : ℝ) : ℂ) ^ (-(4 : ℂ) / 3) * ((r : ℂ) - z) ^ (-(4 : ℂ) / 3) *
      ((1 + ζ z) ^ (-(4 : ℂ) / 3) - 1)‖ ≤
      11 * (50 / (3 * r)) * (r * (3 * r) ^ (-(4 : ℝ) / 3)) * ‖(r : ℂ) - z‖ ^ (-(1 : ℝ) / 3) := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr_pos),
      hnorm_3r, hnorm_dz43]
    calc r * (3 * r) ^ (-(4 : ℝ) / 3) * ‖(r : ℂ) - z‖ ^ (-(4 : ℝ) / 3) *
            ‖(1 + ζ z) ^ (-(4 : ℂ) / 3) - 1‖
        ≤ r * (3 * r) ^ (-(4 : ℝ) / 3) * ‖(r : ℂ) - z‖ ^ (-(4 : ℝ) / 3) *
            (11 * (50 / (3 * r)) * ‖(r : ℂ) - z‖) :=
          mul_le_mul_of_nonneg_left hζ_diff (by positivity)
      _ = 11 * (50 / (3 * r)) * (r * (3 * r) ^ (-(4 : ℝ) / 3)) *
            (‖(r : ℂ) - z‖ ^ (-(4 : ℝ) / 3) * ‖(r : ℂ) - z‖) := by ring
      _ = 11 * (50 / (3 * r)) * (r * (3 * r) ^ (-(4 : ℝ) / 3)) *
            ‖(r : ℂ) - z‖ ^ (-(1 : ℝ) / 3) := by rw [hpow_mul]
  have hT2 : ‖((3 * r : ℝ) : ℂ) ^ (-(4 : ℂ) / 3) * ((r : ℂ) - z) * ((r : ℂ) - z) ^ (-(4 : ℂ) / 3) *
      (1 + ζ z) ^ (-(4 : ℂ) / 3)‖ ≤
      3 * (3 * r) ^ (-(4 : ℝ) / 3) * ‖(r : ℂ) - z‖ ^ (-(1 : ℝ) / 3) := by
    rw [norm_mul, norm_mul, norm_mul, hnorm_3r, hnorm_dz43]
    calc (3 * r) ^ (-(4 : ℝ) / 3) * ‖(r : ℂ) - z‖ * ‖(r : ℂ) - z‖ ^ (-(4 : ℝ) / 3) *
            ‖(1 + ζ z) ^ (-(4 : ℂ) / 3)‖
        ≤ (3 * r) ^ (-(4 : ℝ) / 3) * ‖(r : ℂ) - z‖ * ‖(r : ℂ) - z‖ ^ (-(4 : ℝ) / 3) * 3 :=
          mul_le_mul_of_nonneg_left h1ζ_norm (by positivity)
      _ = 3 * (3 * r) ^ (-(4 : ℝ) / 3) * (‖(r : ℂ) - z‖ ^ (-(4 : ℝ) / 3) * ‖(r : ℂ) - z‖) := by ring
      _ = 3 * (3 * r) ^ (-(4 : ℝ) / 3) * ‖(r : ℂ) - z‖ ^ (-(1 : ℝ) / 3) := by rw [hpow_mul]
  have htri1 := norm_sub_le (1 + ((r : ℂ) * ((3 * r : ℝ) : ℂ) ^ (-(4 : ℂ) / 3) *
      ((r : ℂ) - z) ^ (-(4 : ℂ) / 3) * ((1 + ζ z) ^ (-(4 : ℂ) / 3) - 1)))
    (((3 * r : ℝ) : ℂ) ^ (-(4 : ℂ) / 3) * ((r : ℂ) - z) * ((r : ℂ) - z) ^ (-(4 : ℂ) / 3) *
      (1 + ζ z) ^ (-(4 : ℂ) / 3))
  have htri2 := norm_add_le (1 : ℂ) ((r : ℂ) * ((3 * r : ℝ) : ℂ) ^ (-(4 : ℂ) / 3) *
      ((r : ℂ) - z) ^ (-(4 : ℂ) / 3) * ((1 + ζ z) ^ (-(4 : ℂ) / 3) - 1))
  simp only [norm_one] at htri2
  linarith

/-!
## Module 4: Binomial Model Series, Circle L^1 Integral Bound & Fourier Extraction
-/

noncomputable def gCoeff (r : ℝ) (n : ℕ) : ℝ :=
  Real.Gamma ((n : ℝ) + 1 / 3) /
    ((3 : ℝ) ^ ((1 : ℝ) / 3) * Real.Gamma (1 / 3) * (n.factorial : ℝ) * r ^ ((n : ℝ) + 2 / 3))

lemma gCoeff_pos {r : ℝ} (hr : 0 < r) (n : ℕ) : 0 < gCoeff r n := by
  unfold gCoeff
  have h1 : 0 < Real.Gamma ((n : ℝ) + 1 / 3) := Real.Gamma_pos_of_pos (by positivity)
  have h2 : 0 < Real.Gamma (1 / 3) := Real.Gamma_pos_of_pos (by norm_num)
  have h3 : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  positivity

lemma gCoeff_zero {r : ℝ} (hr : 0 < r) :
    gCoeff r 0 = ((3 : ℝ) ^ ((1 : ℝ) / 3) * r ^ ((2 : ℝ) / 3))⁻¹ := by
  unfold gCoeff
  have hG : Real.Gamma (1 / 3) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos (by norm_num))
  simp only [Nat.cast_zero, zero_add, Nat.factorial_zero, Nat.cast_one, mul_one]
  field_simp [hG]

lemma gCoeff_succ {r : ℝ} (hr : 0 < r) (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) * gCoeff r (n + 1) = ((n : ℝ) + 1 / 3) / r * gCoeff r n := by
  unfold gCoeff
  have hG1 : Real.Gamma (((n + 1 : ℕ) : ℝ) + 1 / 3) =
      ((n : ℝ) + 1 / 3) * Real.Gamma ((n : ℝ) + 1 / 3) := by
    have : ((n + 1 : ℕ) : ℝ) + 1 / 3 = ((n : ℝ) + 1 / 3) + 1 := by push_cast; ring
    rw [this, Real.Gamma_add_one (by positivity)]
  have hr1 : r ^ (((n + 1 : ℕ) : ℝ) + 2 / 3) = r * r ^ ((n : ℝ) + 2 / 3) := by
    have : ((n + 1 : ℕ) : ℝ) + 2 / 3 = ((n : ℝ) + 2 / 3) + 1 := by push_cast; ring
    rw [this, Real.rpow_add hr, Real.rpow_one]; ring
  have hfac : ((n + 1).factorial : ℝ) = ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  rw [hG1, hr1, hfac]
  have hne1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hne2 : (3 : ℝ) ^ ((1 : ℝ) / 3) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos (by norm_num) _)
  have hne3 : Real.Gamma (1 / 3) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos (by norm_num))
  have hne4 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hne5 : r ^ ((n : ℝ) + 2 / 3) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hr _)
  have hne6 : r ≠ 0 := ne_of_gt hr
  field_simp [hne1, hne2, hne3, hne4, hne5, hne6]

lemma gCoeff_le_geom {r : ℝ} (hr : 0 < r) (n : ℕ) :
    gCoeff r n ≤ gCoeff r 0 * (r⁻¹) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hrec := gCoeff_succ hr k
    have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hratio : ((k : ℝ) + 1 / 3) / ((k + 1 : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one hk1]; push_cast; linarith
    have hstep : gCoeff r (k + 1) ≤ r⁻¹ * gCoeff r k := by
      have : gCoeff r (k + 1) = (((k : ℝ) + 1 / 3) / ((k + 1 : ℕ) : ℝ)) * (r⁻¹ * gCoeff r k) := by
        field_simp [ne_of_gt hk1, ne_of_gt hr] at hrec ⊢
        linarith
      rw [this]
      exact mul_le_of_le_one_left (by positivity [gCoeff_pos hr k]) hratio
    calc gCoeff r (k + 1) ≤ r⁻¹ * gCoeff r k := hstep
      _ ≤ r⁻¹ * (gCoeff r 0 * (r⁻¹) ^ k) := mul_le_mul_of_nonneg_left ih (by positivity)
      _ = gCoeff r 0 * (r⁻¹) ^ (k + 1) := by rw [pow_succ']; ring

lemma summable_gCoeff {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : ‖z‖ < r) :
    Summable (fun n : ℕ => ‖(gCoeff r n : ℂ) * z ^ n‖) ∧
    Summable (fun n : ℕ => ‖((n + 1 : ℕ) : ℂ) * (gCoeff r (n + 1) : ℂ) * z ^ n‖) := by
  have hq_nn : 0 ≤ ‖z‖ / r := by positivity
  have hq_lt : ‖z‖ / r < 1 := (div_lt_one hr).mpr hz
  have hgeom : Summable (fun n : ℕ => (‖z‖ / r) ^ n) := summable_geometric_of_lt_one hq_nn hq_lt
  have h1 : Summable (fun n : ℕ => ‖(gCoeff r n : ℂ) * z ^ n‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
      (hgeom.mul_left (gCoeff r 0))
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (le_of_lt (gCoeff_pos hr n))]
    calc gCoeff r n * ‖z‖ ^ n ≤ (gCoeff r 0 * (r⁻¹) ^ n) * ‖z‖ ^ n :=
          mul_le_mul_of_nonneg_right (gCoeff_le_geom hr n) (pow_nonneg (norm_nonneg z) n)
      _ = gCoeff r 0 * (‖z‖ / r) ^ n := by rw [div_eq_mul_inv, mul_pow]; ring
  have h2 : Summable (fun n : ℕ => ‖((n + 1 : ℕ) : ℂ) * (gCoeff r (n + 1) : ℂ) * z ^ n‖) := by
    have hq' : ∃ ρ : ℝ, ‖z‖ / r < ρ ∧ ρ < 1 := exists_between hq_lt
    rcases hq' with ⟨ρ, hρ_gt, hρ_lt⟩
    have hρ_pos : 0 < ρ := lt_of_le_of_lt hq_nn hρ_gt
    have hratio_lt : (‖z‖ / r) / ρ < 1 := (div_lt_one hρ_pos).mpr hρ_gt
    -- (n + 1) * (‖z‖ / r)^n is bounded by C * ρ^n since (n + 1) * ((‖z‖ / r)/ρ)^n → 0
    have hlim : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * ((‖z‖ / r) / ρ) ^ n) atTop (𝓝 0) := by
      have h0 := tendsto_pow_const_mul_const_pow_of_lt_one 1 (by positivity) hratio_lt
      have h1' : Tendsto (fun n : ℕ => (1 : ℝ) * ((‖z‖ / r) / ρ) ^ n) atTop (𝓝 0) := by
        simpa using tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hratio_lt
      have hsum := h0.add h1'
      simp only [add_zero, pow_one, one_mul] at hsum
      refine hsum.congr fun n => ?_; push_cast; ring
    have hbdd : ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) * ((‖z‖ / r) / ρ) ^ n ≤ K := by
      rcases (Metric.tendsto_atTop.mp hlim 1 (by norm_num)) with ⟨N, hN⟩
      let gfn : ℕ → ℝ := fun n => ((n + 1 : ℕ) : ℝ) * ((‖z‖ / r) / ρ) ^ n
      let S := (Finset.range (N + 1)).image gfn
      have hS_ne : S.Nonempty := ⟨gfn 0, Finset.mem_image_of_mem gfn (Finset.mem_range.mpr (Nat.zero_lt_succ N))⟩
      refine ⟨max 1 (S.sup' hS_ne id),
        le_trans (by norm_num) (le_max_left _ _), fun n => ?_⟩
      by_cases hn : n ≤ N
      · exact le_trans (Finset.le_sup' id (Finset.mem_image_of_mem gfn (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))))
          (le_max_right _ _)
      · have hlt := hN n (by omega)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
        exact le_trans (le_of_lt hlt) (le_max_left _ _)
    rcases hbdd with ⟨K, hK_nn, hK⟩
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
      ((summable_geometric_of_lt_one (le_of_lt hρ_pos) hρ_lt).mul_left (gCoeff r 0 * r⁻¹ * K))
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_real,
      Real.norm_of_nonneg (le_of_lt (gCoeff_pos hr (n + 1)))]
    have hg := gCoeff_le_geom hr (n + 1)
    calc ((n + 1 : ℕ) : ℝ) * gCoeff r (n + 1) * ‖z‖ ^ n
        ≤ ((n + 1 : ℕ) : ℝ) * (gCoeff r 0 * (r⁻¹) ^ (n + 1)) * ‖z‖ ^ n :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg (by positivity)) (by positivity)
      _ = gCoeff r 0 * r⁻¹ * (((n + 1 : ℕ) : ℝ) * ((‖z‖ / r) / ρ) ^ n) * ρ ^ n := by
          rw [pow_succ', div_eq_mul_inv, div_eq_mul_inv, mul_pow, mul_pow, inv_pow, inv_pow]
          field_simp [ne_of_gt hρ_pos, ne_of_gt hr]
      _ ≤ gCoeff r 0 * r⁻¹ * K * ρ ^ n := by
          have h1' := mul_le_mul_of_nonneg_left (hK n)
            (show 0 ≤ gCoeff r 0 * r⁻¹ by have := gCoeff_pos hr 0; positivity)
          exact mul_le_mul_of_nonneg_right h1' (by positivity)
      _ = gCoeff r 0 * r⁻¹ * K * ρ ^ n := rfl
  exact ⟨h1, h2⟩

noncomputable def Gcomp (r : ℝ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, (gCoeff r n : ℂ) * z ^ n

noncomputable def GcompDeriv (r : ℝ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) * (gCoeff r (n + 1) : ℂ) * z ^ n

lemma Gcomp_hasDerivAt {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : ‖z‖ < r) :
    HasDerivAt (Gcomp r) (GcompDeriv r z) z := by
  obtain ⟨R, hzR, hRr⟩ := exists_between hz
  have hR_pos : 0 < R := lt_of_le_of_lt (norm_nonneg z) hzR
  have hsum_R := (summable_gCoeff hr (z := (R : ℂ)) (by
    rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt hR_pos)]; exact hRr)).2
  have hsum0 : Summable (fun n : ℕ => (gCoeff r n : ℂ) * (0 : ℂ) ^ n) :=
    ((summable_gCoeff hr (z := 0) (by simpa using hr)).1).of_norm
  have hu_sum : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * gCoeff r (n + 1) * R ^ n) := by
    refine hsum_R.congr fun n => ?_
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg (le_of_lt (gCoeff_pos hr (n + 1))),
      Real.norm_of_nonneg (le_of_lt hR_pos)]
  let g : ℕ → ℂ → ℂ := fun n w => (gCoeff r n : ℂ) * w ^ n
  let g' : ℕ → ℂ → ℂ := fun n w => match n with
    | 0 => 0
    | k + 1 => ((k + 1 : ℕ) : ℂ) * (gCoeff r (k + 1) : ℂ) * w ^ k
  let u : ℕ → ℝ := fun n => match n with
    | 0 => 0
    | k + 1 => ((k + 1 : ℕ) : ℝ) * gCoeff r (k + 1) * R ^ k
  have hu_sum' : Summable u := by
    rw [← summable_nat_add_iff 1]; exact hu_sum
  have hd := hasDerivAt_tsum_of_isPreconnected (g := g) (g' := g') (u := u)
    (t := Metric.ball (0 : ℂ) R) (y₀ := (0 : ℂ)) (y := z)
    hu_sum' Metric.isOpen_ball (convex_ball 0 R).isPreconnected
    (fun n w _ => by
      cases n with
      | zero => simpa [g, g'] using hasDerivAt_const w (gCoeff r 0 : ℂ)
      | succ k =>
        have h := ((hasDerivAt_pow (k + 1) w).const_mul (gCoeff r (k + 1) : ℂ))
        apply h.congr_deriv; dsimp [g']; ring)
    (fun n w hw => by
      cases n with
      | zero => simp [g', u]
      | succ k =>
        dsimp [g', u]
        rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_real,
          Real.norm_of_nonneg (le_of_lt (gCoeff_pos hr (k + 1)))]
        have hwR : ‖w‖ ≤ R := le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hw)
        have hgp := gCoeff_pos hr (k + 1)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) hwR k) (by positivity))
    (by simp [Metric.mem_ball, hR_pos]) hsum0 (by simpa [Metric.mem_ball, dist_zero_right] using hzR)
  have htsum_eq : (∑' n, g' n z) = GcompDeriv r z := by
    have hsum_g' : Summable (fun n => g' n z) := by
      rw [← summable_nat_add_iff 1]
      exact (summable_gCoeff hr hz).2.of_norm
    rw [hsum_g'.tsum_eq_zero_add]
    simp [g', GcompDeriv]
  rw [htsum_eq] at hd
  exact hd

lemma GcompDeriv_eq_cpow {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : ‖z‖ < r) :
    GcompDeriv r z =
      (1 / 3 : ℂ) * ((3 * r : ℝ) : ℂ) ^ (-(1 : ℂ) / 3) * ((r : ℂ) - z) ^ (-(4 : ℂ) / 3) := by
  -- Step 1: Linear ODE ((r : ℂ) - w) * GcompDeriv r w = (1 / 3 : ℂ) * Gcomp r w on ‖w‖ < r
  have hodeG : ∀ w : ℂ, ‖w‖ < r → ((r : ℂ) - w) * GcompDeriv r w = (1 / 3 : ℂ) * Gcomp r w := by
    intro w hw
    have hsumG : Summable (fun n : ℕ => (gCoeff r n : ℂ) * w ^ n) := (summable_gCoeff hr hw).1.of_norm
    have hsumD : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℂ) * (gCoeff r (n + 1) : ℂ) * w ^ n) :=
      (summable_gCoeff hr hw).2.of_norm
    have hrD : (r : ℂ) * GcompDeriv r w =
        ∑' n : ℕ, (((n : ℂ) + 1 / 3) * (gCoeff r n : ℂ) * w ^ n) := by
      unfold GcompDeriv
      rw [← tsum_mul_left]
      congr 1; ext n
      have hrec := gCoeff_succ hr n
      have hrecC : ((n + 1 : ℕ) : ℂ) * (gCoeff r (n + 1) : ℂ) * (r : ℂ) =
          ((n : ℂ) + 1 / 3) * (gCoeff r n : ℂ) := by
        have hr_ne : r ≠ 0 := ne_of_gt hr
        have h1 : ((n + 1 : ℕ) : ℝ) * gCoeff r (n + 1) * r = ((n : ℝ) + 1 / 3) * gCoeff r n := by
          rw [hrec]; field_simp [hr_ne]
        have h1' := congr_arg Complex.ofReal h1
        simpa using h1'
      linear_combination w ^ n * hrecC
    have hwD : w * GcompDeriv r w = ∑' n : ℕ, ((n : ℂ) * (gCoeff r n : ℂ) * w ^ n) := by
      unfold GcompDeriv
      rw [← tsum_mul_left]
      have hsum_n : Summable (fun n : ℕ => (n : ℂ) * (gCoeff r n : ℂ) * w ^ n) := by
        rw [← summable_nat_add_iff 1]
        have := hsumD.mul_left w
        refine this.congr fun n => ?_; push_cast; ring
      rw [hsum_n.tsum_eq_zero_add]
      simp only [Nat.cast_zero, zero_mul, zero_add]
      congr 1; ext n; push_cast; ring
    have hsum_n : Summable (fun n : ℕ => (n : ℂ) * (gCoeff r n : ℂ) * w ^ n) := by
      rw [← summable_nat_add_iff 1]
      exact (hsumD.mul_left w).congr fun n => by push_cast; ring
    have hsum_lhs : Summable (fun n : ℕ => ((n : ℂ) + 1 / 3) * (gCoeff r n : ℂ) * w ^ n) := by
      refine (hsum_n.add (hsumG.mul_left (1 / 3 : ℂ))).congr fun n => ?_; ring
    calc ((r : ℂ) - w) * GcompDeriv r w
        = (r : ℂ) * GcompDeriv r w - w * GcompDeriv r w := by ring
      _ = (∑' n : ℕ, (((n : ℂ) + 1 / 3) * (gCoeff r n : ℂ) * w ^ n)) -
            (∑' n : ℕ, ((n : ℂ) * (gCoeff r n : ℂ) * w ^ n)) := by rw [hrD, hwD]
      _ = ∑' n : ℕ, ((((n : ℂ) + 1 / 3) * (gCoeff r n : ℂ) * w ^ n) -
            ((n : ℂ) * (gCoeff r n : ℂ) * w ^ n)) := (hsum_lhs.tsum_sub hsum_n).symm
      _ = ∑' n : ℕ, (1 / 3 : ℂ) * ((gCoeff r n : ℂ) * w ^ n) := by congr 1; ext n; ring
      _ = (1 / 3 : ℂ) * Gcomp r w := by rw [tsum_mul_left]; rfl
  -- Step 2: H(t) = Gcomp r (t z) * (r - t z)^(1/3) is constant on [0, 1]
  let H : ℝ → ℂ := fun t => Gcomp r ((t : ℂ) * z) * ((r : ℂ) - (t : ℂ) * z) ^ ((1 : ℂ) / 3)
  have hH_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt H 0 t := by
    intro t ht
    have htz_lt : ‖(t : ℂ) * z‖ < r := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      calc t * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg z)
        _ < r := by linarith
    have hlin : HasDerivAt (fun s : ℝ => (s : ℂ) * z) z t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const z
    have hG_d : HasDerivAt (fun s : ℝ => Gcomp r ((s : ℂ) * z)) (GcompDeriv r ((t : ℂ) * z) * z) t := by
      have h := (Gcomp_hasDerivAt hr htz_lt).comp t hlin
      exact h.congr_deriv (by ring)
    have hre : 0 < ((r : ℂ) - (t : ℂ) * z).re := by
      have : ((r : ℂ) - (t : ℂ) * z).re = r - ((t : ℂ) * z).re := by simp
      linarith [Complex.re_le_norm ((t : ℂ) * z)]
    have hne : (r : ℂ) - (t : ℂ) * z ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hre; linarith
    have hsub_d : HasDerivAt (fun s : ℝ => (r : ℂ) - (s : ℂ) * z) (-z) t := by
      simpa using (hasDerivAt_const t (r : ℂ)).fun_sub hlin
    have hcp_d : HasDerivAt (fun s : ℝ => ((r : ℂ) - (s : ℂ) * z) ^ ((1 : ℂ) / 3))
        (((1 : ℂ) / 3) * ((r : ℂ) - (t : ℂ) * z) ^ ((1 : ℂ) / 3 - 1) * (-z)) t := by
      have h := (hasDerivAt_cpow_const_re_pos hre ((1 : ℂ) / 3)).comp t hsub_d
      exact h.congr_deriv (by ring)
    have hmul := hG_d.fun_mul hcp_d
    apply hmul.congr_deriv
    have hpow_id : ((r : ℂ) - (t : ℂ) * z) ^ ((1 : ℂ) / 3) =
        ((r : ℂ) - (t : ℂ) * z) ^ ((1 : ℂ) / 3 - 1) * ((r : ℂ) - (t : ℂ) * z) := by
      conv_rhs => rhs; rw [← Complex.cpow_one ((r : ℂ) - (t : ℂ) * z)]
      rw [← Complex.cpow_add _ _ hne]
      congr 1; ring
    have hode_t := hodeG ((t : ℂ) * z) htz_lt
    rw [hpow_id]
    linear_combination z * ((r : ℂ) - (t : ℂ) * z) ^ ((1 : ℂ) / 3 - 1) * hode_t
  have hH_const : H 1 = H 0 := by
    have hftc : ∫ t in (0 : ℝ)..1, (0 : ℂ) = H 1 - H 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht => hH_deriv t (by rwa [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht))
        intervalIntegrable_const
    rw [intervalIntegral.integral_zero] at hftc
    exact sub_eq_zero.mp hftc.symm
  -- Step 3: Evaluate H 0 = ((3 * r : ℝ) : ℂ)^(-1/3) and solve for GcompDeriv r z
  have hG0 : Gcomp r 0 = (gCoeff r 0 : ℂ) := by
    unfold Gcomp
    rw [tsum_eq_single 0]
    · simp
    · intro b hb; simp [zero_pow hb]
  have hH0 : H 0 = ((3 * r : ℝ) : ℂ) ^ (-(1 : ℂ) / 3) := by
    dsimp [H]
    rw [zero_mul, sub_zero, hG0, gCoeff_zero hr]
    have h1 : (((3 : ℝ) ^ ((1 : ℝ) / 3) * r ^ ((2 : ℝ) / 3))⁻¹ : ℝ) =
        (3 * r) ^ (-(1 : ℝ) / 3) * r ^ (-(1 : ℝ) / 3) := by
      rw [Real.mul_rpow (by norm_num) (le_of_lt hr), mul_inv,
        ← Real.rpow_neg (by norm_num), ← Real.rpow_neg (le_of_lt hr)]
      rw [mul_assoc, ← Real.rpow_add hr]
      congr 2 <;> ring
    rw [h1, Complex.ofReal_mul]
    have hc1 : (((3 * r) ^ (-(1 : ℝ) / 3) : ℝ) : ℂ) = ((3 * r : ℝ) : ℂ) ^ (-(1 : ℂ) / 3) := by
      rw [Complex.ofReal_cpow (by positivity)]; push_cast; rfl
    have hc2 : ((r ^ (-(1 : ℝ) / 3) : ℝ) : ℂ) = (r : ℂ) ^ (-(1 : ℂ) / 3) := by
      rw [Complex.ofReal_cpow (le_of_lt hr)]; push_cast; rfl
    rw [hc1, hc2, mul_assoc, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (ne_of_gt hr))]
    have hz0 : -(1 : ℂ) / 3 + (1 : ℂ) / 3 = 0 := by ring
    rw [hz0, Complex.cpow_zero, mul_one]
  have hH1 : Gcomp r z * ((r : ℂ) - z) ^ ((1 : ℂ) / 3) = ((3 * r : ℝ) : ℂ) ^ (-(1 : ℂ) / 3) := by
    rw [← hH0, ← hH_const]; simp [H]
  have hdz_ne : (r : ℂ) - z ≠ 0 := by
    have hre : 0 < ((r : ℂ) - z).re := by
      have : ((r : ℂ) - z).re = r - z.re := by simp
      linarith [Complex.re_le_norm z]
    exact fun h0 => by rw [h0, Complex.zero_re] at hre; linarith
  have hG_eq : Gcomp r z = ((3 * r : ℝ) : ℂ) ^ (-(1 : ℂ) / 3) * ((r : ℂ) - z) ^ (-(1 : ℂ) / 3) := by
    have hmul := congr_arg (fun w => w * ((r : ℂ) - z) ^ (-(1 : ℂ) / 3)) hH1
    rw [mul_assoc, ← Complex.cpow_add _ _ hdz_ne] at hmul
    have hzero : (1 : ℂ) / 3 + -(1 : ℂ) / 3 = 0 := by ring
    rw [hzero, Complex.cpow_zero, mul_one] at hmul
    exact hmul
  have hode_z := hodeG z hz
  rw [hG_eq] at hode_z
  have hpow43 : ((r : ℂ) - z) ^ (-(1 : ℂ) / 3) = ((r : ℂ) - z) * ((r : ℂ) - z) ^ (-(4 : ℂ) / 3) := by
    conv_rhs => lhs; rw [← Complex.cpow_one ((r : ℂ) - z)]
    rw [← Complex.cpow_add _ _ hdz_ne]
    congr 1; ring
  apply mul_left_cancel₀ hdz_ne
  rw [hode_z, hpow43]; ring

lemma sin_ge_half_self {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) : x / 2 ≤ Real.sin x := by
  have hmono : MonotoneOn (fun t => Real.sin t - t / 2) (Icc 0 (1 / 2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
    · exact (Real.continuous_sin.sub (continuous_id.div_const 2)).continuousOn
    · exact fun t _ => ((Real.hasDerivAt_sin t).fun_sub ((hasDerivAt_id t).div_const 2)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' := interior_subset ht
      have hd : HasDerivAt (fun s => Real.sin s - s / 2) (Real.cos t - 1 / 2) t := by
        simpa only [id_eq] using (Real.hasDerivAt_sin t).fun_sub ((hasDerivAt_id t).div_const 2)
      rw [hd.deriv]
      have hcos := Real.one_sub_sq_div_two_le_cos (x := t)
      nlinarith [ht'.1, ht'.2]
  have := hmono ⟨le_rfl, by norm_num⟩ ⟨hx0, hx1⟩ hx0
  simp only [Real.sin_zero, zero_div, sub_zero] at this
  linarith

lemma circle_fourier_exp_integral (j : ℤ) :
    ∫ θ in (-Real.pi)..Real.pi, Complex.exp (((j : ℂ) * (θ : ℂ)) * Complex.I) =
      if j = 0 then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with hj
  · subst hj
    simp only [Int.cast_zero, zero_mul, Complex.exp_zero, intervalIntegral.integral_const,
      Complex.real_smul, mul_one]
    push_cast; ring
  · have hji : (j : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.mpr hj) Complex.I_ne_zero
    have hd : ∀ θ ∈ uIcc (-Real.pi) Real.pi,
        HasDerivAt (fun t : ℝ => Complex.exp (((j : ℂ) * (t : ℂ)) * Complex.I) / ((j : ℂ) * Complex.I))
          (Complex.exp (((j : ℂ) * (θ : ℂ)) * Complex.I)) θ := by
      intro θ _
      have h1 : HasDerivAt (fun t : ℝ => ((j : ℂ) * (t : ℂ)) * Complex.I) ((j : ℂ) * Complex.I) θ := by
        have h0 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 θ := Complex.ofRealCLM.hasDerivAt
        have := ((h0.const_mul (j : ℂ)).mul_const Complex.I)
        simpa using this
      have h2 := (h1.cexp).div_const ((j : ℂ) * Complex.I)
      apply h2.congr_deriv
      field_simp [hji]
    have hint : IntervalIntegrable (fun θ : ℝ => Complex.exp (((j : ℂ) * (θ : ℂ)) * Complex.I))
        MeasureTheory.volume (-Real.pi) Real.pi := by
      apply Continuous.intervalIntegrable
      exact Complex.continuous_exp.comp (((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
    have hper : Complex.exp (((j : ℂ) * (Real.pi : ℂ)) * Complex.I) =
        Complex.exp (((j : ℂ) * ((-Real.pi : ℝ) : ℂ)) * Complex.I) := by
      have hdiff : ((j : ℂ) * (Real.pi : ℂ)) * Complex.I =
          ((j : ℂ) * ((-Real.pi : ℝ) : ℂ)) * Complex.I + (j : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hper, sub_self]

lemma coeff_diff_bound {A : PowerSeries ℚ} (h0 : A.coeff 0 = 1)
    (hode : derivPS A = 1 + PowerSeries.X * A ^ 4) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, 1 ≤ n →
      |cA A n - gCoeff (radA A) n| ≤ M / ((n : ℝ) * (radA A) ^ (n - 1)) := by
  have ⟨hr_lo, hr_hi⟩ := radA_pos_and_le_one h0 hode
  set r := radA A
  have hr_pos : 0 < r := by linarith
  -- Gather near-singularity and far-from-singularity bounds
  obtain ⟨C1, hC1_nn, hR_near⟩ := near_singularity_Rderiv_bound h0 hode
  let δ1 : ℝ := r / 300
  have hδ1_pos : 0 < δ1 := by dsimp [δ1]; positivity
  have hδ1_le : δ1 ≤ 1 / 2 := by dsimp [δ1]; linarith
  have hδ1_lt_pi : δ1 < Real.pi := lt_of_le_of_lt hδ1_le (by linarith [Real.pi_gt_three])
  obtain ⟨MA, hMA_nn, hMA⟩ := region1_bound h0 hode hδ1_pos (le_of_lt hδ1_lt_pi)
  -- Define R'(z) = (1 + z * Acomp A z ^ 4) - GcompDeriv r z
  let R' : ℂ → ℂ := fun z => (1 + z * (Acomp A z) ^ 4) - GcompDeriv r z
  have hR'_eq_tsum : ∀ z : ℂ, ‖z‖ < r →
      R' z = ∑' m : ℕ, ((m + 1 : ℕ) : ℂ) * ((cA A (m + 1) - gCoeff r (m + 1)) : ℂ) * z ^ m := by
    intro z hz
    have hAd := Acomp_hasDerivAt h0 hode hz
    have hAd_tsum : HasDerivAt (Acomp A)
        (∑' m : ℕ, ((m + 1 : ℕ) : ℂ) * (cA A (m + 1) : ℂ) * z ^ m) z := by
      -- Prove via Acomp_hasDerivAt's derivative = tsum of termwise derivatives
      obtain ⟨R, hzR, hRr⟩ := exists_between hz
      have hR_pos : 0 < R := lt_of_le_of_lt (norm_nonneg z) hzR
      have hsum_R := (summable_of_lt_radA h0 hode (le_of_lt hR_pos) hRr).2
      have hsum0 : Summable (fun n : ℕ => (cA A n : ℂ) * (0 : ℂ) ^ n) := by
        refine Summable.of_norm ?_
        have := (summable_of_lt_radA h0 hode le_rfl hr_pos).1
        refine this.congr fun n => ?_
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (cA_nonneg h0 hode n),
          norm_zero]
      let g : ℕ → ℂ → ℂ := fun n w => (cA A n : ℂ) * w ^ n
      let g' : ℕ → ℂ → ℂ := fun n w => match n with
        | 0 => 0
        | k + 1 => ((k + 1 : ℕ) : ℂ) * (cA A (k + 1) : ℂ) * w ^ k
      let u : ℕ → ℝ := fun n => match n with
        | 0 => 0
        | k + 1 => ((k + 1 : ℕ) : ℝ) * cA A (k + 1) * R ^ k
      have hu_sum' : Summable u := by rw [← summable_nat_add_iff 1]; exact hsum_R
      have hd := hasDerivAt_tsum_of_isPreconnected (g := g) (g' := g') (u := u)
        (t := Metric.ball (0 : ℂ) R) (y₀ := (0 : ℂ)) (y := z)
        hu_sum' Metric.isOpen_ball (convex_ball 0 R).isPreconnected
        (fun n w _ => by
          cases n with
          | zero => simpa [g, g'] using hasDerivAt_const w (cA A 0 : ℂ)
          | succ k =>
            have h := ((hasDerivAt_pow (k + 1) w).const_mul (cA A (k + 1) : ℂ))
            apply h.congr_deriv; dsimp [g']; ring)
        (fun n w hw => by
          cases n with
          | zero => simp [g', u]
          | succ k =>
            dsimp [g', u]
            rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_real,
              Real.norm_of_nonneg (cA_nonneg h0 hode (k + 1))]
            have hwR : ‖w‖ ≤ R := le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hw)
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) hwR k)
              (by positivity [cA_nonneg h0 hode (k + 1)]))
        (by simp [Metric.mem_ball, hR_pos]) hsum0 (by simpa [Metric.mem_ball, dist_zero_right] using hzR)
      have htsum_eq : (∑' n, g' n z) = ∑' m : ℕ, ((m + 1 : ℕ) : ℂ) * (cA A (m + 1) : ℂ) * z ^ m := by
        have hsum_g' : Summable (fun n => g' n z) := by
          rw [← summable_nat_add_iff 1]
          refine Summable.of_norm ?_
          refine (summable_of_lt_radA h0 hode (norm_nonneg z) hz).2.congr fun m => ?_
          dsimp [g']
          rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_real,
            Real.norm_of_nonneg (cA_nonneg h0 hode (m + 1))]
        rw [hsum_g'.tsum_eq_zero_add]
        simp [g']
      rw [htsum_eq] at hd
      exact hd
    have hA_eq : 1 + z * (Acomp A z) ^ 4 =
        ∑' m : ℕ, ((m + 1 : ℕ) : ℂ) * (cA A (m + 1) : ℂ) * z ^ m := hAd.unique hAd_tsum
    have hsumA : Summable (fun m : ℕ => ((m + 1 : ℕ) : ℂ) * (cA A (m + 1) : ℂ) * z ^ m) := by
      refine Summable.of_norm ?_
      refine (summable_of_lt_radA h0 hode (norm_nonneg z) hz).2.congr fun m => ?_
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_real,
        Real.norm_of_nonneg (cA_nonneg h0 hode (m + 1))]
    have hsumG : Summable (fun m : ℕ => ((m + 1 : ℕ) : ℂ) * (gCoeff r (m + 1) : ℂ) * z ^ m) :=
      (summable_gCoeff hr_pos hz).2.of_norm
    dsimp [R', GcompDeriv]
    rw [hA_eq, ← hsumA.tsum_sub hsumG]
    congr 1; ext m; push_cast; ring
  -- Uniform L^1 bound on circles ρ ∈ [r - δ1, r)
  let C2 : ℝ := C1 * (r / 4) ^ (-(1 : ℝ) / 3)
  let Mout : ℝ := 1 + r * MA ^ 4 + (1 / 3) * (3 * r) ^ (-(1 : ℝ) / 3) * ((r / 4) * δ1) ^ (-(4 : ℝ) / 3)
  let Mint : ℝ := 2 * Real.pi * (Mout + 1) + 3 * C2 * Real.pi ^ ((2 : ℝ) / 3)
  have hC2_nn : 0 ≤ C2 := by dsimp [C2]; positivity
  have hMout_nn : 0 ≤ Mout := by dsimp [Mout]; positivity
  have hMint_nn : 0 ≤ Mint := by dsimp [Mint]; positivity
  have hcircle_L1 : ∀ ρ : ℝ, r - δ1 ≤ ρ → ρ < r →
      ∫ θ in (-Real.pi)..Real.pi, ‖R' ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤ Mint := by
    intro ρ hρ_lo hρ_hi
    have hρ_pos : 0 < ρ := by dsimp [δ1] at hρ_lo; linarith
    have hρ_half : r / 2 ≤ ρ := by dsimp [δ1] at hρ_lo; linarith
    have hpt_bound : ∀ θ ∈ Icc (-Real.pi) Real.pi, θ ≠ 0 →
        ‖R' ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤
          Mout + 1 + C2 * |θ| ^ (-(1 : ℝ) / 3) := by
      intro θ hθ hθ0
      set z := (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
      have hz_norm : ‖z‖ = ρ := by
        dsimp [z]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hρ_pos),
          Complex.norm_exp_ofReal_mul_I, mul_one]
      have hz_lt : ‖z‖ < r := by rw [hz_norm]; exact hρ_hi
      have hGeq := GcompDeriv_eq_cpow hr_pos hz_lt
      by_cases hsmall : |θ| ≤ δ1
      · -- Near-singularity region: |θ| ≤ δ1
        have hnear : ‖(r : ℂ) - z‖ < r / 100 := by
          have hexp_diff : ‖(1 : ℂ) - Complex.exp ((θ : ℂ) * Complex.I)‖ ≤ |θ| := by
            have hftc : ∫ s in (0 : ℝ)..θ, Complex.exp ((s : ℂ) * Complex.I) * Complex.I =
                Complex.exp ((θ : ℂ) * Complex.I) - 1 := by
              have hd : ∀ s ∈ uIcc (0 : ℝ) θ,
                  HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I))
                    (Complex.exp ((s : ℂ) * Complex.I) * Complex.I) s := by
                intro s _
                have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.I) Complex.I s := by
                  simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const Complex.I
                exact h1.cexp
              have hint : IntervalIntegrable (fun s : ℝ => Complex.exp ((s : ℂ) * Complex.I) * Complex.I)
                  MeasureTheory.volume 0 θ :=
                Continuous.intervalIntegrable
                  ((Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).mul continuous_const)
                  0 θ
              rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
              simp
            have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := θ)
              (f := fun s : ℝ => Complex.exp ((s : ℂ) * Complex.I) * Complex.I) (C := 1)
              (fun s _ => by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_I, mul_one])
            rw [hftc, sub_zero, one_mul, norm_sub_rev] at hle
            exact hle
          have hsub : (r : ℂ) - z = ((r - ρ : ℝ) : ℂ) + (ρ : ℂ) * (1 - Complex.exp ((θ : ℂ) * Complex.I)) := by
            dsimp [z]; push_cast; ring
          rw [hsub]
          calc ‖((r - ρ : ℝ) : ℂ) + (ρ : ℂ) * (1 - Complex.exp ((θ : ℂ) * Complex.I))‖
              ≤ ‖((r - ρ : ℝ) : ℂ)‖ + ‖(ρ : ℂ) * (1 - Complex.exp ((θ : ℂ) * Complex.I))‖ := norm_add_le _ _
            _ = (r - ρ) + ρ * ‖(1 : ℂ) - Complex.exp ((θ : ℂ) * Complex.I)‖ := by
                rw [norm_mul, Complex.norm_real, Complex.norm_real,
                  Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (le_of_lt hρ_pos)]
            _ ≤ δ1 + r * δ1 := by
                have h1 : ρ * ‖(1 : ℂ) - Complex.exp ((θ : ℂ) * Complex.I)‖ ≤ r * δ1 :=
                  mul_le_mul (le_of_lt hρ_hi) (le_trans hexp_diff hsmall) (norm_nonneg _) (le_of_lt hr_pos)
                linarith
            _ < r / 100 := by dsimp [δ1]; nlinarith
        have hdist_ge : (r / 4) * |θ| ≤ ‖(r : ℂ) - z‖ := by
          have him : ((r : ℂ) - z).im = -(ρ * Real.sin θ) := by
            simp [z, Complex.exp_ofReal_mul_I_im]
          have habs_sin : |θ| / 2 ≤ |Real.sin θ| := by
            rcases le_or_gt 0 θ with hge0 | hlt0
            · rw [abs_of_nonneg hge0] at hsmall ⊢
              rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hge0 (le_trans hsmall (le_of_lt hδ1_lt_pi)))]
              exact sin_ge_half_self hge0 (le_trans hsmall hδ1_le)
            · have hpos : 0 ≤ -θ := by linarith
              have hle' : -θ ≤ δ1 := by rwa [abs_of_neg hlt0] at hsmall
              rw [abs_of_neg hlt0, ← abs_neg, ← Real.sin_neg,
                abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hpos (le_trans hle' (le_of_lt hδ1_lt_pi)))]
              exact sin_ge_half_self hpos (le_trans hle' hδ1_le)
          calc (r / 4) * |θ| = (r / 2) * (|θ| / 2) := by ring
            _ ≤ ρ * |Real.sin θ| := mul_le_mul hρ_half habs_sin (by positivity) (le_of_lt hρ_pos)
            _ = |-(ρ * Real.sin θ)| := by rw [abs_neg, abs_mul, abs_of_pos hρ_pos]
            _ = |((r : ℂ) - z).im| := by rw [him]
            _ ≤ ‖(r : ℂ) - z‖ := Complex.abs_im_le_norm _
        have hR_le := hR_near z hz_lt hnear
        have hrpow_le : ‖(r : ℂ) - z‖ ^ (-(1 : ℝ) / 3) ≤ ((r / 4) * |θ|) ^ (-(1 : ℝ) / 3) :=
          Real.rpow_le_rpow_of_nonpos (mul_pos (by positivity) (abs_pos.mpr hθ0)) hdist_ge (by norm_num)
        have hrpow_split : ((r / 4) * |θ|) ^ (-(1 : ℝ) / 3) =
            (r / 4) ^ (-(1 : ℝ) / 3) * |θ| ^ (-(1 : ℝ) / 3) :=
          Real.mul_rpow (by positivity) (abs_nonneg θ)
        dsimp [R']; rw [hGeq]
        calc ‖1 + z * Acomp A z ^ 4 -
                1 / 3 * ((3 * r : ℝ) : ℂ) ^ (-(1 : ℂ) / 3) * ((r : ℂ) - z) ^ (-(4 : ℂ) / 3)‖
            ≤ 1 + C1 * ‖(r : ℂ) - z‖ ^ (-(1 : ℝ) / 3) := hR_le
          _ ≤ 1 + C1 * ((r / 4) ^ (-(1 : ℝ) / 3) * |θ| ^ (-(1 : ℝ) / 3)) := by
              rw [← hrpow_split]
              linarith [mul_le_mul_of_nonneg_left hrpow_le hC1_nn]
          _ = 1 + C2 * |θ| ^ (-(1 : ℝ) / 3) := by dsimp [C2]; ring
          _ ≤ Mout + 1 + C2 * |θ| ^ (-(1 : ℝ) / 3) := by linarith
      · -- Outer region: δ1 < |θ| ≤ π
        push Not at hsmall
        have hA_le : ‖Acomp A z‖ ≤ MA := hMA ρ ⟨le_of_lt hρ_pos, hρ_hi⟩ θ hθ (le_of_lt hsmall)
        have hdist_ge : (r / 4) * δ1 ≤ ‖(r : ℂ) - z‖ := by
          by_cases hhalf : |θ| ≤ Real.pi / 2
          · have hsin_ge : δ1 / 2 ≤ |Real.sin θ| := by
              rcases le_or_gt 0 θ with hge0 | hlt0
              · rw [abs_of_nonneg hge0] at hsmall hhalf
                have hsin_mono : Real.sin δ1 ≤ Real.sin θ :=
                  Real.sin_le_sin_of_le_of_le_pi_div_two
                    (by linarith [Real.pi_pos]) hhalf (le_of_lt hsmall)
                rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hge0 (by linarith [Real.pi_pos]))]
                exact le_trans (sin_ge_half_self (le_of_lt hδ1_pos) hδ1_le) hsin_mono
              · rw [abs_of_neg hlt0] at hsmall hhalf
                have hsin_mono : Real.sin δ1 ≤ Real.sin (-θ) :=
                  Real.sin_le_sin_of_le_of_le_pi_div_two
                    (by linarith [Real.pi_pos]) hhalf (le_of_lt hsmall)
                rw [← abs_neg, ← Real.sin_neg,
                  abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos]))]
                exact le_trans (sin_ge_half_self (le_of_lt hδ1_pos) hδ1_le) hsin_mono
            have him : ((r : ℂ) - z).im = -(ρ * Real.sin θ) := by
              simp [z, Complex.exp_ofReal_mul_I_im]
            calc (r / 4) * δ1 = (r / 2) * (δ1 / 2) := by ring
              _ ≤ ρ * |Real.sin θ| := mul_le_mul hρ_half hsin_ge (by positivity) (le_of_lt hρ_pos)
              _ = |-(ρ * Real.sin θ)| := by rw [abs_neg, abs_mul, abs_of_pos hρ_pos]
              _ = |((r : ℂ) - z).im| := by rw [him]
              _ ≤ ‖(r : ℂ) - z‖ := Complex.abs_im_le_norm _
          · push Not at hhalf
            have hcos_nonpos : Real.cos θ ≤ 0 := by
              rcases le_or_gt 0 θ with hge0 | hlt0
              · rw [abs_of_nonneg hge0] at hhalf
                exact Real.cos_nonpos_of_pi_div_two_le_of_le (le_of_lt hhalf) (by linarith [hθ.2, Real.pi_pos])
              · rw [abs_of_neg hlt0] at hhalf
                rw [← Real.cos_neg]
                exact Real.cos_nonpos_of_pi_div_two_le_of_le (le_of_lt hhalf) (by linarith [hθ.1, Real.pi_pos])
            have hre : ((r : ℂ) - z).re = r - ρ * Real.cos θ := by
              simp [z, Complex.exp_ofReal_mul_I_re]
            have hre_ge : r ≤ ((r : ℂ) - z).re := by rw [hre]; nlinarith
            have h1 : (r / 4) * δ1 ≤ r := by dsimp [δ1]; nlinarith
            exact le_trans h1 (le_trans hre_ge (Complex.re_le_norm _))
        have hdz_ne : (r : ℂ) - z ≠ 0 := by
          intro h0; rw [h0, norm_zero] at hdist_ge; linarith [mul_pos (by positivity : 0 < r / 4) hδ1_pos]
        have hG_norm : ‖GcompDeriv r z‖ ≤
            (1 / 3) * (3 * r) ^ (-(1 : ℝ) / 3) * ((r / 4) * δ1) ^ (-(4 : ℝ) / 3) := by
          rw [hGeq, norm_mul, norm_mul]
          have h13 : ‖(1 / 3 : ℂ)‖ = 1 / 3 := by norm_num
          have h3r_n : ‖((3 * r : ℝ) : ℂ) ^ (-(1 : ℂ) / 3)‖ = (3 * r) ^ (-(1 : ℝ) / 3) := by
            have hcast : (-(1 : ℂ) / 3) = ((-(1 : ℝ) / 3 : ℝ) : ℂ) := by push_cast; ring
            rw [hcast, norm_cpow_ofReal (Complex.ofReal_ne_zero.mpr (by positivity)),
              Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          have hdz_n : ‖((r : ℂ) - z) ^ (-(4 : ℂ) / 3)‖ = ‖(r : ℂ) - z‖ ^ (-(4 : ℝ) / 3) := by
            have hcast : (-(4 : ℂ) / 3) = ((-(4 : ℝ) / 3 : ℝ) : ℂ) := by push_cast; ring
            rw [hcast, norm_cpow_ofReal hdz_ne]
          rw [h13, h3r_n, hdz_n]
          have hrp := Real.rpow_le_rpow_of_nonpos (by positivity) hdist_ge (by norm_num : -(4 : ℝ) / 3 ≤ 0)
          exact mul_le_mul_of_nonneg_left hrp (by positivity)
        have hA_term : ‖1 + z * Acomp A z ^ 4‖ ≤ 1 + r * MA ^ 4 := by
          calc ‖1 + z * Acomp A z ^ 4‖ ≤ ‖(1 : ℂ)‖ + ‖z * Acomp A z ^ 4‖ := norm_add_le _ _
            _ = 1 + ρ * ‖Acomp A z‖ ^ 4 := by rw [norm_one, norm_mul, norm_pow, hz_norm]
            _ ≤ 1 + r * MA ^ 4 := by
                have h4 := pow_le_pow_left₀ (norm_nonneg _) hA_le 4
                have := mul_le_mul (le_of_lt hρ_hi) h4 (by positivity) (le_of_lt hr_pos)
                linarith
        dsimp [R']
        have htri := norm_sub_le (1 + z * Acomp A z ^ 4) (GcompDeriv r z)
        have hC2_term : 0 ≤ C2 * |θ| ^ (-(1 : ℝ) / 3) := by positivity
        dsimp [Mout]; linarith
    -- Integrate the pointwise bound on [-π, π]
    have hcont_R' : Continuous (fun θ : ℝ => ‖R' ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖) := by
      have hz_cont : Continuous (fun θ : ℝ => (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) :=
        continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))
      have hR'_cont : Continuous (fun θ : ℝ => R' ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) := by
        rw [continuous_iff_continuousAt]
        intro θ
        set z := (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
        have hz_lt : ‖z‖ < r := by
          dsimp [z]
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hρ_pos),
            Complex.norm_exp_ofReal_mul_I, mul_one]
          exact hρ_hi
        have hAc : ContinuousAt (Acomp A) z := (Acomp_hasDerivAt h0 hode hz_lt).continuousAt
        have hre : 0 < ((r : ℂ) - z).re := by
          have : ((r : ℂ) - z).re = r - z.re := by simp
          linarith [Complex.re_le_norm z]
        have hGc : ContinuousAt (GcompDeriv r) z := by
          have hev : ∀ᶠ w in 𝓝 z, GcompDeriv r w =
              (1 / 3 : ℂ) * ((3 * r : ℝ) : ℂ) ^ (-(1 : ℂ) / 3) * ((r : ℂ) - w) ^ (-(4 : ℂ) / 3) := by
            filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hz_lt] with w hw
            exact GcompDeriv_eq_cpow hr_pos hw
          refine ContinuousAt.congr ?_ (hev.mono fun _ h => h.symm)
          exact (continuousAt_const.mul
            (((hasDerivAt_cpow_const_re_pos hre (-(4 : ℂ) / 3)).continuousAt).comp
              (continuousAt_const.sub continuousAt_id)))
        have h1 : ContinuousAt R' z :=
          (continuousAt_const.add (continuousAt_id.mul (hAc.pow 4))).sub hGc
        exact ContinuousAt.comp (g := R')
          (f := fun s : ℝ => (ρ : ℂ) * Complex.exp ((s : ℂ) * Complex.I))
          h1 hz_cont.continuousAt
      exact hR'_cont.norm
    have hint_pos : IntervalIntegrable (fun θ : ℝ => θ ^ (-(1 : ℝ) / 3))
        MeasureTheory.volume 0 Real.pi :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have hint_r : IntervalIntegrable (fun θ : ℝ => |θ| ^ (-(1 : ℝ) / 3))
        MeasureTheory.volume 0 Real.pi := by
      refine hint_pos.congr_ae ?_
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc] with θ hθ
      rw [uIoc_of_le (le_of_lt Real.pi_pos)] at hθ
      rw [abs_of_nonneg (le_of_lt hθ.1)]
    have hint_l : IntervalIntegrable (fun θ : ℝ => |θ| ^ (-(1 : ℝ) / 3))
        MeasureTheory.volume (-Real.pi) 0 := by
      constructor
      · have hIoo : MeasureTheory.IntegrableOn (fun θ : ℝ => |θ| ^ (-(1 : ℝ) / 3))
            (Ioo (0 : ℝ) Real.pi) MeasureTheory.volume :=
          hint_r.1.mono_set Set.Ioo_subset_Ioc_self
        have hmp := MeasureTheory.Measure.measurePreserving_neg (MeasureTheory.volume : MeasureTheory.Measure ℝ)
        have hcomp := (hmp.integrableOn_comp_preimage (MeasurableEquiv.neg ℝ).measurableEmbedding
          (s := Ioo (0 : ℝ) Real.pi) (f := fun θ : ℝ => |θ| ^ (-(1 : ℝ) / 3))).mpr hIoo
        have hpre : (Neg.neg ⁻¹' Ioo (0 : ℝ) Real.pi) = Ioo (-Real.pi) 0 := by
          ext x; simp only [Set.mem_preimage, Set.mem_Ioo]; constructor <;> intro h <;> constructor <;> linarith
        rw [hpre] at hcomp
        have hfn : (fun θ : ℝ => |θ| ^ (-(1 : ℝ) / 3)) ∘ Neg.neg = fun θ : ℝ => |θ| ^ (-(1 : ℝ) / 3) := by
          ext θ; simp [abs_neg]
        rw [hfn] at hcomp
        exact (MeasureTheory.integrableOn_congr_set_ae MeasureTheory.Ioo_ae_eq_Ioc).mp hcomp
      · rw [Set.Ioc_eq_empty (by linarith [Real.pi_pos] : ¬(0 : ℝ) < -Real.pi)]
        exact MeasureTheory.integrableOn_empty
    have hint_abs : IntervalIntegrable (fun θ : ℝ => |θ| ^ (-(1 : ℝ) / 3))
        MeasureTheory.volume (-Real.pi) Real.pi := hint_l.trans hint_r
    have hint_rhs : IntervalIntegrable (fun θ : ℝ => Mout + 1 + C2 * |θ| ^ (-(1 : ℝ) / 3))
        MeasureTheory.volume (-Real.pi) Real.pi :=
      intervalIntegrable_const.add (hint_abs.const_mul C2)
    have hle_int : ∫ θ in (-Real.pi)..Real.pi, ‖R' ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤
        ∫ θ in (-Real.pi)..Real.pi, (Mout + 1 + C2 * |θ| ^ (-(1 : ℝ) / 3)) := by
      apply intervalIntegral.integral_mono_ae_restrict (by linarith [Real.pi_pos])
        (hcont_R'.intervalIntegrable (-Real.pi) Real.pi) hint_rhs
      have hne0_ae : ∀ᵐ θ ∂MeasureTheory.volume.restrict (Icc (-Real.pi) Real.pi), θ ≠ 0 := by
        rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
        have h0' : ∀ᵐ θ : ℝ ∂MeasureTheory.volume, θ ≠ 0 := by
          rw [MeasureTheory.ae_iff]
          have : {a : ℝ | ¬a ≠ 0} = ({0} : Set ℝ) := by ext a; simp
          rw [this, Real.volume_singleton]
        filter_upwards [h0'] with θ hθ _
        exact hθ
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc, hne0_ae] with θ hθ hθ0
      exact hpt_bound θ hθ hθ0
    have hval_abs : ∫ θ in (-Real.pi)..Real.pi, |θ| ^ (-(1 : ℝ) / 3) =
        3 * Real.pi ^ ((2 : ℝ) / 3) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals hint_l hint_r]
      have hright : ∫ θ in (0 : ℝ)..Real.pi, |θ| ^ (-(1 : ℝ) / 3) =
          (3 / 2 : ℝ) * Real.pi ^ ((2 : ℝ) / 3) := by
        have heq : ∫ θ in (0 : ℝ)..Real.pi, |θ| ^ (-(1 : ℝ) / 3) =
            ∫ θ in (0 : ℝ)..Real.pi, θ ^ (-(1 : ℝ) / 3) := by
          apply intervalIntegral.integral_congr_ae
          filter_upwards with θ hθ
          rw [uIoc_of_le (le_of_lt Real.pi_pos)] at hθ
          rw [abs_of_nonneg (le_of_lt hθ.1)]
        rw [heq, integral_rpow (Or.inl (by norm_num))]
        have h0 : (0 : ℝ) ^ (-(1 : ℝ) / 3 + 1) = 0 := Real.zero_rpow (by norm_num)
        rw [h0, sub_zero]
        have h23 : -(1 : ℝ) / 3 + 1 = 2 / 3 := by norm_num
        rw [h23]; ring
      have hleft : ∫ θ in (-Real.pi)..0, |θ| ^ (-(1 : ℝ) / 3) =
          ∫ θ in (0 : ℝ)..Real.pi, |θ| ^ (-(1 : ℝ) / 3) := by
        have := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := Real.pi)
          (f := fun θ : ℝ => |θ| ^ (-(1 : ℝ) / 3))
        simp only [neg_zero, abs_neg] at this
        exact this.symm
      rw [hleft, hright]; ring
    have hrhs_val : ∫ θ in (-Real.pi)..Real.pi, (Mout + 1 + C2 * |θ| ^ (-(1 : ℝ) / 3)) = Mint := by
      rw [intervalIntegral.integral_add intervalIntegrable_const (hint_abs.const_mul C2),
        intervalIntegral.integral_const, smul_eq_mul,
        intervalIntegral.integral_const_mul, hval_abs]
      dsimp [Mint]; ring
    linarith
  -- Step 2: Fourier extraction of n-th coefficient on circles ρ ∈ [r - δ1, r), then ρ → r⁻
  refine ⟨Mint / (2 * Real.pi), by positivity, ?_⟩
  intro n hn
  set k := n - 1
  have hk_succ : k + 1 = n := Nat.sub_add_cancel hn
  have hρ_bound : ∀ ρ : ℝ, r - δ1 ≤ ρ → ρ < r →
      (2 * Real.pi) * ((n : ℝ) * |cA A n - gCoeff r n|) * ρ ^ k ≤ Mint := by
    intro ρ hρ_lo hρ_hi
    have hρ_pos : 0 < ρ := by dsimp [δ1] at hρ_lo; linarith
    let d : ℕ → ℂ := fun m => ((m + 1 : ℕ) : ℂ) * ((cA A (m + 1) - gCoeff r (m + 1)) : ℂ)
    have hsum_d : Summable (fun m : ℕ => ‖d m‖ * ρ ^ m) := by
      have hA := (summable_of_lt_radA h0 hode (le_of_lt hρ_pos) hρ_hi).2
      have hG := (summable_gCoeff hr_pos (z := (ρ : ℂ)) (by
        rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt hρ_pos)]; exact hρ_hi)).2
      refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => ?_) (hA.add hG)
      dsimp [d]
      rw [norm_mul, Complex.norm_natCast, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have htri : |cA A (m + 1) - gCoeff r (m + 1)| ≤ cA A (m + 1) + gCoeff r (m + 1) := by
        calc |cA A (m + 1) - gCoeff r (m + 1)|
            ≤ |cA A (m + 1)| + |gCoeff r (m + 1)| := abs_sub _ _
          _ = cA A (m + 1) + gCoeff r (m + 1) := by
              rw [abs_of_nonneg (cA_nonneg h0 hode (m + 1)), abs_of_pos (gCoeff_pos hr_pos (m + 1))]
      have hG_eq : ‖((m + 1 : ℕ) : ℂ) * (gCoeff r (m + 1) : ℂ) * (ρ : ℂ) ^ m‖ =
          ((m + 1 : ℕ) : ℝ) * gCoeff r (m + 1) * ρ ^ m := by
        rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_real,
          Complex.norm_real, Real.norm_of_nonneg (le_of_lt (gCoeff_pos hr_pos (m + 1))),
          Real.norm_of_nonneg (le_of_lt hρ_pos)]
      rw [hG_eq]
      have h1 := mul_le_mul_of_nonneg_left htri (by positivity : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ))
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ ρ ^ m)
      linarith
    -- Integral identity: ∫_{-π}^π R'(ρ e^{iθ}) e^{-i k θ} dθ = 2π d_k ρ^k
    have hfour_eq :
        ∫ θ in (-Real.pi)..Real.pi,
          R' ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            Complex.exp (-((k : ℂ) * (θ : ℂ)) * Complex.I) =
        (2 * Real.pi : ℂ) * d k * (ρ : ℂ) ^ k := by
      -- Prove norm of difference ≤ (2π) * tail(N) for all N > k, then let N → ∞
      have hdiff_le : ∀ N : ℕ, k < N →
          ‖(∫ θ in (-Real.pi)..Real.pi,
              R' ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
                Complex.exp (-((k : ℂ) * (θ : ℂ)) * Complex.I)) -
            (2 * Real.pi : ℂ) * d k * (ρ : ℂ) ^ k‖ ≤
          (∑' m : ℕ, ‖d (m + N)‖ * ρ ^ (m + N)) * (2 * Real.pi) := by
        intro N hN
        let f : ℕ → ℝ → ℂ := fun m θ =>
          d m * (ρ : ℂ) ^ m * Complex.exp (((((m : ℤ) - (k : ℤ)) : ℂ) * (θ : ℂ)) * Complex.I)
        have hfin_int : ∫ θ in (-Real.pi)..Real.pi, (∑ m ∈ Finset.range N, f m θ) =
            (2 * Real.pi : ℂ) * d k * (ρ : ℂ) ^ k := by
          rw [intervalIntegral.integral_finsetSum]
          · rw [Finset.sum_eq_single k]
            · dsimp [f]
              rw [intervalIntegral.integral_const_mul]
              simp only [sub_self, zero_mul, Complex.exp_zero, intervalIntegral.integral_const,
                Complex.real_smul, mul_one]
              push_cast; ring
            · intro m _ hmk
              dsimp [f]
              rw [intervalIntegral.integral_const_mul]
              have hne : (m : ℤ) - (k : ℤ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hmk)
              have h0' := circle_fourier_exp_integral ((m : ℤ) - (k : ℤ))
              rw [if_neg hne] at h0'
              simp only [Int.cast_sub] at h0'
              rw [h0', mul_zero]
            · intro hk_not; exact absurd (Finset.mem_range.mpr hN) hk_not
          · intro m _
            apply Continuous.intervalIntegrable
            exact continuous_const.mul (Complex.continuous_exp.comp
              ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))
        have hcont_full : IntervalIntegrable (fun θ : ℝ =>
            R' ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
              Complex.exp (-((k : ℂ) * (θ : ℂ)) * Complex.I))
            MeasureTheory.volume (-Real.pi) Real.pi := by
          apply Continuous.intervalIntegrable
          have hz_cont : Continuous (fun θ : ℝ => (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) :=
            continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))
          have hR'_cont : Continuous (fun θ : ℝ => R' ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) := by
            rw [continuous_iff_continuousAt]
            intro θ
            set z := (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
            have hz_lt : ‖z‖ < r := by
              dsimp [z]
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hρ_pos),
                Complex.norm_exp_ofReal_mul_I, mul_one]
              exact hρ_hi
            have hAc : ContinuousAt (Acomp A) z := (Acomp_hasDerivAt h0 hode hz_lt).continuousAt
            have hre : 0 < ((r : ℂ) - z).re := by
              have : ((r : ℂ) - z).re = r - z.re := by simp
              linarith [Complex.re_le_norm z]
            have hGc : ContinuousAt (GcompDeriv r) z := by
              have hev : ∀ᶠ w in 𝓝 z, GcompDeriv r w =
                  (1 / 3 : ℂ) * ((3 * r : ℝ) : ℂ) ^ (-(1 : ℂ) / 3) * ((r : ℂ) - w) ^ (-(4 : ℂ) / 3) := by
                filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hz_lt] with w hw
                exact GcompDeriv_eq_cpow hr_pos hw
              refine ContinuousAt.congr ?_ (hev.mono fun _ h => h.symm)
              exact (continuousAt_const.mul
                (((hasDerivAt_cpow_const_re_pos hre (-(4 : ℂ) / 3)).continuousAt).comp
                  (continuousAt_const.sub continuousAt_id)))
            exact ContinuousAt.comp (g := R')
              (f := fun s : ℝ => (ρ : ℂ) * Complex.exp ((s : ℂ) * Complex.I))
              ((continuousAt_const.add (continuousAt_id.mul (hAc.pow 4))).sub hGc)
              hz_cont.continuousAt
          exact hR'_cont.mul (Complex.continuous_exp.comp
            ((continuous_const.mul Complex.continuous_ofReal).neg.mul continuous_const))
        have hcont_fin : IntervalIntegrable (fun θ : ℝ => ∑ m ∈ Finset.range N, f m θ)
            MeasureTheory.volume (-Real.pi) Real.pi := by
          apply Continuous.intervalIntegrable
          exact continuous_finsetSum _ fun m _ => continuous_const.mul (Complex.continuous_exp.comp
            ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))
        rw [← hfin_int, ← intervalIntegral.integral_sub hcont_full hcont_fin]
        have hpt_tail : ∀ θ ∈ uIoc (-Real.pi) Real.pi,
            ‖R' ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
                Complex.exp (-((k : ℂ) * (θ : ℂ)) * Complex.I) -
              ∑ m ∈ Finset.range N, f m θ‖ ≤ ∑' m : ℕ, ‖d (m + N)‖ * ρ ^ (m + N) := by
          intro θ _
          set z := (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
          have hz_lt : ‖z‖ < r := by
            dsimp [z]
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hρ_pos),
              Complex.norm_exp_ofReal_mul_I, mul_one]
            exact hρ_hi
          have hterm_eq : ∀ m : ℕ,
              d m * z ^ m * Complex.exp (-((k : ℂ) * (θ : ℂ)) * Complex.I) = f m θ := by
            intro m
            dsimp [z, f]
            rw [mul_pow, ← Complex.exp_nat_mul]
            have hexp : Complex.exp ((m : ℂ) * ((θ : ℂ) * Complex.I)) *
                Complex.exp (-((k : ℂ) * (θ : ℂ)) * Complex.I) =
                Complex.exp (((((m : ℤ) - (k : ℤ)) : ℂ) * (θ : ℂ)) * Complex.I) := by
              rw [← Complex.exp_add]; congr 1; push_cast; ring
            linear_combination d m * (ρ : ℂ) ^ m * hexp
          have hfnorm : ∀ m : ℕ, ‖f m θ‖ = ‖d m‖ * ρ ^ m := by
            intro m
            dsimp [f]
            rw [norm_mul, norm_mul, norm_pow, Complex.norm_real,
              Real.norm_of_nonneg (le_of_lt hρ_pos)]
            have hexp1 : ‖Complex.exp (((((m : ℤ) - (k : ℤ)) : ℂ) * (θ : ℂ)) * Complex.I)‖ = 1 := by
              convert Complex.norm_exp_ofReal_mul_I ((((m : ℝ) - (k : ℝ)) * θ)) using 2
              push_cast; ring
            rw [hexp1, mul_one]
          have hsum_f_norm : Summable (fun m : ℕ => ‖f m θ‖) :=
            hsum_d.congr (fun m => (hfnorm m).symm)
          have hsum_f : Summable (fun m : ℕ => f m θ) := hsum_f_norm.of_norm
          have hfull_eq : R' z * Complex.exp (-((k : ℂ) * (θ : ℂ)) * Complex.I) = ∑' m : ℕ, f m θ := by
            rw [hR'_eq_tsum z hz_lt, ← tsum_mul_right]
            congr 1; ext m; exact hterm_eq m
          rw [hfull_eq, ← hsum_f.sum_add_tsum_nat_add N, add_sub_cancel_left]
          have hsum_shift : Summable (fun m : ℕ => ‖f (m + N) θ‖) :=
            (summable_nat_add_iff (f := fun m : ℕ => ‖f m θ‖) N).mpr hsum_f_norm
          calc ‖∑' m : ℕ, f (m + N) θ‖
              ≤ ∑' m : ℕ, ‖f (m + N) θ‖ := norm_tsum_le_tsum_norm hsum_shift
            _ = ∑' m : ℕ, ‖d (m + N)‖ * ρ ^ (m + N) := tsum_congr fun m => hfnorm (m + N)
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const hpt_tail
        have hpi2 : |Real.pi - -Real.pi| = 2 * Real.pi := by
          rw [sub_neg_eq_add, abs_of_pos (by linarith [Real.pi_pos])]; ring
        rwa [hpi2] at hle
      have htail_lim : Tendsto (fun N : ℕ => (∑' m : ℕ, ‖d (m + N)‖ * ρ ^ (m + N)) * (2 * Real.pi))
          atTop (𝓝 0) := by
        have h1 : Tendsto (fun N : ℕ => ∑' m : ℕ, ‖d (m + N)‖ * ρ ^ (m + N)) atTop (𝓝 0) := by
          have hhas := hsum_d.hasSum.tendsto_sum_nat
          have hsub := tendsto_const_nhds (x := ∑' m : ℕ, ‖d m‖ * ρ ^ m) |>.sub hhas
          rw [sub_self] at hsub
          refine hsub.congr fun N => ?_
          have := hsum_d.sum_add_tsum_nat_add N
          linarith
        simpa using h1.mul_const (2 * Real.pi)
      have hnorm0 : ‖(∫ θ in (-Real.pi)..Real.pi,
            R' ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
              Complex.exp (-((k : ℂ) * (θ : ℂ)) * Complex.I)) -
          (2 * Real.pi : ℂ) * d k * (ρ : ℂ) ^ k‖ ≤ 0 := by
        apply ge_of_tendsto htail_lim
        filter_upwards [Filter.eventually_gt_atTop k] with N hN
        exact hdiff_le N hN
      exact sub_eq_zero.mp (norm_le_zero_iff.mp hnorm0)
    -- Bound norm of RHS by Mint via hcircle_L1
    have hnorm_rhs : ‖(2 * Real.pi : ℂ) * d k * (ρ : ℂ) ^ k‖ =
        (2 * Real.pi) * ((n : ℝ) * |cA A n - gCoeff r n|) * ρ ^ k := by
      dsimp [d]
      rw [hk_succ, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow,
        Complex.norm_ofNat, Complex.norm_real, Complex.norm_natCast,
        ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt Real.pi_pos),
        Real.norm_eq_abs, Real.norm_of_nonneg (le_of_lt hρ_pos)]
    rw [← hnorm_rhs, ← hfour_eq]
    have hle1 : ‖∫ θ in (-Real.pi)..Real.pi,
          R' ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            Complex.exp (-((k : ℂ) * (θ : ℂ)) * Complex.I)‖ ≤
        ∫ θ in (-Real.pi)..Real.pi,
          ‖R' ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            Complex.exp (-((k : ℂ) * (θ : ℂ)) * Complex.I)‖ :=
      intervalIntegral.norm_integral_le_integral_norm (by linarith [Real.pi_pos])
    have heq_norm : (fun θ : ℝ => ‖R' ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
        Complex.exp (-((k : ℂ) * (θ : ℂ)) * Complex.I)‖) =
        (fun θ : ℝ => ‖R' ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖) := by
      ext θ
      rw [norm_mul]
      have hexp1 : ‖Complex.exp (-((k : ℂ) * (θ : ℂ)) * Complex.I)‖ = 1 := by
        have hcast : -((k : ℂ) * (θ : ℂ)) * Complex.I = (((-(k : ℝ) * θ : ℝ)) : ℂ) * Complex.I := by
          push_cast; ring
        rw [hcast, Complex.norm_exp_ofReal_mul_I]
      rw [hexp1, mul_one]
    rw [heq_norm] at hle1
    exact le_trans hle1 (hcircle_L1 ρ hρ_lo hρ_hi)
  -- Take ρ → r⁻
  have hlim_r : Tendsto (fun ρ : ℝ => (2 * Real.pi) * ((n : ℝ) * |cA A n - gCoeff r n|) * ρ ^ k)
      (𝓝[<] r) (𝓝 ((2 * Real.pi) * ((n : ℝ) * |cA A n - gCoeff r n|) * r ^ k)) :=
    tendsto_const_nhds.mul ((tendsto_id.mono_left nhdsWithin_le_nhds).pow k)
  have hev_r : ∀ᶠ ρ in 𝓝[<] r,
      (2 * Real.pi) * ((n : ℝ) * |cA A n - gCoeff r n|) * ρ ^ k ≤ Mint := by
    filter_upwards [Ioo_mem_nhdsLT (by dsimp [δ1]; linarith : r - δ1 < r)] with ρ hρ
    exact hρ_bound ρ (le_of_lt hρ.1) hρ.2
  have hfinal := le_of_tendsto hlim_r hev_r
  have hden_pos : 0 < (n : ℝ) * r ^ k := by
    have : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  rw [le_div_iff₀ hden_pos, le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)]
  linarith

/-!
## Module 5: Wendel's Gamma Ratio, Stirling's Formula & Main Asymptotic Theorem
-/

lemma tendsto_gamma_add_one_third :
    Tendsto (fun n : ℕ => Real.Gamma ((n : ℝ) + 1 / 3) / (Real.Gamma (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3)))
      atTop (𝓝 1) := by
  have hconv := Real.convexOn_log_Gamma
  -- For n ≥ 1: ((n : ℝ) / (n + 1/3))^(2/3) ≤ ratio ≤ 1
  have hbounds : ∀ n : ℕ, 1 ≤ n →
      ((n : ℝ) / ((n : ℝ) + 1 / 3)) ^ ((2 : ℝ) / 3) ≤
        Real.Gamma ((n : ℝ) + 1 / 3) / (Real.Gamma (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3)) ∧
      Real.Gamma ((n : ℝ) + 1 / 3) / (Real.Gamma (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3)) ≤ 1 := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hGn_pos : 0 < Real.Gamma (n : ℝ) := Real.Gamma_pos_of_pos hn_pos
    have hG13_pos : 0 < Real.Gamma ((n : ℝ) + 1 / 3) := Real.Gamma_pos_of_pos (by positivity)
    have hnp_pos : 0 < (n : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hn_pos _
    have hupper : Real.Gamma ((n : ℝ) + 1 / 3) ≤ Real.Gamma (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3) := by
      have hc := hconv.2 (show (n : ℝ) ∈ Ioi (0 : ℝ) from hn_pos)
        (show (n : ℝ) + 1 ∈ Ioi (0 : ℝ) from Set.mem_Ioi.mpr (by positivity))
        (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (2 / 3 : ℝ) + 1 / 3 = 1)
      simp only [smul_eq_mul, Function.comp_apply] at hc
      have harg : (2 / 3 : ℝ) * (n : ℝ) + (1 / 3 : ℝ) * ((n : ℝ) + 1) = (n : ℝ) + 1 / 3 := by ring
      rw [harg, Real.Gamma_add_one (ne_of_gt hn_pos),
        Real.log_mul (ne_of_gt hn_pos) (ne_of_gt hGn_pos)] at hc
      have hrhs : (2 / 3 : ℝ) * Real.log (Real.Gamma (n : ℝ)) +
          (1 / 3 : ℝ) * (Real.log (n : ℝ) + Real.log (Real.Gamma (n : ℝ))) =
          Real.log (Real.Gamma (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3)) := by
        rw [Real.log_mul (ne_of_gt hGn_pos) (ne_of_gt hnp_pos),
          Real.log_rpow hn_pos]
        ring
      rw [hrhs] at hc
      exact (Real.log_le_log_iff hG13_pos (mul_pos hGn_pos hnp_pos)).mp hc
    have hlower : ((n : ℝ) / ((n : ℝ) + 1 / 3)) ^ ((2 : ℝ) / 3) * (Real.Gamma (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3)) ≤
        Real.Gamma ((n : ℝ) + 1 / 3) := by
      have hc := hconv.2
        (show (n : ℝ) + 1 / 3 ∈ Ioi (0 : ℝ) from Set.mem_Ioi.mpr (by positivity))
        (show (n : ℝ) + 4 / 3 ∈ Ioi (0 : ℝ) from Set.mem_Ioi.mpr (by positivity))
        (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num : (1 / 3 : ℝ) + 2 / 3 = 1)
      simp only [smul_eq_mul, Function.comp_apply] at hc
      have harg : (1 / 3 : ℝ) * ((n : ℝ) + 1 / 3) + (2 / 3 : ℝ) * ((n : ℝ) + 4 / 3) = (n : ℝ) + 1 := by ring
      have h43 : (n : ℝ) + 4 / 3 = ((n : ℝ) + 1 / 3) + 1 := by ring
      rw [harg, h43, Real.Gamma_add_one (ne_of_gt hn_pos),
        Real.Gamma_add_one (by positivity),
        Real.log_mul (ne_of_gt hn_pos) (ne_of_gt hGn_pos),
        Real.log_mul (by positivity) (ne_of_gt hG13_pos)] at hc
      have hlog_lhs : Real.log (((n : ℝ) / ((n : ℝ) + 1 / 3)) ^ ((2 : ℝ) / 3) *
          (Real.Gamma (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3))) =
          Real.log (n : ℝ) + Real.log (Real.Gamma (n : ℝ)) - (2 / 3 : ℝ) * Real.log ((n : ℝ) + 1 / 3) := by
        rw [Real.log_mul (by positivity) (ne_of_gt (mul_pos hGn_pos hnp_pos)),
          Real.log_rpow (by positivity), Real.log_div (ne_of_gt hn_pos) (by positivity),
          Real.log_mul (ne_of_gt hGn_pos) (ne_of_gt hnp_pos), Real.log_rpow hn_pos]
        ring
      have hle_log : Real.log (((n : ℝ) / ((n : ℝ) + 1 / 3)) ^ ((2 : ℝ) / 3) *
          (Real.Gamma (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3))) ≤ Real.log (Real.Gamma ((n : ℝ) + 1 / 3)) := by
        rw [hlog_lhs]; linarith
      exact (Real.log_le_log_iff (by positivity) hG13_pos).mp hle_log
    exact ⟨(le_div_iff₀ (mul_pos hGn_pos hnp_pos)).mpr hlower,
      (div_le_one (mul_pos hGn_pos hnp_pos)).mpr hupper⟩
  have hlo_lim : Tendsto (fun n : ℕ => ((n : ℝ) / ((n : ℝ) + 1 / 3)) ^ ((2 : ℝ) / 3)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ => ((1 : ℝ) + (1 / 3 : ℝ) / (n : ℝ))⁻¹) atTop (𝓝 1) := by
      have hinv : Tendsto (fun n : ℕ => (1 / 3 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have hadd : Tendsto (fun n : ℕ => (1 : ℝ) + (1 / 3 : ℝ) / (n : ℝ)) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add hinv
      simpa using hadd.inv₀ (by norm_num)
    have h2 : Tendsto (fun n : ℕ => (n : ℝ) / ((n : ℝ) + 1 / 3)) atTop (𝓝 1) := by
      refine h1.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hne]
    simpa using (h2.rpow_const (p := (2 : ℝ) / 3) (Or.inl (by norm_num)))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim tendsto_const_nhds
    (by filter_upwards [Filter.eventually_ge_atTop 1] with n hn; exact (hbounds n hn).1)
    (by filter_upwards [Filter.eventually_ge_atTop 1] with n hn; exact (hbounds n hn).2)

lemma tendsto_stirling_ratio :
    Tendsto (fun n : ℕ =>
      ((n.factorial : ℝ) * Real.exp n) / ((n : ℝ) ^ ((n : ℝ) + 1 / 2) * Real.sqrt (2 * Real.pi)))
      atTop (𝓝 1) := by
  have hst := (Stirling.tendsto_stirlingSeq_sqrt_pi).div_const (Real.sqrt Real.pi)
  rw [div_self (ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos))] at hst
  refine hst.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  unfold Stirling.stirlingSeq
  have hexp_n : (Real.exp 1) ^ n = Real.exp n := by
    rw [← Real.exp_nat_mul, mul_one]
  have hrpow_n : (n : ℝ) ^ ((n : ℝ) + 1 / 2) = (n : ℝ) ^ n * Real.sqrt (n : ℝ) := by
    rw [Real.rpow_add hn_pos, Real.rpow_natCast, Real.sqrt_eq_rpow]
  have hsqrt2 : Real.sqrt (2 * (n : ℝ)) * Real.sqrt Real.pi =
      Real.sqrt (2 * Real.pi) * Real.sqrt (n : ℝ) := by
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_mul (by norm_num)]; ring
  rw [div_pow, hexp_n, hrpow_n]
  have hne1 : Real.sqrt (2 * (n : ℝ)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  have hne2 : Real.sqrt Real.pi ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)
  have hne3 : Real.sqrt (2 * Real.pi) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  have hne4 : Real.sqrt (n : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hn_pos)
  have hne5 : (n : ℝ) ^ n ≠ 0 := ne_of_gt (pow_pos hn_pos n)
  have hne6 : Real.exp n ≠ 0 := ne_of_gt (Real.exp_pos n)
  field_simp [hne1, hne2, hne3, hne4, hne5, hne6]
  rw [hsqrt2]; ring

lemma solution_proof :
    ∀ A : PowerSeries ℚ, A.coeff 0 = 1 → derivPS A = 1 + PowerSeries.X * A ^ 4 →
      ∃ r : ℝ, 0.52731343741213 ≤ r ∧ r < 0.52731343741214 ∧
        Asymptotics.IsEquivalent Filter.atTop
          (fun n : ℕ => ((n.factorial : ℚ) * A.coeff n : ℝ)) (mainTerm r) := by
  intro A h0 hode
  set r := radA A
  have ⟨hr_lo, hr_hi⟩ := radA_bounds h0 hode
  have hr_pos : 0 < r := by linarith
  refine ⟨r, hr_lo, hr_hi, ?_⟩
  have hmain_pos : ∀ n : ℕ, 1 ≤ n → 0 < mainTerm r n := by
    intro n hn
    unfold mainTerm
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hG : 0 < Real.Gamma (1 / 3) := Real.Gamma_pos_of_pos (by norm_num)
    have hpi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    positivity
  -- 1. Main model ratio: (n! * gCoeff r n) / mainTerm r n → 1
  have hg_ratio : Tendsto (fun n : ℕ => ((n.factorial : ℝ) * gCoeff r n) / mainTerm r n)
      atTop (𝓝 1) := by
    have hprod := tendsto_gamma_add_one_third.mul tendsto_stirling_ratio
    rw [mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    unfold gCoeff mainTerm
    have hfac_G : (n.factorial : ℝ) = (n : ℝ) * Real.Gamma (n : ℝ) := by
      rw [← Real.Gamma_nat_eq_factorial, Real.Gamma_add_one (ne_of_gt hn_pos)]
    have hne1 : (3 : ℝ) ^ ((1 : ℝ) / 3) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos (by norm_num) _)
    have hne2 : Real.Gamma (1 / 3) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos (by norm_num))
    have hne3 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hne4 : r ^ ((n : ℝ) + 2 / 3) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hr_pos _)
    have hne5 : (n : ℝ) ^ ((n : ℝ) - 1 / 6) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hn_pos _)
    have hne6 : Real.sqrt (2 * Real.pi) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
    have hne7 : Real.Gamma (n : ℝ) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos hn_pos)
    have hne8 : (n : ℝ) ^ ((1 : ℝ) / 3) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hn_pos _)
    have hne9 : (n : ℝ) ^ ((n : ℝ) + 1 / 2) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hn_pos _)
    have hne10 : Real.exp n ≠ 0 := ne_of_gt (Real.exp_pos n)
    have hpow_n : (n : ℝ) ^ ((n : ℝ) + 1 / 2) =
        (n : ℝ) ^ ((n : ℝ) - 1 / 6) * (n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 3) := by
      rw [eq_div_iff hne8, ← Real.rpow_add hn_pos]
      conv_rhs => rhs; rw [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hn_pos]
      congr 1; ring
    rw [hpow_n, hfac_G]
    field_simp [hne1, hne2, hne3, hne4, hne5, hne6, hne7, hne8, hne9, hne10, ne_of_gt hn_pos]
  -- 2. Error ratio: (n! * |cA A n - gCoeff r n|) / mainTerm r n → 0
  obtain ⟨M, hM_nn, hdiff⟩ := coeff_diff_bound h0 hode
  have herr_ratio : Tendsto (fun n : ℕ => ((n.factorial : ℝ) * |cA A n - gCoeff r n|) / mainTerm r n)
      atTop (𝓝 0) := by
    let K : ℝ := M * (3 : ℝ) ^ ((1 : ℝ) / 3) * Real.Gamma (1 / 3) * r ^ ((5 : ℝ) / 3)
    have hK_nn : 0 ≤ K := by
      have : 0 < Real.Gamma (1 / 3) := Real.Gamma_pos_of_pos (by norm_num)
      dsimp [K]; positivity
    have hupper_lim : Tendsto (fun n : ℕ =>
        K * (((n.factorial : ℝ) * Real.exp n) / ((n : ℝ) ^ ((n : ℝ) + 1 / 2) * Real.sqrt (2 * Real.pi))) *
          (n : ℝ) ^ (-(1 : ℝ) / 3)) atTop (𝓝 0) := by
      have hnp : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 : ℝ) / 3)) atTop (𝓝 0) := by
        have h := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop
        refine h.congr fun n => ?_
        simp only [Function.comp_apply, neg_div]
      simpa using (tendsto_const_nhds.mul tendsto_stirling_ratio).mul hnp
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_lim ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)) (le_of_lt (hmain_pos n hn))
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have h1 := hdiff n hn
      have h2 : ((n.factorial : ℝ) * |cA A n - gCoeff r n|) / mainTerm r n ≤
          ((n.factorial : ℝ) * (M / ((n : ℝ) * r ^ (n - 1)))) / mainTerm r n := by
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) (le_of_lt (hmain_pos n hn))
      refine le_trans h2 (le_of_eq ?_)
      unfold mainTerm; dsimp [K]
      have hr_pow : r ^ ((n : ℝ) + 2 / 3) = r ^ (n - 1) * r ^ ((5 : ℝ) / 3) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hr_pos]
        congr 1
        have : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by simpa using Nat.cast_sub hn
        linarith
      have hn_pow : (n : ℝ) ^ ((n : ℝ) + 1 / 2) =
          (n : ℝ) ^ ((n : ℝ) - 1 / 6) * (n : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 3) := by
        have h1 : (n : ℝ) ^ ((n : ℝ) - 1 / 6) * (n : ℝ) = (n : ℝ) ^ (((n : ℝ) - 1 / 6) + 1) := by
          conv_lhs => rhs; rw [← Real.rpow_one (n : ℝ)]
          rw [← Real.rpow_add hn_pos]
        rw [h1, ← Real.rpow_add hn_pos]
        congr 1; ring
      have hne1 : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
      have hne2 : r ^ (n - 1) ≠ 0 := ne_of_gt (pow_pos hr_pos _)
      have hne3 : (n : ℝ) ^ ((n : ℝ) - 1 / 6) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hn_pos _)
      have hne4 : Real.sqrt (2 * Real.pi) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
      have hne5 : (3 : ℝ) ^ ((1 : ℝ) / 3) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos (by norm_num) _)
      have hne6 : Real.Gamma (1 / 3) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos (by norm_num))
      have hne7 : Real.exp n ≠ 0 := ne_of_gt (Real.exp_pos n)
      have hne8 : (n : ℝ) ^ (-(1 : ℝ) / 3) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hn_pos _)
      rw [hr_pow, hn_pow]
      field_simp [hne1, hne2, hne3, hne4, hne5, hne6, hne7, hne8]
  -- 3. Combine via squeeze to get ((n! * A.coeff n : ℚ) : ℝ) / mainTerm r n → 1
  have hfull_ratio : Tendsto (fun n : ℕ => ((n.factorial : ℚ) * A.coeff n : ℝ) / mainTerm r n)
      atTop (𝓝 1) := by
    have hlo : Tendsto (fun n : ℕ => ((n.factorial : ℝ) * gCoeff r n) / mainTerm r n -
        ((n.factorial : ℝ) * |cA A n - gCoeff r n|) / mainTerm r n) atTop (𝓝 1) := by
      simpa using hg_ratio.sub herr_ratio
    have hhi : Tendsto (fun n : ℕ => ((n.factorial : ℝ) * gCoeff r n) / mainTerm r n +
        ((n.factorial : ℝ) * |cA A n - gCoeff r n|) / mainTerm r n) atTop (𝓝 1) := by
      simpa using hg_ratio.add herr_ratio
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hcast : ((n.factorial : ℚ) * A.coeff n : ℝ) = (n.factorial : ℝ) * cA A n := by
        unfold cA; push_cast; rfl
      rw [hcast, ← sub_div]
      apply div_le_div_of_nonneg_right _ (le_of_lt (hmain_pos n hn))
      have h1 : -|cA A n - gCoeff r n| ≤ cA A n - gCoeff r n := neg_abs_le _
      have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n.factorial)
      linarith
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hcast : ((n.factorial : ℚ) * A.coeff n : ℝ) = (n.factorial : ℝ) * cA A n := by
        unfold cA; push_cast; rfl
      rw [hcast, ← add_div]
      apply div_le_div_of_nonneg_right _ (le_of_lt (hmain_pos n hn))
      have h1 : cA A n - gCoeff r n ≤ |cA A n - gCoeff r n| := le_abs_self _
      have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n.factorial)
      linarith
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · exact hfull_ratio
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    exact ne_of_gt (hmain_pos n hn)

end OMA.S_oeis_a144014

theorem OMA.solution : type_of% @OMA.S_oeis_a144014.main :=
  OMA.S_oeis_a144014.solution_proof


