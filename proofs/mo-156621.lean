import OMAStatements.S_mo_156621

/-!
Disproof of MO 156621:
We exhibit two simple, separable, infinite-dimensional complex C*-algebras `A` and `B`
whose underlying Banach spaces are not isomorphic (`A ≃L[ℂ] B` is empty):
- `A` is the C*-algebra of compact operators `K(ℓ²(ℕ))`, realized as the norm closure of
  finitely supported matrices in `ℓ²(ℕ) →L[ℂ] ℓ²(ℕ)`. Its strong dual `StrongDual ℂ A` is
  separable.
- `B` is the CAR (UHF `M_{2^∞}`) C*-algebra, realized as the norm closure of the directed
  union `⋃ m, Φ_m(M_{2^m}(ℂ))` in `ℓ²(ℕ) →L[ℂ] ℓ²(ℕ)`. Its strong dual `StrongDual ℂ B`
  contains an uncountable `1`-separated family of diagonal pure states indexed by
  `ℕ → Bool`, hence is not separable.
Since a continuous linear equivalence `A ≃L[ℂ] B` induces a continuous surjection
`StrongDual ℂ A → StrongDual ℂ B`, separability of the dual is preserved, contradiction.
-/

namespace MO156621

noncomputable section

open scoped BigOperators ComplexOrder InnerProductSpace ENNReal
open Filter Topology

private abbrev H := lp (fun _ : ℕ => ℂ) 2
private abbrev Op := H →L[ℂ] H

/-! ### Basic `ℓ²(ℕ)` helpers -/

private def e (k : ℕ) : H := lp.single 2 k (1 : ℂ)

private lemma q55 (k j : ℕ) : e k j = if j = k then 1 else 0 := by
  simp [e, lp.single_apply, Pi.single_apply]

private lemma q68 (k : ℕ) : ‖e k‖ = 1 := by
  simp [e, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]

private lemma q49 (k : ℕ) (x : H) : ⟪e k, x⟫_ℂ = x k := by
  simp [e, lp.inner_single_left]

private lemma q60 (k : ℕ) (x : H) : ⟪x, e k⟫_ℂ = star (x k) := by
  simp [e, lp.inner_single_right]

private lemma q3 (x : H) : ‖x‖ ^ 2 = ∑' i : ℕ, ‖x i‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) x
  simpa using h

private lemma q43 (x : H) : HasSum (fun i : ℕ => ‖x i‖ ^ 2) (‖x‖ ^ 2) := by
  have h := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) x
  simpa using h

private lemma q0 (x : H) : Summable (fun i : ℕ => ‖x i‖ ^ 2) :=
  (q43 x).summable

private lemma q21 (x : H) (k : ℕ) : ‖x k‖ ≤ ‖x‖ := by
  have h : ‖x k‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [q3]
    exact (q0 x).le_tsum k fun _ _ => sq_nonneg _
  nlinarith [norm_nonneg (x k), norm_nonneg x]

private lemma q46 {f : ℕ → ℂ} (hf : Summable fun i => ‖f i‖ ^ 2) :
    Memℓp f 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  simpa using hf

private lemma H_ext {x y : H} (h : ∀ k, x k = y k) : x = y := by
  ext k; exact h k

private lemma q12 {V : Type*} [AddCommGroup V] [Module ℂ V]
    {v : ℕ → V} (hli : LinearIndependent ℂ v) : ¬ FiniteDimensional ℂ V := by
  intro hfd
  let n := Module.finrank ℂ V + 1
  have hli' : LinearIndependent ℂ (fun i : Fin n => v i.val) :=
    hli.comp Fin.val Fin.val_injective
  have hle := hli'.fintype_card_le_finrank
  rw [Fintype.card_fin] at hle
  omega

/-! ### Part 1: Compact operators `K(ℓ²)` -/

/-- Rank-one matrix unit `E a b (x) = (x b) • e a`. -/
private def E (a b : ℕ) : Op :=
  (innerSL ℂ (e b)).smulRight (e a)

private lemma q47 (a b : ℕ) (x : H) : E a b x = (x b) • e a := by
  simp [E, q49]

private lemma q14 (a b : ℕ) (x : H) (j : ℕ) :
    E a b x j = if j = a then x b else 0 := by
  rw [q47]
  simp [q55]

private lemma q72 (a b : ℕ) : ‖E a b‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [q47, norm_smul, q68, mul_one, one_mul]
  exact q21 x b

private lemma q79 (a b : ℕ) : star (E a b) = E b a := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  exact ((ContinuousLinearMap.eq_adjoint_iff (E b a) (E a b)).mpr fun x y => by
    rw [q47, q47, inner_smul_left, inner_smul_right, q49, q60]
    simp [mul_comm]).symm

private lemma q44 (T : Op) (a i j b : ℕ) :
    E a i * T * E j b = (T (e j) i) • E a b := by
  ext x k
  change E a i (T (E j b x)) k = (T (e j) i) * E a b x k
  rw [q47 j b x, map_smul, q14, q14]
  simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

/-- Coordinate truncation projection `P n = ∑ k < n, E k k`. -/
private def P (n : ℕ) : Op :=
  ∑ k ∈ Finset.range n, E k k

private lemma q11 (n : ℕ) (x : H) (j : ℕ) :
    P n x j = if j < n then x j else 0 := by
  have hsum : P n x = ∑ k ∈ Finset.range n, E k k x := by
    simp [P]
  rw [hsum, lp.coeFn_sum, Finset.sum_apply]
  simp only [q14]
  by_cases hj : j < n
  · rw [if_pos hj, Finset.sum_eq_single j]
    · simp
    · intro b _ hbj; simp [Ne.symm hbj]
    · intro h; exact absurd (Finset.mem_range.mpr hj) h
  · rw [if_neg hj, Finset.sum_eq_zero]
    intro b hb
    have hbj : j ≠ b := fun h => hj (h ▸ Finset.mem_range.mp hb)
    simp [hbj]

private lemma q37 (m n : ℕ) : P m * P n = P (min m n) := by
  ext x j
  change P m (P n x) j = P (min m n) x j
  rw [q11, q11, q11]
  by_cases h1 : j < m <;> by_cases h2 : j < n <;> simp [h1, h2]

private lemma q22 {m n : ℕ} (h : m ≤ n) : P m * P n = P m := by
  rw [q37, min_eq_left h]

private lemma q23 {m n : ℕ} (h : n ≤ m) : P m * P n = P n := by
  rw [q37, min_eq_right h]

private lemma q80 (n : ℕ) : star (P n) = P n := by
  simp [P, star_sum, q79]

private lemma q38 (n : ℕ) (x : H) : ‖P n x‖ ≤ ‖x‖ := by
  have hsq : ‖P n x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [q3, q3]
    refine (q0 (P n x)).tsum_le_tsum (fun k => ?_) (q0 x)
    rw [q11]
    split_ifs
    · exact le_rfl
    · simp
  nlinarith [norm_nonneg (P n x), norm_nonneg x]

private lemma q56 (x : H) : Tendsto (fun n => P n x) atTop (𝓝 x) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hs := (q43 x).tendsto_sum_nat
  rw [Metric.tendsto_atTop] at hs
  obtain ⟨N, hN⟩ := hs (ε ^ 2 / 2) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_eq_norm]
  have hsub : ‖P n x - x‖ ^ 2 = ∑' k, ‖(P n x - x) k‖ ^ 2 := q3 _
  have hdiff : ∑' k, ‖(P n x - x) k‖ ^ 2 =
      (∑' k, ‖x k‖ ^ 2) - ∑ k ∈ Finset.range n, ‖x k‖ ^ 2 := by
    let g : ℕ → ℝ := fun k => if k < n then ‖x k‖ ^ 2 else 0
    have hg_sum : Summable g :=
      summable_of_ne_finset_zero (s := Finset.range n) fun k hk => by
        simp only [g, Finset.mem_range] at hk ⊢; simp [hk]
    have hg_eq : ∑' k, g k = ∑ k ∈ Finset.range n, ‖x k‖ ^ 2 := by
      rw [tsum_eq_sum (s := Finset.range n) fun k hk => by
        simp only [g, Finset.mem_range] at hk ⊢; simp [hk]]
      refine Finset.sum_congr rfl fun k hk => by simp [g, Finset.mem_range.mp hk]
    have hpt : (fun k => ‖x k‖ ^ 2) = fun k => g k + ‖(P n x - x) k‖ ^ 2 := by
      ext k
      simp only [g, lp.coeFn_sub, Pi.sub_apply, q11]
      by_cases hk : k < n
      · simp [hk]
      · simp [hk]
    have hadd : ∑' k, ‖x k‖ ^ 2 = (∑' k, g k) + ∑' k, ‖(P n x - x) k‖ ^ 2 := by
      rw [hpt, hg_sum.tsum_add (q0 (P n x - x))]
    linarith [hg_eq, hadd]
  have hdist := hN n hn
  rw [Real.dist_eq, abs_lt] at hdist
  have hlt : ‖P n x - x‖ ^ 2 < ε ^ 2 := by
    rw [hsub, hdiff, ← q3]
    linarith [sq_pos_of_pos hε]
  nlinarith [norm_nonneg (P n x - x)]

/-- Slice projection `Q m n = P n - P m` for `m ≤ n`. -/
private def Q (m n : ℕ) : Op := P n - P m

private lemma q13 {m n : ℕ} (h : m ≤ n) (x : H) (j : ℕ) :
    Q m n x j = if m ≤ j ∧ j < n then x j else 0 := by
  change P n x j - P m x j = _
  rw [q11, q11]
  by_cases hj1 : m ≤ j <;> by_cases hj2 : j < n
  · have : ¬ j < m := not_lt.mpr hj1
    simp [hj1, hj2, this]
  · have : ¬ j < m := not_lt.mpr hj1
    simp [hj1, hj2, this]
  · have hjm : j < m := lt_of_not_ge hj1
    have hjn : j < n := lt_of_lt_of_le hjm h
    simp [hj1, hjm, hjn]
  · have hjm : j < m := lt_of_not_ge hj1
    exact absurd (lt_of_lt_of_le hjm h) hj2

private lemma q39 {m n : ℕ} (h : m ≤ n) (x : H) : ‖Q m n x‖ ≤ ‖x‖ := by
  have hsq : ‖Q m n x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [q3, q3]
    refine (q0 (Q m n x)).tsum_le_tsum (fun k => ?_) (q0 x)
    rw [q13 h]
    split_ifs
    · exact le_rfl
    · simp
  nlinarith [norm_nonneg (Q m n x), norm_nonneg x]

private lemma q17 {M : ℕ} {a b : ℕ → ℕ}
    (hab : ∀ k < M, a k ≤ b k) (hstep : ∀ k, k + 1 < M → b k ≤ a (k + 1))
    {k₁ k₂ : ℕ} (hk₁ : k₁ ∈ Finset.range M) (hk₂ : k₂ ∈ Finset.range M) (hne : k₁ ≠ k₂)
    (j : ℕ) : ¬ ((a k₁ ≤ j ∧ j < b k₁) ∧ (a k₂ ≤ j ∧ j < b k₂)) := by
  have hmono : ∀ i j, i < j → j < M → b i ≤ a j := by
    intro i j hij hjM
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases heq : i = j
      · subst heq; exact hstep i hjM
      · exact le_trans (ih (by omega) (by omega)) (le_trans (hab j (by omega)) (hstep j hjM))
  rintro ⟨h1, h2⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := hmono k₁ k₂ hlt (Finset.mem_range.mp hk₂); omega
  · have := hmono k₂ k₁ hgt (Finset.mem_range.mp hk₁); omega

private lemma q34 {M : ℕ} {a b : ℕ → ℕ}
    (hab : ∀ k < M, a k ≤ b k)
    (hstep : ∀ k, k + 1 < M → b k ≤ a (k + 1)) (x : H) :
    ∑ k ∈ Finset.range M, ‖Q (a k) (b k) x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  have hsum_tsum : ∑ k ∈ Finset.range M, ‖Q (a k) (b k) x‖ ^ 2 =
      ∑' j : ℕ, ∑ k ∈ Finset.range M, ‖Q (a k) (b k) x j‖ ^ 2 := by
    simp_rw [q3]
    rw [Summable.tsum_finsetSum fun k _ => q0 (Q (a k) (b k) x)]
  rw [hsum_tsum, q3]
  refine (summable_sum fun k _ => q0 (Q (a k) (b k) x)).tsum_le_tsum
    (fun j => ?_) (q0 x)
  by_cases hex : ∃ k ∈ Finset.range M, a k ≤ j ∧ j < b k
  · obtain ⟨k₀, hk₀, hjk₀⟩ := hex
    rw [Finset.sum_eq_single k₀]
    · rw [q13 (hab k₀ (Finset.mem_range.mp hk₀)), if_pos hjk₀]
    · intro k hk hkne
      rw [q13 (hab k (Finset.mem_range.mp hk)),
        if_neg (fun h => q17 hab hstep hk hk₀ hkne j ⟨h, hjk₀⟩)]
      simp
    · intro h; exact absurd hk₀ h
  · push Not at hex
    rw [Finset.sum_eq_zero]
    · exact sq_nonneg _
    · intro k hk
      have hnot : ¬ (a k ≤ j ∧ j < b k) := fun ⟨h1, h2⟩ => (not_lt.mpr (hex k hk h1)) h2
      rw [q13 (hab k (Finset.mem_range.mp hk)), if_neg hnot]
      simp

private lemma q26 {M : ℕ} {a b : ℕ → ℕ}
    (hab : ∀ k < M, a k ≤ b k)
    (hstep : ∀ k, k + 1 < M → b k ≤ a (k + 1)) (y : ℕ → H) :
    ‖∑ k ∈ Finset.range M, Q (a k) (b k) (y k)‖ ^ 2 =
      ∑ k ∈ Finset.range M, ‖Q (a k) (b k) (y k)‖ ^ 2 := by
  rw [q3]
  simp_rw [q3]
  rw [← Summable.tsum_finsetSum fun k _ => q0 (Q (a k) (b k) (y k))]
  congr 1; ext j
  rw [lp.coeFn_sum, Finset.sum_apply]
  by_cases hex : ∃ k ∈ Finset.range M, a k ≤ j ∧ j < b k
  · obtain ⟨k₀, hk₀, hjk₀⟩ := hex
    rw [Finset.sum_eq_single k₀, Finset.sum_eq_single k₀]
    · intro k hk hkne
      rw [q13 (hab k (Finset.mem_range.mp hk)),
        if_neg (fun h => q17 hab hstep hk hk₀ hkne j ⟨h, hjk₀⟩)]
      simp
    · intro h; exact absurd hk₀ h
    · intro k hk hkne
      rw [q13 (hab k (Finset.mem_range.mp hk)),
        if_neg (fun h => q17 hab hstep hk hk₀ hkne j ⟨h, hjk₀⟩)]
    · intro h; exact absurd hk₀ h
  · push Not at hex
    have hz1 : ∑ k ∈ Finset.range M, Q (a k) (b k) (y k) j = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hnot : ¬ (a k ≤ j ∧ j < b k) := fun ⟨h1, h2⟩ => (not_lt.mpr (hex k hk h1)) h2
      rw [q13 (hab k (Finset.mem_range.mp hk)), if_neg hnot]
    have hz2 : ∑ k ∈ Finset.range M, ‖Q (a k) (b k) (y k) j‖ ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hnot : ¬ (a k ≤ j ∧ j < b k) := fun ⟨h1, h2⟩ => (not_lt.mpr (hex k hk h1)) h2
      rw [q13 (hab k (Finset.mem_range.mp hk)), if_neg hnot]
      simp
    rw [hz1, hz2]; simp

/-- Finite-rank corner operators `A0_sub : NonUnitalStarSubalgebra ℂ Op`. -/
private def q35 : NonUnitalStarSubalgebra ℂ Op where
  carrier := {T : Op | ∃ n : ℕ, P n * T * P n = T}
  mul_mem' := by
    rintro S T ⟨m, hm⟩ ⟨n, hn⟩
    refine ⟨max m n, ?_⟩
    have hm' : P (max m n) * S = S := by
      rw [← hm, ← mul_assoc, ← mul_assoc, q23 (le_max_left m n)]
    have hn' : T * P (max m n) = T := by
      rw [← hn, mul_assoc, q22 (le_max_right m n)]
    rw [← mul_assoc, hm', mul_assoc, hn']
  add_mem' := by
    rintro S T ⟨m, hm⟩ ⟨n, hn⟩
    refine ⟨max m n, ?_⟩
    have hm' : P (max m n) * S * P (max m n) = S := by
      rw [← hm, ← mul_assoc, ← mul_assoc, q23 (le_max_left m n),
        mul_assoc, mul_assoc, q22 (le_max_left m n), ← mul_assoc]
    have hn' : P (max m n) * T * P (max m n) = T := by
      rw [← hn, ← mul_assoc, ← mul_assoc, q23 (le_max_right m n),
        mul_assoc, mul_assoc, q22 (le_max_right m n), ← mul_assoc]
    rw [mul_add, add_mul, hm', hn']
  zero_mem' := ⟨0, by simp⟩
  smul_mem' := by
    rintro c T ⟨n, hn⟩
    exact ⟨n, by rw [mul_smul_comm, smul_mul_assoc, hn]⟩
  star_mem' := by
    rintro T ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have := congrArg star hn
    simpa [star_mul, q80, mul_assoc] using this

private lemma q73 (a b : ℕ) : E a b ∈ q35 := by
  refine ⟨max a b + 1, ?_⟩
  ext x j
  change P (max a b + 1) (E a b (P (max a b + 1) x)) j = E a b x j
  rw [q11, q14, q11, q14]
  by_cases hja : j = a
  · subst hja
    have ha : j < max j b + 1 := Nat.lt_succ_of_le (le_max_left _ _)
    have hb : b < max j b + 1 := Nat.lt_succ_of_le (le_max_right _ _)
    simp [ha, hb]
  · simp [hja]

private lemma q74 (n : ℕ) : P n ∈ q35 :=
  ⟨n, by rw [q37, min_self, q37, min_self]⟩

private lemma q18 (T : Op) (n : ℕ) :
    P n * T * P n =
      ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n, (T (e b) a) • E a b := by
  have h1 : P n * T * P n =
      ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n, E a a * T * E b b := by
    simp only [P, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  rw [h1]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  exact q44 T a a b b

private def A_sub : NonUnitalStarSubalgebra ℂ Op :=
  q35.topologicalClosure

private abbrev A := ↥A_sub

private instance instClosedA : IsClosed (A_sub : Set Op) :=
  q35.isClosed_topologicalClosure

private instance instCStarA : NonUnitalCStarAlgebra A :=
  NonUnitalStarSubalgebra.nonUnitalCStarAlgebra A_sub

private lemma q76 (a b : ℕ) : E a b ∈ A_sub :=
  q35.le_topologicalClosure (q73 a b)

private lemma q77 (n : ℕ) : P n ∈ A_sub :=
  q35.le_topologicalClosure (q74 n)

private def EA (a b : ℕ) : A := ⟨E a b, q76 a b⟩
private def PA (n : ℕ) : A := ⟨P n, q77 n⟩

private def ratC (q : ℚ × ℚ) : ℂ := (q.1 : ℂ) + (q.2 : ℂ) * Complex.I

private lemma q19 (z : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ q : ℚ × ℚ, ‖z - ratC q‖ < δ := by
  obtain ⟨q1, hq1⟩ := exists_rat_btwn (show z.re - δ / 2 < z.re by linarith)
  obtain ⟨q2, hq2⟩ := exists_rat_btwn (show z.im - δ / 2 < z.im by linarith)
  refine ⟨(q1, q2), ?_⟩
  have hre : |(z - ratC (q1, q2)).re| < δ / 2 := by
    simp only [Complex.sub_re, ratC, Complex.add_re, Complex.mul_re,
      Complex.I_re, mul_zero, Complex.I_im, mul_one, sub_zero,
      Complex.ratCast_re, Complex.ratCast_im]
    rw [abs_lt]; constructor <;> linarith
  have him : |(z - ratC (q1, q2)).im| < δ / 2 := by
    simp only [Complex.sub_im, ratC, Complex.add_im, Complex.mul_im,
      Complex.I_re, mul_zero, Complex.I_im, mul_one, zero_add, add_zero,
      Complex.ratCast_re, Complex.ratCast_im]
    rw [abs_lt]; constructor <;> linarith
  calc ‖z - ratC (q1, q2)‖
      ≤ |(z - ratC (q1, q2)).re| + |(z - ratC (q1, q2)).im| :=
        Complex.norm_le_abs_re_add_abs_im _
    _ < δ / 2 + δ / 2 := add_lt_add hre him
    _ = δ := add_halves δ

/-- `A` is separable. -/
private lemma separable_A : TopologicalSpace.SeparableSpace A := by
  let f : (Σ n : ℕ, Fin n → Fin n → ℚ × ℚ) → A := fun ⟨n, c⟩ =>
    ∑ a : Fin n, ∑ b : Fin n, ratC (c a b) • EA a.val b.val
  refine ⟨Set.range f, Set.countable_range f, ?_⟩
  rw [Metric.dense_iff]
  intro T ε hε
  have hT : (T : Op) ∈ closure (q35 : Set Op) := T.property
  rw [Metric.mem_closure_iff] at hT
  obtain ⟨S, hS0, hST⟩ := hT (ε / 2) (half_pos hε)
  obtain ⟨n, hn⟩ := hS0
  have hSsum : S = ∑ a : Fin n, ∑ b : Fin n, (S (e b.val) a.val) • E a.val b.val := by
    conv_lhs => rw [← hn]
    rw [q18, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Fin.sum_univ_eq_sum_range]
  let δ : ℝ := ε / (4 * ((n * n : ℕ) + 1 : ℝ))
  have hδ : 0 < δ := by positivity
  choose c hc using fun a b : Fin n => q19 (S (e b.val) a.val) hδ
  refine ⟨f ⟨n, c⟩, ?_, ⟨⟨n, c⟩, rfl⟩⟩
  rw [Metric.mem_ball, dist_eq_norm]
  change ‖(f ⟨n, c⟩ : Op) - (T : Op)‖ < ε
  have h1 : ‖(f ⟨n, c⟩ : Op) - S‖ ≤ ((n * n : ℕ) : ℝ) * δ := by
    have hcoe : (f ⟨n, c⟩ : Op) = ∑ a : Fin n, ∑ b : Fin n, ratC (c a b) • E a.val b.val := by
      simp [f, EA]
    rw [hcoe, hSsum, ← Finset.sum_sub_distrib]
    calc ‖∑ a : Fin n, (∑ b : Fin n, ratC (c a b) • E a.val b.val -
            ∑ b : Fin n, S (e b.val) a.val • E a.val b.val)‖
        ≤ ∑ a : Fin n, ‖∑ b : Fin n, (ratC (c a b) - S (e b.val) a.val) • E a.val b.val‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
          rw [← Finset.sum_sub_distrib]
          exact le_of_eq (congrArg norm (Finset.sum_congr rfl fun b _ => (sub_smul _ _ _).symm))
      _ ≤ ∑ a : Fin n, ∑ b : Fin n, ‖(ratC (c a b) - S (e b.val) a.val) • E a.val b.val‖ :=
          Finset.sum_le_sum fun a _ => norm_sum_le _ _
      _ ≤ ∑ _a : Fin n, ∑ _b : Fin n, δ := by
          refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
          rw [norm_smul, norm_sub_rev]
          calc ‖S (e b.val) a.val - ratC (c a b)‖ * ‖E a.val b.val‖
              ≤ δ * 1 := mul_le_mul (hc a b).le (q72 _ _) (norm_nonneg _) hδ.le
            _ = δ := mul_one δ
      _ = ((n * n : ℕ) : ℝ) * δ := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, mul_assoc]
  have h2 : ((n * n : ℕ) : ℝ) * δ < ε / 2 := by
    dsimp [δ]
    have hpos : (0 : ℝ) < 4 * ((n * n : ℕ) + 1 : ℝ) := by positivity
    rw [mul_div_assoc', div_lt_iff₀ hpos]
    have hnn : (0 : ℝ) ≤ (n * n : ℕ) := Nat.cast_nonneg _
    nlinarith
  have hST' : ‖S - (T : Op)‖ < ε / 2 := by
    rwa [dist_eq_norm, norm_sub_rev] at hST
  calc ‖(f ⟨n, c⟩ : Op) - (T : Op)‖
      = ‖((f ⟨n, c⟩ : Op) - S) + (S - (T : Op))‖ := by abel_nf
    _ ≤ ‖(f ⟨n, c⟩ : Op) - S‖ + ‖S - (T : Op)‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add (lt_of_le_of_lt h1 h2) hST'
    _ = ε := add_halves ε

/-- `A` is infinite-dimensional. -/
private lemma not_finiteDimensional_A : ¬ FiniteDimensional ℂ A := by
  refine q12 (v := fun k : ℕ => EA k k) ?_
  rw [linearIndependent_iff']
  intro s g hg j hj
  have heval_sum : ∀ t : Finset ℕ,
      ((∑ k ∈ t, g k • EA k k : A) : Op) (e j) j = ∑ k ∈ t, g k * (E k k (e j) j) := by
    intro t
    induction t using Finset.cons_induction with
    | empty => simp
    | cons a t ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons]
      have h1 : ((g a • EA a a + ∑ k ∈ t, g k • EA k k : A) : Op) (e j) j =
          g a * (E a a (e j) j) + ((∑ k ∈ t, g k • EA k k : A) : Op) (e j) j := by
        rw [AddMemClass.coe_add, ContinuousLinearMap.add_apply, lp.coeFn_add, Pi.add_apply,
          SetLike.val_smul, ContinuousLinearMap.smul_apply, lp.coeFn_smul, Pi.smul_apply,
          smul_eq_mul]
        rfl
      rw [h1, ih]
  have hval := congrArg (fun T : A => (T : Op) (e j) j) hg
  rw [heval_sum s] at hval
  have hzero : ((0 : A) : Op) (e j) j = 0 := by simp
  rw [hzero] at hval
  have hsingle : ∑ k ∈ s, g k * (E k k (e j) j) = g j := by
    rw [Finset.sum_eq_single j]
    · simp [q14, q55]
    · intro k _ hkj; simp [q14, Ne.symm hkj]
    · intro h; exact absurd hj h
  rwa [hsingle] at hval

/-- `A` is simple. -/
private lemma isSimple_A : OMA.S_mo_156621.IsSimple A := by
  intro I hIclosed hIideal
  by_cases hbot : I = ⊥
  · exact Or.inl hbot
  · right
    have hne : ∃ T ∈ I, T ≠ 0 := by
      by_contra h
      push Not at h
      apply hbot
      ext T
      simp only [Submodule.mem_bot]
      exact ⟨fun hT => h T hT, fun hT => hT ▸ I.zero_mem⟩
    obtain ⟨T, hTI, hT0⟩ := hne
    have hmat : ∃ i j : ℕ, (T : Op) (e j) i ≠ 0 := by
      by_contra h
      push Not at h
      apply hT0
      apply Subtype.ext
      refine ContinuousLinearMap.ext fun x => ?_
      have hPn : ∀ n : ℕ, (T : Op) (P n x) = 0 := by
        intro n
        have hP : P n x = ∑ j ∈ Finset.range n, (x j) • e j := by
          simp [P, q47]
        rw [hP, map_sum]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [map_smul]
        have hTej : (T : Op) (e j) = 0 := H_ext fun i => h i j
        rw [hTej, smul_zero]
      have htend1 : Tendsto (fun n => (T : Op) (P n x)) atTop (𝓝 ((T : Op) x)) :=
        ((T : Op).continuous.tendsto x).comp (q56 x)
      have htend2 : Tendsto (fun n => (T : Op) (P n x)) atTop (𝓝 (0 : H)) := by
        simp_rw [hPn]; exact tendsto_const_nhds
      exact tendsto_nhds_unique htend1 htend2
    obtain ⟨i, j, hij⟩ := hmat
    have hE_mem : ∀ a b : ℕ, EA a b ∈ I := by
      intro a b
      have h1 : EA a i * T * EA j b ∈ I := (hIideal (EA j b) _ ((hIideal (EA a i) T hTI).1)).2
      have heq : EA a i * T * EA j b = ((T : Op) (e j) i) • EA a b := by
        apply Subtype.ext
        exact q44 (T : Op) a i j b
      rw [heq] at h1
      have h2 := I.smul_mem ((T : Op) (e j) i)⁻¹ h1
      rwa [inv_smul_smul₀ hij] at h2
    have hA0_mem : ∀ S : A, (S : Op) ∈ q35 → S ∈ I := by
      intro S ⟨n, hn⟩
      have hS : S = ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n, ((S : Op) (e b) a) • EA a b := by
        apply Subtype.ext
        simpa [EA] using hn.symm.trans (q18 (S : Op) n)
      rw [hS]
      exact I.sum_mem fun a _ => I.sum_mem fun b _ => I.smul_mem _ (hE_mem a b)
    rw [eq_top_iff]
    intro S _
    have hS : (S : Op) ∈ closure (q35 : Set Op) := S.property
    rw [Metric.mem_closure_iff] at hS
    have hseq : ∀ k : ℕ, ∃ R : A, R ∈ I ∧ dist S R < 1 / ((k : ℝ) + 1) := by
      intro k
      obtain ⟨R0, hR0, hdist⟩ := hS (1 / ((k : ℝ) + 1)) (by positivity)
      exact ⟨⟨R0, q35.le_topologicalClosure hR0⟩, hA0_mem _ hR0, hdist⟩
    choose R hRI hRdist using hseq
    have htend : Tendsto R atTop (𝓝 S) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      refine ⟨N, fun k hk => ?_⟩
      rw [dist_comm]
      calc dist S (R k) < 1 / ((k : ℝ) + 1) := hRdist k
        _ < ε := by
          rw [div_lt_iff₀ (by positivity)]
          have hkN : (N : ℝ) ≤ k := Nat.cast_le.mpr hk
          have h1 : 1 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
          nlinarith
    exact hIclosed.mem_of_tendsto htend (Eventually.of_forall hRI)

private def q41 (n : ℕ) : A →L[ℂ] A :=
  LinearMap.mkContinuous
    { toFun := fun T => PA n * T
      map_add' := fun S T => mul_add _ _ _
      map_smul' := fun c T => mul_smul_comm c (PA n) T }
    ‖PA n‖
    (fun T => norm_mul_le (PA n) T)

private def q31 (n : ℕ) : A →L[ℂ] A :=
  LinearMap.mkContinuous
    { toFun := fun T => T * PA n
      map_add' := fun S T => add_mul _ _ _
      map_smul' := fun c T => smul_mul_assoc c T (PA n) }
    ‖PA n‖
    (fun T => by rw [mul_comm]; exact norm_mul_le T (PA n))

/-- Truncation of a functional on `A` to the `n × n` corner `P n * T * P n`. -/
private def q10 (n : ℕ) (φ : StrongDual ℂ A) : StrongDual ℂ A :=
  (φ.comp (q31 n)).comp (q41 n)

private lemma q57 (n : ℕ) (φ : StrongDual ℂ A) (T : A) :
    q10 n φ T = φ (PA n * T * PA n) := rfl

private lemma q62 {ε : ℝ} (hε : 0 < ε) (ψ : StrongDual ℂ A) (n : ℕ)
    (hψ : ε / 3 < ‖ψ‖) :
    ∃ N > n, ∃ U : A, (P N * (U : Op) * P N = (U : Op)) ∧ ‖U‖ ≤ 1 ∧ ε / 4 ≤ (ψ U).re := by
  have hex : ∃ T : A, ‖T‖ ≤ 1 ∧ ε / 3 < ‖ψ T‖ := by
    by_contra hno
    push Not at hno
    have hle : ‖ψ‖ ≤ ε / 3 := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun T => ?_
      by_cases hT0 : T = 0
      · simp [hT0]
      · have hpos : 0 < ‖T‖ := norm_pos_iff.mpr hT0
        have hunit : ‖((‖T‖⁻¹ : ℝ) : ℂ) • T‖ ≤ 1 := by
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
            inv_mul_cancel₀ hpos.ne']
        have := hno (((‖T‖⁻¹ : ℝ) : ℂ) • T) hunit
        rw [map_smul, norm_smul, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)] at this
        rwa [inv_mul_le_iff₀ hpos, mul_comm] at this
    linarith
  obtain ⟨T, hTle, hTgt⟩ := hex
  let T' : A := ((7 / 8 : ℝ) : ℂ) • T
  have hT'norm : ‖T'‖ ≤ 7 / 8 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    nlinarith
  have hψT' : 7 * ε / 24 < ‖ψ T'‖ := by
    rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith
  have hclos : (T' : Op) ∈ closure (q35 : Set Op) := T'.property
  rw [Metric.mem_closure_iff] at hclos
  let δ : ℝ := min (1 / 8) (ε / (24 * (‖ψ‖ + 1)))
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  obtain ⟨U0, hU0, hdist⟩ := hclos δ hδ
  let U1 : A := ⟨U0, q35.le_topologicalClosure hU0⟩
  have hU1diff : ‖T' - U1‖ < δ := by rwa [← dist_eq_norm]
  have hU1norm : ‖U1‖ ≤ 1 := by
    calc ‖U1‖ = ‖T' - (T' - U1)‖ := by abel_nf
      _ ≤ ‖T'‖ + ‖T' - U1‖ := norm_sub_le _ _
      _ ≤ 7 / 8 + 1 / 8 := add_le_add hT'norm (hU1diff.le.trans (min_le_left _ _))
      _ = 1 := by norm_num
  have hψU1 : ε / 4 < ‖ψ U1‖ := by
    have hdiff : ‖ψ T' - ψ U1‖ ≤ ‖ψ‖ * ‖T' - U1‖ := by
      rw [← map_sub]; exact ψ.le_opNorm _
    have hsmall : ‖ψ‖ * ‖T' - U1‖ ≤ ε / 24 := by
      calc ‖ψ‖ * ‖T' - U1‖
          ≤ ‖ψ‖ * (ε / (24 * (‖ψ‖ + 1))) :=
            mul_le_mul_of_nonneg_left (hU1diff.le.trans (min_le_right _ _)) (norm_nonneg _)
        _ ≤ (‖ψ‖ + 1) * (ε / (24 * (‖ψ‖ + 1))) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = ε / 24 := by field_simp
    have htri : ‖ψ T'‖ ≤ ‖ψ U1‖ + ‖ψ T' - ψ U1‖ := by
      calc ‖ψ T'‖ = ‖ψ U1 + (ψ T' - ψ U1)‖ := by abel_nf
        _ ≤ ‖ψ U1‖ + ‖ψ T' - ψ U1‖ := norm_add_le _ _
    linarith
  have hψU1ne : ψ U1 ≠ 0 := by
    intro hz; rw [hz, norm_zero] at hψU1; linarith
  let θ : ℂ := star (ψ U1) / (‖ψ U1‖ : ℂ)
  have hθnorm : ‖θ‖ = 1 := by
    simp only [θ, norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    exact div_self (norm_ne_zero_iff.mpr hψU1ne)
  let U : A := θ • U1
  obtain ⟨m, hm⟩ := hU0
  refine ⟨max m (n + 1), Nat.lt_of_succ_le (le_max_right _ _), U, ?_, ?_, ?_⟩
  · have hm' : P (max m (n + 1)) * U0 * P (max m (n + 1)) = U0 := by
      rw [← hm, ← mul_assoc, ← mul_assoc, q23 (le_max_left _ _),
        mul_assoc, mul_assoc, q22 (le_max_left _ _), ← mul_assoc]
    change P (max m (n + 1)) * (θ • U0) * P (max m (n + 1)) = θ • U0
    rw [mul_smul_comm, smul_mul_assoc, hm']
  · rw [norm_smul, hθnorm, one_mul]; exact hU1norm
  · have hval : ψ U = (‖ψ U1‖ : ℂ) := by
      simp only [U, map_smul, smul_eq_mul, θ]
      have hpos : (‖ψ U1‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hψU1ne)
      field_simp [hpos]
      rw [mul_comm, Complex.star_def, Complex.mul_conj']
    rw [hval, Complex.ofReal_re]
    exact hψU1.le

private lemma q27 {ε : ℝ} (hε : 0 < ε) (ψ : ℕ → StrongDual ℂ A)
    (hψ : ∀ N, ∃ n ≥ N, ε / 3 < ‖ψ n‖) :
    ∃ (a b : ℕ → ℕ) (U : ℕ → A),
      (∀ k, a k < b k) ∧ (∀ k, b k ≤ a (k + 1)) ∧
      (∀ k, P (b k) * (U k : Op) * P (b k) = (U k : Op)) ∧
      (∀ k, ‖U k‖ ≤ 1) ∧ (∀ k, ε / 4 ≤ (ψ (a k) (U k)).re) := by
  have step : ∀ N : ℕ, ∃ a ≥ N, ∃ b > a, ∃ U : A,
      P b * (U : Op) * P b = (U : Op) ∧ ‖U‖ ≤ 1 ∧ ε / 4 ≤ (ψ a U).re := by
    intro N
    obtain ⟨a, haN, ha⟩ := hψ N
    obtain ⟨b, hba, U, hUb, hUn, hUre⟩ := q62 hε (ψ a) a ha
    exact ⟨a, haN, b, hba, U, hUb, hUn, hUre⟩
  choose f_a hfa f_b hfb f_U hfUb hfUn hfUre using step
  let triple : ℕ → ℕ × ℕ × A := fun k =>
    Nat.rec (f_a 0, f_b 0, f_U 0) (fun _ prev => (f_a prev.2.1, f_b prev.2.1, f_U prev.2.1)) k
  refine ⟨fun k => (triple k).1, fun k => (triple k).2.1, fun k => (triple k).2.2,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro k; cases k with
    | zero => exact hfb 0
    | succ k => exact hfb (triple k).2.1
  · intro k; exact hfa (triple k).2.1
  · intro k; cases k with
    | zero => exact hfUb 0
    | succ k => exact hfUb (triple k).2.1
  · intro k; cases k with
    | zero => exact hfUn 0
    | succ k => exact hfUn (triple k).2.1
  · intro k; cases k with
    | zero => exact hfUre 0
    | succ k => exact hfUre (triple k).2.1

private def psi1 (φ : StrongDual ℂ A) (n : ℕ) : StrongDual ℂ A :=
  φ - φ.comp (q41 n) - φ.comp (q31 n) + q10 n φ

private def psi2 (φ : StrongDual ℂ A) (n : ℕ) : StrongDual ℂ A :=
  φ.comp (q41 n) - q10 n φ

private def psi3 (φ : StrongDual ℂ A) (n : ℕ) : StrongDual ℂ A :=
  φ.comp (q31 n) - q10 n φ

private lemma q63 {E : Type*} [NormedAddCommGroup E] {ε : ℝ}
    (u v w : ℕ → E) (h : ∀ n, ε < ‖u n + v n + w n‖) :
    (∀ N, ∃ n ≥ N, ε / 3 < ‖u n‖) ∨
    (∀ N, ∃ n ≥ N, ε / 3 < ‖v n‖) ∨
    (∀ N, ∃ n ≥ N, ε / 3 < ‖w n‖) := by
  by_contra hall
  push Not at hall
  obtain ⟨⟨N1, hN1⟩, ⟨N2, hN2⟩, ⟨N3, hN3⟩⟩ := hall
  let n := max N1 (max N2 N3)
  have h1 := hN1 n (le_max_left _ _)
  have h2 := hN2 n (le_trans (le_max_left _ _) (le_max_right _ _))
  have h3 := hN3 n (le_trans (le_max_right _ _) (le_max_right _ _))
  have hle : ‖u n + v n + w n‖ ≤ ε := by
    have ha := norm_add_le (u n + v n) (w n)
    have hb := norm_add_le (u n) (v n)
    linarith
  linarith [h n]

private lemma q58 (φ : StrongDual ℂ A) {ε : ℝ} (hε : 0 < ε) (M : ℕ)
    (hMpos : 0 < (M : ℝ)) (hMcontra : ‖φ‖ * Real.sqrt M < M * (ε / 4))
    (h3 : ∀ N, ∃ n ≥ N, ε / 3 < ‖psi3 φ n‖) : False := by
  obtain ⟨a, b, U, hab, hstep, hUb, hUn, hUre⟩ := q27 hε (psi3 φ) h3
  let T (k : ℕ) : A := U k * PA (a k) - PA (a k) * U k * PA (a k)
  have hTcoe : ∀ k, (T k : Op) = Q (a k) (b k) * (U k : Op) * P (a k) := by
    intro k
    have h4 : P (b k) * (U k : Op) = (U k : Op) := by
      calc P (b k) * (U k : Op) = P (b k) * (P (b k) * (U k : Op) * P (b k)) := by rw [hUb k]
        _ = (P (b k) * P (b k)) * (U k : Op) * P (b k) := by simp only [mul_assoc]
        _ = P (b k) * (U k : Op) * P (b k) := by rw [q37, min_self]
        _ = (U k : Op) := hUb k
    change (U k : Op) * P (a k) - P (a k) * (U k : Op) * P (a k) =
      (P (b k) - P (a k)) * (U k : Op) * P (a k)
    rw [sub_mul, sub_mul, h4]
  have hφT : ∀ k, φ (T k) = psi3 φ (a k) (U k) := by
    intro k; simp [T, psi3, q41, q31, q10]
  let S : A := ∑ k ∈ Finset.range M, T k
  have hSnorm : ‖S‖ ≤ Real.sqrt M := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
    have hSapp : (S : Op) x =
        ∑ k ∈ Finset.range M, Q (a k) (b k) ((U k : Op) (P (a k) x)) := by
      have hScoe : (S : Op) = ∑ k ∈ Finset.range M, (T k : Op) := by simp [S]
      rw [hScoe]; simp [hTcoe]
    have hsq : ‖(S : Op) x‖ ^ 2 ≤ (Real.sqrt M * ‖x‖) ^ 2 := by
      rw [hSapp, q26 (fun k _ => (hab k).le) (fun k _ => hstep k),
        mul_pow, Real.sq_sqrt hMpos.le]
      calc ∑ k ∈ Finset.range M, ‖Q (a k) (b k) ((U k : Op) (P (a k) x))‖ ^ 2
          ≤ ∑ _k ∈ Finset.range M, ‖x‖ ^ 2 := by
            refine Finset.sum_le_sum fun k _ => ?_
            have h1 : ‖Q (a k) (b k) ((U k : Op) (P (a k) x))‖ ≤ ‖x‖ := by
              calc ‖Q (a k) (b k) ((U k : Op) (P (a k) x))‖
                  ≤ ‖(U k : Op) (P (a k) x)‖ := q39 (hab k).le _
                _ ≤ ‖U k‖ * ‖P (a k) x‖ := (U k : Op).le_opNorm _
                _ ≤ 1 * ‖x‖ := mul_le_mul (hUn k) (q38 _ _) (norm_nonneg _) zero_le_one
                _ = ‖x‖ := one_mul _
            nlinarith [norm_nonneg (Q (a k) (b k) ((U k : Op) (P (a k) x))), norm_nonneg x]
        _ = (M : ℝ) * ‖x‖ ^ 2 := by simp
    change ‖(S : Op) x‖ ≤ Real.sqrt M * ‖x‖
    nlinarith [norm_nonneg ((S : Op) x), mul_nonneg (Real.sqrt_nonneg M) (norm_nonneg x)]
  have hre : M * (ε / 4) ≤ (φ S).re := by
    simp only [S, map_sum, Complex.re_sum, hφT]
    calc (M : ℝ) * (ε / 4) = ∑ _k ∈ Finset.range M, (ε / 4) := by simp
      _ ≤ ∑ k ∈ Finset.range M, (psi3 φ (a k) (U k)).re :=
        Finset.sum_le_sum fun k _ => hUre k
  have hle : (φ S).re ≤ ‖φ‖ * Real.sqrt M := by
    calc (φ S).re ≤ ‖φ S‖ := Complex.re_le_norm _
      _ ≤ ‖φ‖ * ‖S‖ := φ.le_opNorm S
      _ ≤ ‖φ‖ * Real.sqrt M := mul_le_mul_of_nonneg_left hSnorm (norm_nonneg _)
  linarith

/-- Every `φ ∈ StrongDual ℂ A` is approximated in operator norm by `truncDual n φ`. -/
private lemma q52 (φ : StrongDual ℂ A) (ε : ℝ) (hε : 0 < ε) :
    ∃ n : ℕ, ‖φ - q10 n φ‖ ≤ ε := by
  by_contra h
  push Not at h
  have hdecomp : ∀ n, φ - q10 n φ = psi1 φ n + psi2 φ n + psi3 φ n := by
    intro n; ext T
    simp only [psi1, psi2, psi3, add_apply, sub_apply]
    ring
  have hfreq : (∀ N, ∃ n ≥ N, ε / 3 < ‖psi1 φ n‖) ∨
      (∀ N, ∃ n ≥ N, ε / 3 < ‖psi2 φ n‖) ∨ (∀ N, ∃ n ≥ N, ε / 3 < ‖psi3 φ n‖) :=
    q63 (psi1 φ) (psi2 φ) (psi3 φ) fun n => by rw [← hdecomp n]; exact h n
  obtain ⟨M, hM⟩ := exists_nat_gt ((4 * ‖φ‖ / ε + 1) ^ 2 + 1)
  have hMpos : 0 < (M : ℝ) := by nlinarith [sq_nonneg (4 * ‖φ‖ / ε + 1)]
  have hMcontra : ‖φ‖ * Real.sqrt M < M * (ε / 4) := by
    have hsqrt : 4 * ‖φ‖ / ε + 1 < Real.sqrt M := by
      have hnn : 0 ≤ 4 * ‖φ‖ / ε + 1 := by positivity
      rw [← Real.sqrt_sq hnn]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
    have h1 : 4 * ‖φ‖ / ε < Real.sqrt M := by linarith
    have h2 : 4 * ‖φ‖ < Real.sqrt M * ε := (div_lt_iff₀ hε).mp h1
    have h3 : ‖φ‖ * Real.sqrt M < (Real.sqrt M * Real.sqrt M) * (ε / 4) := by
      have hsp : 0 < Real.sqrt M := Real.sqrt_pos.mpr hMpos
      nlinarith
    rwa [Real.mul_self_sqrt hMpos.le] at h3
  have finish : ∀ (S : A), ‖S‖ ≤ Real.sqrt M → M * (ε / 4) ≤ (φ S).re → False := by
    intro S hSnorm hre
    have hle : (φ S).re ≤ ‖φ‖ * Real.sqrt M := by
      calc (φ S).re ≤ ‖φ S‖ := Complex.re_le_norm _
        _ ≤ ‖φ‖ * ‖S‖ := φ.le_opNorm S
        _ ≤ ‖φ‖ * Real.sqrt M := mul_le_mul_of_nonneg_left hSnorm (norm_nonneg _)
    linarith
  rcases hfreq with h1 | h2 | h3
  · obtain ⟨a, b, U, hab, hstep, hUb, hUn, hUre⟩ := q27 hε (psi1 φ) h1
    let T (k : ℕ) : A := U k - PA (a k) * U k - U k * PA (a k) + PA (a k) * U k * PA (a k)
    have hTcoe : ∀ k, (T k : Op) = Q (a k) (b k) * (U k : Op) * Q (a k) (b k) := by
      intro k
      have h3 : (U k : Op) * P (b k) = (U k : Op) := by
        rw [← hUb k, mul_assoc, q37, min_self]
      have h4 : P (b k) * (U k : Op) = (U k : Op) := by
        calc P (b k) * (U k : Op) = P (b k) * (P (b k) * (U k : Op) * P (b k)) := by rw [hUb k]
          _ = (P (b k) * P (b k)) * (U k : Op) * P (b k) := by simp only [mul_assoc]
          _ = P (b k) * (U k : Op) * P (b k) := by rw [q37, min_self]
          _ = (U k : Op) := hUb k
      change (U k : Op) - P (a k) * (U k : Op) - (U k : Op) * P (a k) +
          P (a k) * (U k : Op) * P (a k) =
        (P (b k) - P (a k)) * (U k : Op) * (P (b k) - P (a k))
      calc (U k : Op) - P (a k) * (U k : Op) - (U k : Op) * P (a k) +
              P (a k) * (U k : Op) * P (a k)
          = ((U k : Op) - P (a k) * (U k : Op)) * P (b k) -
              ((U k : Op) - P (a k) * (U k : Op)) * P (a k) := by
            rw [sub_mul, sub_mul, h3, mul_assoc (P (a k)) (U k : Op) (P (b k)), h3]; abel
        _ = ((U k : Op) - P (a k) * (U k : Op)) * (P (b k) - P (a k)) := by
            rw [mul_sub]
        _ = (P (b k) * (U k : Op) - P (a k) * (U k : Op)) * (P (b k) - P (a k)) := by
            rw [h4]
        _ = (P (b k) - P (a k)) * (U k : Op) * (P (b k) - P (a k)) := by
            rw [← sub_mul (P (b k)) (P (a k)) (U k : Op)]
    have hφT : ∀ k, φ (T k) = psi1 φ (a k) (U k) := by
      intro k; simp [T, psi1, q41, q31, q10]
    let S : A := ∑ k ∈ Finset.range M, T k
    refine finish S ?_ ?_
    · have hS1 : ‖(S : Op)‖ ≤ 1 := by
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
        rw [one_mul]
        have hSapp : (S : Op) x =
            ∑ k ∈ Finset.range M, Q (a k) (b k) ((U k : Op) (Q (a k) (b k) x)) := by
          have hScoe : (S : Op) = ∑ k ∈ Finset.range M, (T k : Op) := by
            simp [S]
          rw [hScoe]
          simp [hTcoe]
        have hsq : ‖(S : Op) x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
          rw [hSapp, q26 (fun k _ => (hab k).le) (fun k _ => hstep k)]
          calc ∑ k ∈ Finset.range M, ‖Q (a k) (b k) ((U k : Op) (Q (a k) (b k) x))‖ ^ 2
              ≤ ∑ k ∈ Finset.range M, ‖Q (a k) (b k) x‖ ^ 2 := by
                refine Finset.sum_le_sum fun k _ => ?_
                have h1 : ‖Q (a k) (b k) ((U k : Op) (Q (a k) (b k) x))‖ ≤
                    ‖Q (a k) (b k) x‖ := by
                  calc ‖Q (a k) (b k) ((U k : Op) (Q (a k) (b k) x))‖
                      ≤ ‖(U k : Op) (Q (a k) (b k) x)‖ := q39 (hab k).le _
                    _ ≤ ‖U k‖ * ‖Q (a k) (b k) x‖ := (U k : Op).le_opNorm _
                    _ ≤ 1 * ‖Q (a k) (b k) x‖ :=
                        mul_le_mul_of_nonneg_right (hUn k) (norm_nonneg _)
                    _ = ‖Q (a k) (b k) x‖ := one_mul _
                nlinarith [norm_nonneg (Q (a k) (b k) ((U k : Op) (Q (a k) (b k) x))),
                  norm_nonneg (Q (a k) (b k) x)]
            _ ≤ ‖x‖ ^ 2 := q34 (fun k _ => (hab k).le) (fun k _ => hstep k) x
        nlinarith [norm_nonneg ((S : Op) x), norm_nonneg x]
      have h1le : (1 : ℝ) ≤ Real.sqrt M := by
        rw [Real.le_sqrt (by positivity) hMpos.le]
        have : (1 : ℝ) ≤ M := by nlinarith [sq_nonneg (4 * ‖φ‖ / ε + 1)]
        linarith
      exact hS1.trans h1le
    · simp only [S, map_sum, Complex.re_sum, hφT]
      calc (M : ℝ) * (ε / 4) = ∑ _k ∈ Finset.range M, (ε / 4) := by simp
        _ ≤ ∑ k ∈ Finset.range M, (psi1 φ (a k) (U k)).re :=
          Finset.sum_le_sum fun k _ => hUre k
  · obtain ⟨a, b, U, hab, hstep, hUb, hUn, hUre⟩ := q27 hε (psi2 φ) h2
    let T (k : ℕ) : A := PA (a k) * U k - PA (a k) * U k * PA (a k)
    have hTcoe : ∀ k, (T k : Op) = P (a k) * (U k : Op) * Q (a k) (b k) := by
      intro k
      have h3 : (U k : Op) * P (b k) = (U k : Op) := by
        rw [← hUb k, mul_assoc, q37, min_self]
      change P (a k) * (U k : Op) - P (a k) * (U k : Op) * P (a k) =
        P (a k) * (U k : Op) * (P (b k) - P (a k))
      rw [mul_sub, mul_assoc (P (a k)) (U k : Op) (P (b k)), h3]
    have hφT : ∀ k, φ (T k) = psi2 φ (a k) (U k) := by
      intro k; simp [T, psi2, q41, q31, q10]
    let S : A := ∑ k ∈ Finset.range M, T k
    refine finish S ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
      have hSapp : (S : Op) x =
          ∑ k ∈ Finset.range M, P (a k) ((U k : Op) (Q (a k) (b k) x)) := by
        have hScoe : (S : Op) = ∑ k ∈ Finset.range M, (T k : Op) := by simp [S]
        rw [hScoe]; simp [hTcoe]
      have h1 : ‖(S : Op) x‖ ≤ ∑ k ∈ Finset.range M, ‖Q (a k) (b k) x‖ := by
        rw [hSapp]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        calc ‖P (a k) ((U k : Op) (Q (a k) (b k) x))‖
            ≤ ‖(U k : Op) (Q (a k) (b k) x)‖ := q38 _ _
          _ ≤ ‖U k‖ * ‖Q (a k) (b k) x‖ := (U k : Op).le_opNorm _
          _ ≤ 1 * ‖Q (a k) (b k) x‖ := mul_le_mul_of_nonneg_right (hUn k) (norm_nonneg _)
          _ = ‖Q (a k) (b k) x‖ := one_mul _
      have hcs : (∑ k ∈ Finset.range M, ‖Q (a k) (b k) x‖) ^ 2 ≤
          (M : ℝ) * ∑ k ∈ Finset.range M, ‖Q (a k) (b k) x‖ ^ 2 := by
        have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range M)
          (fun _ => (1 : ℝ)) (fun k => ‖Q (a k) (b k) x‖)
        simpa using h
      have hsq : (∑ k ∈ Finset.range M, ‖Q (a k) (b k) x‖) ^ 2 ≤ (Real.sqrt M * ‖x‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hMpos.le]
        exact hcs.trans (mul_le_mul_of_nonneg_left
          (q34 (fun k _ => (hab k).le) (fun k _ => hstep k) x) (Nat.cast_nonneg _))
      have h2 : ∑ k ∈ Finset.range M, ‖Q (a k) (b k) x‖ ≤ Real.sqrt M * ‖x‖ := by
        nlinarith [Finset.sum_nonneg (s := Finset.range M)
          (f := fun k => ‖Q (a k) (b k) x‖) (fun k _ => norm_nonneg _),
          mul_nonneg (Real.sqrt_nonneg M) (norm_nonneg x)]
      exact h1.trans h2
    · simp only [S, map_sum, Complex.re_sum, hφT]
      calc (M : ℝ) * (ε / 4) = ∑ _k ∈ Finset.range M, (ε / 4) := by simp
        _ ≤ ∑ k ∈ Finset.range M, (psi2 φ (a k) (U k)).re :=
          Finset.sum_le_sum fun k _ => hUre k
  · exact q58 φ hε M hMpos hMcontra h3

private def q24 (a b : ℕ) : StrongDual ℂ A :=
  LinearMap.mkContinuous
    { toFun := fun T : A => (T : Op) (e b) a
      map_add' := fun S T => by simp
      map_smul' := fun c T => by simp }
    1
    (fun T => by
      rw [one_mul]
      calc ‖(T : Op) (e b) a‖ ≤ ‖(T : Op) (e b)‖ := q21 _ _
        _ ≤ ‖(T : Op)‖ * ‖e b‖ := (T : Op).le_opNorm _
        _ = ‖T‖ := by rw [q68, mul_one]; rfl)

private lemma q53 (a b : ℕ) : ‖q24 a b‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- The strong dual `StrongDual ℂ A` is separable. -/
private lemma separable_dual_A : TopologicalSpace.SeparableSpace (StrongDual ℂ A) := by
  let f : (Σ n : ℕ, Fin n → Fin n → ℚ × ℚ) → StrongDual ℂ A := fun ⟨n, c⟩ =>
    ∑ a : Fin n, ∑ b : Fin n, ratC (c a b) • q24 a.val b.val
  refine ⟨Set.range f, Set.countable_range f, ?_⟩
  rw [Metric.dense_iff]
  intro φ ε hε
  obtain ⟨n, hn⟩ := q52 φ (ε / 2) (half_pos hε)
  have htrunc_eq : q10 n φ =
      ∑ a : Fin n, ∑ b : Fin n, φ (EA a.val b.val) • q24 a.val b.val := by
    ext T
    rw [q57]
    have hP : PA n * T * PA n =
        ∑ a : Fin n, ∑ b : Fin n, ((T : Op) (e b.val) a.val) • EA a.val b.val := by
      apply Subtype.ext
      change P n * (T : Op) * P n = _
      rw [q18, ← Fin.sum_univ_eq_sum_range]
      simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, EA]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Fin.sum_univ_eq_sum_range]
    rw [hP, map_sum]
    simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
      map_sum, map_smul, smul_eq_mul, q24, LinearMap.mkContinuous_apply,
      LinearMap.coe_mk, AddHom.coe_mk]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => mul_comm _ _
  let δ : ℝ := ε / (4 * ((n * n : ℕ) + 1 : ℝ))
  have hδ : 0 < δ := by positivity
  choose c hc using fun a b : Fin n => q19 (φ (EA a.val b.val)) hδ
  refine ⟨f ⟨n, c⟩, ?_, ⟨⟨n, c⟩, rfl⟩⟩
  rw [Metric.mem_ball, dist_eq_norm]
  have h1 : ‖f ⟨n, c⟩ - q10 n φ‖ ≤ ((n * n : ℕ) : ℝ) * δ := by
    rw [htrunc_eq]
    dsimp [f]
    rw [← Finset.sum_sub_distrib]
    calc ‖∑ a : Fin n, (∑ b : Fin n, ratC (c a b) • q24 a.val b.val -
            ∑ b : Fin n, φ (EA a.val b.val) • q24 a.val b.val)‖
        ≤ ∑ a : Fin n, ‖∑ b : Fin n, (ratC (c a b) - φ (EA a.val b.val)) • q24 a.val b.val‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
          rw [← Finset.sum_sub_distrib]
          exact le_of_eq (congrArg norm (Finset.sum_congr rfl fun b _ => (sub_smul _ _ _).symm))
      _ ≤ ∑ a : Fin n, ∑ b : Fin n, ‖(ratC (c a b) - φ (EA a.val b.val)) • q24 a.val b.val‖ :=
          Finset.sum_le_sum fun a _ => norm_sum_le _ _
      _ ≤ ∑ _a : Fin n, ∑ _b : Fin n, δ := by
          refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
          rw [norm_smul, norm_sub_rev]
          calc ‖φ (EA a.val b.val) - ratC (c a b)‖ * ‖q24 a.val b.val‖
              ≤ δ * 1 := mul_le_mul (hc a b).le (q53 _ _) (norm_nonneg _) hδ.le
            _ = δ := mul_one δ
      _ = ((n * n : ℕ) : ℝ) * δ := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, mul_assoc]
  have h2 : ((n * n : ℕ) : ℝ) * δ < ε / 2 := by
    dsimp [δ]
    have hpos : (0 : ℝ) < 4 * ((n * n : ℕ) + 1 : ℝ) := by positivity
    rw [mul_div_assoc', div_lt_iff₀ hpos]
    have hnn : (0 : ℝ) ≤ (n * n : ℕ) := Nat.cast_nonneg _
    nlinarith
  have hn' : ‖q10 n φ - φ‖ ≤ ε / 2 := by rwa [norm_sub_rev]
  calc ‖f ⟨n, c⟩ - φ‖
      = ‖(f ⟨n, c⟩ - q10 n φ) + (q10 n φ - φ)‖ := by abel_nf
    _ ≤ ‖f ⟨n, c⟩ - q10 n φ‖ + ‖q10 n φ - φ‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le (lt_of_le_of_lt h1 h2) hn'
    _ = ε := add_halves ε

/-! ### Part 2: CAR Algebra `M_{2^∞}` inside `Op` -/

/-- Bijection `ℕ × Fin (2^m) ≃ ℕ` via `(q, r) ↦ q * 2^m + r`. -/
private def q5 (m : ℕ) : (ℕ × Fin (2 ^ m)) ≃ ℕ where
  toFun qr := qr.1 * 2 ^ m + qr.2.val
  invFun k := (k / 2 ^ m, ⟨k % 2 ^ m, Nat.mod_lt k (by positivity)⟩)
  left_inv := fun ⟨q, r⟩ => by
    have hpos : 0 < 2 ^ m := by positivity
    ext
    · dsimp
      rw [mul_comm q (2 ^ m), Nat.mul_add_div hpos, Nat.div_eq_of_lt r.isLt, add_zero]
    · dsimp
      rw [mul_comm q (2 ^ m), Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
  right_inv k := by
    dsimp
    have := Nat.div_add_mod k (2 ^ m)
    linarith

private lemma q8 {m : ℕ} (f : ℕ → ℝ) (hf : Summable f) :
    ∑' k : ℕ, f k = ∑' q : ℕ, ∑ r : Fin (2 ^ m), f (q * 2 ^ m + r.val) := by
  rw [← (q5 m).tsum_eq f]
  have hf' : Summable (fun qr : ℕ × Fin (2 ^ m) => f (q5 m qr)) :=
    hf.comp_injective (q5 m).injective
  rw [hf'.tsum_prod]
  simp [tsum_fintype, q5]

private lemma q4 {m : ℕ} {f : ℕ → ℝ} (hf : Summable f) :
    Summable (fun q : ℕ => ∑ r : Fin (2 ^ m), f (q * 2 ^ m + r.val)) := by
  have hf' : Summable (fun qr : ℕ × Fin (2 ^ m) => f (q5 m qr)) :=
    hf.comp_injective (q5 m).injective
  exact (hf'.hasSum.prod_fiberwise fun q => hasSum_fintype _).summable

private lemma q32 (m : ℕ) {f : ℕ → ℝ} (hf0 : ∀ k, 0 ≤ f k)
    (hsum : Summable (fun q : ℕ => ∑ r : Fin (2 ^ m), f (q * 2 ^ m + r.val))) :
    Summable f := by
  rw [← (q5 m).summable_iff]
  change Summable (fun qr : ℕ × Fin (2 ^ m) => f (q5 m qr))
  rw [summable_prod_of_nonneg (fun qr => hf0 _)]
  refine ⟨fun q => (hasSum_fintype _).summable, ?_⟩
  simpa [tsum_fintype, q5] using hsum

/-- Coordinate action of `M ∈ M_{2^m}(ℂ)` on `ℓ²(ℕ)` as `M ⊗ I`. -/
private def q16 (m : ℕ) (M : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) (x : H) (k : ℕ) : ℂ :=
  ∑ r : Fin (2 ^ m), M ⟨k % 2 ^ m, Nat.mod_lt k (by positivity)⟩ r *
    x ((k / 2 ^ m) * 2 ^ m + r.val)

private lemma q50 (m : ℕ) (M : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) (x : H)
    (q : ℕ) (r : Fin (2 ^ m)) :
    q16 m M x (q * 2 ^ m + r.val) =
      ∑ r' : Fin (2 ^ m), M r r' * x (q * 2 ^ m + r'.val) := by
  have hpos : 0 < 2 ^ m := by positivity
  have hdiv : (q * 2 ^ m + r.val) / 2 ^ m = q := by
    rw [mul_comm q (2 ^ m), Nat.mul_add_div hpos, Nat.div_eq_of_lt r.isLt, add_zero]
  have hmod : (q * 2 ^ m + r.val) % 2 ^ m = r.val := by
    rw [mul_comm q (2 ^ m), Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
  unfold q16
  simp only [hdiv]
  refine Finset.sum_congr rfl fun r' _ => ?_
  have hfin : (⟨(q * 2 ^ m + r.val) % 2 ^ m, Nat.mod_lt _ hpos⟩ : Fin (2 ^ m)) = r :=
    Fin.ext hmod
  rw [hfin]

private def q29 (m : ℕ) (M : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) : ℝ :=
  ∑ r : Fin (2 ^ m), ∑ r' : Fin (2 ^ m), ‖M r r'‖ ^ 2

private lemma q61 (m : ℕ) (M : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) :
    0 ≤ q29 m M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma q30 (m : ℕ) (M : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) (x : H)
    (q : ℕ) :
    ∑ r : Fin (2 ^ m), ‖q16 m M x (q * 2 ^ m + r.val)‖ ^ 2 ≤
      q29 m M * ∑ r' : Fin (2 ^ m), ‖x (q * 2 ^ m + r'.val)‖ ^ 2 := by
  have hper : ∀ r : Fin (2 ^ m),
      ‖q16 m M x (q * 2 ^ m + r.val)‖ ^ 2 ≤
        (∑ r' : Fin (2 ^ m), ‖M r r'‖ ^ 2) * ∑ r' : Fin (2 ^ m), ‖x (q * 2 ^ m + r'.val)‖ ^ 2 := by
    intro r
    rw [q50]
    have h1 : ‖∑ r' : Fin (2 ^ m), M r r' * x (q * 2 ^ m + r'.val)‖ ≤
        ∑ r' : Fin (2 ^ m), ‖M r r'‖ * ‖x (q * 2 ^ m + r'.val)‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r' _ => ?_)
      rw [norm_mul]
    have h2 : (∑ r' : Fin (2 ^ m), ‖M r r'‖ * ‖x (q * 2 ^ m + r'.val)‖) ^ 2 ≤
        (∑ r' : Fin (2 ^ m), ‖M r r'‖ ^ 2) * ∑ r' : Fin (2 ^ m), ‖x (q * 2 ^ m + r'.val)‖ ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
    have hnn : 0 ≤ ∑ r' : Fin (2 ^ m), ‖M r r'‖ * ‖x (q * 2 ^ m + r'.val)‖ :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
    nlinarith [norm_nonneg (∑ r' : Fin (2 ^ m), M r r' * x (q * 2 ^ m + r'.val))]
  calc ∑ r : Fin (2 ^ m), ‖q16 m M x (q * 2 ^ m + r.val)‖ ^ 2
      ≤ ∑ r : Fin (2 ^ m), ((∑ r' : Fin (2 ^ m), ‖M r r'‖ ^ 2) *
          ∑ r' : Fin (2 ^ m), ‖x (q * 2 ^ m + r'.val)‖ ^ 2) :=
        Finset.sum_le_sum fun r _ => hper r
    _ = q29 m M * ∑ r' : Fin (2 ^ m), ‖x (q * 2 ^ m + r'.val)‖ ^ 2 := by
        rw [← Finset.sum_mul]; rfl

private lemma q40 (m : ℕ) (M : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) (x : H) :
    Memℓp (q16 m M x) 2 := by
  refine q46 (q32 m (fun _ => sq_nonneg _) ?_)
  refine Summable.of_nonneg_of_le (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (q30 m M x) ?_
  exact (q4 (m := m) (q0 x)).mul_left (q29 m M)

private def Phi (m : ℕ) (M : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) : Op :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨q16 m M x, q40 m M x⟩
      map_add' := fun x y => H_ext fun k => by
        change q16 m M (x + y) k = q16 m M x k + q16 m M y k
        simp [q16, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x => H_ext fun k => by
        change q16 m M (c • x) k = c * q16 m M x k
        simp [q16, Finset.mul_sum, mul_left_comm] }
    (Real.sqrt (q29 m M))
    (fun x => by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hsq : ‖(⟨q16 m M x, q40 m M x⟩ : H)‖ ^ 2 ≤
          (Real.sqrt (q29 m M) * ‖x‖) ^ 2 := by
        rw [q3, q8 (m := m) _ (q0 _),
          mul_pow, Real.sq_sqrt (q61 m M), q3,
          q8 (m := m) _ (q0 x), ← tsum_mul_left]
        refine (q4 (m := m) (q0 _)).tsum_le_tsum
          (q30 m M x)
          ((q4 (m := m) (q0 x)).mul_left _)
      nlinarith [norm_nonneg (⟨q16 m M x, q40 m M x⟩ : H),
        mul_nonneg (Real.sqrt_nonneg (q29 m M)) (norm_nonneg x)])

private lemma q20 (m : ℕ) (M : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) (x : H)
    (k : ℕ) : Phi m M x k = q16 m M x k := rfl

private lemma q6 (m : ℕ) (M : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) (x : H)
    (q : ℕ) (r : Fin (2 ^ m)) :
    Phi m M x (q * 2 ^ m + r.val) = ∑ r' : Fin (2 ^ m), M r r' * x (q * 2 ^ m + r'.val) :=
  q50 m M x q r

private lemma q36 (m : ℕ) (M : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) :
    ‖Phi m M‖ ≤ Real.sqrt (q29 m M) :=
  LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _

private lemma q64 (m : ℕ) : Phi m 1 = 1 := by
  ext x k
  obtain ⟨⟨q, r⟩, rfl⟩ := (q5 m).surjective k
  dsimp [q5]
  rw [q6]
  simp [Matrix.one_apply]

private lemma q69 (m : ℕ) : Phi m 0 = 0 := by
  ext x k
  simp [q20, q16]

private lemma q65 (m : ℕ) (M N : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) :
    Phi m (M + N) = Phi m M + Phi m N := by
  ext x k
  simp [q20, q16, add_mul, Finset.sum_add_distrib]

private lemma q70 (m : ℕ) (c : ℂ) (M : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) :
    Phi m (c • M) = c • Phi m M := by
  ext x k
  simp [q20, q16, Finset.mul_sum, mul_assoc]

private lemma q66 (m : ℕ) (M N : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) :
    Phi m (M * N) = Phi m M * Phi m N := by
  ext x k
  obtain ⟨⟨q, r⟩, rfl⟩ := (q5 m).surjective k
  dsimp [q5]
  change Phi m (M * N) x (q * 2 ^ m + r.val) = Phi m M (Phi m N x) (q * 2 ^ m + r.val)
  rw [q6, q6]
  simp_rw [q6, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

private lemma q75 (m : ℕ) (M : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) :
    star (Phi m M) = Phi m M.conjTranspose := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  refine ((ContinuousLinearMap.eq_adjoint_iff (Phi m M.conjTranspose) (Phi m M)).mpr
    fun x y => ?_).symm
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  have hsum1 : Summable fun k => ⟪Phi m M.conjTranspose x k, y k⟫_ℂ :=
    lp.summable_inner (Phi m M.conjTranspose x) y
  have hsum2 : Summable fun k => ⟪x k, Phi m M y k⟫_ℂ :=
    lp.summable_inner x (Phi m M y)
  rw [← (q5 m).tsum_eq (fun k => ⟪Phi m M.conjTranspose x k, y k⟫_ℂ),
    ← (q5 m).tsum_eq (fun k => ⟪x k, Phi m M y k⟫_ℂ)]
  have hs1' : Summable (fun c : ℕ × Fin (2 ^ m) =>
      ⟪Phi m M.conjTranspose x (q5 m c), y (q5 m c)⟫_ℂ) :=
    hsum1.comp_injective (q5 m).injective
  have hs2' : Summable (fun c : ℕ × Fin (2 ^ m) =>
      ⟪x (q5 m c), Phi m M y (q5 m c)⟫_ℂ) :=
    hsum2.comp_injective (q5 m).injective
  rw [hs1'.tsum_prod, hs2'.tsum_prod]
  congr 1; ext q
  simp only [q5, Equiv.coe_fn_mk, tsum_fintype]
  have h1 : ∀ r : Fin (2 ^ m),
      ⟪Phi m M.conjTranspose x (q * 2 ^ m + r.val), y (q * 2 ^ m + r.val)⟫_ℂ =
        ∑ r' : Fin (2 ^ m), M r' r * (starRingEnd ℂ) (x (q * 2 ^ m + r'.val)) *
          y (q * 2 ^ m + r.val) := by
    intro r
    rw [q6, RCLike.inner_apply, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r' _ => ?_
    simp only [Matrix.conjTranspose_apply, map_mul, Complex.star_def, starRingEnd_self_apply]
    ring
  have h2 : ∀ r : Fin (2 ^ m),
      ⟪x (q * 2 ^ m + r.val), Phi m M y (q * 2 ^ m + r.val)⟫_ℂ =
        ∑ r' : Fin (2 ^ m), M r r' * (starRingEnd ℂ) (x (q * 2 ^ m + r.val)) *
          y (q * 2 ^ m + r'.val) := by
    intro r
    rw [q6, RCLike.inner_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r' _ => by ring
  simp_rw [h1, h2]
  exact Finset.sum_comm

/-- Block-diagonal lifting `M ∈ M_{2^m} ↦ diag(M, M) ∈ M_{2^{m+1}}`. -/
private def q48 (m : ℕ) (M : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) :
    Matrix (Fin (2 ^ (m + 1))) (Fin (2 ^ (m + 1))) ℂ :=
  fun i j =>
    if i.val / 2 ^ m = j.val / 2 ^ m then
      M ⟨i.val % 2 ^ m, Nat.mod_lt _ (by positivity)⟩
        ⟨j.val % 2 ^ m, Nat.mod_lt _ (by positivity)⟩
    else 0

private lemma q67 (m : ℕ) (M : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) :
    Phi (m + 1) (q48 m M) = Phi m M := by
  ext x k
  obtain ⟨⟨q, r⟩, rfl⟩ := (q5 (m + 1)).surjective k
  dsimp [q5]
  rw [q6]
  have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
  have hpos : 0 < 2 ^ m := by positivity
  let b : ℕ := r.val / 2 ^ m
  let r0 : Fin (2 ^ m) := ⟨r.val % 2 ^ m, Nat.mod_lt _ hpos⟩
  have hb : b < 2 := by
    have h1 : r.val < 2 ^ m * 2 := by
      have : r.val < 2 ^ (m + 1) := r.isLt
      linarith
    exact Nat.div_lt_of_lt_mul h1
  have hdecomp : q * 2 ^ (m + 1) + r.val = (2 * q + b) * 2 ^ m + r0.val := by
    have hrm : 2 ^ m * b + r0.val = r.val := Nat.div_add_mod r.val (2 ^ m)
    have hq : q * 2 ^ (m + 1) = q * (2 * 2 ^ m) := by rw [hpow]
    linarith
  rw [hdecomp, q6]
  let emb : Fin (2 ^ m) → Fin (2 ^ (m + 1)) := fun s =>
    ⟨b * 2 ^ m + s.val, by
      have : b ≤ 1 := Nat.lt_succ_iff.mp hb
      nlinarith [s.isLt, hpow]⟩
  have hemb_inj : Function.Injective emb := by
    intro s1 s2 h
    have hv := congrArg Fin.val h
    dsimp [emb] at hv
    exact Fin.ext (by omega)
  have hrhs : ∑ r' : Fin (2 ^ (m + 1)),
      q48 m M r r' * x (q * 2 ^ (m + 1) + r'.val) =
      ∑ r' ∈ Finset.univ.image emb, q48 m M r r' * x (q * 2 ^ (m + 1) + r'.val) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun r' _ hr' => ?_
    have hne : r.val / 2 ^ m ≠ r'.val / 2 ^ m := by
      intro heq
      apply hr'
      rw [Finset.mem_image]
      refine ⟨⟨r'.val % 2 ^ m, Nat.mod_lt _ hpos⟩, Finset.mem_univ _, ?_⟩
      apply Fin.ext
      dsimp [emb, b]
      rw [heq]
      have := Nat.div_add_mod r'.val (2 ^ m)
      linarith
    simp [q48, hne]
  rw [hrhs, Finset.sum_image (fun s1 _ s2 _ h => hemb_inj h)]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hdiv : (emb s).val / 2 ^ m = b := by
    dsimp [emb]
    rw [mul_comm b (2 ^ m), Nat.mul_add_div hpos, Nat.div_eq_of_lt s.isLt, add_zero]
  have hmod : (emb s).val % 2 ^ m = s.val := by
    dsimp [emb]
    rw [mul_comm b (2 ^ m), Nat.mul_add_mod, Nat.mod_eq_of_lt s.isLt]
  have hcoord : q * 2 ^ (m + 1) + (emb s).val = (2 * q + b) * 2 ^ m + s.val := by
    dsimp [emb]; rw [hpow]; ring
  simp only [q48, hdiv, b, ↓reduceIte, hcoord]
  congr 1
  congr 1
  exact Fin.ext hmod

private lemma q33 {m n : ℕ} (h : m ≤ n) (M : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) :
    ∃ N : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ, Phi n N = Phi m M := by
  induction n, h using Nat.le_induction with
  | base => exact ⟨M, rfl⟩
  | succ k _ ih =>
    obtain ⟨N, hN⟩ := ih
    exact ⟨q48 k N, (q67 k N).trans hN⟩

/-- Directed union `B0_sub = ⋃ m, range (Phi m)` as a `StarSubalgebra ℂ Op`. -/
private def q59 : StarSubalgebra ℂ Op where
  carrier := {T : Op | ∃ m M, Phi m M = T}
  mul_mem' := by
    rintro S T ⟨m, M, rfl⟩ ⟨n, N, rfl⟩
    obtain ⟨M', hM'⟩ := q33 (le_max_left m n) M
    obtain ⟨N', hN'⟩ := q33 (le_max_right m n) N
    exact ⟨max m n, M' * N', by rw [q66, hM', hN']⟩
  one_mem' := ⟨0, 1, q64 0⟩
  add_mem' := by
    rintro S T ⟨m, M, rfl⟩ ⟨n, N, rfl⟩
    obtain ⟨M', hM'⟩ := q33 (le_max_left m n) M
    obtain ⟨N', hN'⟩ := q33 (le_max_right m n) N
    exact ⟨max m n, M' + N', by rw [q65, hM', hN']⟩
  zero_mem' := ⟨0, 0, q69 0⟩
  algebraMap_mem' c := ⟨0, c • (1 : Matrix (Fin (2 ^ 0)) (Fin (2 ^ 0)) ℂ), by
    rw [q70, q64]; rfl⟩
  star_mem' := by
    rintro T ⟨m, M, rfl⟩
    exact ⟨m, M.conjTranspose, (q75 m M).symm⟩

private def B_sub : StarSubalgebra ℂ Op :=
  q59.topologicalClosure

private abbrev B := ↥B_sub

private instance instClosedB : IsClosed (B_sub : Set Op) :=
  q59.isClosed_topologicalClosure

private instance instCStarB : CStarAlgebra B :=
  StarSubalgebra.cstarAlgebra B_sub

private def PhiB (m : ℕ) (M : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) : B :=
  ⟨Phi m M, q59.le_topologicalClosure ⟨m, M, rfl⟩⟩

/-- `B` is separable. -/
private lemma separable_B : TopologicalSpace.SeparableSpace B := by
  let f : (Σ m : ℕ, Fin (2 ^ m) → Fin (2 ^ m) → ℚ × ℚ) → B := fun ⟨m, c⟩ =>
    PhiB m (fun i j => ratC (c i j))
  refine ⟨Set.range f, Set.countable_range f, ?_⟩
  rw [Metric.dense_iff]
  intro T ε hε
  have hT : (T : Op) ∈ closure (q59 : Set Op) := T.property
  rw [Metric.mem_closure_iff] at hT
  obtain ⟨S, ⟨m, M, rfl⟩, hST⟩ := hT (ε / 2) (half_pos hε)
  let Ndim : ℕ := 2 ^ m
  let δ : ℝ := ε / (4 * (Ndim + 1 : ℝ))
  have hδ : 0 < δ := by positivity
  choose c hc using fun i j : Fin (2 ^ m) => q19 (M i j) hδ
  refine ⟨f ⟨m, c⟩, ?_, ⟨⟨m, c⟩, rfl⟩⟩
  rw [Metric.mem_ball, dist_eq_norm]
  let Cmat : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ := fun i j => ratC (c i j)
  let Dmat : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ := fun i j => ratC (c i j) - M i j
  change ‖Phi m Cmat - (T : Op)‖ < ε
  have hdiff : Phi m Cmat - Phi m M = Phi m Dmat := by
    have h1 : Cmat = Dmat + M := by
      ext i j; rw [Matrix.add_apply]; simp [Cmat, Dmat]
    conv_lhs => rw [h1, q65]
    abel
  have hfrob : q29 m Dmat ≤ (Ndim : ℝ) ^ 2 * δ ^ 2 := by
    dsimp [q29, Dmat]
    calc ∑ i : Fin (2 ^ m), ∑ j : Fin (2 ^ m), ‖ratC (c i j) - M i j‖ ^ 2
        ≤ ∑ _i : Fin (2 ^ m), ∑ _j : Fin (2 ^ m), δ ^ 2 := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          rw [norm_sub_rev]
          nlinarith [(hc i j).le, norm_nonneg (M i j - ratC (c i j))]
      _ = (Ndim : ℝ) ^ 2 * δ ^ 2 := by
          simp [Ndim, sq, mul_assoc]
  have h1 : ‖Phi m Cmat - Phi m M‖ ≤ (Ndim : ℝ) * δ := by
    rw [hdiff]
    calc ‖Phi m Dmat‖
        ≤ Real.sqrt (q29 m Dmat) := q36 _ _
      _ ≤ Real.sqrt (((Ndim : ℝ) * δ) ^ 2) := by
          refine Real.sqrt_le_sqrt ?_
          rw [mul_pow]; exact hfrob
      _ = (Ndim : ℝ) * δ := Real.sqrt_sq (by positivity)
  have h2 : (Ndim : ℝ) * δ < ε / 2 := by
    dsimp [δ]
    have hpos : (0 : ℝ) < 4 * ((Ndim : ℝ) + 1) := by positivity
    rw [mul_div_assoc', div_lt_iff₀ hpos]
    have hnn : (0 : ℝ) ≤ (Ndim : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hST' : ‖Phi m M - (T : Op)‖ < ε / 2 := by
    rwa [dist_eq_norm, norm_sub_rev] at hST
  calc ‖Phi m Cmat - (T : Op)‖
      = ‖(Phi m Cmat - Phi m M) + (Phi m M - (T : Op))‖ := by abel_nf
    _ ≤ ‖Phi m Cmat - Phi m M‖ + ‖Phi m M - (T : Op)‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add (lt_of_le_of_lt h1 h2) hST'
    _ = ε := add_halves ε

/-- `B` is infinite-dimensional. -/
private lemma not_finiteDimensional_B : ¬ FiniteDimensional ℂ B := by
  let diagProj (k : ℕ) : B :=
    PhiB (k + 1) (fun i j => if i.val = 2 ^ k ∧ j.val = 2 ^ k then 1 else 0)
  refine q12 (v := diagProj) ?_
  rw [linearIndependent_iff']
  intro s g hg j hj
  have heval : ∀ k : ℕ, (diagProj k : Op) (e (2 ^ j)) (2 ^ j) = if k = j then 1 else 0 := by
    intro k
    change q16 (k + 1) (fun i j => if i.val = 2 ^ k ∧ j.val = 2 ^ k then 1 else 0)
      (e (2 ^ j)) (2 ^ j) = if k = j then 1 else 0
    unfold q16
    by_cases hkj : k = j
    · subst hkj
      have hlt : 2 ^ k < 2 ^ (k + 1) := by
        have : 0 < 2 ^ k := by positivity
        rw [pow_succ]; omega
      have hmod : 2 ^ k % 2 ^ (k + 1) = 2 ^ k := Nat.mod_eq_of_lt hlt
      have hdiv : 2 ^ k / 2 ^ (k + 1) = 0 := Nat.div_eq_of_lt hlt
      rw [if_pos rfl, Finset.sum_eq_single (⟨2 ^ k, hlt⟩ : Fin (2 ^ (k + 1)))]
      · simp [hmod, hdiv, q55]
      · intro r _ hr
        have : r.val ≠ 2 ^ k := fun h => hr (Fin.ext h)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg hkj]
      refine Finset.sum_eq_zero fun r _ => ?_
      have hne : 2 ^ j % 2 ^ (k + 1) ≠ 2 ^ k := by
        rcases lt_or_gt_of_ne hkj with hlt | hgt
        · have hdvd : 2 ^ (k + 1) ∣ 2 ^ j := pow_dvd_pow 2 hlt
          rw [Nat.mod_eq_zero_of_dvd hdvd]
          exact (by positivity : 0 < 2 ^ k).ne
        · have hlt1 : 2 ^ j < 2 ^ k := Nat.pow_lt_pow_right (by norm_num) hgt
          have hlt2 : 2 ^ k < 2 ^ (k + 1) := by
            have : 0 < 2 ^ k := by positivity
            rw [pow_succ]; omega
          rw [Nat.mod_eq_of_lt (lt_trans hlt1 hlt2)]
          exact hlt1.ne
      simp [hne]
  have heval_sum : ∀ t : Finset ℕ,
      ((∑ k ∈ t, g k • diagProj k : B) : Op) (e (2 ^ j)) (2 ^ j) =
        ∑ k ∈ t, g k * ((diagProj k : Op) (e (2 ^ j)) (2 ^ j)) := by
    intro t
    induction t using Finset.cons_induction with
    | empty => simp
    | cons a t ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons]
      have h1 : ((g a • diagProj a + ∑ k ∈ t, g k • diagProj k : B) : Op) (e (2 ^ j)) (2 ^ j) =
          g a * ((diagProj a : Op) (e (2 ^ j)) (2 ^ j)) +
            ((∑ k ∈ t, g k • diagProj k : B) : Op) (e (2 ^ j)) (2 ^ j) := by
        rw [AddMemClass.coe_add, add_apply, lp.coeFn_add, Pi.add_apply,
          SetLike.val_smul, smul_apply, lp.coeFn_smul, Pi.smul_apply,
          smul_eq_mul]
      rw [h1, ih]
  have hval := congrArg (fun T : B => (T : Op) (e (2 ^ j)) (2 ^ j)) hg
  rw [heval_sum s] at hval
  have hzero : ((0 : B) : Op) (e (2 ^ j)) (2 ^ j) = 0 := by simp
  rw [hzero] at hval
  have hsingle : ∑ k ∈ s, g k * ((diagProj k : Op) (e (2 ^ j)) (2 ^ j)) = g j := by
    simp_rw [heval]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [hkj]
    · intro h; exact absurd hj h
  rwa [hsingle] at hval

private lemma q28 (m : ℕ) (u : Fin (2 ^ m) → ℂ)
    (hu1 : ∑ r : Fin (2 ^ m), ‖u r‖ ^ 2 = 1) (a : Fin (2 ^ m)) (z w : H)
    (hw_block : ∀ q (r : Fin (2 ^ m)),
      w (q * 2 ^ m + r.val) =
        if r = a then ∑ r' : Fin (2 ^ m), star (u r') * z (q * 2 ^ m + r'.val) else 0) :
    ‖w‖ ≤ ‖z‖ := by
  have hfw : Summable (fun q : ℕ => ∑ r : Fin (2 ^ m), ‖w (q * 2 ^ m + r.val)‖ ^ 2) :=
    q4 (m := m) (f := fun k => ‖w k‖ ^ 2) (q0 w)
  have hfz : Summable (fun q : ℕ => ∑ r : Fin (2 ^ m), ‖z (q * 2 ^ m + r.val)‖ ^ 2) :=
    q4 (m := m) (f := fun k => ‖z k‖ ^ 2) (q0 z)
  have hpt : ∀ q : ℕ,
      (∑ r : Fin (2 ^ m), ‖w (q * 2 ^ m + r.val)‖ ^ 2) ≤
        ∑ r : Fin (2 ^ m), ‖z (q * 2 ^ m + r.val)‖ ^ 2 := by
    intro q
    have hblock : ∑ r : Fin (2 ^ m), ‖w (q * 2 ^ m + r.val)‖ ^ 2 =
        ‖∑ r' : Fin (2 ^ m), star (u r') * z (q * 2 ^ m + r'.val)‖ ^ 2 := by
      rw [Finset.sum_eq_single a]
      · rw [hw_block q a, if_pos rfl]
      · intro r _ hra; rw [hw_block q r, if_neg hra]; simp
      · intro h; exact absurd (Finset.mem_univ a) h
    rw [hblock]
    have h1 : ‖∑ r' : Fin (2 ^ m), star (u r') * z (q * 2 ^ m + r'.val)‖ ≤
        ∑ r' : Fin (2 ^ m), ‖u r'‖ * ‖z (q * 2 ^ m + r'.val)‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r' _ => ?_)
      rw [norm_mul, norm_star]
    have h2 : (∑ r' : Fin (2 ^ m), ‖u r'‖ * ‖z (q * 2 ^ m + r'.val)‖) ^ 2 ≤
        (∑ r' : Fin (2 ^ m), ‖u r'‖ ^ 2) * ∑ r' : Fin (2 ^ m), ‖z (q * 2 ^ m + r'.val)‖ ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
    rw [hu1, one_mul] at h2
    have hnn : 0 ≤ ∑ r' : Fin (2 ^ m), ‖u r'‖ * ‖z (q * 2 ^ m + r'.val)‖ :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
    nlinarith [norm_nonneg (∑ r' : Fin (2 ^ m), star (u r') * z (q * 2 ^ m + r'.val))]
  have hsq : ‖w‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [q3 w, q8 (m := m) (fun k => ‖w k‖ ^ 2) (q0 w),
      q3 z, q8 (m := m) (fun k => ‖z k‖ ^ 2) (q0 z)]
    exact hfw.tsum_le_tsum hpt hfz
  nlinarith [norm_nonneg w, norm_nonneg z]

private lemma q54 (m : ℕ) (u : Fin (2 ^ m) → ℂ)
    (hu1 : ∑ r : Fin (2 ^ m), ‖u r‖ ^ 2 = 1) (a : Fin (2 ^ m)) (z : H) :
    ‖Phi m (fun i j => if i = a then star (u j) else 0) z‖ ≤ ‖z‖ := by
  let M : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ := fun i j => if i = a then star (u j) else 0
  refine q28 m u hu1 a z (Phi m M z) fun q r => ?_
  rw [q6 m M z q r]
  by_cases hra : r = a
  · subst hra; simp [M]
  · simp [M, hra]

private lemma q42 (m : ℕ) (v : Fin (2 ^ m) → ℂ)
    (hv1 : ∑ r : Fin (2 ^ m), ‖v r‖ ^ 2 = 1) (x : H) :
    ∑ a : Fin (2 ^ m), ‖Phi m (fun i j => if j = a then v i else 0) x‖ ^ 2 = ‖x‖ ^ 2 := by
  let Bmat (a : Fin (2 ^ m)) : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ :=
    fun i j => if j = a then v i else 0
  change ∑ a : Fin (2 ^ m), ‖Phi m (Bmat a) x‖ ^ 2 = ‖x‖ ^ 2
  have hts : ∀ a : Fin (2 ^ m),
      ‖Phi m (Bmat a) x‖ ^ 2 =
        ∑' q : ℕ, ∑ r : Fin (2 ^ m), ‖Phi m (Bmat a) x (q * 2 ^ m + r.val)‖ ^ 2 := fun a => by
    rw [q3, q8 (m := m) (fun k => ‖Phi m (Bmat a) x k‖ ^ 2)
      (q0 _)]
  simp_rw [hts]
  rw [← Summable.tsum_finsetSum fun a _ =>
    q4 (m := m) (q0 (Phi m (Bmat a) x))]
  rw [q3, q8 (m := m) (fun k => ‖x k‖ ^ 2) (q0 x)]
  congr 1; ext q
  have hper : ∀ a : Fin (2 ^ m),
      ∑ r : Fin (2 ^ m), ‖Phi m (Bmat a) x (q * 2 ^ m + r.val)‖ ^ 2 =
        ‖x (q * 2 ^ m + a.val)‖ ^ 2 := by
    intro a
    have hterm : ∀ r : Fin (2 ^ m),
        Phi m (Bmat a) x (q * 2 ^ m + r.val) = v r * x (q * 2 ^ m + a.val) := by
      intro r
      rw [q6]
      rw [Finset.sum_eq_single a]
      · simp [Bmat]
      · intro r' _ hr'; simp [Bmat, hr']
      · intro h; exact absurd (Finset.mem_univ a) h
    simp_rw [hterm, norm_mul, mul_pow, ← Finset.sum_mul, hv1, one_mul]
  simp_rw [hper]

/-- Contraction bound for `X ↦ ∑_a Φ(A_a) * X * Φ(B_a)` where `A_a = |e_a⟩⟨u|`, `B_a = |v⟩⟨e_a|`. -/
private lemma q25 (m : ℕ) (u v : Fin (2 ^ m) → ℂ)
    (hu1 : ∑ r : Fin (2 ^ m), ‖u r‖ ^ 2 = 1) (hv1 : ∑ r : Fin (2 ^ m), ‖v r‖ ^ 2 = 1)
    (X : Op) :
    ‖∑ a : Fin (2 ^ m),
      Phi m (fun i j => if i = a then star (u j) else 0) * X *
      Phi m (fun i j => if j = a then v i else 0)‖ ≤ ‖X‖ := by
  let Amat (a : Fin (2 ^ m)) : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ :=
    fun i j => if i = a then star (u j) else 0
  let Bmat (a : Fin (2 ^ m)) : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ :=
    fun i j => if j = a then v i else 0
  change ‖∑ a : Fin (2 ^ m), Phi m (Amat a) * X * Phi m (Bmat a)‖ ≤ ‖X‖
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg X) fun x => ?_
  let y (a : Fin (2 ^ m)) : H := Phi m (Amat a) (X (Phi m (Bmat a) x))
  have hcoord : ∀ q (r : Fin (2 ^ m)),
      (∑ a : Fin (2 ^ m), Phi m (Amat a) * X * Phi m (Bmat a)) x (q * 2 ^ m + r.val) =
        y r (q * 2 ^ m + r.val) := by
    intro q r
    have hsum : (∑ a : Fin (2 ^ m), Phi m (Amat a) * X * Phi m (Bmat a)) x =
        ∑ a : Fin (2 ^ m), y a := by
      simp [y, ContinuousLinearMap.mul_apply]
    rw [hsum, lp.coeFn_sum, Finset.sum_apply, Finset.sum_eq_single r]
    · intro a _ har
      dsimp only [y]
      rw [q6]
      simp [Amat, Ne.symm har]
    · intro h; exact absurd (Finset.mem_univ r) h
  have hdisj : ‖(∑ a : Fin (2 ^ m), Phi m (Amat a) * X * Phi m (Bmat a)) x‖ ^ 2 =
      ∑ a : Fin (2 ^ m), ‖y a‖ ^ 2 := by
    rw [q3,
      q8 (m := m)
        (fun k => ‖(∑ a : Fin (2 ^ m), Phi m (Amat a) * X * Phi m (Bmat a)) x k‖ ^ 2)
        (q0 _)]
    have hts : ∀ a : Fin (2 ^ m),
        ‖y a‖ ^ 2 = ∑' q : ℕ, ∑ r : Fin (2 ^ m), ‖y a (q * 2 ^ m + r.val)‖ ^ 2 := fun a => by
      rw [q3, q8 (m := m) (fun k => ‖y a k‖ ^ 2) (q0 _)]
    simp_rw [hts]
    rw [← Summable.tsum_finsetSum fun a _ =>
      q4 (m := m) (q0 (y a))]
    congr 1; ext q
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hcoord q r]
    symm
    rw [Finset.sum_eq_single r]
    · intro s _ hsr
      dsimp only [y]
      rw [q6]; simp [Amat, hsr]
    · intro h; exact absurd (Finset.mem_univ r) h
  have hB_sum : ∑ a : Fin (2 ^ m), ‖Phi m (Bmat a) x‖ ^ 2 = ‖x‖ ^ 2 :=
    q42 m v hv1 x
  have hsq : ‖(∑ a : Fin (2 ^ m), Phi m (Amat a) * X * Phi m (Bmat a)) x‖ ^ 2 ≤
      (‖X‖ * ‖x‖) ^ 2 := by
    rw [hdisj, mul_pow, ← hB_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    have h1 : ‖y a‖ ≤ ‖X‖ * ‖Phi m (Bmat a) x‖ :=
      (q54 m u hu1 a _).trans (X.le_opNorm _)
    rw [← mul_pow]
    nlinarith [norm_nonneg (y a), mul_nonneg (norm_nonneg X) (norm_nonneg (Phi m (Bmat a) x))]
  nlinarith [norm_nonneg ((∑ a : Fin (2 ^ m), Phi m (Amat a) * X * Phi m (Bmat a)) x),
    mul_nonneg (norm_nonneg X) (norm_nonneg x)]

private lemma q78 (m : ℕ) {ι : Type*} (s : Finset ι)
    (F : ι → Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) :
    Phi m (∑ a ∈ s, F a) = ∑ a ∈ s, Phi m (F a) := by
  induction s using Finset.cons_induction with
  | empty => simp [q69]
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, q65, ih]

/-- `B` is simple. -/
private lemma isSimple_B : OMA.S_mo_156621.IsSimple B := by
  intro I _ hIideal
  by_cases hbot : I = ⊥
  · exact Or.inl hbot
  · right
    have hne : ∃ S ∈ I, S ≠ 0 := by
      by_contra h
      push Not at h
      apply hbot
      ext S
      simp only [Submodule.mem_bot]
      exact ⟨fun hS => h S hS, fun hS => hS ▸ I.zero_mem⟩
    obtain ⟨S0, hS0I, hS0ne⟩ := hne
    have hS0pos : 0 < ‖S0‖ := norm_pos_iff.mpr hS0ne
    let S : B := ((‖S0‖⁻¹ : ℝ) : ℂ) • S0
    have hSI : S ∈ I := I.smul_mem _ hS0I
    have hSnorm : ‖S‖ = 1 := by
      simp only [S, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hS0pos.le),
        inv_mul_cancel₀ hS0pos.ne']
    have hSclos : (S : Op) ∈ closure (q59 : Set Op) := S.property
    rw [Metric.mem_closure_iff] at hSclos
    obtain ⟨_, ⟨m, M, rfl⟩, hSM⟩ := hSclos (1 / 8) (by norm_num)
    have hSMnorm : ‖(S : Op) - Phi m M‖ < 1 / 8 := by rwa [← dist_eq_norm]
    have hMnorm : 7 / 8 < ‖Phi m M‖ := by
      have h1 : ‖(S : Op)‖ ≤ ‖Phi m M‖ + ‖(S : Op) - Phi m M‖ := by
        calc ‖(S : Op)‖ = ‖Phi m M + ((S : Op) - Phi m M)‖ := by abel_nf
          _ ≤ ‖Phi m M‖ + ‖(S : Op) - Phi m M‖ := norm_add_le _ _
      have hSn : ‖(S : Op)‖ = 1 := hSnorm
      linarith
    have hex_v : ∃ v : Fin (2 ^ m) → ℂ,
        (∑ r : Fin (2 ^ m), ‖v r‖ ^ 2 = 1) ∧
        (3 / 4 : ℝ) ^ 2 < ∑ r : Fin (2 ^ m), ‖∑ r' : Fin (2 ^ m), M r r' * v r'‖ ^ 2 := by
      by_contra hno
      push Not at hno
      have hall : ∀ v : Fin (2 ^ m) → ℂ,
          ∑ r : Fin (2 ^ m), ‖∑ r' : Fin (2 ^ m), M r r' * v r'‖ ^ 2 ≤
            (3 / 4 : ℝ) ^ 2 * ∑ r : Fin (2 ^ m), ‖v r‖ ^ 2 := by
        intro v
        by_cases hv : ∑ r : Fin (2 ^ m), ‖v r‖ ^ 2 = 0
        · have hv0 : ∀ r, v r = 0 := fun r => by
            have hle : ‖v r‖ ^ 2 ≤ ∑ r' : Fin (2 ^ m), ‖v r'‖ ^ 2 :=
              Finset.single_le_sum (f := fun r' => ‖v r'‖ ^ 2) (fun _ _ => sq_nonneg _)
                (Finset.mem_univ r)
            rw [hv] at hle
            have : ‖v r‖ = 0 := by nlinarith [norm_nonneg (v r)]
            exact norm_eq_zero.mp this
          simp [hv0]
        · have hvpos : 0 < ∑ r : Fin (2 ^ m), ‖v r‖ ^ 2 :=
            lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hv)
          let α : ℝ := Real.sqrt (∑ r : Fin (2 ^ m), ‖v r‖ ^ 2)
          have hαpos : 0 < α := Real.sqrt_pos.mpr hvpos
          let u : Fin (2 ^ m) → ℂ := fun r => ((α⁻¹ : ℝ) : ℂ) * v r
          have hu1 : ∑ r : Fin (2 ^ m), ‖u r‖ ^ 2 = 1 := by
            simp only [u, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (inv_nonneg.mpr hαpos.le), mul_pow, ← Finset.mul_sum]
            rw [inv_pow, Real.sq_sqrt hvpos.le, inv_mul_cancel₀ hvpos.ne']
          have hu := hno u hu1
          have hscale : ∑ r : Fin (2 ^ m), ‖∑ r' : Fin (2 ^ m), M r r' * u r'‖ ^ 2 =
              α⁻¹ ^ 2 * ∑ r : Fin (2 ^ m), ‖∑ r' : Fin (2 ^ m), M r r' * v r'‖ ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => ?_
            have hlin : (∑ r' : Fin (2 ^ m), M r r' * u r') =
                ((α⁻¹ : ℝ) : ℂ) * ∑ r' : Fin (2 ^ m), M r r' * v r' := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun r' _ => by dsimp [u]; ring
            rw [hlin, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (inv_nonneg.mpr hαpos.le), mul_pow]
          rw [hscale, inv_pow, Real.sq_sqrt hvpos.le] at hu
          have := (inv_mul_le_iff₀ hvpos).mp hu
          linarith
      have hle : ‖Phi m M‖ ≤ 3 / 4 := by
        refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x => ?_
        have hsq : ‖Phi m M x‖ ^ 2 ≤ (3 / 4 * ‖x‖) ^ 2 := by
          rw [q3, q8 (m := m) _ (q0 _),
            mul_pow, q3, q8 (m := m) _ (q0 x),
            ← tsum_mul_left]
          refine (q4 (m := m) (q0 _)).tsum_le_tsum
            (fun q => ?_)
            ((q4 (m := m) (q0 x)).mul_left _)
          simpa only [q6] using hall (fun r => x (q * 2 ^ m + r.val))
        nlinarith [norm_nonneg (Phi m M x), norm_nonneg x]
      linarith
    obtain ⟨v, hv1, hMv⟩ := hex_v
    let w : Fin (2 ^ m) → ℂ := fun r => ∑ r' : Fin (2 ^ m), M r r' * v r'
    let c : ℝ := Real.sqrt (∑ r : Fin (2 ^ m), ‖w r‖ ^ 2)
    have hc_gt : 3 / 4 < c := by
      have : Real.sqrt ((3 / 4 : ℝ) ^ 2) < c := Real.sqrt_lt_sqrt (by norm_num) hMv
      rwa [Real.sqrt_sq (by norm_num)] at this
    have hc_pos : 0 < c := by linarith
    let u : Fin (2 ^ m) → ℂ := fun r => ((c⁻¹ : ℝ) : ℂ) * w r
    have hu1 : ∑ r : Fin (2 ^ m), ‖u r‖ ^ 2 = 1 := by
      simp only [u, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le), mul_pow, ← Finset.mul_sum]
      rw [inv_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
        inv_mul_cancel₀ (by positivity)]
    have huw : ∑ r : Fin (2 ^ m), star (u r) * w r = (c : ℂ) := by
      have h1 : ∑ r : Fin (2 ^ m), star (u r) * w r =
          ((c⁻¹ : ℝ) : ℂ) * ∑ r : Fin (2 ^ m), ((‖w r‖ ^ 2 : ℝ) : ℂ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        simp only [u, star_mul', Complex.star_def, Complex.conj_ofReal]
        rw [mul_assoc, Complex.conj_mul', Complex.ofReal_pow]
      rw [h1, ← Complex.ofReal_sum]
      have hsq : ∑ r : Fin (2 ^ m), ‖w r‖ ^ 2 = c ^ 2 :=
        (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)).symm
      rw [hsq]
      have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
      push_cast
      field_simp [hc0]
    let Amat (a : Fin (2 ^ m)) : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ :=
      fun i j => if i = a then star (u j) else 0
    let Bmat (a : Fin (2 ^ m)) : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ :=
      fun i j => if j = a then v i else 0
    have hsum_AMB : ∑ a : Fin (2 ^ m), Phi m (Amat a) * Phi m M * Phi m (Bmat a) =
        (c : ℂ) • (1 : Op) := by
      have hterm : ∀ a i j : Fin (2 ^ m),
          (Amat a * M * Bmat a) i j = if i = a ∧ j = a then (c : ℂ) else 0 := by
        intro a i j
        rw [Matrix.mul_apply]
        simp_rw [Matrix.mul_apply]
        by_cases hia : i = a
        · subst hia
          by_cases hja : j = i
          · subst hja
            simp only [Amat, Bmat, ↓reduceIte]
            calc ∑ k : Fin (2 ^ m), (∑ r : Fin (2 ^ m), star (u r) * M r k) * v k
                = ∑ r : Fin (2 ^ m), star (u r) * ∑ k : Fin (2 ^ m), M r k * v k := by
                  simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
                  exact Finset.sum_comm
              _ = (c : ℂ) := huw
          · simp [Amat, Bmat, hja]
        · simp [Amat, Bmat, hia]
      have hmat : ∑ a : Fin (2 ^ m), Amat a * M * Bmat a = (c : ℂ) • 1 := by
        ext i j
        rw [Matrix.sum_apply]
        simp_rw [hterm]
        simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        by_cases hij : i = j
        · subst hij
          rw [if_pos rfl, mul_one, Finset.sum_eq_single i]
          · simp
          · intro a _ hai; simp [Ne.symm hai]
          · intro h; exact absurd (Finset.mem_univ i) h
        · rw [if_neg hij, mul_zero]
          refine Finset.sum_eq_zero fun a _ => ?_
          by_cases hia : i = a
          · subst hia; simp [Ne.symm hij]
          · simp [hia]
      calc ∑ a : Fin (2 ^ m), Phi m (Amat a) * Phi m M * Phi m (Bmat a)
          = ∑ a : Fin (2 ^ m), Phi m (Amat a * M * Bmat a) := by
            refine Finset.sum_congr rfl fun a _ => by rw [q66, q66]
        _ = Phi m (∑ a : Fin (2 ^ m), Amat a * M * Bmat a) := (q78 m _ _).symm
        _ = Phi m ((c : ℂ) • 1) := by rw [hmat]
        _ = (c : ℂ) • 1 := by rw [q70, q64]
    let Y : B := ∑ a : Fin (2 ^ m), PhiB m (Amat a) * S * PhiB m (Bmat a)
    have hYI : Y ∈ I :=
      I.sum_mem fun a _ => (hIideal (PhiB m (Bmat a)) _ ((hIideal (PhiB m (Amat a)) S hSI).1)).2
    let Z : B := ((c⁻¹ : ℝ) : ℂ) • Y
    have hZI : Z ∈ I := I.smul_mem _ hYI
    have h1subZ : ‖(1 : B) - Z‖ < 1 := by
      have hYZ : ‖(Y : Op) - (c : ℂ) • 1‖ ≤ ‖(S : Op) - Phi m M‖ := by
        have hdiff : (Y : Op) - (c : ℂ) • 1 =
            ∑ a : Fin (2 ^ m), Phi m (Amat a) * ((S : Op) - Phi m M) * Phi m (Bmat a) := by
          rw [← hsum_AMB]
          simp only [Y, AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, PhiB,
            ← Finset.sum_sub_distrib, mul_sub, sub_mul]
        rw [hdiff]
        exact q25 m u v hu1 hv1 _
      have hZdiff : (1 : Op) - (Z : Op) = -(((c⁻¹ : ℝ) : ℂ) • ((Y : Op) - (c : ℂ) • 1)) := by
        simp only [Z, SetLike.val_smul, smul_sub, smul_smul]
        have : ((c⁻¹ : ℝ) : ℂ) * (c : ℂ) = 1 := by exact_mod_cast inv_mul_cancel₀ hc_pos.ne'
        rw [this, one_smul]
        abel
      change ‖(1 : Op) - (Z : Op)‖ < 1
      rw [hZdiff, norm_neg, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le)]
      calc c⁻¹ * ‖(Y : Op) - (c : ℂ) • 1‖
          ≤ c⁻¹ * ‖(S : Op) - Phi m M‖ := mul_le_mul_of_nonneg_left hYZ (inv_nonneg.mpr hc_pos.le)
        _ < c⁻¹ * (1 / 8) := mul_lt_mul_of_pos_left hSMnorm (inv_pos.mpr hc_pos)
        _ < (4 / 3) * (1 / 8) := by
          have : c⁻¹ < 4 / 3 := by
            rw [inv_lt_comm₀ hc_pos (by norm_num)]; linarith
          linarith
        _ < 1 := by norm_num
    let uZ : Bˣ := Units.oneSub (1 - Z) h1subZ
    have huZ : (uZ : B) = Z := by
      simp [uZ, Units.val_oneSub]
    have h1I : (1 : B) ∈ I := by
      have hmul : (uZ⁻¹ : Bˣ) * Z ∈ I := (hIideal (uZ⁻¹ : Bˣ) Z hZI).1
      rwa [← huZ, Units.inv_mul] at hmul
    rw [eq_top_iff]
    intro x _
    have hx : x * (1 : B) ∈ I := (hIideal x 1 h1I).1
    rwa [mul_one] at hx

/-- Binary prefix index `idx ω m = ∑_{j < m} (if ω j then 2^j else 0) < 2^m`. -/
private def idx (ω : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | m + 1 => idx ω m + if ω m then 2 ^ m else 0

private lemma q15 (ω : ℕ → Bool) (m : ℕ) : idx ω m < 2 ^ m := by
  induction m with
  | zero => simp [idx]
  | succ m ih =>
    dsimp [idx]
    rw [pow_succ]
    split_ifs <;> omega

private lemma q71 (ω : ℕ → Bool) {m n : ℕ} (h : m ≤ n) :
    idx ω n % 2 ^ m = idx ω m := by
  induction n, h using Nat.le_induction with
  | base => exact Nat.mod_eq_of_lt (q15 ω m)
  | succ k hmk ih =>
    dsimp [idx]
    split_ifs
    · have hdvd : 2 ^ m ∣ 2 ^ k := pow_dvd_pow 2 hmk
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hdvd, add_zero, Nat.mod_mod, ih]
    · simpa using ih

private lemma q51 (ω : ℕ → Bool) {m n : ℕ} (h : m ≤ n)
    (M : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) :
    Phi m M (e (idx ω n)) (idx ω n) =
      M ⟨idx ω m, q15 ω m⟩ ⟨idx ω m, q15 ω m⟩ := by
  rw [q20]
  unfold q16
  have hmod : idx ω n % 2 ^ m = idx ω m := q71 ω h
  have hdiv : idx ω n / 2 ^ m * 2 ^ m + idx ω m = idx ω n := by
    rw [← hmod]
    have := Nat.div_add_mod (idx ω n) (2 ^ m)
    linarith
  rw [Finset.sum_eq_single (⟨idx ω m, q15 ω m⟩ : Fin (2 ^ m))]
  · have hfin : (⟨idx ω n % 2 ^ m, Nat.mod_lt _ (by positivity)⟩ : Fin (2 ^ m)) =
        ⟨idx ω m, q15 ω m⟩ := Fin.ext hmod
    rw [hfin, hdiv, q55, if_pos rfl, mul_one]
  · intro r _ hr
    have hne : idx ω n / 2 ^ m * 2 ^ m + r.val ≠ idx ω n := by
      intro heq
      apply hr
      apply Fin.ext
      have h1 : (idx ω n / 2 ^ m * 2 ^ m + r.val) % 2 ^ m = r.val := by
        rw [mul_comm (idx ω n / 2 ^ m) (2 ^ m), Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
      rw [heq, hmod] at h1
      exact h1.symm
    rw [q55, if_neg hne, mul_zero]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma q9 (ω : ℕ → Bool) (T : B) :
    CauchySeq (fun n => (T : Op) (e (idx ω n)) (idx ω n)) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have hT : (T : Op) ∈ closure (q59 : Set Op) := T.property
  rw [Metric.mem_closure_iff] at hT
  obtain ⟨_, ⟨m, M, rfl⟩, hTM⟩ := hT (ε / 2) (half_pos hε)
  have hTM' : ‖(T : Op) - Phi m M‖ < ε / 2 := by rwa [← dist_eq_norm]
  refine ⟨m, fun n1 hn1 n2 hn2 => ?_⟩
  rw [dist_eq_norm]
  have hbound : ∀ n ≥ m,
      ‖(T : Op) (e (idx ω n)) (idx ω n) -
        M ⟨idx ω m, q15 ω m⟩ ⟨idx ω m, q15 ω m⟩‖ < ε / 2 := by
    intro n hn
    rw [← q51 ω hn M]
    have hsub : (T : Op) (e (idx ω n)) (idx ω n) - Phi m M (e (idx ω n)) (idx ω n) =
        ((T : Op) - Phi m M) (e (idx ω n)) (idx ω n) := by simp
    rw [hsub]
    calc ‖((T : Op) - Phi m M) (e (idx ω n)) (idx ω n)‖
        ≤ ‖((T : Op) - Phi m M) (e (idx ω n))‖ := q21 _ _
      _ ≤ ‖(T : Op) - Phi m M‖ * ‖e (idx ω n)‖ := ((T : Op) - Phi m M).le_opNorm _
      _ = ‖(T : Op) - Phi m M‖ := by rw [q68, mul_one]
      _ < ε / 2 := hTM'
  calc ‖(T : Op) (e (idx ω n1)) (idx ω n1) - (T : Op) (e (idx ω n2)) (idx ω n2)‖
      = ‖((T : Op) (e (idx ω n1)) (idx ω n1) - M ⟨idx ω m, q15 ω m⟩ ⟨idx ω m, q15 ω m⟩) -
          ((T : Op) (e (idx ω n2)) (idx ω n2) - M ⟨idx ω m, q15 ω m⟩ ⟨idx ω m, q15 ω m⟩)‖ := by
        abel_nf
    _ ≤ ‖(T : Op) (e (idx ω n1)) (idx ω n1) - M ⟨idx ω m, q15 ω m⟩ ⟨idx ω m, q15 ω m⟩‖ +
        ‖(T : Op) (e (idx ω n2)) (idx ω n2) - M ⟨idx ω m, q15 ω m⟩ ⟨idx ω m, q15 ω m⟩‖ :=
        norm_sub_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add (hbound n1 hn1) (hbound n2 hn2)
    _ = ε := add_halves ε

private def q7 (ω : ℕ → Bool) : StrongDual ℂ B :=
  LinearMap.mkContinuous
    { toFun := fun T => limUnder atTop (fun n => (T : Op) (e (idx ω n)) (idx ω n))
      map_add' := fun S T => by
        have hS := (q9 ω S).tendsto_limUnder
        have hT := (q9 ω T).tendsto_limUnder
        have hST := (q9 ω (S + T)).tendsto_limUnder
        have hST' : Tendsto (fun n => (S : Op) (e (idx ω n)) (idx ω n) +
            (T : Op) (e (idx ω n)) (idx ω n)) atTop
            (𝓝 (limUnder atTop (fun n => ((S + T : B) : Op) (e (idx ω n)) (idx ω n)))) :=
          hST.congr fun n => by simp
        exact tendsto_nhds_unique hST' (hS.add hT)
      map_smul' := fun c T => by
        have hT := (q9 ω T).tendsto_limUnder
        have hcT := (q9 ω (c • T)).tendsto_limUnder
        have hcT' : Tendsto (fun n => c * (T : Op) (e (idx ω n)) (idx ω n)) atTop
            (𝓝 (limUnder atTop (fun n => ((c • T : B) : Op) (e (idx ω n)) (idx ω n)))) :=
          hcT.congr fun n => by simp
        exact tendsto_nhds_unique hcT' (hT.const_mul c) }
    1
    (fun T => by
      rw [one_mul]
      have hT := (q9 ω T).tendsto_limUnder
      have hnorm : Tendsto (fun n => ‖(T : Op) (e (idx ω n)) (idx ω n)‖) atTop
          (𝓝 ‖limUnder atTop (fun n => (T : Op) (e (idx ω n)) (idx ω n))‖) :=
        hT.norm
      refine le_of_tendsto hnorm (Eventually.of_forall fun n => ?_)
      calc ‖(T : Op) (e (idx ω n)) (idx ω n)‖
          ≤ ‖(T : Op) (e (idx ω n))‖ := q21 _ _
        _ ≤ ‖(T : Op)‖ * ‖e (idx ω n)‖ := (T : Op).le_opNorm _
        _ = ‖T‖ := by rw [q68, mul_one]; rfl)

private lemma q45 (ω : ℕ → Bool) (m : ℕ)
    (M : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) :
    q7 ω (PhiB m M) = M ⟨idx ω m, q15 ω m⟩ ⟨idx ω m, q15 ω m⟩ := by
  have hT := (q9 ω (PhiB m M)).tendsto_limUnder
  have hconst : Tendsto (fun n => ((PhiB m M : B) : Op) (e (idx ω n)) (idx ω n)) atTop
      (𝓝 (M ⟨idx ω m, q15 ω m⟩ ⟨idx ω m, q15 ω m⟩)) := by
    refine tendsto_atTop_of_eventually_const (i₀ := m) fun n hn => ?_
    exact q51 ω hn M
  exact tendsto_nhds_unique hT hconst

/-- `StrongDual ℂ B` is NOT separable. -/
private lemma not_separable_dual_B : ¬ TopologicalSpace.SeparableSpace (StrongDual ℂ B) := by
  intro hsep
  obtain ⟨D, hDcount, hDdense⟩ := hsep
  have hdist : ∀ ω1 ω2 : ℕ → Bool, ω1 ≠ ω2 → 1 ≤ ‖q7 ω1 - q7 ω2‖ := by
    intro ω1 ω2 hne
    have hex : ∃ m : ℕ, ω1 m ≠ ω2 m := by
      by_contra h; push Not at h; exact hne (funext h)
    obtain ⟨m, hm⟩ := hex
    let k1 : Fin (2 ^ (m + 1)) := ⟨idx ω1 (m + 1), q15 ω1 (m + 1)⟩
    let k2 : Fin (2 ^ (m + 1)) := ⟨idx ω2 (m + 1), q15 ω2 (m + 1)⟩
    have hk_ne : k1 ≠ k2 := by
      intro heq
      have hval := congrArg Fin.val heq
      dsimp [k1, k2, idx] at hval
      have hlt1 := q15 ω1 m
      have hlt2 := q15 ω2 m
      cases h1 : ω1 m <;> cases h2 : ω2 m
      · exact hm (h1.trans h2.symm)
      · rw [h1, h2] at hval; simp at hval; omega
      · rw [h1, h2] at hval; simp at hval; omega
      · exact hm (h1.trans h2.symm)
    let M : Matrix (Fin (2 ^ (m + 1))) (Fin (2 ^ (m + 1))) ℂ :=
      fun i j => if i = k1 ∧ j = k1 then 1 else 0
    let P_proj : B := PhiB (m + 1) M
    have hPnorm : ‖P_proj‖ ≤ 1 := by
      have hf : q29 (m + 1) M = 1 := by
        dsimp [q29]
        rw [Finset.sum_eq_single k1]
        · rw [Finset.sum_eq_single k1]
          · simp [M]
          · intro j _ hjk; simp [M, hjk]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro i _ hik
          refine Finset.sum_eq_zero fun j _ => by simp [M, hik]
        · intro h; exact absurd (Finset.mem_univ _) h
      calc ‖P_proj‖ = ‖Phi (m + 1) M‖ := rfl
        _ ≤ Real.sqrt (q29 (m + 1) M) := q36 _ _
        _ = 1 := by rw [hf, Real.sqrt_one]
    have h1 : q7 ω1 P_proj = 1 := by
      rw [q45]; simp [M, k1]
    have h2 : q7 ω2 P_proj = 0 := by
      rw [q45]
      have hk21 : (⟨idx ω2 (m + 1), q15 ω2 (m + 1)⟩ : Fin (2 ^ (m + 1))) ≠ k1 := hk_ne.symm
      simp [M, hk21]
    have hle : ‖(q7 ω1 - q7 ω2) P_proj‖ ≤ ‖q7 ω1 - q7 ω2‖ * ‖P_proj‖ :=
      (q7 ω1 - q7 ω2).le_opNorm P_proj
    simp only [sub_apply, h1, h2, sub_zero, norm_one] at hle
    calc (1 : ℝ) ≤ ‖q7 ω1 - q7 ω2‖ * ‖P_proj‖ := hle
      _ ≤ ‖q7 ω1 - q7 ω2‖ * 1 :=
          mul_le_mul_of_nonneg_left hPnorm (norm_nonneg _)
      _ = ‖q7 ω1 - q7 ω2‖ := mul_one _
  have hpick : ∀ ω : ℕ → Bool, ∃ d ∈ D, dist (q7 ω) d < 1 / 2 := by
    intro ω
    rw [Metric.dense_iff] at hDdense
    obtain ⟨d, hball, hd⟩ := hDdense (q7 ω) (1 / 2) (by norm_num)
    exact ⟨d, hd, by rwa [Metric.mem_ball, dist_comm] at hball⟩
  choose g hgD hgdist using hpick
  have hginj : Function.Injective g := by
    intro ω1 ω2 heq
    by_contra hne
    have h1 := hdist ω1 ω2 hne
    have h2 : ‖q7 ω1 - q7 ω2‖ < 1 := by
      rw [← dist_eq_norm]
      calc dist (q7 ω1) (q7 ω2)
          ≤ dist (q7 ω1) (g ω1) + dist (g ω1) (q7 ω2) := dist_triangle _ _ _
        _ = dist (q7 ω1) (g ω1) + dist (q7 ω2) (g ω2) := by
            rw [heq, dist_comm (g ω2)]
        _ < 1 / 2 + 1 / 2 := add_lt_add (hgdist ω1) (hgdist ω2)
        _ = 1 := by norm_num
    linarith
  have hcount : Countable (ℕ → Bool) := by
    have hD : Countable D := hDcount.to_subtype
    exact Function.Injective.countable (f := fun ω => (⟨g ω, hgD ω⟩ : D))
      (fun ω1 ω2 h => hginj (congrArg Subtype.val h))
  have := hcount
  obtain ⟨surj, hsurj⟩ := exists_surjective_nat (ℕ → Bool)
  let diag : ℕ → Bool := fun n => !(surj n n)
  obtain ⟨k, hk⟩ := hsurj diag
  have hkk := congrFun hk k
  dsimp [diag] at hkk
  cases h : surj k k <;> simp [h] at hkk

/-! ### Part 3: Continuous linear equivalence preserves dual separability -/

private lemma separable_dual_of_equiv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (e : E ≃L[ℂ] F)
    (hE : TopologicalSpace.SeparableSpace (StrongDual ℂ E)) :
    TopologicalSpace.SeparableSpace (StrongDual ℂ F) := by
  let push : StrongDual ℂ E → StrongDual ℂ F :=
    fun φ => φ.comp e.symm.toContinuousLinearMap
  have hcont : Continuous push := by
    refine (LipschitzWith.of_dist_le_mul (K := ‖e.symm.toContinuousLinearMap‖₊) fun φ ψ => ?_).continuous
    rw [dist_eq_norm, dist_eq_norm]
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun y => ?_
    change ‖(φ - ψ) (e.symm y)‖ ≤ _
    calc ‖(φ - ψ) (e.symm y)‖
        ≤ ‖φ - ψ‖ * ‖e.symm y‖ := (φ - ψ).le_opNorm _
      _ ≤ ‖φ - ψ‖ * (‖e.symm.toContinuousLinearMap‖ * ‖y‖) :=
          mul_le_mul_of_nonneg_left (e.symm.toContinuousLinearMap.le_opNorm y) (norm_nonneg _)
      _ = ‖e.symm.toContinuousLinearMap‖ * ‖φ - ψ‖ * ‖y‖ := by ring
  have hsurj : Function.Surjective push := fun ψ =>
    ⟨ψ.comp e.toContinuousLinearMap, by ext y; simp [push]⟩
  exact (hsurj.denseRange).separableSpace hcont

end

end MO156621

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_156621.main) := by
  intro hmain
  have : TopologicalSpace.SeparableSpace MO156621.A := MO156621.separable_A
  have : TopologicalSpace.SeparableSpace MO156621.B := MO156621.separable_B
  obtain ⟨e⟩ := hmain MO156621.A MO156621.B
    MO156621.isSimple_A MO156621.isSimple_B
    MO156621.not_finiteDimensional_A MO156621.not_finiteDimensional_B
  exact MO156621.not_separable_dual_B
    (MO156621.separable_dual_of_equiv e MO156621.separable_dual_A)
