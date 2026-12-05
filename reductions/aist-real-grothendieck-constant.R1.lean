import OMAStatements.S_aist_real_grothendieck_constant

-- Reduction aist-real-grothendieck-constant.R1 of Value of the real Grothendieck constant
-- Credit: @IvanWest33
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_aist_real_grothendieck_constant_R1

open scoped BigOperators

private lemma exists_signs_ge_linear {m : ℕ} (c u : Fin m → ℝ)
    (hu : ∀ i, |u i| ≤ 1) :
    ∃ s : Fin m → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧
      |∑ i, c i * u i| ≤ |∑ i, c i * s i| := by
  refine ⟨fun i => if 0 ≤ c i then 1 else -1, ?_, ?_⟩
  · intro i
    dsimp only
    split_ifs <;> simp
  · have hcs : ∀ i, c i * (if 0 ≤ c i then (1 : ℝ) else -1) = |c i| := by
      intro i
      split_ifs with h
      · rw [mul_one, abs_of_nonneg h]
      · rw [mul_neg_one, abs_of_neg (lt_of_not_ge h)]
    simp_rw [hcs]
    have hnonneg : 0 ≤ ∑ i : Fin m, |c i| := Finset.sum_nonneg fun i _ => abs_nonneg _
    rw [abs_of_nonneg hnonneg]
    calc
      |∑ i, c i * u i| ≤ ∑ i, |c i * u i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i, |c i| * |u i| := by simp_rw [abs_mul]
      _ ≤ ∑ i, |c i| * 1 := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact mul_le_mul_of_nonneg_left (hu i) (abs_nonneg _)
      _ = ∑ i, |c i| := by simp

private lemma exists_signs_ge_box {m n : ℕ} (a : Fin m → Fin n → ℝ)
    (u : Fin m → ℝ) (v : Fin n → ℝ)
    (hu : ∀ i, |u i| ≤ 1) (hv : ∀ j, |v j| ≤ 1) :
    ∃ s : Fin m → ℝ, ∃ t : Fin n → ℝ,
      (∀ i, s i = 1 ∨ s i = -1) ∧ (∀ j, t j = 1 ∨ t j = -1) ∧
      |∑ i, ∑ j, a i j * u i * v j| ≤ |∑ i, ∑ j, a i j * s i * t j| := by
  have h1 : ∃ s : Fin m → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧
      |∑ i, (∑ j, a i j * v j) * u i| ≤ |∑ i, (∑ j, a i j * v j) * s i| :=
    exists_signs_ge_linear (fun i => ∑ j, a i j * v j) u hu
  rcases h1 with ⟨s, hs, hstep1⟩
  have h2 : ∃ t : Fin n → ℝ, (∀ j, t j = 1 ∨ t j = -1) ∧
      |∑ j, (∑ i, a i j * s i) * v j| ≤ |∑ j, (∑ i, a i j * s i) * t j| :=
    exists_signs_ge_linear (fun j => ∑ i, a i j * s i) v hv
  rcases h2 with ⟨t, ht, hstep2⟩
  refine ⟨s, t, hs, ht, ?_⟩
  have hlhs : ∑ i, ∑ j, a i j * u i * v j = ∑ i, (∑ j, a i j * v j) * u i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hmid : ∑ i, (∑ j, a i j * v j) * s i = ∑ j, (∑ i, a i j * s i) * v j := by
    calc
      ∑ i, (∑ j, a i j * v j) * s i = ∑ i, ∑ j, a i j * s i * v j := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ j, ∑ i, a i j * s i * v j := Finset.sum_comm
      _ = ∑ j, (∑ i, a i j * s i) * v j := by
        refine Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul]
  have hrhs : ∑ j, (∑ i, a i j * s i) * t j = ∑ i, ∑ j, a i j * s i * t j := by
    calc
      ∑ j, (∑ i, a i j * s i) * t j = ∑ j, ∑ i, a i j * s i * t j := by
        refine Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul]
      _ = ∑ i, ∑ j, a i j * s i * t j := Finset.sum_comm
  rw [hlhs, ← hrhs]
  exact hstep1.trans (by rw [hmid]; exact hstep2)

private lemma abs_inner_le_one {d : ℕ} (x y : Fin d → ℝ)
    (hx : ∑ k, x k ^ 2 = 1) (hy : ∑ k, y k ^ 2 = 1) :
    |∑ k, x k * y k| ≤ 1 := by
  have hup : 2 * ∑ k, x k * y k ≤ 2 := by
    calc
      2 * ∑ k, x k * y k = ∑ k, (2 * (x k * y k)) := by rw [Finset.mul_sum]
      _ ≤ ∑ k, (x k ^ 2 + y k ^ 2) := by
        refine Finset.sum_le_sum fun k _ => ?_
        nlinarith [sq_nonneg (x k - y k)]
      _ = (∑ k, x k ^ 2) + ∑ k, y k ^ 2 := Finset.sum_add_distrib
      _ = 2 := by rw [hx, hy]; norm_num
  have hlo : -2 * ∑ k, x k * y k ≤ 2 := by
    calc
      -2 * ∑ k, x k * y k = ∑ k, (-2 * (x k * y k)) := by rw [Finset.mul_sum]
      _ ≤ ∑ k, (x k ^ 2 + y k ^ 2) := by
        refine Finset.sum_le_sum fun k _ => ?_
        nlinarith [sq_nonneg (x k + y k)]
      _ = (∑ k, x k ^ 2) + ∑ k, y k ^ 2 := Finset.sum_add_distrib
      _ = 2 := by rw [hx, hy]; norm_num
  rw [abs_le]
  constructor <;> linarith

private lemma sum_prod_eq_pow {d : ℕ} (r : ℕ) (g : Fin d → ℝ) :
    (∑ f : Fin r → Fin d, ∏ l : Fin r, g (f l)) = (∑ k : Fin d, g k) ^ r := by
  simpa [Fintype.piFinset_univ] using (Finset.sum_pow' (Finset.univ : Finset (Fin d)) g r).symm

private lemma tensor_pow_unit {m n d : ℕ} (r : ℕ)
    (x : Fin m → Fin d → ℝ) (y : Fin n → Fin d → ℝ)
    (hx : ∀ i, ∑ k, x i k ^ 2 = 1) (hy : ∀ j, ∑ k, y j k ^ 2 = 1) :
    ∃ (D : ℕ) (X : Fin m → Fin D → ℝ) (Y : Fin n → Fin D → ℝ),
      (∀ i, ∑ k, X i k ^ 2 = 1) ∧
      (∀ j, ∑ k, Y j k ^ 2 = 1) ∧
      (∀ i j, ∑ k, X i k * Y j k = (∑ k, x i k * y j k) ^ r) := by
  let e : (Fin r → Fin d) ≃ Fin (Fintype.card (Fin r → Fin d)) :=
    Fintype.equivFin (Fin r → Fin d)
  refine ⟨Fintype.card (Fin r → Fin d),
    fun i k => ∏ l : Fin r, x i (e.symm k l),
    fun j k => ∏ l : Fin r, y j (e.symm k l), ?_, ?_, ?_⟩
  · intro i
    have hcomp :
        (∑ k : Fin (Fintype.card (Fin r → Fin d)), (∏ l : Fin r, x i (e.symm k l)) ^ 2) =
          ∑ f : Fin r → Fin d, (∏ l : Fin r, x i (f l)) ^ 2 :=
      Equiv.sum_comp e.symm (fun f : Fin r → Fin d => (∏ l : Fin r, x i (f l)) ^ 2)
    rw [hcomp]
    simp_rw [← Finset.prod_pow]
    rw [sum_prod_eq_pow r (fun k => x i k ^ 2), hx i, one_pow]
  · intro j
    have hcomp :
        (∑ k : Fin (Fintype.card (Fin r → Fin d)), (∏ l : Fin r, y j (e.symm k l)) ^ 2) =
          ∑ f : Fin r → Fin d, (∏ l : Fin r, y j (f l)) ^ 2 :=
      Equiv.sum_comp e.symm (fun f : Fin r → Fin d => (∏ l : Fin r, y j (f l)) ^ 2)
    rw [hcomp]
    simp_rw [← Finset.prod_pow]
    rw [sum_prod_eq_pow r (fun k => y j k ^ 2), hy j, one_pow]
  · intro i j
    have hcomp :
        (∑ k : Fin (Fintype.card (Fin r → Fin d)),
            (∏ l : Fin r, x i (e.symm k l)) * (∏ l : Fin r, y j (e.symm k l))) =
          ∑ f : Fin r → Fin d, (∏ l : Fin r, x i (f l)) * (∏ l : Fin r, y j (f l)) :=
      Equiv.sum_comp e.symm (fun f : Fin r → Fin d =>
        (∏ l : Fin r, x i (f l)) * (∏ l : Fin r, y j (f l)))
    rw [hcomp]
    simp_rw [← Finset.prod_mul_distrib]
    exact sum_prod_eq_pow r (fun k => x i k * y j k)

private lemma tensor_power_embedding {m n d N : ℕ} (b : Fin (N + 1) → ℝ)
    (hb : ∑ r : Fin (N + 1), |b r| ≤ 1)
    (x : Fin m → Fin d → ℝ) (y : Fin n → Fin d → ℝ)
    (hx : ∀ i, ∑ k, x i k ^ 2 = 1) (hy : ∀ j, ∑ k, y j k ^ 2 = 1) :
    ∃ (D : ℕ) (X : Fin m → Fin D → ℝ) (Y : Fin n → Fin D → ℝ),
      (∀ i, ∑ k, X i k ^ 2 = 1) ∧
      (∀ j, ∑ k, Y j k ^ 2 = 1) ∧
      (∀ i j, ∑ k, X i k * Y j k =
        ∑ r : Fin (N + 1), b r * (∑ k, x i k * y j k) ^ (r : ℕ)) := by
  let ι := (Σ r : Fin (N + 1), (Fin (r : ℕ) → Fin d)) ⊕ Bool
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let rem : ℝ := 1 - ∑ r : Fin (N + 1), |b r|
  have hrem : 0 ≤ rem := sub_nonneg.mpr hb
  let Xraw : Fin m → ι → ℝ := fun i z =>
    match z with
    | Sum.inl ⟨r, f⟩ => Real.sqrt |b r| * ∏ l : Fin (r : ℕ), x i (f l)
    | Sum.inr false => Real.sqrt rem
    | Sum.inr true => 0
  let Yraw : Fin n → ι → ℝ := fun j z =>
    match z with
    | Sum.inl ⟨r, f⟩ =>
        (if 0 ≤ b r then (1 : ℝ) else -1) * Real.sqrt |b r| * ∏ l : Fin (r : ℕ), y j (f l)
    | Sum.inr false => 0
    | Sum.inr true => Real.sqrt rem
  refine ⟨Fintype.card ι, fun i k => Xraw i (e.symm k), fun j k => Yraw j (e.symm k), ?_, ?_, ?_⟩
  · intro i
    rw [Equiv.sum_comp e.symm (fun z : ι => Xraw i z ^ 2)]
    rw [Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_bool]
    have hleft :
        (∑ r : Fin (N + 1), ∑ f : Fin (r : ℕ) → Fin d,
          (Real.sqrt |b r| * ∏ l : Fin (r : ℕ), x i (f l)) ^ 2) =
          ∑ r : Fin (N + 1), |b r| := by
      refine Finset.sum_congr rfl fun r _ => ?_
      have hterm : ∀ f : Fin (r : ℕ) → Fin d,
          (Real.sqrt |b r| * ∏ l : Fin (r : ℕ), x i (f l)) ^ 2 =
            |b r| * ∏ l : Fin (r : ℕ), x i (f l) ^ 2 := by
        intro f
        rw [mul_pow, Real.sq_sqrt (abs_nonneg _), ← Finset.prod_pow]
      simp_rw [hterm, ← Finset.mul_sum]
      rw [sum_prod_eq_pow (r : ℕ) (fun k => x i k ^ 2), hx i, one_pow, mul_one]
    change (∑ r : Fin (N + 1), ∑ f : Fin (r : ℕ) → Fin d,
        (Real.sqrt |b r| * ∏ l : Fin (r : ℕ), x i (f l)) ^ 2) +
        ((0 : ℝ) ^ 2 + Real.sqrt rem ^ 2) = 1
    rw [hleft, zero_pow (by norm_num), zero_add, Real.sq_sqrt hrem]
    dsimp only [rem]
    ring
  · intro j
    rw [Equiv.sum_comp e.symm (fun z : ι => Yraw j z ^ 2)]
    rw [Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_bool]
    have hleft :
        (∑ r : Fin (N + 1), ∑ f : Fin (r : ℕ) → Fin d,
          ((if 0 ≤ b r then (1 : ℝ) else -1) * Real.sqrt |b r| *
            ∏ l : Fin (r : ℕ), y j (f l)) ^ 2) =
          ∑ r : Fin (N + 1), |b r| := by
      refine Finset.sum_congr rfl fun r _ => ?_
      have hsgn2 : (if 0 ≤ b r then (1 : ℝ) else -1) ^ 2 = 1 := by
        split_ifs <;> norm_num
      have hterm : ∀ f : Fin (r : ℕ) → Fin d,
          ((if 0 ≤ b r then (1 : ℝ) else -1) * Real.sqrt |b r| *
            ∏ l : Fin (r : ℕ), y j (f l)) ^ 2 =
            |b r| * ∏ l : Fin (r : ℕ), y j (f l) ^ 2 := by
        intro f
        rw [mul_pow, mul_pow, hsgn2, one_mul, Real.sq_sqrt (abs_nonneg _), ← Finset.prod_pow]
      simp_rw [hterm, ← Finset.mul_sum]
      rw [sum_prod_eq_pow (r : ℕ) (fun k => y j k ^ 2), hy j, one_pow, mul_one]
    change (∑ r : Fin (N + 1), ∑ f : Fin (r : ℕ) → Fin d,
        ((if 0 ≤ b r then (1 : ℝ) else -1) * Real.sqrt |b r| *
          ∏ l : Fin (r : ℕ), y j (f l)) ^ 2) +
        (Real.sqrt rem ^ 2 + (0 : ℝ) ^ 2) = 1
    rw [hleft, zero_pow (by norm_num), add_zero, Real.sq_sqrt hrem]
    dsimp only [rem]
    ring
  · intro i j
    rw [Equiv.sum_comp e.symm (fun z : ι => Xraw i z * Yraw j z)]
    rw [Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_bool]
    have hleft :
        (∑ r : Fin (N + 1), ∑ f : Fin (r : ℕ) → Fin d,
          (Real.sqrt |b r| * ∏ l : Fin (r : ℕ), x i (f l)) *
          ((if 0 ≤ b r then (1 : ℝ) else -1) * Real.sqrt |b r| *
            ∏ l : Fin (r : ℕ), y j (f l))) =
          ∑ r : Fin (N + 1), b r * (∑ k, x i k * y j k) ^ (r : ℕ) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      have hsb : (if 0 ≤ b r then (1 : ℝ) else -1) * |b r| = b r := by
        split_ifs with h
        · rw [one_mul, abs_of_nonneg h]
        · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h), neg_neg]
      have hterm : ∀ f : Fin (r : ℕ) → Fin d,
          (Real.sqrt |b r| * ∏ l : Fin (r : ℕ), x i (f l)) *
          ((if 0 ≤ b r then (1 : ℝ) else -1) * Real.sqrt |b r| *
            ∏ l : Fin (r : ℕ), y j (f l)) =
            b r * ∏ l : Fin (r : ℕ), (x i (f l) * y j (f l)) := by
        intro f
        have hsq : Real.sqrt |b r| * Real.sqrt |b r| = |b r| :=
          Real.mul_self_sqrt (abs_nonneg _)
        calc
          (Real.sqrt |b r| * ∏ l : Fin (r : ℕ), x i (f l)) *
              ((if 0 ≤ b r then (1 : ℝ) else -1) * Real.sqrt |b r| *
                ∏ l : Fin (r : ℕ), y j (f l))
              = ((if 0 ≤ b r then (1 : ℝ) else -1) * (Real.sqrt |b r| * Real.sqrt |b r|)) *
                ((∏ l : Fin (r : ℕ), x i (f l)) * (∏ l : Fin (r : ℕ), y j (f l))) := by ring
          _ = b r * ∏ l : Fin (r : ℕ), (x i (f l) * y j (f l)) := by
            rw [hsq, hsb, ← Finset.prod_mul_distrib]
      simp_rw [hterm, ← Finset.mul_sum]
      rw [sum_prod_eq_pow (r : ℕ) (fun k => x i k * y j k)]
    change (∑ r : Fin (N + 1), ∑ f : Fin (r : ℕ) → Fin d,
        (Real.sqrt |b r| * ∏ l : Fin (r : ℕ), x i (f l)) *
        ((if 0 ≤ b r then (1 : ℝ) else -1) * Real.sqrt |b r| *
          ∏ l : Fin (r : ℕ), y j (f l))) +
        ((0 : ℝ) * Real.sqrt rem + Real.sqrt rem * 0) =
        ∑ r : Fin (N + 1), b r * (∑ k, x i k * y j k) ^ (r : ℕ)
    rw [hleft]
    ring

private lemma exists_max_sign_bilinear {m n : ℕ} (a : Fin m → Fin n → ℝ) :
    ∃ s : Fin m → ℝ, ∃ t : Fin n → ℝ,
      (∀ i, s i = 1 ∨ s i = -1) ∧ (∀ j, t j = 1 ∨ t j = -1) ∧
      ∀ s' : Fin m → ℝ, ∀ t' : Fin n → ℝ,
        (∀ i, s' i = 1 ∨ s' i = -1) → (∀ j, t' j = 1 ∨ t' j = -1) →
        |∑ i, ∑ j, a i j * s' i * t' j| ≤ |∑ i, ∑ j, a i j * s i * t j| := by
  let enc : Bool → ℝ := fun b => if b then 1 else -1
  let obj : (Fin m → Bool) × (Fin n → Bool) → ℝ :=
    fun p => |∑ i, ∑ j, a i j * enc (p.1 i) * enc (p.2 j)|
  have hne : (Finset.univ : Finset ((Fin m → Bool) × (Fin n → Bool))).Nonempty :=
    ⟨(fun _ => true, fun _ => true), Finset.mem_univ _⟩
  rcases Finset.exists_max_image Finset.univ obj hne with ⟨p0, _, hp0⟩
  refine ⟨fun i => enc (p0.1 i), fun j => enc (p0.2 j), ?_, ?_, ?_⟩
  · intro i
    cases h : p0.1 i <;> simp [enc, h]
  · intro j
    cases h : p0.2 j <;> simp [enc, h]
  · intro s' t' hs' ht'
    let sb : Fin m → Bool := fun i => decide (s' i = 1)
    let tb : Fin n → Bool := fun j => decide (t' j = 1)
    have hsb : ∀ i, enc (sb i) = s' i := by
      intro i
      rcases hs' i with h1 | hm1
      · simp [enc, sb, h1]
      · dsimp only [enc, sb]
        rw [hm1]
        norm_num
    have htb : ∀ j, enc (tb j) = t' j := by
      intro j
      rcases ht' j with h1 | hm1
      · simp [enc, tb, h1]
      · dsimp only [enc, tb]
        rw [hm1]
        norm_num
    have heq : obj (sb, tb) = |∑ i, ∑ j, a i j * s' i * t' j| := by
      simp [obj, hsb, htb]
    rw [← heq]
    exact hp0 (sb, tb) (Finset.mem_univ _)

private lemma works_of_kernel_bootstrap
    (Φ : ℝ → ℝ) (N : ℕ) (b : Fin (N + 1) → ℝ)
    (hb : ∑ r : Fin (N + 1), |b r| ≤ 1)
    (α : ℝ) (hα : 0 < α)
    (e : ℕ → ℝ) (he_sum : Summable (fun r => |e r|))
    (hbound : (100000000 : ℝ) / 177987164 < α - ∑' r : ℕ, |e r|)
    (hΦ_real : ∀ (m n d : ℕ) (X : Fin m → Fin d → ℝ) (Y : Fin n → Fin d → ℝ),
      (∀ i, ∑ k, X i k ^ 2 = 1) → (∀ j, ∑ k, Y j k ^ 2 = 1) →
      ∀ ε : ℝ, 0 < ε →
        ∃ (L : ℕ) (w : Fin L → ℝ) (u : Fin L → Fin m → ℝ) (v : Fin L → Fin n → ℝ),
          (∀ ℓ, 0 ≤ w ℓ) ∧ (∑ ℓ, w ℓ = 1) ∧
          (∀ ℓ i, |u ℓ i| ≤ 1) ∧ (∀ ℓ j, |v ℓ j| ≤ 1) ∧
          ∀ i j, |Φ (∑ k, X i k * Y j k) - ∑ ℓ, w ℓ * u ℓ i * v ℓ j| ≤ ε)
    (hΦ_series : ∀ t : ℝ, |t| ≤ 1 →
      Φ (∑ r : Fin (N + 1), b r * t ^ (r : ℕ)) = α * t + ∑' r : ℕ, e r * t ^ r) :
    ∃ K : ℝ, K < 177987164 / 100000000 ∧
      OMA.S_aist_real_grothendieck_constant.Works K := by
  let β : ℝ := ∑' r : ℕ, |e r|
  have hβ_nonneg : 0 ≤ β := tsum_nonneg fun _ => abs_nonneg _
  have hgap : (100000000 : ℝ) / 177987164 < α - β := hbound
  have hgap_pos : 0 < α - β := by linarith
  let K : ℝ := (α - β)⁻¹
  have hK_lt : K < 177987164 / 100000000 := by
    have hpos : (0 : ℝ) < 100000000 / 177987164 := by norm_num
    have hinv : (α - β)⁻¹ < ((100000000 : ℝ) / 177987164)⁻¹ :=
      inv_strictAnti₀ hpos hgap
    simpa [K, inv_div] using hinv
  refine ⟨K, hK_lt, ?_⟩
  intro m n d a x y hx hy
  rcases exists_max_sign_bilinear a with ⟨s0, t0, hs0, ht0, hmax⟩
  let M : ℝ := |∑ i, ∑ j, a i j * s0 i * t0 j|
  have hM_nonneg : 0 ≤ M := abs_nonneg _
  let Anorm : ℝ := ∑ i, ∑ j, |a i j|
  have hAnorm_nonneg : 0 ≤ Anorm :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hPhi_le_M : ∀ (D : ℕ) (X : Fin m → Fin D → ℝ) (Y : Fin n → Fin D → ℝ),
      (∀ i, ∑ k, X i k ^ 2 = 1) → (∀ j, ∑ k, Y j k ^ 2 = 1) →
      |∑ i, ∑ j, a i j * Φ (∑ k, X i k * Y j k)| ≤ M := by
    intro D X Y hX hY
    by_cases hA0 : Anorm = 0
    · have ha0 : ∀ i j, a i j = 0 := by
        have h1 : ∀ i ∈ (Finset.univ : Finset (Fin m)), ∑ j, |a i j| = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg
            (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _)).mp hA0
        intro i j
        have h2 : ∀ j ∈ (Finset.univ : Finset (Fin n)), |a i j| = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => abs_nonneg _)).mp
            (h1 i (Finset.mem_univ i))
        exact abs_eq_zero.mp (h2 j (Finset.mem_univ j))
      simp [ha0, hM_nonneg]
    · have hApos : 0 < Anorm := lt_of_le_of_ne hAnorm_nonneg (Ne.symm hA0)
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have hδ : 0 < ε / Anorm := div_pos hε hApos
      rcases hΦ_real m n D X Y hX hY (ε / Anorm) hδ with
        ⟨L, w, u, v, hw_nn, hw_sum, hu, hv, happrox⟩
      have hswap :
          (∑ i, ∑ j, a i j * ∑ ℓ, w ℓ * u ℓ i * v ℓ j) =
            ∑ ℓ, w ℓ * ∑ i, ∑ j, a i j * u ℓ i * v ℓ j := by
        calc
          ∑ i, ∑ j, a i j * ∑ ℓ, w ℓ * u ℓ i * v ℓ j
              = ∑ i, ∑ j, ∑ ℓ, w ℓ * (a i j * u ℓ i * v ℓ j) := by
                refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun ℓ _ => by ring
          _ = ∑ i, ∑ ℓ, ∑ j, w ℓ * (a i j * u ℓ i * v ℓ j) := by
                refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
          _ = ∑ ℓ, ∑ i, ∑ j, w ℓ * (a i j * u ℓ i * v ℓ j) := Finset.sum_comm
          _ = ∑ ℓ, w ℓ * ∑ i, ∑ j, a i j * u ℓ i * v ℓ j := by
                refine Finset.sum_congr rfl fun ℓ _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
      have hdiff :
          |(∑ i, ∑ j, a i j * Φ (∑ k, X i k * Y j k)) -
            (∑ ℓ, w ℓ * ∑ i, ∑ j, a i j * u ℓ i * v ℓ j)| ≤ ε := by
        rw [← hswap]
        have hrew :
            (∑ i, ∑ j, a i j * Φ (∑ k, X i k * Y j k)) -
              (∑ i, ∑ j, a i j * ∑ ℓ, w ℓ * u ℓ i * v ℓ j) =
              ∑ i, ∑ j, a i j * (Φ (∑ k, X i k * Y j k) - ∑ ℓ, w ℓ * u ℓ i * v ℓ j) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hrew]
        calc
          |∑ i, ∑ j, a i j * (Φ (∑ k, X i k * Y j k) - ∑ ℓ, w ℓ * u ℓ i * v ℓ j)|
              ≤ ∑ i, |∑ j, a i j * (Φ (∑ k, X i k * Y j k) - ∑ ℓ, w ℓ * u ℓ i * v ℓ j)| :=
                Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i, ∑ j, |a i j * (Φ (∑ k, X i k * Y j k) - ∑ ℓ, w ℓ * u ℓ i * v ℓ j)| :=
                Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
          _ = ∑ i, ∑ j, |a i j| * |Φ (∑ k, X i k * Y j k) - ∑ ℓ, w ℓ * u ℓ i * v ℓ j| := by
                simp_rw [abs_mul]
          _ ≤ ∑ i, ∑ j, |a i j| * (ε / Anorm) := by
                refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
                exact mul_le_mul_of_nonneg_left (happrox i j) (abs_nonneg _)
          _ = Anorm * (ε / Anorm) := by
                dsimp only [Anorm]
                simp_rw [← Finset.sum_mul]
          _ = ε := mul_div_cancel₀ ε (ne_of_gt hApos)
      have hconv : |∑ ℓ, w ℓ * ∑ i, ∑ j, a i j * u ℓ i * v ℓ j| ≤ M := by
        calc
          |∑ ℓ, w ℓ * ∑ i, ∑ j, a i j * u ℓ i * v ℓ j|
              ≤ ∑ ℓ, |w ℓ * ∑ i, ∑ j, a i j * u ℓ i * v ℓ j| :=
                Finset.abs_sum_le_sum_abs _ _
          _ = ∑ ℓ, w ℓ * |∑ i, ∑ j, a i j * u ℓ i * v ℓ j| := by
                refine Finset.sum_congr rfl fun ℓ _ => ?_
                rw [abs_mul, abs_of_nonneg (hw_nn ℓ)]
          _ ≤ ∑ ℓ, w ℓ * M := by
                refine Finset.sum_le_sum fun ℓ _ => ?_
                rcases exists_signs_ge_box a (u ℓ) (v ℓ) (hu ℓ) (hv ℓ) with
                  ⟨s', t', hs', ht', hbox⟩
                exact mul_le_mul_of_nonneg_left (hbox.trans (hmax s' t' hs' ht')) (hw_nn ℓ)
          _ = (∑ ℓ, w ℓ) * M := by rw [← Finset.sum_mul]
          _ = M := by rw [hw_sum, one_mul]
      have htri := abs_sub_abs_le_abs_sub
        (∑ i, ∑ j, a i j * Φ (∑ k, X i k * Y j k))
        (∑ ℓ, w ℓ * ∑ i, ∑ j, a i j * u ℓ i * v ℓ j)
      linarith
  let Vals : Set ℝ :=
    {val : ℝ | ∃ (d' : ℕ) (x' : Fin m → Fin d' → ℝ) (y' : Fin n → Fin d' → ℝ),
      (∀ i, ∑ k, x' i k ^ 2 = 1) ∧ (∀ j, ∑ k, y' j k ^ 2 = 1) ∧
      val = |∑ i, ∑ j, a i j * ∑ k, x' i k * y' j k|}
  have hVals_ne : Vals.Nonempty := by
    refine ⟨|∑ i, ∑ j, a i j * ∑ _k : Fin 1, (1 : ℝ) * 1|, 1, fun _ _ => 1, fun _ _ => 1,
      ?_, ?_, rfl⟩
    · intro _; simp
    · intro _; simp
  have hVals_bdd : BddAbove Vals := by
    refine ⟨Anorm, ?_⟩
    rintro val ⟨d', x', y', hx', hy', rfl⟩
    calc
      |∑ i, ∑ j, a i j * ∑ k, x' i k * y' j k|
          ≤ ∑ i, |∑ j, a i j * ∑ k, x' i k * y' j k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ∑ j, |a i j * ∑ k, x' i k * y' j k| :=
            Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i, ∑ j, |a i j| * |∑ k, x' i k * y' j k| := by simp_rw [abs_mul]
      _ ≤ ∑ i, ∑ j, |a i j| * 1 := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            exact mul_le_mul_of_nonneg_left (abs_inner_le_one (x' i) (y' j) (hx' i) (hy' j))
              (abs_nonneg _)
      _ = Anorm := by simp [Anorm]
  let S : ℝ := sSup Vals
  have hval_le_S : ∀ (d' : ℕ) (x' : Fin m → Fin d' → ℝ) (y' : Fin n → Fin d' → ℝ),
      (∀ i, ∑ k, x' i k ^ 2 = 1) → (∀ j, ∑ k, y' j k ^ 2 = 1) →
      |∑ i, ∑ j, a i j * ∑ k, x' i k * y' j k| ≤ S := by
    intro d' x' y' hx' hy'
    exact le_csSup hVals_bdd ⟨d', x', y', hx', hy', rfl⟩
  have hS_nonneg : 0 ≤ S := by
    rcases hVals_ne with ⟨v, hv⟩
    rcases hv with ⟨d', x', y', hx', hy', rfl⟩
    exact (abs_nonneg _).trans (hval_le_S d' x' y' hx' hy')
  have hS_step : ∀ val ∈ Vals, val ≤ (M + β * S) / α := by
    rintro val ⟨d', x', y', hx', hy', rfl⟩
    let t : Fin m → Fin n → ℝ := fun i j => ∑ k, x' i k * y' j k
    have ht_le : ∀ i j, |t i j| ≤ 1 := fun i j => abs_inner_le_one (x' i) (y' j) (hx' i) (hy' j)
    rcases tensor_power_embedding b hb x' y' hx' hy' with ⟨D, X, Y, hX, hY, hXY⟩
    have hPhi_bound : |∑ i, ∑ j, a i j * Φ (∑ r : Fin (N + 1), b r * (t i j) ^ (r : ℕ))| ≤ M := by
      have heq : ∀ i j, ∑ k, X i k * Y j k = ∑ r : Fin (N + 1), b r * (t i j) ^ (r : ℕ) :=
        fun i j => hXY i j
      simpa only [heq] using hPhi_le_M D X Y hX hY
    have hsum_e : ∀ i j, Summable (fun r : ℕ => a i j * (e r * (t i j) ^ r)) := by
      intro i j
      have hterm : Summable (fun r : ℕ => e r * (t i j) ^ r) := by
        refine Summable.of_norm_bounded he_sum fun r => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_pow]
        calc
          |e r| * |t i j| ^ r ≤ |e r| * 1 ^ r :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (ht_le i j) r) (abs_nonneg _)
          _ = |e r| := by rw [one_pow, mul_one]
      exact hterm.mul_left (a i j)
    have hPhi_expand :
        (∑ i, ∑ j, a i j * Φ (∑ r : Fin (N + 1), b r * (t i j) ^ (r : ℕ))) =
          α * (∑ i, ∑ j, a i j * t i j) +
            ∑' r : ℕ, e r * (∑ i, ∑ j, a i j * (t i j) ^ r) := by
      have hrew : ∀ i j,
          a i j * Φ (∑ r : Fin (N + 1), b r * (t i j) ^ (r : ℕ)) =
            a i j * (α * t i j) + ∑' r : ℕ, a i j * (e r * (t i j) ^ r) := by
        intro i j
        rw [hΦ_series (t i j) (ht_le i j), mul_add, tsum_mul_left]
      simp_rw [hrew, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      · have hinner : ∀ i : Fin m,
            (∑ j : Fin n, ∑' r : ℕ, a i j * (e r * (t i j) ^ r)) =
              ∑' r : ℕ, ∑ j : Fin n, a i j * (e r * (t i j) ^ r) := by
          intro i
          exact (Summable.tsum_finsetSum fun j _ => hsum_e i j).symm
        simp_rw [hinner]
        have houter_sum : ∀ i : Fin m,
            Summable (fun r : ℕ => ∑ j : Fin n, a i j * (e r * (t i j) ^ r)) := by
          intro i
          exact summable_sum fun j _ => hsum_e i j
        rw [(Summable.tsum_finsetSum fun i _ => houter_sum i).symm]
        refine tsum_congr fun r => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
    have hpow_le_S : ∀ r : ℕ, |∑ i, ∑ j, a i j * (t i j) ^ r| ≤ S := by
      intro r
      rcases tensor_pow_unit r x' y' hx' hy' with ⟨Dr, Xr, Yr, hXr, hYr, hXYr⟩
      have hrew : ∀ i j, ∑ k, Xr i k * Yr j k = (t i j) ^ r := fun i j => hXYr i j
      simpa only [hrew] using hval_le_S Dr Xr Yr hXr hYr
    have htail_bound : |∑' r : ℕ, e r * (∑ i, ∑ j, a i j * (t i j) ^ r)| ≤ β * S := by
      have hdom : Summable (fun r : ℕ => |e r| * S) := he_sum.mul_right S
      have hnorm_sum : Summable (fun r : ℕ => ‖e r * (∑ i, ∑ j, a i j * (t i j) ^ r)‖) := by
        refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun r => ?_) hdom
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (hpow_le_S r) (abs_nonneg _)
      calc
        |∑' r : ℕ, e r * (∑ i, ∑ j, a i j * (t i j) ^ r)|
            = ‖∑' r : ℕ, e r * (∑ i, ∑ j, a i j * (t i j) ^ r)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∑' r : ℕ, ‖e r * (∑ i, ∑ j, a i j * (t i j) ^ r)‖ :=
              norm_tsum_le_tsum_norm hnorm_sum
        _ ≤ ∑' r : ℕ, |e r| * S := by
              refine hnorm_sum.tsum_le_tsum (fun r => ?_) hdom
              rw [Real.norm_eq_abs, abs_mul]
              exact mul_le_mul_of_nonneg_left (hpow_le_S r) (abs_nonneg _)
        _ = β * S := by rw [tsum_mul_right]
    have hα_mul : α * |∑ i, ∑ j, a i j * t i j| ≤ M + β * S := by
      have heq :
          α * (∑ i, ∑ j, a i j * t i j) =
            (∑ i, ∑ j, a i j * Φ (∑ r : Fin (N + 1), b r * (t i j) ^ (r : ℕ))) -
              (∑' r : ℕ, e r * (∑ i, ∑ j, a i j * (t i j) ^ r)) := by
        linarith [hPhi_expand]
      have habs :
          |α * (∑ i, ∑ j, a i j * t i j)| ≤ M + β * S := by
        rw [heq]
        calc
          |(∑ i, ∑ j, a i j * Φ (∑ r : Fin (N + 1), b r * (t i j) ^ (r : ℕ))) -
              (∑' r : ℕ, e r * (∑ i, ∑ j, a i j * (t i j) ^ r))|
              ≤ |∑ i, ∑ j, a i j * Φ (∑ r : Fin (N + 1), b r * (t i j) ^ (r : ℕ))| +
                |∑' r : ℕ, e r * (∑ i, ∑ j, a i j * (t i j) ^ r)| := abs_sub _ _
          _ ≤ M + β * S := add_le_add hPhi_bound htail_bound
      rwa [abs_mul, abs_of_pos hα] at habs
    exact (le_div_iff₀' hα).mpr hα_mul
  have hS_le : S ≤ (M + β * S) / α := csSup_le hVals_ne hS_step
  have hS_le_KM : S ≤ K * M := by
    have h1 : α * S ≤ M + β * S := (le_div_iff₀' hα).mp hS_le
    have h2 : (α - β) * S ≤ M := by linarith
    have h3 : S ≤ M / (α - β) := (le_div_iff₀' hgap_pos).mpr h2
    simpa [K, div_eq_inv_mul] using h3
  exact ⟨s0, t0, hs0, ht0, (hval_le_S d x y hx hy).trans hS_le_KM⟩

private lemma sqrt_two_le_of_works (K : ℝ)
    (hK : OMA.S_aist_real_grothendieck_constant.Works K) :
    Real.sqrt 2 ≤ K := by
  let a : Fin 2 → Fin 2 → ℝ := fun i j => if i = 1 ∧ j = 1 then -1 else 1
  let x : Fin 2 → Fin 2 → ℝ := fun i k => if i = k then 1 else 0
  let y : Fin 2 → Fin 2 → ℝ := fun j k =>
    if j = 1 ∧ k = 1 then -(Real.sqrt 2)⁻¹ else (Real.sqrt 2)⁻¹
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hx : ∀ i : Fin 2, ∑ k : Fin 2, x i k ^ 2 = 1 := by
    intro i
    fin_cases i <;> simp [x]
  have hy : ∀ j : Fin 2, ∑ k : Fin 2, y j k ^ 2 = 1 := by
    intro j
    rw [Fin.sum_univ_two]
    have hterm : ∀ k : Fin 2, y j k ^ 2 = ((Real.sqrt 2)⁻¹) ^ 2 := by
      intro k
      dsimp only [y]
      split_ifs <;> simp
    rw [hterm 0, hterm 1, inv_pow, hsq2]
    norm_num
  rcases hK 2 2 2 a x y hx hy with ⟨s, t, hs, ht, hle⟩
  have hlhs : ∑ i : Fin 2, ∑ j : Fin 2, a i j * ∑ k : Fin 2, x i k * y j k =
      2 * Real.sqrt 2 := by
    simp only [Fin.sum_univ_two, a, x, y, Fin.isValue, zero_ne_one, one_ne_zero,
      and_self, false_and, and_false, ↓reduceIte, one_mul, zero_mul, add_zero, zero_add,
      neg_one_mul, neg_neg]
    have hmul : 4 * (Real.sqrt 2)⁻¹ = 2 * Real.sqrt 2 := by
      have hne : Real.sqrt 2 ≠ 0 := ne_of_gt hsqrt2_pos
      field_simp [hne]
      nlinarith [hsq2]
    linarith
  have hrhs : |∑ i : Fin 2, ∑ j : Fin 2, a i j * s i * t j| = 2 := by
    simp only [Fin.sum_univ_two, a, Fin.isValue, zero_ne_one, false_and, and_false,
      and_self, ↓reduceIte, one_mul, neg_one_mul]
    rcases hs 0 with h0 | h0 <;> rcases hs 1 with h1 | h1 <;>
      rcases ht 0 with h2 | h2 <;> rcases ht 1 with h3 | h3 <;>
      norm_num [h0, h1, h2, h3]
  rw [hlhs, hrhs, abs_of_pos (by positivity)] at hle
  linarith

private lemma ball_to_sphere_lift {m n d : ℕ}
    (x : Fin m → Fin d → ℝ) (y : Fin n → Fin d → ℝ)
    (hx : ∀ i, ∑ k, x i k ^ 2 ≤ 1) (hy : ∀ j, ∑ k, y j k ^ 2 ≤ 1) :
    ∃ (X : Fin m → Fin (d + 2) → ℝ) (Y : Fin n → Fin (d + 2) → ℝ),
      (∀ i, ∑ k, X i k ^ 2 = 1) ∧
      (∀ j, ∑ k, Y j k ^ 2 = 1) ∧
      (∀ i j, ∑ k, X i k * Y j k = ∑ k, x i k * y j k) := by
  let X : Fin m → Fin (d + 2) → ℝ := fun i k =>
    if h : (k : ℕ) < d then x i ⟨k, h⟩
    else if (k : ℕ) = d then Real.sqrt (1 - ∑ r, x i r ^ 2)
    else 0
  let Y : Fin n → Fin (d + 2) → ℝ := fun j k =>
    if h : (k : ℕ) < d then y j ⟨k, h⟩
    else if (k : ℕ) = d then 0
    else Real.sqrt (1 - ∑ r, y j r ^ 2)
  refine ⟨X, Y, ?_, ?_, ?_⟩
  · intro i
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have hbody : ∀ k : Fin d, X i k.castSucc.castSucc ^ 2 = x i k ^ 2 := by
      intro k
      simp [X, k.isLt]
    have hlast1 : X i (Fin.last d).castSucc ^ 2 = 1 - ∑ r, x i r ^ 2 := by
      have h1 : ¬ (d : ℕ) < d := lt_irrefl d
      simp only [X, Fin.val_castSucc, Fin.val_last, h1, ↓reduceDIte, ↓reduceIte]
      exact Real.sq_sqrt (sub_nonneg.mpr (hx i))
    have hlast2 : X i (Fin.last (d + 1)) ^ 2 = 0 := by
      have h1 : ¬ (d + 1 : ℕ) < d := by omega
      simp [X, h1]
    simp_rw [hbody]
    rw [hlast1, hlast2]
    ring
  · intro j
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have hbody : ∀ k : Fin d, Y j k.castSucc.castSucc ^ 2 = y j k ^ 2 := by
      intro k
      simp [Y, k.isLt]
    have hlast1 : Y j (Fin.last d).castSucc ^ 2 = 0 := by
      simp [Y]
    have hlast2 : Y j (Fin.last (d + 1)) ^ 2 = 1 - ∑ r, y j r ^ 2 := by
      have h1 : ¬ (d + 1 : ℕ) < d := by omega
      have h2 : (d + 1 : ℕ) ≠ d := by omega
      simp only [Y, Fin.val_last, h1, h2, ↓reduceDIte, ↓reduceIte]
      exact Real.sq_sqrt (sub_nonneg.mpr (hy j))
    simp_rw [hbody]
    rw [hlast1, hlast2]
    ring
  · intro i j
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have hbody : ∀ k : Fin d,
        X i k.castSucc.castSucc * Y j k.castSucc.castSucc = x i k * y j k := by
      intro k
      simp [X, Y, k.isLt]
    have hlast1 : X i (Fin.last d).castSucc * Y j (Fin.last d).castSucc = 0 := by
      simp [X, Y]
    have hlast2 : X i (Fin.last (d + 1)) * Y j (Fin.last (d + 1)) = 0 := by
      have h1 : ¬ (d + 1 : ℕ) < d := by omega
      simp [X, Y, h1]
    simp_rw [hbody]
    rw [hlast1, hlast2]
    ring

def H1 : Prop :=
  ∃ (Φ : ℝ → ℝ) (N : ℕ) (b : Fin (N + 1) → ℝ) (α : ℝ) (e : ℕ → ℝ),
    (∑ r : Fin (N + 1), |b r| ≤ 1) ∧
    0 < α ∧
    Summable (fun r => |e r|) ∧
    (100000000 : ℝ) / 177987164 < α - ∑' r : ℕ, |e r| ∧
    (∀ (m n d : ℕ) (X : Fin m → Fin d → ℝ) (Y : Fin n → Fin d → ℝ),
      (∀ i, ∑ k, X i k ^ 2 = 1) → (∀ j, ∑ k, Y j k ^ 2 = 1) →
      ∀ ε : ℝ, 0 < ε →
        ∃ (L : ℕ) (w : Fin L → ℝ) (u : Fin L → Fin m → ℝ) (v : Fin L → Fin n → ℝ),
          (∀ ℓ, 0 ≤ w ℓ) ∧ (∑ ℓ, w ℓ = 1) ∧
          (∀ ℓ i, |u ℓ i| ≤ 1) ∧ (∀ ℓ j, |v ℓ j| ≤ 1) ∧
          ∀ i j, |Φ (∑ k, X i k * Y j k) - ∑ ℓ, w ℓ * u ℓ i * v ℓ j| ≤ ε) ∧
    (∀ t : ℝ, |t| ≤ 1 →
      Φ (∑ r : Fin (N + 1), b r * t ^ (r : ℕ)) = α * t + ∑' r : ℕ, e r * t ^ r)

def H2 : Prop :=
  ∀ K : ℝ, Real.sqrt 2 ≤ K → K < 1773 / 1000 →
    ∃ (m n d : ℕ) (a : Fin m → Fin n → ℝ)
      (x : Fin m → Fin d → ℝ) (y : Fin n → Fin d → ℝ),
      (∀ i, ∑ k, x i k ^ 2 ≤ 1) ∧
      (∀ j, ∑ k, y j k ^ 2 ≤ 1) ∧
      ∀ s : Fin m → ℝ, ∀ t : Fin n → ℝ,
        (∀ i, s i = 1 ∨ s i = -1) → (∀ j, t j = 1 ∨ t j = -1) →
        K * |∑ i, ∑ j, a i j * s i * t j| <
          |∑ i, ∑ j, a i j * ∑ k, x i k * y j k|

theorem main : H1 → H2 → type_of% @OMA.S_aist_real_grothendieck_constant.main := by
  intro h1 h2
  constructor
  · rcases h1 with ⟨Φ, N, b, α, e, hb, hα, he_sum, hbound, hΦ_real, hΦ_series⟩
    exact works_of_kernel_bootstrap Φ N b hb α hα e he_sum hbound hΦ_real hΦ_series
  · intro K hKlt hWorks
    have hsqrt2 : Real.sqrt 2 ≤ K := sqrt_two_le_of_works K hWorks
    rcases h2 K hsqrt2 hKlt with ⟨m, n, d, a, x, y, hx, hy, hwit⟩
    rcases ball_to_sphere_lift x y hx hy with ⟨X, Y, hX, hY, hXY⟩
    rcases hWorks m n (d + 2) a X Y hX hY with ⟨s, t, hs, ht, hle⟩
    have hstrict := hwit s t hs ht
    simp_rw [hXY] at hle
    linarith

end OMA.R_aist_real_grothendieck_constant_R1
