import OMAStatements.S_mo_160605

open scoped Topology BigOperators NNReal ENNReal
open Filter Finset

namespace OMA.P160605

/-- The Banach algebra `ℓ¹(ℕ, ℂ)` of absolutely summable complex sequences under Cauchy product. -/
structure L1 where
  toLp : lp (fun _ : ℕ => ℂ) 1

namespace L1

def coeff (a : L1) (n : ℕ) : ℂ := a.toLp n

theorem ext {a b : L1} (h : ∀ n, a.coeff n = b.coeff n) : a = b := by
  cases a; cases b; congr 1; exact lp.ext (funext h)

theorem summable_norm (a : L1) : Summable fun n => ‖a.coeff n‖ := by
  simpa [coeff] using (lp.memℓp a.toLp).summable (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)

theorem summable (a : L1) : Summable a.coeff := (summable_norm a).of_norm

noncomputable def ofSeq (f : ℕ → ℂ) (hf : Summable fun n => ‖f n‖) : L1 :=
  ⟨⟨f, memℓp_gen (by simpa using hf)⟩⟩

@[simp]
theorem coeff_ofSeq (f : ℕ → ℂ) (hf : Summable fun n => ‖f n‖) (n : ℕ) :
    (ofSeq f hf).coeff n = f n := rfl

noncomputable instance : NormedAddCommGroup L1 where
  add a b := ⟨a.toLp + b.toLp⟩
  zero := ⟨0⟩
  neg a := ⟨-a.toLp⟩
  sub a b := ⟨a.toLp - b.toLp⟩
  nsmul n a := ⟨n • a.toLp⟩
  zsmul z a := ⟨z • a.toLp⟩
  add_assoc a b c := congrArg L1.mk (add_assoc a.toLp b.toLp c.toLp)
  zero_add a := congrArg L1.mk (zero_add a.toLp)
  add_zero a := congrArg L1.mk (add_zero a.toLp)
  nsmul_zero a := congrArg L1.mk (zero_nsmul a.toLp)
  nsmul_succ n a := congrArg L1.mk (succ_nsmul a.toLp n)
  zsmul_zero' a := congrArg L1.mk (SubNegMonoid.zsmul_zero' a.toLp)
  zsmul_succ' n a := congrArg L1.mk (SubNegMonoid.zsmul_succ' n a.toLp)
  zsmul_neg' n a := congrArg L1.mk (SubNegMonoid.zsmul_neg' n a.toLp)
  neg_add_cancel a := congrArg L1.mk (neg_add_cancel a.toLp)
  add_comm a b := congrArg L1.mk (add_comm a.toLp b.toLp)
  sub_eq_add_neg a b := congrArg L1.mk (sub_eq_add_neg a.toLp b.toLp)
  norm a := ‖a.toLp‖
  dist a b := dist a.toLp b.toLp
  edist a b := edist a.toLp b.toLp
  dist_self a := dist_self a.toLp
  dist_comm a b := dist_comm a.toLp b.toLp
  dist_triangle a b c := dist_triangle a.toLp b.toLp c.toLp
  edist_dist a b := edist_dist a.toLp b.toLp
  dist_eq a b := by
    change dist a.toLp b.toLp = ‖-a.toLp + b.toLp‖
    rw [dist_eq_norm_sub, ← norm_neg, neg_sub, sub_eq_add_neg, add_comm]
  eq_of_dist_eq_zero {a b} h := by
    cases a; cases b; congr 1; exact eq_of_dist_eq_zero h

theorem norm_def (a : L1) : ‖a‖ = ∑' n, ‖a.coeff n‖ := by
  change ‖a.toLp‖ = ∑' n, ‖a.toLp n‖
  rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
  simp

private def l1AddEquivLp : L1 ≃+ lp (fun _ : ℕ => ℂ) 1 where
  toFun := L1.toLp
  invFun := fun x => ⟨x⟩
  left_inv := fun ⟨_⟩ => rfl
  right_inv := fun _ => rfl
  map_add' := fun _ _ => rfl

noncomputable def uniformEquivLp : L1 ≃ᵤ lp (fun _ : ℕ => ℂ) 1 where
  __ := l1AddEquivLp
  uniformContinuous_toFun := Metric.uniformContinuous_iff.mpr (fun ε hε => ⟨ε, hε, fun _ _ h => h⟩)
  uniformContinuous_invFun := Metric.uniformContinuous_iff.mpr (fun ε hε => ⟨ε, hε, fun _ _ h => h⟩)

instance : CompleteSpace L1 :=
  completeSpace_congr uniformEquivLp.isUniformEmbedding |>.mpr inferInstance

private noncomputable def l1One : L1 :=
  ofSeq (fun n => if n = 0 then 1 else 0)
    (summable_of_ne_finset_zero (s := {0}) (fun n hn => by simp [Finset.mem_singleton.not.mp hn]))

private noncomputable def l1Mul (a b : L1) : L1 :=
  ofSeq (fun n => ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n, a.coeff kl.1 * b.coeff kl.2)
    (summable_norm_sum_mul_antidiagonal_of_summable_norm a.summable_norm b.summable_norm)

private noncomputable def toPS (a : L1) : PowerSeries ℂ := PowerSeries.mk a.coeff

private theorem toPS_injective : Function.Injective toPS := by
  intro a b h
  apply L1.ext; intro n
  have := congrArg (PowerSeries.coeff n) h
  simpa [toPS, PowerSeries.coeff_mk] using this

private theorem toPS_one : toPS l1One = 1 := by
  ext n
  simp [toPS, PowerSeries.coeff_mk, l1One, coeff_ofSeq]

private theorem toPS_mul (a b : L1) : toPS (l1Mul a b) = toPS a * toPS b := by
  ext n
  simp [toPS, PowerSeries.coeff_mk, l1Mul, coeff_ofSeq, PowerSeries.coeff_mul]

private theorem toPS_add (a b : L1) : toPS (a + b) = toPS a + toPS b := by
  ext n
  simp only [toPS, map_add, PowerSeries.coeff_mk]
  change (a.toLp + b.toLp) n = a.toLp n + b.toLp n
  simp

noncomputable instance : NormedCommRing L1 where
  one := l1One
  mul := l1Mul
  mul_assoc a b c := toPS_injective (by
    change toPS (l1Mul (l1Mul a b) c) = toPS (l1Mul a (l1Mul b c))
    simp [toPS_mul, mul_assoc])
  one_mul a := toPS_injective (by
    change toPS (l1Mul l1One a) = toPS a
    simp [toPS_mul, toPS_one])
  mul_one a := toPS_injective (by
    change toPS (l1Mul a l1One) = toPS a
    simp [toPS_mul, toPS_one])
  left_distrib a b c := toPS_injective (by
    change toPS (l1Mul a (b + c)) = toPS (l1Mul a b + l1Mul a c)
    simp [toPS_mul, toPS_add, left_distrib])
  right_distrib a b c := toPS_injective (by
    change toPS (l1Mul (a + b) c) = toPS (l1Mul a c + l1Mul b c)
    simp [toPS_mul, toPS_add, right_distrib])
  zero_mul a := by
    apply L1.ext; intro n
    change (l1Mul 0 a).coeff n = (0 : L1).coeff n
    have h0 : ∀ m, (0 : L1).coeff m = 0 := fun m => by change (0 : lp _ 1) m = 0; simp
    simp [l1Mul, h0]
  mul_zero a := by
    apply L1.ext; intro n
    change (l1Mul a 0).coeff n = (0 : L1).coeff n
    have h0 : ∀ m, (0 : L1).coeff m = 0 := fun m => by change (0 : lp _ 1) m = 0; simp
    simp [l1Mul, h0]
  mul_comm a b := toPS_injective (by
    change toPS (l1Mul a b) = toPS (l1Mul b a)
    simp [toPS_mul, mul_comm])
  dist_eq a b := by
    change dist a.toLp b.toLp = ‖-a.toLp + b.toLp‖
    rw [dist_eq_norm_sub, ← norm_neg, neg_sub, sub_eq_add_neg, add_comm]
  norm_mul_le a b := by
    change ‖l1Mul a b‖ ≤ ‖a‖ * ‖b‖
    rw [norm_def, norm_def, norm_def]
    rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm]
    · refine Summable.tsum_le_tsum (fun n => ?_)
        (summable_norm_sum_mul_antidiagonal_of_summable_norm a.summable_norm b.summable_norm) ?_
      · calc ‖(l1Mul a b).coeff n‖
            = ‖∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n, a.coeff kl.1 * b.coeff kl.2‖ := rfl
          _ ≤ ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n, ‖a.coeff kl.1 * b.coeff kl.2‖ := norm_sum_le _ _
          _ = ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n, ‖a.coeff kl.1‖ * ‖b.coeff kl.2‖ := by
              congr 1; ext kl; exact norm_mul _ _
      · have h1 : Summable fun n => ‖‖a.coeff n‖‖ := by simpa using a.summable_norm
        have h2 : Summable fun n => ‖‖b.coeff n‖‖ := by simpa using b.summable_norm
        simpa using summable_sum_mul_antidiagonal_of_summable_norm' h1 a.summable_norm h2 b.summable_norm
    · simpa using a.summable_norm
    · simpa using b.summable_norm

@[simp] theorem coeff_zero (n : ℕ) : (0 : L1).coeff n = 0 := by
  change (0 : lp (fun _ : ℕ => ℂ) 1) n = 0; simp
@[simp] theorem coeff_add (a b : L1) (n : ℕ) : (a + b).coeff n = a.coeff n + b.coeff n := by
  change (a.toLp + b.toLp) n = a.toLp n + b.toLp n; simp
@[simp] theorem coeff_neg (a : L1) (n : ℕ) : (-a).coeff n = -a.coeff n := by
  change (-a.toLp) n = -a.toLp n; simp
@[simp] theorem coeff_sub (a b : L1) (n : ℕ) : (a - b).coeff n = a.coeff n - b.coeff n := by
  change (a.toLp - b.toLp) n = a.toLp n - b.toLp n; simp
@[simp] theorem coeff_one (n : ℕ) : (1 : L1).coeff n = if n = 0 then 1 else 0 := rfl
@[simp] theorem coeff_mul (a b : L1) (n : ℕ) :
    (a * b).coeff n = ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n, a.coeff kl.1 * b.coeff kl.2 := by
  change (l1Mul a b).coeff n = _
  exact coeff_ofSeq _ _ n

instance : NormOneClass L1 where
  norm_one := by
    rw [norm_def, tsum_eq_single 0]
    · simp
    · intro n hn; simp [hn]

noncomputable instance : NormedAlgebra ℂ L1 := by
  letI : SMul ℂ L1 := ⟨fun c a => ⟨c • a.toLp⟩⟩
  have hsmul : ∀ (c : ℂ) (a : L1) (n : ℕ), (c • a).coeff n = c * a.coeff n := fun _ _ _ => rfl
  have hps_smul : ∀ (c : ℂ) (a : L1), toPS (c • a) = c • toPS a := by
    intro c a; ext n
    simp only [toPS, PowerSeries.coeff_mk, hsmul, PowerSeries.coeff_smul, smul_eq_mul]
  have hps_mul : ∀ (a b : L1), toPS (a * b) = toPS a * toPS b := toPS_mul
  let m : Module ℂ L1 :=
    { one_smul := fun a => by apply L1.ext; intro n; rw [hsmul, one_mul]
      mul_smul := fun c d a => by apply L1.ext; intro n; rw [hsmul, hsmul, hsmul, mul_assoc]
      smul_zero := fun c => by apply L1.ext; intro n; rw [hsmul, coeff_zero, mul_zero]
      smul_add := fun c a b => by
        apply L1.ext; intro n; simp only [coeff_add, hsmul, mul_add]
      add_smul := fun c d a => by
        apply L1.ext; intro n; simp only [coeff_add, hsmul, add_mul]
      zero_smul := fun a => by apply L1.ext; intro n; rw [hsmul, coeff_zero, zero_mul] }
  let alg : Algebra ℂ L1 :=
    @Algebra.ofModule ℂ L1 _ _ m
      (fun c a b => toPS_injective (by simp only [hps_smul, hps_mul, smul_mul_assoc]))
      (fun c a b => toPS_injective (by simp only [hps_smul, hps_mul, mul_smul_comm]))
  exact
    { alg with
      norm_smul_le := fun c a => by
        rw [norm_def, norm_def]
        calc ∑' n, ‖(c • a).coeff n‖
            = ∑' n, ‖c‖ * ‖a.coeff n‖ := by
                congr 1; ext n
                have hc : (c • a).coeff n = c * a.coeff n := rfl
                rw [hc, norm_mul]
          _ = ‖c‖ * ∑' n, ‖a.coeff n‖ := tsum_mul_left
          _ ≤ ‖c‖ * ∑' n, ‖a.coeff n‖ := le_rfl }

@[simp] theorem coeff_smul (c : ℂ) (a : L1) (n : ℕ) : (c • a).coeff n = c * a.coeff n := rfl

private theorem toPS_mul' (a b : L1) : toPS (a * b) = toPS a * toPS b := toPS_mul a b

theorem algebraMap_eq (c : ℂ) : algebraMap ℂ L1 c = c • 1 :=
  Algebra.algebraMap_eq_smul_one c

/-- The shift element `T = z` in `L1`. -/
noncomputable def shift : L1 :=
  ofSeq (fun n => if n = 1 then 1 else 0)
    (summable_of_ne_finset_zero (s := {1}) (fun n hn => by simp [Finset.mem_singleton.not.mp hn]))

@[simp]
theorem coeff_shift (n : ℕ) : shift.coeff n = if n = 1 then 1 else 0 := rfl

theorem norm_shift : ‖shift‖ = 1 := by
  rw [norm_def, tsum_eq_single 1]
  · simp
  · intro n hn; simp [hn]

theorem coeff_shift_pow (k n : ℕ) : (shift ^ k).coeff n = if n = k then 1 else 0 := by
  have hps : toPS (shift ^ k) = PowerSeries.X ^ k := by
    have h1 : toPS shift = PowerSeries.X := by
      ext m
      simp [toPS, PowerSeries.coeff_mk, PowerSeries.coeff_X]
    induction k with
    | zero => exact toPS_one
    | succ k ih => rw [pow_succ, pow_succ, toPS_mul', ih, h1]
  have := congrArg (PowerSeries.coeff n) hps
  simpa [toPS, PowerSeries.coeff_mk, PowerSeries.coeff_X_pow] using this

theorem tendsto_partialSum (a : L1) :
    Tendsto (fun N => ∑ n ∈ Finset.range N, a.coeff n • shift ^ n) atTop (𝓝 a) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hcoeff : ∀ N k, (∑ n ∈ Finset.range N, a.coeff n • shift ^ n - a).coeff k =
      if k < N then 0 else -a.coeff k := by
    intro N k
    have hs : (∑ n ∈ Finset.range N, a.coeff n • shift ^ n).coeff k =
        ∑ n ∈ Finset.range N, (a.coeff n • shift ^ n).coeff k := by
      induction N with
      | zero => simp
      | succ N ih => simp [Finset.sum_range_succ, ih]
    rw [coeff_sub, hs]
    simp_rw [coeff_smul, coeff_shift_pow, mul_ite, mul_one, mul_zero, eq_comm (a := k)]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_range]
    split_ifs <;> simp
  have hnorm : ∀ N, ‖∑ n ∈ Finset.range N, a.coeff n • shift ^ n - a‖ =
      ∑' k, ‖a.coeff k‖ - ∑ k ∈ Finset.range N, ‖a.coeff k‖ := by
    intro N
    rw [norm_def]
    have hsplit := a.summable_norm.sum_add_tsum_compl (s := Finset.range N)
    have hcompl : ∀ k, (if k < N then (0 : ℝ) else ‖a.coeff k‖) =
        ‖(∑ n ∈ Finset.range N, a.coeff n • shift ^ n - a).coeff k‖ := by
      intro k; rw [hcoeff]; split_ifs <;> simp
    have heq : ∑' k, ‖(∑ n ∈ Finset.range N, a.coeff n • shift ^ n - a).coeff k‖ =
        ∑' k : ↑(Finset.range N : Set ℕ)ᶜ, ‖a.coeff k‖ := by
      rw [tsum_subtype (Finset.range N : Set ℕ)ᶜ (fun k => ‖a.coeff k‖)]
      congr 1; ext k
      rw [← hcompl k]
      by_cases hk : k ∈ Finset.range N
      · simp [Finset.mem_range.mp hk, Set.indicator_of_notMem]
      · simp only [Finset.mem_range.not.mp hk, ↓reduceIte]
        rw [Set.indicator_of_mem]
        simpa [Finset.mem_range] using hk
    linarith [heq, hsplit]
  simp_rw [hnorm]
  have ht := a.summable_norm.hasSum.tendsto_sum_nat
  have hts : Filter.Tendsto (fun N => ∑' k, ‖a.coeff k‖ - ∑ k ∈ Finset.range N, ‖a.coeff k‖)
      Filter.atTop (nhds (∑' k, ‖a.coeff k‖ - ∑' k, ‖a.coeff k‖)) :=
    tendsto_const_nhds.sub ht
  simpa only [sub_self] using hts

/-- Evaluation at `z` in the closed unit disk. -/
noncomputable def eval (a : L1) (z : ℂ) : ℂ := ∑' n, a.coeff n * z ^ n

theorem summable_eval (a : L1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Summable fun n => ‖a.coeff n * z ^ n‖ := by
  refine a.summable_norm.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)

theorem eval_add (a b : L1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    eval (a + b) z = eval a z + eval b z := by
  simp only [eval, coeff_add, add_mul]
  exact ((summable_eval a hz).of_norm).tsum_add ((summable_eval b hz).of_norm)

theorem eval_smul (c : ℂ) (a : L1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    eval (c • a) z = c * eval a z := by
  simp only [eval, coeff_smul, mul_assoc]
  exact ((summable_eval a hz).of_norm).tsum_mul_left c

theorem eval_one (z : ℂ) : eval 1 z = 1 := by
  simp only [eval, coeff_one]
  rw [tsum_eq_single 0]
  · simp
  · intro n hn; simp [hn]

theorem eval_mul (a b : L1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    eval (a * b) z = eval a z * eval b z := by
  rw [eval, eval, eval, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    (summable_eval a hz) (summable_eval b hz)]
  congr 1; ext n
  rw [coeff_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun kl hkl => ?_)
  have h : kl.1 + kl.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hkl
  rw [← h, pow_add]
  ring

theorem norm_eval_le (a : L1) {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖eval a z‖ ≤ ‖a‖ := by
  rw [eval, norm_def]
  calc ‖∑' n, a.coeff n * z ^ n‖
      ≤ ∑' n, ‖a.coeff n * z ^ n‖ := norm_tsum_le_tsum_norm (summable_eval a hz)
    _ ≤ ∑' n, ‖a.coeff n‖ := by
        refine (summable_eval a hz).tsum_le_tsum (fun n => ?_) a.summable_norm
        rw [norm_mul, norm_pow]
        exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)

/-- Every multiplicative linear functional `L1 →ₐ[ℂ] ℂ` is norm-contractive. -/
theorem algHom_norm_le (φ : L1 →ₐ[ℂ] ℂ) (a : L1) : ‖φ a‖ ≤ ‖a‖ := by
  by_contra! h
  have hne : φ a ≠ 0 := by
    intro hz; rw [hz, norm_zero] at h; exact not_lt_of_ge (norm_nonneg a) h
  have hlt : ‖(φ a)⁻¹ • a‖ < 1 := by
    have h1 : ‖(φ a)⁻¹ • a‖ ≤ ‖(φ a)⁻¹‖ * ‖a‖ := norm_smul_le _ _
    rw [norm_inv] at h1
    exact lt_of_le_of_lt h1 (inv_mul_lt_one₀ (norm_pos_iff.mpr hne) |>.mpr h)
  have hu : IsUnit (1 - (φ a)⁻¹ • a) := isUnit_one_sub_of_norm_lt_one hlt
  have h0 : φ (1 - (φ a)⁻¹ • a) ≠ 0 := (hu.map φ).ne_zero
  apply h0
  simp [map_sub, map_one, map_smul, hne]

/-- Wiener's `1/f` theorem for `L1`: if `eval a z ≠ 0` on the closed unit disk, `a` is a unit. -/
theorem isUnit_of_eval_ne_zero (a : L1) (ha : ∀ z : ℂ, ‖z‖ ≤ 1 → eval a z ≠ 0) : IsUnit a := by
  by_contra hnot
  have hne_top : Ideal.span {a} ≠ ⊤ := by
    rw [Ideal.ne_top_iff_one, Ideal.mem_span_singleton]
    rintro ⟨b, hb⟩
    exact hnot (isUnit_iff_exists_inv.mpr ⟨b, hb.symm⟩)
  obtain ⟨M, hMmax, hMa⟩ := Ideal.exists_le_maximal (Ideal.span {a}) hne_top
  have haM : a ∈ M := hMa (Ideal.subset_span (Set.mem_singleton a))
  have hM_disj : Disjoint (M : Set L1) (Set.range (Units.val : L1ˣ → L1)) := by
    rw [Set.disjoint_left]
    rintro x hxM ⟨u, rfl⟩
    exact hMmax.ne_top (Ideal.eq_top_of_isUnit_mem M hxM u.isUnit)
  have hM_closed : IsClosed (M : Set L1) := by
    have hcl_sub : (M.topologicalClosure : Set L1) ⊆ (Set.range (Units.val : L1ˣ → L1))ᶜ :=
      closure_minimal hM_disj.subset_compl_right Units.isOpen.isClosed_compl
    have hcl_ne_top : M.topologicalClosure ≠ ⊤ := by
      intro htop
      have h1 : (1 : L1) ∈ (M.topologicalClosure : Set L1) := htop ▸ Submodule.mem_top
      exact hcl_sub h1 ⟨1, rfl⟩
    have heq := hMmax.eq_of_le hcl_ne_top M.le_topologicalClosure
    rw [heq]
    exact M.isClosed_topologicalClosure
  have : M.IsMaximal := hMmax
  have : IsClosed (M : Set L1) := hM_closed
  let : Field (L1 ⧸ M) := Ideal.Quotient.field M
  let : NormedCommRing (L1 ⧸ M) := Ideal.Quotient.normedCommRing M
  let : NormedAlgebra ℂ (L1 ⧸ M) := Ideal.Quotient.normedAlgebra M ℂ
  let : CompleteSpace (L1 ⧸ M) := Submodule.Quotient.completeSpace M
  have hsurj : ∀ y : L1 ⧸ M, ∃ w : ℂ, algebraMap ℂ (L1 ⧸ M) w = y := by
    intro y
    obtain ⟨w, hw⟩ := spectrum.nonempty y
    rw [spectrum.mem_iff] at hw
    have hz : algebraMap ℂ (L1 ⧸ M) w - y = 0 := by_contra fun h => hw (IsUnit.mk0 _ h)
    exact ⟨w, sub_eq_zero.mp hz⟩
  let e : (L1 ⧸ M) ≃ₐ[ℂ] ℂ :=
    (AlgEquiv.ofBijective (Algebra.ofId ℂ (L1 ⧸ M))
      ⟨(algebraMap ℂ (L1 ⧸ M)).injective, hsurj⟩).symm
  let φ : L1 →ₐ[ℂ] ℂ := e.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ M)
  have hcont : Continuous φ :=
    AddMonoidHomClass.continuous_of_bound φ 1 (fun b => by simpa using algHom_norm_le φ b)
  let z := φ shift
  have hz : ‖z‖ ≤ 1 := by
    calc ‖z‖ ≤ ‖shift‖ := algHom_norm_le φ shift
      _ = 1 := norm_shift
  have hφ_eq : ∀ b : L1, φ b = eval b z := by
    intro b
    have ht := (hcont.tendsto b).comp (tendsto_partialSum b)
    have hsum : Tendsto (fun N => ∑ n ∈ Finset.range N, b.coeff n * z ^ n) atTop (𝓝 (φ b)) := by
      convert ht using 1
      ext N
      simp only [Function.comp_apply, map_sum, map_smul, map_pow, smul_eq_mul, z]
    have hs : Summable fun n => b.coeff n * z ^ n := (summable_eval b hz).of_norm
    exact tendsto_nhds_unique hsum hs.hasSum.tendsto_sum_nat
  have hφa : φ a = 0 := by
    simp only [φ, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr haM, map_zero]
  exact ha z hz ((hφ_eq a).symm.trans hφa)

/-- Complex conjugation on `L1`. -/
noncomputable def conj (a : L1) : L1 :=
  ofSeq (fun n => star (a.coeff n)) (by simpa using a.summable_norm)

@[simp]
theorem coeff_conj (a : L1) (n : ℕ) : (conj a).coeff n = star (a.coeff n) := rfl

theorem conj_one : conj 1 = 1 := by
  apply L1.ext; intro n; simp [conj]

theorem conj_zero : conj 0 = 0 := by
  apply L1.ext; intro n; simp [conj]

theorem conj_add (a b : L1) : conj (a + b) = conj a + conj b := by
  apply L1.ext; intro n; simp [conj]

theorem conj_mul (a b : L1) : conj (a * b) = conj a * conj b := by
  apply L1.ext; intro n
  simp only [coeff_conj, coeff_mul, Complex.star_def, map_sum, map_mul]

theorem conj_inv_of_conj_eq {a : L1} (ha : conj a = a) (hu : IsUnit a) :
    conj (↑hu.unit⁻¹ : L1) = ↑hu.unit⁻¹ := by
  have h1 : conj (↑hu.unit⁻¹ : L1) * a = 1 := by
    calc conj (↑hu.unit⁻¹ : L1) * a
        = conj (↑hu.unit⁻¹ : L1) * conj a := by rw [ha]
      _ = conj ((↑hu.unit⁻¹ : L1) * a) := (conj_mul _ _).symm
      _ = conj 1 := by
          have hmul1 : (↑hu.unit⁻¹ : L1) * a = 1 := by
            conv_lhs => rhs; rw [← hu.unit_spec]
            exact Units.inv_mul _
          rw [hmul1]
      _ = 1 := conj_one
  have hmul2 : a * (↑hu.unit⁻¹ : L1) = 1 := by
    conv_lhs => lhs; rw [← hu.unit_spec]
    exact Units.mul_inv _
  calc conj (↑hu.unit⁻¹ : L1)
      = conj (↑hu.unit⁻¹ : L1) * (a * ↑hu.unit⁻¹) := by rw [hmul2, mul_one]
    _ = (conj (↑hu.unit⁻¹ : L1) * a) * ↑hu.unit⁻¹ := (mul_assoc _ _ _).symm
    _ = ↑hu.unit⁻¹ := by rw [h1, one_mul]

end L1

/-- Eneström-Kakeya non-vanishing on the closed unit disk for strictly decreasing probabilities. -/
theorem enestrom_kakeya (p : ℕ → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hpsum : HasSum p 1)
    (hpanti : StrictAnti p) :
    ∀ z : ℂ, ‖z‖ ≤ 1 → ∑' i, (p i : ℂ) * z ^ i ≠ 0 := by
  have hsumm : Summable p := hpsum.summable
  have htend : Tendsto p atTop (𝓝 0) := hsumm.tendsto_atTop_zero
  let c : ℕ → ℝ := fun k => p k - p (k + 1)
  have hc_pos : ∀ k, 0 < c k := fun k => sub_pos.mpr (hpanti (Nat.lt_succ_self k))
  have hc_hasSum : HasSum c (p 0) := by
    have hsum : ∀ n, ∑ k ∈ Finset.range n, c k = p 0 - p n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ih]; simp [c]
    have hbdd : ∀ n, ∑ k ∈ Finset.range n, c k ≤ p 0 := by
      intro n; rw [hsum n]; linarith [hp0 n]
    rw [Summable.hasSum_iff_tendsto_nat]
    · simp_rw [hsum]
      simpa using tendsto_const_nhds.sub htend
    · exact summable_of_sum_range_le (fun k => (hc_pos k).le) hbdd
  intro z hz
  by_cases hz1 : z = 1
  · subst hz1
    have hcsum : HasSum (fun i => (p i : ℂ) * (1 : ℂ) ^ i) (1 : ℂ) := by
      convert hpsum.map Complex.ofRealHom Complex.continuous_ofReal using 1
      · ext i; simp
      · simp
    rw [hcsum.tsum_eq]
    exact one_ne_zero
  have hpsumm : Summable fun i => (p i : ℂ) * z ^ i := by
    refine Summable.of_norm ?_
    refine hsumm.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => ?_)
    rw [norm_mul, Complex.norm_real, norm_pow, Real.norm_of_nonneg (hp0 i)]
    exact mul_le_of_le_one_right (hp0 i) (pow_le_one₀ (norm_nonneg _) hz)
  have hcsumm : Summable fun k => (c k : ℂ) * z ^ (k + 1) := by
    refine Summable.of_norm ?_
    refine hc_hasSum.summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
    rw [norm_mul, Complex.norm_real, norm_pow, Real.norm_of_nonneg (hc_pos k).le]
    exact mul_le_of_le_one_right (hc_pos k).le (pow_le_one₀ (norm_nonneg _) hz)
  have hmul : (1 - z) * ∑' i, (p i : ℂ) * z ^ i =
      (p 0 : ℂ) - ∑' k, (c k : ℂ) * z ^ (k + 1) := by
    have ht1 : Tendsto (fun N => (1 - z) * ∑ i ∈ Finset.range (N + 1), (p i : ℂ) * z ^ i) atTop
        (𝓝 ((1 - z) * ∑' i, (p i : ℂ) * z ^ i)) :=
      (tendsto_const_nhds.mul hpsumm.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
    have ht2 : Tendsto (fun N => (p 0 : ℂ) - ∑ k ∈ Finset.range N, (c k : ℂ) * z ^ (k + 1) -
        (p N : ℂ) * z ^ (N + 1)) atTop
        (𝓝 ((p 0 : ℂ) - ∑' k, (c k : ℂ) * z ^ (k + 1))) := by
      have hpz : Tendsto (fun N => (p N : ℂ) * z ^ (N + 1)) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) htend
        rw [norm_mul, Complex.norm_real, norm_pow, Real.norm_of_nonneg (hp0 N)]
        exact mul_le_of_le_one_right (hp0 N) (pow_le_one₀ (norm_nonneg _) hz)
      simpa using (tendsto_const_nhds.sub hcsumm.hasSum.tendsto_sum_nat).sub hpz
    have heq : ∀ N, (1 - z) * ∑ i ∈ Finset.range (N + 1), (p i : ℂ) * z ^ i =
        (p 0 : ℂ) - ∑ k ∈ Finset.range N, (c k : ℂ) * z ^ (k + 1) - (p N : ℂ) * z ^ (N + 1) := by
      intro N
      induction N with
      | zero => simp; ring
      | succ N ih =>
        rw [Finset.sum_range_succ (n := N + 1), mul_add, ih, Finset.sum_range_succ]
        simp only [c, Complex.ofReal_sub, pow_succ]
        ring
    simp_rw [heq] at ht1
    exact tendsto_nhds_unique ht1 ht2
  intro hzero
  rw [hzero, mul_zero, eq_comm, sub_eq_zero] at hmul
  have hnorm : ‖∑' k, (c k : ℂ) * z ^ (k + 1)‖ = p 0 := by
    rw [← hmul, Complex.norm_real, Real.norm_of_nonneg (hp0 0)]
  rcases lt_or_eq_of_le hz with hzlt | hzeq
  · have hstrict : ‖∑' k, (c k : ℂ) * z ^ (k + 1)‖ < p 0 := by
      calc ‖∑' k, (c k : ℂ) * z ^ (k + 1)‖
          ≤ ∑' k, ‖(c k : ℂ) * z ^ (k + 1)‖ := norm_tsum_le_tsum_norm hcsumm.norm
        _ < ∑' k, c k := by
            refine hcsumm.norm.tsum_lt_tsum (i := 0) (fun k => ?_) ?_ hc_hasSum.summable
            · rw [norm_mul, Complex.norm_real, norm_pow, Real.norm_of_nonneg (hc_pos k).le]
              exact mul_le_of_le_one_right (hc_pos k).le (pow_le_one₀ (norm_nonneg _) hz)
            · rw [norm_mul, Complex.norm_real, norm_pow, pow_one, Real.norm_of_nonneg (hc_pos 0).le]
              exact mul_lt_of_lt_one_right (hc_pos 0) hzlt
        _ = p 0 := hc_hasSum.tsum_eq
    linarith
  · have hp0pos : 0 < p 0 := (hc_pos 0).trans_le (sub_le_self _ (hp0 1))
    set S := ∑' k, (c k : ℂ) * z ^ (k + 1)
    have hS0 : S ≠ 0 := by
      intro h; rw [h, norm_zero] at hnorm; linarith
    let w : ℂ := (p 0 : ℂ) / S
    have hw_norm : ‖w‖ = 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hp0 0), hnorm, div_self hp0pos.ne']
    have hwS : w * S = (p 0 : ℂ) := div_mul_cancel₀ (p 0 : ℂ) hS0
    have hre : ∑' k, c k * (1 - (w * z ^ (k + 1)).re) = 0 := by
      have hws_sum : HasSum (fun k => (c k : ℂ) * (w * z ^ (k + 1))) (p 0 : ℂ) := by
        rw [← hwS]
        exact (hcsumm.hasSum.mul_left w).congr_fun (fun k => by ring)
      have hre_sum : HasSum (fun k => c k * (w * z ^ (k + 1)).re) (p 0) := by
        have hm : HasSum (fun k => c k * (w * z ^ (k + 1)).re) (Complex.reAddGroupHom (p 0 : ℂ)) :=
          (hws_sum.map Complex.reAddGroupHom Complex.continuous_re).congr_fun
            (fun k => (Complex.re_ofReal_mul _ _).symm)
        rwa [Complex.coe_reAddGroupHom, Complex.ofReal_re] at hm
      have hsub : HasSum (fun k => c k * (1 - (w * z ^ (k + 1)).re)) (p 0 - p 0) :=
        (hc_hasSum.sub hre_sum).congr_fun (fun k => by ring)
      simpa only [sub_self] using hsub.tsum_eq
    have hterm_nn : ∀ k, 0 ≤ c k * (1 - (w * z ^ (k + 1)).re) := by
      intro k
      refine mul_nonneg (hc_pos k).le (sub_nonneg.mpr ?_)
      calc (w * z ^ (k + 1)).re ≤ ‖w * z ^ (k + 1)‖ := Complex.re_le_norm _
        _ = 1 := by rw [norm_mul, norm_pow, hw_norm, hzeq]; norm_num
    have hterm_summ : Summable fun k => c k * (1 - (w * z ^ (k + 1)).re) := by
      refine Summable.of_nonneg_of_le hterm_nn (fun k => ?_) (hc_hasSum.summable.mul_left 2)
      have h1 : -1 ≤ (w * z ^ (k + 1)).re := by
        have habs : |(w * z ^ (k + 1)).re| ≤ ‖w * z ^ (k + 1)‖ := Complex.abs_re_le_norm _
        rw [norm_mul, norm_pow, hw_norm, hzeq, one_pow, mul_one] at habs
        linarith [neg_abs_le (w * z ^ (k + 1)).re]
      rw [mul_comm (2 : ℝ) (c k)]
      exact mul_le_mul_of_nonneg_left (by linarith) (hc_pos k).le
    have hall0 : ∀ k, c k * (1 - (w * z ^ (k + 1)).re) = 0 :=
      fun k => le_antisymm (hre ▸ hterm_summ.le_tsum k (fun j _ => hterm_nn j)) (hterm_nn k)
    have hre1 : ∀ k, (w * z ^ (k + 1)).re = 1 := by
      intro k
      have hk := (mul_eq_zero.mp (hall0 k)).resolve_left (hc_pos k).ne'
      linarith
    have h1eq : ∀ k, w * z ^ (k + 1) = 1 := by
      intro k
      have hn : ‖w * z ^ (k + 1)‖ = 1 := by rw [norm_mul, norm_pow, hw_norm, hzeq]; norm_num
      have him : (w * z ^ (k + 1)).im = 0 := by
        have hsq : (w * z ^ (k + 1)).re ^ 2 + (w * z ^ (k + 1)).im ^ 2 = 1 := by
          have h := congrArg (· ^ 2) hn
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h
          simpa [sq] using h
        rw [hre1 k, one_pow] at hsq
        nlinarith [sq_nonneg (w * z ^ (k + 1)).im]
      exact Complex.ext (hre1 k) him
    have hk0 := h1eq 0
    have hk1 := h1eq 1
    rw [pow_one] at hk0
    rw [pow_succ, pow_one, ← mul_assoc, hk0, one_mul] at hk1
    exact hz1 hk1

/-- Power series uniqueness on `[-1, 1]`. -/
theorem series_eq_zero_imp_coeff_zero (c : ℕ → ℝ)
    (hc : ∀ x : ℝ, |x| ≤ 1 → HasSum (fun n => c n * x ^ n) 0) : ∀ n, c n = 0 := by
  have hs_half : Summable fun k => c k * (1 / 2 : ℝ) ^ k :=
    (hc (1 / 2) (by norm_num)).summable
  have ht_half : Tendsto (fun k => c k * (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
    hs_half.tendsto_atTop_zero
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp ht_half 1 zero_lt_one
  let C : ℝ := 1 + ∑ k ∈ Finset.range K, |c k * (1 / 2 : ℝ) ^ k|
  have hC_pos : 0 < C := by positivity
  have hC : ∀ k, |c k * (1 / 2 : ℝ) ^ k| ≤ C := by
    intro k
    by_cases hk : k < K
    · have hkmem : k ∈ Finset.range K := Finset.mem_range.mpr hk
      have hle : |c k * (1 / 2 : ℝ) ^ k| ≤ ∑ j ∈ Finset.range K, |c j * (1 / 2 : ℝ) ^ j| :=
        Finset.single_le_sum (f := fun j => |c j * (1 / 2 : ℝ) ^ j|) (fun _ _ => abs_nonneg _) hkmem
      linarith
    · have hk' : K ≤ k := not_lt.mp hk
      have h1 : |c k * (1 / 2 : ℝ) ^ k| < 1 := by simpa [Real.dist_eq] using hK k hk'
      have hsum_nn : 0 ≤ ∑ j ∈ Finset.range K, |c j * (1 / 2 : ℝ) ^ j| :=
        Finset.sum_nonneg (fun _ _ => abs_nonneg _)
      linarith
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hle_eps : ∀ ε : ℝ, 0 < ε → |c n| ≤ ε := by
      intro ε hε
      let B : ℝ := C * (2 : ℝ) ^ (n + 2)
      have hB : 0 < B := by positivity
      let x : ℝ := min (1 / 4 : ℝ) (ε / B)
      have hx_pos : 0 < x := lt_min (by norm_num) (div_pos hε hB)
      have hx_le_quarter : x ≤ 1 / 4 := min_le_left _ _
      have hx_le_1 : |x| ≤ 1 := by rw [abs_of_pos hx_pos]; linarith
      have hsx := (hc x hx_le_1).summable
      have hsplit := hsx.sum_add_tsum_nat_add (n + 1)
      have htsum0 : ∑' k, c k * x ^ k = 0 := (hc x hx_le_1).tsum_eq
      rw [htsum0] at hsplit
      have hprefix : ∑ k ∈ Finset.range (n + 1), c k * x ^ k = c n * x ^ n := by
        rw [Finset.sum_range_succ, Finset.sum_eq_zero (fun k hk => by
          rw [ih k (Finset.mem_range.mp hk), zero_mul]), zero_add]
      rw [hprefix] at hsplit
      have htail_summ : Summable fun m => c (m + (n + 1)) * x ^ m := by
        refine Summable.of_norm_bounded (g := fun m => C * (2 : ℝ) ^ (n + 1) * (1 / 2 : ℝ) ^ m)
          ((summable_geometric_two).mul_left (C * (2 : ℝ) ^ (n + 1))) (fun m => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hx_pos]
        have hcm : |c (m + (n + 1))| ≤ C * (2 : ℝ) ^ (m + (n + 1)) := by
          have := hC (m + (n + 1))
          rw [abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), one_div, inv_pow] at this
          rwa [← div_eq_mul_inv, div_le_iff₀ (by positivity)] at this
        have h4 : (2 : ℝ) ^ m * (1 / 4 : ℝ) ^ m = (1 / 2 : ℝ) ^ m := by
          rw [← mul_pow]; norm_num
        calc |c (m + (n + 1))| * x ^ m
            ≤ (C * (2 : ℝ) ^ (m + (n + 1))) * (1 / 4 : ℝ) ^ m := by
              gcongr
          _ = C * (2 : ℝ) ^ (n + 1) * ((2 : ℝ) ^ m * (1 / 4 : ℝ) ^ m) := by
              rw [pow_add]; ring
          _ = C * (2 : ℝ) ^ (n + 1) * (1 / 2 : ℝ) ^ m := by rw [h4]
      have htail_eq : ∑' m, c (m + (n + 1)) * x ^ (m + (n + 1)) =
          x ^ (n + 1) * ∑' m, c (m + (n + 1)) * x ^ m := by
        rw [← htail_summ.tsum_mul_left (x ^ (n + 1))]
        congr 1; ext m; rw [pow_add]; ring
      rw [htail_eq] at hsplit
      have htail_bd : |∑' m, c (m + (n + 1)) * x ^ m| ≤ B := by
        have h1 : ‖∑' m, c (m + (n + 1)) * x ^ m‖ ≤ ∑' m, ‖c (m + (n + 1)) * x ^ m‖ :=
          norm_tsum_le_tsum_norm htail_summ.norm
        have h2 : ∑' m, ‖c (m + (n + 1)) * x ^ m‖ ≤
            ∑' m, C * (2 : ℝ) ^ (n + 1) * (1 / 2 : ℝ) ^ m := by
          refine htail_summ.norm.tsum_le_tsum (fun m => ?_)
            ((summable_geometric_two).mul_left _)
          rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hx_pos]
          have hcm : |c (m + (n + 1))| ≤ C * (2 : ℝ) ^ (m + (n + 1)) := by
            have := hC (m + (n + 1))
            rw [abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), one_div, inv_pow] at this
            rwa [← div_eq_mul_inv, div_le_iff₀ (by positivity)] at this
          have h4 : (2 : ℝ) ^ m * (1 / 4 : ℝ) ^ m = (1 / 2 : ℝ) ^ m := by
            rw [← mul_pow]; norm_num
          calc |c (m + (n + 1))| * x ^ m ≤ (C * (2 : ℝ) ^ (m + (n + 1))) * (1 / 4 : ℝ) ^ m := by gcongr
            _ = C * (2 : ℝ) ^ (n + 1) * ((2 : ℝ) ^ m * (1 / 4 : ℝ) ^ m) := by rw [pow_add]; ring
            _ = C * (2 : ℝ) ^ (n + 1) * (1 / 2 : ℝ) ^ m := by rw [h4]
        have h3 : ∑' m, C * (2 : ℝ) ^ (n + 1) * (1 / 2 : ℝ) ^ m = B := by
          rw [tsum_mul_left, tsum_geometric_two]
          simp only [B, pow_succ]; ring
        rw [Real.norm_eq_abs] at h1
        linarith
      have hcn_eq : c n = -(x * ∑' m, c (m + (n + 1)) * x ^ m) := by
        have hxn : x ^ n ≠ 0 := pow_ne_zero n hx_pos.ne'
        apply mul_right_cancel₀ hxn
        rw [pow_succ'] at hsplit
        linarith
      calc |c n| = |x| * |∑' m, c (m + (n + 1)) * x ^ m| := by rw [hcn_eq, abs_neg, abs_mul]
        _ ≤ x * B := by rw [abs_of_pos hx_pos]; exact mul_le_mul_of_nonneg_left htail_bd hx_pos.le
        _ ≤ (ε / B) * B := mul_le_mul_of_nonneg_right (min_le_right _ _) hB.le
        _ = ε := div_mul_cancel₀ ε hB.ne'
    exact abs_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε => by simpa using hle_eps ε hε)
      (abs_nonneg _))

namespace L1

noncomputable def log1Term (u : L1) (m : ℕ) : L1 :=
  -(((m + 1 : ℂ)⁻¹) • (1 - u) ^ (m + 1))

theorem summable_log1Term {u : L1} (hu : ‖1 - u‖ < 1) : Summable (log1Term u) := by
  refine Summable.of_norm_bounded (g := fun m : ℕ => ‖1 - u‖ ^ m)
    (summable_geometric_of_lt_one (norm_nonneg _) hu) (fun m => ?_)
  have h1 : (1 : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast Nat.succ_pos m
  have hinv : ((m + 1 : ℕ) : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
  have hnc : ‖(m + 1 : ℂ)⁻¹‖ = ((m + 1 : ℕ) : ℝ)⁻¹ := by
    rw [norm_inv, show (m + 1 : ℂ) = ((m + 1 : ℕ) : ℂ) by push_cast; rfl, Complex.norm_natCast]
  have hp : ‖(1 - u) ^ (m + 1)‖ ≤ ‖1 - u‖ ^ (m + 1) := norm_pow_le' _ (Nat.succ_pos m)
  have hpow : ‖1 - u‖ ^ (m + 1) ≤ ‖1 - u‖ ^ m := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) hu.le
  calc ‖log1Term u m‖
      = ‖((m + 1 : ℂ)⁻¹) • (1 - u) ^ (m + 1)‖ := by rw [log1Term, norm_neg]
    _ ≤ ‖(m + 1 : ℂ)⁻¹‖ * ‖(1 - u) ^ (m + 1)‖ := norm_smul_le _ _
    _ = ((m + 1 : ℕ) : ℝ)⁻¹ * ‖(1 - u) ^ (m + 1)‖ := by rw [hnc]
    _ ≤ 1 * ‖(1 - u) ^ (m + 1)‖ := mul_le_mul_of_nonneg_right hinv (norm_nonneg _)
    _ = ‖(1 - u) ^ (m + 1)‖ := one_mul _
    _ ≤ ‖1 - u‖ ^ (m + 1) := hp
    _ ≤ ‖1 - u‖ ^ m := hpow

noncomputable def log1 (u : L1) : L1 := ∑' m : ℕ, log1Term u m

theorem conj_continuous : Continuous conj :=
  AddMonoidHomClass.continuous_of_bound
    ({ toFun := conj
       map_zero' := by apply L1.ext; intro n; simp [conj]
       map_add' := fun a b => by apply L1.ext; intro n; simp [conj] } : L1 →+ L1) 1 (fun a => by
      change ‖conj a‖ ≤ 1 * ‖a‖
      rw [one_mul, norm_def, norm_def]
      simp only [coeff_conj, Complex.star_def, Complex.norm_conj]
      exact le_rfl)

theorem conj_sub (a b : L1) : conj (a - b) = conj a - conj b := by
  apply L1.ext; intro n; simp [conj]

theorem conj_log1 {u : L1} (hcu : conj u = u) (hu : ‖1 - u‖ < 1) : conj (log1 u) = log1 u := by
  have hs := summable_log1Term hu
  have hmap : conj (log1 u) = ∑' m, conj (log1Term u m) := by
    let f : L1 →+ L1 :=
      { toFun := conj
        map_zero' := by apply L1.ext; intro n; simp [conj]
        map_add' := fun a b => by apply L1.ext; intro n; simp [conj] }
    exact (hs.hasSum.map f conj_continuous).tsum_eq.symm
  rw [hmap]
  congr 1; ext m
  have hpow : conj ((1 - u) ^ (m + 1)) = (1 - u) ^ (m + 1) := by
    have h1u : conj (1 - u) = 1 - u := by rw [conj_sub, conj_one, hcu]
    induction m + 1 with
    | zero => exact conj_one
    | succ k ih => rw [pow_succ, conj_mul, ih, h1u]
  apply L1.ext; intro n
  simp only [coeff_conj, log1Term, coeff_neg, coeff_smul, Complex.star_def, map_neg, map_mul,
    map_inv₀, map_add, map_natCast, map_one]
  have hcoeff : (starRingEnd ℂ) (((1 - u) ^ (m + 1)).coeff n) = ((1 - u) ^ (m + 1)).coeff n := by
    have := congrArg (fun a : L1 => a.coeff n) hpow
    simpa [coeff_conj, Complex.star_def] using this
  rw [hcoeff]

theorem eval_real_of_conj_eq {a : L1} (ha : conj a = a) {x : ℝ} (hx : |x| ≤ 1) :
    (eval a x).im = 0 := by
  have hreal : ∀ n, (a.coeff n).im = 0 := by
    intro n
    have := congrArg (fun b : L1 => b.coeff n) ha
    simp only [coeff_conj, Complex.star_def, Complex.conj_eq_iff_im] at this
    exact this
  have hs : Summable fun n => (a.coeff n).re * x ^ n := by
    refine Summable.of_norm_bounded (g := fun n => ‖a.coeff n‖) a.summable_norm (fun n => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    exact le_trans (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hx))
      (Complex.abs_re_le_norm _)
  have hcs : HasSum (fun n => (((a.coeff n).re * x ^ n : ℝ) : ℂ))
      ((∑' n, (a.coeff n).re * x ^ n : ℝ) : ℂ) :=
    hs.hasSum.map Complex.ofRealHom Complex.continuous_ofReal
  have heq : (fun n => (((a.coeff n).re * x ^ n : ℝ) : ℂ)) = fun n => a.coeff n * (x : ℂ) ^ n := by
    ext n
    have hre : ((a.coeff n).re : ℂ) = a.coeff n := Complex.ext rfl (by simp [hreal n])
    push_cast
    rw [hre]
  rw [heq] at hcs
  have heval : eval a x = ((∑' n, (a.coeff n).re * x ^ n : ℝ) : ℂ) := hcs.tsum_eq
  rw [heval, Complex.ofReal_im]

theorem eval_log1_real {u : L1} (hcu : conj u = u) (hu : ‖1 - u‖ < 1) {x : ℝ} (hx : |x| ≤ 1) :
    (eval (log1 u) x).re = Real.log ((eval u x).re) := by
  have hx' : ‖(x : ℂ)‖ ≤ 1 := by simpa [Complex.norm_real] using hx
  let ev : L1 →+ ℂ :=
    { toFun := fun a => eval a x
      map_zero' := by simp [eval]
      map_add' := fun a b => eval_add a b hx' }
  have hev_cont : Continuous ev :=
    AddMonoidHomClass.continuous_of_bound ev 1 (fun a => by
      change ‖eval a x‖ ≤ 1 * ‖a‖; rw [one_mul]; exact norm_eval_le a hx')
  have hev_sum : HasSum (fun m => eval (log1Term u m) x) (eval (log1 u) x) :=
    (summable_log1Term hu).hasSum.map ev hev_cont
  have hev_re : HasSum (fun m => (eval (log1Term u m) x).re) (eval (log1 u) x).re :=
    hev_sum.map Complex.reAddGroupHom Complex.continuous_re
  let w : ℝ := (eval (1 - u) x).re
  have hw_lt : |w| < 1 := by
    have h1 : |w| ≤ ‖eval (1 - u) x‖ := Complex.abs_re_le_norm _
    exact lt_of_le_of_lt (h1.trans (norm_eval_le (1 - u) hx')) hu
  have h1u_im : (eval (1 - u) x).im = 0 := by
    apply eval_real_of_conj_eq _ hx
    rw [conj_sub, conj_one, hcu]
  have h1u_eq : eval (1 - u) x = (w : ℂ) := Complex.ext rfl h1u_im
  have hterm : ∀ m, (eval (log1Term u m) x).re = -(w ^ (m + 1) / (m + 1 : ℝ)) := by
    intro m
    have heval_pow : ∀ k, eval ((1 - u) ^ k) x = (eval (1 - u) x) ^ k := by
      intro k
      induction k with
      | zero => rw [pow_zero, pow_zero, eval_one]
      | succ k ih => rw [pow_succ, eval_mul _ _ hx', ih, pow_succ]
    have hneg : eval (log1Term u m) x = -(((m + 1 : ℂ)⁻¹) * (eval (1 - u) x) ^ (m + 1)) := by
      simp only [log1Term]
      have hmn : eval (-(((m + 1 : ℂ)⁻¹) • (1 - u) ^ (m + 1))) x =
          -(eval (((m + 1 : ℂ)⁻¹) • (1 - u) ^ (m + 1)) x) :=
        ev.map_neg (((m + 1 : ℂ)⁻¹) • (1 - u) ^ (m + 1))
      rw [hmn, eval_smul _ _ hx', heval_pow]
    rw [hneg, h1u_eq]
    have hcast : -(((m + 1 : ℂ)⁻¹) * (w : ℂ) ^ (m + 1)) =
        ((-(w ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) : ℝ) : ℂ) := by
      push_cast; rw [div_eq_mul_inv, mul_comm]
    rw [hcast, Complex.ofReal_re]
    push_cast; rfl
  simp_rw [hterm] at hev_re
  have hlog := (Real.hasSum_pow_div_log_of_abs_lt_one hw_lt).neg
  simp only [neg_neg] at hlog
  have heq_w : 1 - w = (eval u x).re := by
    have hsub : eval (1 - u) x = 1 - eval u x := by
      have h1 : eval (1 - u) x = eval 1 x - eval u x := ev.map_sub 1 u
      rwa [eval_one] at h1
    rw [h1u_eq] at hsub
    have hre := congrArg Complex.re hsub
    simp only [Complex.ofReal_re, Complex.sub_re, Complex.one_re] at hre
    linarith
  rw [← heq_w]
  exact hev_re.unique hlog

end L1

end OMA.P160605

open OMA.P160605 in
theorem OMA.solution : type_of% @OMA.S_mo_160605.main := by
  intro p q hp01 hpsum hpanti hqlog
  have hp0 : ∀ i, 0 ≤ p i := fun i => (hp01 i).1
  have hpsumm : Summable p := hpsum.summable
  have hP_eval_pos : ∀ y : ℝ, |y| ≤ 1 → 0 < ∑' i, p i * y ^ i := by
    intro y hy
    have hsy : Summable fun i => p i * y ^ i := by
      refine Summable.of_norm_bounded (g := p) hpsumm (fun i => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (hp0 i)]
      exact mul_le_of_le_one_right (hp0 i) (pow_le_one₀ (abs_nonneg _) hy)
    have hne : (∑' i, (p i : ℂ) * (y : ℂ) ^ i) ≠ 0 :=
      enestrom_kakeya p hp0 hpsum hpanti (y : ℂ) (by simpa [Complex.norm_real] using hy)
    have hcsum : HasSum (fun i => ((p i * y ^ i : ℝ) : ℂ)) ((∑' i, p i * y ^ i : ℝ) : ℂ) :=
      hsy.hasSum.map Complex.ofRealHom Complex.continuous_ofReal
    have hne_r : ∑' i, p i * y ^ i ≠ 0 := by
      intro hz
      apply hne
      have : (fun i => (p i : ℂ) * (y : ℂ) ^ i) = fun i => ((p i * y ^ i : ℝ) : ℂ) := by
        ext i; push_cast; rfl
      rw [this, hcsum.tsum_eq, hz, Complex.ofReal_zero]
    -- Also show ≥ 0 by comparing y ≥ 0 and y < 0 (or connectedness of [-1, 1] since at y = 0 it is p 0 > 0!)
    have hcont : ContinuousOn (fun t : ℝ => ∑' i, p i * t ^ i) (Set.Icc (-1) 1) := by
      refine continuousOn_tsum (u := p) (fun i => (continuous_const.mul (continuous_pow i)).continuousOn)
        hpsumm (fun i t ht => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (hp0 i)]
      exact mul_le_of_le_one_right (hp0 i) (pow_le_one₀ (abs_nonneg _) (abs_le.mpr ht))
    -- Or even simpler: if < 0 at y, by IVT on [min y 0, max y 0] there is a zero!
    by_contra! hle
    have hlt : ∑' i, p i * y ^ i < 0 := lt_of_le_of_ne hle hne_r
    have hp0_pos : 0 < ∑' i, p i * (0 : ℝ) ^ i := by
      have : ∑' i, p i * (0 : ℝ) ^ i = p 0 := by
        rw [tsum_eq_single 0]
        · simp
        · intro i hi; simp [hi]
      rw [this]
      exact lt_of_le_of_lt (hp0 1) (hpanti Nat.zero_lt_one)
    have hyIcc : y ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp hy
    rcases le_total y 0 with hy0 | hy0
    · have hsub : Set.Icc y 0 ⊆ Set.Icc (-1 : ℝ) 1 := Set.Icc_subset_Icc hyIcc.1 (by norm_num)
      obtain ⟨z, hzI, hfz⟩ := intermediate_value_Icc hy0 (hcont.mono hsub) ⟨hlt.le, hp0_pos.le⟩
      have hzne : ∑' i, (p i : ℂ) * (z : ℂ) ^ i ≠ 0 :=
        enestrom_kakeya p hp0 hpsum hpanti (z : ℂ)
          (by simpa [Complex.norm_real] using abs_le.mpr (hsub hzI))
      have hsz : Summable fun i => p i * z ^ i := by
        refine Summable.of_norm_bounded (g := p) hpsumm (fun i => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (hp0 i)]
        exact mul_le_of_le_one_right (hp0 i) (pow_le_one₀ (abs_nonneg _) (abs_le.mpr (hsub hzI)))
      have hcsz : HasSum (fun i => ((p i * z ^ i : ℝ) : ℂ)) ((∑' i, p i * z ^ i : ℝ) : ℂ) :=
        hsz.hasSum.map Complex.ofRealHom Complex.continuous_ofReal
      apply hzne
      have : (fun i => (p i : ℂ) * (z : ℂ) ^ i) = fun i => ((p i * z ^ i : ℝ) : ℂ) := by
        ext i; push_cast; rfl
      dsimp only at hfz
      rw [this, hcsz.tsum_eq, hfz, Complex.ofReal_zero]
    · have hnonneg : 0 ≤ ∑' i, p i * y ^ i :=
        tsum_nonneg (fun i => mul_nonneg (hp0 i) (pow_nonneg hy0 i))
      linarith
  -- Construct Pr : [0, 1] → L1
  let Pr : ℝ → L1 := fun r =>
    if hr : r ∈ Set.Icc (0 : ℝ) 1 then
      L1.ofSeq (fun n => ((p n * r ^ n : ℝ) : ℂ)) (by
        refine hpsumm.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
        rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (hp0 n) (pow_nonneg hr.1 n))]
        exact mul_le_of_le_one_right (hp0 n) (pow_le_one₀ hr.1 hr.2))
    else 1
  have hPr_conj : ∀ r, L1.conj (Pr r) = Pr r := by
    intro r
    by_cases hr : r ∈ Set.Icc (0 : ℝ) 1
    · simp only [Pr, dif_pos hr]
      apply L1.ext; intro n
      simp [L1.conj, Complex.conj_ofReal]
    · simp only [Pr, dif_neg hr]
      exact L1.conj_one
  have hPr_unit : ∀ r ∈ Set.Icc (0 : ℝ) 1, IsUnit (Pr r) := by
    intro r hr
    apply L1.isUnit_of_eval_ne_zero
    intro z hz
    have hcoeff : ∀ n, (Pr r).coeff n * z ^ n = (p n : ℂ) * ((r : ℂ) * z) ^ n := by
      intro n
      simp only [Pr, hr, ↓reduceDIte, L1.coeff_ofSeq]
      push_cast; rw [mul_pow]; ring
    simp_rw [L1.eval, hcoeff]
    refine enestrom_kakeya p hp0 hpsum hpanti ((r : ℂ) * z) ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1]
    exact mul_le_one₀ hr.2 (norm_nonneg z) hz
  have hPr_cont : ContinuousOn Pr (Set.Icc (0 : ℝ) 1) := by
    intro r₀ hr₀
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have ht_tail : Tendsto (fun N => ∑' n : ℕ, if n < N then 0 else p n) atTop (𝓝 0) := by
      have hsplit : ∀ N, (∑' n : ℕ, if n < N then (0 : ℝ) else p n) =
          ∑' n, p n - ∑ n ∈ Finset.range N, p n := by
        intro N
        have hs := hpsumm.sum_add_tsum_compl (s := Finset.range N)
        have heq : (∑' n : ℕ, if n < N then (0 : ℝ) else p n) =
            ∑' n : ↑(Finset.range N : Set ℕ)ᶜ, p n := by
          rw [tsum_subtype (Finset.range N : Set ℕ)ᶜ p]
          congr 1; ext n
          by_cases hn : n ∈ Finset.range N
          · simp [Finset.mem_range.mp hn, Set.indicator_of_notMem]
          · simp only [Finset.mem_range.not.mp hn, ↓reduceIte]
            rw [Set.indicator_of_mem]
            simpa [Finset.mem_range] using hn
        linarith
      simp_rw [hsplit]
      have hts : Tendsto (fun N => ∑' n, p n - ∑ n ∈ Finset.range N, p n) atTop
          (𝓝 (∑' n, p n - ∑' n, p n)) :=
        tendsto_const_nhds.sub hpsumm.hasSum.tendsto_sum_nat
      rwa [sub_self] at hts
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht_tail (ε / 4) (by positivity)
    specialize hN N le_rfl
    have hfin_cont : Continuous (fun r : ℝ => ∑ n ∈ Finset.range N, p n * |r ^ n - r₀ ^ n|) := by
      fun_prop
    have hfin0 : (∑ n ∈ Finset.range N, p n * |r₀ ^ n - r₀ ^ n|) = 0 := by simp
    have hnhds := Metric.continuousAt_iff.mp (hfin_cont.continuousAt (x := r₀)) (ε / 2) (by positivity)
    rw [hfin0] at hnhds
    obtain ⟨δ, hδ, hδ_lt⟩ := hnhds
    refine ⟨δ, hδ, fun r hr hdist => ?_⟩
    rw [dist_eq_norm, L1.norm_def]
    have hterm : ∀ n, ‖(Pr r - Pr r₀).coeff n‖ ≤
        (if n < N then p n * |r ^ n - r₀ ^ n| else 0) + (if n < N then 0 else p n) := by
      intro n
      simp only [L1.coeff_sub, Pr, hr, hr₀, ↓reduceDIte, L1.coeff_ofSeq]
      have : ((p n * r ^ n : ℝ) : ℂ) - ((p n * r₀ ^ n : ℝ) : ℂ) =
          ((p n * (r ^ n - r₀ ^ n) : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp0 n)]
      by_cases hn : n < N
      · simp [hn]
      · simp only [hn, ↓reduceIte, zero_add]
        refine mul_le_of_le_one_right (hp0 n) ?_
        have h1 : 0 ≤ r ^ n ∧ r ^ n ≤ 1 := ⟨pow_nonneg hr.1 n, pow_le_one₀ hr.1 hr.2⟩
        have h2 : 0 ≤ r₀ ^ n ∧ r₀ ^ n ≤ 1 := ⟨pow_nonneg hr₀.1 n, pow_le_one₀ hr₀.1 hr₀.2⟩
        rw [abs_le]; constructor <;> linarith
    have hs1 : Summable fun n => if n < N then p n * |r ^ n - r₀ ^ n| else 0 :=
      summable_of_ne_finset_zero (s := Finset.range N) (fun n hn => by simp [Finset.mem_range.not.mp hn])
    have hs2 : Summable fun n => if n < N then (0 : ℝ) else p n :=
      hpsumm.of_nonneg_of_le (fun n => by split_ifs <;> simp [hp0 n]) (fun n => by split_ifs <;> simp [hp0 n])
    calc ∑' n, ‖(Pr r - Pr r₀).coeff n‖
        ≤ ∑' n, ((if n < N then p n * |r ^ n - r₀ ^ n| else 0) + (if n < N then 0 else p n)) :=
          (Pr r - Pr r₀).summable_norm.tsum_le_tsum hterm (hs1.add hs2)
      _ = (∑' n, if n < N then p n * |r ^ n - r₀ ^ n| else 0) +
            (∑' n, if n < N then 0 else p n) := hs1.tsum_add hs2
      _ = (∑ n ∈ Finset.range N, p n * |r ^ n - r₀ ^ n|) + (∑' n, if n < N then 0 else p n) := by
          congr 1
          rw [tsum_eq_sum (s := Finset.range N) (fun n hn => by simp [Finset.mem_range.not.mp hn])]
          refine Finset.sum_congr rfl (fun n hn => by simp [Finset.mem_range.mp hn])
      _ < ε / 2 + ε / 4 := by
          have hA : ∑ n ∈ Finset.range N, p n * |r ^ n - r₀ ^ n| < ε / 2 := by
            have := hδ_lt hdist
            rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ =>
              mul_nonneg (hp0 _) (abs_nonneg _))] at this
            exact this
          have hB : ∑' n, (if n < N then (0 : ℝ) else p n) < ε / 4 := by
            have := hN
            rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ => by split_ifs <;> simp [hp0 _])] at this
            exact this
          linarith
      _ < ε := by linarith
  -- Continuity of r ↦ ‖Ring.inverse (Pr r)‖ on [0, 1]
  have hinv_cont : ContinuousOn (fun r => ‖Ring.inverse (Pr r)‖) (Set.Icc (0 : ℝ) 1) := by
    intro r hr
    have hu : IsUnit (Pr r) := hPr_unit r hr
    have hc : ContinuousAt Ring.inverse (Pr r) :=
      hu.unit_spec ▸ NormedRing.inverse_continuousAt hu.unit
    exact (continuous_norm.continuousAt.comp hc).comp_continuousWithinAt (hPr_cont r hr)
  obtain ⟨rMax, _, hrMax⟩ := isCompact_Icc.exists_isMaxOn (⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 1 |>.Nonempty) hinv_cont
  let M : ℝ := max 1 (‖Ring.inverse (Pr rMax)‖ + 1)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hM_bd : ∀ r ∈ Set.Icc (0 : ℝ) 1, ‖Ring.inverse (Pr r)‖ < M := by
    intro r hr
    calc ‖Ring.inverse (Pr r)‖ ≤ ‖Ring.inverse (Pr rMax)‖ := hrMax hr
      _ < ‖Ring.inverse (Pr rMax)‖ + 1 := lt_add_one _
      _ ≤ M := le_max_right _ _
  have hunif : UniformContinuousOn Pr (Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hPr_cont
  rw [Metric.uniformContinuousOn_iff] at hunif
  obtain ⟨δ, hδ, hδ_prop⟩ := hunif (1 / M) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  have hN1 : 0 < N + 1 := Nat.succ_pos N
  let step : ℕ → L1 := fun k => Pr (((k + 1 : ℕ) : ℝ) / (N + 1 : ℕ)) *
    Ring.inverse (Pr ((k : ℝ) / (N + 1 : ℕ)))
  have hstep_conj : ∀ k ∈ Finset.range (N + 1), L1.conj (step k) = step k := by
    intro k hk
    have hk_le : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hr0 : (k : ℝ) / (N + 1 : ℕ) ∈ Set.Icc (0 : ℝ) 1 := by
      constructor
      · positivity
      · rw [div_le_one (by positivity)]; exact_mod_cast hk_le.trans (Nat.le_succ N)
    have hu0 := hPr_unit _ hr0
    have hinv_eq : Ring.inverse (Pr ((k : ℝ) / (N + 1 : ℕ))) = ↑hu0.unit⁻¹ := by
      nth_rw 1 [← hu0.unit_spec]
      exact Ring.inverse_unit _
    dsimp only [step]
    rw [L1.conj_mul, hPr_conj, hinv_eq, L1.conj_inv_of_conj_eq (hPr_conj _) hu0]
  have hstep_lt : ∀ k ∈ Finset.range (N + 1), ‖1 - step k‖ < 1 := by
    intro k hk
    have hk_le : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    let r0 : ℝ := (k : ℝ) / (N + 1 : ℕ)
    let r1 : ℝ := ((k + 1 : ℕ) : ℝ) / (N + 1 : ℕ)
    have hr0 : r0 ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, by rw [div_le_one (by positivity)]; exact_mod_cast hk_le.trans (Nat.le_succ N)⟩
    have hr1 : r1 ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, by rw [div_le_one (by positivity)]; exact_mod_cast Nat.succ_le_succ hk_le⟩
    have hu0 := hPr_unit r0 hr0
    have hinv_eq : Pr r0 * Ring.inverse (Pr r0) = 1 := by
      have h1 : Ring.inverse (Pr r0) = ↑hu0.unit⁻¹ := by
        nth_rw 1 [← hu0.unit_spec]
        exact Ring.inverse_unit _
      rw [h1]
      nth_rw 1 [← hu0.unit_spec]
      exact Units.mul_inv _
    have hdiff : 1 - step k = (Pr r0 - Pr r1) * Ring.inverse (Pr r0) := by
      simp only [step, r0, r1, sub_mul, hinv_eq]
    have hdist : dist r0 r1 < δ := by
      rw [Real.dist_eq]
      have : r0 - r1 = -(1 / (N + 1 : ℝ)) := by simp [r0, r1]; ring
      rw [this, abs_neg, abs_of_pos (by positivity)]
      exact hN
    have hPr_diff : ‖Pr r0 - Pr r1‖ < 1 / M := by
      simpa [dist_eq_norm] using hδ_prop r0 hr0 r1 hr1 hdist
    have hinv_bd : ‖Ring.inverse (Pr r0)‖ < M := hM_bd r0 hr0
    rw [hdiff]
    calc ‖(Pr r0 - Pr r1) * Ring.inverse (Pr r0)‖
        ≤ ‖Pr r0 - Pr r1‖ * ‖Ring.inverse (Pr r0)‖ := norm_mul_le _ _
      _ < (1 / M) * M := mul_lt_mul'' hPr_diff hinv_bd (norm_nonneg _) (norm_nonneg _)
      _ = 1 := one_div_mul_cancel hM_pos.ne'
  let Q : L1 := (Real.log (p 0) : ℂ) • (1 : L1) + ∑ k ∈ Finset.range (N + 1), L1.log1 (step k)
  let q' : ℕ → ℝ := fun n => (Q.coeff n).re
  have hQ_summ : Summable fun n => |q' n| := by
    refine Q.summable_norm.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => ?_)
    exact Complex.abs_re_le_norm _
  have hQ_eval : ∀ x : ℝ, |x| ≤ 1 → HasSum (fun n => q' n * x ^ n) (Real.log (∑' i, p i * x ^ i)) := by
    intro x hx
    have hx' : ‖(x : ℂ)‖ ≤ 1 := by simpa [Complex.norm_real] using hx
    have hQ_conj : L1.conj Q = Q := by
      have hc1 : L1.conj ((Real.log (p 0) : ℂ) • (1 : L1)) = (Real.log (p 0) : ℂ) • (1 : L1) := by
        apply L1.ext; intro n
        simp only [L1.coeff_conj, L1.coeff_smul, L1.coeff_one, Complex.star_def]
        split_ifs <;> simp [Complex.conj_ofReal]
      have hc2 : L1.conj (∑ k ∈ Finset.range (N + 1), L1.log1 (step k)) =
          ∑ k ∈ Finset.range (N + 1), L1.log1 (step k) := by
        have hmap : L1.conj (∑ k ∈ Finset.range (N + 1), L1.log1 (step k)) =
            ∑ k ∈ Finset.range (N + 1), L1.conj (L1.log1 (step k)) := by
          let f : L1 →+ L1 :=
            { toFun := L1.conj
              map_zero' := L1.conj_zero
              map_add' := L1.conj_add }
          exact map_sum f _ _
        rw [hmap]
        refine Finset.sum_congr rfl (fun k hk => L1.conj_log1 (hstep_conj k hk) (hstep_lt k hk))
      have hadd : L1.conj ((Real.log (p 0) : ℂ) • (1 : L1) +
          ∑ k ∈ Finset.range (N + 1), L1.log1 (step k)) =
          L1.conj ((Real.log (p 0) : ℂ) • (1 : L1)) +
            L1.conj (∑ k ∈ Finset.range (N + 1), L1.log1 (step k)) :=
        L1.conj_add _ _
      simpa only [Q] using hadd.trans (by rw [hc1, hc2])
    have hQ_real : ∀ n, ((q' n : ℝ) : ℂ) = Q.coeff n := by
      intro n
      have h1 := congrArg (fun b : L1 => b.coeff n) hQ_conj
      simp only [L1.coeff_conj, Complex.star_def, Complex.conj_eq_iff_im] at h1
      exact Complex.ext rfl h1.symm
    have hs_q' : Summable fun n => q' n * x ^ n := by
      refine Summable.of_norm_bounded (g := fun n => |q' n|) hQ_summ (fun n => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hx)
    have hsum_q' : (L1.eval Q x).re = ∑' n, q' n * x ^ n := by
      have hcs : HasSum (fun n => ((q' n * x ^ n : ℝ) : ℂ)) ((∑' n, q' n * x ^ n : ℝ) : ℂ) :=
        hs_q'.hasSum.map Complex.ofRealHom Complex.continuous_ofReal
      have heq : (fun n => ((q' n * x ^ n : ℝ) : ℂ)) = fun n => Q.coeff n * (x : ℂ) ^ n := by
        ext n; push_cast; rw [hQ_real n]
      rw [heq] at hcs
      rw [L1.eval, hcs.tsum_eq, Complex.ofReal_re]
    let ev : L1 →+ ℂ :=
      { toFun := fun a => L1.eval a x
        map_zero' := by simp [L1.eval]
        map_add' := fun a b => L1.eval_add a b hx' }
    have hev_Q : L1.eval Q x = (Real.log (p 0) : ℂ) +
        ∑ k ∈ Finset.range (N + 1), L1.eval (L1.log1 (step k)) x := by
      have h1 : L1.eval ((Real.log (p 0) : ℂ) • (1 : L1)) x = (Real.log (p 0) : ℂ) := by
        rw [L1.eval_smul _ _ hx', L1.eval_one, mul_one]
      have h2 : L1.eval (∑ k ∈ Finset.range (N + 1), L1.log1 (step k)) x =
          ∑ k ∈ Finset.range (N + 1), L1.eval (L1.log1 (step k)) x :=
        map_sum ev _ _
      rw [show Q = (Real.log (p 0) : ℂ) • (1 : L1) +
          ∑ k ∈ Finset.range (N + 1), L1.log1 (step k) from rfl]
      rw [L1.eval_add _ _ hx', h1, h2]
    have hPr_re_pos : ∀ r ∈ Set.Icc (0 : ℝ) 1, 0 < (L1.eval (Pr r) x).re := by
      intro r hr
      have hsy : Summable fun i => p i * (r * x) ^ i := by
        refine Summable.of_norm_bounded (g := p) hpsumm (fun i => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (hp0 i)]
        have hrx : |r * x| ≤ 1 := by
          rw [abs_mul, abs_of_nonneg hr.1]
          exact mul_le_one₀ hr.2 (abs_nonneg x) hx
        exact mul_le_of_le_one_right (hp0 i) (pow_le_one₀ (abs_nonneg _) hrx)
      have hcs : HasSum (fun i => ((p i * (r * x) ^ i : ℝ) : ℂ))
          ((∑' i, p i * (r * x) ^ i : ℝ) : ℂ) :=
        hsy.hasSum.map Complex.ofRealHom Complex.continuous_ofReal
      have heq : (fun i => (Pr r).coeff i * (x : ℂ) ^ i) =
          fun i => ((p i * (r * x) ^ i : ℝ) : ℂ) := by
        ext i; simp only [Pr, hr, ↓reduceDIte, L1.coeff_ofSeq]; push_cast; rw [mul_pow]; ring
      rw [L1.eval, heq, hcs.tsum_eq, Complex.ofReal_re]
      exact hP_eval_pos (r * x) (by rw [abs_mul, abs_of_nonneg hr.1]; exact mul_le_one₀ hr.2 (abs_nonneg x) hx)
    have hstep_log : ∀ k ∈ Finset.range (N + 1),
        (L1.eval (L1.log1 (step k)) x).re =
          Real.log ((L1.eval (Pr (((k + 1 : ℕ) : ℝ) / (N + 1 : ℕ))) x).re) -
          Real.log ((L1.eval (Pr ((k : ℝ) / (N + 1 : ℕ))) x).re) := by
      intro k hk
      have hk_le : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      let r0 : ℝ := (k : ℝ) / (N + 1 : ℕ)
      let r1 : ℝ := ((k + 1 : ℕ) : ℝ) / (N + 1 : ℕ)
      have hr0 : r0 ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, by rw [div_le_one (by positivity)]; exact_mod_cast hk_le.trans (Nat.le_succ N)⟩
      have hr1 : r1 ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, by rw [div_le_one (by positivity)]; exact_mod_cast Nat.succ_le_succ hk_le⟩
      have hu0 := hPr_unit r0 hr0
      have hinv_eq : Ring.inverse (Pr r0) = ↑hu0.unit⁻¹ := by
        nth_rw 1 [← hu0.unit_spec]
        exact Ring.inverse_unit _
      have hmul_eval : L1.eval (Pr r0) x * L1.eval (Ring.inverse (Pr r0)) x = 1 := by
        rw [← L1.eval_mul _ _ hx', hinv_eq]
        nth_rw 1 [← hu0.unit_spec]
        rw [Units.mul_inv, L1.eval_one]
      have h0im : (L1.eval (Pr r0) x).im = 0 := L1.eval_real_of_conj_eq (hPr_conj r0) hx
      have h1im : (L1.eval (Pr r1) x).im = 0 := L1.eval_real_of_conj_eq (hPr_conj r1) hx
      have hinvim : (L1.eval (Ring.inverse (Pr r0)) x).im = 0 := by
        apply L1.eval_real_of_conj_eq _ hx
        rw [hinv_eq]
        exact L1.conj_inv_of_conj_eq (hPr_conj r0) hu0
      have h0eq : L1.eval (Pr r0) x = ((L1.eval (Pr r0) x).re : ℂ) := Complex.ext rfl h0im
      have h1eq : L1.eval (Pr r1) x = ((L1.eval (Pr r1) x).re : ℂ) := Complex.ext rfl h1im
      have hinveq : L1.eval (Ring.inverse (Pr r0)) x = ((L1.eval (Ring.inverse (Pr r0)) x).re : ℂ) :=
        Complex.ext rfl hinvim
      have hinv_re : (L1.eval (Ring.inverse (Pr r0)) x).re = ((L1.eval (Pr r0) x).re)⁻¹ := by
        have hre := congrArg Complex.re hmul_eval
        rw [h0eq, hinveq] at hre
        simp only [← Complex.ofReal_mul, Complex.ofReal_re, Complex.one_re] at hre
        exact eq_inv_of_mul_eq_one_right hre
      have hstep_re : (L1.eval (step k) x).re =
          (L1.eval (Pr r1) x).re / (L1.eval (Pr r0) x).re := by
        simp only [step]
        rw [L1.eval_mul _ _ hx']
        change (L1.eval (Pr r1) x * L1.eval (Ring.inverse (Pr r0)) x).re = _
        rw [h1eq, hinveq, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_re, hinv_re,
          div_eq_mul_inv]
      rw [L1.eval_log1_real (hstep_conj k hk) (hstep_lt k hk) hx, hstep_re]
      exact Real.log_div (hPr_re_pos r1 hr1).ne' (hPr_re_pos r0 hr0).ne'
    have hev_re : (L1.eval Q x).re = Real.log (p 0) +
        ∑ k ∈ Finset.range (N + 1), (Real.log ((L1.eval (Pr (((k + 1 : ℕ) : ℝ) / (N + 1 : ℕ))) x).re) -
          Real.log ((L1.eval (Pr ((k : ℝ) / (N + 1 : ℕ))) x).re)) := by
      rw [hev_Q, Complex.add_re, Complex.ofReal_re, Complex.re_sum]
      congr 1
      exact Finset.sum_congr rfl hstep_log
    have hteles : ∑ k ∈ Finset.range (N + 1),
        (Real.log ((L1.eval (Pr (((k + 1 : ℕ) : ℝ) / (N + 1 : ℕ))) x).re) -
          Real.log ((L1.eval (Pr ((k : ℝ) / (N + 1 : ℕ))) x).re)) =
        Real.log ((L1.eval (Pr 1) x).re) - Real.log ((L1.eval (Pr 0) x).re) := by
      have hsub := Finset.sum_range_sub
        (fun k => Real.log ((L1.eval (Pr ((k : ℝ) / (N + 1 : ℕ))) x).re)) (N + 1)
      have h0 : (0 : ℝ) / ((N : ℝ) + 1) = 0 := zero_div _
      have h1 : ((N : ℝ) + 1) / ((N : ℝ) + 1) = 1 := div_self (by positivity)
      simpa [h0, h1] using hsub
    have hPr0 : (L1.eval (Pr 0) x).re = p 0 := by
      have hr0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
      have h0 : (fun n => (Pr 0).coeff n * (x : ℂ) ^ n) = fun n => if n = 0 then (p 0 : ℂ) else 0 := by
        ext n
        simp only [Pr, hr0, ↓reduceDIte, L1.coeff_ofSeq]
        cases n <;> simp
      rw [L1.eval, h0, tsum_eq_single 0 (fun n hn => by simp [hn])]
      simp
    have hPr1 : (L1.eval (Pr 1) x).re = ∑' i, p i * x ^ i := by
      have hr1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
      have hsy : Summable fun i => p i * x ^ i := by
        refine Summable.of_norm_bounded (g := p) hpsumm (fun i => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (hp0 i)]
        exact mul_le_of_le_one_right (hp0 i) (pow_le_one₀ (abs_nonneg _) hx)
      have hcs : HasSum (fun i => ((p i * x ^ i : ℝ) : ℂ)) ((∑' i, p i * x ^ i : ℝ) : ℂ) :=
        hsy.hasSum.map Complex.ofRealHom Complex.continuous_ofReal
      have h1 : (fun i => (Pr 1).coeff i * (x : ℂ) ^ i) = fun i => ((p i * x ^ i : ℝ) : ℂ) := by
        ext i; simp [Pr]
      rw [L1.eval, h1, hcs.tsum_eq, Complex.ofReal_re]
    rw [hteles, hPr0, hPr1, hsum_q'] at hev_re
    have hfinal : ∑' n, q' n * x ^ n = Real.log (∑' i, p i * x ^ i) := by linarith
    rw [← hfinal]
    exact hs_q'.hasSum
  have hderiv_series : ∀ (c : ℕ → ℝ) (hc : Summable fun n => |c n|) (x : ℝ) (_hx : |x| < 1 / 2),
      HasDerivAt (fun y => ∑' n, c n * y ^ n)
        (∑' k : ℕ, (((k : ℝ) + 1) * c (k + 1)) * x ^ k) x := by
    intro c hc x hx
    have hterm_le : ∀ (n : ℕ) (y : ℝ), y ∈ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) →
        ‖c n * ((n : ℝ) * y ^ (n - 1))‖ ≤ 2 * |c n| := by
      intro n y hy
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow,
        show |(n : ℝ)| = (n : ℝ) from abs_of_nonneg (Nat.cast_nonneg n)]
      cases n with
      | zero => simp [abs_nonneg]
      | succ k =>
        simp only [Nat.add_sub_cancel]
        have hy_abs : |y| ≤ 1 / 2 := le_of_lt (abs_lt.mpr hy)
        have hpow : |y| ^ k ≤ (1 / 2 : ℝ) ^ k := pow_le_pow_left₀ (abs_nonneg y) hy_abs k
        have hnat : (k + 1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
          exact_mod_cast (Nat.lt_two_pow_self (n := k + 1)).le
        have hprod : ((k + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k ≤ 2 := by
          rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
          simpa [pow_succ, mul_comm] using hnat
        calc |c (k + 1)| * (((k + 1 : ℕ) : ℝ) * |y| ^ k)
            ≤ |c (k + 1)| * (((k + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)) (abs_nonneg _)
          _ ≤ |c (k + 1)| * 2 := mul_le_mul_of_nonneg_left hprod (abs_nonneg _)
          _ = 2 * |c (k + 1)| := mul_comm _ _
    have h0_summ : Summable fun n => c n * (0 : ℝ) ^ n := by
      refine Summable.of_norm_bounded (g := fun n => |c n|) hc (fun n => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_zero]
      cases n with
      | zero => simp
      | succ k => simp [abs_nonneg]
    have hx_mem : x ∈ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) := abs_lt.mp hx
    have hd := hasDerivAt_tsum_of_isPreconnected (hc.mul_left 2) isOpen_Ioo isPreconnected_Ioo
      (fun n y _ => (hasDerivAt_pow n y).const_mul (c n)) hterm_le
      (show (0 : ℝ) ∈ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) by norm_num) h0_summ hx_mem
    have hshift : (∑' n : ℕ, c n * ((n : ℝ) * x ^ (n - 1))) =
        ∑' k : ℕ, (((k : ℝ) + 1) * c (k + 1)) * x ^ k := by
      have hs : Summable fun n : ℕ => c n * ((n : ℝ) * x ^ (n - 1)) :=
        Summable.of_norm_bounded (g := fun n => 2 * |c n|) (hc.mul_left 2)
          (fun n => hterm_le n x hx_mem)
      rw [hs.tsum_eq_zero_add]
      simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add, Nat.add_sub_cancel]
      congr 1; ext k; push_cast; ring
    rwa [hshift] at hd
  have hpsumm_abs : Summable fun n => |p n| := by
    simpa [fun n => abs_of_nonneg (hp0 n)] using hpsumm
  have hq'_rec : ∀ m : ℕ, 1 ≤ m →
      (m : ℝ) * p m = ∑ k ∈ Finset.Icc 1 m, (k : ℝ) * q' k * p (m - k) := by
    let d : ℕ → ℝ := fun n =>
      (((n + 1 : ℝ) * p (n + 1)) -
        ∑ k ∈ Finset.range (n + 1), ((k + 1 : ℝ) * q' (k + 1)) * p (n - k)) * (1 / 4 : ℝ) ^ n
    have hd_zero : ∀ t : ℝ, |t| ≤ 1 → HasSum (fun n => d n * t ^ n) 0 := by
      intro t ht
      let x : ℝ := t / 4
      have hx_lt : |x| < 1 / 2 := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith
      have hx_le : |x| ≤ 1 := by linarith
      have hG := hderiv_series p hpsumm_abs x hx_lt
      have hF := hderiv_series q' hQ_summ x hx_lt
      have hlogG : HasDerivAt (fun y => Real.log (∑' i, p i * y ^ i))
          ((∑' k : ℕ, (((k : ℝ) + 1) * p (k + 1)) * x ^ k) / (∑' i, p i * x ^ i)) x :=
        hG.log (hP_eval_pos x hx_le).ne'
      have hev : (fun y => ∑' n, q' n * y ^ n) =ᶠ[𝓝 x] (fun y => Real.log (∑' i, p i * y ^ i)) := by
        filter_upwards [isOpen_Ioo.mem_nhds (abs_lt.mp hx_lt)] with y hy
        have hy1 : |y| ≤ 1 := by
          have := abs_lt.mpr hy; linarith
        exact (hQ_eval y hy1).tsum_eq
      have hder_eq : (∑' k : ℕ, (((k : ℝ) + 1) * q' (k + 1)) * x ^ k) =
          (∑' k : ℕ, (((k : ℝ) + 1) * p (k + 1)) * x ^ k) / (∑' i, p i * x ^ i) :=
        (hF.congr_of_eventuallyEq hev.symm).unique hlogG
      have hmul_eq : (∑' k : ℕ, (((k : ℝ) + 1) * q' (k + 1)) * x ^ k) * (∑' i, p i * x ^ i) =
          ∑' k : ℕ, (((k : ℝ) + 1) * p (k + 1)) * x ^ k := by
        rw [hder_eq, div_mul_cancel₀ _ (hP_eval_pos x hx_le).ne']
      have hsn_q' : Summable fun k : ℕ => ‖(((k : ℝ) + 1) * q' (k + 1)) * x ^ k‖ := by
        refine Summable.of_norm_bounded (g := fun k => 2 * |q' (k + 1)|)
          ((hQ_summ.comp_injective Nat.succ_injective).mul_left 2) (fun k => ?_)
        rw [norm_norm, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)]
        have hnat : (k + 1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
          exact_mod_cast (Nat.lt_two_pow_self (n := k + 1)).le
        have hprod : ((k : ℝ) + 1) * |x| ^ k ≤ 2 := by
          calc ((k : ℝ) + 1) * |x| ^ k
              ≤ ((k : ℝ) + 1) * (1 / 2 : ℝ) ^ k :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) (le_of_lt hx_lt) k) (by positivity)
            _ ≤ 2 := by
                rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
                simpa [pow_succ, mul_comm] using hnat
        calc ((k : ℝ) + 1) * |q' (k + 1)| * |x| ^ k
            = |q' (k + 1)| * (((k : ℝ) + 1) * |x| ^ k) := by ring
          _ ≤ |q' (k + 1)| * 2 := mul_le_mul_of_nonneg_left hprod (abs_nonneg _)
          _ = 2 * |q' (k + 1)| := mul_comm _ _
      have hsn_p : Summable fun i => ‖p i * x ^ i‖ := by
        refine Summable.of_norm_bounded (g := p) hpsumm (fun i => ?_)
        rw [norm_norm, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (hp0 i)]
        exact mul_le_of_le_one_right (hp0 i) (pow_le_one₀ (abs_nonneg x) hx_le)
      have hsn_dp : Summable fun k : ℕ => ‖(((k : ℝ) + 1) * p (k + 1)) * x ^ k‖ := by
        refine Summable.of_norm_bounded (g := fun k => 2 * |p (k + 1)|)
          ((hpsumm_abs.comp_injective Nat.succ_injective).mul_left 2) (fun k => ?_)
        rw [norm_norm, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)]
        have hnat : (k + 1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
          exact_mod_cast (Nat.lt_two_pow_self (n := k + 1)).le
        have hprod : ((k : ℝ) + 1) * |x| ^ k ≤ 2 := by
          calc ((k : ℝ) + 1) * |x| ^ k
              ≤ ((k : ℝ) + 1) * (1 / 2 : ℝ) ^ k :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) (le_of_lt hx_lt) k) (by positivity)
            _ ≤ 2 := by
                rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
                simpa [pow_succ, mul_comm] using hnat
        calc ((k : ℝ) + 1) * |p (k + 1)| * |x| ^ k
            = |p (k + 1)| * (((k : ℝ) + 1) * |x| ^ k) := by ring
          _ ≤ |p (k + 1)| * 2 := mul_le_mul_of_nonneg_left hprod (abs_nonneg _)
          _ = 2 * |p (k + 1)| := mul_comm _ _
      have hcauchy := hasSum_sum_range_mul_of_summable_norm hsn_q' hsn_p
      rw [hmul_eq] at hcauchy
      have hsub := hsn_dp.of_norm.hasSum.sub hcauchy
      rw [sub_self] at hsub
      have hfun : (fun n : ℕ => d n * t ^ n) = fun n : ℕ =>
          (((n : ℝ) + 1) * p (n + 1)) * x ^ n -
            ∑ k ∈ Finset.range (n + 1),
              (((k : ℝ) + 1) * q' (k + 1)) * x ^ k * (p (n - k) * x ^ (n - k)) := by
        funext n
        have hpow_x : (1 / 4 : ℝ) ^ n * t ^ n = x ^ n := by
          rw [← mul_pow]; congr 1; simp [x]; ring
        have hsum_eq : (∑ k ∈ Finset.range (n + 1),
            (((k : ℝ) + 1) * q' (k + 1)) * x ^ k * (p (n - k) * x ^ (n - k))) =
            (∑ k ∈ Finset.range (n + 1), (((k : ℝ) + 1) * q' (k + 1)) * p (n - k)) * x ^ n := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun k hk => ?_)
          have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          calc (((k : ℝ) + 1) * q' (k + 1)) * x ^ k * (p (n - k) * x ^ (n - k))
              = (((k : ℝ) + 1) * q' (k + 1)) * p (n - k) * (x ^ k * x ^ (n - k)) := by ring
            _ = (((k : ℝ) + 1) * q' (k + 1)) * p (n - k) * x ^ n := by
                rw [← pow_add, Nat.add_sub_of_le hk_le]
        dsimp only [d]
        rw [mul_assoc, hpow_x, sub_mul, ← hsum_eq]
      rw [hfun]
      exact hsub
    have hd_all := series_eq_zero_imp_coeff_zero d hd_zero
    intro m hm
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have hdn := hd_all n
    have h4 : (1 / 4 : ℝ) ^ n ≠ 0 := by positivity
    have hsub0 : ((n + 1 : ℝ) * p (n + 1)) -
        ∑ k ∈ Finset.range (n + 1), ((k + 1 : ℝ) * q' (k + 1)) * p (n - k) = 0 :=
      (mul_eq_zero.mp hdn).resolve_right h4
    have heq := sub_eq_zero.mp hsub0
    have hreindex : (∑ k ∈ Finset.range (n + 1), ((k + 1 : ℝ) * q' (k + 1)) * p (n - k)) =
        ∑ k ∈ Finset.Icc 1 (n + 1), (k : ℝ) * q' k * p (n + 1 - k) := by
      refine Finset.sum_nbij (· + 1) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_Icc]
        have := Finset.mem_range.mp hk
        omega
      · intro a _ b _ hab; dsimp at hab; omega
      · intro j hj
        simp only [Finset.mem_coe, Finset.mem_Icc] at hj
        exact ⟨j - 1, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp; omega⟩
      · intro k _
        simp only [Nat.cast_add, Nat.cast_one, Nat.succ_sub_succ_eq_sub]
    push_cast
    rw [heq, hreindex]
  have hq'_zero : q' 0 = Real.log (p 0) := by
    have h0 := (hQ_eval 0 (by norm_num)).tsum_eq
    have hL : ∑' n, q' n * (0 : ℝ) ^ n = q' 0 := by
      rw [tsum_eq_single 0]
      · simp
      · intro n hn; simp [hn]
    have hR : ∑' i, p i * (0 : ℝ) ^ i = p 0 := by
      rw [tsum_eq_single 0]
      · simp
      · intro i hi; simp [hi]
    linarith [h0.symm.trans hL, congrArg Real.log hR]
  have hp0_pos : 0 < p 0 := lt_of_le_of_lt (hp0 1) (hpanti Nat.zero_lt_one)
  have hqq' : ∀ n, q n = q' n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero => rw [hqlog.1, hq'_zero]
      | succ m =>
        have h1 := hqlog.2 (m + 1) (Nat.succ_pos m)
        have h2 := hq'_rec (m + 1) (Nat.succ_pos m)
        have hsum_eq : ∑ k ∈ Finset.Icc 1 (m + 1), (k : ℝ) * q k * p (m + 1 - k) =
            ∑ k ∈ Finset.Icc 1 (m + 1), (k : ℝ) * q' k * p (m + 1 - k) := by
          linarith
        have hsplit : ∀ f : ℕ → ℝ,
            ∑ k ∈ Finset.Icc 1 (m + 1), f k =
              (∑ k ∈ Finset.Icc 1 m, f k) + f (m + 1) := by
          intro f
          have hmem : m + 1 ∉ Finset.Icc 1 m := by simp
          have hins : insert (m + 1) (Finset.Icc 1 m) = Finset.Icc 1 (m + 1) := by
            ext k; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
          rw [← hins, Finset.sum_insert hmem, add_comm]
        rw [hsplit, hsplit] at hsum_eq
        have hprefix : ∑ k ∈ Finset.Icc 1 m, (k : ℝ) * q k * p (m + 1 - k) =
            ∑ k ∈ Finset.Icc 1 m, (k : ℝ) * q' k * p (m + 1 - k) := by
          refine Finset.sum_congr rfl (fun k hk => ?_)
          have hkm : k < m + 1 := Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2
          rw [ih k hkm]
        rw [hprefix] at hsum_eq
        have hlast : ((m + 1 : ℕ) : ℝ) * q (m + 1) * p 0 = ((m + 1 : ℕ) : ℝ) * q' (m + 1) * p 0 := by
          simpa [Nat.sub_self] using add_left_cancel hsum_eq
        have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        exact mul_left_cancel₀ hm1 (mul_right_cancel₀ hp0_pos.ne' hlast)
  simpa [hqq'] using hQ_summ
