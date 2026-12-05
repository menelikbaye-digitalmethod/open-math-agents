import OMAStatements.S_mo_338155

/-!
# Counterexample to MO #338155

We refute the statement using `X = Set.Icc (0 : ℝ) 1`, the involution `α(x) = 1 - x`,
`H = lp (fun _ : ℕ => ℂ) 2`, and diagonal multiplication `π f x n = f (q n) * x n`, where
`q 0 = q 1 = 0`, `q 2 = 1`, and `q (n + 3)` enumerates all rationals in `(0, 1)`.
-/

noncomputable section

namespace MO338155

abbrev X : Type := Set.Icc (0 : ℝ) 1

abbrev H : Type := lp (fun _ : ℕ => ℂ) 2

def α : X ≃ₜ X where
  toFun x := ⟨1 - x.1, by linarith [x.2.1, x.2.2], by linarith [x.2.1, x.2.2]⟩
  invFun x := ⟨1 - x.1, by linarith [x.2.1, x.2.2], by linarith [x.2.1, x.2.2]⟩
  left_inv x := by ext; simp
  right_inv x := by ext; simp
  continuous_toFun := (continuous_const.sub continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_const.sub continuous_subtype_val).subtype_mk _

def q : ℕ → X
  | 0 => ⟨0, by norm_num, by norm_num⟩
  | 1 => ⟨0, by norm_num, by norm_num⟩
  | 2 => ⟨1, by norm_num, by norm_num⟩
  | n + 3 =>
    let p := Nat.unpair n
    ⟨((p.1 : ℝ) + 1) / ((p.1 : ℝ) + (p.2 : ℝ) + 2), by positivity, by
      rw [div_le_one (by positivity)]
      linarith⟩

lemma q_zero_val : (q 0).1 = 0 := rfl

lemma q_one_val : (q 1).1 = 0 := rfl

lemma q_two_val : (q 2).1 = 1 := rfl

lemma q_ne_one {i : ℕ} (hi : i ≠ 2) : (q i).1 ≠ 1 := by
  rcases i with _ | _ | _ | n
  · simp [q_zero_val]
  · simp [q_one_val]
  · exact (hi rfl).elim
  · simp only [q]
    have hden : (0 : ℝ) < (Nat.unpair n).1 + (Nat.unpair n).2 + 2 := by positivity
    rw [ne_eq, div_eq_one_iff_eq hden.ne']
    linarith

lemma q_dense (x : X) {ε : ℝ} (hε : 0 < ε) : ∃ n : ℕ, dist (q n) x < ε := by
  have hrat : ∃ r : ℚ, 0 < (r : ℝ) ∧ (r : ℝ) < 1 ∧ |(r : ℝ) - x.1| < ε := by
    by_cases hx : x.1 < 1
    · obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (lt_min hx (lt_add_of_pos_right x.1 hε))
      refine ⟨r, x.2.1.trans_lt hr1, hr2.trans_le (min_le_left _ _), ?_⟩
      rw [abs_of_pos (sub_pos.mpr hr1)]
      linarith [hr2.trans_le (min_le_right _ _)]
    · have hx1 : x.1 = 1 := le_antisymm x.2.2 (not_lt.mp hx)
      obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (max_lt (by norm_num : (0 : ℝ) < 1) (sub_lt_self 1 hε))
      refine ⟨r, (le_max_left _ _).trans_lt hr1, hr2, ?_⟩
      rw [hx1, abs_of_neg (sub_neg.mpr hr2), neg_sub]
      linarith [(le_max_right _ _).trans_lt hr1]
  obtain ⟨r, hr0, hr1, hdist⟩ := hrat
  have hr0q : (0 : ℚ) < r := by exact_mod_cast hr0
  have hnum_pos : 0 < r.num := Rat.num_pos.mpr hr0q
  have hden_pos : (0 : ℝ) < r.den := by positivity
  have hr_eq : (r : ℝ) = (r.num : ℝ) / (r.den : ℝ) := Rat.cast_def r
  have hnum_lt : r.num < r.den := by
    have : (r.num : ℝ) < (r.den : ℝ) := by
      rw [hr_eq, div_lt_one hden_pos] at hr1
      exact hr1
    exact_mod_cast this
  have htoNat_pos : 0 < r.num.toNat := Int.lt_toNat.mpr (by simpa using hnum_pos)
  have htoNat_lt : r.num.toNat < r.den := by omega
  let a := r.num.toNat - 1
  let b := r.den - r.num.toNat - 1
  refine ⟨Nat.pair a b + 3, ?_⟩
  have hval : (q (Nat.pair a b + 3)).1 = (r : ℝ) := by
    simp only [q, Nat.unpair_pair]
    have ha : (a : ℝ) + 1 = (r.num : ℝ) := by
      exact_mod_cast (by omega : ((a : ℤ) + 1) = r.num)
    have hab : (a : ℝ) + (b : ℝ) + 2 = (r.den : ℝ) := by
      have hnat : a + b + 2 = r.den := by omega
      exact_mod_cast hnat
    rw [ha, hab, ← Rat.cast_def]
  change |((q (Nat.pair a b + 3)).1) - x.1| < ε
  rwa [hval]

def mulLM (f : C(X, ℂ)) : H →ₗ[ℂ] H where
  toFun x := ⟨fun i => f (q i) * x i, by
    refine ((lp.memℓp x).norm.const_smul ‖f‖).mono fun i => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm f (q i)) (norm_nonneg _)⟩
  map_add' x y := by ext i; simp [mul_add]; rfl
  map_smul' c x := by ext i; simp [lp.coeFn_smul, mul_left_comm]

lemma mulLM_bound (f : C(X, ℂ)) (x : H) : ‖mulLM f x‖ ≤ ‖f‖ * ‖x‖ := by
  have h : ‖mulLM f x‖ ≤ ‖(‖f‖ : ℂ) • x‖ := by
    refine lp.norm_mono (by norm_num) fun i => ?_
    change ‖f (q i) * x i‖ ≤ ‖((‖f‖ : ℂ) • x) i‖
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, norm_mul, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (norm_nonneg f)]
    exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm f (q i)) (norm_nonneg _)
  refine h.trans ?_
  rw [lp.norm_const_smul (by norm_num), Complex.norm_real, Real.norm_of_nonneg (norm_nonneg f)]

def mulCLM (f : C(X, ℂ)) : H →L[ℂ] H :=
  (mulLM f).mkContinuous ‖f‖ (mulLM_bound f)

def π : C(X, ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H) where
  toFun := mulCLM
  map_one' := by ext x i; simp [mulCLM, mulLM]
  map_mul' f g := by ext x i; simp [mulCLM, mulLM, mul_assoc]
  map_zero' := by ext x i; simp [mulCLM, mulLM]
  map_add' f g := by ext x i; simp [mulCLM, mulLM, add_mul]; rfl
  commutes' c := by ext x i; simp [mulCLM, mulLM]
  map_star' f := by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.eq_adjoint_iff]
    intro x y
    simp only [lp.inner_eq_tsum]
    congr 1
    ext i
    simp [mulCLM, mulLM, RCLike.inner_apply, mul_comm, mul_left_comm]

lemma isometry_π : Isometry π := by
  refine AddMonoidHomClass.isometry_of_norm π fun f => le_antisymm ?_ ?_
  · exact LinearMap.mkContinuous_norm_le (mulLM f) (norm_nonneg f) (mulLM_bound f)
  · rw [ContinuousMap.norm_le f (norm_nonneg _)]
    intro x
    have hq : ∀ n : ℕ, ‖f (q n)‖ ≤ ‖π f‖ := fun n => by
      have he : ‖lp.single (E := fun _ : ℕ => ℂ) 2 n (1 : ℂ)‖ = 1 := by
        rw [lp.norm_single (by norm_num)]
        simp
      have hmul : π f (lp.single 2 n (1 : ℂ)) = f (q n) • lp.single 2 n (1 : ℂ) := by
        ext i
        change f (q i) * lp.single (E := fun _ : ℕ => ℂ) 2 n (1 : ℂ) i =
          (f (q n) • lp.single (E := fun _ : ℕ => ℂ) 2 n (1 : ℂ)) i
        rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply, Pi.single_apply]
        split_ifs with h
        · subst h; simp
        · simp
      calc ‖f (q n)‖ = ‖f (q n) • lp.single (E := fun _ : ℕ => ℂ) 2 n (1 : ℂ)‖ := by
            rw [lp.norm_const_smul (by norm_num), he, mul_one]
        _ = ‖π f (lp.single 2 n (1 : ℂ))‖ := by rw [hmul]
        _ ≤ ‖π f‖ * ‖lp.single (E := fun _ : ℕ => ℂ) 2 n (1 : ℂ)‖ :=
            (π f).le_opNorm _
        _ = ‖π f‖ := by rw [he, mul_one]
    by_contra hlt
    push Not at hlt
    obtain ⟨δ, hδ, hcont⟩ :=
      Metric.continuousAt_iff.mp f.continuous.continuousAt (‖f x‖ - ‖π f‖) (sub_pos.mpr hlt)
    obtain ⟨n, hn⟩ := q_dense x hδ
    have h1 := hcont hn
    have h2 : ‖f x‖ - ‖f (q n)‖ ≤ dist (f (q n)) (f x) := by
      rw [dist_comm, dist_eq_norm]
      exact norm_sub_norm_le _ _
    linarith [hq n]

end MO338155

theorem OMA.solution : type_of% @OMA.S_mo_338155.main := by
  intro hall
  obtain ⟨T, hT⟩ := hall MO338155.H MO338155.X MO338155.α MO338155.π MO338155.isometry_π
  let f₀ : C(MO338155.X, ℂ) :=
    ⟨fun x => (x.1 : ℂ), Complex.continuous_ofReal.comp continuous_subtype_val⟩
  let e : ℕ → MO338155.H := fun n => lp.single 2 n (1 : ℂ)
  have hconj : ∀ v : MO338155.H,
      MO338155.π f₀ (T v) = T (MO338155.π (f₀.comp (MO338155.α : C(MO338155.X, MO338155.X))) v) := by
    intro v
    have h1 := congrArg (fun A : MO338155.H →L[ℂ] MO338155.H => A (T v))
      (hT (f₀.comp (MO338155.α : C(MO338155.X, MO338155.X))))
    have hcomp : (f₀.comp (MO338155.α : C(MO338155.X, MO338155.X))).comp
        (MO338155.α.symm : C(MO338155.X, MO338155.X)) = f₀ := by
      ext x
      simp
    simpa [hcomp] using h1.symm
  have heig : ∀ k : ℕ, k = 0 ∨ k = 1 → T (e k) = (T (e k)) 2 • e 2 := by
    intro k hk
    have hfix : MO338155.π (f₀.comp (MO338155.α : C(MO338155.X, MO338155.X))) (e k) = e k := by
      ext i
      change f₀ (MO338155.α (MO338155.q i)) * (e k) i = (e k) i
      by_cases hi : i = k
      · subst hi
        have hqk : (MO338155.q i).1 = 0 := by
          rcases hk with rfl | rfl <;> rfl
        simp [f₀, MO338155.α, hqk]
      · simp [e, lp.single_apply, hi]
    have hpf := (hconj (e k)).trans (by rw [hfix])
    ext i
    by_cases hi : i = 2
    · subst hi
      simp [e]
    · have hcoord := congrArg (fun v : MO338155.H => v i) hpf
      change f₀ (MO338155.q i) * (T (e k)) i = (T (e k)) i at hcoord
      have hne : ((MO338155.q i).1 : ℂ) ≠ 1 := by
        exact_mod_cast MO338155.q_ne_one hi
      have hzero : (T (e k)) i = 0 := by
        by_contra hnz
        have : ((MO338155.q i).1 : ℂ) = 1 := mul_right_cancel₀ hnz (by simpa [f₀] using hcoord)
        exact hne this
      simp [e, lp.single_apply, hi, hzero]
  have h0 := heig 0 (Or.inl rfl)
  have h1 := heig 1 (Or.inr rfl)
  let c₀ : ℂ := (T (e 0)) 2
  let c₁ : ℂ := (T (e 1)) 2
  have hTzero : T (c₁ • e 0 - c₀ • e 1) = 0 := by
    rw [map_sub, map_smul, map_smul, h0, h1]
    change c₁ • (c₀ • e 2) - c₀ • (c₁ • e 2) = 0
    rw [smul_smul, smul_smul, mul_comm c₁ c₀, sub_self]
  have hlin : c₁ • e 0 - c₀ • e 1 = 0 := T.injective (by simpa using hTzero)
  have hc1 : c₁ = 0 := by
    have := congrArg (fun v : MO338155.H => v 0) hlin
    rw [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, lp.coeFn_smul] at this
    simpa [e, lp.single_apply] using this
  have hTe1 : T (e 1) = 0 := by
    rw [h1]
    change c₁ • e 2 = 0
    rw [hc1, zero_smul]
  have he1 : e 1 = 0 := T.injective (by simpa using hTe1)
  have := congrArg (fun v : MO338155.H => v 1) he1
  simp [e] at this
