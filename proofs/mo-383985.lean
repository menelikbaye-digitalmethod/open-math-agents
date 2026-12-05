import OMAStatements.S_mo_383985

/-!
# Finite representability of (Lip([0,1]^2))* in 1-Wasserstein space over R^2

This file proves MathOverflow 383985: every finite subset of the dual space
Z = (Lip_0([0,1]^2))* embeds into the 1-Wasserstein space P_1(R^2) with
distortion arbitrarily close to 1.

The proof proceeds in three self-contained stages:
1. Equipping LipZeroFun and ZDual with normed real vector space structures
   matching lipNorm and zNorm.
2. Finite-dimensional local reflexivity for ZDual into finitely supported
   signed combinations of point evaluations on [0,1]^2, proved via finite
   nets, Hahn-Banach separation, and sublinear functional extension.
3. An exact isometry from any finite set of finitely supported signed
   combinations on [0,1]^2 into discrete probability measures in P_1(R^2)
   via scaling, shifting, and 1-Lipschitz coordinate clamping onto [0,1]^2.
-/

namespace OMA.M383985

open OMA.S_mo_383985 MeasureTheory
open scoped NNReal BigOperators

noncomputable section

lemma lipNorm_nonneg (f : LipZeroFun) : 0 ≤ lipNorm f := by
  apply Real.sInf_nonneg
  rintro x ⟨K, rfl, _⟩
  exact K.coe_nonneg

lemma lipNorm_le {f : LipZeroFun} {K : ℝ≥0} (hK : LipschitzWith K f.toFun) :
    lipNorm f ≤ (K : ℝ) := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro x ⟨L, rfl, _⟩
    exact L.coe_nonneg
  · exact ⟨K, rfl, hK⟩

lemma dist_le_lipNorm_mul_dist (f : LipZeroFun) (x y : Square) :
    dist (f.toFun x) (f.toFun y) ≤ lipNorm f * dist x y := by
  by_cases hxy : dist x y = 0
  · have heq : x = y := dist_eq_zero.mp hxy
    simp [heq]
  · have hpos : 0 < dist x y := lt_of_le_of_ne dist_nonneg (Ne.symm hxy)
    rw [← div_le_iff₀ hpos]
    apply le_csInf
    · obtain ⟨K, hK⟩ := f.lipschitz
      exact ⟨K, K, rfl, hK⟩
    · rintro t ⟨K, rfl, hK⟩
      rw [div_le_iff₀ hpos]
      exact hK.dist_le_mul x y

lemma lipschitzWith_lipNorm (f : LipZeroFun) :
    LipschitzWith (Real.toNNReal (lipNorm f)) f.toFun := by
  refine LipschitzWith.of_dist_le_mul (fun x y => ?_)
  rw [Real.coe_toNNReal _ (lipNorm_nonneg f)]
  exact dist_le_lipNorm_mul_dist f x y

lemma lipNorm_zero : lipNorm lipZero = 0 := by
  apply le_antisymm _ (lipNorm_nonneg _)
  exact lipNorm_le (K := 0) (fun x y => by simp [lipZero])

lemma lipNorm_add_le (f g : LipZeroFun) : lipNorm (lipAdd f g) ≤ lipNorm f + lipNorm g := by
  have h1 := lipschitzWith_lipNorm f
  have h2 := lipschitzWith_lipNorm g
  have h3 : LipschitzWith (Real.toNNReal (lipNorm f) + Real.toNNReal (lipNorm g)) (lipAdd f g).toFun :=
    h1.add h2
  have hle := lipNorm_le h3
  simpa [Real.coe_toNNReal _ (lipNorm_nonneg f), Real.coe_toNNReal _ (lipNorm_nonneg g)] using hle

lemma lipNorm_smul (c : ℝ) (f : LipZeroFun) : lipNorm (lipSmul c f) = |c| * lipNorm f := by
  apply le_antisymm
  · have hf := lipschitzWith_lipNorm f
    have hmul : LipschitzWith (‖c‖₊ * Real.toNNReal (lipNorm f)) (lipSmul c f).toFun := by
      refine LipschitzWith.of_dist_le_mul (fun x y => ?_)
      have h := hf.dist_le_mul x y
      change dist (c * f.toFun x) (c * f.toFun y) ≤ _
      rw [Real.dist_eq, ← mul_sub, abs_mul]
      rw [Real.dist_eq] at h
      have h2 : ((‖c‖₊ * Real.toNNReal (lipNorm f) : ℝ≥0) : ℝ) = |c| * lipNorm f := by
        simp [Real.coe_toNNReal _ (lipNorm_nonneg f)]
      rw [h2, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by simpa [Real.coe_toNNReal _ (lipNorm_nonneg f)] using h)
        (abs_nonneg c)
    have hle := lipNorm_le hmul
    simpa [Real.coe_toNNReal _ (lipNorm_nonneg f)] using hle
  · by_cases hc : c = 0
    · simp [hc, lipNorm_nonneg]
    · have hpos : 0 < |c| := abs_pos.mpr hc
      rw [← le_div_iff₀' hpos]
      have hsmul := lipschitzWith_lipNorm (lipSmul c f)
      have hf : LipschitzWith (Real.toNNReal (lipNorm (lipSmul c f) / |c|)) f.toFun := by
        refine LipschitzWith.of_dist_le_mul (fun x y => ?_)
        have h := hsmul.dist_le_mul x y
        rw [Real.coe_toNNReal _ (lipNorm_nonneg _)] at h
        change dist (c * f.toFun x) (c * f.toFun y) ≤ _ at h
        rw [Real.dist_eq, ← mul_sub, abs_mul] at h
        rw [Real.dist_eq, Real.coe_toNNReal _ (div_nonneg (lipNorm_nonneg _) (abs_nonneg c)),
          div_mul_eq_mul_div, le_div_iff₀' hpos]
        exact h
      have hle := lipNorm_le hf
      simpa [Real.coe_toNNReal _ (div_nonneg (lipNorm_nonneg _) (abs_nonneg c))] using hle

lemma lipZeroFun_ext {f g : LipZeroFun} (h : f.toFun = g.toFun) : f = g := by
  cases f; cases g; simp_all

lemma lipNorm_eq_zero_iff (f : LipZeroFun) : lipNorm f = 0 ↔ f = lipZero := by
  constructor
  · intro h
    apply lipZeroFun_ext
    funext x
    have hd := dist_le_lipNorm_mul_dist f x squareZero
    rw [h, zero_mul, f.vanishes] at hd
    have h0 : dist (f.toFun x) 0 = 0 := le_antisymm hd dist_nonneg
    exact dist_eq_zero.mp h0
  · rintro rfl; exact lipNorm_zero

instance : Add LipZeroFun := ⟨lipAdd⟩
instance : Zero LipZeroFun := ⟨lipZero⟩
instance : Neg LipZeroFun := ⟨lipNeg⟩
instance : SMul ℝ LipZeroFun := ⟨lipSmul⟩

instance : AddCommGroup LipZeroFun where
  add_assoc a b c := lipZeroFun_ext (add_assoc a.toFun b.toFun c.toFun)
  zero_add a := lipZeroFun_ext (zero_add a.toFun)
  add_zero a := lipZeroFun_ext (add_zero a.toFun)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := lipZeroFun_ext (neg_add_cancel a.toFun)
  add_comm a b := lipZeroFun_ext (add_comm a.toFun b.toFun)

instance : Module ℝ LipZeroFun where
  one_smul a := lipZeroFun_ext (one_smul ℝ a.toFun)
  mul_smul c d a := lipZeroFun_ext (mul_smul c d a.toFun)
  smul_zero c := lipZeroFun_ext (smul_zero c)
  smul_add c a b := lipZeroFun_ext (smul_add c a.toFun b.toFun)
  add_smul c d a := lipZeroFun_ext (add_smul c d a.toFun)
  zero_smul a := lipZeroFun_ext (zero_smul ℝ a.toFun)

lemma zDual_ext {φ ψ : ZDual} (h : φ.toFun = ψ.toFun) : φ = ψ := by
  cases φ; cases ψ; simp_all

lemma zDual_map_zero (φ : ZDual) : φ.toFun lipZero = 0 := by
  have h := φ.map_smul 0 lipZero
  have h0 : lipSmul 0 lipZero = lipZero := lipZeroFun_ext (by funext x; simp [lipSmul, lipZero])
  rw [h0, zero_mul] at h
  exact h

lemma zNorm_bddAbove (φ : ZDual) :
    BddAbove {y : ℝ | ∃ f : LipZeroFun, lipNorm f ≤ 1 ∧ y = |φ.toFun f|} := by
  obtain ⟨C, hC⟩ := φ.bdd
  refine ⟨max C 0, ?_⟩
  rintro y ⟨f, hf, rfl⟩
  calc |φ.toFun f| ≤ C * lipNorm f := hC f
    _ ≤ max C 0 * lipNorm f := mul_le_mul_of_nonneg_right (le_max_left _ _) (lipNorm_nonneg f)
    _ ≤ max C 0 * 1 := mul_le_mul_of_nonneg_left hf (le_max_right _ _)
    _ = max C 0 := mul_one _

lemma zNorm_nonneg (φ : ZDual) : 0 ≤ zNorm φ := by
  apply le_csSup (zNorm_bddAbove φ)
  refine ⟨lipZero, by simp [lipNorm_zero], ?_⟩
  simp [zDual_map_zero]

lemma zNorm_le_of_forall {φ : ZDual} {C : ℝ}
    (hC : ∀ f : LipZeroFun, lipNorm f ≤ 1 → |φ.toFun f| ≤ C) : zNorm φ ≤ C := by
  apply csSup_le
  · exact ⟨0, lipZero, by simp [lipNorm_zero], by simp [zDual_map_zero]⟩
  · rintro y ⟨f, hf, rfl⟩
    exact hC f hf

lemma abs_zDual_le (φ : ZDual) (f : LipZeroFun) : |φ.toFun f| ≤ zNorm φ * lipNorm f := by
  by_cases hf : lipNorm f = 0
  · have hf0 : f = lipZero := (lipNorm_eq_zero_iff f).mp hf
    simp [hf0, zDual_map_zero, lipNorm_zero]
  · have hpos : 0 < lipNorm f := lt_of_le_of_ne (lipNorm_nonneg f) (Ne.symm hf)
    have hnorm : lipNorm (lipSmul (lipNorm f)⁻¹ f) ≤ 1 := by
      rw [lipNorm_smul, abs_inv, abs_of_pos hpos, inv_mul_cancel₀ (ne_of_gt hpos)]
    have hle : |φ.toFun (lipSmul (lipNorm f)⁻¹ f)| ≤ zNorm φ :=
      le_csSup (zNorm_bddAbove φ) ⟨lipSmul (lipNorm f)⁻¹ f, hnorm, rfl⟩
    rw [φ.map_smul, abs_mul, abs_inv, abs_of_pos hpos, inv_mul_le_iff₀ hpos] at hle
    linarith

lemma zDual_add_bdd (φ ψ : ZDual) :
    ∃ C : ℝ, ∀ f : LipZeroFun, |φ.toFun f + ψ.toFun f| ≤ C * lipNorm f := by
  refine ⟨zNorm φ + zNorm ψ, fun f => ?_⟩
  calc |φ.toFun f + ψ.toFun f| ≤ |φ.toFun f| + |ψ.toFun f| := abs_add_le _ _
    _ ≤ zNorm φ * lipNorm f + zNorm ψ * lipNorm f :=
      add_le_add (abs_zDual_le φ f) (abs_zDual_le ψ f)
    _ = (zNorm φ + zNorm ψ) * lipNorm f := by ring

def zAdd (φ ψ : ZDual) : ZDual where
  toFun f := φ.toFun f + ψ.toFun f
  map_add f g := by rw [φ.map_add, ψ.map_add]; ring
  map_smul c f := by rw [φ.map_smul, ψ.map_smul]; ring
  bdd := zDual_add_bdd φ ψ

def zZero : ZDual where
  toFun _ := 0
  map_add _ _ := by ring
  map_smul _ _ := by ring
  bdd := ⟨0, fun _ => by simp⟩

def zNeg (φ : ZDual) : ZDual where
  toFun f := -φ.toFun f
  map_add f g := by rw [φ.map_add]; ring
  map_smul c f := by rw [φ.map_smul]; ring
  bdd := ⟨zNorm φ, fun f => by simpa using abs_zDual_le φ f⟩

def zSmul (c : ℝ) (φ : ZDual) : ZDual where
  toFun f := c * φ.toFun f
  map_add f g := by rw [φ.map_add]; ring
  map_smul d f := by rw [φ.map_smul]; ring
  bdd := ⟨|c| * zNorm φ, fun f => by
    rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (abs_zDual_le φ f) (abs_nonneg c)⟩

instance : Add ZDual := ⟨zAdd⟩
instance : Zero ZDual := ⟨zZero⟩
instance : Neg ZDual := ⟨zNeg⟩
instance : Sub ZDual := ⟨zSub⟩
instance : SMul ℝ ZDual := ⟨zSmul⟩

instance : AddCommGroup ZDual where
  add_assoc a b c := zDual_ext (funext fun f => add_assoc (a.toFun f) (b.toFun f) (c.toFun f))
  zero_add a := zDual_ext (funext fun f => zero_add (a.toFun f))
  add_zero a := zDual_ext (funext fun f => add_zero (a.toFun f))
  nsmul := nsmulRec
  zsmul := zsmulRec
  sub_eq_add_neg a b := zDual_ext (funext fun f => sub_eq_add_neg (a.toFun f) (b.toFun f))
  neg_add_cancel a := zDual_ext (funext fun f => neg_add_cancel (a.toFun f))
  add_comm a b := zDual_ext (funext fun f => add_comm (a.toFun f) (b.toFun f))

instance : Module ℝ ZDual where
  one_smul a := zDual_ext (funext fun f => one_mul (a.toFun f))
  mul_smul c d a := zDual_ext (funext fun f => mul_assoc c d (a.toFun f))
  smul_zero c := zDual_ext (funext fun _ => mul_zero c)
  smul_add c a b := zDual_ext (funext fun f => mul_add c (a.toFun f) (b.toFun f))
  add_smul c d a := zDual_ext (funext fun f => add_mul c d (a.toFun f))
  zero_smul a := zDual_ext (funext fun f => zero_mul (a.toFun f))

lemma zNorm_add_le (φ ψ : ZDual) : zNorm (φ + ψ) ≤ zNorm φ + zNorm ψ := by
  apply zNorm_le_of_forall
  intro f hf
  calc |(φ + ψ).toFun f| ≤ |φ.toFun f| + |ψ.toFun f| := abs_add_le _ _
    _ ≤ zNorm φ * lipNorm f + zNorm ψ * lipNorm f :=
      add_le_add (abs_zDual_le φ f) (abs_zDual_le ψ f)
    _ ≤ zNorm φ * 1 + zNorm ψ * 1 :=
      add_le_add (mul_le_mul_of_nonneg_left hf (zNorm_nonneg φ))
        (mul_le_mul_of_nonneg_left hf (zNorm_nonneg ψ))
    _ = zNorm φ + zNorm ψ := by ring

lemma zNorm_smul (c : ℝ) (φ : ZDual) : zNorm (c • φ) = |c| * zNorm φ := by
  apply le_antisymm
  · apply zNorm_le_of_forall
    intro f hf
    change |c * φ.toFun f| ≤ |c| * zNorm φ
    rw [abs_mul]
    calc |c| * |φ.toFun f| ≤ |c| * (zNorm φ * lipNorm f) :=
          mul_le_mul_of_nonneg_left (abs_zDual_le φ f) (abs_nonneg c)
      _ ≤ |c| * (zNorm φ * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hf (zNorm_nonneg φ)) (abs_nonneg c)
      _ = |c| * zNorm φ := by ring
  · by_cases hc : c = 0
    · simp [hc, zNorm_nonneg]
    · have hpos : 0 < |c| := abs_pos.mpr hc
      rw [← le_div_iff₀' hpos]
      apply zNorm_le_of_forall
      intro f hf
      rw [le_div_iff₀' hpos, ← abs_mul]
      exact le_csSup (zNorm_bddAbove (c • φ)) ⟨f, hf, rfl⟩

lemma zNorm_eq_zero_iff (φ : ZDual) : zNorm φ = 0 ↔ φ = 0 := by
  constructor
  · intro h
    apply zDual_ext
    funext f
    have hle := abs_zDual_le φ f
    rw [h, zero_mul] at hle
    exact abs_nonpos_iff.mp hle
  · rintro rfl
    apply le_antisymm _ (zNorm_nonneg 0)
    apply zNorm_le_of_forall
    intro f _
    change |(0 : ℝ)| ≤ 0
    simp

instance : Norm ZDual := ⟨zNorm⟩
instance : Dist ZDual := ⟨zDist⟩

instance : NormedAddCommGroup ZDual where
  dist_self x := by
    change zNorm (x - x) = 0
    rw [sub_self]; exact (zNorm_eq_zero_iff 0).mpr rfl
  dist_comm x y := by
    change zNorm (x - y) = zNorm (y - x)
    have h : y - x = (-1 : ℝ) • (x - y) := by
      apply zDual_ext; funext f; change y.toFun f - x.toFun f = (-1) * (x.toFun f - y.toFun f); ring
    rw [h, zNorm_smul]; simp
  dist_triangle x y z := by
    change zNorm (x - z) ≤ zNorm (x - y) + zNorm (y - z)
    have h : x - z = (x - y) + (y - z) := by abel
    rw [h]; exact zNorm_add_le _ _
  eq_of_dist_eq_zero := fun {x y} h => by
    change zNorm (x - y) = 0 at h
    exact sub_eq_zero.mp ((zNorm_eq_zero_iff _).mp h)
  dist_eq x y := by
    change zNorm (x - y) = zNorm (-x + y)
    have h : -x + y = (-1 : ℝ) • (x - y) := by
      apply zDual_ext; funext f
      change -x.toFun f + y.toFun f = (-1) * (x.toFun f - y.toFun f); ring
    rw [h, zNorm_smul]; simp

instance : NormedSpace ℝ ZDual where
  norm_smul_le c φ := by
    change zNorm (c • φ) ≤ ‖c‖ * zNorm φ
    rw [zNorm_smul, Real.norm_eq_abs]

/-!
## Part 2: Finite-dimensional local reflexivity for ZDual
-/

lemma lipZeroFun_sum_toFun {ι : Type*} (s : Finset ι) (f : ι → LipZeroFun) (x : Square) :
    (∑ i ∈ s, f i).toFun x = ∑ i ∈ s, (f i).toFun x := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    change (f a).toFun x + (∑ i ∈ s, f i).toFun x = _
    rw [ih]

lemma zDual_sum_toFun {ι : Type*} (s : Finset ι) (φ : ι → ZDual) (f : LipZeroFun) :
    (∑ i ∈ s, φ i).toFun f = ∑ i ∈ s, (φ i).toFun f := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    change (φ a).toFun f + (∑ i ∈ s, φ i).toFun f = _
    rw [ih]

lemma zDual_map_sum {ι : Type*} (s : Finset ι) (φ : ZDual) (f : ι → LipZeroFun) :
    φ.toFun (∑ i ∈ s, f i) = ∑ i ∈ s, φ.toFun (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact zDual_map_zero φ
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    change φ.toFun (lipAdd (f a) (∑ i ∈ s, f i)) = _
    rw [φ.map_add, ih]

def diracZDual (p : Square) : ZDual where
  toFun f := f.toFun p
  map_add _ _ := rfl
  map_smul _ _ := rfl
  bdd := ⟨dist p squareZero, fun f => by
    have h := dist_le_lipNorm_mul_dist f p squareZero
    rw [f.vanishes, Real.dist_eq, sub_zero] at h
    linarith⟩

lemma diracZDual_squareZero : diracZDual squareZero = 0 := by
  apply zDual_ext
  funext f
  exact f.vanishes

lemma zNorm_diracZDual_sub_le (x y : Square) :
    zNorm (diracZDual x - diracZDual y) ≤ dist x y := by
  apply zNorm_le_of_forall
  intro f hf
  change |f.toFun x - f.toFun y| ≤ dist x y
  rw [← Real.dist_eq]
  calc dist (f.toFun x) (f.toFun y) ≤ lipNorm f * dist x y := dist_le_lipNorm_mul_dist f x y
    _ ≤ 1 * dist x y := mul_le_mul_of_nonneg_right hf dist_nonneg
    _ = dist x y := one_mul _

def evalZDual : (Square →₀ ℝ) →ₗ[ℝ] ZDual :=
  Finsupp.linearCombination ℝ diracZDual

lemma evalZDual_single (p : Square) (a : ℝ) :
    evalZDual (Finsupp.single p a) = a • diracZDual p := by
  simp [evalZDual]

lemma evalZDual_toFun (c : Square →₀ ℝ) (f : LipZeroFun) :
    (evalZDual c).toFun f = c.sum (fun p a => a * f.toFun p) := by
  rw [evalZDual, Finsupp.linearCombination_apply, Finsupp.sum, zDual_sum_toFun]
  rfl

lemma evalZDual_single_squareZero (a : ℝ) :
    evalZDual (Finsupp.single squareZero a) = 0 := by
  rw [evalZDual_single, diracZDual_squareZero, smul_zero]

lemma exists_finite_net {E : Type*} [NormedAddCommGroup E] {K : Set E}
    (hK : IsCompact K) (hne : K.Nonempty) {θ : ℝ} (hθ : 0 < θ) :
    ∃ (N : ℕ) (_ : 0 < N) (u : Fin N → E),
      (∀ m, u m ∈ K) ∧ (∀ v ∈ K, ∃ m, ‖v - u m‖ ≤ θ) := by
  classical
  have hcov : K ⊆ ⋃ x ∈ K, Metric.ball x θ := fun x hx =>
    Set.mem_biUnion hx (Metric.mem_ball_self hθ)
  obtain ⟨s, hsK, hsfin, hscov⟩ := hK.elim_finite_subcover_image (fun x _ => Metric.isOpen_ball) hcov
  let t : Finset E := hsfin.toFinset
  have htne : t.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hne
    obtain ⟨y, hy, _⟩ := Set.mem_iUnion₂.mp (hscov hx₀)
    exact ⟨y, hsfin.mem_toFinset.mpr hy⟩
  let e : t ≃ Fin t.card := t.equivFin
  refine ⟨t.card, Finset.card_pos.mpr htne, fun m => (e.symm m).1, ?_, ?_⟩
  · intro m
    exact hsK (hsfin.mem_toFinset.mp (e.symm m).2)
  · intro v hv
    obtain ⟨y, hy, hvy⟩ := Set.mem_iUnion₂.mp (hscov hv)
    refine ⟨e ⟨y, hsfin.mem_toFinset.mpr hy⟩, ?_⟩
    simp only [Equiv.symm_apply_apply]
    rw [← dist_eq_norm]
    exact le_of_lt (Metric.mem_ball.mp hvy)

lemma exists_norming_lipFuns (E : Submodule ℝ ZDual) [FiniteDimensional ℝ E]
    (hpos : 0 < Module.finrank ℝ E) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (r : ℕ) (_ : 0 < r) (f : Fin r → LipZeroFun),
      (∀ j, lipNorm (f j) ≤ 1) ∧
      (∀ v : E, ∃ j, (1 - δ) * ‖(v : ZDual)‖ ≤ |(v : ZDual).toFun (f j)|) := by
  have hne : (Metric.sphere (0 : E) 1).Nonempty := by
    have : Nontrivial E := Module.nontrivial_of_finrank_pos hpos
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    refine ⟨‖v‖⁻¹ • v, ?_⟩
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  obtain ⟨r, hr, u, huS, hunet⟩ :=
    exists_finite_net (isCompact_sphere (0 : E) 1) hne (by linarith : 0 < δ / 2)
  have hpick : ∀ j : Fin r, ∃ g : LipZeroFun, lipNorm g ≤ 1 ∧
      1 - δ / 2 < |((u j : E) : ZDual).toFun g| := by
    intro j
    have hnorm1 : zNorm ((u j : E) : ZDual) = 1 := by
      have h := huS j
      rw [Metric.mem_sphere, dist_zero_right] at h
      exact h
    have hlt : 1 - δ / 2 < zNorm ((u j : E) : ZDual) := by linarith
    obtain ⟨y, ⟨g, hg, rfl⟩, hy⟩ := (lt_csSup_iff (zNorm_bddAbove _)
      ⟨0, lipZero, by simp [lipNorm_zero], by simp [zDual_map_zero]⟩).mp hlt
    exact ⟨g, hg, hy⟩
  choose f hf_lip hf_gt using hpick
  refine ⟨r, hr, f, hf_lip, ?_⟩
  intro v
  by_cases hv : v = 0
  · refine ⟨⟨0, hr⟩, ?_⟩
    simp [hv]
  · have hvnorm : 0 < ‖(v : ZDual)‖ := norm_pos_iff.mpr (by simpa using hv)
    let w : E := ‖(v : ZDual)‖⁻¹ • v
    have hwS : w ∈ Metric.sphere (0 : E) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm]
      exact inv_mul_cancel₀ (ne_of_gt hvnorm)
    obtain ⟨j, hj⟩ := hunet w hwS
    refine ⟨j, ?_⟩
    have hdiff : |((w : E) : ZDual).toFun (f j) - ((u j : E) : ZDual).toFun (f j)| ≤ δ / 2 := by
      have h1 : |(((w - u j : E) : ZDual)).toFun (f j)| ≤ zNorm ((w - u j : E) : ZDual) * lipNorm (f j) :=
        abs_zDual_le _ _
      have h2 : zNorm ((w - u j : E) : ZDual) * lipNorm (f j) ≤ ‖w - u j‖ * 1 :=
        mul_le_mul (le_refl _) (hf_lip j) (lipNorm_nonneg _) (norm_nonneg _)
      have h3 : ‖w - u j‖ ≤ δ / 2 := hj
      have h4 : (((w - u j : E) : ZDual)).toFun (f j) =
          ((w : E) : ZDual).toFun (f j) - ((u j : E) : ZDual).toFun (f j) := rfl
      rw [h4] at h1
      linarith
    have hwg : 1 - δ ≤ |((w : E) : ZDual).toFun (f j)| := by
      have htri := abs_sub_abs_le_abs_sub (((u j : E) : ZDual).toFun (f j)) (((w : E) : ZDual).toFun (f j))
      rw [abs_sub_comm] at htri
      linarith [hf_gt j]
    have hscale : |((w : E) : ZDual).toFun (f j)| = ‖(v : ZDual)‖⁻¹ * |(v : ZDual).toFun (f j)| := by
      change |‖(v : ZDual)‖⁻¹ * (v : ZDual).toFun (f j)| = _
      rw [abs_mul, abs_inv, abs_of_pos hvnorm]
    rw [hscale, ← div_eq_inv_mul, le_div_iff₀ hvnorm] at hwg
    linarith

lemma exists_lipFuns_of_le_sublinear {d N : ℕ} (hN : 0 < N)
    (α : Fin N → Fin d → ℝ) (g : Fin d → LipZeroFun) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ c : Fin d → (Square →₀ ℝ),
      ∑ i, (evalZDual (c i)).toFun (g i) ≤
        C * Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩
          (fun m => zNorm (evalZDual (∑ i, α m i • c i)))) :
    ∃ h : Fin N → LipZeroFun,
      (∀ i, g i = ∑ m, α m i • h m) ∧ ∑ m, lipNorm (h m) ≤ C := by
  classical
  have hneN : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  let T : (Fin d → (Square →₀ ℝ)) →ₗ[ℝ] (Fin N → (Square →₀ ℝ)) :=
    { toFun := fun c m => ∑ i, α m i • c i
      map_add' := fun c₁ c₂ => by
        funext m; simp [smul_add, Finset.sum_add_distrib]
      map_smul' := fun r c => by
        funext m; simp [Finset.smul_sum, smul_comm r] }
  let Λ : (Fin d → (Square →₀ ℝ)) →ₗ[ℝ] ℝ :=
    { toFun := fun c => ∑ i, (evalZDual (c i)).toFun (g i)
      map_add' := fun c₁ c₂ => by
        simp [map_add, ← Finset.sum_add_distrib]; rfl
      map_smul' := fun r c => by
        simp [map_smul, Finset.mul_sum]; rfl }
  let p : (Fin N → (Square →₀ ℝ)) → ℝ :=
    fun w => C * Finset.univ.sup' hneN (fun m => zNorm (evalZDual (w m)))
  have hp_smul : ∀ (a : ℝ), 0 < a → ∀ w, p (a • w) = a * p w := by
    intro a ha w
    have hsup : Finset.univ.sup' hneN (fun m => zNorm (evalZDual ((a • w) m))) =
        a * Finset.univ.sup' hneN (fun m => zNorm (evalZDual (w m))) := by
      apply le_antisymm
      · refine Finset.sup'_le _ _ (fun m _ => ?_)
        change zNorm (evalZDual (a • w m)) ≤ _
        rw [map_smul, zNorm_smul, abs_of_pos ha]
        exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun m => zNorm (evalZDual (w m))) (Finset.mem_univ m))
          (le_of_lt ha)
      · rw [← le_div_iff₀' ha]
        refine Finset.sup'_le _ _ (fun m _ => ?_)
        rw [le_div_iff₀' ha]
        have hle := Finset.le_sup' (fun m => zNorm (evalZDual ((a • w) m))) (Finset.mem_univ m)
        change zNorm (evalZDual (a • w m)) ≤ _ at hle
        rw [map_smul, zNorm_smul, abs_of_pos ha] at hle
        exact hle
    dsimp only [p]
    rw [hsup]; ring
  have hp_add : ∀ w₁ w₂, p (w₁ + w₂) ≤ p w₁ + p w₂ := by
    intro w₁ w₂
    dsimp only [p]
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ hC
    refine Finset.sup'_le _ _ (fun m _ => ?_)
    change zNorm (evalZDual (w₁ m + w₂ m)) ≤ _
    rw [map_add]
    calc zNorm (evalZDual (w₁ m) + evalZDual (w₂ m))
        ≤ zNorm (evalZDual (w₁ m)) + zNorm (evalZDual (w₂ m)) := zNorm_add_le _ _
      _ ≤ Finset.univ.sup' hneN (fun k => zNorm (evalZDual (w₁ k))) +
            Finset.univ.sup' hneN (fun k => zNorm (evalZDual (w₂ k))) :=
          add_le_add
            (Finset.le_sup' (fun k => zNorm (evalZDual (w₁ k))) (Finset.mem_univ m))
            (Finset.le_sup' (fun k => zNorm (evalZDual (w₂ k))) (Finset.mem_univ m))
  have hp_zero : p 0 = 0 := by
    dsimp only [p]
    have h0 : Finset.univ.sup' hneN (fun m => zNorm (evalZDual ((0 : Fin N → (Square →₀ ℝ)) m))) = 0 := by
      apply le_antisymm
      · refine Finset.sup'_le _ _ (fun m _ => ?_)
        change zNorm (evalZDual 0) ≤ 0
        rw [map_zero, (zNorm_eq_zero_iff 0).mpr rfl]
      · exact le_trans (zNorm_nonneg _)
          (Finset.le_sup' (fun m => zNorm (evalZDual ((0 : Fin N → (Square →₀ ℝ)) m)))
            (Finset.mem_univ (⟨0, hN⟩ : Fin N)))
    rw [h0, mul_zero]
  have hker : ∀ c, T c = 0 → Λ c = 0 := by
    intro c hc
    have h1 : Λ c ≤ 0 := by
      have := hbound c
      change Λ c ≤ p (T c) at this
      rw [hc, hp_zero] at this
      exact this
    have h2 : Λ (-c) ≤ 0 := by
      have := hbound (-c)
      change Λ (-c) ≤ p (T (-c)) at this
      rw [map_neg T, hc, neg_zero, hp_zero] at this
      exact this
    rw [map_neg] at h2
    linarith
  let Λ_sub : LinearMap.range T →ₗ[ℝ] ℝ :=
    { toFun := fun y => Λ y.2.choose
      map_add' := fun y₁ y₂ => by
        have hdiff : T ((y₁ + y₂).2.choose - (y₁.2.choose + y₂.2.choose)) = 0 := by
          rw [map_sub, map_add, (y₁ + y₂).2.choose_spec, y₁.2.choose_spec, y₂.2.choose_spec]
          exact sub_self _
        have := hker _ hdiff
        rw [map_sub, map_add, sub_eq_zero] at this
        exact this
      map_smul' := fun r y => by
        have hdiff : T ((r • y).2.choose - r • y.2.choose) = 0 := by
          rw [map_sub, map_smul, (r • y).2.choose_spec, y.2.choose_spec]
          exact sub_self _
        have := hker _ hdiff
        rw [map_sub, map_smul, sub_eq_zero] at this
        simpa using this }
  have hΛ_sub_le : ∀ y : LinearMap.range T, Λ_sub y ≤ p (y : Fin N → (Square →₀ ℝ)) := by
    intro y
    have hspec : T y.2.choose = (y : Fin N → (Square →₀ ℝ)) := y.2.choose_spec
    have hb : Λ y.2.choose ≤ p (T y.2.choose) := hbound y.2.choose
    rwa [hspec] at hb
  obtain ⟨Ltilde, hLtilde_ext, hLtilde_le⟩ :=
    exists_extension_of_le_sublinear (⟨LinearMap.range T, Λ_sub⟩ : (Fin N → (Square →₀ ℝ)) →ₗ.[ℝ] ℝ)
      p hp_smul hp_add (fun y => hΛ_sub_le y)
  have hLtilde_T : ∀ c, Ltilde (T c) = Λ c := by
    intro c
    have hmem : T c ∈ LinearMap.range T := ⟨c, rfl⟩
    have h1 : Ltilde (T c) = Λ_sub ⟨T c, hmem⟩ := hLtilde_ext ⟨T c, hmem⟩
    have hdiff : T (hmem.choose - c) = 0 := by
      rw [map_sub, hmem.choose_spec, sub_self]
    have h2 := hker _ hdiff
    rw [map_sub, sub_eq_zero] at h2
    exact h1.trans h2
  have hp_single_le : ∀ (m : Fin N) (u : Square →₀ ℝ),
      p (Pi.single m u) ≤ C * zNorm (evalZDual u) := by
    intro m u
    dsimp only [p]
    apply mul_le_mul_of_nonneg_left _ hC
    refine Finset.sup'_le _ _ (fun k _ => ?_)
    by_cases hkm : k = m
    · subst hkm; simp
    · simp [Pi.single_eq_of_ne hkm, (zNorm_eq_zero_iff 0).mpr rfl, zNorm_nonneg]
  let h : Fin N → LipZeroFun := fun m =>
    { toFun := fun x => Ltilde (Pi.single m (Finsupp.single x 1))
      lipschitz := by
        refine ⟨Real.toNNReal C, LipschitzWith.of_dist_le_mul (fun x y => ?_)⟩
        rw [Real.coe_toNNReal C hC, Real.dist_eq, abs_le]
        have hstep : ∀ a b : Square,
            Ltilde (Pi.single m (Finsupp.single a 1)) - Ltilde (Pi.single m (Finsupp.single b 1)) ≤
              C * dist a b := by
          intro a b
          rw [← map_sub, ← Pi.single_sub]
          calc Ltilde (Pi.single m (Finsupp.single a 1 - Finsupp.single b 1))
              ≤ p (Pi.single m (Finsupp.single a 1 - Finsupp.single b 1)) := hLtilde_le _
            _ ≤ C * zNorm (evalZDual (Finsupp.single a 1 - Finsupp.single b 1)) := hp_single_le _ _
            _ ≤ C * dist a b := by
                apply mul_le_mul_of_nonneg_left _ hC
                rw [map_sub, evalZDual_single, evalZDual_single, one_smul, one_smul]
                exact zNorm_diracZDual_sub_le a b
        constructor
        · have := hstep y x
          rw [dist_comm] at this
          linarith
        · exact hstep x y
      vanishes := by
        have h1 : Ltilde (Pi.single m (Finsupp.single squareZero 1)) ≤ 0 := by
          calc Ltilde (Pi.single m (Finsupp.single squareZero 1))
              ≤ p (Pi.single m (Finsupp.single squareZero 1)) := hLtilde_le _
            _ ≤ C * zNorm (evalZDual (Finsupp.single squareZero 1)) := hp_single_le _ _
            _ = 0 := by rw [evalZDual_single_squareZero, (zNorm_eq_zero_iff 0).mpr rfl, mul_zero]
        have h2 : -Ltilde (Pi.single m (Finsupp.single squareZero 1)) ≤ 0 := by
          rw [← map_neg, ← Pi.single_neg]
          calc Ltilde (Pi.single m (-Finsupp.single squareZero 1))
              ≤ p (Pi.single m (-Finsupp.single squareZero 1)) := hLtilde_le _
            _ ≤ C * zNorm (evalZDual (-Finsupp.single squareZero 1)) := hp_single_le _ _
            _ = 0 := by
                rw [map_neg, evalZDual_single_squareZero, neg_zero,
                  (zNorm_eq_zero_iff 0).mpr rfl, mul_zero]
        linarith }
  refine ⟨h, ?_, ?_⟩
  · intro i
    apply lipZeroFun_ext
    funext x
    rw [lipZeroFun_sum_toFun]
    let c : Fin d → (Square →₀ ℝ) := Pi.single i (Finsupp.single x 1)
    have hLHS : Λ c = (g i).toFun x := by
      change ∑ j : Fin d, (evalZDual (c j)).toFun (g j) = (g i).toFun x
      rw [Finset.sum_eq_single i]
      · simp [c, evalZDual_single, diracZDual]
      · intro j _ hji
        simp [c, Pi.single_eq_of_ne hji]; rfl
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hTc : T c = ∑ m : Fin N, α m i • (Pi.single m (Finsupp.single x (1 : ℝ)) : Fin N → (Square →₀ ℝ)) := by
      funext k
      simp only [T, LinearMap.coe_mk, AddHom.coe_mk, c, Finset.sum_apply, Pi.smul_apply]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single k]
        · simp
        · intro m _ hmk; simp [Pi.single_eq_of_ne (Ne.symm hmk)]
        · intro hk; exact absurd (Finset.mem_univ k) hk
      · intro j _ hji; simp [Pi.single_eq_of_ne hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hRHS : Ltilde (T c) = ∑ m : Fin N, α m i * (h m).toFun x := by
      rw [hTc, map_sum]
      refine Finset.sum_congr rfl (fun m _ => ?_)
      rw [map_smul, smul_eq_mul]
    rw [← hLHS, ← hLtilde_T c, hRHS]
    rfl
  · by_contra hgt
    push Not at hgt
    let ε' : ℝ := (∑ m, lipNorm (h m) - C) / (2 * (N : ℝ))
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hε' : 0 < ε' := div_pos (by linarith) (by linarith)
    have hpick : ∀ m : Fin N, ∃ u : Square →₀ ℝ,
        zNorm (evalZDual u) ≤ 1 ∧ lipNorm (h m) - ε' ≤ Ltilde (Pi.single m u) := by
      intro m
      by_cases h0 : lipNorm (h m) ≤ ε'
      · refine ⟨0, ?_, ?_⟩
        · rw [map_zero, (zNorm_eq_zero_iff 0).mpr rfl]; norm_num
        · rw [Pi.single_zero, map_zero]; linarith
      · push Not at h0
        have hnotlip : ¬ LipschitzWith (Real.toNNReal (lipNorm (h m) - ε')) (h m).toFun := by
          intro hlip
          have hle := lipNorm_le hlip
          rw [Real.coe_toNNReal _ (by linarith)] at hle
          linarith
        have hex : ∃ x y : Square,
            (lipNorm (h m) - ε') * dist x y < dist ((h m).toFun x) ((h m).toFun y) := by
          by_contra hall
          push Not at hall
          apply hnotlip
          refine LipschitzWith.of_dist_le_mul (fun x y => ?_)
          rw [Real.coe_toNNReal _ (by linarith)]
          exact hall x y
        obtain ⟨x, y, hxy⟩ := hex
        have hdist_pos : 0 < dist x y := by
          by_contra hle
          push Not at hle
          have h0' : dist x y = 0 := le_antisymm hle dist_nonneg
          have heq : x = y := dist_eq_zero.mp h0'
          simp [heq] at hxy
        let s : ℝ := if (h m).toFun y ≤ (h m).toFun x then (dist x y)⁻¹ else -(dist x y)⁻¹
        refine ⟨s • (Finsupp.single x 1 - Finsupp.single y 1), ?_, ?_⟩
        · rw [map_smul, map_sub, evalZDual_single, evalZDual_single, one_smul, one_smul,
            zNorm_smul]
          have habs : |s| = (dist x y)⁻¹ := by
            dsimp only [s]
            split_ifs <;> simp [abs_of_pos hdist_pos]
          rw [habs]
          calc (dist x y)⁻¹ * zNorm (diracZDual x - diracZDual y)
              ≤ (dist x y)⁻¹ * dist x y :=
                mul_le_mul_of_nonneg_left (zNorm_diracZDual_sub_le x y) (inv_nonneg.mpr dist_nonneg)
            _ = 1 := inv_mul_cancel₀ (ne_of_gt hdist_pos)
        · rw [Pi.single_smul, map_smul, Pi.single_sub, map_sub, smul_eq_mul]
          have hval : s * ((h m).toFun x - (h m).toFun y) =
              (dist x y)⁻¹ * dist ((h m).toFun x) ((h m).toFun y) := by
            rw [Real.dist_eq]
            dsimp only [s]
            split_ifs with hle
            · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
            · rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge hle))]; ring
          change lipNorm (h m) - ε' ≤ s * ((h m).toFun x - (h m).toFun y)
          rw [hval, ← div_eq_inv_mul, le_div_iff₀ hdist_pos]
          exact le_of_lt hxy
    choose u hu_norm hu_val using hpick
    have hsum_le : ∑ m : Fin N, Ltilde (Pi.single m (u m)) ≤ C := by
      have hu_eq : u = ∑ m : Fin N, Pi.single m (u m) := by
        funext k; simp
      rw [← map_sum, ← hu_eq]
      calc Ltilde u ≤ p u := hLtilde_le u
        _ ≤ C * 1 := by
            apply mul_le_mul_of_nonneg_left _ hC
            exact Finset.sup'_le _ _ (fun m _ => hu_norm m)
        _ = C := mul_one C
    have hsum_ge : ∑ m : Fin N, (lipNorm (h m) - ε') ≤ ∑ m : Fin N, Ltilde (Pi.single m (u m)) :=
      Finset.sum_le_sum (fun m _ => hu_val m)
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_ge
    have hNε : (N : ℝ) * ε' = (∑ m, lipNorm (h m) - C) / 2 := by
      dsimp only [ε']
      field_simp
    linarith

lemma opNorm_le_net_bound {d N : ℕ} (hN : 0 < N)
    {E : Submodule ℝ ZDual} [FiniteDimensional ℝ E]
    (b : Module.Basis (Fin d) ℝ E)
    (u : Fin N → E) {θ : ℝ} (hθ1 : θ < 1)
    (hnet : ∀ v ∈ Metric.closedBall (0 : E) 1, ∃ m, ‖v - u m‖ ≤ θ)
    (c : Fin d → (Square →₀ ℝ)) :
    ∀ β : Fin d → ℝ,
      zNorm (∑ i, β i • evalZDual (c i)) ≤
        (1 - θ)⁻¹ * Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩
          (fun m => zNorm (evalZDual (∑ i, b.repr (u m) i • c i))) *
        ‖∑ i, β i • (b i : ZDual)‖ := by
  have hneN : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  let M := Finset.univ.sup' hneN (fun m => zNorm (evalZDual (∑ i, b.repr (u m) i • c i)))
  let Φ : E →ₗ[ℝ] ZDual :=
    { toFun := fun v => ∑ i, b.repr v i • evalZDual (c i)
      map_add' := fun v₁ v₂ => by
        simp [map_add, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r v => by
        simp [map_smul, mul_smul, Finset.smul_sum] }
  let S_vals : Set ℝ := {y : ℝ | ∃ v : E, ‖v‖ ≤ 1 ∧ y = zNorm (Φ v)}
  have hΦ_bdd : ∃ B : ℝ, ∀ v : E, ‖v‖ ≤ 1 → zNorm (Φ v) ≤ B := by
    let eL : E →L[ℝ] (Fin d → ℝ) := b.equivFun.toLinearMap.toContinuousLinearMap
    refine ⟨∑ i : Fin d, ‖eL‖ * zNorm (evalZDual (c i)), fun v hv => ?_⟩
    calc zNorm (Φ v) ≤ ∑ i : Fin d, zNorm (b.repr v i • evalZDual (c i)) := by
          change ‖∑ i : Fin d, b.repr v i • evalZDual (c i)‖ ≤ _
          exact norm_sum_le Finset.univ (fun i => b.repr v i • evalZDual (c i))
      _ = ∑ i : Fin d, |b.repr v i| * zNorm (evalZDual (c i)) := by
          refine Finset.sum_congr rfl (fun i _ => zNorm_smul _ _)
      _ ≤ ∑ i : Fin d, ‖eL‖ * zNorm (evalZDual (c i)) := by
          refine Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right ?_ (zNorm_nonneg _))
          have hi : |b.repr v i| ≤ ‖eL v‖ := by
            simpa [eL, Real.norm_eq_abs] using norm_le_pi_norm (eL v) i
          calc |b.repr v i| ≤ ‖eL v‖ := hi
            _ ≤ ‖eL‖ * ‖v‖ := eL.le_opNorm v
            _ ≤ ‖eL‖ * 1 := mul_le_mul_of_nonneg_left hv (ContinuousLinearMap.opNorm_nonneg eL)
            _ = ‖eL‖ := mul_one _
  have hS_bdd : BddAbove S_vals := by
    obtain ⟨B, hB⟩ := hΦ_bdd
    exact ⟨B, by rintro y ⟨v, hv, rfl⟩; exact hB v hv⟩
  have hS_ne : S_vals.Nonempty := ⟨0, 0, by simp, by simp [(zNorm_eq_zero_iff 0).mpr rfl]⟩
  let K : ℝ := sSup S_vals
  have hK_nonneg : 0 ≤ K := by
    exact le_csSup hS_bdd ⟨0, by simp, by simp [(zNorm_eq_zero_iff 0).mpr rfl]⟩
  have hΦ_le_K : ∀ v : E, zNorm (Φ v) ≤ K * ‖v‖ := by
    intro v
    by_cases hv : v = 0
    · simp [hv, (zNorm_eq_zero_iff 0).mpr rfl]
    · have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hunit : ‖‖v‖⁻¹ • v‖ ≤ 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (ne_of_gt hvpos)]
      have hle : zNorm (Φ (‖v‖⁻¹ • v)) ≤ K := le_csSup hS_bdd ⟨‖v‖⁻¹ • v, hunit, rfl⟩
      rw [map_smul, zNorm_smul, abs_inv, abs_of_pos hvpos, inv_mul_le_iff₀ hvpos] at hle
      linarith
  have hK_le : K ≤ M + θ * K := by
    apply csSup_le hS_ne
    rintro y ⟨v, hv, rfl⟩
    obtain ⟨m, hm⟩ := hnet v (by simpa [Metric.mem_closedBall, dist_zero_right] using hv)
    have hsplit : Φ v = Φ (u m) + Φ (v - u m) := by
      rw [← map_add, add_sub_cancel]
    have hΦu : Φ (u m) = evalZDual (∑ i, b.repr (u m) i • c i) := by
      change ∑ i, b.repr (u m) i • evalZDual (c i) = _
      rw [map_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [map_smul]
    calc zNorm (Φ v) ≤ zNorm (Φ (u m)) + zNorm (Φ (v - u m)) := by
          rw [hsplit]; exact zNorm_add_le _ _
      _ ≤ M + K * ‖v - u m‖ := by
          apply add_le_add
          · rw [hΦu]
            exact Finset.le_sup' (fun k => zNorm (evalZDual (∑ i, b.repr (u k) i • c i)))
              (Finset.mem_univ m)
          · exact hΦ_le_K (v - u m)
      _ ≤ M + K * θ := by
          gcongr
      _ = M + θ * K := by ring
  have h1θ : 0 < 1 - θ := by linarith
  have hK_bound : K ≤ (1 - θ)⁻¹ * M := by
    rw [← div_eq_inv_mul, le_div_iff₀ h1θ]
    linarith
  intro β
  let v : E := ∑ i, β i • b i
  have hrepr : ∀ i, b.repr v i = β i := by
    intro i
    simp [v, map_sum, map_smul, b.repr_self, Finsupp.single_apply]
  have hΦv : Φ v = ∑ i, β i • evalZDual (c i) := by
    change ∑ i, b.repr v i • evalZDual (c i) = _
    refine Finset.sum_congr rfl (fun i _ => by rw [hrepr i])
  have hv_norm : ‖v‖ = ‖∑ i, β i • (b i : ZDual)‖ := by
    have hv_val : (v : ZDual) = ∑ i, β i • (b i : ZDual) := by
      simp [v]
    change ‖(v : ZDual)‖ = _
    rw [hv_val]
  calc zNorm (∑ i, β i • evalZDual (c i)) = zNorm (Φ v) := by rw [hΦv]
    _ ≤ K * ‖v‖ := hΦ_le_K v
    _ ≤ (1 - θ)⁻¹ * M * ‖∑ i, β i • (b i : ZDual)‖ := by
        rw [hv_norm]
        exact mul_le_mul_of_nonneg_right hK_bound (norm_nonneg _)

lemma local_reflexivity_closure {d r : ℕ}
    {E : Submodule ℝ ZDual} [FiniteDimensional ℝ E]
    (b : Module.Basis (Fin d) ℝ E) (f : Fin r → LipZeroFun) :
    (fun p : Fin d × Fin r => (b p.1 : ZDual).toFun (f p.2)) ∈
      closure {M : Fin d × Fin r → ℝ |
        ∃ c : Fin d → (Square →₀ ℝ),
          (∀ α : Fin d → ℝ, zNorm (∑ i, α i • evalZDual (c i)) ≤ ‖∑ i, α i • (b i : ZDual)‖) ∧
          ∀ i j, M (i, j) = (evalZDual (c i)).toFun (f j)} := by
  classical
  let C : Set (Fin d × Fin r → ℝ) :=
    {M | ∃ c : Fin d → (Square →₀ ℝ),
      (∀ α : Fin d → ℝ, zNorm (∑ i, α i • evalZDual (c i)) ≤ ‖∑ i, α i • (b i : ZDual)‖) ∧
      ∀ i j, M (i, j) = (evalZDual (c i)).toFun (f j)}
  let M₀ : Fin d × Fin r → ℝ := fun p => (b p.1 : ZDual).toFun (f p.2)
  have hC_zero : (0 : Fin d × Fin r → ℝ) ∈ C := by
    refine ⟨0, fun α => ?_, fun i j => ?_⟩
    · simp [(zNorm_eq_zero_iff 0).mpr rfl]
    · simp; rfl
  have hC_conv : Convex ℝ C := by
    rintro M₁ ⟨c₁, hb₁, hM₁⟩ M₂ ⟨c₂, hb₂, hM₂⟩ s t hs ht hst
    refine ⟨fun i => s • c₁ i + t • c₂ i, fun α => ?_, fun i j => ?_⟩
    · have hsum : ∑ i, α i • evalZDual (s • c₁ i + t • c₂ i) =
          s • (∑ i, α i • evalZDual (c₁ i)) + t • (∑ i, α i • evalZDual (c₂ i)) := by
        rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [map_add, map_smul, map_smul, smul_add, smul_comm (α i) s, smul_comm (α i) t]
      rw [hsum]
      calc zNorm (s • (∑ i, α i • evalZDual (c₁ i)) + t • (∑ i, α i • evalZDual (c₂ i)))
          ≤ zNorm (s • (∑ i, α i • evalZDual (c₁ i))) +
              zNorm (t • (∑ i, α i • evalZDual (c₂ i))) := zNorm_add_le _ _
        _ = s * zNorm (∑ i, α i • evalZDual (c₁ i)) +
              t * zNorm (∑ i, α i • evalZDual (c₂ i)) := by
            rw [zNorm_smul, zNorm_smul, abs_of_nonneg hs, abs_of_nonneg ht]
        _ ≤ s * ‖∑ i, α i • (b i : ZDual)‖ + t * ‖∑ i, α i • (b i : ZDual)‖ :=
            add_le_add (mul_le_mul_of_nonneg_left (hb₁ α) hs) (mul_le_mul_of_nonneg_left (hb₂ α) ht)
        _ = (s + t) * ‖∑ i, α i • (b i : ZDual)‖ := by ring
        _ = ‖∑ i, α i • (b i : ZDual)‖ := by rw [hst, one_mul]
    · change s * M₁ (i, j) + t * M₂ (i, j) = _
      rw [hM₁ i j, hM₂ i j, map_add, map_smul, map_smul]
      rfl
  by_contra hnot
  obtain ⟨L, u, hLu, huM₀⟩ :=
    geometric_hahn_banach_closed_point hC_conv.closure isClosed_closure hnot
  have hu_pos : 0 < u := by
    have h0 := hLu 0 (subset_closure hC_zero)
    rw [map_zero] at h0
    exact h0
  let a : Fin d × Fin r → ℝ := fun p => L (Pi.single p 1) / u
  have hL_eq : ∀ M : Fin d × Fin r → ℝ, L M / u = ∑ p : Fin d × Fin r, a p * M p := by
    intro M
    have hM_eq : M = ∑ p : Fin d × Fin r, M p • Pi.single p (1 : ℝ) := by
      funext q
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hM_eq]
    rw [map_sum, Finset.sum_div]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [map_smul, smul_eq_mul]
    dsimp only [a]
    ring
  let g : Fin d → LipZeroFun := fun i => ∑ j : Fin r, a (i, j) • f j
  let S : ℝ := ∑ i : Fin d, (b i : ZDual).toFun (g i)
  have hS_gt : 1 < S := by
    have h1 : 1 < L M₀ / u := (one_lt_div hu_pos).mpr huM₀
    rw [hL_eq M₀, Fintype.sum_prod_type] at h1
    have hS_eq : S = ∑ i : Fin d, ∑ j : Fin r, a (i, j) * M₀ (i, j) := by
      dsimp only [S, g, M₀]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [zDual_map_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      exact (b i : ZDual).map_smul (a (i, j)) (f j)
    linarith
  have hop_le : ∀ c : Fin d → (Square →₀ ℝ),
      (∀ α : Fin d → ℝ, zNorm (∑ i, α i • evalZDual (c i)) ≤ ‖∑ i, α i • (b i : ZDual)‖) →
      ∑ i : Fin d, (evalZDual (c i)).toFun (g i) ≤ 1 := by
    intro c hc
    let M : Fin d × Fin r → ℝ := fun p => (evalZDual (c p.1)).toFun (f p.2)
    have hMC : M ∈ C := ⟨c, hc, fun _ _ => rfl⟩
    have hlt : L M < u := hLu M (subset_closure hMC)
    have hdiv : L M / u ≤ 1 := le_of_lt ((div_lt_one hu_pos).mpr hlt)
    rw [hL_eq M, Fintype.sum_prod_type] at hdiv
    have heq : ∑ i : Fin d, (evalZDual (c i)).toFun (g i) =
        ∑ i : Fin d, ∑ j : Fin r, a (i, j) * M (i, j) := by
      dsimp only [g, M]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [zDual_map_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      exact (evalZDual (c i)).map_smul (a (i, j)) (f j)
    linarith
  let θ : ℝ := (S - 1) / (2 * S)
  have hθ_pos : 0 < θ := div_pos (by linarith) (by linarith)
  have hθ_lt1 : θ < 1 := by
    dsimp only [θ]
    rw [div_lt_one (by linarith)]
    linarith
  have h1θ_pos : 0 < 1 - θ := by linarith
  have hinv_lt_S : (1 - θ)⁻¹ < S := by
    rw [inv_lt_iff_one_lt_mul₀ h1θ_pos]
    have hcalc : S * (1 - θ) = (S + 1) / 2 := by
      dsimp only [θ]
      field_simp
      ring
    linarith
  obtain ⟨N, hN, w, hwB, hwnet⟩ :=
    exists_finite_net (isCompact_closedBall (0 : E) 1) ⟨0, Metric.mem_closedBall_self zero_le_one⟩ hθ_pos
  have hneN : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  let α : Fin N → Fin d → ℝ := fun m i => b.repr (w m) i
  have hbound : ∀ c : Fin d → (Square →₀ ℝ),
      ∑ i, (evalZDual (c i)).toFun (g i) ≤
        (1 - θ)⁻¹ * Finset.univ.sup' hneN (fun m => zNorm (evalZDual (∑ i, α m i • c i))) := by
    intro c
    let K : ℝ := (1 - θ)⁻¹ * Finset.univ.sup' hneN (fun m => zNorm (evalZDual (∑ i, α m i • c i)))
    have hK_nonneg : 0 ≤ K := by
      apply mul_nonneg (inv_nonneg.mpr (le_of_lt h1θ_pos))
      exact le_trans (zNorm_nonneg _)
        (Finset.le_sup' (fun m => zNorm (evalZDual (∑ i, α m i • c i))) (Finset.mem_univ ⟨0, hN⟩))
    have hop := opNorm_le_net_bound hN b w hθ_lt1 hwnet c
    change ∑ i, (evalZDual (c i)).toFun (g i) ≤ K
    by_cases hK0 : K = 0
    · rw [hK0]
      by_contra hgt
      push Not at hgt
      let t : ℝ := 2 / (∑ i, (evalZDual (c i)).toFun (g i))
      have ht_pos : 0 < t := div_pos (by norm_num) hgt
      have htc : ∀ β : Fin d → ℝ,
          zNorm (∑ i, β i • evalZDual (t • c i)) ≤ ‖∑ i, β i • (b i : ZDual)‖ := by
        intro β
        have h1 : ∑ i, β i • evalZDual (t • c i) = t • (∑ i, β i • evalZDual (c i)) := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [map_smul, smul_comm (β i) t]
        rw [h1, zNorm_smul, abs_of_pos ht_pos]
        have hβ := hop β
        change zNorm (∑ i, β i • evalZDual (c i)) ≤ K * ‖∑ i, β i • (b i : ZDual)‖ at hβ
        rw [hK0, zero_mul] at hβ
        have hz0 : zNorm (∑ i, β i • evalZDual (c i)) = 0 := le_antisymm hβ (zNorm_nonneg _)
        rw [hz0, mul_zero]
        exact norm_nonneg _
      have hle1 := hop_le (fun i => t • c i) htc
      have hsum_t : ∑ i, (evalZDual (t • c i)).toFun (g i) =
          t * ∑ i, (evalZDual (c i)).toFun (g i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [map_smul]; rfl
      rw [hsum_t] at hle1
      have ht2 : t * ∑ i, (evalZDual (c i)).toFun (g i) = 2 := by
        dsimp only [t]; field_simp
      linarith
    · have hK_pos : 0 < K := lt_of_le_of_ne hK_nonneg (Ne.symm hK0)
      have hkc : ∀ β : Fin d → ℝ,
          zNorm (∑ i, β i • evalZDual (K⁻¹ • c i)) ≤ ‖∑ i, β i • (b i : ZDual)‖ := by
        intro β
        have h1 : ∑ i, β i • evalZDual (K⁻¹ • c i) = K⁻¹ • (∑ i, β i • evalZDual (c i)) := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [map_smul, smul_comm (β i) K⁻¹]
        rw [h1, zNorm_smul, abs_inv, abs_of_pos hK_pos, inv_mul_le_iff₀ hK_pos]
        exact hop β
      have hle1 := hop_le (fun i => K⁻¹ • c i) hkc
      have hsum_k : ∑ i, (evalZDual (K⁻¹ • c i)).toFun (g i) =
          K⁻¹ * ∑ i, (evalZDual (c i)).toFun (g i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [map_smul]; rfl
      rw [hsum_k, inv_mul_le_iff₀ hK_pos] at hle1
      linarith
  obtain ⟨h, hg_eq, hlip_sum⟩ :=
    exists_lipFuns_of_le_sublinear hN α g (inv_nonneg.mpr (le_of_lt h1θ_pos)) hbound
  have hS_le : S ≤ (1 - θ)⁻¹ := by
    calc S = ∑ i : Fin d, (b i : ZDual).toFun (∑ m : Fin N, α m i • h m) := by
          dsimp only [S]
          refine Finset.sum_congr rfl (fun i _ => by rw [hg_eq i])
      _ = ∑ i : Fin d, ∑ m : Fin N, α m i * (b i : ZDual).toFun (h m) := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [zDual_map_sum]
          refine Finset.sum_congr rfl (fun m _ => (b i : ZDual).map_smul (α m i) (h m))
      _ = ∑ m : Fin N, ∑ i : Fin d, α m i * (b i : ZDual).toFun (h m) := Finset.sum_comm
      _ = ∑ m : Fin N, ((w m : E) : ZDual).toFun (h m) := by
          refine Finset.sum_congr rfl (fun m _ => ?_)
          have hwm : w m = ∑ i : Fin d, α m i • b i := (b.sum_repr (w m)).symm
          have hwmZ : ((w m : E) : ZDual) = ∑ i : Fin d, α m i • (b i : ZDual) := by
            conv_lhs => rw [hwm]
            simp
          rw [hwmZ, zDual_sum_toFun]
          rfl
      _ ≤ ∑ m : Fin N, zNorm ((w m : E) : ZDual) * lipNorm (h m) := by
          refine Finset.sum_le_sum (fun m _ => ?_)
          exact le_trans (le_abs_self _) (abs_zDual_le _ _)
      _ ≤ ∑ m : Fin N, 1 * lipNorm (h m) := by
          refine Finset.sum_le_sum (fun m _ => mul_le_mul_of_nonneg_right ?_ (lipNorm_nonneg _))
          have hwm := hwB m
          rw [Metric.mem_closedBall, dist_zero_right] at hwm
          exact hwm
      _ = ∑ m : Fin N, lipNorm (h m) := by simp
      _ ≤ (1 - θ)⁻¹ := hlip_sum
  linarith

lemma exists_local_reflexivity_map (E : Submodule ℝ ZDual) [FiniteDimensional ℝ E]
    (hpos : 0 < Module.finrank ℝ E) {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : E →ₗ[ℝ] (Square →₀ ℝ), ∀ v : E,
      ‖(v : ZDual)‖ ≤ zNorm (evalZDual (ψ v)) ∧
      zNorm (evalZDual (ψ v)) ≤ (1 + ε) * ‖(v : ZDual)‖ := by
  let d : ℕ := Module.finrank ℝ E
  let b : Module.Basis (Fin d) ℝ E := Module.finBasis ℝ E
  let δ : ℝ := min (1 / 2) (ε / (2 * (1 + ε)))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hε (by linarith))
  have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_le_eps : δ ≤ ε / (2 * (1 + ε)) := min_le_right _ _
  have h1δ_pos : 0 < 1 - δ := by linarith
  obtain ⟨r, hr, f, hf_lip, hnorming⟩ := exists_norming_lipFuns E hpos (by linarith : 0 < δ / 2)
  let eL : E →L[ℝ] (Fin d → ℝ) := b.equivFun.toLinearMap.toContinuousLinearMap
  let η : ℝ := δ / (2 * ((d : ℝ) * ‖eL‖ + 1))
  have hη_pos : 0 < η := div_pos hδ_pos (by
    have : 0 ≤ (d : ℝ) * ‖eL‖ := mul_nonneg (Nat.cast_nonneg d) (ContinuousLinearMap.opNorm_nonneg eL)
    linarith)
  have hcl := local_reflexivity_closure b f
  obtain ⟨M, ⟨c, hc_op, hM_eq⟩, hM_dist⟩ := Metric.mem_closure_iff.mp hcl η hη_pos
  let ψ₀ : E →ₗ[ℝ] (Square →₀ ℝ) :=
    { toFun := fun v => ∑ i, b.repr v i • c i
      map_add' := fun v₁ v₂ => by simp [map_add, add_smul, Finset.sum_add_distrib]
      map_smul' := fun s v => by simp [map_smul, mul_smul, Finset.smul_sum] }
  refine ⟨(1 - δ)⁻¹ • ψ₀, fun v => ?_⟩
  have hψ₀_upper : zNorm (evalZDual (ψ₀ v)) ≤ ‖(v : ZDual)‖ := by
    have hsum : evalZDual (ψ₀ v) = ∑ i, b.repr v i • evalZDual (c i) := by
      change evalZDual (∑ i, b.repr v i • c i) = _
      rw [map_sum]
      refine Finset.sum_congr rfl (fun i _ => map_smul evalZDual _ _)
    rw [hsum]
    have hv_eq : (v : ZDual) = ∑ i, b.repr v i • (b i : ZDual) := by
      have h := congrArg Subtype.val (b.sum_repr v).symm
      simp only [Submodule.coe_sum, Submodule.coe_smul] at h
      exact h
    rw [hv_eq]
    exact hc_op (fun i => b.repr v i)
  have hψ₀_lower : (1 - δ) * ‖(v : ZDual)‖ ≤ zNorm (evalZDual (ψ₀ v)) := by
    obtain ⟨j, hj⟩ := hnorming v
    have hdiff : |(v : ZDual).toFun (f j) - (evalZDual (ψ₀ v)).toFun (f j)| ≤ (δ / 2) * ‖(v : ZDual)‖ := by
      have hv_eq : (v : ZDual) = ∑ i, b.repr v i • (b i : ZDual) := by
        have h := congrArg Subtype.val (b.sum_repr v).symm
        simp only [Submodule.coe_sum, Submodule.coe_smul] at h
        exact h
      have hψ_eq : evalZDual (ψ₀ v) = ∑ i, b.repr v i • evalZDual (c i) := by
        change evalZDual (∑ i, b.repr v i • c i) = _
        rw [map_sum]
        refine Finset.sum_congr rfl (fun i _ => map_smul evalZDual _ _)
      have hsub_eq : (v : ZDual).toFun (f j) - (evalZDual (ψ₀ v)).toFun (f j) =
          ∑ i : Fin d, b.repr v i * ((b i : ZDual).toFun (f j) - (evalZDual (c i)).toFun (f j)) := by
        rw [hv_eq, hψ_eq, zDual_sum_toFun, zDual_sum_toFun, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        change b.repr v i * (b i : ZDual).toFun (f j) - b.repr v i * (evalZDual (c i)).toFun (f j) = _
        ring
      rw [hsub_eq]
      calc |∑ i : Fin d, b.repr v i * ((b i : ZDual).toFun (f j) - (evalZDual (c i)).toFun (f j))|
          ≤ ∑ i : Fin d, |b.repr v i * ((b i : ZDual).toFun (f j) - (evalZDual (c i)).toFun (f j))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i : Fin d, |b.repr v i| * |(b i : ZDual).toFun (f j) - (evalZDual (c i)).toFun (f j)| := by
            refine Finset.sum_congr rfl (fun i _ => abs_mul _ _)
        _ ≤ ∑ i : Fin d, (‖eL‖ * ‖(v : ZDual)‖) * η := by
            refine Finset.sum_le_sum (fun i _ => mul_le_mul ?_ ?_ (abs_nonneg _)
              (mul_nonneg (ContinuousLinearMap.opNorm_nonneg eL) (norm_nonneg _)))
            · have hi : |b.repr v i| ≤ ‖eL v‖ := by
                simpa [eL, Real.norm_eq_abs] using norm_le_pi_norm (eL v) i
              exact le_trans hi (eL.le_opNorm v)
            · have hd_ij : dist ((b i : ZDual).toFun (f j)) (M (i, j)) < η :=
                lt_of_le_of_lt
                  (dist_le_pi_dist (fun p : Fin d × Fin r => (b p.1 : ZDual).toFun (f p.2)) M (i, j))
                  hM_dist
              rw [hM_eq i j, Real.dist_eq] at hd_ij
              exact le_of_lt hd_ij
        _ = (d : ℝ) * ‖eL‖ * η * ‖(v : ZDual)‖ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        _ ≤ (δ / 2) * ‖(v : ZDual)‖ := by
            apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
            have hden : 0 < 2 * ((d : ℝ) * ‖eL‖ + 1) := by
              have : 0 ≤ (d : ℝ) * ‖eL‖ :=
                mul_nonneg (Nat.cast_nonneg d) (ContinuousLinearMap.opNorm_nonneg eL)
              linarith
            dsimp only [η]
            rw [mul_div_assoc', div_le_iff₀ hden]
            nlinarith [ContinuousLinearMap.opNorm_nonneg eL]
    have htri := abs_sub_abs_le_abs_sub ((v : ZDual).toFun (f j)) ((evalZDual (ψ₀ v)).toFun (f j))
    have hle_z : |(evalZDual (ψ₀ v)).toFun (f j)| ≤ zNorm (evalZDual (ψ₀ v)) := by
      calc |(evalZDual (ψ₀ v)).toFun (f j)| ≤ zNorm (evalZDual (ψ₀ v)) * lipNorm (f j) :=
            abs_zDual_le _ _
        _ ≤ zNorm (evalZDual (ψ₀ v)) * 1 :=
            mul_le_mul_of_nonneg_left (hf_lip j) (zNorm_nonneg _)
        _ = zNorm (evalZDual (ψ₀ v)) := mul_one _
    linarith
  have hscale : zNorm (evalZDual (((1 - δ)⁻¹ • ψ₀) v)) = (1 - δ)⁻¹ * zNorm (evalZDual (ψ₀ v)) := by
    change zNorm (evalZDual ((1 - δ)⁻¹ • ψ₀ v)) = _
    rw [map_smul, zNorm_smul, abs_inv, abs_of_pos h1δ_pos]
  rw [hscale]
  constructor
  · rw [← div_eq_inv_mul, le_div_iff₀ h1δ_pos]
    linarith
  · have hinv_le : (1 - δ)⁻¹ ≤ 1 + ε := by
      rw [inv_le_iff_one_le_mul₀ h1δ_pos]
      have h1 : δ * (1 + ε) ≤ ε / 2 := by
        have := mul_le_mul_of_nonneg_right hδ_le_eps (by linarith : 0 ≤ 1 + ε)
        have h2 : ε / (2 * (1 + ε)) * (1 + ε) = ε / 2 := by field_simp
        linarith
      nlinarith
    calc (1 - δ)⁻¹ * zNorm (evalZDual (ψ₀ v))
        ≤ (1 - δ)⁻¹ * ‖(v : ZDual)‖ :=
          mul_le_mul_of_nonneg_left hψ₀_upper (inv_nonneg.mpr (le_of_lt h1δ_pos))
      _ ≤ (1 + ε) * ‖(v : ZDual)‖ :=
          mul_le_mul_of_nonneg_right hinv_le (norm_nonneg _)

/-!
## Part 3: Exact isometry from finite subsets of (Square →₀ ℝ) to ProbW1
-/

def projCoord (t : ℝ) : ℝ := max 0 (min 1 t)

lemma projCoord_mem (t : ℝ) : projCoord t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

lemma projCoord_of_mem {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : projCoord t = t := by
  dsimp only [projCoord]
  rw [min_eq_right ht.2, max_eq_right ht.1]

lemma abs_projCoord_sub_le (a b : ℝ) : |projCoord a - projCoord b| ≤ |a - b| := by
  have hmax : ∀ u v : ℝ, |max 0 u - max 0 v| ≤ |u - v| := by
    intro u v
    rw [max_def, max_def, abs_le]
    split_ifs <;> constructor <;> linarith [le_abs_self (u - v), neg_le_abs (u - v)]
  have hmin : ∀ u v : ℝ, |min 1 u - min 1 v| ≤ |u - v| := by
    intro u v
    rw [min_def, min_def, abs_le]
    split_ifs <;> constructor <;> linarith [le_abs_self (u - v), neg_le_abs (u - v)]
  exact le_trans (hmax (min 1 a) (min 1 b)) (hmin a b)

def projSquare (z : EuclideanSpace ℝ (Fin 2)) : Square :=
  ⟨WithLp.toLp 2 (fun i => projCoord (z i)), fun i => projCoord_mem (z i)⟩

lemma projSquare_of_mem (p : Square) : projSquare p.1 = p := by
  apply Subtype.ext
  ext i
  exact projCoord_of_mem (p.2 i)

lemma lipschitzWith_projSquare : LipschitzWith 1 projSquare := by
  refine LipschitzWith.of_dist_le_mul (fun x y => ?_)
  rw [NNReal.coe_one, one_mul]
  change ‖(projSquare x).1 - (projSquare y).1‖ ≤ ‖x - y‖
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  refine Finset.sum_le_sum (fun i _ => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_le_sq]
  simpa [projSquare, abs_abs] using abs_projCoord_sub_le (x i) (y i)

def finProbW1 (S : Finset Square) (a : Square → ℝ) (M : ℝ)
    (ha : ∀ p ∈ S, 0 ≤ a p) (hsum : ∑ p ∈ S, a p = 1) : ProbW1 where
  measure := ∑ p ∈ S, ENNReal.ofReal (a p) • Measure.dirac (M • p.1)
  isProbability := by
    refine ⟨?_⟩
    simp only [Measure.finsetSum_apply, Measure.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg ha, hsum, ENNReal.ofReal_one]
  firstMoment := by
    rw [lintegral_finsetSum_measure]
    refine ENNReal.sum_lt_top.mpr (fun p _ => ?_)
    rw [lintegral_smul_measure, lintegral_dirac]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

lemma integral_finProbW1 (S : Finset Square) (a : Square → ℝ) (M : ℝ)
    (ha : ∀ p ∈ S, 0 ≤ a p) (hsum : ∑ p ∈ S, a p = 1)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    ∫ x, f x ∂(finProbW1 S a M ha hsum).measure = ∑ p ∈ S, a p * f (M • p.1) := by
  change ∫ x, f x ∂(∑ p ∈ S, ENNReal.ofReal (a p) • Measure.dirac (M • p.1)) = _
  rw [integral_finsetSum_measure]
  · refine Finset.sum_congr rfl (fun p hp => ?_)
    rw [integral_smul_measure, integral_dirac, smul_eq_mul, ENNReal.toReal_ofReal (ha p hp)]
  · intro p _
    exact (integrable_dirac enorm_lt_top).smul_measure ENNReal.ofReal_ne_top

lemma exists_isometry_to_probW1 (F : Finset ZDual) (c : ZDual → (Square →₀ ℝ)) :
    ∃ φ : ZDual → ProbW1, ∀ x ∈ F, ∀ y ∈ F,
      w1Dist (φ x) (φ y) = zDist (evalZDual (c x)) (evalZDual (c y)) := by
  classical
  let c' : ZDual → (Square →₀ ℝ) := fun x =>
    c x - (∑ p ∈ (c x).support, (c x) p) • Finsupp.single squareZero 1
  have hc'_eval : ∀ x, evalZDual (c' x) = evalZDual (c x) := by
    intro x
    dsimp only [c']
    rw [map_sub, map_smul, evalZDual_single_squareZero, smul_zero, sub_zero]
  let S : Finset Square := insert squareZero (F.biUnion (fun x => (c x).support))
  have hc'_supp : ∀ x ∈ F, (c' x).support ⊆ S := by
    intro x hx p hp
    by_cases hp0 : p = squareZero
    · exact hp0 ▸ Finset.mem_insert_self _ _
    · apply Finset.mem_insert_of_mem
      apply Finset.mem_biUnion.mpr
      refine ⟨x, hx, ?_⟩
      rw [Finsupp.mem_support_iff] at hp ⊢
      intro h0
      apply hp
      simp [c', h0]
      exact Finsupp.single_eq_of_ne hp0
  have hc'_sum : ∀ x ∈ F, ∑ p ∈ S, (c' x) p = 0 := by
    intro x hx
    have hcx_sub : (c x).support ⊆ S := fun p hp =>
      Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨x, hx, hp⟩)
    have h1 : ∑ p ∈ S, (c' x) p =
        ∑ p ∈ S, (c x) p - (∑ q ∈ (c x).support, (c x) q) * ∑ p ∈ S, (Finsupp.single squareZero (1 : ℝ)) p := by
      simp only [c', Finsupp.coe_sub, Finsupp.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_sub_distrib, Finset.mul_sum]
    rw [h1]
    have h2 : ∑ p ∈ S, (c x) p = ∑ p ∈ (c x).support, (c x) p :=
      (Finset.sum_subset hcx_sub (fun p _ hp => Finsupp.notMem_support_iff.mp hp)).symm
    have h3 : ∑ p ∈ S, (Finsupp.single squareZero (1 : ℝ)) p = 1 := by
      rw [Finset.sum_eq_single squareZero]
      · simp
      · intro p _ hp; exact Finsupp.single_eq_of_ne hp
      · intro h0; exact absurd (Finset.mem_insert_self _ _) h0
    rw [h2, h3, mul_one, sub_self]
  let w : Square → ℝ := fun p => (if p = squareZero then 1 else 0) + ∑ x ∈ F, |(c' x) p|
  have hw_nonneg : ∀ p, 0 ≤ w p := by
    intro p
    dsimp only [w]
    have h1 : (0 : ℝ) ≤ if p = squareZero then 1 else 0 := by split_ifs <;> norm_num
    have h2 : 0 ≤ ∑ x ∈ F, |(c' x) p| := Finset.sum_nonneg (fun x _ => abs_nonneg _)
    linarith
  let M : ℝ := ∑ p ∈ S, w p
  have hM_pos : 0 < M := by
    have hsq : w squareZero ≤ M :=
      Finset.single_le_sum (fun p _ => hw_nonneg p) (Finset.mem_insert_self _ _)
    have hw0 : 1 ≤ w squareZero := by
      dsimp only [w]
      have : 0 ≤ ∑ x ∈ F, |(c' x) squareZero| := Finset.sum_nonneg (fun x _ => abs_nonneg _)
      simp; linarith
    linarith
  let a : ZDual → Square → ℝ := fun x p => (w p + (c' x) p) / M
  have ha_nonneg : ∀ x ∈ F, ∀ p ∈ S, 0 ≤ a x p := by
    intro x hx p _
    apply div_nonneg _ (le_of_lt hM_pos)
    have hle : |(c' x) p| ≤ w p := by
      dsimp only [w]
      have h1 : (0 : ℝ) ≤ if p = squareZero then 1 else 0 := by split_ifs <;> norm_num
      have h2 : |(c' x) p| ≤ ∑ y ∈ F, |(c' y) p| :=
        Finset.single_le_sum (f := fun y => |(c' y) p|) (fun y _ => abs_nonneg _) hx
      linarith
    have := neg_abs_le ((c' x) p)
    linarith
  have ha_sum : ∀ x ∈ F, ∑ p ∈ S, a x p = 1 := by
    intro x hx
    dsimp only [a]
    rw [← Finset.sum_div, Finset.sum_add_distrib, hc'_sum x hx, add_zero]
    exact div_self (ne_of_gt hM_pos)
  let baseProb : ProbW1 :=
    finProbW1 {squareZero} (fun _ => 1) 1 (fun _ _ => zero_le_one) (by simp)
  let φ : ZDual → ProbW1 := fun x =>
    if hx : x ∈ F then finProbW1 S (a x) M (ha_nonneg x hx) (ha_sum x hx) else baseProb
  refine ⟨φ, fun x hx y hy => ?_⟩
  have hdiff_int : ∀ f : EuclideanSpace ℝ (Fin 2) → ℝ,
      ∫ z, f z ∂(φ x).measure - ∫ z, f z ∂(φ y).measure =
        ∑ p ∈ S, ((c' x) p - (c' y) p) * ((f (M • p.1) - f 0) / M) := by
    intro f
    simp only [φ, dif_pos hx, dif_pos hy]
    rw [integral_finProbW1, integral_finProbW1, ← Finset.sum_sub_distrib]
    have hsub0 : ∑ p ∈ S, ((c' x) p - (c' y) p) * (f 0 / M) = 0 := by
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, hc'_sum x hx, hc'_sum y hy, sub_self, zero_mul]
    have hcalc : ∑ p ∈ S, (a x p * f (M • p.1) - a y p * f (M • p.1)) =
        ∑ p ∈ S, ((c' x) p - (c' y) p) * (f (M • p.1) / M) := by
      refine Finset.sum_congr rfl (fun p _ => ?_)
      dsimp only [a]; ring
    rw [hcalc]
    have hsub : ∑ p ∈ S, ((c' x) p - (c' y) p) * ((f (M • p.1) - f 0) / M) =
        ∑ p ∈ S, ((c' x) p - (c' y) p) * (f (M • p.1) / M) -
        ∑ p ∈ S, ((c' x) p - (c' y) p) * (f 0 / M) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun p _ => by ring)
    linarith
  have heval_sum : ∀ g : LipZeroFun,
      (evalZDual (c x) - evalZDual (c y)).toFun g = ∑ p ∈ S, ((c' x) p - (c' y) p) * g.toFun p := by
    intro g
    rw [← hc'_eval x, ← hc'_eval y]
    change (evalZDual (c' x)).toFun g - (evalZDual (c' y)).toFun g = _
    rw [evalZDual_toFun, evalZDual_toFun, Finsupp.sum, Finsupp.sum]
    have hxS : ∑ p ∈ (c' x).support, (c' x) p * g.toFun p = ∑ p ∈ S, (c' x) p * g.toFun p :=
      Finset.sum_subset (hc'_supp x hx) (fun p _ hp => by simp [Finsupp.notMem_support_iff.mp hp])
    have hyS : ∑ p ∈ (c' y).support, (c' y) p * g.toFun p = ∑ p ∈ S, (c' y) p * g.toFun p :=
      Finset.sum_subset (hc'_supp y hy) (fun p _ hp => by simp [Finsupp.notMem_support_iff.mp hp])
    rw [hxS, hyS, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun p _ => by ring)
  have hupper_each : ∀ f : EuclideanSpace ℝ (Fin 2) → ℝ, LipschitzWith 1 f →
      |∫ z, f z ∂(φ x).measure - ∫ z, f z ∂(φ y).measure| ≤
        zDist (evalZDual (c x)) (evalZDual (c y)) := by
    intro f hf
    let ftilde : LipZeroFun :=
      { toFun := fun p => (f (M • p.1) - f 0) / M
        lipschitz := by
          refine ⟨1, LipschitzWith.of_dist_le_mul (fun p q => ?_)⟩
          rw [NNReal.coe_one, one_mul, Real.dist_eq]
          have hsub : (f (M • p.1) - f 0) / M - (f (M • q.1) - f 0) / M =
              (f (M • p.1) - f (M • q.1)) / M := by ring
          rw [hsub, abs_div, abs_of_pos hM_pos, div_le_iff₀ hM_pos]
          have hlip := hf.dist_le_mul (M • p.1) (M • q.1)
          rw [NNReal.coe_one, one_mul, Real.dist_eq] at hlip
          have hdist : dist (M • p.1) (M • q.1) = dist p q * M := by
            rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hM_pos,
              ← dist_eq_norm, mul_comm]
            rfl
          linarith
        vanishes := by
          have h0 : M • squareZero.1 = 0 := by simp [squareZero]
          rw [h0, sub_self, zero_div] }
    have hlip1 : lipNorm ftilde ≤ 1 := by
      have h1 : LipschitzWith 1 ftilde.toFun := by
        refine LipschitzWith.of_dist_le_mul (fun p q => ?_)
        rw [NNReal.coe_one, one_mul, Real.dist_eq]
        have hsub : (f (M • p.1) - f 0) / M - (f (M • q.1) - f 0) / M =
            (f (M • p.1) - f (M • q.1)) / M := by ring
        change |(f (M • p.1) - f 0) / M - (f (M • q.1) - f 0) / M| ≤ dist p q
        rw [hsub, abs_div, abs_of_pos hM_pos, div_le_iff₀ hM_pos]
        have hlip := hf.dist_le_mul (M • p.1) (M • q.1)
        rw [NNReal.coe_one, one_mul, Real.dist_eq] at hlip
        have hdist : dist (M • p.1) (M • q.1) = dist p q * M := by
          rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hM_pos,
            ← dist_eq_norm, mul_comm]
          rfl
        linarith
      simpa using lipNorm_le h1
    rw [hdiff_int f]
    have heq : ∑ p ∈ S, ((c' x) p - (c' y) p) * ((f (M • p.1) - f 0) / M) =
        (evalZDual (c x) - evalZDual (c y)).toFun ftilde := (heval_sum ftilde).symm
    rw [heq]
    exact le_csSup (zNorm_bddAbove _) ⟨ftilde, hlip1, rfl⟩
  have hw1_bdd : BddAbove {t : ℝ | ∃ f : EuclideanSpace ℝ (Fin 2) → ℝ, LipschitzWith 1 f ∧
      t = |∫ z, f z ∂(φ x).measure - ∫ z, f z ∂(φ y).measure|} :=
    ⟨zDist (evalZDual (c x)) (evalZDual (c y)), by rintro t ⟨f, hf, rfl⟩; exact hupper_each f hf⟩
  apply le_antisymm
  · apply csSup_le
    · refine ⟨0, fun _ => 0, (LipschitzWith.const 0).weaken zero_le_one, ?_⟩
      simp
    · rintro t ⟨f, hf, rfl⟩
      exact hupper_each f hf
  · apply zNorm_le_of_forall
    intro g hg
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun z => M * g.toFun (projSquare (M⁻¹ • z))
    have hf_lip : LipschitzWith 1 f := by
      refine LipschitzWith.of_dist_le_mul (fun z₁ z₂ => ?_)
      rw [NNReal.coe_one, one_mul, Real.dist_eq]
      dsimp only [f]
      rw [← mul_sub, abs_mul, abs_of_pos hM_pos, ← Real.dist_eq]
      calc M * dist (g.toFun (projSquare (M⁻¹ • z₁))) (g.toFun (projSquare (M⁻¹ • z₂)))
          ≤ M * (lipNorm g * dist (projSquare (M⁻¹ • z₁)) (projSquare (M⁻¹ • z₂))) :=
            mul_le_mul_of_nonneg_left (dist_le_lipNorm_mul_dist g _ _) (le_of_lt hM_pos)
        _ ≤ M * (1 * dist (M⁻¹ • z₁) (M⁻¹ • z₂)) := by
            apply mul_le_mul_of_nonneg_left _ (le_of_lt hM_pos)
            apply mul_le_mul hg _ dist_nonneg zero_le_one
            simpa using lipschitzWith_projSquare.dist_le_mul (M⁻¹ • z₁) (M⁻¹ • z₂)
        _ = M * (M⁻¹ * dist z₁ z₂) := by
            rw [one_mul, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
              abs_inv, abs_of_pos hM_pos, ← dist_eq_norm]
        _ = dist z₁ z₂ := by field_simp
    have hf_eval : ∫ z, f z ∂(φ x).measure - ∫ z, f z ∂(φ y).measure =
        (evalZDual (c x) - evalZDual (c y)).toFun g := by
      rw [hdiff_int f, heval_sum g]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      have hf0 : f 0 = 0 := by
        dsimp only [f]
        have h0 : projSquare (M⁻¹ • (0 : EuclideanSpace ℝ (Fin 2))) = squareZero := by
          rw [smul_zero]
          exact projSquare_of_mem squareZero
        rw [h0, g.vanishes, mul_zero]
      have hfp : f (M • p.1) = M * g.toFun p := by
        dsimp only [f]
        rw [inv_smul_smul₀ (ne_of_gt hM_pos), projSquare_of_mem p]
      rw [hfp, hf0, sub_zero, mul_div_cancel_left₀ _ (ne_of_gt hM_pos)]
    exact le_csSup hw1_bdd ⟨f, hf_lip, by rw [hf_eval]; rfl⟩

/-!
## Part 4: Main theorem
-/

theorem main_proof : ∀ (F : Finset ZDual) (ε : ℝ), 0 < ε →
    ∃ φ : ZDual → ProbW1, ∀ x ∈ F, ∀ y ∈ F,
      zDist x y ≤ w1Dist (φ x) (φ y) ∧ w1Dist (φ x) (φ y) ≤ (1 + ε) * zDist x y := by
  classical
  intro F ε hε
  let E : Submodule ℝ ZDual := Submodule.span ℝ (F : Set ZDual)
  have : FiniteDimensional ℝ E := FiniteDimensional.span_of_finite ℝ F.finite_toSet
  by_cases hdim : Module.finrank ℝ E = 0
  · let baseProb : ProbW1 :=
      finProbW1 {squareZero} (fun _ => 1) 1 (fun _ _ => zero_le_one) (by simp)
    refine ⟨fun _ => baseProb, fun x hx y hy => ?_⟩
    have hEbot : E = ⊥ := Submodule.finrank_eq_zero.mp hdim
    have hx0 : x = 0 := by
      have : x ∈ E := Submodule.subset_span hx
      rw [hEbot] at this
      exact this
    have hy0 : y = 0 := by
      have : y ∈ E := Submodule.subset_span hy
      rw [hEbot] at this
      exact this
    have hz0 : zDist x y = 0 := by
      rw [hx0, hy0]
      exact dist_self (0 : ZDual)
    have hw0 : w1Dist baseProb baseProb = 0 := by
      dsimp only [w1Dist]
      have hset : {y : ℝ | ∃ f : EuclideanSpace ℝ (Fin 2) → ℝ, LipschitzWith 1 f ∧
          y = |∫ z, f z ∂baseProb.measure - ∫ z, f z ∂baseProb.measure|} = {0} := by
        ext t
        simp only [Set.mem_ofPred_eq, sub_self, abs_zero, Set.mem_singleton_iff]
        constructor
        · rintro ⟨_, _, rfl⟩; rfl
        · rintro rfl; exact ⟨fun _ => 0, (LipschitzWith.const 0).weaken zero_le_one, rfl⟩
      rw [hset, csSup_singleton]
    rw [hz0, hw0]
    simp
  · have hpos : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero hdim
    obtain ⟨ψ, hψ⟩ := exists_local_reflexivity_map E hpos hε
    let c : ZDual → (Square →₀ ℝ) := fun x => if hx : x ∈ E then ψ ⟨x, hx⟩ else 0
    obtain ⟨φ, hφ⟩ := exists_isometry_to_probW1 F c
    refine ⟨φ, fun x hx y hy => ?_⟩
    rw [hφ x hx y hy]
    have hxE : x ∈ E := Submodule.subset_span hx
    have hyE : y ∈ E := Submodule.subset_span hy
    have hsubE : x - y ∈ E := E.sub_mem hxE hyE
    have hdiff : evalZDual (c x) - evalZDual (c y) = evalZDual (ψ ⟨x - y, hsubE⟩) := by
      simp only [c, dif_pos hxE, dif_pos hyE, ← map_sub]
      rfl
    have hzd : zDist (evalZDual (c x)) (evalZDual (c y)) = zNorm (evalZDual (ψ ⟨x - y, hsubE⟩)) := by
      change zNorm (evalZDual (c x) - evalZDual (c y)) = _
      rw [hdiff]
    rw [hzd]
    exact hψ ⟨x - y, hsubE⟩

end

end OMA.M383985

theorem OMA.solution : type_of% @OMA.S_mo_383985.main :=
  OMA.M383985.main_proof
