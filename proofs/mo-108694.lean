import OMAStatements.S_mo_108694

/-!
Complete resolution of MathOverflow #108694 ("questions about the Riemann-Lebesgue integral").

1. Part 1 (Question 1): Non-uniqueness without refinements in a general `T₀` real TVS.
   We construct the completion `V1` of the space `CFin` of locally constant functions on
   `ℕ → Bool` with the translation-invariant `L^{1/2}` metric `d(g, h) = ∫ |g - h|^{1/2}`.
   On the countable discrete measure space `Ω1 = Σ k : ℕ, Bool × (Fin (2 * (k + 1)) → Bool)`
   with `μ1 {⟨k, s, w⟩} = 4^{-(k+1)}`, the function
   `f1 ⟨k, true, w⟩ = 4^{k+1} • cyl (2*(k+1)) w`, `f1 ⟨k, false, w⟩ = -4^{k+1} • cyl (2*(k+1)) w`
   has BOTH `1` and `0` as no-refinement Riemann–Lebesgue integrals.

2. Part 2 (Question 3 for Question 1): Uniqueness without refinements ALWAYS holds in any
   locally convex `T₀` real TVS.
   We first prove uniqueness for `V = ℝ` using oscillation control and Fubini on the common
   refinement of two partitions, then upgrade to arbitrary locally convex `T₀` real TVSs via
   Hahn–Banach point separation (`geometric_hahn_banach_point_point`).

3. Part 3 (Question 2 & Question 3 for Question 2): Replacing unconditional convergence by
   "finite partial sums eventually lie in `U`" strictly enlarges the integral, even in a
   normed (hence locally convex `T₀`) space.
   We take `V3 = c₀₀ ⊂ ℓ¹(ℕ)` with the `ℓ¹` norm, `Ω3 = ℕ × ℝ` with
   `μ3 = ∑_n 2^{-(n+1)} (δ_n × volume|_{(0,1]})`, and `f3 (n, x) = (2x - 1) e_n` on `(0, 1]`.
   Then `HasFinSubRLIntegral μ3 f3 0` holds, while `HasRLIntegral μ3 f3 0` fails.
-/

namespace OMA.P108694

open OMA.S_mo_108694
open MeasureTheory Function
open scoped Topology ENNReal

/-! ### Part 1: Non-uniqueness without refinements in a `T₀` real TVS -/

section Part1

def DependsOn (g : (ℕ → Bool) → ℝ) (m : ℕ) : Prop :=
  ∀ ω₁ ω₂ : ℕ → Bool, (∀ i < m, ω₁ i = ω₂ i) → g ω₁ = g ω₂

lemma dependsOn_mono {g : (ℕ → Bool) → ℝ} {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) (h : DependsOn g m₁) :
    DependsOn g m₂ :=
  fun ω₁ ω₂ hω => h ω₁ ω₂ (fun i hi => hω i (lt_of_lt_of_le hi hle))

structure CFin where
  val : (ℕ → Bool) → ℝ
  prop : ∃ m : ℕ, DependsOn val m

lemma CFin.ext {a b : CFin} (h : a.val = b.val) : a = b := by
  cases a; cases b; simp only [CFin.mk.injEq]; exact h

instance : Zero CFin := ⟨⟨0, 0, fun _ _ _ => rfl⟩⟩

instance : Add CFin := ⟨fun g h => ⟨g.val + h.val, by
  rcases g.prop with ⟨m₁, h₁⟩
  rcases h.prop with ⟨m₂, h₂⟩
  refine ⟨max m₁ m₂, fun ω₁ ω₂ hω => ?_⟩
  simp only [Pi.add_apply]
  rw [dependsOn_mono (le_max_left m₁ m₂) h₁ ω₁ ω₂ hω,
    dependsOn_mono (le_max_right m₁ m₂) h₂ ω₁ ω₂ hω]⟩⟩

instance : Neg CFin := ⟨fun g => ⟨-g.val, by
  rcases g.prop with ⟨m, h⟩
  exact ⟨m, fun ω₁ ω₂ hω => by simp only [Pi.neg_apply]; rw [h ω₁ ω₂ hω]⟩⟩⟩

instance : Sub CFin := ⟨fun g h => ⟨g.val - h.val, by
  rcases g.prop with ⟨m₁, h₁⟩
  rcases h.prop with ⟨m₂, h₂⟩
  refine ⟨max m₁ m₂, fun ω₁ ω₂ hω => ?_⟩
  simp only [Pi.sub_apply]
  rw [dependsOn_mono (le_max_left m₁ m₂) h₁ ω₁ ω₂ hω,
    dependsOn_mono (le_max_right m₁ m₂) h₂ ω₁ ω₂ hω]⟩⟩

instance : SMul ℝ CFin := ⟨fun c g => ⟨c • g.val, by
  rcases g.prop with ⟨m, h⟩
  exact ⟨m, fun ω₁ ω₂ hω => by simp only [Pi.smul_apply, smul_eq_mul]; rw [h ω₁ ω₂ hω]⟩⟩⟩

instance : AddCommGroup CFin where
  add_assoc a b c := by apply CFin.ext; exact add_assoc a.val b.val c.val
  zero_add a := by apply CFin.ext; exact zero_add a.val
  add_zero a := by apply CFin.ext; exact add_zero a.val
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by apply CFin.ext; exact neg_add_cancel a.val
  add_comm a b := by apply CFin.ext; exact add_comm a.val b.val
  sub_eq_add_neg a b := by apply CFin.ext; exact sub_eq_add_neg a.val b.val

instance : Module ℝ CFin where
  one_smul a := by apply CFin.ext; exact one_smul ℝ a.val
  mul_smul r s a := by apply CFin.ext; exact mul_smul r s a.val
  smul_zero r := by apply CFin.ext; exact smul_zero r
  smul_add r a b := by apply CFin.ext; exact smul_add r a.val b.val
  add_smul r s a := by apply CFin.ext; exact add_smul r s a.val
  zero_smul a := by apply CFin.ext; exact zero_smul ℝ a.val

def CFin.evalHom (ω : ℕ → Bool) : CFin →+ ℝ where
  toFun g := g.val ω
  map_zero' := rfl
  map_add' _ _ := rfl

def pad (m : ℕ) (w : Fin m → Bool) : ℕ → Bool :=
  fun i => if h : i < m then w ⟨i, h⟩ else false

noncomputable def phiAt (g : (ℕ → Bool) → ℝ) (m : ℕ) : ℝ :=
  (∑ w : Fin m → Bool, Real.sqrt |g (pad m w)|) / ((2 : ℝ) ^ m)

lemma phiAt_succ {g : (ℕ → Bool) → ℝ} {m : ℕ} (h : DependsOn g m) :
    phiAt g (m + 1) = phiAt g m := by
  unfold phiAt
  let e : (Fin (m + 1) → Bool) ≃ (Fin m → Bool) × Bool :=
    { toFun := fun w => (fun i => w i.castSucc, w (Fin.last m))
      invFun := fun p => Fin.snoc p.1 p.2
      left_inv := fun w => by
        ext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp [Fin.snoc]
        · simp [Fin.snoc]
      right_inv := fun ⟨v, b⟩ => by
        ext i
        · simp [Fin.snoc]
        · simp [Fin.snoc] }
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  have hterm : ∀ (v : Fin m → Bool) (b : Bool),
      g (pad (m + 1) (e.symm (v, b))) = g (pad m v) := by
    intro v b
    apply h
    intro i hi
    have hi1 : i < m + 1 := Nat.lt_succ_of_lt hi
    simp only [pad, dif_pos hi1, dif_pos hi, e, Equiv.coe_fn_symm_mk]
    simp [Fin.snoc, hi]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul,
    Nat.cast_ofNat, ← Finset.mul_sum, pow_succ]
  have h2 : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
  field_simp

lemma phiAt_eq_of_le {g : (ℕ → Bool) → ℝ} {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) (h : DependsOn g m₁) :
    phiAt g m₂ = phiAt g m₁ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, phiAt_succ (dependsOn_mono (Nat.le_add_right m₁ k) h), ih]

noncomputable def phi (g : CFin) : ℝ := phiAt g.val g.prop.choose

lemma phi_eq {g : CFin} {m : ℕ} (h : DependsOn g.val m) : phi g = phiAt g.val m := by
  have h1 := phiAt_eq_of_le (le_max_left g.prop.choose m) g.prop.choose_spec
  have h2 := phiAt_eq_of_le (le_max_right g.prop.choose m) h
  exact h1.symm.trans h2

lemma phi_zero : phi 0 = 0 := by
  rw [phi_eq (m := 0) (fun _ _ _ => rfl)]
  change phiAt 0 0 = 0
  simp [phiAt]

lemma phi_eq_zero_iff (g : CFin) : phi g = 0 ↔ g = 0 := by
  constructor
  · intro h0
    set m := g.prop.choose
    have hm : DependsOn g.val m := g.prop.choose_spec
    rw [phi_eq hm, phiAt, div_eq_zero_iff] at h0
    have hsum : ∑ w : Fin m → Bool, Real.sqrt |g.val (pad m w)| = 0 :=
      h0.resolve_right (pow_ne_zero m (by norm_num))
    have hall : ∀ w : Fin m → Bool, Real.sqrt |g.val (pad m w)| = 0 := fun w =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Real.sqrt_nonneg _)).mp hsum w
        (Finset.mem_univ w)
    apply CFin.ext
    funext ω
    let w : Fin m → Bool := fun i => ω i.1
    have hω : g.val ω = g.val (pad m w) := hm ω (pad m w) (fun i hi => by simp [pad, hi, w])
    rw [hω]
    have hw := hall w
    rw [Real.sqrt_eq_zero (abs_nonneg _), abs_eq_zero] at hw
    exact hw
  · rintro rfl; exact phi_zero

lemma phi_neg (g : CFin) : phi (-g) = phi g := by
  set m := g.prop.choose
  have hm : DependsOn g.val m := g.prop.choose_spec
  have hneg : DependsOn (-g).val m := fun ω₁ ω₂ hω => by
    change -(g.val ω₁) = -(g.val ω₂); rw [hm ω₁ ω₂ hω]
  rw [phi_eq hneg, phi_eq hm]
  unfold phiAt
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  change Real.sqrt |-(g.val (pad m w))| = Real.sqrt |g.val (pad m w)|
  rw [abs_neg]

lemma sqrt_abs_add_le (a b : ℝ) : Real.sqrt |a + b| ≤ Real.sqrt |a| + Real.sqrt |b| := by
  have h1 : |a + b| ≤ |a| + |b| := abs_add_le a b
  have h2 : Real.sqrt |a + b| ≤ Real.sqrt (|a| + |b|) := Real.sqrt_le_sqrt h1
  have h3 : Real.sqrt (|a| + |b|) ≤ Real.sqrt |a| + Real.sqrt |b| := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have ha : (Real.sqrt |a|) ^ 2 = |a| := Real.sq_sqrt (abs_nonneg a)
    have hb : (Real.sqrt |b|) ^ 2 = |b| := Real.sq_sqrt (abs_nonneg b)
    nlinarith [Real.sqrt_nonneg |a|, Real.sqrt_nonneg |b|]
  exact h2.trans h3

lemma phi_add_le (g h : CFin) : phi (g + h) ≤ phi g + phi h := by
  set m := max g.prop.choose h.prop.choose
  have hg : DependsOn g.val m := dependsOn_mono (le_max_left _ _) g.prop.choose_spec
  have hh : DependsOn h.val m := dependsOn_mono (le_max_right _ _) h.prop.choose_spec
  have hgh : DependsOn (g + h).val m := fun ω₁ ω₂ hω => by
    change g.val ω₁ + h.val ω₁ = g.val ω₂ + h.val ω₂
    rw [hg ω₁ ω₂ hω, hh ω₁ ω₂ hω]
  rw [phi_eq hgh, phi_eq hg, phi_eq hh]
  unfold phiAt
  rw [← add_div, ← Finset.sum_add_distrib]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  refine Finset.sum_le_sum fun w _ => ?_
  exact sqrt_abs_add_le (g.val (pad m w)) (h.val (pad m w))

lemma phi_smul (c : ℝ) (g : CFin) : phi (c • g) = Real.sqrt |c| * phi g := by
  set m := g.prop.choose
  have hg : DependsOn g.val m := g.prop.choose_spec
  have hcg : DependsOn (c • g).val m := fun ω₁ ω₂ hω => by
    change c * g.val ω₁ = c * g.val ω₂
    rw [hg ω₁ ω₂ hω]
  rw [phi_eq hcg, phi_eq hg]
  unfold phiAt
  rw [← mul_div_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  change Real.sqrt |c * g.val (pad m w)| = Real.sqrt |c| * Real.sqrt |g.val (pad m w)|
  rw [abs_mul, Real.sqrt_mul (abs_nonneg c)]

noncomputable instance : MetricSpace CFin where
  dist g h := phi (g - h)
  dist_self g := by simp [phi_zero]
  dist_comm g h := by
    have : g - h = -(h - g) := by abel
    rw [this, phi_neg]
  dist_triangle g h k := by
    have : g - k = (g - h) + (h - k) := by abel
    rw [this]
    exact phi_add_le _ _
  eq_of_dist_eq_zero := by
    intro g h h0
    have hsub : g - h = 0 := (phi_eq_zero_iff (g - h)).mp h0
    exact sub_eq_zero.mp hsub

lemma CFin_dist_eq (g h : CFin) : dist g h = phi (g - h) := rfl

lemma CFin_dist_zero (g : CFin) : dist g 0 = phi g := by
  simp [CFin_dist_eq]

instance : IsUniformAddGroup CFin where
  uniformContinuous_sub := by
    rw [Metric.uniformContinuous_iff]
    intro ε hε
    refine ⟨ε / 2, by positivity, ?_⟩
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    have ha : dist a₁ a₂ < ε / 2 := (le_max_left _ _).trans_lt h
    have hb : dist b₁ b₂ < ε / 2 := (le_max_right _ _).trans_lt h
    change phi ((a₁ - b₁) - (a₂ - b₂)) < ε
    have heq : (a₁ - b₁) - (a₂ - b₂) = (a₁ - a₂) + -(b₁ - b₂) := by abel
    rw [heq]
    calc phi ((a₁ - a₂) + -(b₁ - b₂))
        ≤ phi (a₁ - a₂) + phi (-(b₁ - b₂)) := phi_add_le _ _
      _ = dist a₁ a₂ + dist b₁ b₂ := by rw [phi_neg]; rfl
      _ < ε / 2 + ε / 2 := add_lt_add ha hb
      _ = ε := add_halves ε

instance : UniformContinuousConstSMul ℝ CFin where
  uniformContinuous_const_smul c := by
    rw [Metric.uniformContinuous_iff]
    intro ε hε
    refine ⟨ε / (Real.sqrt |c| + 1), by positivity, ?_⟩
    intro g h hgh
    change phi (c • g - c • h) < ε
    rw [← smul_sub, phi_smul]
    by_cases hc : c = 0
    · subst hc; simpa using hε
    · have hlt : Real.sqrt |c| * phi (g - h) < Real.sqrt |c| * (ε / (Real.sqrt |c| + 1)) :=
        mul_lt_mul_of_pos_left hgh (Real.sqrt_pos.mpr (abs_pos.mpr hc))
      have hle : Real.sqrt |c| * (ε / (Real.sqrt |c| + 1)) ≤ ε := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith [Real.sqrt_nonneg |c|]
      exact hlt.trans_le hle

abbrev V1 : Type := UniformSpace.Completion CFin

lemma V1_dist_sub_eq_dist_zero (x y : V1) : dist x y = dist (x - y) 0 := by
  refine UniformSpace.Completion.induction_on₂ x y ?_ ?_
  · exact isClosed_eq continuous_dist (continuous_sub.dist continuous_const)
  · intro a b
    rw [← UniformSpace.Completion.coe_sub, ← UniformSpace.Completion.coe_zero,
      UniformSpace.Completion.dist_eq, UniformSpace.Completion.dist_eq]
    simp [CFin_dist_eq]

lemma V1_dist_add_zero_le (x y : V1) : dist (x + y) 0 ≤ dist x 0 + dist y 0 := by
  refine UniformSpace.Completion.induction_on₂ x y ?_ ?_
  · exact isClosed_le (continuous_add.dist continuous_const)
      ((continuous_fst.dist continuous_const).add (continuous_snd.dist continuous_const))
  · intro a b
    rw [← UniformSpace.Completion.coe_add, ← UniformSpace.Completion.coe_zero,
      UniformSpace.Completion.dist_eq, UniformSpace.Completion.dist_eq,
      UniformSpace.Completion.dist_eq]
    simpa [CFin_dist_zero] using phi_add_le a b

lemma V1_dist_smul_zero (c : ℝ) (x : V1) : dist (c • x) 0 = Real.sqrt |c| * dist x 0 := by
  refine UniformSpace.Completion.induction_on x ?_ ?_
  · exact isClosed_eq ((continuous_const_smul c).dist continuous_const)
      (continuous_const.mul (continuous_id.dist continuous_const))
  · intro a
    rw [← UniformSpace.Completion.coe_smul, ← UniformSpace.Completion.coe_zero,
      UniformSpace.Completion.dist_eq, UniformSpace.Completion.dist_eq]
    simpa [CFin_dist_zero] using phi_smul c a

instance : ContinuousSMul ℝ V1 where
  continuous_smul := by
    rw [Metric.continuous_iff]
    rintro ⟨c₀, x₀⟩ ε hε
    let B : ℝ := dist x₀ 0 + 2
    have hB : 0 < B := by positivity
    let δ₁ : ℝ := (ε / (2 * B)) ^ 2
    let δ₂ : ℝ := ε / (2 * (Real.sqrt |c₀| + 1))
    refine ⟨min 1 (min δ₁ δ₂), lt_min one_pos (lt_min (by positivity) (by positivity)), ?_⟩
    rintro ⟨c, x⟩ hcx
    have h1 : dist x x₀ < 1 := (le_max_right _ _).trans_lt (hcx.trans_le (min_le_left _ _))
    have hc : |c - c₀| < δ₁ := by
      have := (le_max_left _ _).trans_lt
        (hcx.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
      simpa [Real.dist_eq] using this
    have hx : dist x x₀ < δ₂ :=
      (le_max_right _ _).trans_lt
        (hcx.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    have hx0_le : dist x 0 ≤ B := by
      have htri : dist x 0 ≤ dist x x₀ + dist x₀ 0 := dist_triangle x x₀ 0
      linarith
    have hsqrt_c : Real.sqrt |c - c₀| < ε / (2 * B) := by
      have hsq : Real.sqrt |c - c₀| < Real.sqrt δ₁ := Real.sqrt_lt_sqrt (abs_nonneg _) hc
      rwa [Real.sqrt_sq (by positivity)] at hsq
    have hterm1 : dist ((c - c₀) • x) 0 < ε / 2 := by
      rw [V1_dist_smul_zero]
      calc Real.sqrt |c - c₀| * dist x 0
          ≤ Real.sqrt |c - c₀| * B := mul_le_mul_of_nonneg_left hx0_le (Real.sqrt_nonneg _)
        _ < (ε / (2 * B)) * B := mul_lt_mul_of_pos_right hsqrt_c hB
        _ = ε / 2 := by field_simp
    have hterm2 : dist (c₀ • (x - x₀)) 0 < ε / 2 := by
      rw [V1_dist_smul_zero, ← V1_dist_sub_eq_dist_zero]
      calc Real.sqrt |c₀| * dist x x₀
          ≤ Real.sqrt |c₀| * δ₂ := mul_le_mul_of_nonneg_left hx.le (Real.sqrt_nonneg _)
        _ < (Real.sqrt |c₀| + 1) * δ₂ := by
            have hδ2 : 0 < δ₂ := by positivity
            nlinarith
        _ = ε / 2 := by
            dsimp [δ₂]
            have hpos : (0 : ℝ) < Real.sqrt |c₀| + 1 := by positivity
            field_simp
    rw [V1_dist_sub_eq_dist_zero]
    have hsplit : c • x - c₀ • x₀ = (c - c₀) • x + c₀ • (x - x₀) := by
      rw [sub_smul, smul_sub]; abel
    rw [hsplit]
    exact (V1_dist_add_zero_le _ _).trans_lt (by linarith)

lemma V1_dist_neg_zero (x : V1) : dist (-x) 0 = dist x 0 := by
  rw [show (-x : V1) = 0 - x by abel, ← V1_dist_sub_eq_dist_zero, dist_comm]

lemma V1_coe_finset_sum {ι : Type*} (s : Finset ι) (f : ι → CFin) :
    (∑ i ∈ s, ((f i : CFin) : V1)) = ((∑ i ∈ s, f i : CFin) : V1) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact UniformSpace.Completion.coe_zero.symm
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ih, UniformSpace.Completion.coe_add]

lemma V1_dist_finset_sum_zero_le {ι : Type*} (s : Finset ι) (a : ι → V1) :
    dist (∑ i ∈ s, a i) 0 ≤ ∑ i ∈ s, dist (a i) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (V1_dist_add_zero_le _ _).trans (add_le_add le_rfl ih)

lemma V1_hasSum_of_summable_dist {ι : Type*} {a : ι → V1}
    (ha : Summable (fun i => dist (a i) 0)) :
    ∃ w : V1, HasSum a w ∧ dist w 0 ≤ ∑' i, dist (a i) 0 := by
  classical
  have hCauchy : Cauchy (Filter.map (fun F : Finset ι => ∑ i ∈ F, a i) Filter.atTop) := by
    refine ⟨Filter.map_neBot, ?_⟩
    rw [Metric.uniformity_basis_dist.ge_iff]
    intro ε hε
    rw [Filter.mem_prod_same_iff]
    have hvan := ha.vanishing (Metric.ball_mem_nhds 0 (half_pos hε))
    obtain ⟨F₀, hF₀⟩ := hvan
    refine ⟨(fun F : Finset ι => ∑ i ∈ F, a i) '' {F : Finset ι | F₀ ⊆ F},
      Filter.image_mem_map (Filter.mem_atTop F₀), ?_⟩
    rintro ⟨x, y⟩ ⟨⟨F₁, hF₁, rfl⟩, ⟨F₂, hF₂, rfl⟩⟩
    change dist (∑ i ∈ F₁, a i) (∑ i ∈ F₂, a i) < ε
    have hsub : (∑ i ∈ F₁, a i) - (∑ i ∈ F₂, a i) =
        (∑ i ∈ F₁ \ F₂, a i) + -(∑ i ∈ F₂ \ F₁, a i) := by
      have h1 : ∑ i ∈ F₁, a i = (∑ i ∈ F₁ ∩ F₂, a i) + ∑ i ∈ F₁ \ F₂, a i := by
        rw [← Finset.sum_union (Finset.disjoint_left.mpr fun _ hi h2 =>
          (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp hi).2)]
        congr 1; ext i; by_cases h : i ∈ F₂ <;> simp [h]
      have h2 : ∑ i ∈ F₂, a i = (∑ i ∈ F₁ ∩ F₂, a i) + ∑ i ∈ F₂ \ F₁, a i := by
        rw [Finset.inter_comm, ← Finset.sum_union (Finset.disjoint_left.mpr fun _ hi h2 =>
          (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp hi).2)]
        congr 1; ext i; by_cases h : i ∈ F₁ <;> simp [h]
      rw [h1, h2]
      abel
    have hd1 : Disjoint F₀ (F₁ \ F₂) := by
      rw [Finset.disjoint_left]
      intro i hi hdiff
      exact (Finset.mem_sdiff.mp hdiff).2 (hF₂ hi)
    have hd2 : Disjoint F₀ (F₂ \ F₁) := by
      rw [Finset.disjoint_left]
      intro i hi hdiff
      exact (Finset.mem_sdiff.mp hdiff).2 (hF₁ hi)
    have hb1 : ∑ i ∈ F₁ \ F₂, dist (a i) 0 < ε / 2 := by
      have := hF₀ (F₁ \ F₂) hd1.symm
      rw [Metric.mem_ball, Real.dist_eq, sub_zero,
        abs_of_nonneg (Finset.sum_nonneg fun _ _ => dist_nonneg)] at this
      exact this
    have hb2 : ∑ i ∈ F₂ \ F₁, dist (a i) 0 < ε / 2 := by
      have := hF₀ (F₂ \ F₁) hd2.symm
      rw [Metric.mem_ball, Real.dist_eq, sub_zero,
        abs_of_nonneg (Finset.sum_nonneg fun _ _ => dist_nonneg)] at this
      exact this
    rw [V1_dist_sub_eq_dist_zero, hsub]
    calc dist ((∑ i ∈ F₁ \ F₂, a i) + -(∑ i ∈ F₂ \ F₁, a i)) 0
        ≤ dist (∑ i ∈ F₁ \ F₂, a i) 0 + dist (-(∑ i ∈ F₂ \ F₁, a i)) 0 := V1_dist_add_zero_le _ _
      _ = dist (∑ i ∈ F₁ \ F₂, a i) 0 + dist (∑ i ∈ F₂ \ F₁, a i) 0 := by rw [V1_dist_neg_zero]
      _ ≤ (∑ i ∈ F₁ \ F₂, dist (a i) 0) + (∑ i ∈ F₂ \ F₁, dist (a i) 0) :=
          add_le_add (V1_dist_finset_sum_zero_le _ _) (V1_dist_finset_sum_zero_le _ _)
      _ < ε / 2 + ε / 2 := add_lt_add hb1 hb2
      _ = ε := add_halves ε
  obtain ⟨w, hw⟩ := CompleteSpace.complete hCauchy
  refine ⟨w, hw, ?_⟩
  have hcont : Filter.Tendsto (fun F : Finset ι => dist (∑ i ∈ F, a i) 0) Filter.atTop
      (𝓝 (dist w 0)) := (continuous_id.dist continuous_const).continuousAt.tendsto.comp hw
  refine le_of_tendsto hcont (Filter.Eventually.of_forall fun F => ?_)
  exact (V1_dist_finset_sum_zero_le F a).trans
    (ha.sum_le_tsum F (fun _ _ => dist_nonneg))

def constOne : CFin := ⟨fun _ => 1, 0, fun _ _ _ => rfl⟩

def cyl (m : ℕ) (w : Fin m → Bool) : CFin :=
  ⟨fun ω => if ∀ i : Fin m, ω i.1 = w i then 1 else 0,
   m, fun ω₁ ω₂ hω => by
     have hiff : (∀ i : Fin m, ω₁ i.1 = w i) ↔ (∀ i : Fin m, ω₂ i.1 = w i) :=
       forall_congr' fun i => by rw [hω i.1 i.2]
     simp [hiff]⟩

lemma phi_constOne : phi constOne = 1 := by
  rw [phi_eq (m := 0) (fun _ _ _ => rfl)]
  simp [phiAt, constOne]

lemma phi_cyl (m : ℕ) (w : Fin m → Bool) : phi (cyl m w) = 1 / ((2 : ℝ) ^ m) := by
  rw [phi_eq (m := m) (fun ω₁ ω₂ hω => by
    have hiff : (∀ i : Fin m, ω₁ i.1 = w i) ↔ (∀ i : Fin m, ω₂ i.1 = w i) :=
      forall_congr' fun i => by rw [hω i.1 i.2]
    simp [cyl, hiff])]
  unfold phiAt
  have hsum : ∑ v : Fin m → Bool, Real.sqrt |(cyl m w).val (pad m v)| = 1 := by
    rw [Finset.sum_eq_single w]
    · have : ∀ i : Fin m, pad m w i.1 = w i := fun i => by simp [pad, i.2]
      simp [cyl, this]
    · intro v _ hvw
      have hnot : ¬ ∀ i : Fin m, pad m v i.1 = w i := by
        intro hall
        apply hvw
        ext i
        have := hall i
        simpa [pad, i.2] using this
      simp [cyl, hnot]
    · intro h; exact (h (Finset.mem_univ w)).elim
  rw [hsum]

lemma sum_cyl (m : ℕ) : (∑ w : Fin m → Bool, cyl m w) = constOne := by
  apply CFin.ext
  funext ω
  change CFin.evalHom ω (∑ w : Fin m → Bool, cyl m w) = constOne.val ω
  rw [map_sum]
  simp only [CFin.evalHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, constOne]
  let w₀ : Fin m → Bool := fun i => ω i.1
  rw [Finset.sum_eq_single w₀]
  · simp [cyl, w₀]
  · intro w _ hne
    have hnot : ¬ ∀ i : Fin m, ω i.1 = w i := by
      intro hall; apply hne; ext i; exact (hall i).symm
    simp [cyl, hnot]
  · intro h; exact (h (Finset.mem_univ w₀)).elim

abbrev Ω1 : Type := Σ k : ℕ, Bool × (Fin (2 * (k + 1)) → Bool)

instance : MeasurableSpace Ω1 := ⊤

noncomputable def μ1 : Measure Ω1 :=
  Measure.sum (fun p : Ω1 => ((1 / 4 : ℝ≥0∞) ^ (p.1 + 1)) • Measure.dirac p)

lemma μ1_singleton (p : Ω1) : μ1 ({p} : Set Ω1) = (1 / 4 : ℝ≥0∞) ^ (p.1 + 1) := by
  rw [μ1, Measure.sum_apply _ MeasurableSet.of_discrete]
  rw [tsum_eq_single p]
  · simp
  · intro q hqp
    simp [Set.indicator_of_notMem, hqp]

def block1 (k : ℕ) (s : Bool) : Set Ω1 := {p : Ω1 | p.1 = k ∧ p.2.1 = s}

lemma μ1_block1 (k : ℕ) (s : Bool) : μ1 (block1 k s) = 1 := by
  rw [μ1, Measure.sum_apply _ MeasurableSet.of_discrete]
  let e : (Fin (2 * (k + 1)) → Bool) → Ω1 := fun w => ⟨k, s, w⟩
  have he_inj : Function.Injective e := fun _ _ h => by simpa [e] using h
  have hrange : Set.range e = block1 k s := by
    ext ⟨k', s', w⟩
    simp only [Set.mem_range, block1, Set.mem_ofPred_eq, e]
    constructor
    · rintro ⟨w', h⟩; cases h; exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩; exact ⟨w, rfl⟩
  rw [← tsum_subtype_eq_of_support_subset (s := block1 k s) (fun p hp => by
    by_contra hnot
    exact hp (by simp [Set.indicator_of_notMem hnot]))]
  rw [← hrange]
  let eqv : (Fin (2 * (k + 1)) → Bool) ≃ ↥(Set.range e) := Equiv.ofInjective e he_inj
  rw [← Equiv.tsum_eq eqv]
  have hval : ∀ w : Fin (2 * (k + 1)) → Bool,
      (((1 / 4 : ℝ≥0∞) ^ ((eqv w).1.1 + 1)) • Measure.dirac (eqv w).1) (Set.range e) =
        (1 / 4 : ℝ≥0∞) ^ (k + 1) := by
    intro w
    rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.of_discrete,
      Set.indicator_of_mem (eqv w).2]
    simp [eqv, e]
  simp_rw [hval, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
  have hpow : ((2 ^ (2 * (k + 1)) : ℕ) : ℝ≥0∞) = (4 : ℝ≥0∞) ^ (k + 1) := by
    rw [pow_mul, Nat.cast_pow]
    norm_num
  rw [hpow, one_div, ← ENNReal.inv_pow, ENNReal.mul_inv_cancel]
  · exact pow_ne_zero _ (by norm_num)
  · exact ENNReal.pow_ne_top (by norm_num)

noncomputable def f1 (p : Ω1) : V1 :=
  let v : V1 := ((4 : ℝ) ^ (p.1 + 1)) • ((cyl (2 * (p.1 + 1)) p.2.2 : CFin) : V1)
  if p.2.1 then v else -v

lemma dist_f1_zero (p : Ω1) : dist (f1 p) 0 = (1 / 2 : ℝ) ^ (p.1 + 1) := by
  have hcore :
      dist (((4 : ℝ) ^ (p.1 + 1)) • ((cyl (2 * (p.1 + 1)) p.2.2 : CFin) : V1)) 0 =
        (1 / 2 : ℝ) ^ (p.1 + 1) := by
    rw [V1_dist_smul_zero, ← UniformSpace.Completion.coe_zero, UniformSpace.Completion.dist_eq,
      CFin_dist_zero, phi_cyl]
    rw [abs_of_nonneg (by positivity)]
    have h4 : (4 : ℝ) ^ (p.1 + 1) = ((2 : ℝ) ^ (p.1 + 1)) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have h22 : (2 : ℝ) ^ (2 * (p.1 + 1)) = ((2 : ℝ) ^ (p.1 + 1)) ^ 2 := by
      rw [mul_comm, pow_mul]
    rw [h4, Real.sqrt_sq (by positivity), h22, one_div_pow]
    field_simp
  unfold f1
  split_ifs
  · exact hcore
  · rw [V1_dist_neg_zero]; exact hcore

lemma fine_block_sum (k : ℕ) (s : Bool) :
    (∑ w : Fin (2 * (k + 1)) → Bool,
      (μ1 ({⟨k, s, w⟩} : Set Ω1)).toReal • f1 ⟨k, s, w⟩) =
    if s then ((constOne : CFin) : V1) else -((constOne : CFin) : V1) := by
  have hterm : ∀ w : Fin (2 * (k + 1)) → Bool,
      (μ1 ({⟨k, s, w⟩} : Set Ω1)).toReal • f1 ⟨k, s, w⟩ =
      if s then ((cyl (2 * (k + 1)) w : CFin) : V1) else -((cyl (2 * (k + 1)) w : CFin) : V1) := by
    intro w
    rw [μ1_singleton, ENNReal.toReal_pow]
    have htoReal : (1 / 4 : ℝ≥0∞).toReal = (1 / 4 : ℝ) := by norm_num
    rw [htoReal]
    have hmul : ((1 / 4 : ℝ) ^ (k + 1)) * ((4 : ℝ) ^ (k + 1)) = 1 := by
      rw [← mul_pow]; norm_num
    cases s
    · simp only [f1, Bool.false_eq_true, ↓reduceIte, smul_neg, smul_smul, hmul, one_smul]
    · simp only [f1, ↓reduceIte, smul_smul, hmul, one_smul]
  simp_rw [hterm]
  cases s
  · simp only [Bool.false_eq_true, ↓reduceIte, Finset.sum_neg_distrib]
    congr 1
    rw [V1_coe_finset_sum, sum_cyl]
  · simp only [↓reduceIte]
    rw [V1_coe_finset_sum, sum_cyl]

def isFineCond (K : ℕ) (splitK : Bool) (k : ℕ) (s : Bool) : Prop :=
  k < K ∨ (splitK = true ∧ k = K ∧ s = true)

def isCoarseCond (K : ℕ) (splitK : Bool) (k : ℕ) (s : Bool) : Prop :=
  K < k ∨ (k = K ∧ (splitK = false ∨ s = false))

lemma fine_iff_not_coarse {K : ℕ} {splitK : Bool} {k : ℕ} {s : Bool} :
    isFineCond K splitK k s ↔ ¬ isCoarseCond K splitK k s := by
  unfold isFineCond isCoarseCond
  cases splitK <;> cases s <;> simp <;> omega

lemma singleton_ne_block1 (p : Ω1) (k : ℕ) (s : Bool) : ({p} : Set Ω1) ≠ block1 k s := by
  intro h
  let w₁ : Fin (2 * (k + 1)) → Bool := fun _ => false
  let w₂ : Fin (2 * (k + 1)) → Bool := fun _ => true
  have h1 : (⟨k, s, w₁⟩ : Ω1) ∈ ({p} : Set Ω1) := by rw [h]; exact ⟨rfl, rfl⟩
  have h2 : (⟨k, s, w₂⟩ : Ω1) ∈ ({p} : Set Ω1) := by rw [h]; exact ⟨rfl, rfl⟩
  have heq : (⟨k, s, w₁⟩ : Ω1) = ⟨k, s, w₂⟩ := h1.trans h2.symm
  have hw : w₁ = w₂ := by simpa using heq
  have h0 := congrFun hw ⟨0, by omega⟩
  simp [w₁, w₂] at h0

def partΩ1 (K : ℕ) (splitK : Bool) : Set (Set Ω1) :=
  {S : Set Ω1 |
    (∃ (k : ℕ) (s : Bool) (w : Fin (2 * (k + 1)) → Bool),
      isFineCond K splitK k s ∧ S = {⟨k, s, w⟩}) ∨
    (∃ (k : ℕ) (s : Bool),
      isCoarseCond K splitK k s ∧ S = block1 k s)}

lemma partΩ1_isPartition (K : ℕ) (splitK : Bool) :
    IsCountableMeasPartition (partΩ1 K splitK) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : ({S : Set Ω1 | ∃ (k : ℕ) (s : Bool) (w : Fin (2 * (k + 1)) → Bool),
        isFineCond K splitK k s ∧ S = {⟨k, s, w⟩}}).Countable := by
      refine (Set.countable_range (fun p : Ω1 => ({p} : Set Ω1))).mono ?_
      rintro S ⟨k, s, w, -, rfl⟩
      exact ⟨⟨k, s, w⟩, rfl⟩
    have h2 : ({S : Set Ω1 | ∃ (k : ℕ) (s : Bool),
        isCoarseCond K splitK k s ∧ S = block1 k s}).Countable := by
      refine (Set.countable_range (fun p : ℕ × Bool => block1 p.1 p.2)).mono ?_
      rintro S ⟨k, s, -, rfl⟩
      exact ⟨(k, s), rfl⟩
    exact h1.union h2
  · intro S hS
    refine ⟨?_, MeasurableSet.of_discrete⟩
    rcases hS with ⟨k, s, w, -, rfl⟩ | ⟨k, s, -, rfl⟩
    · exact Set.singleton_nonempty _
    · exact ⟨⟨k, s, fun _ => false⟩, rfl, rfl⟩
  · intro S₁ hS₁ S₂ hS₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro p hp₁ hp₂
    apply hne
    rcases hS₁ with ⟨k₁, s₁, w₁, hc₁, rfl⟩ | ⟨k₁, s₁, hc₁, rfl⟩ <;>
    rcases hS₂ with ⟨k₂, s₂, w₂, hc₂, rfl⟩ | ⟨k₂, s₂, hc₂, rfl⟩
    · have := hp₁.symm.trans hp₂; simp [this]
    · change p = ⟨k₁, s₁, w₁⟩ at hp₁; subst hp₁
      rcases hp₂ with ⟨rfl, rfl⟩
      exact (fine_iff_not_coarse.mp hc₁ hc₂).elim
    · change p = ⟨k₂, s₂, w₂⟩ at hp₂; subst hp₂
      rcases hp₁ with ⟨rfl, rfl⟩
      exact (fine_iff_not_coarse.mp hc₂ hc₁).elim
    · rcases hp₁ with ⟨h1, h2⟩; rcases hp₂ with ⟨h3, h4⟩
      have hk : k₁ = k₂ := h1.symm.trans h3
      have hs : s₁ = s₂ := h2.symm.trans h4
      subst hk; subst hs; rfl
  · ext ⟨k, s, w⟩
    simp only [Set.mem_sUnion, Set.mem_univ, iff_true]
    by_cases hf : isFineCond K splitK k s
    · exact ⟨{⟨k, s, w⟩}, Or.inl ⟨k, s, w, hf, rfl⟩, rfl⟩
    · exact ⟨block1 k s, Or.inr ⟨k, s, not_not.mp (fine_iff_not_coarse.not.mp hf), rfl⟩, rfl, rfl⟩

lemma partΩ1_finite_measure (K : ℕ) (splitK : Bool) :
    ∀ S ∈ partΩ1 K splitK, μ1 S ≠ ⊤ := by
  rintro S (⟨k, s, w, -, rfl⟩ | ⟨k, s, -, rfl⟩)
  · rw [μ1_singleton]
    exact ENNReal.pow_ne_top (by norm_num)
  · rw [μ1_block1]; exact ENNReal.one_ne_top

abbrev FineBlockIdx (K : ℕ) (splitK : Bool) : Type :=
  {p : Fin (K + 1) × Bool // isFineCond K splitK p.1.1 p.2}

abbrev FineIdx (K : ℕ) (splitK : Bool) : Type :=
  Σ p : FineBlockIdx K splitK, (Fin (2 * (p.1.1.1 + 1)) → Bool)

abbrev CoarseIdx (K : ℕ) (splitK : Bool) : Type :=
  {p : ℕ × Bool // isCoarseCond K splitK p.1 p.2}

noncomputable def partΩ1Equiv (K : ℕ) (splitK : Bool) :
    (FineIdx K splitK ⊕ CoarseIdx K splitK) ≃ ↥(partΩ1 K splitK) :=
  Equiv.ofBijective
    (fun x => match x with
      | Sum.inl ⟨⟨⟨k, s⟩, hk⟩, w⟩ => ⟨{⟨k.1, s, w⟩}, Or.inl ⟨k.1, s, w, hk, rfl⟩⟩
      | Sum.inr ⟨⟨k, s⟩, hk⟩ => ⟨block1 k s, Or.inr ⟨k, s, hk, rfl⟩⟩)
    ⟨by
      rintro (⟨⟨⟨k₁, s₁⟩, hk₁⟩, w₁⟩ | ⟨⟨k₁, s₁⟩, hk₁⟩)
             (⟨⟨⟨k₂, s₂⟩, hk₂⟩, w₂⟩ | ⟨⟨k₂, s₂⟩, hk₂⟩) h
      · have hval : ({⟨k₁.1, s₁, w₁⟩} : Set Ω1) = {⟨k₂.1, s₂, w₂⟩} := congrArg Subtype.val h
        rw [Set.singleton_eq_singleton_iff] at hval
        have hk : k₁ = k₂ := Fin.ext (congrArg Sigma.fst hval)
        cases hk
        have hs : s₁ = s₂ := congrArg Prod.fst (eq_of_heq (Sigma.mk.inj hval).2)
        cases hs
        have hw : w₁ = w₂ := congrArg Prod.snd (eq_of_heq (Sigma.mk.inj hval).2)
        cases hw
        rfl
      · exact (singleton_ne_block1 _ _ _ (congrArg Subtype.val h)).elim
      · exact (singleton_ne_block1 _ _ _ (congrArg Subtype.val h).symm).elim
      · have hval : block1 k₁ s₁ = block1 k₂ s₂ := congrArg Subtype.val h
        have hmem : (⟨k₁, s₁, fun _ => false⟩ : Ω1) ∈ block1 k₂ s₂ := by
          rw [← hval]; exact ⟨rfl, rfl⟩
        rcases hmem with ⟨rfl, rfl⟩
        rfl,
     by
      rintro ⟨S, (⟨k, s, w, hk, rfl⟩ | ⟨k, s, hk, rfl⟩)⟩
      · have hlt : k < K + 1 := by
          rcases hk with h1 | ⟨-, rfl, -⟩ <;> omega
        exact ⟨Sum.inl ⟨⟨⟨⟨k, hlt⟩, s⟩, hk⟩, w⟩, rfl⟩
      · exact ⟨Sum.inr ⟨⟨k, s⟩, hk⟩, rfl⟩⟩

lemma partΩ1_hasSum (K : ℕ) (splitK : Bool)
    (c : ↥(partΩ1 K splitK) → Ω1) (hc : ∀ S : ↥(partΩ1 K splitK), c S ∈ S.1) :
    ∃ w : V1,
      HasSum (fun S : ↥(partΩ1 K splitK) => (μ1 S.1).toReal • f1 (c S)) w ∧
      dist w (if splitK then ((constOne : CFin) : V1) else 0) ≤ 2 * (1 / 2 : ℝ) ^ K := by
  classical
  let e := partΩ1Equiv K splitK
  let g : ↥(partΩ1 K splitK) → V1 := fun S => (μ1 S.1).toReal • f1 (c S)
  let gF : FineIdx K splitK → V1 := fun x => g (e (Sum.inl x))
  let gC : CoarseIdx K splitK → V1 := fun x => g (e (Sum.inr x))
  -- 1. Evaluate the finite fine sum.
  have hfine_sum : (∑ x : FineIdx K splitK, gF x) =
      if splitK then ((constOne : CFin) : V1) else 0 := by
    rw [Fintype.sum_sigma]
    have hinner : ∀ p : FineBlockIdx K splitK,
        (∑ w : Fin (2 * (p.1.1.1 + 1)) → Bool, gF ⟨p, w⟩) =
        if p.1.2 then ((constOne : CFin) : V1) else -((constOne : CFin) : V1) := by
      rintro ⟨⟨k, s⟩, hk⟩
      have hpt : ∀ w : Fin (2 * (k.1 + 1)) → Bool,
          gF ⟨⟨⟨k, s⟩, hk⟩, w⟩ = (μ1 ({⟨k.1, s, w⟩} : Set Ω1)).toReal • f1 ⟨k.1, s, w⟩ := by
        intro w
        have hmem := hc (e (Sum.inl ⟨⟨⟨k, s⟩, hk⟩, w⟩))
        change c (e (Sum.inl ⟨⟨⟨k, s⟩, hk⟩, w⟩)) ∈ ({⟨k.1, s, w⟩} : Set Ω1) at hmem
        simp only [Set.mem_singleton_iff] at hmem
        simp only [gF, g, hmem]
        rfl
      simp_rw [hpt]
      exact fine_block_sum k.1 s
    simp_rw [hinner]
    have hsub : (∑ x : FineBlockIdx K splitK,
        if x.1.2 then ((constOne : CFin) : V1) else -((constOne : CFin) : V1)) =
        ∑ p : Fin (K + 1) × Bool,
          if isFineCond K splitK p.1.1 p.2 then
            (if p.2 then ((constOne : CFin) : V1) else -((constOne : CFin) : V1))
          else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun x _ => x.1) ?_ ?_ ?_ ?_
      · intro x _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩
      · intro x₁ _ x₂ _ h; exact Subtype.ext h
      · intro p hp; exact ⟨⟨p, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _, rfl⟩
      · intro _ _; rfl
    rw [hsub, Fintype.sum_prod_type]
    have hrow : ∀ k : Fin (K + 1),
        (∑ s : Bool, if isFineCond K splitK k.1 s then
          (if s then ((constOne : CFin) : V1) else -((constOne : CFin) : V1)) else 0) =
        if splitK = true ∧ k.1 = K then ((constOne : CFin) : V1) else 0 := by
      intro k
      rw [Fintype.sum_bool]
      by_cases hlt : k.1 < K
      · have h1 : isFineCond K splitK k.1 true := Or.inl hlt
        have h2 : isFineCond K splitK k.1 false := Or.inl hlt
        have hne : k.1 ≠ K := ne_of_lt hlt
        simp [h1, h2, hne]
      · have heq : k.1 = K := by omega
        cases splitK
        · simp [isFineCond, heq]
        · simp [isFineCond, heq]
    simp_rw [hrow]
    cases splitK
    · simp
    · simp only [true_and, ↓reduceIte]
      rw [Finset.sum_eq_single (Fin.last K)]
      · simp
      · intro k _ hk
        have hne : k.1 ≠ K := fun h => hk (Fin.ext h)
        simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
  -- 2. Bound and sum the coarse tail.
  have hdistC : ∀ q : CoarseIdx K splitK, dist (gC q) 0 = (1 / 2 : ℝ) ^ (q.1.1 + 1) := by
    rintro ⟨⟨k, s⟩, hk⟩
    have hmem := hc (e (Sum.inr ⟨⟨k, s⟩, hk⟩))
    change c (e (Sum.inr ⟨⟨k, s⟩, hk⟩)) ∈ block1 k s at hmem
    have hμ : (μ1 (e (Sum.inr ⟨⟨k, s⟩, hk⟩)).1).toReal = 1 := by
      change (μ1 (block1 k s)).toReal = 1
      rw [μ1_block1]; simp
    simp only [gC, g, hμ, one_smul]
    rw [dist_f1_zero, hmem.1]
  let bound : ℕ × Bool → ℝ := fun p => if K ≤ p.1 then (1 / 2 : ℝ) ^ (p.1 + 1) else 0
  have hbound_nn : ∀ p : ℕ × Bool, 0 ≤ bound p := fun p => by
    dsimp only [bound]; split_ifs <;> positivity
  have hbound_sum : HasSum bound (2 * (1 / 2 : ℝ) ^ K) := by
    have hrow_sum : ∀ k : ℕ, HasSum (fun s : Bool => bound (k, s))
        (if K ≤ k then (1 / 2 : ℝ) ^ k else 0) := by
      intro k
      have heq : (∑ s : Bool, bound (k, s)) = if K ≤ k then (1 / 2 : ℝ) ^ k else 0 := by
        rw [Fintype.sum_bool]
        by_cases hk : K ≤ k
        · simp only [bound, hk, ↓reduceIte, pow_succ]
          ring
        · simp [bound, hk]
      rw [← heq]
      exact hasSum_fintype _
    have hnat_sum : HasSum (fun k : ℕ => if K ≤ k then (1 / 2 : ℝ) ^ k else 0)
        (2 * (1 / 2 : ℝ) ^ K) := by
      have hgeom : HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ (n + K)) (2 * (1 / 2 : ℝ) ^ K) := by
        have h0 := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
        have h1 := h0.mul_right ((1 / 2 : ℝ) ^ K)
        have heq : (fun n : ℕ => (1 / 2 : ℝ) ^ n * (1 / 2 : ℝ) ^ K) =
            fun n : ℕ => (1 / 2 : ℝ) ^ (n + K) := funext fun n => (pow_add _ n K).symm
        rw [heq] at h1
        have hinv : (1 - (1 / 2 : ℝ))⁻¹ = 2 := by norm_num
        rwa [hinv] at h1
      rw [← hasSum_nat_add_iff' K]
      have hshift : (fun n : ℕ => if K ≤ n + K then (1 / 2 : ℝ) ^ (n + K) else 0) =
          fun n : ℕ => (1 / 2 : ℝ) ^ (n + K) := by
        ext n; simp
      rw [hshift]
      have hinit : (∑ i ∈ Finset.range K, if K ≤ i then (1 / 2 : ℝ) ^ i else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        have : ¬ K ≤ i := not_le.mpr (Finset.mem_range.mp hi)
        simp [this]
      rw [hinit, sub_zero]
      exact hgeom
    have hsumm : Summable bound := by
      have h1 : Summable (fun p : ℕ × Bool => (1 / 2 : ℝ) ^ (p.1 + 1)) := by
        rw [summable_prod_of_nonneg (fun _ => by positivity)]
        refine ⟨fun _ => (hasSum_fintype _).summable, ?_⟩
        simp only [tsum_fintype, Fintype.sum_bool]
        have hgeom : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1)) :=
          (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
            (fun _ _ h => Nat.succ.inj h)
        exact hgeom.add hgeom
      exact Summable.of_nonneg_of_le hbound_nn
        (fun p => by dsimp only [bound]; split_ifs; exact le_rfl; positivity) h1
    rw [hsumm.hasSum_iff, hsumm.tsum_prod' (fun k => (hasSum_fintype _).summable)]
    simp_rw [(hrow_sum _).tsum_eq]
    exact hnat_sum.tsum_eq
  have hC_summ : Summable (fun q : CoarseIdx K splitK => dist (gC q) 0) := by
    have hcomp : Summable (fun q : CoarseIdx K splitK => bound q.1) :=
      hbound_sum.summable.subtype _
    refine hcomp.congr fun q => ?_
    rw [hdistC q]
    have hge : K ≤ q.1.1 := by
      rcases q.2 with h1 | ⟨h1, -⟩ <;> omega
    simp [bound, hge]
  obtain ⟨r, hr_hasSum, hr_dist⟩ := V1_hasSum_of_summable_dist hC_summ
  have hr_le : dist r 0 ≤ 2 * (1 / 2 : ℝ) ^ K := by
    refine hr_dist.trans ?_
    have htsum_le : (∑' q : CoarseIdx K splitK, dist (gC q) 0) ≤ ∑' p : ℕ × Bool, bound p := by
      have heq : (fun q : CoarseIdx K splitK => dist (gC q) 0) = fun q => bound q.1 := by
        ext q
        rw [hdistC q]
        have hge : K ≤ q.1.1 := by
          rcases q.2 with h1 | ⟨h1, -⟩ <;> omega
        simp [bound, hge]
      rw [heq]
      have hts := tsum_subtype {p : ℕ × Bool | isCoarseCond K splitK p.1 p.2} bound
      change (∑' q : ↥{p : ℕ × Bool | isCoarseCond K splitK p.1 p.2}, bound q.1) ≤ _
      rw [hts]
      exact (hbound_sum.summable.indicator _).tsum_le_tsum
        (fun p => by by_cases hp : isCoarseCond K splitK p.1 p.2 <;> simp [Set.indicator, hp, hbound_nn p])
        hbound_sum.summable
    exact htsum_le.trans_eq hbound_sum.tsum_eq
  -- 3. Combine finite fine sum and coarse tail sum via `partΩ1Equiv`.
  let v₀ : V1 := if splitK then ((constOne : CFin) : V1) else 0
  refine ⟨v₀ + r, ?_, ?_⟩
  · rw [← e.hasSum_iff]
    have hF : HasSum ((g ∘ e) ∘ Sum.inl) v₀ := by
      dsimp only [v₀]
      rw [← hfine_sum]
      exact hasSum_fintype gF
    have hC : HasSum ((g ∘ e) ∘ Sum.inr) r := hr_hasSum
    exact HasSum.sum (f := g ∘ e) hF hC
  · dsimp only [v₀]
    rw [V1_dist_sub_eq_dist_zero, add_sub_cancel_left]
    exact hr_le

lemma part1_noRef (splitK : Bool) :
    HasNoRefRLIntegral μ1 f1 (if splitK then ((constOne : CFin) : V1) else 0) := by
  intro U hU hvU
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU _ hvU
  obtain ⟨K, hK⟩ : ∃ K : ℕ, 2 * (1 / 2 : ℝ) ^ K < ε := by
    have htend : Filter.Tendsto (fun K : ℕ => 2 * (1 / 2 : ℝ) ^ K) Filter.atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).const_mul 2
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp htend) ε hε
    exact ⟨K, by
      have := hK K le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
      exact this⟩
  refine ⟨partΩ1 K splitK, partΩ1_isPartition K splitK, ?_, ?_⟩
  · intro S hS htop
    exact (partΩ1_finite_measure K splitK S hS htop).elim
  · intro c hc
    obtain ⟨w, hw_sum, hw_dist⟩ := partΩ1_hasSum K splitK c hc
    exact ⟨w, hball (Metric.mem_ball.mpr (hw_dist.trans_lt hK)), hw_sum⟩

theorem part1 :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℝ V) (_ : TopologicalSpace V)
      (_ : IsTopologicalAddGroup V) (_ : ContinuousSMul ℝ V) (_ : T0Space V)
      (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (f : Ω → V) (v₁ v₂ : V),
      v₁ ≠ v₂ ∧ HasNoRefRLIntegral μ f v₁ ∧ HasNoRefRLIntegral μ f v₂ := by
  refine ⟨V1, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, Ω1, inferInstance, μ1, f1, ((constOne : CFin) : V1), 0, ?_, ?_, ?_⟩
  · intro h
    have hd : dist ((constOne : CFin) : V1) 0 = 0 := by rw [h, dist_self]
    rw [← UniformSpace.Completion.coe_zero, UniformSpace.Completion.dist_eq, CFin_dist_zero,
      phi_constOne] at hd
    norm_num at hd
  · simpa using part1_noRef true
  · simpa using part1_noRef false

end Part1

/-! ### Part 2: Uniqueness without refinements in any locally convex `T₀` real TVS -/

section Part2

lemma noRef_real_osc_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℝ}
    {v ε : ℝ} (hε : 0 < ε) {Γ : Set (Set Ω)} (_hΓ : IsCountableMeasPartition Γ)
    (_hinf : ∀ S ∈ Γ, μ S = ⊤ → ∀ x ∈ S, f x = 0)
    (hsum : ∀ c : ↥Γ → Ω, (∀ S : ↥Γ, c S ∈ S.1) →
      ∃ w ∈ Set.Ioo (v - ε) (v + ε), HasSum (fun S : ↥Γ => (μ S.1).toReal * f (c S)) w)
    (c₀ : ↥Γ → Ω) (hc₀ : ∀ S : ↥Γ, c₀ S ∈ S.1) :
    let osc : ↥Γ → ℝ := fun A =>
      sSup {r : ℝ | ∃ x ∈ A.1, r = (μ A.1).toReal * |f x - f (c₀ A)|}
    (∀ A : ↥Γ, 0 ≤ osc A) ∧
    (∀ A : ↥Γ, ∀ x ∈ A.1, (μ A.1).toReal * |f x - f (c₀ A)| ≤ osc A) ∧
    Summable osc ∧
    (∑' A : ↥Γ, osc A) ≤ 4 * ε := by
  classical
  intro osc
  obtain ⟨w₀, hw₀I, hw₀⟩ := hsum c₀ hc₀
  have hpoint_bdd : ∀ A : ↥Γ, ∀ x ∈ A.1,
      (μ A.1).toReal * |f x - f (c₀ A)| ≤ 2 * ε := by
    intro A x hx
    let c' : ↥Γ → Ω := Function.update c₀ A x
    have hc' : ∀ S : ↥Γ, c' S ∈ S.1 := by
      intro S
      by_cases hSA : S = A
      · subst hSA; simpa [c'] using hx
      · simpa [c', hSA] using hc₀ S
    obtain ⟨w', hw'I, hw'⟩ := hsum c' hc'
    have hdiff : HasSum (fun S : ↥Γ =>
        (μ S.1).toReal * f (c' S) - (μ S.1).toReal * f (c₀ S)) (w' - w₀) := hw'.sub hw₀
    have hsingle : (fun S : ↥Γ => (μ S.1).toReal * f (c' S) - (μ S.1).toReal * f (c₀ S)) =
        Pi.single A ((μ A.1).toReal * (f x - f (c₀ A))) := by
      ext S
      by_cases hSA : S = A
      · subst hSA; simp [c', mul_sub]
      · simp [c', hSA]
    rw [hsingle] at hdiff
    have heq : (μ A.1).toReal * (f x - f (c₀ A)) = w' - w₀ := by
      simpa [Pi.single_eq_same] using
        (hasSum_single A (fun S hSA => Pi.single_eq_of_ne hSA _)).unique hdiff
    have hμnn : 0 ≤ (μ A.1).toReal := ENNReal.toReal_nonneg
    calc (μ A.1).toReal * |f x - f (c₀ A)|
        = |(μ A.1).toReal * (f x - f (c₀ A))| := by rw [abs_mul, abs_of_nonneg hμnn]
      _ = |w' - w₀| := by rw [heq]
      _ ≤ 2 * ε := by
          rw [abs_le]
          rcases hw₀I with ⟨h0l, h0r⟩
          rcases hw'I with ⟨h1l, h1r⟩
          constructor <;> linarith
  have hbdd : ∀ A : ↥Γ, BddAbove {r : ℝ | ∃ x ∈ A.1, r = (μ A.1).toReal * |f x - f (c₀ A)|} := by
    intro A
    refine ⟨2 * ε, ?_⟩
    rintro r ⟨x, hx, rfl⟩
    exact hpoint_bdd A x hx
  have hle_osc : ∀ A : ↥Γ, ∀ x ∈ A.1, (μ A.1).toReal * |f x - f (c₀ A)| ≤ osc A :=
    fun A x hx => le_csSup (hbdd A) ⟨x, hx, rfl⟩
  have hosc_nn : ∀ A : ↥Γ, 0 ≤ osc A := fun A => by
    have := hle_osc A (c₀ A) (hc₀ A)
    simpa using this
  have hfin : ∀ F : Finset ↥Γ, ∑ A ∈ F, osc A ≤ 4 * ε := by
    intro F
    by_cases hFe : F = ∅
    · subst hFe; simp; positivity
    have hFpos : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hFe).card_pos
    apply le_of_forall_pos_le_add
    intro δ hδ
    have hchoose : ∀ A : ↥Γ, ∃ x ∈ A.1, osc A - δ / (F.card : ℝ) <
        (μ A.1).toReal * |f x - f (c₀ A)| := by
      intro A
      have hne : ({r : ℝ | ∃ x ∈ A.1, r = (μ A.1).toReal * |f x - f (c₀ A)|}).Nonempty :=
        ⟨0, c₀ A, hc₀ A, by simp⟩
      obtain ⟨r, ⟨x, hx, rfl⟩, hr⟩ :=
        exists_lt_of_lt_csSup hne (sub_lt_self (osc A) (div_pos hδ hFpos))
      exact ⟨x, hx, hr⟩
    choose x hx_mem hx_lt using hchoose
    let Fp : Finset ↥Γ := F.filter (fun A => f (c₀ A) ≤ f (x A))
    let Fm : Finset ↥Γ := F.filter (fun A => ¬ f (c₀ A) ≤ f (x A))
    have hsplit : ∑ A ∈ F, (μ A.1).toReal * |f (x A) - f (c₀ A)| =
        (∑ A ∈ Fp, (μ A.1).toReal * (f (x A) - f (c₀ A))) +
        (∑ A ∈ Fm, (μ A.1).toReal * (f (c₀ A) - f (x A))) := by
      rw [← Finset.sum_filter_add_sum_filter_not F (fun A => f (c₀ A) ≤ f (x A))]
      congr 1
      · refine Finset.sum_congr rfl fun A hA => ?_
        have hle := (Finset.mem_filter.mp hA).2
        rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      · refine Finset.sum_congr rfl fun A hA => ?_
        have hlt := not_le.mp (Finset.mem_filter.mp hA).2
        rw [abs_of_neg (sub_neg.mpr hlt), neg_sub]
    have hFp_le : ∑ A ∈ Fp, (μ A.1).toReal * (f (x A) - f (c₀ A)) ≤ 2 * ε := by
      let cp : ↥Γ → Ω := fun A => if A ∈ Fp then x A else c₀ A
      have hcp : ∀ A : ↥Γ, cp A ∈ A.1 := fun A => by
        dsimp [cp]; split_ifs; exact hx_mem A; exact hc₀ A
      obtain ⟨wp, hwpI, hwp⟩ := hsum cp hcp
      have hdiff := hwp.sub hw₀
      have hsupp : ∀ A : ↥Γ, A ∉ Fp →
          (μ A.1).toReal * f (cp A) - (μ A.1).toReal * f (c₀ A) = 0 := fun A hA => by
        simp [cp, hA]
      have hfin_sum : HasSum (fun A : ↥Γ => (μ A.1).toReal * f (cp A) - (μ A.1).toReal * f (c₀ A))
          (∑ A ∈ Fp, (μ A.1).toReal * (f (x A) - f (c₀ A))) := by
        have hEq : (∑ A ∈ Fp, ((μ A.1).toReal * f (cp A) - (μ A.1).toReal * f (c₀ A))) =
            ∑ A ∈ Fp, (μ A.1).toReal * (f (x A) - f (c₀ A)) :=
          Finset.sum_congr rfl fun A hA => by simp [cp, hA, mul_sub]
        rw [← hEq]
        exact hasSum_sum_of_ne_finset_zero (s := Fp) hsupp
      have heq := hfin_sum.unique hdiff
      rw [heq]
      linarith [hwpI.2, hw₀I.1]
    have hFm_le : ∑ A ∈ Fm, (μ A.1).toReal * (f (c₀ A) - f (x A)) ≤ 2 * ε := by
      let cm : ↥Γ → Ω := fun A => if A ∈ Fm then x A else c₀ A
      have hcm : ∀ A : ↥Γ, cm A ∈ A.1 := fun A => by
        dsimp [cm]; split_ifs; exact hx_mem A; exact hc₀ A
      obtain ⟨wm, hwmI, hwm⟩ := hsum cm hcm
      have hdiff := hw₀.sub hwm
      have hsupp : ∀ A : ↥Γ, A ∉ Fm →
          (μ A.1).toReal * f (c₀ A) - (μ A.1).toReal * f (cm A) = 0 := fun A hA => by
        simp [cm, hA]
      have hfin_sum : HasSum (fun A : ↥Γ => (μ A.1).toReal * f (c₀ A) - (μ A.1).toReal * f (cm A))
          (∑ A ∈ Fm, (μ A.1).toReal * (f (c₀ A) - f (x A))) := by
        have hEq : (∑ A ∈ Fm, ((μ A.1).toReal * f (c₀ A) - (μ A.1).toReal * f (cm A))) =
            ∑ A ∈ Fm, (μ A.1).toReal * (f (c₀ A) - f (x A)) :=
          Finset.sum_congr rfl fun A hA => by simp [cm, hA, mul_sub]
        rw [← hEq]
        exact hasSum_sum_of_ne_finset_zero (s := Fm) hsupp
      have heq := hfin_sum.unique hdiff
      rw [heq]
      linarith [hw₀I.2, hwmI.1]
    have hsum_lt : (∑ A ∈ F, osc A) - δ ≤ ∑ A ∈ F, (μ A.1).toReal * |f (x A) - f (c₀ A)| := by
      have h1 : (∑ A ∈ F, (osc A - δ / (F.card : ℝ))) ≤
          ∑ A ∈ F, (μ A.1).toReal * |f (x A) - f (c₀ A)| :=
        Finset.sum_le_sum fun A _ => (hx_lt A).le
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        mul_div_cancel₀ _ hFpos.ne'] at h1
      exact h1
    linarith
  have hsumm : Summable osc := summable_of_sum_le hosc_nn hfin
  exact ⟨hosc_nn, hle_osc, hsumm, hsumm.tsum_le_of_sum_le hfin⟩

lemma measure_inter_tsum_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {A : Set Ω} (hAm : MeasurableSet A) (hAfin : μ A ≠ ⊤)
    {Γ : Set (Set Ω)} (hΓ : IsCountableMeasPartition Γ) :
    HasSum (fun B : ↥Γ => (μ (A ∩ B.1)).toReal) (μ A).toReal := by
  have : Countable ↥Γ := hΓ.1.to_subtype
  have hdisj : Pairwise (Disjoint on fun B : ↥Γ => A ∩ B.1) := by
    intro B₁ B₂ hne
    have hB := hΓ.2.2.1 B₁.2 B₂.2 (fun h => hne (Subtype.ext h))
    exact hB.mono Set.inter_subset_right Set.inter_subset_right
  have hmeas : ∀ B : ↥Γ, MeasurableSet (A ∩ B.1) :=
    fun B => hAm.inter (hΓ.2.1 B.1 B.2).2
  have hunion : (⋃ B : ↥Γ, A ∩ B.1) = A := by
    rw [← Set.inter_iUnion, Set.iUnion_coe_set, ← Set.sUnion_eq_biUnion, hΓ.2.2.2, Set.inter_univ]
  have htsum_enn : (∑' B : ↥Γ, μ (A ∩ B.1)) = μ A := by
    rw [← measure_iUnion hdisj hmeas, hunion]
  have hfin : ∀ B : ↥Γ, μ (A ∩ B.1) ≠ ⊤ := fun B =>
    ne_top_of_le_ne_top hAfin (measure_mono Set.inter_subset_left)
  have htsum_ne_top : (∑' B : ↥Γ, μ (A ∩ B.1)) ≠ ⊤ := htsum_enn.symm ▸ hAfin
  have hsumm : Summable (fun B : ↥Γ => (μ (A ∩ B.1)).toReal) :=
    ENNReal.summable_toReal htsum_ne_top
  rw [← htsum_enn, ENNReal.tsum_toReal_eq hfin]
  exact hsumm.hasSum

lemma noRef_unique_real {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℝ}
    {v₁ v₂ : ℝ} (h₁ : HasNoRefRLIntegral μ f v₁) (h₂ : HasNoRefRLIntegral μ f v₂) :
    v₁ = v₂ := by
  classical
  by_contra hne
  let ε : ℝ := |v₁ - v₂| / 11
  have hε : 0 < ε := div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) (by norm_num)
  obtain ⟨Γ₁, hΓ₁, hinf₁, hsum₁⟩ := h₁ (Set.Ioo (v₁ - ε) (v₁ + ε)) isOpen_Ioo ⟨by linarith, by linarith⟩
  obtain ⟨Γ₂, hΓ₂, hinf₂, hsum₂⟩ := h₂ (Set.Ioo (v₂ - ε) (v₂ + ε)) isOpen_Ioo ⟨by linarith, by linarith⟩
  let c₁ : ↥Γ₁ → Ω := fun A => (hΓ₁.2.1 A.1 A.2).1.some
  have hc₁ : ∀ A : ↥Γ₁, c₁ A ∈ A.1 := fun A => (hΓ₁.2.1 A.1 A.2).1.some_mem
  let c₂ : ↥Γ₂ → Ω := fun B => (hΓ₂.2.1 B.1 B.2).1.some
  have hc₂ : ∀ B : ↥Γ₂, c₂ B ∈ B.1 := fun B => (hΓ₂.2.1 B.1 B.2).1.some_mem
  have hosc₁ := noRef_real_osc_bound hε hΓ₁ hinf₁ hsum₁ c₁ hc₁
  have hosc₂ := noRef_real_osc_bound hε hΓ₂ hinf₂ hsum₂ c₂ hc₂
  dsimp only at hosc₁ hosc₂
  set osc₁ : ↥Γ₁ → ℝ := fun A => sSup {r : ℝ | ∃ x ∈ A.1, r = (μ A.1).toReal * |f x - f (c₁ A)|}
  set osc₂ : ↥Γ₂ → ℝ := fun B => sSup {r : ℝ | ∃ x ∈ B.1, r = (μ B.1).toReal * |f x - f (c₂ B)|}
  obtain ⟨w₁, hw₁I, hw₁⟩ := hsum₁ c₁ hc₁
  obtain ⟨w₂, hw₂I, hw₂⟩ := hsum₂ c₂ hc₂
  let term : ↥Γ₁ × ↥Γ₂ → ℝ := fun p =>
    if h : (p.1.1 ∩ p.2.1).Nonempty then (μ (p.1.1 ∩ p.2.1)).toReal * f h.some else 0
  -- Show `term` is absolutely summable on `↥Γ₁ × ↥Γ₂` and estimate its row sums.
  have hrow₁ : ∀ A : ↥Γ₁,
      Summable (fun B : ↥Γ₂ => |term (A, B)|) ∧
      |(∑' B : ↥Γ₂, term (A, B)) - (μ A.1).toReal * f (c₁ A)| ≤ osc₁ A := by
    intro A
    by_cases hAfin : μ A.1 = ⊤
    · have hzero : ∀ B : ↥Γ₂, term (A, B) = 0 := by
        intro B
        dsimp [term]
        split_ifs with hne
        · have hx : hne.some ∈ A.1 := hne.some_mem.1
          rw [hinf₁ A.1 A.2 hAfin hne.some hx, mul_zero]
        · rfl
      refine ⟨by simp [hzero], ?_⟩
      simp only [hzero, hAfin, ENNReal.toReal_top, zero_mul, tsum_zero, sub_self, abs_zero]
      exact hosc₁.1 A
    · by_cases hAz : μ A.1 = 0
      · have hzero : ∀ B : ↥Γ₂, term (A, B) = 0 := by
          intro B
          dsimp [term]
          split_ifs with hne
          · have hle : μ (A.1 ∩ B.1) = 0 := measure_mono_null Set.inter_subset_left hAz
            simp [hle]
          · rfl
        refine ⟨by simp [hzero], ?_⟩
        simp only [hzero, hAz, ENNReal.toReal_zero, zero_mul, tsum_zero, sub_self, abs_zero]
        exact hosc₁.1 A
      · have hApos : 0 < (μ A.1).toReal := ENNReal.toReal_pos hAz hAfin
        have hμ_sum : HasSum (fun B : ↥Γ₂ => (μ (A.1 ∩ B.1)).toReal) (μ A.1).toReal :=
          measure_inter_tsum_eq μ (hΓ₁.2.1 A.1 A.2).2 hAfin hΓ₂
        have hdiff_le : ∀ B : ↥Γ₂,
            |term (A, B) - (μ (A.1 ∩ B.1)).toReal * f (c₁ A)| ≤
              ((μ (A.1 ∩ B.1)).toReal / (μ A.1).toReal) * osc₁ A := by
          intro B
          dsimp [term]
          split_ifs with hne
          · have hxA : hne.some ∈ A.1 := hne.some_mem.1
            rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
            have h1 := hosc₁.2.1 A hne.some hxA
            calc (μ (A.1 ∩ B.1)).toReal * |f hne.some - f (c₁ A)|
                = ((μ (A.1 ∩ B.1)).toReal / (μ A.1).toReal) *
                    ((μ A.1).toReal * |f hne.some - f (c₁ A)|) := by
                  field_simp
              _ ≤ ((μ (A.1 ∩ B.1)).toReal / (μ A.1).toReal) * osc₁ A :=
                  mul_le_mul_of_nonneg_left h1 (div_nonneg ENNReal.toReal_nonneg hApos.le)
          · have hempty : A.1 ∩ B.1 = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
            simp [hempty]
        have hbound_summ : Summable (fun B : ↥Γ₂ =>
            ((μ (A.1 ∩ B.1)).toReal / (μ A.1).toReal) * osc₁ A) :=
          (hμ_sum.summable.div_const (μ A.1).toReal).mul_right (osc₁ A)
        have hdiff_abs_summ : Summable (fun B : ↥Γ₂ =>
            |term (A, B) - (μ (A.1 ∩ B.1)).toReal * f (c₁ A)|) :=
          Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hdiff_le hbound_summ
        have hdiff_summ : Summable (fun B : ↥Γ₂ =>
            term (A, B) - (μ (A.1 ∩ B.1)).toReal * f (c₁ A)) :=
          hdiff_abs_summ.of_abs
        have hconst_summ : Summable (fun B : ↥Γ₂ => (μ (A.1 ∩ B.1)).toReal * f (c₁ A)) :=
          hμ_sum.summable.mul_right (f (c₁ A))
        have hterm_summ : Summable (fun B : ↥Γ₂ => term (A, B)) := by
          simpa using hdiff_summ.add hconst_summ
        refine ⟨hterm_summ.abs, ?_⟩
        have htsum_const : (∑' B : ↥Γ₂, (μ (A.1 ∩ B.1)).toReal * f (c₁ A)) =
            (μ A.1).toReal * f (c₁ A) := by
          rw [tsum_mul_right, hμ_sum.tsum_eq]
        rw [← htsum_const, ← hterm_summ.tsum_sub hconst_summ]
        have htsum_bound : (∑' B : ↥Γ₂, ((μ (A.1 ∩ B.1)).toReal / (μ A.1).toReal) * osc₁ A) =
            osc₁ A := by
          rw [tsum_mul_right, tsum_div_const, hμ_sum.tsum_eq, div_self hApos.ne', one_mul]
        calc |∑' B : ↥Γ₂, (term (A, B) - (μ (A.1 ∩ B.1)).toReal * f (c₁ A))|
            ≤ ∑' B : ↥Γ₂, |term (A, B) - (μ (A.1 ∩ B.1)).toReal * f (c₁ A)| := by
              simpa only [Real.norm_eq_abs] using
                norm_tsum_le_tsum_norm
                  (f := fun B : ↥Γ₂ => term (A, B) - (μ (A.1 ∩ B.1)).toReal * f (c₁ A))
                  (by simpa only [Real.norm_eq_abs] using hdiff_abs_summ)
          _ ≤ ∑' B : ↥Γ₂, ((μ (A.1 ∩ B.1)).toReal / (μ A.1).toReal) * osc₁ A :=
              hdiff_abs_summ.tsum_le_tsum hdiff_le hbound_summ
          _ = osc₁ A := htsum_bound
  -- Symmetrically for rows indexed by `B : ↥Γ₂`.
  have hrow₂ : ∀ B : ↥Γ₂,
      Summable (fun A : ↥Γ₁ => |term (A, B)|) ∧
      |(∑' A : ↥Γ₁, term (A, B)) - (μ B.1).toReal * f (c₂ B)| ≤ osc₂ B := by
    intro B
    by_cases hBfin : μ B.1 = ⊤
    · have hzero : ∀ A : ↥Γ₁, term (A, B) = 0 := by
        intro A
        dsimp [term]
        split_ifs with hne
        · have hx : hne.some ∈ B.1 := hne.some_mem.2
          rw [hinf₂ B.1 B.2 hBfin hne.some hx, mul_zero]
        · rfl
      refine ⟨by simp [hzero], ?_⟩
      simp only [hzero, hBfin, ENNReal.toReal_top, zero_mul, tsum_zero, sub_self, abs_zero]
      exact hosc₂.1 B
    · by_cases hBz : μ B.1 = 0
      · have hzero : ∀ A : ↥Γ₁, term (A, B) = 0 := by
          intro A
          dsimp [term]
          split_ifs with hne
          · have hle : μ (A.1 ∩ B.1) = 0 := measure_mono_null Set.inter_subset_right hBz
            simp [hle]
          · rfl
        refine ⟨by simp [hzero], ?_⟩
        simp only [hzero, hBz, ENNReal.toReal_zero, zero_mul, tsum_zero, sub_self, abs_zero]
        exact hosc₂.1 B
      · have hBpos : 0 < (μ B.1).toReal := ENNReal.toReal_pos hBz hBfin
        have hμ_sum : HasSum (fun A : ↥Γ₁ => (μ (A.1 ∩ B.1)).toReal) (μ B.1).toReal := by
          have := measure_inter_tsum_eq μ (hΓ₂.2.1 B.1 B.2).2 hBfin hΓ₁
          simpa [Set.inter_comm] using this
        have hdiff_le : ∀ A : ↥Γ₁,
            |term (A, B) - (μ (A.1 ∩ B.1)).toReal * f (c₂ B)| ≤
              ((μ (A.1 ∩ B.1)).toReal / (μ B.1).toReal) * osc₂ B := by
          intro A
          dsimp [term]
          split_ifs with hne
          · have hxB : hne.some ∈ B.1 := hne.some_mem.2
            rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
            have h1 := hosc₂.2.1 B hne.some hxB
            calc (μ (A.1 ∩ B.1)).toReal * |f hne.some - f (c₂ B)|
                = ((μ (A.1 ∩ B.1)).toReal / (μ B.1).toReal) *
                    ((μ B.1).toReal * |f hne.some - f (c₂ B)|) := by
                  field_simp
              _ ≤ ((μ (A.1 ∩ B.1)).toReal / (μ B.1).toReal) * osc₂ B :=
                  mul_le_mul_of_nonneg_left h1 (div_nonneg ENNReal.toReal_nonneg hBpos.le)
          · have hempty : A.1 ∩ B.1 = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
            simp [hempty]
        have hbound_summ : Summable (fun A : ↥Γ₁ =>
            ((μ (A.1 ∩ B.1)).toReal / (μ B.1).toReal) * osc₂ B) :=
          (hμ_sum.summable.div_const (μ B.1).toReal).mul_right (osc₂ B)
        have hdiff_abs_summ : Summable (fun A : ↥Γ₁ =>
            |term (A, B) - (μ (A.1 ∩ B.1)).toReal * f (c₂ B)|) :=
          Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hdiff_le hbound_summ
        have hdiff_summ : Summable (fun A : ↥Γ₁ =>
            term (A, B) - (μ (A.1 ∩ B.1)).toReal * f (c₂ B)) :=
          hdiff_abs_summ.of_abs
        have hconst_summ : Summable (fun A : ↥Γ₁ => (μ (A.1 ∩ B.1)).toReal * f (c₂ B)) :=
          hμ_sum.summable.mul_right (f (c₂ B))
        have hterm_summ : Summable (fun A : ↥Γ₁ => term (A, B)) := by
          simpa using hdiff_summ.add hconst_summ
        refine ⟨hterm_summ.abs, ?_⟩
        have htsum_const : (∑' A : ↥Γ₁, (μ (A.1 ∩ B.1)).toReal * f (c₂ B)) =
            (μ B.1).toReal * f (c₂ B) := by
          rw [tsum_mul_right, hμ_sum.tsum_eq]
        rw [← htsum_const, ← hterm_summ.tsum_sub hconst_summ]
        have htsum_bound : (∑' A : ↥Γ₁, ((μ (A.1 ∩ B.1)).toReal / (μ B.1).toReal) * osc₂ B) =
            osc₂ B := by
          rw [tsum_mul_right, tsum_div_const, hμ_sum.tsum_eq, div_self hBpos.ne', one_mul]
        calc |∑' A : ↥Γ₁, (term (A, B) - (μ (A.1 ∩ B.1)).toReal * f (c₂ B))|
            ≤ ∑' A : ↥Γ₁, |term (A, B) - (μ (A.1 ∩ B.1)).toReal * f (c₂ B)| := by
              simpa only [Real.norm_eq_abs] using
                norm_tsum_le_tsum_norm
                  (f := fun A : ↥Γ₁ => term (A, B) - (μ (A.1 ∩ B.1)).toReal * f (c₂ B))
                  (by simpa only [Real.norm_eq_abs] using hdiff_abs_summ)
          _ ≤ ∑' A : ↥Γ₁, ((μ (A.1 ∩ B.1)).toReal / (μ B.1).toReal) * osc₂ B :=
              hdiff_abs_summ.tsum_le_tsum hdiff_le hbound_summ
          _ = osc₂ B := htsum_bound
  -- Prove global summability of `|term|` on `↥Γ₁ × ↥Γ₂` via `row₁`.
  have hrow₁_abs_le : ∀ A : ↥Γ₁,
      (∑' B : ↥Γ₂, |term (A, B)|) ≤ |(μ A.1).toReal * f (c₁ A)| + osc₁ A := by
    intro A
    by_cases hAfin : μ A.1 = ⊤
    · have hzero : ∀ B : ↥Γ₂, term (A, B) = 0 := by
        intro B; dsimp [term]; split_ifs with hne
        · rw [hinf₁ A.1 A.2 hAfin hne.some hne.some_mem.1, mul_zero]
        · rfl
      simp only [hzero, hAfin, ENNReal.toReal_top, zero_mul, abs_zero, tsum_zero, zero_add]
      exact hosc₁.1 A
    · by_cases hAz : μ A.1 = 0
      · have hzero : ∀ B : ↥Γ₂, term (A, B) = 0 := by
          intro B; dsimp [term]; split_ifs with hne
          · simp [measure_mono_null Set.inter_subset_left hAz]
          · rfl
        simp only [hzero, hAz, ENNReal.toReal_zero, zero_mul, abs_zero, tsum_zero, zero_add]
        exact hosc₁.1 A
      · have hApos : 0 < (μ A.1).toReal := ENNReal.toReal_pos hAz hAfin
        have hμ_sum : HasSum (fun B : ↥Γ₂ => (μ (A.1 ∩ B.1)).toReal) (μ A.1).toReal :=
          measure_inter_tsum_eq μ (hΓ₁.2.1 A.1 A.2).2 hAfin hΓ₂
        have hpt : ∀ B : ↥Γ₂, |term (A, B)| ≤
            (μ (A.1 ∩ B.1)).toReal * |f (c₁ A)| +
              ((μ (A.1 ∩ B.1)).toReal / (μ A.1).toReal) * osc₁ A := by
          intro B
          dsimp [term]
          split_ifs with hne
          · rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
            have h1 := hosc₁.2.1 A hne.some hne.some_mem.1
            have htri : |f hne.some| ≤ |f (c₁ A)| + |f hne.some - f (c₁ A)| := by
              have := abs_add_le (f (c₁ A)) (f hne.some - f (c₁ A))
              simpa [add_sub_cancel] using this
            calc (μ (A.1 ∩ B.1)).toReal * |f hne.some|
                ≤ (μ (A.1 ∩ B.1)).toReal * (|f (c₁ A)| + |f hne.some - f (c₁ A)|) :=
                  mul_le_mul_of_nonneg_left htri ENNReal.toReal_nonneg
              _ = (μ (A.1 ∩ B.1)).toReal * |f (c₁ A)| +
                  ((μ (A.1 ∩ B.1)).toReal / (μ A.1).toReal) *
                    ((μ A.1).toReal * |f hne.some - f (c₁ A)|) := by
                  field_simp
              _ ≤ (μ (A.1 ∩ B.1)).toReal * |f (c₁ A)| +
                  ((μ (A.1 ∩ B.1)).toReal / (μ A.1).toReal) * osc₁ A :=
                  add_le_add le_rfl (mul_le_mul_of_nonneg_left h1 (div_nonneg ENNReal.toReal_nonneg hApos.le))
          · simp [Set.not_nonempty_iff_eq_empty.mp hne]
        have hs1 : Summable (fun B : ↥Γ₂ => (μ (A.1 ∩ B.1)).toReal * |f (c₁ A)|) :=
          hμ_sum.summable.mul_right _
        have hs2 : Summable (fun B : ↥Γ₂ => ((μ (A.1 ∩ B.1)).toReal / (μ A.1).toReal) * osc₁ A) :=
          (hμ_sum.summable.div_const _).mul_right _
        calc ∑' B : ↥Γ₂, |term (A, B)|
            ≤ ∑' B : ↥Γ₂, ((μ (A.1 ∩ B.1)).toReal * |f (c₁ A)| +
                ((μ (A.1 ∩ B.1)).toReal / (μ A.1).toReal) * osc₁ A) :=
              (hrow₁ A).1.tsum_le_tsum hpt (hs1.add hs2)
          _ = (∑' B : ↥Γ₂, (μ (A.1 ∩ B.1)).toReal * |f (c₁ A)|) +
              (∑' B : ↥Γ₂, ((μ (A.1 ∩ B.1)).toReal / (μ A.1).toReal) * osc₁ A) :=
              hs1.tsum_add hs2
          _ = |(μ A.1).toReal * f (c₁ A)| + osc₁ A := by
              rw [tsum_mul_right, tsum_mul_right, tsum_div_const, hμ_sum.tsum_eq,
                div_self hApos.ne', one_mul, abs_mul, abs_of_nonneg hApos.le]
  have hterm_abs_summ : Summable (fun p : ↥Γ₁ × ↥Γ₂ => |term p|) := by
    rw [summable_prod_of_nonneg (fun _ => abs_nonneg _)]
    refine ⟨fun A => (hrow₁ A).1, ?_⟩
    exact Summable.of_nonneg_of_le (fun A => tsum_nonneg fun _ => abs_nonneg _)
      hrow₁_abs_le (hw₁.summable.abs.add hosc₁.2.2.1)
  have hterm_summ : Summable term := hterm_abs_summ.of_abs
  set S : ℝ := ∑' p : ↥Γ₁ × ↥Γ₂, term p
  have hS1 : |S - v₁| ≤ 5 * ε := by
    have hFub : S = ∑' A : ↥Γ₁, ∑' B : ↥Γ₂, term (A, B) :=
      hterm_summ.tsum_prod' (fun A => (hrow₁ A).1.of_abs)
    have hrow_s : Summable (fun A : ↥Γ₁ => ∑' B : ↥Γ₂, term (A, B)) := by
      have hdiff_s : Summable (fun A : ↥Γ₁ => (∑' B : ↥Γ₂, term (A, B)) - (μ A.1).toReal * f (c₁ A)) :=
        (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun A => (hrow₁ A).2) hosc₁.2.2.1).of_abs
      simpa using hdiff_s.add hw₁.summable
    have hdiff_abs : Summable (fun A : ↥Γ₁ => |(∑' B : ↥Γ₂, term (A, B)) - (μ A.1).toReal * f (c₁ A)|) :=
      Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun A => (hrow₁ A).2) hosc₁.2.2.1
    have hSw1 : |S - w₁| ≤ 4 * ε := by
      rw [hFub, ← hw₁.tsum_eq, ← hrow_s.tsum_sub hw₁.summable]
      calc |∑' A : ↥Γ₁, ((∑' B : ↥Γ₂, term (A, B)) - (μ A.1).toReal * f (c₁ A))|
          ≤ ∑' A : ↥Γ₁, |(∑' B : ↥Γ₂, term (A, B)) - (μ A.1).toReal * f (c₁ A)| := by
            simpa only [Real.norm_eq_abs] using
              norm_tsum_le_tsum_norm
                (f := fun A : ↥Γ₁ => (∑' B : ↥Γ₂, term (A, B)) - (μ A.1).toReal * f (c₁ A))
                (by simpa only [Real.norm_eq_abs] using hdiff_abs)
        _ ≤ ∑' A : ↥Γ₁, osc₁ A := hdiff_abs.tsum_le_tsum (fun A => (hrow₁ A).2) hosc₁.2.2.1
        _ ≤ 4 * ε := hosc₁.2.2.2
    have hw1v1 : |w₁ - v₁| ≤ ε := by
      rw [abs_le]; constructor <;> linarith [hw₁I.1, hw₁I.2]
    calc |S - v₁| = |(S - w₁) + (w₁ - v₁)| := by ring_nf
      _ ≤ |S - w₁| + |w₁ - v₁| := abs_add_le _ _
      _ ≤ 4 * ε + ε := add_le_add hSw1 hw1v1
      _ = 5 * ε := by ring
  have hS2 : |S - v₂| ≤ 5 * ε := by
    have hFub : S = ∑' B : ↥Γ₂, ∑' A : ↥Γ₁, term (A, B) := by
      rw [show S = ∑' p : ↥Γ₂ × ↥Γ₁, term p.swap from (Equiv.prodComm ↥Γ₂ ↥Γ₁).tsum_eq term |>.symm]
      exact (hterm_summ.prod_symm).tsum_prod' (fun B => (hrow₂ B).1.of_abs)
    have hdiff_abs : Summable (fun B : ↥Γ₂ => |(∑' A : ↥Γ₁, term (A, B)) - (μ B.1).toReal * f (c₂ B)|) :=
      Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun B => (hrow₂ B).2) hosc₂.2.2.1
    have hrow_s : Summable (fun B : ↥Γ₂ => ∑' A : ↥Γ₁, term (A, B)) := by
      simpa using hdiff_abs.of_abs.add hw₂.summable
    have hSw2 : |S - w₂| ≤ 4 * ε := by
      rw [hFub, ← hw₂.tsum_eq, ← hrow_s.tsum_sub hw₂.summable]
      calc |∑' B : ↥Γ₂, ((∑' A : ↥Γ₁, term (A, B)) - (μ B.1).toReal * f (c₂ B))|
          ≤ ∑' B : ↥Γ₂, |(∑' A : ↥Γ₁, term (A, B)) - (μ B.1).toReal * f (c₂ B)| := by
            simpa only [Real.norm_eq_abs] using
              norm_tsum_le_tsum_norm
                (f := fun B : ↥Γ₂ => (∑' A : ↥Γ₁, term (A, B)) - (μ B.1).toReal * f (c₂ B))
                (by simpa only [Real.norm_eq_abs] using hdiff_abs)
        _ ≤ ∑' B : ↥Γ₂, osc₂ B := hdiff_abs.tsum_le_tsum (fun B => (hrow₂ B).2) hosc₂.2.2.1
        _ ≤ 4 * ε := hosc₂.2.2.2
    have hw2v2 : |w₂ - v₂| ≤ ε := by
      rw [abs_le]; constructor <;> linarith [hw₂I.1, hw₂I.2]
    calc |S - v₂| = |(S - w₂) + (w₂ - v₂)| := by ring_nf
      _ ≤ |S - w₂| + |w₂ - v₂| := abs_add_le _ _
      _ ≤ 4 * ε + ε := add_le_add hSw2 hw2v2
      _ = 5 * ε := by ring
  have h10 : |v₁ - v₂| ≤ 10 * ε := by
    calc |v₁ - v₂| = |-(S - v₁) + (S - v₂)| := by ring_nf
      _ ≤ |-(S - v₁)| + |S - v₂| := abs_add_le _ _
      _ = |S - v₁| + |S - v₂| := by rw [abs_neg]
      _ ≤ 5 * ε + 5 * ε := add_le_add hS1 hS2
      _ = 10 * ε := by ring
  dsimp [ε] at h10
  have hpos : 0 < |v₁ - v₂| := abs_pos.mpr (sub_ne_zero.mpr hne)
  linarith

theorem part2 :
    ∀ (V : Type) [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
      [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T0Space V] [LocallyConvexSpace ℝ V]
      (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
      (f : Ω → V) (v₁ v₂ : V),
      HasNoRefRLIntegral μ f v₁ → HasNoRefRLIntegral μ f v₂ → v₁ = v₂ := by
  intro V _ _ _ _ _ _ _ Ω _ μ f v₁ v₂ h₁ h₂
  by_contra hne
  obtain ⟨φ, hφlt⟩ := geometric_hahn_banach_point_point hne
  have hpush : ∀ v : V, HasNoRefRLIntegral μ f v → HasNoRefRLIntegral μ (fun x => φ (f x)) (φ v) := by
    intro v hv W hW hφvW
    obtain ⟨Γ', hΓ', hinf, hsum⟩ := hv (φ ⁻¹' W) (hW.preimage φ.continuous) hφvW
    refine ⟨Γ', hΓ', fun S hS htop x hx => by dsimp only; rw [hinf S hS htop x hx, map_zero], ?_⟩
    intro c hc
    obtain ⟨w, hwU, hw⟩ := hsum c hc
    refine ⟨φ w, hwU, ?_⟩
    have hmap := hw.map φ.toAddMonoidHom φ.continuous
    refine hmap.congr_fun fun S => ?_
    simp [φ.map_smul]
  have heq := noRef_unique_real (hpush v₁ h₁) (hpush v₂ h₂)
  linarith

end Part2

/-! ### Part 3: Question 2 & Question 3b (locally convex incomplete normed space `c₀₀ ⊂ ℓ¹`) -/

section Part3

abbrev Ell1 : Type := lp (fun _ : ℕ => ℝ) 1

def c00Sub : Submodule ℝ Ell1 where
  carrier := {x : Ell1 | {n : ℕ | x n ≠ 0}.Finite}
  add_mem' := by
    intro x y hx hy
    refine (hx.union hy).subset fun n hn => ?_
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hnot
    apply hn
    simp [hnot.1, hnot.2]
  zero_mem' := by simp
  smul_mem' := by
    intro c x hx
    refine hx.subset fun n hn => ?_
    intro hx0
    apply hn
    simp [hx0]

abbrev V3 : Type := ↥c00Sub

noncomputable def eC00 (n : ℕ) : V3 :=
  ⟨lp.single 1 n (1 : ℝ), by
    refine (Set.finite_singleton n).subset fun m hm => ?_
    by_contra hmn
    have hmn' : m ≠ n := hmn
    apply hm
    simp [lp.single_apply, Pi.single_eq_of_ne hmn']⟩

lemma eC00_val (n : ℕ) : ((eC00 n : V3) : Ell1) = lp.single 1 n (1 : ℝ) := rfl

lemma norm_eC00 (n : ℕ) : ‖eC00 n‖ = 1 := by
  change ‖lp.single (E := fun _ : ℕ => ℝ) 1 n (1 : ℝ)‖ = 1
  rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 1)]
  norm_num

abbrev Ω3 : Type := ℕ × ℝ

noncomputable def μ3 : Measure Ω3 :=
  Measure.sum (fun n : ℕ => ((1 / 2 : ℝ≥0∞) ^ (n + 1)) •
    (Measure.dirac n).prod (volume.restrict (Set.Ioc (0 : ℝ) 1)))

lemma μ3_slice {n : ℕ} {A : Set ℝ} (hAm : MeasurableSet A) :
    μ3 ({n} ×ˢ A) = ((1 / 2 : ℝ≥0∞) ^ (n + 1)) * volume (A ∩ Set.Ioc (0 : ℝ) 1) := by
  have hm : MeasurableSet (({n} : Set ℕ) ×ˢ A) := (MeasurableSet.singleton n).prod hAm
  rw [μ3, Measure.sum_apply _ hm]
  rw [tsum_eq_single n]
  · simp [Measure.smul_apply, Measure.prod_prod, Measure.restrict_apply hAm]
  · intro m hmn
    simp [Measure.smul_apply, Measure.prod_prod, Set.indicator_of_notMem, hmn]

lemma μ3_univ : μ3 Set.univ = 1 := by
  have huniv : (Set.univ : Set Ω3) = ⋃ n : ℕ, ({n} : Set ℕ) ×ˢ (Set.univ : Set ℝ) := by
    ext ⟨n, x⟩; simp
  have hdisj : Pairwise (Disjoint on fun n : ℕ => ({n} : Set ℕ) ×ˢ (Set.univ : Set ℝ)) := by
    intro n m hnm
    rw [Function.onFun, Set.disjoint_left]
    rintro ⟨k, x⟩ ⟨rfl, -⟩ ⟨h2, -⟩
    exact hnm h2
  rw [huniv, measure_iUnion hdisj (fun n => (MeasurableSet.singleton n).prod MeasurableSet.univ)]
  have hslice : ∀ n : ℕ, μ3 ({n} ×ˢ Set.univ) = (1 / 2 : ℝ≥0∞) ^ (n + 1) := by
    intro n
    rw [μ3_slice MeasurableSet.univ, Set.univ_inter, Real.volume_Ioc]
    simp
  simp_rw [hslice]
  have hgeom : (∑' n : ℕ, (1 / 2 : ℝ≥0∞) ^ (n + 1)) = 1 := by
    simp_rw [pow_succ', ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    have hsub : (1 : ℝ≥0∞) - 1 / 2 = 1 / 2 := by
      rw [← ENNReal.toReal_eq_toReal_iff' (ENNReal.sub_ne_top ENNReal.one_ne_top) (by norm_num),
        ENNReal.toReal_sub_of_le (by norm_num) ENNReal.one_ne_top]
      norm_num
    rw [hsub, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
  exact hgeom

lemma μ3_ne_top (S : Set Ω3) : μ3 S ≠ ⊤ :=
  ne_top_of_le_ne_top (by rw [μ3_univ]; exact ENNReal.one_ne_top) (measure_mono (Set.subset_univ S))

lemma μ3_Ioc_compl (n : ℕ) : μ3 ({n} ×ˢ (Set.Ioc (0 : ℝ) 1)ᶜ) = 0 := by
  rw [μ3_slice measurableSet_Ioc.compl, Set.compl_inter_self, measure_empty, mul_zero]

noncomputable def f3 (p : Ω3) : V3 :=
  if p.2 ∈ Set.Ioc (0 : ℝ) 1 then (2 * p.2 - 1) • eC00 p.1 else 0

lemma norm_f3_le_one (p : Ω3) : ‖f3 p‖ ≤ 1 := by
  unfold f3
  split_ifs with hp
  · rw [norm_smul, norm_eC00, mul_one, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hp.1, hp.2]
  · simp

lemma part3_hasFinSub : HasFinSubRLIntegral μ3 f3 0 := by
  classical
  intro U hU h0U
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU 0 h0U
  obtain ⟨M, hM⟩ : ∃ M : ℕ, 0 < M ∧ 1 / (M : ℝ) < ε / 2 := by
    obtain ⟨M, hM⟩ := exists_nat_gt (2 / ε)
    refine ⟨max M 1, by omega, ?_⟩
    have hMpos : (0 : ℝ) < (max M 1 : ℕ) := Nat.cast_pos.mpr (by omega)
    have hMgt : 2 / ε < (max M 1 : ℕ) := hM.trans_le (Nat.cast_le.mpr (le_max_left M 1))
    rw [div_lt_div_iff₀ hMpos (by norm_num : (0 : ℝ) < 2)]
    rw [div_lt_iff₀ hε] at hMgt
    linarith
  obtain ⟨hMpos, hMeps⟩ := hM
  have hMR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hMpos
  let P (n : ℕ) (k : Fin M) : Set Ω3 :=
    ({n} : Set ℕ) ×ˢ Set.Ioc ((k.1 : ℝ) / (M : ℝ)) (((k.1 : ℝ) + 1) / (M : ℝ))
  let Q (n : ℕ) : Set Ω3 := ({n} : Set ℕ) ×ˢ (Set.Ioc (0 : ℝ) 1)ᶜ
  let Γ' : Set (Set Ω3) :=
    Set.range (fun p : ℕ × Fin M => P p.1 p.2) ∪ Set.range Q
  have hΓ'_part : IsCountableMeasPartition Γ' := by
    refine ⟨(Set.countable_range _).union (Set.countable_range _), ?_, ?_, ?_⟩
    · rintro S (⟨⟨n, k⟩, rfl⟩ | ⟨n, rfl⟩)
      · refine ⟨⟨(n, ((k.1 : ℝ) + 1) / (M : ℝ)), rfl, ?_, le_rfl⟩,
          (MeasurableSet.singleton n).prod measurableSet_Ioc⟩
        exact div_lt_div_of_pos_right (by linarith) hMR
      · exact ⟨⟨(n, 0), rfl, by simp⟩, (MeasurableSet.singleton n).prod measurableSet_Ioc.compl⟩
    · intro S₁ hS₁ S₂ hS₂ hne
      rw [Function.onFun, Set.disjoint_left]
      rintro ⟨n, x⟩ h1 h2
      apply hne
      rcases hS₁ with ⟨⟨n₁, k₁⟩, rfl⟩ | ⟨n₁, rfl⟩ <;>
      rcases hS₂ with ⟨⟨n₂, k₂⟩, rfl⟩ | ⟨n₂, rfl⟩
      · rcases h1 with ⟨rfl, hx1⟩; rcases h2 with ⟨rfl, hx2⟩
        have hk : k₁ = k₂ := by
          apply Fin.ext
          by_contra hkne
          rcases lt_or_gt_of_ne hkne with hlt | hgt
          · have hle : ((k₁.1 : ℝ) + 1) / (M : ℝ) ≤ (k₂.1 : ℝ) / (M : ℝ) :=
              div_le_div_of_nonneg_right (by exact_mod_cast hlt) hMR.le
            linarith [hx1.2, hx2.1]
          · have hle : ((k₂.1 : ℝ) + 1) / (M : ℝ) ≤ (k₁.1 : ℝ) / (M : ℝ) :=
              div_le_div_of_nonneg_right (by exact_mod_cast hgt) hMR.le
            linarith [hx2.2, hx1.1]
        subst hk; rfl
      · rcases h1 with ⟨rfl, hx1⟩; rcases h2 with ⟨-, hx2⟩
        exfalso; apply hx2
        refine ⟨lt_of_le_of_lt (div_nonneg (Nat.cast_nonneg _) hMR.le) hx1.1,
          hx1.2.trans ((div_le_one hMR).mpr (by exact_mod_cast k₁.2))⟩
      · rcases h1 with ⟨-, hx1⟩; rcases h2 with ⟨rfl, hx2⟩
        exfalso; apply hx1
        refine ⟨lt_of_le_of_lt (div_nonneg (Nat.cast_nonneg _) hMR.le) hx2.1,
          hx2.2.trans ((div_le_one hMR).mpr (by exact_mod_cast k₂.2))⟩
      · rcases h1 with ⟨rfl, -⟩; rcases h2 with ⟨rfl, -⟩; rfl
    · ext ⟨n, x⟩
      simp only [Set.mem_sUnion, Set.mem_univ, iff_true]
      by_cases hx : x ∈ Set.Ioc (0 : ℝ) 1
      · let kNat : ℕ := Nat.ceil (x * (M : ℝ)) - 1
        have hxM_pos : 0 < x * (M : ℝ) := mul_pos hx.1 hMR
        have hceil_pos : 1 ≤ Nat.ceil (x * (M : ℝ)) := Nat.one_le_iff_ne_zero.mpr (by
          intro h0
          have hle0 : Nat.ceil (x * (M : ℝ)) ≤ 0 := by omega
          have : x * (M : ℝ) ≤ (0 : ℕ) := Nat.ceil_le.mp hle0
          simp at this
          linarith)
        have hceil_le : Nat.ceil (x * (M : ℝ)) ≤ M := Nat.ceil_le.mpr (by
          have : x * (M : ℝ) ≤ 1 * (M : ℝ) := mul_le_mul_of_nonneg_right hx.2 hMR.le
          linarith)
        have hklt : kNat < M := by omega
        let k : Fin M := ⟨kNat, hklt⟩
        refine ⟨P n k, Or.inl ⟨(n, k), rfl⟩, rfl, ?_, ?_⟩
        · rw [div_lt_iff₀ hMR]
          have hlt_ceil : (kNat : ℝ) < x * (M : ℝ) := by
            by_contra hge
            push Not at hge
            have := Nat.ceil_le.mpr hge
            omega
          exact hlt_ceil
        · rw [le_div_iff₀ hMR]
          have hadd : ((kNat : ℝ) + 1) = (Nat.ceil (x * (M : ℝ)) : ℝ) := by
            exact_mod_cast Nat.sub_add_cancel hceil_pos
          rw [hadd]
          exact Nat.le_ceil _
      · exact ⟨Q n, Or.inr ⟨n, rfl⟩, rfl, hx⟩
  refine ⟨Γ', hΓ'_part, fun S _ htop => (μ3_ne_top S htop).elim, ?_⟩
  intro Γ hΓ c hc
  -- Embed the sum into `Ell1` where it converges absolutely to some `w` with `‖w‖ < ε / 2`.
  let g : ↥Γ → Ell1 := fun S => (((μ3 S.1).toReal • f3 (c S) : V3) : Ell1)
  have hnorm_g : ∀ S : ↥Γ, ‖g S‖ ≤ (μ3 S.1).toReal := by
    intro S
    change ‖(μ3 S.1).toReal • f3 (c S)‖ ≤ (μ3 S.1).toReal
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_of_le_one_right ENNReal.toReal_nonneg (norm_f3_le_one _)
  have hμΓ_sum : HasSum (fun S : ↥Γ => (μ3 S.1).toReal) 1 := by
    have := measure_inter_tsum_eq μ3 MeasurableSet.univ (μ3_ne_top _) hΓ.1
    simpa [Set.univ_inter, μ3_univ] using this
  have hg_summ : Summable g :=
    Summable.of_norm_bounded (g := fun S : ↥Γ => (μ3 S.1).toReal) hμΓ_sum.summable hnorm_g
  set w : Ell1 := ∑' S : ↥Γ, g S
  -- Estimate each coordinate `|w n| ≤ (1 / 2) ^ (n + 1) * (1 / M)`.
  have hw_coord : ∀ n : ℕ, |w n| ≤ (1 / 2 : ℝ) ^ (n + 1) * (1 / (M : ℝ)) := by
    intro n
    have hcoord_sum : HasSum (fun S : ↥Γ => g S n) (w n) :=
      hg_summ.hasSum.map (lp.evalCLM ℝ (fun _ : ℕ => ℝ) 1 n).toAddMonoidHom
        (lp.evalCLM ℝ (fun _ : ℕ => ℝ) 1 n).continuous
    -- Only pieces `S ⊆ P n k` contribute to coordinate `n`.
    let subP (k : Fin M) : Set ↥Γ := {S : ↥Γ | S.1 ⊆ P n k}
    have hdisjP : Pairwise (Disjoint on subP) := by
      intro k₁ k₂ hne
      rw [Function.onFun, Set.disjoint_left]
      intro S h1 h2
      obtain ⟨p, hp⟩ := (hΓ.1.2.1 S.1 S.2).1
      have hd := hΓ'_part.2.2.1 (Or.inl ⟨(n, k₁), rfl⟩) (Or.inl ⟨(n, k₂), rfl⟩) (by
        intro heq
        dsimp only at heq
        have hpt : (n, ((k₁.1 : ℝ) + 1) / (M : ℝ)) ∈ P n k₂ := by
          rw [← heq]; exact ⟨rfl, div_lt_div_of_pos_right (by linarith) hMR, le_rfl⟩
        have hle1 : ((k₁.1 : ℝ) + 1) / (M : ℝ) ≤ ((k₂.1 : ℝ) + 1) / (M : ℝ) := hpt.2.2
        have hpt2 : (n, ((k₂.1 : ℝ) + 1) / (M : ℝ)) ∈ P n k₁ := by
          rw [heq]; exact ⟨rfl, div_lt_div_of_pos_right (by linarith) hMR, le_rfl⟩
        have hle2 : ((k₂.1 : ℝ) + 1) / (M : ℝ) ≤ ((k₁.1 : ℝ) + 1) / (M : ℝ) := hpt2.2.2
        have : (k₁.1 : ℝ) = (k₂.1 : ℝ) := by
          have := le_antisymm hle1 hle2
          exact (div_left_inj' hMR.ne').mp this |> fun h => by linarith
        exact hne (Fin.ext (Nat.cast_injective this)))
      exact Set.disjoint_left.mp hd (h1 hp) (h2 hp)
    have hsupp_coord : ∀ S : ↥Γ, (∀ k : Fin M, S ∉ subP k) → g S n = 0 := by
      intro S hnot
      obtain ⟨S', hS'Γ', hSS'⟩ := hΓ.2 S.1 S.2
      rcases hS'Γ' with ⟨⟨m, k⟩, rfl⟩ | ⟨m, rfl⟩
      · by_cases hmn : m = n
        · subst hmn; exact (hnot k hSS').elim
        · have hcS : c S ∈ P m k := hSS' (hc S)
          have h1 : (c S).1 = m := hcS.1
          change ((μ3 S.1).toReal • f3 (c S) : V3).1 n = 0
          unfold f3
          split_ifs
          · simp [h1, eC00, lp.single_apply, Ne.symm hmn]
          · simp
      · have hcS : c S ∈ Q m := hSS' (hc S)
        have h2 : (c S).2 ∉ Set.Ioc (0 : ℝ) 1 := hcS.2
        change ((μ3 S.1).toReal • f3 (c S) : V3).1 n = 0
        simp [f3, h2]
    have htsum_split : w n = ∑ k : Fin M, ∑' S : subP k, g S.1 n := by
      rw [← hcoord_sum.tsum_eq]
      have hs_all : Summable (fun S : ↥Γ => g S n) := hcoord_sum.summable
      have hdecomp : (fun S : ↥Γ => g S n) =
          fun S : ↥Γ => ∑ k : Fin M, Set.indicator (subP k) (fun S => g S n) S := by
        ext S
        by_cases hex : ∃ k : Fin M, S ∈ subP k
        · obtain ⟨k, hk⟩ := hex
          rw [Finset.sum_eq_single k]
          · simp [Set.indicator_of_mem hk]
          · intro j _ hjk
            have hnot : S ∉ subP j := fun hj => Set.disjoint_left.mp (hdisjP hjk) hj hk
            simp [Set.indicator_of_notMem hnot]
          · intro h; exact (h (Finset.mem_univ k)).elim
        · push Not at hex
          rw [hsupp_coord S hex]
          symm
          apply Finset.sum_eq_zero
          intro k _
          simp [Set.indicator_of_notMem (hex k)]
      have hind_summ : ∀ k ∈ (Finset.univ : Finset (Fin M)),
          Summable (Set.indicator (subP k) (fun S : ↥Γ => g S n)) := fun k _ =>
        hs_all.indicator (subP k)
      rw [hdecomp, Summable.tsum_finsetSum hind_summ]
      refine Finset.sum_congr rfl fun k _ => ?_
      exact (tsum_subtype (subP k) (fun S : ↥Γ => g S n)).symm
    -- Bound each block `k : Fin M`.
    have hμP : ∀ k : Fin M, HasSum (fun S : subP k => (μ3 S.1.1).toReal)
        ((1 / 2 : ℝ) ^ (n + 1) / (M : ℝ)) := by
      intro k
      have hmP : MeasurableSet (P n k) := (MeasurableSet.singleton n).prod measurableSet_Ioc
      have hsub_all := measure_inter_tsum_eq μ3 hmP (μ3_ne_top _) hΓ.1
      have hvalP : (μ3 (P n k)).toReal = (1 / 2 : ℝ) ^ (n + 1) / (M : ℝ) := by
        rw [μ3_slice measurableSet_Ioc]
        have hinter : Set.Ioc ((k.1 : ℝ) / (M : ℝ)) (((k.1 : ℝ) + 1) / (M : ℝ)) ∩
            Set.Ioc (0 : ℝ) 1 =
            Set.Ioc ((k.1 : ℝ) / (M : ℝ)) (((k.1 : ℝ) + 1) / (M : ℝ)) :=
          Set.inter_eq_left.mpr fun x hx =>
            ⟨lt_of_le_of_lt (div_nonneg (Nat.cast_nonneg _) hMR.le) hx.1,
             hx.2.trans ((div_le_one hMR).mpr (by exact_mod_cast k.2))⟩
        rw [hinter, Real.volume_Ioc]
        have hsub_len : (((k.1 : ℝ) + 1) / (M : ℝ)) - (k.1 : ℝ) / (M : ℝ) = 1 / (M : ℝ) := by
          rw [← sub_div, add_sub_cancel_left]
        rw [hsub_len, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity)]
        have hhalf : (1 / 2 : ℝ≥0∞).toReal = 1 / 2 := by norm_num
        rw [hhalf, mul_one_div]
      rw [hvalP] at hsub_all
      have hsuppP : Function.support (fun S : ↥Γ => (μ3 (P n k ∩ S.1)).toReal) ⊆ subP k := by
        intro S hS
        obtain ⟨S', hS'Γ', hSS'⟩ := hΓ.2 S.1 S.2
        by_contra hnot
        have hdisj : Disjoint (P n k) S' := hΓ'_part.2.2.1 (Or.inl ⟨(n, k), rfl⟩) hS'Γ' (by
          intro heq; subst heq; exact hnot hSS')
        have hempty : P n k ∩ S.1 = ∅ := Set.disjoint_iff_inter_eq_empty.mp (hdisj.mono_right hSS')
        exact hS (by simp [hempty])
      have hsub2 := (hasSum_subtype_iff_of_support_subset hsuppP).mpr hsub_all
      refine hsub2.congr_fun fun S => ?_
      dsimp only [Function.comp_apply]
      rw [Set.inter_eq_right.mpr S.2]
    have hk_bounds : ∀ k : Fin M,
        ((1 / 2 : ℝ) ^ (n + 1) / (M : ℝ)) * (2 * ((k.1 : ℝ) / (M : ℝ)) - 1) ≤
          (∑' S : subP k, g S.1 n) ∧
        (∑' S : subP k, g S.1 n) ≤
          ((1 / 2 : ℝ) ^ (n + 1) / (M : ℝ)) * (2 * (((k.1 : ℝ) + 1) / (M : ℝ)) - 1) := by
      intro k
      have hpt_eq : ∀ S : subP k, g S.1 n = (μ3 S.1.1).toReal * (2 * (c S.1).2 - 1) := by
        intro S
        have hcS : c S.1 ∈ P n k := S.2 (hc S.1)
        have hmemIoc : (c S.1).2 ∈ Set.Ioc (0 : ℝ) 1 :=
          ⟨lt_of_le_of_lt (div_nonneg (Nat.cast_nonneg _) hMR.le) hcS.2.1,
           hcS.2.2.trans ((div_le_one hMR).mpr (by exact_mod_cast k.2))⟩
        change ((μ3 S.1.1).toReal • f3 (c S.1) : V3).1 n = _
        have h1 : (c S.1).1 = n := hcS.1
        unfold f3
        rw [if_pos hmemIoc, h1]
        simp [eC00, lp.single_apply]
      have hsumm_g : Summable (fun S : subP k => g S.1 n) := hcoord_sum.summable.subtype _
      have hμs := (hμP k).summable
      constructor
      · have hlo : ∀ S : subP k,
            (μ3 S.1.1).toReal * (2 * ((k.1 : ℝ) / (M : ℝ)) - 1) ≤ g S.1 n := by
          intro S
          rw [hpt_eq S]
          have hcS : c S.1 ∈ P n k := S.2 (hc S.1)
          exact mul_le_mul_of_nonneg_left (by linarith [hcS.2.1]) ENNReal.toReal_nonneg
        have := (hμs.mul_right _).tsum_le_tsum hlo hsumm_g
        rwa [tsum_mul_right, (hμP k).tsum_eq] at this
      · have hhi : ∀ S : subP k,
            g S.1 n ≤ (μ3 S.1.1).toReal * (2 * (((k.1 : ℝ) + 1) / (M : ℝ)) - 1) := by
          intro S
          rw [hpt_eq S]
          have hcS : c S.1 ∈ P n k := S.2 (hc S.1)
          exact mul_le_mul_of_nonneg_left (by linarith [hcS.2.2]) ENNReal.toReal_nonneg
        have := hsumm_g.tsum_le_tsum hhi (hμs.mul_right _)
        rwa [tsum_mul_right, (hμP k).tsum_eq] at this
    -- Sum the lower and upper bounds over `k : Fin M`.
    have hsum_k : (∑ k : Fin M, (k.1 : ℝ)) = (M : ℝ) * ((M : ℝ) - 1) / 2 := by
      have hnat : 2 * ∑ k ∈ Finset.range M, k = M * (M - 1) := by
        have := Finset.sum_range_id_mul_two M
        linarith
      have hcast : (2 : ℝ) * (∑ k : Fin M, (k.1 : ℝ)) = (M : ℝ) * ((M : ℝ) - 1) := by
        rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => (k : ℝ)) M]
        have h1 : (2 : ℝ) * ((∑ k ∈ Finset.range M, k : ℕ) : ℝ) = ((M * (M - 1) : ℕ) : ℝ) := by
          exact_mod_cast hnat
        rw [Nat.cast_sum] at h1
        rw [h1, Nat.cast_mul, Nat.cast_sub (Nat.succ_le_of_lt hMpos), Nat.cast_one]
      linarith
    have hlo_sum : -((1 / 2 : ℝ) ^ (n + 1) * (1 / (M : ℝ))) ≤ w n := by
      rw [htsum_split]
      have h1 := Finset.sum_le_sum (s := Finset.univ) fun k _ => (hk_bounds k).1
      refine le_trans ?_ h1
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.mul_sum, ← Finset.sum_div, hsum_k]
      field_simp
      ring_nf
      exact le_rfl
    have hhi_sum : w n ≤ (1 / 2 : ℝ) ^ (n + 1) * (1 / (M : ℝ)) := by
      rw [htsum_split]
      have h1 := Finset.sum_le_sum (s := Finset.univ) fun k _ => (hk_bounds k).2
      refine h1.trans ?_
      rw [← Finset.mul_sum]
      have hinner : (∑ k : Fin M, (2 * (((k.1 : ℝ) + 1) / (M : ℝ)) - 1)) = 1 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib,
          hsum_k, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        field_simp
        ring
      rw [hinner, mul_one, div_eq_mul_one_div]
    exact abs_le.mpr ⟨hlo_sum, hhi_sum⟩
  -- Hence `‖w‖ ≤ 1 / M < ε / 2`.
  have hw_norm : ‖w‖ < ε / 2 := by
    have hle : ‖w‖ ≤ 1 / (M : ℝ) := by
      rw [lp.norm_eq_tsum_rpow (by norm_num : 0 < (1 : ℝ≥0∞).toReal)]
      simp only [ENNReal.toReal_one, Real.rpow_one, one_div, inv_one, Real.norm_eq_abs]
      have hgeom : HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1) * (M : ℝ)⁻¹) (M : ℝ)⁻¹ := by
        have h0 := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
        have h1 : HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1)) 1 := by
          have hmul := h0.mul_left (1 / 2 : ℝ)
          rw [show (1 / 2 : ℝ) * (1 - 1 / 2)⁻¹ = 1 by norm_num] at hmul
          exact hmul.congr_fun fun n => pow_succ' (1 / 2 : ℝ) n
        simpa using h1.mul_right (M : ℝ)⁻¹
      have hw_summ : Summable (fun n : ℕ => |w n|) :=
        Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
          (fun n => by simpa [one_div] using hw_coord n) hgeom.summable
      exact (hw_summ.tsum_le_tsum (fun n => by simpa [one_div] using hw_coord n) hgeom.summable).trans_eq
        hgeom.tsum_eq
    exact hle.trans_lt hMeps
  -- Since finite partial sums converge to `w` in `Ell1`, they eventually lie in `ball 0 ε`.
  have htend := Metric.tendsto_atTop.mp hg_summ.hasSum (ε / 2) (half_pos hε)
  obtain ⟨Γ₀, hΓ₀⟩ := htend
  refine ⟨Γ₀, fun Γ₁ hΓ₁ => ?_⟩
  apply hball
  rw [Metric.mem_ball, dist_zero_right]
  have hclose := hΓ₀ Γ₁ hΓ₁
  rw [dist_eq_norm] at hclose
  have hcoe : ((∑ S ∈ Γ₁, (μ3 S.1).toReal • f3 (c S) : V3) : Ell1) = ∑ S ∈ Γ₁, g S := by
    simp [g]
  change ‖((∑ S ∈ Γ₁, (μ3 S.1).toReal • f3 (c S) : V3) : Ell1)‖ < ε
  rw [hcoe]
  calc ‖∑ S ∈ Γ₁, g S‖
      = ‖(∑ S ∈ Γ₁, g S - w) + w‖ := by abel_nf
    _ ≤ ‖∑ S ∈ Γ₁, g S - w‖ + ‖w‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hclose hw_norm
    _ = ε := add_halves ε

lemma part3_not_hasRL : ¬ HasRLIntegral μ3 f3 0 := by
  classical
  intro hRL
  obtain ⟨Γ', hΓ', -, href⟩ := hRL Set.univ isOpen_univ trivial
  -- Refine `Γ'` by slicing with `{n} ×ˢ Ioc 0 1` and `{n} ×ˢ (Ioc 0 1)ᶜ`.
  let piece (n : ℕ) (b : Bool) : Set Ω3 :=
    ({n} : Set ℕ) ×ˢ (if b then Set.Ioc (0 : ℝ) 1 else (Set.Ioc (0 : ℝ) 1)ᶜ)
  let Γ : Set (Set Ω3) :=
    {S : Set Ω3 | S.Nonempty ∧ ∃ S' ∈ Γ', ∃ n : ℕ, ∃ b : Bool, S = S' ∩ piece n b}
  have hΓ_ref : IsRefinement Γ Γ' := by
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · have : Countable ↥Γ' := hΓ'.1.to_subtype
      refine (Set.countable_range (fun q : ↥Γ' × ℕ × Bool => q.1.1 ∩ piece q.2.1 q.2.2)).mono ?_
      rintro S ⟨-, S', hS', n, b, rfl⟩
      exact ⟨(⟨S', hS'⟩, n, b), rfl⟩
    · rintro S ⟨hne, S', hS', n, b, rfl⟩
      refine ⟨hne, (hΓ'.2.1 S' hS').2.inter ?_⟩
      cases b
      · exact (MeasurableSet.singleton n).prod measurableSet_Ioc.compl
      · exact (MeasurableSet.singleton n).prod measurableSet_Ioc
    · rintro S₁ ⟨-, S₁', hS₁', n₁, b₁, rfl⟩ S₂ ⟨-, S₂', hS₂', n₂, b₂, rfl⟩ hne
      rw [Function.onFun, Set.disjoint_left]
      rintro ⟨n, x⟩ ⟨h1a, h1b⟩ ⟨h2a, h2b⟩
      apply hne
      have hS' : S₁' = S₂' := by
        by_contra h
        exact Set.disjoint_left.mp (hΓ'.2.2.1 hS₁' hS₂' h) h1a h2a
      have hn : n₁ = n₂ := h1b.1.symm.trans h2b.1
      have hb : b₁ = b₂ := by
        cases b₁ <;> cases b₂ <;> simp only [piece, Bool.false_eq_true, ↓reduceIte,
          Set.mem_prod, Set.mem_compl_iff] at h1b h2b
        · rfl
        · exact (h1b.2 h2b.2).elim
        · exact (h2b.2 h1b.2).elim
        · rfl
      subst hS'; subst hn; subst hb; rfl
    · ext ⟨n, x⟩
      simp only [Set.mem_sUnion, Set.mem_univ, iff_true]
      have hmem : (n, x) ∈ ⋃₀ Γ' := by rw [hΓ'.2.2.2]; trivial
      obtain ⟨S', hS', hxS'⟩ := Set.mem_sUnion.mp hmem
      by_cases hx : x ∈ Set.Ioc (0 : ℝ) 1
      · exact ⟨S' ∩ piece n true, ⟨⟨(n, x), hxS', rfl, hx⟩, S', hS', n, true, rfl⟩, hxS', rfl, hx⟩
      · exact ⟨S' ∩ piece n false, ⟨⟨(n, x), hxS', rfl, hx⟩, S', hS', n, false, rfl⟩, hxS', rfl, hx⟩
    · rintro S ⟨-, S', hS', n, b, rfl⟩
      exact ⟨S', hS', Set.inter_subset_left⟩
  -- For each `n`, find a piece `S₀ n ∈ Γ` inside `piece n true` with strictly positive measure.
  have hex_pos : ∀ n : ℕ, ∃ S : ↥Γ, S.1 ⊆ piece n true ∧ 0 < μ3 S.1 := by
    intro n
    have hμ_slice : μ3 (piece n true) = (1 / 2 : ℝ≥0∞) ^ (n + 1) := by
      change μ3 ({n} ×ˢ Set.Ioc (0 : ℝ) 1) = _
      rw [μ3_slice measurableSet_Ioc, Set.inter_self, Real.volume_Ioc]
      simp
    have hpos : 0 < μ3 (piece n true) := by
      rw [hμ_slice]; exact ENNReal.pow_pos (by norm_num) _
    have : Countable ↥Γ := hΓ_ref.1.1.to_subtype
    have hcover : piece n true = ⋃ S : {S : ↥Γ // S.1 ⊆ piece n true}, S.1.1 := by
      ext p
      simp only [Set.mem_iUnion, Subtype.exists]
      constructor
      · intro hp
        have hmem : p ∈ ⋃₀ Γ := by rw [hΓ_ref.1.2.2.2]; trivial
        obtain ⟨S, hSΓ, hpS⟩ := Set.mem_sUnion.mp hmem
        rcases hSΓ with ⟨hne, S', hS', m, b, rfl⟩
        have hm : m = n := hpS.2.1.symm.trans hp.1
        have hb : b = true := by
          cases b
          · exact (hpS.2.2 hp.2).elim
          · rfl
        subst m; subst b
        exact ⟨S' ∩ piece n true, ⟨hne, S', hS', n, true, rfl⟩, Set.inter_subset_right, hpS⟩
      · rintro ⟨S, _, hsub, hpS⟩
        exact hsub hpS
    by_contra hall
    push Not at hall
    have hzero : μ3 (piece n true) = 0 := by
      rw [hcover]
      refine measure_iUnion_null fun S => ?_
      exact nonpos_iff_eq_zero.mp (hall S.1 S.2)
    exact hpos.ne' hzero
  choose S₀ hS₀_sub hS₀_pos using hex_pos
  have hS₀_inj : Function.Injective S₀ := by
    intro n₁ n₂ h
    obtain ⟨p, hp⟩ := (hΓ_ref.1.2.1 (S₀ n₁).1 (S₀ n₁).2).1
    have h1 := hS₀_sub n₁ hp
    have h2 := hS₀_sub n₂ (by rwa [← h])
    exact h1.1.symm.trans h2.1
  -- Each `S₀ n` has two distinct points `(n, x_n) ≠ (n, y_n)`.
  have hex_two : ∀ n : ℕ, ∃ p₁ ∈ (S₀ n).1, ∃ p₂ ∈ (S₀ n).1, p₁.2 ≠ p₂.2 := by
    intro n
    obtain ⟨p₁, hp₁⟩ := (hΓ_ref.1.2.1 (S₀ n).1 (S₀ n).2).1
    by_contra hall
    push Not at hall
    have hsub_sing : (S₀ n).1 ⊆ {p₁} := by
      intro p hp
      have hfst : p.1 = p₁.1 := (hS₀_sub n hp).1.trans (hS₀_sub n hp₁).1.symm
      have hsnd : p.2 = p₁.2 := hall p hp p₁ hp₁
      exact Prod.ext hfst hsnd
    have hμ_sing : μ3 ({p₁} : Set Ω3) = 0 := by
      have heq : ({p₁} : Set Ω3) = ({p₁.1} : Set ℕ) ×ˢ ({p₁.2} : Set ℝ) := by
        ext ⟨a, b⟩; simp [Prod.ext_iff]
      rw [heq, μ3_slice (MeasurableSet.singleton p₁.2)]
      have hvol : volume ({p₁.2} ∩ Set.Ioc (0 : ℝ) 1) = 0 :=
        measure_mono_null Set.inter_subset_left Real.volume_singleton
      simp [hvol]
    exact (hS₀_pos n).ne' (measure_mono_null hsub_sing hμ_sing)
  choose p₁ hp₁ p₂ hp₂ hpne using hex_two
  -- First pick an arbitrary baseline choice `c_base` on `Γ`.
  let cBase : ↥Γ → Ω3 := fun S => (hΓ_ref.1.2.1 S.1 S.2).1.some
  have hcBase : ∀ S : ↥Γ, cBase S ∈ S.1 := fun S => (hΓ_ref.1.2.1 S.1 S.2).1.some_mem
  -- For each `n`, compute the baseline `n`-th coordinate excluding `S₀ n`, and choose `p₁ n` or `p₂ n`
  -- so the total `n`-th coordinate is nonzero.
  let gBase : ↥Γ → Ell1 := fun S => (((μ3 S.1).toReal • f3 (cBase S) : V3) : Ell1)
  have hμΓ_sum : HasSum (fun S : ↥Γ => (μ3 S.1).toReal) 1 := by
    have := measure_inter_tsum_eq μ3 MeasurableSet.univ (μ3_ne_top _) hΓ_ref.1
    simpa [Set.univ_inter, μ3_univ] using this
  have hnorm_any : ∀ (c : ↥Γ → Ω3) (S : ↥Γ),
      ‖(((μ3 S.1).toReal • f3 (c S) : V3) : Ell1)‖ ≤ (μ3 S.1).toReal := fun c S => by
    change ‖(μ3 S.1).toReal • f3 (c S)‖ ≤ (μ3 S.1).toReal
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_of_le_one_right ENNReal.toReal_nonneg (norm_f3_le_one _)
  let restSum (n : ℕ) : ℝ :=
    ∑' S : ↥Γ, if S = S₀ n then 0 else gBase S n
  let pick (n : ℕ) : Ω3 :=
    if restSum n + (μ3 (S₀ n).1).toReal * (2 * (p₁ n).2 - 1) = 0 then p₂ n else p₁ n
  have hpick_mem : ∀ n : ℕ, pick n ∈ (S₀ n).1 := fun n => by
    dsimp [pick]; split_ifs; exact hp₂ n; exact hp₁ n
  have hpick_ne : ∀ n : ℕ,
      restSum n + (μ3 (S₀ n).1).toReal * (2 * (pick n).2 - 1) ≠ 0 := by
    intro n
    dsimp [pick]
    split_ifs with h0
    · intro h2
      have hμpos : 0 < (μ3 (S₀ n).1).toReal := ENNReal.toReal_pos (hS₀_pos n).ne' (μ3_ne_top _)
      have hdiff : (μ3 (S₀ n).1).toReal * (2 * ((p₁ n).2 - (p₂ n).2)) = 0 := by linarith
      have := mul_eq_zero.mp hdiff
      rcases this with hμ0 | hsub0
      · exact hμpos.ne' hμ0
      · exact hpne n (by linarith)
    · exact h0
  let c : ↥Γ → Ω3 := fun S => if h : ∃ n, S = S₀ n then pick h.choose else cBase S
  have hc : ∀ S : ↥Γ, c S ∈ S.1 := by
    intro S
    dsimp [c]
    split_ifs with h
    · have hEq : S.1 = (S₀ h.choose).1 := congrArg Subtype.val h.choose_spec
      rw [hEq]
      exact hpick_mem h.choose
    · exact hcBase S
  have hc_S₀ : ∀ n : ℕ, c (S₀ n) = pick n := by
    intro n
    have hex : ∃ m, S₀ n = S₀ m := ⟨n, rfl⟩
    simp only [c, dif_pos hex]
    have hch : hex.choose = n := hS₀_inj hex.choose_spec.symm
    rw [hch]
  -- Apply `href` to get a supposed limit `u : V3`.
  obtain ⟨u, -, hu⟩ := href Γ hΓ_ref c hc
  -- Push forward to `Ell1`: `u.1` must have EVERY coordinate `n` nonzero, contradicting `u ∈ c00Sub`.
  let incl : V3 →L[ℝ] Ell1 := c00Sub.subtypeL
  have hu_ell : HasSum (fun S : ↥Γ => incl ((μ3 S.1).toReal • f3 (c S))) (u : Ell1) :=
    hu.map incl.toAddMonoidHom incl.continuous
  have hall_ne : ∀ n : ℕ, (u : Ell1) n ≠ 0 := by
    intro n
    have hcoord := hu_ell.map (lp.evalCLM ℝ (fun _ : ℕ => ℝ) 1 n).toAddMonoidHom
      (lp.evalCLM ℝ (fun _ : ℕ => ℝ) 1 n).continuous
    have heq_other : ∀ S : ↥Γ, S ≠ S₀ n →
        (incl ((μ3 S.1).toReal • f3 (c S))) n = gBase S n := by
      intro S hne
      by_cases hS : ∃ m, S = S₀ m
      · obtain ⟨m, rfl⟩ := hS
        have hmn : m ≠ n := fun h => hne (by rw [h])
        have h1 : (c (S₀ m)).1 = m := (hS₀_sub m (hc (S₀ m))).1
        have h2 : (cBase (S₀ m)).1 = m := (hS₀_sub m (hcBase (S₀ m))).1
        change ((μ3 (S₀ m).1).toReal • f3 (c (S₀ m)) : V3).1 n =
          ((μ3 (S₀ m).1).toReal • f3 (cBase (S₀ m)) : V3).1 n
        unfold f3
        split_ifs <;> simp [h1, h2, eC00, lp.single_apply, Ne.symm hmn]
      · simp [c, hS, gBase, incl]
    have hval_S₀ : (incl ((μ3 (S₀ n).1).toReal • f3 (c (S₀ n)))) n =
        (μ3 (S₀ n).1).toReal * (2 * (pick n).2 - 1) := by
      rw [hc_S₀ n]
      have hmem : (pick n).1 = n ∧ (pick n).2 ∈ Set.Ioc (0 : ℝ) 1 := hS₀_sub n (hpick_mem n)
      change ((μ3 (S₀ n).1).toReal • f3 (pick n) : V3).1 n = _
      unfold f3
      rw [if_pos hmem.2, hmem.1]
      simp [eC00, lp.single_apply]
    have hsplit_fun : (fun S : ↥Γ => (incl ((μ3 S.1).toReal • f3 (c S))) n) =
        fun S : ↥Γ => (if S = S₀ n then 0 else gBase S n) +
          Pi.single (M := fun _ : ↥Γ => ℝ) (S₀ n) ((μ3 (S₀ n).1).toReal * (2 * (pick n).2 - 1)) S := by
      ext S
      by_cases hS : S = S₀ n
      · subst hS; rw [hval_S₀]; simp
      · rw [heq_other S hS]; simp [hS]
    have hgBase_summ : Summable gBase :=
      Summable.of_norm_bounded hμΓ_sum.summable (hnorm_any cBase)
    have hgBase_coord : Summable (fun S : ↥Γ => gBase S n) :=
      (hgBase_summ.hasSum.map (lp.evalCLM ℝ (fun _ : ℕ => ℝ) 1 n).toAddMonoidHom
        (lp.evalCLM ℝ (fun _ : ℕ => ℝ) 1 n).continuous).summable
    have hrest_summ : Summable (fun S : ↥Γ => if S = S₀ n then 0 else gBase S n) := by
      refine Summable.of_norm_bounded hgBase_coord.abs fun S => ?_
      split_ifs <;> simp
    have hsum_comb : HasSum (fun S : ↥Γ => (incl ((μ3 S.1).toReal • f3 (c S))) n)
        (restSum n + (μ3 (S₀ n).1).toReal * (2 * (pick n).2 - 1)) := by
      rw [hsplit_fun]
      have hsing : HasSum
          (Pi.single (M := fun _ : ↥Γ => ℝ) (S₀ n) ((μ3 (S₀ n).1).toReal * (2 * (pick n).2 - 1)))
          ((μ3 (S₀ n).1).toReal * (2 * (pick n).2 - 1)) := by
        simpa using hasSum_single (S₀ n) (f := Pi.single (M := fun _ : ↥Γ => ℝ) (S₀ n)
          ((μ3 (S₀ n).1).toReal * (2 * (pick n).2 - 1))) (fun S hS => Pi.single_eq_of_ne hS _)
      exact hrest_summ.hasSum.add hsing
    have hu_eq : (u : Ell1) n = restSum n + (μ3 (S₀ n).1).toReal * (2 * (pick n).2 - 1) :=
      hcoord.unique hsum_comb
    rw [hu_eq]
    exact hpick_ne n
  have huniv_fin : (Set.univ : Set ℕ).Finite :=
    u.2.subset fun n _ => hall_ne n
  exact Set.infinite_univ huniv_fin

theorem part3 :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℝ V) (_ : TopologicalSpace V)
      (_ : IsTopologicalAddGroup V) (_ : ContinuousSMul ℝ V) (_ : T0Space V)
      (_ : LocallyConvexSpace ℝ V)
      (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (f : Ω → V) (v : V),
      HasFinSubRLIntegral μ f v ∧ ¬ HasRLIntegral μ f v :=
  ⟨V3, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, Ω3, inferInstance, μ3, f3, 0, part3_hasFinSub, part3_not_hasRL⟩

end Part3

end OMA.P108694

theorem OMA.solution : type_of% @OMA.S_mo_108694.main :=
  ⟨OMA.P108694.part1, OMA.P108694.part2, OMA.P108694.part3⟩
