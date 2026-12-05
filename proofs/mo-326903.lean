import OMAStatements.S_mo_326903
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Proof of `mo-326903`: complete phase transition of spherical packing numbers `A_d(n)` at
`d = √2`.

1. For `0 < d < √2`, set `δ = d^2 / 4 < 1/2` and embed the Boolean hypercube `{± 1/√n}^n ⊂ S^{n-1}`.
   A maximal packing `T` of pairwise Hamming distance `≥ δ n` covers `{±1}^n` by Hamming balls of
   radius `< δ n`, whose size is bounded via `∑_x r^{wt(x)} = (1 + r)^n` at `r = δ / (1 - δ) < 1`,
   yielding `|T| ≥ (2 (1 - δ)^{1 - δ} δ^δ)^n` with base strictly greater than `1`.
2. At `d = √2`, the cross-polytope `{±e_1, ..., ±e_n}` achieves `2n`, and projecting onto `v^⊥`
   proves by induction on dimension that any set of unit vectors with pairwise nonpositive inner
   products has size at most `2n`.
3. For `d > √2`, expanding `0 ≤ ‖∑_{x ∈ S} x‖^2` gives Rankin's bound `|S| ≤ d^2 / (d^2 - 2)`
   independent of dimension `n`. -/

namespace MO326903Proof

open OMA.S_mo_326903
open scoped RealInnerProductSpace

private lemma inner_le_of_dist_ge {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y : E} {d : ℝ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hd : 0 ≤ d) (hxy : d ≤ ‖x - y‖) :
    ⟪x, y⟫ ≤ 1 - d ^ 2 / 2 := by
  have h1 : d ^ 2 ≤ ‖x - y‖ ^ 2 := pow_le_pow_left₀ hd hxy 2
  rw [norm_sub_sq_real, hx, hy] at h1
  linarith

private lemma dist_ge_of_inner_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y : E} {d : ℝ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hxy : ⟪x, y⟫ ≤ 1 - d ^ 2 / 2) :
    d ≤ ‖x - y‖ := by
  have h1 : d ^ 2 ≤ ‖x - y‖ ^ 2 := by
    rw [norm_sub_sq_real, hx, hy]
    linarith
  nlinarith [norm_nonneg (x - y)]

/-- Part 1: For `0 < d < √2`, maximum packing size on `S^{n-1}` grows exponentially in `n`. -/
private lemma exp_lower_bound (d : ℝ) (hd0 : 0 < d) (hd2 : d < Real.sqrt 2) :
    ∃ c : ℝ, 1 < c ∧ ∀ n : ℕ, 1 ≤ n →
      ∃ S : Finset (EuclideanSpace ℝ (Fin n)),
        IsSphericalPacking n d S ∧ c ^ n ≤ (S.card : ℝ) := by
  have hd2_sq : d ^ 2 < 2 := by
    have h := pow_lt_pow_left₀ hd2 hd0.le (by norm_num : 2 ≠ 0)
    rwa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at h
  set δ : ℝ := d ^ 2 / 4 with hδ_def
  have hδ0 : 0 < δ := by positivity
  have hδ_half : δ < 1 / 2 := by linarith
  have h1δ_pos : 0 < 1 - δ := by linarith
  set r : ℝ := δ / (1 - δ) with hr_def
  have hr_pos : 0 < r := div_pos hδ0 h1δ_pos
  have hr_lt1 : r < 1 := (div_lt_one h1δ_pos).mpr (by linarith)
  have h1r_eq : 1 + r = (1 - δ)⁻¹ := by
    rw [hr_def]; field_simp [h1δ_pos.ne']; ring
  set c : ℝ := 2 * r ^ δ / (1 + r) with hc_def
  have hc_eq : c = 2 * (1 - δ) ^ (1 - δ) * δ ^ δ := by
    rw [hc_def, h1r_eq, div_inv_eq_mul, hr_def, Real.div_rpow hδ0.le h1δ_pos.le]
    have hpow : (1 - δ) ^ (1 - δ) = (1 - δ) / (1 - δ) ^ δ := by
      rw [Real.rpow_sub h1δ_pos, Real.rpow_one]
    rw [hpow]
    ring
  have hc_gt1 : 1 < c := by
    have ha_pos : (0 : ℝ) < (2 * (1 - δ))⁻¹ := inv_pos.mpr (by linarith)
    have hb_pos : (0 : ℝ) < (2 * δ)⁻¹ := inv_pos.mpr (by linarith)
    have ha_ne1 : (2 * (1 - δ))⁻¹ ≠ 1 := by
      intro h; have := inv_eq_one.mp h; linarith
    have hb_ne1 : (2 * δ)⁻¹ ≠ 1 := by
      intro h; have := inv_eq_one.mp h; linarith
    have hloga : Real.log (2 * (1 - δ))⁻¹ < (2 * (1 - δ))⁻¹ - 1 :=
      Real.log_lt_sub_one_of_pos ha_pos ha_ne1
    have hlogb : Real.log (2 * δ)⁻¹ < (2 * δ)⁻¹ - 1 :=
      Real.log_lt_sub_one_of_pos hb_pos hb_ne1
    have hsum_lt : (1 - δ) * Real.log (2 * (1 - δ))⁻¹ + δ * Real.log (2 * δ)⁻¹ < 0 := by
      have h1 : (1 - δ) * Real.log (2 * (1 - δ))⁻¹ < (1 - δ) * ((2 * (1 - δ))⁻¹ - 1) :=
        mul_lt_mul_of_pos_left hloga h1δ_pos
      have h2 : δ * Real.log (2 * δ)⁻¹ < δ * ((2 * δ)⁻¹ - 1) :=
        mul_lt_mul_of_pos_left hlogb hδ0
      have hrhs : (1 - δ) * ((2 * (1 - δ))⁻¹ - 1) + δ * ((2 * δ)⁻¹ - 1) = 0 := by
        field_simp [h1δ_pos.ne', hδ0.ne']; ring
      linarith
    have hc_pos : 0 < c := by
      rw [hc_eq]
      exact mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos h1δ_pos _))
        (Real.rpow_pos_of_pos hδ0 _)
    have hlogc_pos : 0 < Real.log c := by
      rw [hc_eq, Real.log_mul (by positivity) (Real.rpow_pos_of_pos hδ0 _).ne',
        Real.log_mul (by norm_num) (Real.rpow_pos_of_pos h1δ_pos _).ne',
        Real.log_rpow h1δ_pos, Real.log_rpow hδ0]
      rw [Real.log_inv, Real.log_inv, Real.log_mul (by norm_num) h1δ_pos.ne',
        Real.log_mul (by norm_num) hδ0.ne'] at hsum_lt
      linarith
    have hexp := Real.exp_lt_exp.mpr hlogc_pos
    rwa [Real.exp_zero, Real.exp_log hc_pos] at hexp
  refine ⟨c, hc_gt1, fun n hn => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  let vec : (Fin n → Bool) → EuclideanSpace ℝ (Fin n) := fun b =>
    WithLp.toLp 2 (fun i => if b i then (Real.sqrt (n : ℝ))⁻¹ else -(Real.sqrt (n : ℝ))⁻¹)
  have hvec_norm : ∀ b, ‖vec b‖ = 1 := by
    intro b
    have hsq : ‖vec b‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hterm : ∀ i : Fin n, ‖(vec b).ofLp i‖ ^ 2 = (n : ℝ)⁻¹ := by
        intro i
        change ‖if b i then (Real.sqrt (n : ℝ))⁻¹ else -(Real.sqrt (n : ℝ))⁻¹‖ ^ 2 = (n : ℝ)⁻¹
        cases b i <;> simp [Real.norm_eq_abs, sq_abs, Real.sq_sqrt hn_pos.le]
      simp_rw [hterm]
      simp [Finset.sum_const, hn_pos.ne']
    nlinarith [norm_nonneg (vec b)]
  have hvec_inj : Function.Injective vec := by
    intro a b hab
    ext i
    have hi : (vec a).ofLp i = (vec b).ofLp i := congrArg (fun v => v.ofLp i) hab
    change (if a i then (Real.sqrt (n : ℝ))⁻¹ else -(Real.sqrt (n : ℝ))⁻¹) =
      (if b i then (Real.sqrt (n : ℝ))⁻¹ else -(Real.sqrt (n : ℝ))⁻¹) at hi
    have hne : (Real.sqrt (n : ℝ))⁻¹ ≠ -(Real.sqrt (n : ℝ))⁻¹ := by
      intro heq
      have hpos : (0 : ℝ) < (Real.sqrt (n : ℝ))⁻¹ := inv_pos.mpr hsqn_pos
      linarith
    cases ha : a i <;> cases hb : b i <;> simp_all
  let hdist : (Fin n → Bool) → (Fin n → Bool) → ℕ := fun a b =>
    (Finset.univ.filter (fun i : Fin n => a i ≠ b i)).card
  have hvec_dist_sq : ∀ a b, ‖vec a - vec b‖ ^ 2 = (4 / (n : ℝ)) * (hdist a b : ℝ) := by
    intro a b
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ i : Fin n,
        ‖(vec a - vec b).ofLp i‖ ^ 2 = if a i ≠ b i then (4 / (n : ℝ)) else 0 := by
      intro i
      change ‖(if a i then (Real.sqrt (n : ℝ))⁻¹ else -(Real.sqrt (n : ℝ))⁻¹) -
        (if b i then (Real.sqrt (n : ℝ))⁻¹ else -(Real.sqrt (n : ℝ))⁻¹)‖ ^ 2 = _
      cases ha : a i <;> cases hb : b i
      · simp
      · simp only [Bool.false_eq_true, ↓reduceIte, ne_eq, not_false_eq_true]
        have : -(Real.sqrt (n : ℝ))⁻¹ - (Real.sqrt (n : ℝ))⁻¹ = -2 * (Real.sqrt (n : ℝ))⁻¹ := by ring
        rw [this, norm_mul, norm_neg, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsqn_pos), mul_pow, inv_pow,
          Real.sq_sqrt hn_pos.le]
        ring
      · simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, ne_eq, not_false_eq_true]
        have : (Real.sqrt (n : ℝ))⁻¹ - -(Real.sqrt (n : ℝ))⁻¹ = 2 * (Real.sqrt (n : ℝ))⁻¹ := by ring
        rw [this, norm_mul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsqn_pos), mul_pow, inv_pow,
          Real.sq_sqrt hn_pos.le]
        ring
      · simp
    simp_rw [hterm]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_comm]
  let Good : Finset (Finset (Fin n → Bool)) :=
    Finset.univ.filter (fun T => ∀ a ∈ T, ∀ b ∈ T, a ≠ b → δ * (n : ℝ) ≤ (hdist a b : ℝ))
  have hGood_ne : Good.Nonempty := ⟨∅, by simp [Good]⟩
  obtain ⟨T, hT_mem, hT_max⟩ := Finset.exists_max_image Good Finset.card hGood_ne
  have hT_good : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → δ * (n : ℝ) ≤ (hdist a b : ℝ) :=
    (Finset.mem_filter.mp hT_mem).2
  let ball : (Fin n → Bool) → Finset (Fin n → Bool) := fun a =>
    Finset.univ.filter (fun x => (hdist x a : ℝ) < δ * (n : ℝ))
  have hcover : (Finset.univ : Finset (Fin n → Bool)) ⊆ T.biUnion ball := by
    intro x _
    by_contra hx
    simp only [Finset.mem_biUnion, ball, Finset.mem_filter, Finset.mem_univ, true_and,
      not_exists, not_and, not_lt] at hx
    have hx_not_mem : x ∉ T := by
      intro hxT
      have h0 := hx x hxT
      have hhd0 : hdist x x = 0 := by simp [hdist]
      rw [hhd0, Nat.cast_zero] at h0
      have : 0 < δ * (n : ℝ) := mul_pos hδ0 hn_pos
      linarith
    have hins_good : insert x T ∈ Good := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun a ha b hb hab => ?_⟩
      rcases Finset.mem_insert.mp ha with rfl | haT <;>
        rcases Finset.mem_insert.mp hb with rfl | hbT
      · exact absurd rfl hab
      · exact hx b hbT
      · have hsymm : hdist a b = hdist b a := by
          simp only [hdist]
          congr 1; ext i; simp [ne_comm]
        rw [hsymm]
        exact hx a haT
      · exact hT_good a haT b hbT hab
    have hle := hT_max (insert x T) hins_good
    rw [Finset.card_insert_of_notMem hx_not_mem] at hle
    omega
  let ball0 : Finset (Fin n → Bool) := ball (fun _ => false)
  have hball_card : ∀ a, (ball a).card = ball0.card := by
    intro a
    refine Finset.card_bij (fun x _ => fun i => xor (x i) (a i)) ?_ ?_ ?_
    · intro x hx
      simp only [ball0, ball, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      have heq : hdist (fun i => xor (x i) (a i)) (fun _ => false) = hdist x a := by
        simp only [hdist]
        exact congrArg Finset.card (Finset.filter_congr fun i _ => by cases x i <;> cases a i <;> simp)
      rwa [heq]
    · intro x₁ _ x₂ _ heq
      ext i
      have hi : xor (x₁ i) (a i) = xor (x₂ i) (a i) := congrFun heq i
      cases h1 : x₁ i <;> cases h2 : x₂ i <;> cases ha : a i <;> simp_all
    · intro y hy
      refine ⟨fun i => xor (y i) (a i), ?_, ?_⟩
      · simp only [ball0, ball, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        have heq : hdist (fun i => xor (y i) (a i)) a = hdist y (fun _ => false) := by
          simp only [hdist]
          exact congrArg Finset.card (Finset.filter_congr fun i _ => by cases y i <;> cases a i <;> simp)
        rwa [heq]
      · ext i; cases h1 : y i <;> cases h2 : a i <;> simp [h1, h2]
  have hcard_cover : 2 ^ n ≤ T.card * ball0.card := by
    calc 2 ^ n = (Finset.univ : Finset (Fin n → Bool)).card := by simp
      _ ≤ (T.biUnion ball).card := Finset.card_le_card hcover
      _ ≤ ∑ a ∈ T, (ball a).card := Finset.card_biUnion_le
      _ = ∑ _a ∈ T, ball0.card := Finset.sum_congr rfl (fun a _ => hball_card a)
      _ = T.card * ball0.card := by simp
  have hball0_bound : (ball0.card : ℝ) * r ^ (δ * (n : ℝ)) ≤ (1 + r) ^ n := by
    have hterm_le : ∀ x ∈ ball0,
        r ^ (δ * (n : ℝ)) ≤ ∏ i : Fin n, (if x i then r else 1) := by
      intro x hx
      have hlt : (hdist x (fun _ => false) : ℝ) < δ * (n : ℝ) :=
        (Finset.mem_filter.mp hx).2
      have hprod_eq : (∏ i : Fin n, (if x i then r else 1)) =
          r ^ (hdist x (fun _ => false)) := by
        rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
        congr 1
        simp only [hdist]
        congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        cases x i <;> simp
      rw [hprod_eq, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge hr_pos hr_lt1.le hlt.le
    have hsum_ball : (ball0.card : ℝ) * r ^ (δ * (n : ℝ)) ≤
        ∑ x ∈ ball0, ∏ i : Fin n, (if x i then r else 1) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum hterm_le
    have hsum_all : ∑ x ∈ ball0, ∏ i : Fin n, (if x i then r else 1) ≤
        ∑ x : Fin n → Bool, ∏ i : Fin n, (if x i then r else 1) := by
      refine Finset.sum_le_univ_sum_of_nonneg fun x => ?_
      exact Finset.prod_nonneg fun i _ => by cases x i <;> positivity
    have hprod_sum : (∑ x : Fin n → Bool, ∏ i : Fin n, (if x i then r else 1)) = (1 + r) ^ n := by
      have := Fintype.prod_sum (fun (_ : Fin n) (b : Bool) => if b then r else (1 : ℝ))
      rw [← this]
      simp [add_comm]
    linarith
  have hT_card_ge : c ^ n ≤ (T.card : ℝ) := by
    have h1 : (2 : ℝ) ^ n ≤ (T.card : ℝ) * (ball0.card : ℝ) := by exact_mod_cast hcard_cover
    have h2 : (2 : ℝ) ^ n * r ^ (δ * (n : ℝ)) ≤ (T.card : ℝ) * (1 + r) ^ n := by
      calc (2 : ℝ) ^ n * r ^ (δ * (n : ℝ))
          ≤ ((T.card : ℝ) * (ball0.card : ℝ)) * r ^ (δ * (n : ℝ)) :=
            mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hr_pos.le _)
        _ = (T.card : ℝ) * ((ball0.card : ℝ) * r ^ (δ * (n : ℝ))) := by ring
        _ ≤ (T.card : ℝ) * (1 + r) ^ n :=
            mul_le_mul_of_nonneg_left hball0_bound (Nat.cast_nonneg _)
    have hcn : c ^ n = (2 : ℝ) ^ n * r ^ (δ * (n : ℝ)) / (1 + r) ^ n := by
      rw [hc_def, div_pow, mul_pow, ← Real.rpow_natCast (r ^ δ), ← Real.rpow_mul hr_pos.le]
    rw [hcn]
    exact (div_le_iff₀ (pow_pos (by linarith) n)).mpr h2
  refine ⟨T.image vec, ⟨?_, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hx
    exact hvec_norm b
  · intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    have hab : a ≠ b := fun h => hxy (congrArg vec h)
    have hhd := hT_good a ha b hb hab
    have hsq : d ^ 2 ≤ ‖vec a - vec b‖ ^ 2 := by
      rw [hvec_dist_sq]
      have : d ^ 2 = (4 / (n : ℝ)) * (δ * (n : ℝ)) := by
        rw [hδ_def]; field_simp [hn_pos.ne']
      rw [this]
      exact mul_le_mul_of_nonneg_left hhd (by positivity)
    nlinarith [norm_nonneg (vec a - vec b)]
  · rwa [Finset.card_image_of_injective T hvec_inj]

/-- Part 2 upper bound: any finite set of unit vectors in an `n`-dimensional real inner product
space with pairwise nonpositive inner products has cardinality at most `2 * n`. -/
private lemma card_le_two_mul_finrank :
    ∀ (n : ℕ) {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
      Module.finrank ℝ E = n →
      ∀ S : Finset E, (∀ x ∈ S, ‖x‖ = 1) → (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ⟪x, y⟫ ≤ 0) →
      S.card ≤ 2 * n := by
  intro n
  induction n with
  | zero =>
    intro E _ _ _ hfin S hnorm _
    have hsub : Subsingleton E := Module.finrank_zero_iff.mp hfin
    have hS : S = ∅ := by
      ext x
      simp only [Finset.notMem_empty, iff_false]
      intro hx
      have h0 : x = 0 := Subsingleton.elim x 0
      have h1 := hnorm x hx
      rw [h0, norm_zero] at h1
      norm_num at h1
    simp [hS]
  | succ n ih =>
    intro E _ _ _ hfin S hnorm hinner
    classical
    by_cases hS : S = ∅
    · simp [hS]
    obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hS
    have hv_norm : ‖v‖ = 1 := hnorm v hv
    have hv_ne : v ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hv_norm; norm_num at hv_norm
    let K : Submodule ℝ E := ℝ ∙ v
    let F : Submodule ℝ E := Kᗮ
    have hK_fin : Module.finrank ℝ K = 1 := finrank_span_singleton hv_ne
    have hF_fin : Module.finrank ℝ F = n := by
      have hsum := Submodule.finrank_add_finrank_orthogonal K
      change Module.finrank ℝ K + Module.finrank ℝ F = Module.finrank ℝ E at hsum
      omega
    let S' : Finset E := (S.erase v).erase (-v)
    have herase_le : ∀ (A : Finset E) (a : E), A.card ≤ (A.erase a).card + 1 := by
      intro A a
      by_cases ha : a ∈ A
      · rw [Finset.card_erase_of_mem ha]
        have := Finset.card_pos.mpr ⟨a, ha⟩
        omega
      · rw [Finset.erase_eq_of_notMem ha]
        omega
    have hS_le : S.card ≤ S'.card + 2 := by
      have h1 : (S.erase v).card ≤ S'.card + 1 := herase_le (S.erase v) (-v)
      have h2 := herase_le S v
      omega
    have hw_mem : ∀ x : E, x - ⟪v, x⟫ • v ∈ F := by
      intro x
      rw [Submodule.mem_orthogonal]
      intro u hu
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hu
      rw [inner_smul_left, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
        hv_norm, one_pow, mul_one, sub_self, mul_zero]
    let w : E → F := fun x => ⟨x - ⟪v, x⟫ • v, hw_mem x⟩
    have hw_ne : ∀ x ∈ S', w x ≠ 0 := by
      intro x hx h0
      have hxS : x ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)
      have hx_ne_v : x ≠ v := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)
      have hx_ne_neg : x ≠ -v := Finset.ne_of_mem_erase hx
      have hxeq : x = ⟪v, x⟫ • v := sub_eq_zero.mp (congrArg Subtype.val h0)
      have h1 : ‖x‖ = |⟪v, x⟫| := by
        conv_lhs => rw [hxeq]
        rw [norm_smul, Real.norm_eq_abs, hv_norm, mul_one]
      rw [hnorm x hxS] at h1
      rcases eq_or_eq_neg_of_abs_eq h1.symm with hpos | hneg
      · exact hx_ne_v (by rw [hxeq, hpos, one_smul])
      · exact hx_ne_neg (by rw [hxeq, hneg, neg_one_smul])
    let u : E → F := fun x => (‖w x‖⁻¹ : ℝ) • w x
    have hu_norm : ∀ x ∈ S', ‖u x‖ = 1 := by
      intro x hx
      have hpos : 0 < ‖w x‖ := norm_pos_iff.mpr (hw_ne x hx)
      simp only [u, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
        inv_mul_cancel₀ hpos.ne']
    have hu_inner : ∀ x ∈ S', ∀ y ∈ S', x ≠ y → ⟪u x, u y⟫ ≤ 0 := by
      intro x hx y hy hxy
      have hxS : x ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)
      have hyS : y ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy)
      have hx_ne_v : x ≠ v := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)
      have hy_ne_v : y ≠ v := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hy)
      have hwx_wy : ⟪w x, w y⟫ = ⟪x, y⟫ - ⟪v, x⟫ * ⟪v, y⟫ := by
        change ⟪x - ⟪v, x⟫ • v, y - ⟪v, y⟫ • v⟫ = _
        rw [inner_sub_left, inner_sub_right, inner_sub_right,
          inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
          real_inner_self_eq_norm_sq, hv_norm, one_pow, mul_one,
          real_inner_comm x v]
        simp only [conj_trivial]
        ring
      have hvx : ⟪v, x⟫ ≤ 0 := hinner v hv x hxS hx_ne_v.symm
      have hvy : ⟪v, y⟫ ≤ 0 := hinner v hv y hyS hy_ne_v.symm
      have hxy_le : ⟪x, y⟫ ≤ 0 := hinner x hxS y hyS hxy
      have hww_le : ⟪w x, w y⟫ ≤ 0 := by
        rw [hwx_wy]
        nlinarith
      simp only [u, inner_smul_left, inner_smul_right, conj_trivial]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg _))
        (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg _)) hww_le)
    have hu_inj : Set.InjOn u S' := by
      intro x hx y hy huxy
      by_contra hne
      have hle := hu_inner x hx y hy hne
      rw [huxy, real_inner_self_eq_norm_sq, hu_norm y hy] at hle
      norm_num at hle
    have himg_card : (S'.image u).card ≤ 2 * n := by
      apply ih hF_fin (S'.image u)
      · intro z hz
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
        exact hu_norm x hx
      · intro z₁ hz₁ z₂ hz₂ hne
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz₁
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz₂
        exact hu_inner x hx y hy (fun h => hne (congrArg u h))
    rw [Finset.card_image_of_injOn hu_inj] at himg_card
    omega

/-- Part 2: At `d = √2`, the exact maximum packing size on `S^{n-1}` is `2 * n`. -/
private lemma exact_sqrt_two (n : ℕ) :
    (∃ S : Finset (EuclideanSpace ℝ (Fin n)),
      IsSphericalPacking n (Real.sqrt 2) S ∧ S.card = 2 * n) ∧
    (∀ S : Finset (EuclideanSpace ℝ (Fin n)),
      IsSphericalPacking n (Real.sqrt 2) S → S.card ≤ 2 * n) := by
  constructor
  · let pos : Fin n → EuclideanSpace ℝ (Fin n) := fun i => EuclideanSpace.single i (1 : ℝ)
    let neg : Fin n → EuclideanSpace ℝ (Fin n) := fun i => EuclideanSpace.single i (-1 : ℝ)
    let Spos := Finset.univ.image pos
    let Sneg := Finset.univ.image neg
    have hpos_inj : Function.Injective pos := by
      intro i j hij
      by_contra hne
      have h := congrArg (fun v : EuclideanSpace ℝ (Fin n) => v.ofLp i) hij
      simp [pos, hne] at h
    have hneg_inj : Function.Injective neg := by
      intro i j hij
      by_contra hne
      have h := congrArg (fun v : EuclideanSpace ℝ (Fin n) => v.ofLp i) hij
      simp [neg, hne] at h
    have hdisj : Disjoint Spos Sneg := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx1
      obtain ⟨j, _, heq⟩ := Finset.mem_image.mp hx2
      have h := congrArg (fun v : EuclideanSpace ℝ (Fin n) => v.ofLp i) heq
      by_cases hij : i = j
      · subst hij; simp [pos, neg] at h; norm_num at h
      · simp [pos, neg, hij] at h
    refine ⟨Spos ∪ Sneg, ⟨?_, ?_⟩, ?_⟩
    · intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        simp [pos]
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        simp [neg]
    · intro x hx y hy hxy
      have hinner_le : ⟪x, y⟫ ≤ 0 := by
        rcases Finset.mem_union.mp hx with hx | hx <;>
          rcases Finset.mem_union.mp hy with hy | hy
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
          have hij : i ≠ j := fun h => hxy (congrArg pos h)
          simp [pos, EuclideanSpace.inner_single_left, hij]
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
          by_cases hij : i = j
          · subst hij
            simp [pos, neg, EuclideanSpace.inner_single_left]
          · simp [pos, neg, EuclideanSpace.inner_single_left, hij]
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
          by_cases hij : i = j
          · subst hij
            simp [pos, neg, EuclideanSpace.inner_single_left]
          · simp [pos, neg, EuclideanSpace.inner_single_left, hij]
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
          have hij : i ≠ j := fun h => hxy (congrArg neg h)
          simp [neg, EuclideanSpace.inner_single_left, hij]
      have hx1 : ‖x‖ = 1 := by
        rcases Finset.mem_union.mp hx with hx | hx
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; simp [pos]
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; simp [neg]
      have hy1 : ‖y‖ = 1 := by
        rcases Finset.mem_union.mp hy with hy | hy
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy; simp [pos]
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy; simp [neg]
      apply dist_ge_of_inner_le hx1 hy1
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      linarith
    · rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hpos_inj,
        Finset.card_image_of_injective _ hneg_inj, Finset.card_univ, Fintype.card_fin]
      ring
  · intro S ⟨hnorm, hsep⟩
    apply card_le_two_mul_finrank n (finrank_euclideanSpace_fin (𝕜 := ℝ)) S hnorm
    intro x hx y hy hxy
    have h := inner_le_of_dist_ge (hnorm x hx) (hnorm y hy) (Real.sqrt_nonneg 2) (hsep x hx y hy hxy)
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at h
    linarith

/-- Part 3: For every `d > √2`, packing size is bounded by `d^2 / (d^2 - 2)` independently of `n`. -/
private lemma const_upper_bound (d : ℝ) (hd : Real.sqrt 2 < d) :
    ∃ C : ℝ, ∀ (n : ℕ) (S : Finset (EuclideanSpace ℝ (Fin n))),
      IsSphericalPacking n d S → (S.card : ℝ) ≤ C := by
  have hd_pos : 0 < d := lt_of_le_of_lt (Real.sqrt_nonneg 2) hd
  have hd2_gt2 : 2 < d ^ 2 := by
    have h := pow_lt_pow_left₀ hd (Real.sqrt_nonneg 2) (by norm_num : 2 ≠ 0)
    rwa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at h
  refine ⟨d ^ 2 / (d ^ 2 - 2), fun n S ⟨hnorm, hsep⟩ => ?_⟩
  by_cases hS : S.card = 0
  · rw [hS, Nat.cast_zero]
    exact div_nonneg (sq_nonneg d) (by linarith)
  have hsum_sq : 0 ≤ ∑ x ∈ S, ∑ y ∈ S, ⟪x, y⟫ := by
    have h : ‖∑ x ∈ S, x‖ ^ 2 = ∑ x ∈ S, ∑ y ∈ S, ⟪x, y⟫ := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      exact Finset.sum_congr rfl fun x _ => inner_sum _ _ _
    rw [← h]
    exact sq_nonneg _
  have hbound : ∑ x ∈ S, ∑ y ∈ S, ⟪x, y⟫ ≤
      (S.card : ℝ) + (S.card : ℝ) * ((S.card : ℝ) - 1) * (1 - d ^ 2 / 2) := by
    have hinner_split : ∀ x ∈ S,
        ∑ y ∈ S, ⟪x, y⟫ ≤ 1 + ((S.card : ℝ) - 1) * (1 - d ^ 2 / 2) := by
      intro x hx
      rw [← Finset.add_sum_erase S _ hx, real_inner_self_eq_norm_sq, hnorm x hx, one_pow]
      have herase : ∑ y ∈ S.erase x, ⟪x, y⟫ ≤
          ∑ _y ∈ S.erase x, (1 - d ^ 2 / 2) :=
        Finset.sum_le_sum fun y hy =>
          inner_le_of_dist_ge (hnorm x hx) (hnorm y (Finset.mem_of_mem_erase hy))
            hd_pos.le (hsep x hx y (Finset.mem_of_mem_erase hy) (Finset.ne_of_mem_erase hy).symm)
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hx,
        Nat.cast_sub (Finset.card_pos.mpr ⟨x, hx⟩), Nat.cast_one] at herase
      linarith
    calc ∑ x ∈ S, ∑ y ∈ S, ⟪x, y⟫
        ≤ ∑ _x ∈ S, (1 + ((S.card : ℝ) - 1) * (1 - d ^ 2 / 2)) := Finset.sum_le_sum hinner_split
      _ = (S.card : ℝ) * (1 + ((S.card : ℝ) - 1) * (1 - d ^ 2 / 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (S.card : ℝ) + (S.card : ℝ) * ((S.card : ℝ) - 1) * (1 - d ^ 2 / 2) := by ring
  have hcard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hS)
  have hlin : (S.card : ℝ) * (d ^ 2 - 2) ≤ d ^ 2 := by nlinarith
  exact (le_div_iff₀ (by linarith)).mpr hlin

private theorem solve :
    (∀ d : ℝ, 0 < d → d < Real.sqrt 2 →
      ∃ c : ℝ, 1 < c ∧ ∀ n : ℕ, 1 ≤ n →
        ∃ S : Finset (EuclideanSpace ℝ (Fin n)),
          IsSphericalPacking n d S ∧ c ^ n ≤ (S.card : ℝ)) ∧
    (∀ n : ℕ,
      (∃ S : Finset (EuclideanSpace ℝ (Fin n)),
        IsSphericalPacking n (Real.sqrt 2) S ∧ S.card = 2 * n) ∧
      (∀ S : Finset (EuclideanSpace ℝ (Fin n)),
        IsSphericalPacking n (Real.sqrt 2) S → S.card ≤ 2 * n)) ∧
    (∀ d : ℝ, Real.sqrt 2 < d →
      ∃ C : ℝ, ∀ (n : ℕ) (S : Finset (EuclideanSpace ℝ (Fin n))),
        IsSphericalPacking n d S → (S.card : ℝ) ≤ C) :=
  ⟨exp_lower_bound, exact_sqrt_two, const_upper_bound⟩

end MO326903Proof

theorem OMA.solution : type_of% @OMA.S_mo_326903.main := MO326903Proof.solve
