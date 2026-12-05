import OMAReductions.R_Bugeaud32_adamczewski_faverjon_R1
import Mathlib

/-! # Scalar Mahler equation and reduction to the rational-point value theorem -/

namespace OMA.Bugeaud32RoundOne

open Polynomial
open scoped BigOperators

/-- Push one state from depth i to depth i+d using polynomial weights. -/
private theorem commonDepth {T : Type*} [Fintype T] {k : ℕ} (hk : 0 < k)
    (F : T → ℂ → ℂ) (tr : T → Fin k → T)
    (step : ∀ s z, ‖z‖ < 1 → F s z = ∑ j : Fin k, z ^ j.val * F (tr s j) (z ^ k))
    (d i : ℕ) (s : T) :
    ∃ row : T → ℚ[X], ∀ z : ℂ, ‖z‖ < 1 →
      F s (z ^ (k ^ i)) = ∑ t, aeval z (row t) * F t (z ^ (k ^ (i + d))) := by
  classical
  induction d generalizing i s with
  | zero =>
    refine ⟨fun t => if s = t then 1 else 0, ?_⟩
    intro z _
    simp [apply_ite]
  | succ d ih =>
    choose r hr using fun j : Fin k => ih (i + 1) (tr s j)
    refine ⟨fun t => ∑ j : Fin k, X ^ (k ^ i * j.val) * r j t, ?_⟩
    intro z hz
    have hz' : ‖z ^ (k ^ i)‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hz (pow_pos hk _).ne'
    rw [step s _ hz']
    have hnext : (z ^ (k ^ i)) ^ k = z ^ (k ^ (i + 1)) := by
      rw [← pow_mul, pow_succ]
    simp_rw [hnext, fun j => hr j z hz, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    simp only [map_sum, map_mul, map_pow, aeval_X, Finset.sum_mul, pow_mul,
      Nat.add_right_comm i 1 d, Nat.add_assoc, mul_assoc]

noncomputable def series (a : ℕ → ℕ) (z : ℂ) : ℂ := ∑' n, (a n : ℂ) * z ^ n

theorem series_real (a : ℕ → ℕ) (x : ℝ) :
    series a x = ((∑' n, (a n : ℝ) * x ^ n : ℝ) : ℂ) := by
  simp [series, Complex.ofReal_tsum]

theorem series_expansion {a : ℕ → ℕ} {B : ℕ} (h : ∀ n, a n ≤ B) :
    HasFPowerSeriesOnBall (series a)
      (FormalMultilinearSeries.ofScalars ℂ (fun n => (a n : ℂ))) 0 1 := by
  let p := FormalMultilinearSeries.ofScalars ℂ (fun n => (a n : ℂ))
  have hr : (1 : ENNReal) ≤ p.radius := by
    apply p.le_radius_of_bound (r := (1 : NNReal)) (B : ℝ)
    intro n
    simpa [p, FormalMultilinearSeries.ofScalars_norm] using
      (show (a n : ℝ) ≤ (B : ℝ) by exact_mod_cast h n)
  have heq : series a = p.sum := by
    funext z
    exact (FormalMultilinearSeries.ofScalars_sum_eq (fun n => (a n : ℂ)) z).symm
  rw [heq]
  exact (p.hasFPowerSeriesOnBall (lt_of_lt_of_le zero_lt_one hr)).mono zero_lt_one hr

theorem analytic_series {a : ℕ → ℕ} {B : ℕ} (h : ∀ n, a n ≤ B) :
    AnalyticOnNhd ℂ (series a) (Metric.ball 0 1) := by
  intro z hz
  apply (series_expansion h).analyticAt_of_mem
  change z ∈ Metric.eball (0 : ℂ) ((1 : NNReal) : ENNReal)
  simpa only [Metric.eball_coe, NNReal.coe_one] using hz

private theorem complex_step {T : Type*} {k B : ℕ} (hk : 0 < k)
    (a : T → ℕ → ℕ) (hb : ∀ t n, a t n ≤ B) (tr : T → Fin k → T)
    (step : ∀ s (x : ℝ), |x| < 1 →
      ∑' n, (a s n : ℝ) * x ^ n =
        ∑ j : Fin k, x ^ j.val * ∑' n, (a (tr s j) n : ℝ) * (x ^ k) ^ n)
    (s : T) (z : ℂ) (hz : ‖z‖ < 1) :
    series (a s) z = ∑ j : Fin k, z ^ j.val * series (a (tr s j)) (z ^ k) := by
  let g (w : ℂ) := ∑ j : Fin k, w ^ j.val * series (a (tr s j)) (w ^ k)
  have hg : AnalyticOnNhd ℂ g (Metric.ball 0 1) := by
    intro w hw
    apply Finset.analyticAt_fun_sum
    intro j _
    have hw' : ‖w‖ < 1 := by simpa using hw
    have hpow : w ^ k ∈ Metric.ball (0 : ℂ) 1 := by
      simpa [norm_pow] using pow_lt_one₀ (norm_nonneg w) hw' hk.ne'
    have hleft : AnalyticAt ℂ (fun u : ℂ => u ^ j.val) w := analyticAt_id.pow _
    have hright : AnalyticAt ℂ (fun u : ℂ => u ^ k) w := analyticAt_id.pow _
    exact hleft.mul ((analytic_series (hb (tr s j)) _ hpow).comp (f := fun u : ℂ => u ^ k) hright)
  apply (analytic_series (hb s)).eqOn_of_preconnected_of_mem_closure hg
    (convex_ball (0 : ℂ) 1).isPreconnected (Metric.mem_ball_self zero_lt_one) _ (by simpa using hz)
  rw [Metric.mem_closure_iff]
  intro ε hε
  let x := min ε 1 / 2
  have hx : 0 < x := by dsimp [x]; positivity
  have hxε : x < ε := by dsimp [x]; linarith [min_le_left ε (1 : ℝ)]
  have hx1 : x < 1 := by dsimp [x]; linarith [min_le_right ε (1 : ℝ)]
  have hreal := congrArg Complex.ofReal (step s x (by rwa [abs_of_pos hx]))
  refine ⟨(x : ℂ), ⟨?_, by simpa using hx.ne'⟩, ?_⟩
  · change series (a s) (x : ℂ) = g (x : ℂ)
    simpa [g, series_real, ← Complex.ofReal_pow, Complex.ofReal_sum, Complex.ofReal_mul]
      using hreal
  · simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx] using hxε

/-- Coefficientwise descent for the rational linear constraints in AF Lemma 5.3.
The rows can include every Taylor coefficient and any prescribed evaluation zeros. -/
theorem descendConstraints {I J : Type*} [Fintype I]
    (row : J → I → ℚ) (mark : I → ℚ) (w : I → ℂ)
    (vanish : ∀ j, ∑ i, row j i • w i = 0)
    (nonzero : ∑ i, mark i • w i ≠ 0) :
    ∃ v : I → ℚ, (∀ j, ∑ i, row j i * v i = 0) ∧ ∑ i, mark i * v i = 1 := by
  obtain ⟨L, hL⟩ := Module.Projective.exists_dual_eq_one ℚ nonzero
  refine ⟨fun i => L (w i), fun j => ?_, ?_⟩
  · simpa only [map_sum, map_smul, smul_eq_mul, map_zero] using congrArg L (vanish j)
  · simpa only [map_sum, map_smul, smul_eq_mul] using hL

/-- An algebraic rational linear combination of independent values including one
equals the rational coefficient of one. -/
theorem algebraic_combination {I : Type*} [Fintype I] (u : I → ℂ) (e : I) (he : u e = 1)
    (hind : LinearIndependent (algebraicClosure ℚ ℂ) u) (c : I → ℚ) {x : ℂ}
    (hx : x = ∑ i, (c i : ℂ) * u i) (halg : IsAlgebraic ℚ x) : x = (c e : ℂ) := by
  classical
  let K := algebraicClosure ℚ ℂ
  let y : K := ⟨x, mem_algebraicClosure_iff.mpr halg⟩
  let b (i : I) : K := if i = e then y else 0
  have hb : ∑ i, b i • u i = x := by
    rw [Finset.sum_eq_single e]
    · simp [b, he, Algebra.smul_def, y]
    · intro j _ hj
      simp [b, hj]
    · simp
  have hc : ∑ i, (c i : K) • u i = x := by
    simpa [Algebra.smul_def, K] using hx.symm
  have hz : ∑ i, ((c i : K) - b i) • u i = 0 := by
    simp_rw [sub_smul, Finset.sum_sub_distrib, hc, hb, sub_self]
  have hy := Fintype.linearIndependent_iff.mp hind _ hz e
  have hval : (c e : K) = y := sub_eq_zero.mp (by simpa [b] using hy)
  exact (congrArg (fun v : K => (v : ℂ)) hval).symm

/-- Transfer independence at a later orbit point back through polynomial transition rows. -/
theorem value_of_orbit_basis {T I : Type*} [Fintype T] [Fintype I] {k : ℕ} (hk : 0 < k)
    (F : T → ℂ → ℂ) (tr : T → Fin k → T)
    (step : ∀ s z, ‖z‖ < 1 → F s z = ∑ j : Fin k, z ^ j.val * F (tr s j) (z ^ k))
    (α : ℚ) (hα : ‖(α : ℂ)‖ < 1) (L : ℕ) (u : I → ℂ) (e : I) (he : u e = 1)
    (hind : LinearIndependent (algebraicClosure ℚ ℂ) u) (c : T → I → ℚ)
    (hs : ∀ t, F t ((α : ℂ) ^ k ^ L) = ∑ i, (c t i : ℂ) * u i) (s : T)
    (ha : IsAlgebraic ℚ (F s α)) : ∃ q : ℚ, F s α = (q : ℂ) := by
  obtain ⟨r, hr⟩ := commonDepth hk F tr step L 0 s
  let w (i : I) : ℚ := ∑ t, (r t).eval α * c t i
  refine ⟨w e, algebraic_combination u e he hind w ?_ ha⟩
  have h := hr (α : ℂ) hα
  simp only [pow_zero, pow_one, zero_add, hs, Finset.mul_sum] at h
  rw [h, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  have hcast (t : T) : aeval (α : ℂ) (r t) = (((r t).eval α : ℚ) : ℂ) :=
    aeval_algebraMap_apply_eq_algebraMap_eval α (r t)
  simp only [w, Rat.cast_sum, Rat.cast_mul, Finset.sum_mul, hcast, mul_assoc]

end OMA.Bugeaud32RoundOne

namespace OMA.Bugeaud32RoundTwo

open Filter Polynomial
open scoped BigOperators Classical

abbrev Tail := Germ (atTop : Filter ℕ) ℂ

def orbit (α : ℚ) (k n : ℕ) : ℚ := α ^ k ^ n

theorem orbit_injective {α : ℚ} {k : ℕ} (ha : 0 < α) (hb : α < 1) (hk : 2 ≤ k) :
    Function.Injective (orbit α k) :=
  (pow_right_strictAnti₀ ha hb).injective.comp (pow_right_strictMono₀ (by omega : 1 < k)).injective

theorem avoid_polynomial {x : ℕ → ℚ} (hx : Function.Injective x) {p : ℚ[X]} (hp : p ≠ 0) :
    ∀ᶠ n in atTop, p.eval (x n) ≠ 0 :=
  (hx.tendsto_cofinite.mono_left atTop_le_cofinite).eventually
    (Polynomial.eventually_cofinite_not_isRoot hp)

noncomputable def rv (r : RatFunc ℚ) (q : ℚ) : ℚ := r.eval (RingHom.id ℚ) q

private theorem avoid_denom {x : ℕ → ℚ} (hx : Function.Injective x) (r : RatFunc ℚ) :
    ∀ᶠ n in atTop, r.denom.eval₂ (RingHom.id ℚ) (x n) ≠ 0 := by
  simpa using avoid_polynomial hx (RatFunc.denom_ne_zero r)

/-- Rational functions act on tails by evaluating away from their finitely many poles. -/
noncomputable def tailHom (x : ℕ → ℚ) (hx : Function.Injective x) : RatFunc ℚ →+* Tail where
  toFun r := Germ.ofFun (fun n => (rv r (x n) : ℂ))
  map_zero' := Germ.coe_eq.mpr (.of_forall (by simp [rv]))
  map_one' := Germ.coe_eq.mpr (.of_forall (by simp [rv]))
  map_add' r s := by
    apply Germ.coe_eq.mpr
    filter_upwards [avoid_denom hx r, avoid_denom hx s] with n hr hs
    change (rv (r + s) (x n) : ℂ) = _ + _
    simp [rv, RatFunc.eval_add (RingHom.id ℚ) (x n) hr hs]
  map_mul' r s := by
    apply Germ.coe_eq.mpr
    filter_upwards [avoid_denom hx r, avoid_denom hx s] with n hr hs
    change (rv (r * s) (x n) : ℂ) = _ * _
    simp [rv, RatFunc.eval_mul (RingHom.id ℚ) (x n) hr hs]

/-- A subfamily containing the distinguished coordinate, with coordinates for all rows. -/
theorem basisRows {K V T : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype T]
    (v : T → V) (e : T) (he : v e ≠ 0) :
    ∃ (b : Finset T) (_ : e ∈ b), LinearIndependent K (fun i : b => v i) ∧
      ∃ c : T → b → K, ∀ t, v t = ∑ i, c t i • v i := by
  obtain ⟨b, _, hsub, hspan, hind⟩ :=
    exists_linearIndepOn_extension ((linearIndepOn_singleton_iff K).mpr he : LinearIndepOn K v {e})
      (Set.subset_univ _)
  let B := b.toFinite.toFinset
  have hB : (↑B : Set T) = b := Set.Finite.coe_toFinset _
  have hlin : LinearIndepOn K v B := hB.symm ▸ hind
  refine ⟨B, (show e ∈ (↑B : Set T) by rw [hB]; exact hsub rfl), hlin, ?_⟩
  have h (t : T) : v t ∈ Submodule.span K (Set.range fun i : B => v i) := by
    apply Submodule.span_mono _ (hspan ⟨t, Set.mem_univ _, rfl⟩)
    rintro _ ⟨j, hj, rfl⟩
    exact ⟨⟨j, (show j ∈ (↑B : Set T) from hB.symm ▸ hj)⟩, rfl⟩
  choose c hc using fun t => (Submodule.mem_span_range_iff_exists_fun K).mp (h t)
  exact ⟨c, fun t => (hc t).symm⟩

/-- Independence of the output forces a square transition matrix to be invertible. -/
theorem transitionUnit {K V I : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype I]
    [DecidableEq I] {u w : I → V} (hind : LinearIndependent K u)
    (D : Matrix I I K) (h : ∀ i, u i = ∑ j, D i j • w j) : IsUnit D := by
  apply Matrix.linearIndependent_rows_iff_isUnit.mp
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  apply Fintype.linearIndependent_iff.mp hind c
  simp_rw [h, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  have hz : ∑ i, c i * D i j = 0 := by
    simpa [Finset.sum_apply, Matrix.row] using congrFun hc j
  rw [← Finset.sum_smul, hz, zero_smul]

end OMA.Bugeaud32RoundTwo

namespace OMA.Bugeaud32RoundTwo

open Filter Polynomial
open scoped BigOperators Classical

noncomputable def substPow (k : ℕ) (r : RatFunc ℚ) : RatFunc ℚ :=
  algebraMap _ _ (expand ℚ k r.num) / algebraMap _ _ (expand ℚ k r.denom)

theorem eval_substPow {x : ℕ → ℚ} (hx : Function.Injective x) {k : ℕ} (hk : 0 < k)
    (r : RatFunc ℚ) : ∀ᶠ n in atTop, rv (substPow k r) (x n) = rv r (x n ^ k) := by
  let s := substPow k r
  have hd := (expand_ne_zero hk).2 (RatFunc.denom_ne_zero r)
  have cross := (RatFunc.num_mul_eq_mul_denom_iff (x := s) (p := expand ℚ k r.num) hd).2 rfl
  filter_upwards [avoid_polynomial hx hd, avoid_polynomial hx (RatFunc.denom_ne_zero s)]
    with n hq hs
  have eqn := congrArg (Polynomial.eval (x n)) cross
  simp only [eval_mul, expand_eval] at eqn
  rw [expand_eval] at hq
  change s.num.eval (x n) / s.denom.eval (x n) = r.num.eval (x n ^ k) / r.denom.eval (x n ^ k)
  exact (div_eq_div_iff hs hq).2 eqn

/-- Pointwise rational linear combinations agree with the module operation on tails. -/
private theorem tail_sum {I : Type*} [Fintype I] {x : ℕ → ℚ} (hx : Function.Injective x)
    (c : I → RatFunc ℚ) (u : I → ℕ → ℂ) :
    Germ.ofFun (l := atTop) (fun n => ∑ i, (rv (c i) (x n) : ℂ) * u i n) =
      ∑ i, tailHom x hx (c i) * Germ.ofFun (u i) := by
  let g := Germ.coeRingHom (R := ℂ) (atTop : Filter ℕ)
  change g _ = ∑ i, g (fun n => (rv (c i) (x n) : ℂ) * u i n)
  rw [← map_sum]
  congr 1
  funext n
  simp

/-- Rational independence of the germs along the orbit, expressed without a local module instance. -/
def IndependentTail {I : Type*} [Fintype I] (x : ℕ → ℚ) (u : I → ℕ → ℂ) : Prop :=
  ∀ c : I → RatFunc ℚ, (∀ᶠ n in atTop, ∑ i, (rv (c i) (x n) : ℂ) * u i n = 0) →
    ∀ i, c i = 0

/-- Select independent rows, express all original rows in them, and compute a square
invertible system on those rows. All specialization identities hold on one common tail. -/
theorem regularTailBasis {T : Type*} [Fintype T] {x : ℕ → ℚ} (hx : Function.Injective x)
    {k : ℕ} (hk : 0 < k) (hnext : ∀ n, x (n+1) = x n ^ k)
    (v : T → ℕ → ℂ) (e : T) (he : ∀ n, v e n = 1)
    (A : Matrix T T (RatFunc ℚ))
    (hA : ∀ᶠ n in atTop, ∀ t, v t n = ∑ j, (rv (A t j) (x n) : ℂ) * v j (n+1)) :
    ∃ (b : Finset T) (_ : e ∈ b) (C : T → b → RatFunc ℚ) (D : Matrix b b (RatFunc ℚ)),
      IsUnit D ∧ IndependentTail x (fun i : b => v i) ∧
      ∀ᶠ n in atTop,
        (∀ t, v t n = ∑ i : b, (rv (C t i) (x n) : ℂ) * v i n) ∧
        (∀ t : b, v t n = ∑ i : b, (rv (D t i) (x n) : ℂ) * v i (n+1)) ∧
        (∀ t i, (C t i).denom.eval (x n) ≠ 0) ∧
        (∀ t i, (D t i).denom.eval (x n) ≠ 0 ∧ (D⁻¹ t i).denom.eval (x n) ≠ 0) := by
  let := (tailHom x hx).toAlgebra
  let V (t : T) : Tail := Germ.ofFun (v t)
  have he' : V e = 1 := Germ.coe_eq.mpr (.of_forall he)
  obtain ⟨b, heb, hi, C, hc⟩ := basisRows (K := RatFunc ℚ) V e (he' ▸ one_ne_zero)
  let W (i : b) : Tail := Germ.ofFun (fun n => v i (n+1))
  let S (t : T) (i : b) := substPow k (C t i)
  let D : Matrix b b (RatFunc ℚ) := fun t i => ∑ j, A t j * S j i
  have rep (t : T) : ∀ᶠ n in atTop, v t n = ∑ i : b, (rv (C t i) (x n) : ℂ) * v i n := by
    apply Germ.coe_eq.mp
    rw [tail_sum hx]
    exact hc t
  have shift (t : T) : (Germ.ofFun (l := atTop) (fun n => v t (n+1))) = ∑ i, S t i • W i := by
    change _ = ∑ i, tailHom x hx _ * _
    rw [← tail_sum hx (S t) (fun i n => v i (n+1))]
    apply Germ.coe_eq.mpr
    have hs := (tendsto_add_atTop_nat 1).eventually (rep t)
    filter_upwards [hs, (eventually_all).2 (fun i : b => eval_substPow hx hk (C t i))] with n hn hn'
    simpa only [S, hn', ← hnext] using hn
  have red (t : b) : V t = ∑ i, D t i • W i := by
    have orig : V t = ∑ j, A t j • (Germ.ofFun (l := atTop) (fun n => v j (n+1)) : Tail) := by
      change _ = ∑ j, tailHom x hx _ * _
      rw [← tail_sum hx (A t) (fun j n => v j (n+1))]
      exact Germ.coe_eq.mpr (hA.mono fun n hn => hn t)
    rw [orig]
    simp_rw [shift, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [D, Finset.sum_smul]
  refine ⟨b, heb, C, D, transitionUnit hi D red, ?_, ?_⟩
  · intro c h
    apply Fintype.linearIndependent_iff.mp hi c
    change ∑ i, tailHom x hx _ * _ = 0
    rw [← tail_sum hx c (fun i : b => v i)]
    exact Germ.coe_eq.mpr h
  · have hd (t : b) : ∀ᶠ n in atTop, v t n = ∑ i : b, (rv (D t i) (x n) : ℂ) * v i (n+1) := by
      apply Germ.coe_eq.mp
      rw [tail_sum hx]
      exact red t
    filter_upwards [eventually_all.2 rep, eventually_all.2 hd,
      eventually_all.2 fun t => eventually_all.2 fun i => avoid_denom hx (C t i),
      eventually_all.2 fun t => eventually_all.2 fun i => (avoid_denom hx (D t i)).and
        (avoid_denom hx (D⁻¹ t i))] with n h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩

end OMA.Bugeaud32RoundTwo

namespace OMA.Bugeaud32RoundTwo

open Filter Polynomial Bugeaud32RoundOne
open scoped BigOperators Classical

/-- The arithmetic input needed on an orbit tail. The selected rows are bounded
natural-coefficient series; functional equations and absence of poles are required
only on the common tail. -/
def RegularTailLifting : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (a : I → ℕ → ℕ) (B k : ℕ) (α : ℚ),
    2 ≤ k → 0 < α → α < 1 → (∀ i n, a i n ≤ B) →
    let x := orbit α k
    let u := fun i n => series (a i) (x n)
    ∀ D : Matrix I I (RatFunc ℚ), IsUnit D → IndependentTail x u →
      (∀ᶠ n in atTop, (∀ i, u i n = ∑ j, (rv (D i j) (x n) : ℂ) * u j (n+1)) ∧
        ∀ i j, (D i j).denom.eval (x n) ≠ 0 ∧ (D⁻¹ i j).denom.eval (x n) ≠ 0) →
      ∃ᶠ n in atTop, LinearIndependent (algebraicClosure ℚ ℂ) (fun i => u i n)

private def enlarge {T : Type*} (a : T → ℕ → ℕ) : Option T → ℕ → ℕ
  | none => fun n => if n = 0 then 1 else 0
  | some t => a t

private theorem series_enlarge_none {T : Type*} (a : T → ℕ → ℕ) (z : ℂ) :
    series (enlarge a none) z = 1 := by
  simp [series, enlarge, apply_ite, ite_mul]

private noncomputable def enlargedMatrix {T : Type*} {k : ℕ} (tr : T → Fin k → T) :
    Matrix (Option T) (Option T) (RatFunc ℚ)
  | none, none => 1
  | none, some _ => 0
  | some _, none => 0
  | some s, some t => algebraMap ℚ[X] (RatFunc ℚ) (∑ j : Fin k,
      if tr s j = t then X ^ j.val else 0)

private theorem enlarged_step {T : Type*} [Fintype T] {k : ℕ} (a : T → ℕ → ℕ)
    (tr : T → Fin k → T) (q : ℚ)
    (h : ∀ s, series (a s) q = ∑ j : Fin k, (q : ℂ) ^ j.val * series (a (tr s j)) (q ^ k : ℚ)) :
    ∀ t, series (enlarge a t) q = ∑ j : Option T, (rv (enlargedMatrix tr t j) q : ℂ) *
      series (enlarge a j) (q ^ k : ℚ) := by
  intro t
  cases t with
  | none => simp [Fintype.sum_option, enlargedMatrix, rv, series_enlarge_none]
  | some s =>
    simp only [Fintype.sum_option, enlargedMatrix, rv, RatFunc.eval_zero, Rat.cast_zero,
      zero_mul, zero_add, RatFunc.eval_algebraMap, Algebra.algebraMap_self, RingHom.id_apply,
      eval₂_id, eval_finsetSum, Rat.cast_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    simpa [enlarge, apply_ite, ite_mul] using h s

theorem h1_of_regularTailLifting (lift : RegularTailLifting) :
    OMA.R_Bugeaud32_adamczewski_faverjon_R1.H1 := by
  classical
  intro k B hk α hpos hlt a S ha hb hsys hirr halg
  obtain ⟨tr, step⟩ := hsys
  let seq (s : S) := s.val
  let a' := enlarge seq
  let x := orbit α k
  let v := fun (s : Option S) (n : ℕ) => series (a' s) (x n)
  have hk' : 0 < k := by omega
  have hx : Function.Injective x := orbit_injective hpos hlt hk
  have hn (n : ℕ) : x (n+1) = x n ^ k := by simp [x, orbit, pow_succ k, pow_mul]
  have he (n : ℕ) : v none n = 1 := series_enlarge_none seq _
  have hB (s : S) := hb s.val s.property
  have hstep := Bugeaud32RoundOne.complex_step hk' seq hB tr step
  have normx (n : ℕ) : ‖(x n : ℂ)‖ < 1 := by
    have h1 := pow_lt_one₀ hpos.le hlt (pow_pos hk' n).ne'
    have h2 := pow_nonneg hpos.le (k ^ n)
    rw [← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by exact_mod_cast h2)]
    exact_mod_cast h1
  have hA (n : ℕ) (t : Option S) : v t n = ∑ j, (rv (enlargedMatrix tr t j) (x n) : ℂ) * v j (n+1) := by
    dsimp only [v, a']
    rw [hn]
    exact enlarged_step seq tr (x n) (fun s => by simpa using hstep s _ (normx n)) t
  obtain ⟨b, heb, C, D, hD, hi, htail⟩ := regularTailBasis hx hk' hn v none he
    (enlargedMatrix tr) (.of_forall hA)
  have hb' (i : b) (n : ℕ) : a' i n ≤ B + 1 := by
    obtain ⟨t, _⟩ := i
    cases t with
    | none => simp [a', enlarge]; split <;> omega
    | some t => exact (hB t n).trans (Nat.le_succ _)
  let deq : DecidableEq (Option S) := fun i j => Classical.propDecidable (i = j)
  have hfreq := @lift b _ (@Subtype.instDecidableEq _ _ deq) (fun i : b => a' i) (B+1) k α hk hpos hlt hb' D hD hi
    (htail.mono fun _ h => ⟨h.2.1, h.2.2.2⟩)
  obtain ⟨L, hL, hc⟩ := (hfreq.and_eventually htail).exists
  let e : b := ⟨none, heb⟩
  have hα : ‖(α : ℂ)‖ < 1 := by simpa [x, orbit] using normx 0
  have ha' : IsAlgebraic ℚ (series a α) := by
    rw [← Complex.ofReal_ratCast, series_real]
    exact halg.algHom (IsScalarTower.toAlgHom ℚ ℝ ℂ)
  obtain ⟨q, hq⟩ := value_of_orbit_basis hk' (fun s => series (seq s)) tr hstep α hα L
    (fun i : b => v i L) e (he L) hL (fun s i => rv (C (some s) i) (x L))
    (fun s => by simpa [v, x, orbit, a', enlarge, Rat.cast_pow] using hc.1 (some s))
    (⟨a, ha⟩ : S) ha'
  change series a α = _ at hq
  rw [← Complex.ofReal_ratCast, series_real] at hq
  exact hirr ⟨q, Complex.ofReal_injective (by simpa using hq.symm)⟩

end OMA.Bugeaud32RoundTwo

namespace OMA.Bugeaud32RoundTwo

open scoped BigOperators Classical PowerSeries

/-- Any complex linear relation among finitely many rational power series descends
coefficientwise, preserving a chosen nonzero coefficient. Applied to the family of
monomial shifts, this is descent for polynomial relations of any fixed degree. -/
theorem descendSeries {J : Type*} [Fintype J] (f : J → PowerSeries ℚ) (w : J → ℂ)
    (j₀ : J) (hw : w j₀ ≠ 0)
    (h : ∑ j, PowerSeries.C (w j) * PowerSeries.map (algebraMap ℚ ℂ) (f j) = 0) :
    ∃ c : J → ℚ, c j₀ = 1 ∧ ∑ j, PowerSeries.C (c j) * f j = 0 := by
  let row (n : ℕ) (j : J) := (f j).coeff n
  let mark (j : J) : ℚ := if j = j₀ then 1 else 0
  have hz (n : ℕ) : ∑ j, row n j • w j = 0 := by
    have hn := congrArg (PowerSeries.coeff (R := ℂ) n) h
    simpa [row, Algebra.smul_def, mul_comm] using hn
  obtain ⟨c, hc, hmark⟩ := Bugeaud32RoundOne.descendConstraints row mark w hz
    (by simpa [mark, ite_smul] using hw)
  refine ⟨c, by simpa [mark, ite_mul] using hmark, ?_⟩
  ext n
  simpa [row, mul_comm] using hc n

end OMA.Bugeaud32RoundTwo

namespace OMA.Bugeaud32RoundTwo

open Filter
open scoped Topology

/-- After clearing denominators, identities proved along an orbit tail are identities
on the unit disk. -/
theorem analytic_eq_of_orbit {z : ℂ} {k : ℕ} (hz : ‖z‖ < 1) (hne : z ≠ 0) (hk : 1 < k)
    {f g : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (Metric.ball 0 1))
    (hg : AnalyticOnNhd ℂ g (Metric.ball 0 1))
    (h : ∀ᶠ n : ℕ in atTop, f (z ^ k ^ n) = g (z ^ k ^ n)) :
    Set.EqOn f g (Metric.ball 0 1) := by
  apply hf.eqOn_of_preconnected_of_mem_closure hg (convex_ball (0 : ℂ) 1).isPreconnected
    (Metric.mem_ball_self zero_lt_one)
  apply mem_closure_of_tendsto ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hz).comp
    (tendsto_pow_atTop_atTop_of_one_lt hk))
  exact h.mono fun n hn => ⟨hn, pow_ne_zero _ hne⟩

end OMA.Bugeaud32RoundTwo

namespace OMA.Bugeaud32RoundTwo

open Bugeaud32RoundOne Polynomial Filter
open scoped BigOperators Classical

noncomputable def shiftedSeries (a : ℕ → ℕ) (d : ℕ) : PowerSeries ℚ :=
  PowerSeries.X ^ d * PowerSeries.mk (fun n => (a n : ℚ))

private theorem shifted_hasSum {a : ℕ → ℕ} {B : ℕ} (hb : ∀ n, a n ≤ B)
    (d : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n => ((shiftedSeries a d).coeff n : ℂ) * z ^ n) (z ^ d * series a z) := by
  have hs : Summable (fun n => (a n : ℂ) * z ^ n) := by
    apply Summable.of_norm_bounded ((summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left (B : ℝ))
    intro n
    simp only [norm_mul, Complex.norm_natCast, norm_pow]
    gcongr
    exact_mod_cast hb n
  apply (hasSum_nat_add_iff' d).mp
  have head : ∑ n ∈ Finset.range d, ((shiftedSeries a d).coeff n : ℂ) * z ^ n = 0 := by
    apply Finset.sum_eq_zero
    intro n hn
    simp [shiftedSeries, PowerSeries.coeff_X_pow_mul', (Finset.mem_range.mp hn).not_ge]
  rw [head, sub_zero]
  simpa [shiftedSeries, PowerSeries.coeff_X_pow_mul', pow_add, series, mul_left_comm,
    mul_comm, mul_assoc] using hs.hasSum.mul_left (z ^ d)

/-- Rational independence along the orbit rules out even complex polynomial relations
among the power series, in coefficient form up to any prescribed degree. -/
theorem independentShiftedSeries {I : Type*} [Fintype I] (a : I → ℕ → ℕ) {B : ℕ}
    (hb : ∀ i n, a i n ≤ B) (x : ℕ → ℚ) (hx : ∀ n, ‖(x n : ℂ)‖ < 1)
    (hi : IndependentTail x (fun i n => series (a i) (x n))) (M : ℕ)
    (w : I × Fin (M + 1) → ℂ)
    (hw : ∑ j, PowerSeries.C (w j) * PowerSeries.map (algebraMap ℚ ℂ)
      (shiftedSeries (a j.1) j.2.val) = 0) : ∀ j, w j = 0 := by
  intro j₀
  by_contra hn
  let g (j : I × Fin (M+1)) := shiftedSeries (a j.1) j.2.val
  obtain ⟨c, hone, hc⟩ := descendSeries g w j₀ hn hw
  let p (i : I) : ℚ[X] := ∑ d : Fin (M+1), Polynomial.monomial d.val (c (i,d))
  have hz (m : ℕ) : ∑ j, c j * (g j).coeff m = 0 := by
    have h := congrArg (PowerSeries.coeff m) hc
    simpa only [map_sum, PowerSeries.coeff_C_mul, map_zero] using h
  have hp (n : ℕ) : ∑ i, (rv (algebraMap _ (RatFunc ℚ) (p i)) (x n) : ℂ) *
      series (a i) (x n) = 0 := by
    let z : ℂ := x n
    have hsum (j : I × Fin (M+1)) := (shifted_hasSum (hb j.1) j.2.val (hx n)).mul_left (c j : ℂ)
    have h := hasSum_sum (s := Finset.univ) (fun j _ => hsum j)
    have hcoeff (m : ℕ) : ∑ j, (c j : ℂ) * (((g j).coeff m : ℂ) * z ^ m) = 0 := by
      simp_rw [← mul_assoc, ← Rat.cast_mul, ← Finset.sum_mul, ← Rat.cast_sum, hz, Rat.cast_zero,
        zero_mul]
    change HasSum (fun m => ∑ j, (c j : ℂ) * (((g j).coeff m : ℂ) * z ^ m)) _ at h
    simp only [hcoeff] at h
    have hs := h.unique hasSum_zero
    simp only [rv, RatFunc.eval_algebraMap, Algebra.algebraMap_self, RingHom.id_apply, eval₂_id]
    simp only [p, eval_finsetSum, eval_monomial, Rat.cast_sum, Finset.sum_mul, Rat.cast_mul,
      Rat.cast_pow]
    simpa [Fintype.sum_prod_type, mul_assoc, mul_left_comm, mul_comm, z] using hs
  have hzero := hi _ (.of_forall hp) j₀.1
  have hpoly : p j₀.1 = 0 := RatFunc.algebraMap_injective ℚ (by simpa using hzero)
  have hval := congrArg (fun P : ℚ[X] => P.coeff j₀.2.val) hpoly
  have hc0 : c j₀ = 0 := by
    simpa [p, finsetSum_coeff, coeff_monomial, Fin.val_inj] using hval
  exact one_ne_zero (hone.symm.trans hc0)

end OMA.Bugeaud32RoundTwo

namespace OMA.Bugeaud32RoundTwo

open Bugeaud32RoundOne Polynomial Filter
open scoped BigOperators Classical

noncomputable def rowDen {I : Type*} [Fintype I] (r : I → RatFunc ℚ) : ℚ[X] :=
  ∏ j, (r j).denom

noncomputable def rowNum {I : Type*} [Fintype I] [DecidableEq I] (r : I → RatFunc ℚ)
    (j : I) : ℚ[X] := (r j).num * ∏ l ∈ Finset.univ.erase j, (r l).denom

private theorem clear_row {I : Type*} [Fintype I] [DecidableEq I] (r : I → RatFunc ℚ)
    (q : ℚ) (h : ∀ j, (r j).denom.eval q ≠ 0) (j : I) :
    (rowDen r).eval q * rv (r j) q = (rowNum r j).eval q := by
  rw [rowDen, ← Finset.mul_prod_erase Finset.univ (fun l => (r l).denom) (Finset.mem_univ j)]
  simp only [eval_mul, rv, RatFunc.eval, eval₂_id, rowNum]
  field_simp [h]

private theorem polyAnalytic (p : ℚ[X]) (z : ℂ) : AnalyticAt ℂ (fun w : ℂ => aeval w p) z := by
  simp_rw [aeval_def, eval₂_eq_eval_map]
  exact (p.map (algebraMap ℚ ℂ)).differentiable.analyticAt z

private theorem norm_rat_lt {q : ℚ} (hp : 0 ≤ q) (hq : q < 1) : ‖(q : ℂ)‖ < 1 := by
  rw [← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by exact_mod_cast hp)]
  exact_mod_cast hq

/-- A rational row on a tail yields the denominator-cleared functional equation everywhere
in the disk, including at zeros of its common denominator. -/
theorem diskRow_of_tail {I : Type*} [Fintype I] [DecidableEq I] (u : I → ℂ → ℂ) (i : I)
    (hu : ∀ j, AnalyticOnNhd ℂ (u j) (Metric.ball 0 1)) (r : I → RatFunc ℚ)
    {k : ℕ} {α : ℚ} (hk : 1 < k) (hp : 0 < α) (hq : α < 1)
    (hs : ∀ᶠ n in atTop, u i (orbit α k n) =
      ∑ j, (rv (r j) (orbit α k n) : ℂ) * u j (orbit α k (n+1))) :
    ∀ z : ℂ, ‖z‖ < 1 → aeval z (rowDen r) * u i z =
      ∑ j, aeval z (rowNum r j) * u j (z ^ k) := by
  let f (z : ℂ) := aeval z (rowDen r) * u i z
  let g (z : ℂ) := ∑ j, aeval z (rowNum r j) * u j (z ^ k)
  have hf : AnalyticOnNhd ℂ f (Metric.ball 0 1) := fun z hz => (polyAnalytic _ z).mul (hu i z hz)
  have hg : AnalyticOnNhd ℂ g (Metric.ball 0 1) := by
    intro z hz
    have hnorm : ‖z‖ < 1 := by simpa using hz
    have hzk : z ^ k ∈ Metric.ball (0 : ℂ) 1 := by
      simpa [norm_pow] using pow_lt_one₀ (norm_nonneg _) hnorm (by omega : k ≠ 0)
    exact Finset.analyticAt_fun_sum _ fun j _ => (polyAnalytic _ z).mul
      ((hu j _ hzk).comp (f := fun w : ℂ => w ^ k) (analyticAt_id.pow _))
  have hinj := orbit_injective hp hq hk
  have htail : ∀ᶠ n in atTop, f ((α : ℂ) ^ k ^ n) = g ((α : ℂ) ^ k ^ n) := by
    filter_upwards [hs, eventually_all.2 (fun j => avoid_denom hinj (r j))] with n hn hd
    let q := orbit α k n
    have hnext : orbit α k (n+1) = q ^ k := by simp [q, orbit, pow_succ k, pow_mul]
    have castp (p : ℚ[X]) : aeval (q : ℂ) p = ((p.eval q : ℚ) : ℂ) :=
      aeval_algebraMap_apply_eq_algebraMap_eval q p
    rw [show (α : ℂ) ^ k ^ n = (q : ℂ) by simp [q, orbit]]
    dsimp only [f, g]
    rw [hn, hnext, Rat.cast_pow, castp, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← mul_assoc, ← Rat.cast_mul, clear_row r q hd, castp]
  intro z hz
  exact analytic_eq_of_orbit (norm_rat_lt hp.le hq) (by exact_mod_cast hp.ne') hk hf hg htail
    (by simpa using hz)

end OMA.Bugeaud32RoundTwo

namespace OMA.Bugeaud32RoundTwo

open Bugeaud32RoundOne Polynomial Filter
open scoped BigOperators Classical

/-- The regular-point linear independence theorem restricted to bounded natural
coefficients. Independence of the series is expressed against complex polynomial
coefficient arrays of every finite degree. The system is written with its row
denominators cleared, and regularity covers both the matrix and its inverse. -/
def RegularPointIndependence : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (a : I → ℕ → ℕ) (B k : ℕ) (β : ℚ),
    2 ≤ k → 0 < β → β < 1 → (∀ i n, a i n ≤ B) →
    (∀ (M : ℕ) (w : I × Fin (M + 1) → ℂ),
      ∑ j, PowerSeries.C (w j) * PowerSeries.map (algebraMap ℚ ℂ)
        (shiftedSeries (a j.1) j.2.val) = 0 → ∀ j, w j = 0) →
    ∀ D : Matrix I I (RatFunc ℚ), IsUnit D →
      (∀ i (z : ℂ), ‖z‖ < 1 → aeval z (rowDen (D i)) * series (a i) z =
        ∑ j, aeval z (rowNum (D i) j) * series (a j) (z ^ k)) →
      (∀ m i j, (D i j).denom.eval (orbit β k m) ≠ 0 ∧
        (D⁻¹ i j).denom.eval (orbit β k m) ≠ 0) →
      LinearIndependent (algebraicClosure ℚ ℂ) (fun i => series (a i) β)

theorem tailLifting_of_regularPoint (h : RegularPointIndependence) : RegularTailLifting := by
  intro I _ _ a B k α hk hp hq hb x u D hD hi hs
  have xpos (n : ℕ) : 0 < x n := pow_pos hp _
  have xlt (n : ℕ) : x n < 1 := pow_lt_one₀ hp.le hq (pow_pos (by omega : 0 < k) n).ne'
  have hind := independentShiftedSeries a hb x (fun n => norm_rat_lt (xpos n).le (xlt n)) hi
  have heq (i : I) := diskRow_of_tail (fun j => series (a j)) i (fun j => analytic_series (hb j))
    (D i) hk hp hq (hs.mono fun _ hn => hn.1 i)
  obtain ⟨L, hL⟩ := eventually_atTop.1 hs
  apply Filter.Eventually.frequently
  filter_upwards [eventually_ge_atTop L] with n hn
  apply h I a B k (x n) hk (xpos n) (xlt n) hb hind D hD heq
  intro m i j
  have hcomp : orbit (x n) k m = x (n + m) := by simp [x, orbit, pow_add, pow_mul]
  rw [hcomp]
  exact (hL (n+m) (by omega)).2 i j

theorem h1_of_regularPoint (h : RegularPointIndependence) :
    OMA.R_Bugeaud32_adamczewski_faverjon_R1.H1 :=
  h1_of_regularTailLifting (tailLifting_of_regularPoint h)

end OMA.Bugeaud32RoundTwo

namespace OMA.Bugeaud32RoundTwo

open scoped BigOperators Classical
open NumberField

/-- Fixed-number-field Liouville bound at any archimedean place. Mathlib uses
the multiplicative height relative to the number field, including local multiplicities. -/
theorem liouville_height {K : Type*} [Field K] [NumberField K]
    (v : InfinitePlace K) {y : K} (hy : y ≠ 0) : (Height.mulHeight₁ y)⁻¹ ≤ v y := by
  have upper (x : K) : v x ≤ Height.mulHeight₁ x := by
    let f (w : InfinitePlace K) := max (w x) 1 ^ w.mult
    have hf (w : InfinitePlace K) : 1 ≤ f w := one_le_pow₀ (le_max_right _ _)
    have hprod : f v ≤ ∏ w, f w := by
      rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ v)]
      exact le_mul_of_one_le_right (zero_le_one.trans (hf v)) (Finset.one_le_prod fun w _ => hf w)
    rw [NumberField.mulHeight₁_eq]
    calc
      v x ≤ max (v x) 1 := le_max_left _ _
      _ ≤ f v := le_self_pow₀ (le_max_right _ _) v.mult_ne_zero
      _ ≤ ∏ w, f w := hprod
      _ ≤ _ := le_mul_of_one_le_right (zero_le_one.trans (Finset.one_le_prod fun w _ => hf w))
        (one_le_finprod fun _ => le_max_right _ _)
  have hinv := upper y⁻¹
  rw [Height.mulHeight₁_inv, map_inv₀] at hinv
  calc
    (Height.mulHeight₁ y)⁻¹ ≤ (v y)⁻¹⁻¹ := inv_anti₀ (inv_pos.mpr (InfinitePlace.pos_iff.mpr hy)) hinv
    _ = v y := inv_inv _

end OMA.Bugeaud32RoundTwo

namespace OMA.Bugeaud32RoundThree

open Filter Polynomial
open scoped Classical

variable {K I : Type*} [Field K]

abbrev OrbitTail (K : Type*) := Germ (atTop : Filter ℕ) K

private theorem avoidDenom (x : ℕ → K) (hx : Function.Injective x) (r : RatFunc K) :
    ∀ᶠ n in atTop, r.denom.eval₂ (RingHom.id K) (x n) ≠ 0 := by
  simpa using (hx.tendsto_cofinite.mono_left atTop_le_cofinite).eventually
    (Polynomial.eventually_cofinite_not_isRoot (RatFunc.denom_ne_zero r))

/-- Specialization of rational coefficients along an injective orbit, modulo finitely many poles. -/
noncomputable def coeffTail (x : ℕ → K) (hx : Function.Injective x) :
    RatFunc K →+* OrbitTail K where
  toFun r := Germ.ofFun fun n => r.eval (RingHom.id K) (x n)
  map_zero' := Germ.coe_eq.mpr (.of_forall (by simp))
  map_one' := Germ.coe_eq.mpr (.of_forall (by simp))
  map_add' r s := by
    apply Germ.coe_eq.mpr
    filter_upwards [avoidDenom x hx r, avoidDenom x hx s] with n hr hs
    exact RatFunc.eval_add _ _ hr hs
  map_mul' r s := by
    apply Germ.coe_eq.mpr
    filter_upwards [avoidDenom x hx r, avoidDenom x hx s] with n hr hs
    exact RatFunc.eval_mul _ _ hr hs

abbrev MatrixPoly (I K : Type*) [Field K] := MvPolynomial (I × I) (RatFunc K)

noncomputable def orbitEval (x : ℕ → K) (hx : Function.Injective x)
    (A : ℕ → Matrix I I K) : MatrixPoly I K →+* OrbitTail K :=
  MvPolynomial.eval₂Hom (coeffTail x hx) fun ij => Germ.ofFun fun n => A n ij.1 ij.2

noncomputable def orbitIdeal (x : ℕ → K) (hx : Function.Injective x)
    (A : ℕ → Matrix I I K) : Ideal (MatrixPoly I K) := RingHom.ker (orbitEval x hx A)

theorem orbitIdeal_radical (x : ℕ → K) (hx : Function.Injective x) (A : ℕ → Matrix I I K) :
    (orbitIdeal x hx A).radical = orbitIdeal x hx A := by
  apply le_antisymm _ (Ideal.le_radical)
  rintro p ⟨n, hn⟩
  change orbitEval x hx A (p ^ n) = 0 at hn
  rw [map_pow] at hn
  change orbitEval x hx A p = 0
  generalize orbitEval x hx A p = t at *
  induction t using Germ.inductionOn with
  | _ f =>
    apply Germ.coe_eq.mpr
    exact (Germ.coe_eq.mp hn).mono fun i hi => Classical.byContradiction fun hnz => pow_ne_zero n hnz hi

variable [Fintype I] [DecidableEq I]

private noncomputable def genericMatrix : Matrix I I (MatrixPoly I K) :=
  Matrix.of fun i j => MvPolynomial.X (i,j)

private theorem det_tail (x : ℕ → K) (hx : Function.Injective x) (A : ℕ → Matrix I I K) :
    orbitEval x hx A (genericMatrix (K := K) (I := I)).det =
      Germ.ofFun (fun n => (A n).det) := by
  let B : Matrix I I (ℕ → K) := Matrix.of fun i j n => A n i j
  have hB : B.det = fun n => (A n).det := by
    funext n
    exact (Pi.evalRingHom (fun _ : ℕ => K) n).map_det B
  rw [← hB, (orbitEval x hx A).map_det]
  change _ = Germ.coeRingHom atTop B.det
  rw [((Germ.coeRingHom atTop : (ℕ → K) →+* OrbitTail K)).map_det B]
  congr 1
  ext i j
  simp [genericMatrix, orbitEval, B]

/-- The determinant cuts out a proper subset of the zero locus of all eventual relations. -/
theorem exists_relationMatrix (x : ℕ → K) (hx : Function.Injective x)
    (A : ℕ → Matrix I I K) (hA : ∃ᶠ n in atTop, (A n).det ≠ 0) :
    ∃ Φ : Matrix I I (AlgebraicClosure (RatFunc K)), Φ.det ≠ 0 ∧
      ∀ p ∈ orbitIdeal x hx A, MvPolynomial.aeval (fun ij : I × I => Φ ij.1 ij.2) p = 0 := by
  let J := orbitIdeal x hx A
  let L := AlgebraicClosure (RatFunc K)
  let G := genericMatrix (I := I) (K := K)
  have hout : G.det ∉ J := by
    intro h
    change orbitEval x hx A G.det = 0 at h
    rw [det_tail] at h
    exact hA ((Germ.coe_eq.mp h).mono fun _ he hne => hne he)
  have hv : G.det ∉ MvPolynomial.vanishingIdeal (RatFunc K) (MvPolynomial.zeroLocus L J) := by
    rwa [MvPolynomial.vanishingIdeal_zeroLocus_eq_radical, orbitIdeal_radical]
  rw [MvPolynomial.mem_vanishingIdeal_iff] at hv
  push Not at hv
  obtain ⟨v, hv, hd⟩ := hv
  refine ⟨Matrix.of (fun i j => v (i,j)), ?_, hv⟩
  rw [(MvPolynomial.aeval v).map_det] at hd
  simpa [G, genericMatrix, Matrix.map_apply, Matrix.of_apply, Matrix.map] using hd

end OMA.Bugeaud32RoundThree

namespace OMA.Bugeaud32RoundThree

open Filter Polynomial
open scoped Classical

variable {K I : Type*} [Field K]

/-- Substitution of a positive power for the rational-function variable. -/
noncomputable def powerSub (k : ℕ) (hk : 0 < k) : RatFunc K →+* RatFunc K :=
  RatFunc.mapRingHom (expand K k).toRingHom
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (expand_injective hk))

private def shiftTail : OrbitTail K →+* OrbitTail K where
  toFun t := t.compTendsto Nat.succ (tendsto_add_atTop_nat 1)
  map_zero' := rfl
  map_one' := rfl
  map_add' t u := Germ.inductionOn₂ t u fun _ _ => rfl
  map_mul' t u := Germ.inductionOn₂ t u fun _ _ => rfl

private theorem powerSub_tail {x : ℕ → K} (hx : Function.Injective x)
    {k : ℕ} (hk : 0 < k) (hs : ∀ n, x (n+1) = x n ^ k) (r : RatFunc K) :
    coeffTail x hx (powerSub k hk r) = shiftTail (coeffTail x hx r) := by
  let s := powerSub k hk r
  have hform : s = algebraMap _ _ (expand K k r.num) / algebraMap _ _ (expand K k r.denom) := by
    unfold s powerSub
    simp only [RatFunc.coe_mapRingHom_eq_coe_map]
    conv_lhs => rw [← RatFunc.num_div_denom r]
    rw [RatFunc.map_apply_div]
    rfl
  have hd := (expand_ne_zero hk).2 (RatFunc.denom_ne_zero r)
  have cross := (RatFunc.num_mul_eq_mul_denom_iff (x := s) (p := expand K k r.num) hd).2 hform
  apply Germ.coe_eq.mpr
  filter_upwards [(hx.tendsto_cofinite.mono_left atTop_le_cofinite).eventually
    (Polynomial.eventually_cofinite_not_isRoot hd), avoidDenom x hx s] with n hq hden
  have eqn := congrArg (Polynomial.eval (x n)) cross
  change (expand K k r.denom).eval (x n) ≠ 0 at hq
  simp only [eval_mul, expand_eval] at eqn
  rw [expand_eval] at hq
  change s.num.eval (x n) / s.denom.eval (x n) = r.num.eval (x (n+1)) / r.denom.eval (x (n+1))
  rw [hs]
  exact (div_eq_div_iff (by simpa using hden) hq).2 eqn

variable [Fintype I]

noncomputable def transport (k : ℕ) (hk : 0 < k) (D : Matrix I I (RatFunc K)) :
    MatrixPoly I K →+* MatrixPoly I K :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp (powerSub k hk))
    fun ij : I × I => ∑ l, MvPolynomial.X (ij.1,l) * MvPolynomial.C (D l ij.2)

/-- Pulling back a polynomial through one Mahler step preserves all eventual relations. -/
theorem transport_mem {x : ℕ → K} (hx : Function.Injective x) {k : ℕ} (hk : 0 < k)
    (hs : ∀ n, x (n+1) = x n ^ k) (A : ℕ → Matrix I I K) (D : Matrix I I (RatFunc K))
    (hA : ∀ n, A (n+1) = A n * D.map (fun r => r.eval (RingHom.id K) (x n)))
    {p : MatrixPoly I K} (hp : p ∈ orbitIdeal x hx A) :
    transport k hk D p ∈ orbitIdeal x hx A := by
  let e := orbitEval x hx A
  have commute : e.comp (transport k hk D) = shiftTail.comp e := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simpa [e, transport, orbitEval] using powerSub_tail hx hk hs r
    · rintro ⟨i,j⟩
      simp only [RingHom.comp_apply, transport, MvPolynomial.eval₂Hom_X']
      change e (∑ l, MvPolynomial.X (i,l) * MvPolynomial.C (D l j)) = _
      simp only [map_sum, map_mul, e, orbitEval, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C]
      change (∑ l, Germ.coeRingHom atTop (fun n => A n i l) *
        Germ.coeRingHom atTop (fun n => (D l j).eval (RingHom.id K) (x n))) =
          Germ.coeRingHom atTop (fun n => A (n+1) i j)
      simp_rw [← map_mul, ← map_sum]
      apply congrArg (Germ.coeRingHom atTop)
      funext n
      simp [hA n, Matrix.mul_apply, Matrix.map_apply]
  change e (transport k hk D p) = 0
  have hh := DFunLike.congr_fun commute p
  change e (transport k hk D p) = shiftTail (e p) at hh
  rw [hh, show e p = 0 from hp, map_zero]

end OMA.Bugeaud32RoundThree

namespace OMA.Bugeaud32RoundThree

open Filter Polynomial
open scoped Classical

variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I]

private theorem goodDenom {d e : K[X]} {q : K} (h : d ∣ e) (he : e.eval q ≠ 0) :
    d.eval q ≠ 0 := by
  obtain ⟨v, rfl⟩ := h
  rw [Polynomial.eval_mul] at he
  exact left_ne_zero_of_mul he

private theorem eval_regular_sum {J : Type*} (q : K) (s : Finset J) (u : J → RatFunc K)
    (h : ∀ i ∈ s, (u i).denom.eval q ≠ 0) :
    (∑ i ∈ s, u i).denom.eval q ≠ 0 ∧
      (∑ i ∈ s, u i).eval (RingHom.id K) q = ∑ i ∈ s, (u i).eval (RingHom.id K) q := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hi' := h i (Finset.mem_insert_self _ _)
    obtain ⟨hden, heval⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    simp only [Finset.sum_insert hi]
    constructor
    · apply goodDenom (RatFunc.denom_add_dvd _ _)
      simpa using mul_ne_zero hi' hden
    · rw [RatFunc.eval_add _ _ (by simpa using hi') (by simpa using hden), heval]

omit [DecidableEq I] in
private theorem eval_regular_mul (q : K) (D E : Matrix I I (RatFunc K))
    (hD : ∀ i j, (D i j).denom.eval q ≠ 0) (hE : ∀ i j, (E i j).denom.eval q ≠ 0) :
    (D * E).map (fun r => r.eval (RingHom.id K) q) =
      D.map (fun r => r.eval (RingHom.id K) q) * E.map (fun r => r.eval (RingHom.id K) q) := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply]
  rw [(eval_regular_sum q _ _ (fun l _ => goodDenom (RatFunc.denom_mul_dvd _ _)
    (by simpa using mul_ne_zero (hD i l) (hE l j)))).2]
  exact Finset.sum_congr rfl fun l _ => RatFunc.eval_mul _ _ (by simpa using hD i l)
    (by simpa using hE l j)

theorem specialized_det_ne_zero (q : K) (D : Matrix I I (RatFunc K)) (hu : IsUnit D)
    (h : ∀ i j, (D i j).denom.eval q ≠ 0 ∧ (D⁻¹ i j).denom.eval q ≠ 0) :
    (D.map (fun r => r.eval (RingHom.id K) q)).det ≠ 0 := by
  have heq := eval_regular_mul q D D⁻¹ (fun i j => (h i j).1) (fun i j => (h i j).2)
  rw [Matrix.mul_nonsing_inv _ (D.isUnit_iff_isUnit_det.mp hu)] at heq
  have hone : (1 : Matrix I I (RatFunc K)).map (fun r => r.eval (RingHom.id K) q) = 1 := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  rw [hone] at heq
  have hdet := congrArg Matrix.det heq.symm
  rw [Matrix.det_mul, Matrix.det_one] at hdet
  exact left_ne_zero_of_mul (hdet.trans_ne one_ne_zero)

/-- Ordered transition products start at the identity and act on column vectors on the left. -/
noncomputable def orbitProduct (x : ℕ → K) (D : Matrix I I (RatFunc K)) :
    ℕ → Matrix I I K
  | 0 => 1
  | n+1 => orbitProduct x D n * D.map (fun r => r.eval (RingHom.id K) (x n))

theorem orbitProduct_det (x : ℕ → K) (D : Matrix I I (RatFunc K)) (hu : IsUnit D)
    (h : ∀ n i j, (D i j).denom.eval (x n) ≠ 0 ∧ (D⁻¹ i j).denom.eval (x n) ≠ 0)
    (n : ℕ) : (orbitProduct x D n).det ≠ 0 := by
  induction n with
  | zero => simp [orbitProduct]
  | succ n ih =>
    rw [orbitProduct, Matrix.det_mul]
    exact mul_ne_zero ih (specialized_det_ne_zero (x n) D hu (h n))

end OMA.Bugeaud32RoundThree

namespace OMA.Bugeaud32RoundThree

open Filter
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I]

/-- An invertible algebraic point kills every orbit relation after any number of Mahler steps. -/
theorem regularOrbitRelations {x : ℕ → K} (hx : Function.Injective x) {k : ℕ} (hk : 0 < k)
    (hs : ∀ n, x (n+1) = x n ^ k) (D : Matrix I I (RatFunc K)) (hu : IsUnit D)
    (h : ∀ n i j, (D i j).denom.eval (x n) ≠ 0 ∧ (D⁻¹ i j).denom.eval (x n) ≠ 0) :
    ∃ Φ : Matrix I I (AlgebraicClosure (RatFunc K)), Φ.det ≠ 0 ∧
      ∀ p ∈ orbitIdeal x hx (orbitProduct x D), ∀ n : ℕ,
        MvPolynomial.aeval (fun ij : I × I => Φ ij.1 ij.2) ((transport k hk D)^[n] p) = 0 := by
  obtain ⟨Φ, hΦ, hv⟩ := exists_relationMatrix x hx (orbitProduct x D)
    (Eventually.frequently (Eventually.of_forall (orbitProduct_det x D hu h)))
  refine ⟨Φ, hΦ, fun p hp n => hv _ ?_⟩
  induction n with
  | zero => exact hp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact transport_mem hx hk hs _ D (fun _ => rfl) ih

/-- A value relation at the starting point vanishes along the entire matrix orbit. -/
theorem orbitProduct_relation {E : Type*} [Field E] (ι : K →+* E)
    (x : ℕ → K) (D : Matrix I I (RatFunc K)) (f : ℕ → I → E)
    (hf : ∀ n, f n = ((D.map fun r => ι (r.eval (RingHom.id K) (x n))).mulVec (f (n+1))))
    (τ : I → E) (hτ : dotProduct τ (f 0) = 0) (n : ℕ) :
    dotProduct τ (((orbitProduct x D n).map ι).mulVec (f n)) = 0 := by
  suffices he : ((orbitProduct x D n).map ι).mulVec (f n) = f 0 by rwa [he]
  induction n with
  | zero => simp [orbitProduct]
  | succ n ih =>
    change (ι.mapMatrix ((orbitProduct x D n) * _)).mulVec _ = _
    rw [map_mul, ← Matrix.mulVec_mulVec]
    exact (congrArg (((orbitProduct x D n).map ι).mulVec) (hf n).symm).trans ih

end OMA.Bugeaud32RoundThree

namespace OMA.Bugeaud32RoundThree

open Filter Polynomial
open scoped Classical
variable {K I : Type*} [Field K]

/-- Polynomial coefficients permit genuine pointwise specialization at every index. -/
noncomputable def polynomialSamples (x : ℕ → K) (A : ℕ → Matrix I I K) :
    MvPolynomial (I × I) K[X] →+* (ℕ → K) :=
  RingHom.pi fun n => MvPolynomial.eval₂Hom (Polynomial.evalRingHom (x n))
    (fun ij : I × I => A n ij.1 ij.2)

theorem polynomial_mem_iff (x : ℕ → K) (hx : Function.Injective x) (A : ℕ → Matrix I I K)
    (p : MvPolynomial (I × I) K[X]) :
    MvPolynomial.map (algebraMap K[X] (RatFunc K)) p ∈ orbitIdeal x hx A ↔
      ∀ᶠ n in atTop, polynomialSamples x A p n = 0 := by
  have comm : (orbitEval x hx A).comp (MvPolynomial.map (algebraMap K[X] (RatFunc K))) =
      (Germ.coeRingHom atTop).comp (polynomialSamples x A) := by
    apply MvPolynomial.ringHom_ext
    · intro q
      simp only [RingHom.comp_apply, MvPolynomial.map_C, orbitEval, MvPolynomial.eval₂Hom_C]
      apply Germ.coe_eq.mpr
      exact Eventually.of_forall fun n => by
        simp [polynomialSamples, RatFunc.eval_algebraMap, RingHom.pi_apply]
    · intro ij
      simp only [RingHom.comp_apply, MvPolynomial.map_X, orbitEval, MvPolynomial.eval₂Hom_X']
      apply Germ.coe_eq.mpr
      exact Eventually.of_forall fun n => by simp [polynomialSamples, RingHom.pi_apply]
  change (orbitEval x hx A).comp _ p = 0 ↔ _
  rw [comm]
  exact Germ.coe_eq

theorem frequently_nonzero_of_nonmember (x : ℕ → K) (hx : Function.Injective x)
    (A : ℕ → Matrix I I K) (p : MvPolynomial (I × I) K[X])
    (h : MvPolynomial.map (algebraMap K[X] (RatFunc K)) p ∉ orbitIdeal x hx A) :
    ∃ᶠ n in atTop, polynomialSamples x A p n ≠ 0 := by
  simpa [Filter.Frequently, polynomial_mem_iff] using h

end OMA.Bugeaud32RoundThree

namespace OMA.Bugeaud32RoundThree

open Polynomial Filter
open scoped Topology ContDiff

noncomputable def biEval (P : ℂ[X][X]) (u : ℂ × ℂ) : ℂ :=
  (P.map (evalRingHom u.1)).eval u.2

private theorem analytic_biEval (P : ℂ[X][X]) (u : ℂ × ℂ) : AnalyticAt ℂ (biEval P) u := by
  change AnalyticAt ℂ (fun v : ℂ × ℂ => (P.map (evalRingHom v.1)).eval v.2) u
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simpa [Pi.add_def] using hp.add hq
  | monomial n a =>
    have ha := (a.differentiable.analyticAt u.1).comp (f := Prod.fst) analyticAt_fst
    simpa [Pi.mul_def, Function.comp_def] using ha.mul ((analyticAt_snd (𝕜 := ℂ) (p := u)).pow n)

/-- A simple root of a specialized bivariate polynomial extends to a holomorphic branch. -/
theorem branch_of_simpleRoot (P : ℂ[X][X]) (z w : ℂ) (hw : biEval P (z,w) = 0)
    (hd : ((P.map (evalRingHom z)).derivative.eval w) ≠ 0) :
    ∃ φ : ℂ → ℂ, AnalyticAt ℂ φ z ∧ φ z = w ∧ ∀ᶠ t in 𝓝 z, biEval P (t, φ t) = 0 := by
  let u : ℂ × ℂ := (z,w)
  have hc : ContDiffAt ℂ ω (biEval P) u := (analytic_biEval P u).contDiffAt
  have he : (fderiv ℂ (biEval P) u ∘L ContinuousLinearMap.inr ℂ ℂ ℂ) =
      (1 : ℂ →L[ℂ] ℂ).smulRight ((P.map (evalRingHom z)).derivative.eval w) := by
    exact ((hc.differentiableAt (by simp)).hasFDerivAt.comp w
      (hasFDerivAt_prodMk_right z w)).unique ((P.map (evalRingHom z)).hasDerivAt w).hasFDerivAt
  have hi : (fderiv ℂ (biEval P) u ∘L ContinuousLinearMap.inr ℂ ℂ ℂ).IsInvertible := by
    rw [he]
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 _ hd), ?_⟩
    rfl
  have hn : (ω : ℕ∞ω) ≠ 0 := by simp
  exact ⟨hc.implicitFunction hn hi, (hc.contDiffAt_implicitFunction hn hi).analyticAt,
    hc.implicitFunction_apply_self hn hi, (hc.eventually_apply_implicitFunction hn hi).mono
      fun _ h => h.trans hw⟩

/-- Away from the finitely many zeros of the leading coefficient and resultant, a
polynomial family of positive degree has a holomorphic root near each orbit point. -/
theorem eventually_analyticBranch (x : ℕ → ℂ) (hx : Function.Injective x) (P : ℂ[X][X])
    (hdeg : 0 < P.natDegree) (hr : P.resultant P.derivative ≠ 0) :
    ∀ᶠ n in atTop, ∃ φ : ℂ → ℂ, AnalyticAt ℂ φ (x n) ∧
      ∀ᶠ t in 𝓝 (x n), biEval P (t, φ t) = 0 := by
  have ht := hx.tendsto_cofinite.mono_left atTop_le_cofinite
  have hl : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hdeg)
  obtain ⟨a, b, _, _, hbez⟩ := exists_mul_add_mul_eq_C_resultant P P.derivative le_rfl le_rfl
    (Or.inl hdeg.ne')
  filter_upwards [ht.eventually (eventually_cofinite_not_isRoot hl),
    ht.eventually (eventually_cofinite_not_isRoot hr)] with n hlead hres
  let e := evalRingHom (x n)
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_root (P.map e) (by
    rw [degree_map_eq_of_leadingCoeff_ne_zero e hlead]
    exact (natDegree_pos_iff_degree_pos.mp hdeg).ne')
  have hd : (P.map e).derivative.eval w ≠ 0 := by
    intro hd
    have he := congrArg (fun Q : ℂ[X][X] => (Q.map e).eval w) hbez
    change (P.map e).eval w = 0 at hw
    simp only [Polynomial.map_add, Polynomial.map_mul, eval_add, eval_mul, hw, ← derivative_map,
      hd, zero_mul, add_zero, map_C, eval_C] at he
    exact hres he.symm
  obtain ⟨φ, hφ, _, hz⟩ := branch_of_simpleRoot P (x n) w hw hd
  exact ⟨φ, hφ, hz⟩

end OMA.Bugeaud32RoundThree

namespace OMA.Bugeaud32RoundThree

open Polynomial Filter
open scoped Topology

/-- Separability over the rational function field supplies the nonzero resultant. -/
theorem eventually_branch_of_separable (x : ℕ → ℂ) (hx : Function.Injective x)
    (P : ℂ[X][X]) (hd : 0 < P.natDegree)
    (hs : (P.map (algebraMap ℂ[X] (RatFunc ℂ))).Separable) :
    ∀ᶠ n in atTop, ∃ φ : ℂ → ℂ, AnalyticAt ℂ φ (x n) ∧
      ∀ᶠ t in 𝓝 (x n), biEval P (t, φ t) = 0 := by
  apply eventually_analyticBranch x hx P hd
  let e := algebraMap ℂ[X] (RatFunc ℂ)
  have hinj : Function.Injective e := FaithfulSMul.algebraMap_injective _ _
  intro hz
  have hmap : (P.map e).resultant (P.derivative.map e) = 0 := by
    rw [natDegree_map_eq_of_injective hinj, natDegree_map_eq_of_injective hinj,
      resultant_map_map, hz, map_zero]
  exact (resultant_eq_zero_iff.mp hmap).2 (by rwa [← derivative_map])

end OMA.Bugeaud32RoundThree

namespace OMA.Bugeaud32RoundThree

open Polynomial Filter
open scoped Topology nonZeroDivisors

abbrev PuncturedGerm (z : ℂ) := Germ (𝓝[≠] z) ℂ

/-- Evaluation on a punctured neighborhood respects field operations even at a pole. -/
noncomputable def rationalGerm (z : ℂ) : RatFunc ℂ →+* PuncturedGerm z where
  toFun r := Germ.ofFun fun t => r.eval (RingHom.id ℂ) t
  map_zero' := Germ.coe_eq.mpr (.of_forall (by simp))
  map_one' := Germ.coe_eq.mpr (.of_forall (by simp))
  map_add' r s := by
    apply Germ.coe_eq.mpr
    filter_upwards [(eventually_cofinite_not_isRoot r.denom_ne_zero).filter_mono (nhdsNE_le_cofinite z),
      (eventually_cofinite_not_isRoot s.denom_ne_zero).filter_mono (nhdsNE_le_cofinite z)]
      with t hr hs
    exact RatFunc.eval_add _ _ (by simpa using hr) (by simpa using hs)
  map_mul' r s := by
    apply Germ.coe_eq.mpr
    filter_upwards [(eventually_cofinite_not_isRoot r.denom_ne_zero).filter_mono (nhdsNE_le_cofinite z),
      (eventually_cofinite_not_isRoot s.denom_ne_zero).filter_mono (nhdsNE_le_cofinite z)]
      with t hr hs
    exact RatFunc.eval_mul _ _ (by simpa using hr) (by simpa using hs)

theorem polynomial_branch_germ (z : ℂ) (φ : ℂ → ℂ) (P : ℂ[X][X]) :
    (P.map (algebraMap ℂ[X] (RatFunc ℂ))).eval₂ (rationalGerm z) (Germ.ofFun φ) =
      Germ.ofFun (fun t => biEval P (t,φ t)) := by
  let ev (t : ℂ) : ℂ[X][X] →+* ℂ := (evalRingHom (φ t)).comp (mapRingHom (evalRingHom t))
  let e := (Germ.coeRingHom (𝓝[≠] z)).comp (RingHom.pi ev)
  have eqn : (eval₂RingHom (rationalGerm z) (Germ.ofFun φ)).comp
      (mapRingHom (algebraMap ℂ[X] (RatFunc ℂ))) = e := by
    apply Polynomial.ringHom_ext
    · intro p
      simp only [RingHom.comp_apply, coe_mapRingHom, map_C, coe_eval₂RingHom, eval₂_C]
      apply Germ.coe_eq.mpr
      exact Eventually.of_forall fun t => by simp [ev, RingHom.pi_apply, RatFunc.eval_algebraMap]
    · simp [e, ev, RingHom.comp_apply]
      exact Eventually.of_forall fun t => by simp [RingHom.pi_apply]
  exact DFunLike.congr_fun eqn P

/-- Realize a finite algebraic extension of the complex rational function field in
punctured germs. Its power-basis generator has a holomorphic representative at every
sufficiently late point of any injective orbit. -/
theorem eventually_branchEmbedding {E : Type*} [Field E] [Algebra (RatFunc ℂ) E]
    (b : PowerBasis (RatFunc ℂ) E) (x : ℕ → ℂ) (hx : Function.Injective x) :
    ∀ᶠ n in atTop, ∃ (j : E →+* PuncturedGerm (x n)) (φ : ℂ → ℂ),
      j.comp (algebraMap (RatFunc ℂ) E) = rationalGerm (x n) ∧
        AnalyticAt ℂ φ (x n) ∧ j b.gen = Germ.ofFun φ := by
  let p := minpoly (RatFunc ℂ) b.gen
  let e := algebraMap ℂ[X] (RatFunc ℂ)
  let P := IsLocalization.integerNormalization (nonZeroDivisors ℂ[X]) p
  obtain ⟨d, hd, hdP⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℂ[X]) p
  have hinj : Function.Injective e := FaithfulSMul.algebraMap_injective _ _
  have hde : e d ≠ 0 := by simpa using hinj.ne (nonZeroDivisors.ne_zero hd)
  have hP : P.map e = C (e d) * p := by
    simpa only [P, e, ← algebraMap_smul (RatFunc ℂ) d p, smul_eq_C_mul] using hdP
  have hdeg : 0 < P.natDegree := by
    rw [← natDegree_map_eq_of_injective hinj, hP, natDegree_C_mul hde]
    exact minpoly.natDegree_pos b.isIntegral_gen
  have hsep : (P.map e).Separable := by
    rw [hP]
    exact ((separable_C _).mpr hde.isUnit).mul (minpoly.irreducible b.isIntegral_gen).separable
      ⟨C (e d)⁻¹, 0, by simp [← C_mul, hde]⟩
  filter_upwards [eventually_branch_of_separable x hx P hdeg hsep] with n hn
  obtain ⟨φ, ha, hφ⟩ := hn
  let z := x n
  let f := rationalGerm z
  let y : PuncturedGerm z := Germ.ofFun φ
  let := f.toAlgebra
  have hzero : (P.map e).eval₂ f y = 0 :=
    (polynomial_branch_germ z φ P).trans (Germ.coe_eq.mpr (hφ.filter_mono nhdsWithin_le_nhds))
  have hpy : aeval y p = 0 := by
    have heq : p = C (e d)⁻¹ * P.map e := by rw [hP, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hde, C_1, one_mul]
    change p.eval₂ f y = 0
    rw [heq, eval₂_mul, hzero, mul_zero]
  let j := b.lift y hpy
  exact ⟨j.toRingHom, φ, RingHom.ext (fun r => j.commutes r), ha, b.lift_gen y hpy⟩

end OMA.Bugeaud32RoundThree

namespace OMA.Bugeaud32RoundThree

open Polynomial Filter
open scoped Topology Classical

/-- A single embedding gives simultaneous holomorphic representatives for any prescribed
finite list of entries. Poles of their power-basis coordinates exclude finitely many points. -/
theorem eventually_analyticFamily {E I : Type*} [Field E] [Algebra (RatFunc ℂ) E] [Finite I]
    (b : PowerBasis (RatFunc ℂ) E) (a : I → E) (x : ℕ → ℂ) (hx : Function.Injective x) :
    ∀ᶠ n in atTop, ∃ (j : E →+* PuncturedGerm (x n)) (v : I → ℂ → ℂ),
      j.comp (algebraMap (RatFunc ℂ) E) = rationalGerm (x n) ∧
        ∀ i, AnalyticAt ℂ (v i) (x n) ∧ j (a i) = Germ.ofFun (v i) := by
  let c (i : I) (s : Fin b.dim) := b.basis.repr (a i) s
  have ht := hx.tendsto_cofinite.mono_left atTop_le_cofinite
  have hgood : ∀ᶠ n in atTop, ∀ i s, (c i s).denom.eval (x n) ≠ 0 :=
    eventually_all.mpr fun i => eventually_all.mpr fun s =>
      ht.eventually (eventually_cofinite_not_isRoot (c i s).denom_ne_zero)
  filter_upwards [eventually_branchEmbedding b x hx, hgood] with n hj hgood
  obtain ⟨j, φ, hbase, ha, hgen⟩ := hj
  let v (i : I) (t : ℂ) := ∑ s, (c i s).eval (RingHom.id ℂ) t * φ t ^ s.val
  refine ⟨j, v, hbase, fun i => ⟨?_, ?_⟩⟩
  · apply Finset.analyticAt_fun_sum
    intro s _
    apply AnalyticAt.mul _ (ha.pow _)
    simpa only [RatFunc.eval, Polynomial.eval₂_id, Pi.div_def] using
      ((c i s).num.differentiable.analyticAt (x n)).div
        ((c i s).denom.differentiable.analyticAt (x n)) (hgood i s)
  · conv_lhs => rw [← b.basis.sum_repr (a i)]
    simp_rw [map_sum, Algebra.smul_def, map_mul, b.basis_eq_pow, map_pow, hgen]
    change (∑ s, j (algebraMap (RatFunc ℂ) E (c i s)) * Germ.ofFun φ ^ s.val) = _
    have hscalar (r : RatFunc ℂ) : j (algebraMap _ E r) =
        Germ.coeRingHom (𝓝[≠] (x n)) (fun t => r.eval (RingHom.id ℂ) t) :=
      DFunLike.congr_fun hbase r
    simp_rw [hscalar]
    change (∑ s : Fin b.dim, Germ.coeRingHom (𝓝[≠] (x n)) (fun t => (c i s).eval (RingHom.id ℂ) t) *
      (Germ.coeRingHom (𝓝[≠] (x n)) φ) ^ s.val) = _
    simp_rw [← map_pow, ← map_mul, ← map_sum]
    exact congrArg (Germ.coeRingHom (𝓝[≠] (x n))) (funext fun t => by simp [v])

end OMA.Bugeaud32RoundThree

namespace OMA.Bugeaud32RoundThree

open Filter
open scoped Topology Classical

/-- Realize an invertible algebraic matrix as local analytic functions, preserving its
determinant at the center as well as all field identities in the punctured germ. -/
theorem eventually_analyticMatrix {E I : Type*} [Field E] [Algebra (RatFunc ℂ) E]
    [Fintype I] [DecidableEq I] (b : PowerBasis (RatFunc ℂ) E)
    (Φ : Matrix I I E) (hΦ : Φ.det ≠ 0) (x : ℕ → ℂ) (hx : Function.Injective x) :
    ∀ᶠ n in atTop, ∃ (j : E →+* PuncturedGerm (x n)) (v : ℂ → Matrix I I ℂ),
      j.comp (algebraMap (RatFunc ℂ) E) = rationalGerm (x n) ∧
      (v (x n)).det ≠ 0 ∧ ∀ i l, AnalyticAt ℂ (fun t => v t i l) (x n) ∧
        j (Φ i l) = Germ.ofFun (fun t => v t i l) := by
  let a : Option (I × I) → E := fun o => o.elim Φ.det⁻¹ (fun ij => Φ ij.1 ij.2)
  filter_upwards [eventually_analyticFamily b a x hx] with n hn
  obtain ⟨j, u, hbase, hu⟩ := hn
  let B : Matrix I I (ℂ → ℂ) := Matrix.of fun i l => u (some (i,l))
  let v (t : ℂ) : Matrix I I ℂ := B.map (Pi.evalRingHom (fun _ : ℂ => ℂ) t)
  let g : (ℂ → ℂ) →+* PuncturedGerm (x n) := Germ.coeRingHom _
  have hmap : j.mapMatrix Φ = g.mapMatrix B := by
    ext i l
    exact (hu (some (i,l))).2
  have hdet : j Φ.det = g B.det := by rw [j.map_det, g.map_det, hmap]
  have hid : g (B.det * u none) = 1 := by
    rw [map_mul, ← hdet, ← show j (Φ.det⁻¹) = g (u none) from (hu none).2,
      ← map_mul, mul_inv_cancel₀ hΦ, map_one]
  have hvdet (t : ℂ) : B.det t = (v t).det := (Pi.evalRingHom (fun _ : ℂ => ℂ) t).map_det B
  have hv : ContinuousAt v (x n) :=
    continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun l => (hu (some (i,l))).1.continuousAt
  have hc : ContinuousAt (fun t => (v t).det * u none t) (x n) :=
    ((Continuous.matrix_det continuous_id).continuousAt.comp hv).mul (hu none).1.continuousAt
  have he : (v (x n)).det * u none (x n) = 1 := by
    apply tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[≠] (x n)) (hc.tendsto.mono_left nhdsWithin_le_nhds)
      (g := fun _ : ℂ => (1 : ℂ)) tendsto_const_nhds
    exact (Germ.coe_eq.mp hid).mono fun t ht => by simpa only [Pi.mul_apply, hvdet] using ht
  exact ⟨j, v, hbase, left_ne_zero_of_mul (he.trans_ne one_ne_zero), fun i l => hu (some (i,l))⟩

end OMA.Bugeaud32RoundThree

namespace OMA.Bugeaud32RoundThree

open Filter
open scoped Topology Classical

end OMA.Bugeaud32RoundThree

namespace OMA.Bugeaud32RoundThree

open Polynomial

/-- Relative algebraic closedness keeps minimal polynomials of algebraic constants unchanged. -/
theorem minpoly_over_regular {F L E : Type*} [Field F] [Field L] [Field E]
    [Algebra F L] [Algebra L E] [Algebra F E] [IsScalarTower F L E]
    (hreg : ∀ y : L, IsIntegral F y → y ∈ (algebraMap F L).range)
    {θ : E} (hθ : IsIntegral F θ) :
    minpoly L θ = (minpoly F θ).map (algebraMap F L) := by
  let f := algebraMap F L
  have hm := minpoly.monic hθ
  have hm' := minpoly.monic (hθ.tower_top (A := L))
  have hdiv := minpoly.dvd_map_of_isScalarTower F L θ
  obtain ⟨P, hP⟩ := (Polynomial.mem_map_range f).2 (fun i =>
    hreg _ (isIntegral_coeff_of_dvd _ _ hm hm' hdiv i))
  change P.map f = minpoly L θ at hP
  have hzero : aeval θ P = 0 := by
    rw [← aeval_map_algebraMap L, hP, minpoly.aeval]
  have hback := Polynomial.map_dvd f (minpoly.dvd F θ hzero)
  rw [hP] at hback
  exact eq_of_monic_of_dvd_of_natDegree_le (hm.map f) hm' hback
    (natDegree_le_of_dvd hdiv (hm.map f).ne_zero)

/-- Independence in the function field persists over any finite algebraic coefficient
field in the same ambient field, once relative algebraic closedness is established. -/
theorem independent_over_finite_coefficients {F E I : Type*} [Field F] [CharZero F] [Field E]
    [Algebra F E] (L M : IntermediateField F E) [FiniteDimensional F M]
    (hreg : ∀ y : L, IsIntegral F y → y ∈ (algebraMap F L).range)
    (f : I → L) (hf : LinearIndependent F f) : LinearIndependent M (L.val ∘ f) := by
  let b := Field.powerBasisOfFiniteOfSeparable F M
  have hd : (minpoly L (b.gen : E)).natDegree = b.dim := by
    have hθ : IsIntegral F (b.gen : E) := b.isIntegral_gen.map M.val
    rw [minpoly_over_regular hreg hθ, (minpoly.monic hθ).natDegree_map]
    change (minpoly F (M.val b.gen)).natDegree = b.dim
    rw [minpoly.algHom_eq M.val M.val.injective, b.natDegree_minpoly]
  have hpow := linearIndependent_pow (K := L) (b.gen : E)
  rw [hd] at hpow
  have disj : M.LinearDisjoint L := by
    apply IntermediateField.LinearDisjoint.of_basis_left b.basis
    change LinearIndependent L (fun j : Fin b.dim => ((b.basis j : M) : E))
    simp_rw [b.basis_eq_pow, IntermediateField.coe_pow]
    exact hpow
  exact disj.linearIndependent_right hf

end OMA.Bugeaud32RoundThree

namespace OMA.Bugeaud32RoundThree

/-- Descend a putative relation over all algebraic coefficients to its finite coefficient field. -/
theorem independent_over_algebraic_coefficients {F E I : Type*} [Field F] [CharZero F]
    [Field E] [Algebra F E] [Fintype I] (L : IntermediateField F E)
    (hreg : ∀ y : L, IsIntegral F y → y ∈ (algebraMap F L).range)
    (f : I → L) (hf : LinearIndependent F f) :
    LinearIndependent (algebraicClosure F E) (L.val ∘ f) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  let t (j : I) : E := c j
  let M := IntermediateField.adjoin F (Set.range t)
  let : FiniteDimensional F M := IntermediateField.finiteDimensional_adjoin (by
    rintro _ ⟨j,rfl⟩
    exact (mem_algebraicClosure_iff.mp (c j).property).isIntegral)
  let b (j : I) : M := ⟨t j, IntermediateField.subset_adjoin F _ (Set.mem_range_self j)⟩
  have hind := independent_over_finite_coefficients L M hreg f hf
  have h := Fintype.linearIndependent_iff.mp hind b (by exact hc) i
  exact Subtype.ext (show t i = 0 from congrArg Subtype.val h)

end OMA.Bugeaud32RoundThree

namespace OMA.Bugeaud32RoundThree

open Polynomial Filter Bugeaud32RoundOne Bugeaud32RoundTwo
open scoped BigOperators Classical

/-- The cleared disk identity in the target transports any putative relation on its
values to every rational matrix product and forward orbit point. -/
theorem disk_orbit_relation {I : Type*} [Fintype I] [DecidableEq I]
    (a : I → ℕ → ℕ) (D : Matrix I I (RatFunc ℚ)) {k : ℕ} {β : ℚ}
    (hk : 2 ≤ k) (hp : 0 < β) (hb : β < 1)
    (heq : ∀ i (z : ℂ), ‖z‖ < 1 → aeval z (rowDen (D i)) * series (a i) z =
      ∑ j, aeval z (rowNum (D i) j) * series (a j) (z ^ k))
    (hreg : ∀ n i j, (D i j).denom.eval (orbit β k n) ≠ 0)
    (τ : I → ℂ) (hτ : dotProduct τ (fun j => series (a j) β) = 0) (n : ℕ) :
    dotProduct τ (((orbitProduct (orbit β k) D n).map (algebraMap ℚ ℂ)).mulVec
      (fun j => series (a j) (orbit β k n))) = 0 := by
  apply orbitProduct_relation (algebraMap ℚ ℂ) (orbit β k) D
    (fun n j => series (a j) (orbit β k n)) _ τ (by simpa [orbit] using hτ)
  intro m
  funext i
  let q := orbit β k m
  have hnext : orbit β k (m+1) = q ^ k := by simp [q, orbit, pow_succ k, pow_mul]
  have qlt : q < 1 := pow_lt_one₀ hp.le hb (pow_pos (by omega : 0 < k) m).ne'
  have qpos : 0 < q := pow_pos hp _
  have e := heq i q (Bugeaud32RoundTwo.norm_rat_lt qpos.le qlt)
  have hd : (rowDen (D i)).eval q ≠ 0 := by
    simpa [rowDen, Polynomial.eval_prod] using Finset.prod_ne_zero_iff.mpr
      (fun j (_ : j ∈ (Finset.univ : Finset I)) => hreg m i j)
  have castp (p : ℚ[X]) : aeval (q : ℂ) p = ((p.eval q : ℚ) : ℂ) :=
    aeval_algebraMap_apply_eq_algebraMap_eval q p
  apply mul_left_cancel₀ (show aeval (q : ℂ) (rowDen (D i)) ≠ 0 by
    rw [castp]; exact_mod_cast hd)
  rw [e, Matrix.mulVec, dotProduct, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [hnext, Rat.cast_pow, ← mul_assoc, castp, castp]
  change _ = (((rowDen (D i)).eval q : ℚ) : ℂ) * ((rv (D i j) q : ℚ) : ℂ) * _
  rw [← Rat.cast_mul, Bugeaud32RoundTwo.clear_row (D i) q (hreg m i)]

/-- After removing initial zero coefficients, the auxiliary polynomial at a zero
of its argument specializes to its constant term. Nonmembership yields the
Liouville bound on arbitrarily late orbit samples. -/
theorem auxiliary_sample_lower {K I : Type*} [Field K] [NumberField K]
    (ι : K →+* ℂ) (x : ℕ → K) (hx : Function.Injective x) (A : ℕ → Matrix I I K)
    {d : ℕ} (P : Fin (d+1) → MvPolynomial (I × I) K[X])
    (h : MvPolynomial.map (algebraMap K[X] (RatFunc K)) (P 0) ∉ orbitIdeal x hx A)
    (F : ℕ → ℂ) (hF : ∀ n, F n = 0) :
    ∃ᶠ n in atTop, polynomialSamples x A (P 0) n ≠ 0 ∧
      (Height.mulHeight₁ (polynomialSamples x A (P 0) n))⁻¹ ≤
        ‖∑ j, ι (polynomialSamples x A (P j) n) * F n ^ j.val‖ := by
  apply (frequently_nonzero_of_nonmember x hx A (P 0) h).mono
  intro n hn
  refine ⟨hn, ?_⟩
  simpa [hF n, Fin.sum_univ_succ] using liouville_height (NumberField.InfinitePlace.mk ι) hn

end OMA.Bugeaud32RoundThree

namespace OMA.Bugeaud32RoundFour
open Bugeaud32RoundThree Polynomial Filter
open scoped Topology Classical

variable {K : Type*} [Field K] [Algebra K ℂ]

/-- Extend the constant field in a rational function, keeping its variable fixed. -/
noncomputable def extendRat : RatFunc K →+* RatFunc ℂ :=
  let f := (algebraMap ℂ[X] (RatFunc ℂ)).comp (mapRingHom (algebraMap K ℂ))
  RatFunc.liftRingHom f (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
    ((FaithfulSMul.algebraMap_injective ℂ[X] (RatFunc ℂ)).comp
      (Polynomial.map_injective _ (algebraMap K ℂ).injective)))

private theorem extendRat_comp : (extendRat (K := K)).comp (algebraMap K[X] (RatFunc K)) =
    (algebraMap ℂ[X] (RatFunc ℂ)).comp (mapRingHom (algebraMap K ℂ)) :=
  RatFunc.liftRingHom_comp_algebraMap _ _

/-- Away from finitely many samples, every continuous branch of a fixed arithmetic
polynomial germ takes an algebraic value at the center. -/
theorem eventually_specializes {x : ℕ → K} (hx : Function.Injective x)
    {p : (RatFunc K)[X]} (hp : p ≠ 0) :
    ∀ᶠ n in atTop, ∀ v : ℂ → ℂ, ContinuousAt v (algebraMap K ℂ (x n)) →
      p.eval₂ ((rationalGerm (algebraMap K ℂ (x n))).comp extendRat) (Germ.ofFun v) = 0 →
        IsAlgebraic K (v (algebraMap K ℂ (x n))) := by
  let ι := algebraMap K ℂ
  let e := algebraMap K[X] (RatFunc K)
  let P := IsLocalization.integerNormalization (nonZeroDivisors K[X]) p
  obtain ⟨d, hd, hdP⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors K[X]) p
  have hde : e d ≠ 0 := by
    simpa [e] using (FaithfulSMul.algebraMap_injective K[X] (RatFunc K)).ne (nonZeroDivisors.ne_zero hd)
  have hP : P.map e = C (e d) * p := by
    simpa only [P, e, ← algebraMap_smul (RatFunc K) d p, smul_eq_C_mul] using hdP
  have hne : P ≠ 0 := fun hz => by simp [hz, hde, hp] at hP
  let Q := P.map (mapRingHom ι)
  have hQ : Q.map (algebraMap ℂ[X] (RatFunc ℂ)) = (P.map e).map extendRat := by
    simp only [Q, Polynomial.map_map, e, extendRat_comp, ι]
  filter_upwards [(hx.tendsto_cofinite.mono_left atTop_le_cofinite).eventually
    (eventually_cofinite_not_isRoot (leadingCoeff_ne_zero.mpr hne))] with n hn
  intro v hv hg
  let t := ι (x n)
  have hzero : Germ.ofFun (l := 𝓝[≠] t) (fun w => biEval Q (w,v w)) = 0 := by
    rw [← polynomial_branch_germ, hQ, hP, Polynomial.map_mul, eval₂_mul, eval₂_map, eval₂_map, hg, mul_zero]
  have hc : ContinuousAt (fun w => biEval Q (w,v w)) t :=
    (analytic_biEval Q (t,v t)).continuousAt.comp (f := fun w => (w,v w)) (continuousAt_id.prodMk hv)
  have he : biEval Q (t,v t) = 0 :=
    tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[≠] t) (hc.tendsto.mono_left nhdsWithin_le_nhds)
      (g := fun _ : ℂ => (0 : ℂ)) tendsto_const_nhds (Germ.coe_eq.mp hzero)
  refine ⟨P.map (evalRingHom (x n)), ?_, ?_⟩
  · intro hz
    have hz' := congrArg (fun q : K[X] => q.coeff P.natDegree) hz
    apply hn
    simpa [coeff_map, coeff_natDegree] using hz'
  · have comm : (evalRingHom t).comp (mapRingHom ι) = ι.comp (evalRingHom (x n)) := by
      ext q <;> simp [t]
    change ((P.map (mapRingHom ι)).map (evalRingHom t)).eval (v t) = 0 at he
    rw [Polynomial.map_map, comm, ← Polynomial.map_map, eval_map] at he
    exact he

end OMA.Bugeaud32RoundFour

namespace OMA.Bugeaud32RoundFour
open Bugeaud32RoundThree Polynomial Filter
open scoped Topology Classical
variable {K I : Type*} [Field K] [Algebra K ℂ] [Fintype I] [DecidableEq I]

/-- Realize an arithmetic matrix without extending the constants in its defining
relations. Its values at good samples are algebraic over the original constants. -/
theorem arithmeticMatrix_germs (Φ : Matrix I I (AlgebraicClosure (RatFunc K))) (hd : Φ.det ≠ 0)
    (x : ℕ → K) (hx : Function.Injective x) :
    ∀ᶠ n in atTop, ∃ v : ℂ → Matrix I I ℂ,
      (v (algebraMap K ℂ (x n))).det ≠ 0 ∧
      (∀ i l, AnalyticAt ℂ (fun t => v t i l) (algebraMap K ℂ (x n)) ∧
        IsAlgebraic K (v (algebraMap K ℂ (x n)) i l) ∧
        ∃ q : (RatFunc K)[X], q.Monic ∧
          q.eval₂ ((rationalGerm (algebraMap K ℂ (x n))).comp extendRat)
            (Germ.ofFun fun z => v z i l) = 0) ∧
      ∀ p : MatrixPoly I K, MvPolynomial.aeval (fun ij : I × I => Φ ij.1 ij.2) p = 0 →
        MvPolynomial.eval₂Hom ((rationalGerm (algebraMap K ℂ (x n))).comp extendRat)
          (fun ij : I × I => Germ.ofFun (fun t => v t ij.1 ij.2)) p = 0 := by
  let E := AlgebraicClosure (RatFunc ℂ)
  let c := (algebraMap (RatFunc ℂ) E).comp (extendRat (K := K))
  let := c.toAlgebra
  let ι : AlgebraicClosure (RatFunc K) →ₐ[RatFunc K] E := IsAlgClosed.lift
  let a (ij : I × I) := ι (Φ ij.1 ij.2)
  let L := IntermediateField.adjoin (RatFunc ℂ) (Set.range a)
  let : FiniteDimensional (RatFunc ℂ) L := IntermediateField.finiteDimensional_adjoin
    (fun y _ => Algebra.IsIntegral.isIntegral y)
  let d := (algebraMap (RatFunc ℂ) L).comp (extendRat (K := K))
  let u (ij : I × I) : L := ⟨a ij, IntermediateField.subset_adjoin _ _ (Set.mem_range_self ij)⟩
  let M : Matrix I I L := Matrix.of fun i l => u (i,l)
  have hdM : M.det ≠ 0 := by
    intro hz
    have he := congrArg L.val hz
    rw [L.val.map_det, map_zero] at he
    exact hd (ι.injective (by rw [map_zero, ι.toRingHom.map_det]; exact he))
  have hdL : L.val.toRingHom.comp d = c := RingHom.ext fun _ => rfl
  let q (i l : I) := minpoly (RatFunc K) (Φ i l)
  have hq (i l : I) : (q i l).eval₂ d (M i l) = 0 := by
    apply L.val.injective
    rw [Polynomial.hom_eval₂, hdL, map_zero]
    change aeval (ι (Φ i l)) (q i l) = 0
    rw [aeval_algHom_apply, show aeval (Φ i l) (q i l) = 0 from minpoly.aeval _ _, map_zero]
  have hspec : ∀ᶠ n in atTop, ∀ i l (v : ℂ → ℂ),
      ContinuousAt v (algebraMap K ℂ (x n)) →
      (q i l).eval₂ ((rationalGerm (algebraMap K ℂ (x n))).comp extendRat) (Germ.ofFun v) = 0 →
      IsAlgebraic K (v (algebraMap K ℂ (x n))) :=
    eventually_all.mpr fun i => eventually_all.mpr fun l =>
      eventually_specializes hx (minpoly.ne_zero (Algebra.IsIntegral.isIntegral _))
  filter_upwards [eventually_analyticMatrix (Field.powerBasisOfFiniteOfSeparable (RatFunc ℂ) L)
    M hdM (fun n => algebraMap K ℂ (x n)) ((algebraMap K ℂ).injective.comp hx), hspec] with n hn hs
  obtain ⟨j,v,hj,hdet,hv⟩ := hn
  have hcomp : j.comp d = (rationalGerm (algebraMap K ℂ (x n))).comp extendRat := by
    dsimp only [d]
    rw [← RingHom.comp_assoc, hj]
  have heq (i l : I) : (q i l).eval₂ ((rationalGerm (algebraMap K ℂ (x n))).comp extendRat)
      (Germ.ofFun (fun t => v t i l)) = 0 := by
    have he := congrArg j (hq i l)
    rwa [Polynomial.hom_eval₂, hcomp, (hv i l).2, map_zero] at he
  refine ⟨v,hdet,fun i l => ⟨(hv i l).1,hs i l _ (hv i l).1.continuousAt (heq i l),
    q i l,minpoly.monic (Algebra.IsIntegral.isIntegral _),heq i l⟩,?_⟩
  intro p hp
  have he : MvPolynomial.eval₂Hom d u p = 0 := by
    apply L.val.injective
    rw [MvPolynomial.map_eval₂Hom, hdL, map_zero]
    have hι := congrArg ι.toRingHom hp
    rw [MvPolynomial.map_aeval _ ι.toRingHom, map_zero] at hι
    rw [show ι.toRingHom.comp (algebraMap (RatFunc K) _) = c from RingHom.ext ι.commutes] at hι
    exact hι
  have hh := congrArg j he
  rw [MvPolynomial.map_eval₂Hom, hcomp, map_zero] at hh
  have hu : (fun ij => j (u ij)) = (fun ij : I × I => (Germ.ofFun fun t => v t ij.1 ij.2 :
      PuncturedGerm (algebraMap K ℂ (x n)))) := funext fun ij => (hv ij.1 ij.2).2
  rwa [hu] at hh

end OMA.Bugeaud32RoundFour

namespace OMA.Bugeaud32RoundFour
open Bugeaud32RoundThree Polynomial Filter
open scoped Topology Classical
variable {I : Type*} {K : Type} [Fintype I] [DecidableEq I] [Field K] [Algebra K ℂ]

/-- The transition product starting at a variable argument. -/
noncomputable def diskProduct (k : ℕ) (D : Matrix I I (RatFunc K)) (t : ℂ) :
    ℕ → Matrix I I ℂ
  | 0 => 1
  | m+1 => diskProduct k D t m * D.map (fun r => r.eval (algebraMap K ℂ) (t ^ k ^ m))

omit [Algebra K ℂ] in
private theorem orbit_shift {x : ℕ → K} {k : ℕ} (hs : ∀ n, x (n+1) = x n ^ k)
    (n m : ℕ) : x (n+m) = x n ^ k ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [← Nat.add_assoc, hs, ih, pow_succ, pow_mul]

theorem diskProduct_shift {x : ℕ → K} {k : ℕ} (hs : ∀ n, x (n+1) = x n ^ k)
    (D : Matrix I I (RatFunc K)) (n m : ℕ) :
    (algebraMap K ℂ).mapMatrix (orbitProduct x D n) *
      diskProduct k D (algebraMap K ℂ (x n)) m =
        (algebraMap K ℂ).mapMatrix (orbitProduct x D (n+m)) := by
  induction m with
  | zero => simp [diskProduct]
  | succ m ih =>
    rw [diskProduct, ← Matrix.mul_assoc, ih, ← Nat.add_assoc, orbitProduct, map_mul]
    congr 1
    ext i l
    simp [RatFunc.eval, orbit_shift hs n m, ← map_pow, Polynomial.eval₂_at_apply]

end OMA.Bugeaud32RoundFour

namespace OMA.Bugeaud32RoundFour
open MvPolynomial Module
open scoped BigOperators Classical

/-- Images of degree-bounded polynomials, including images in an arbitrary quotient. -/
noncomputable def degreeImage {K σ A : Type*} [Field K] [CommRing A] [Algebra K A]
    (f : MvPolynomial σ K →ₐ[K] A) (d : ℕ) : Submodule K A :=
  (restrictTotalDegree σ K d).map f.toLinearMap

/-- Box partition of the exponent vectors gives a bound uniform in the ideal and degree. -/
theorem degreeImage_doubling {K σ A : Type*} [Field K] [CommRing A] [Algebra K A]
    [Fintype σ] (f : MvPolynomial σ K →ₐ[K] A) (d : ℕ) :
    finrank K (degreeImage f (2*d)) ≤ (2 * Fintype.card σ + 1) ^ Fintype.card σ *
      finrank K (degreeImage f d) := by
  let s := Fintype.card σ
  let w := d / s + 1
  have hw : 0 < w := Nat.zero_lt_succ _
  let B := σ → Fin (2*s+1)
  let e (b : B) : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => (b i).val * w)
  let V := degreeImage f d
  let : Module.Finite K V := inferInstanceAs (Module.Finite K ((restrictTotalDegree σ K d).map _))
  let T : (B → V) →ₗ[K] A := {
    toFun := fun u => ∑ b, f (monomial (e b) 1) * (u b : A)
    map_add' := fun u v => by simp [mul_add, Finset.sum_add_distrib]
    map_smul' := fun c u => by simp [Finset.smul_sum] }
  have cover : degreeImage f (2*d) ≤ LinearMap.range T := by
    rw [degreeImage, Submodule.map_le_iff_le_comap, restrictTotalDegree, restrictSupport_eq_span,
      Submodule.span_le]
    rintro _ ⟨m, hm, rfl⟩
    have hsum : ∑ i, m i ≤ 2*d := by
      change m.sum (fun _ t => t) ≤ 2*d at hm
      rwa [Finsupp.sum_fintype m (fun _ (t : ℕ) => t) (fun _ => rfl)] at hm
    have hbound (i : σ) : m i / w < 2*s+1 := by
      have hs : 0 < s := Fintype.card_pos_iff.mpr ⟨i⟩
      have h₁ := (Finset.single_le_sum (f := fun j => m j) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)).trans hsum
      have h₂ : d < s * w := Nat.lt_mul_div_succ d hs
      apply (Nat.div_lt_iff_lt_mul hw).mpr
      nlinarith
    let b : B := fun i => ⟨m i / w, hbound i⟩
    let r : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => m i % w)
    have hr : monomial r (1 : K) ∈ restrictTotalDegree σ K d := by
      rw [restrictTotalDegree, monomial_mem_restrictSupport]
      left
      change r.sum (fun _ t => t) ≤ d
      rw [Finsupp.sum_fintype r (fun _ (t : ℕ) => t) (fun _ => rfl)]
      calc
        ∑ i, r i ≤ ∑ _ : σ, d / s := Finset.sum_le_sum fun i _ =>
          Nat.le_of_lt_succ (Nat.mod_lt (m i) hw)
        _ ≤ d := by simpa [s, Nat.mul_comm] using Nat.div_mul_le_self d s
    let v : V := ⟨f (monomial r 1), ⟨_, hr, rfl⟩⟩
    have he : e b + r = m := by
      ext i
      exact Nat.div_add_mod' (m i) w
    refine ⟨fun c => if c = b then v else 0, ?_⟩
    change (∑ c : B, f (monomial (e c) 1) * ((if c = b then v else 0 : V) : A)) =
      f (monomial m 1)
    rw [Finset.sum_eq_single b]
    · simp [v, ← map_mul, monomial_mul, he]
    · intro c _ hc
      simp [hc]
    · simp
  calc
    _ ≤ finrank K (LinearMap.range T) := Submodule.finrank_mono cover
    _ ≤ finrank K (B → V) := T.finrank_range_le
    _ = _ := by simp [Module.finrank_pi_fintype, B, s, V]

end OMA.Bugeaud32RoundFour

namespace OMA.Bugeaud32RoundFour
open MvPolynomial
open scoped BigOperators Classical
variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I]

/-- Substituting linear forms preserves each piece of the total-degree filtration. -/
theorem linearSub_degree {σ τ : Type*} (u : σ → MvPolynomial τ K)
    (hu : ∀ i, (u i).totalDegree ≤ 1) (d : ℕ) :
    restrictTotalDegree σ K d ≤ (restrictTotalDegree τ K d).comap (aeval u).toLinearMap := by
  rw [restrictTotalDegree, restrictSupport_eq_span, Submodule.span_le]
  rintro _ ⟨m, hm, rfl⟩
  apply (mem_restrictTotalDegree _ _ _).mpr
  change (aeval u (monomial m 1)).totalDegree ≤ d
  rw [aeval_monomial, map_one, one_mul]
  apply (totalDegree_finsetProd _ _).trans
  apply le_trans _ hm
  exact Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans (by
    have := Nat.mul_le_mul_left (m i) (hu i)
    simpa [Nat.mul_comm] using this)

/-- Polynomial substitution induced by left matrix multiplication. -/
noncomputable def leftSub (C : Matrix I I K) :
    MvPolynomial (I × I) K →ₐ[K] MvPolynomial (I × I) K :=
  aeval fun ij => ∑ r, MvPolynomial.C (C ij.1 r) * X (r,ij.2)

omit [DecidableEq I] in
theorem leftSub_preserves (C : Matrix I I K) (d : ℕ) :
    restrictTotalDegree (I × I) K d ≤ (restrictTotalDegree (I × I) K d).comap
      (leftSub C).toLinearMap := by
  apply linearSub_degree
  intro ij
  exact totalDegree_finsetSum_le fun r _ => (totalDegree_mul _ _).trans (by simp)

omit [DecidableEq I] in
private theorem leftSub_comp (C B : Matrix I I K) :
    (leftSub C).comp (leftSub B) = leftSub (B*C) := by
  ext ⟨i,j⟩
  simp only [AlgHom.comp_apply, leftSub, aeval_X, map_sum, map_mul, aeval_C, Matrix.mul_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_assoc]
  rfl

private theorem leftSub_one : leftSub (1 : Matrix I I K) = AlgHom.id _ _ := by
  ext ⟨i,j⟩
  simp [leftSub, Matrix.one_apply, ite_mul]

/-- An invertible constant change of rows preserves the image in every quotient,
even if the ideal itself is moved by the substitution. -/
theorem degreeImage_leftSub {A : Type*} [CommRing A] [Algebra K A]
    (f : MvPolynomial (I × I) K →ₐ[K] A) (C : Matrix I I K) (h : IsUnit C.det) (d : ℕ) :
    degreeImage (f.comp (leftSub C)) d = degreeImage f d := by
  apply le_antisymm
  · rintro _ ⟨p,hp,rfl⟩
    exact ⟨_,leftSub_preserves C d hp,rfl⟩
  · rintro _ ⟨p,hp,rfl⟩
    refine ⟨leftSub C⁻¹ p,leftSub_preserves C⁻¹ d hp,?_⟩
    change f (((leftSub C).comp (leftSub C⁻¹)) p) = f p
    rw [leftSub_comp, Matrix.nonsing_inv_mul _ h, leftSub_one]
    rfl

end OMA.Bugeaud32RoundFour

namespace OMA.Bugeaud32RoundFour
open Bugeaud32RoundThree Height Polynomial
open scoped Classical BigOperators
variable {K I : Type*} [Field K] [AdmissibleAbsValues K]

private theorem tupleHeight_le [Fintype I] (v : I → K) :
    logHeight v ≤ ∑ i, logHeight₁ (v i) := by
  let a (i : I) : Fin 2 → K := ![v i,1]
  have ha (i : I) : a i ≠ 0 := fun h => by simpa [a] using congrFun h 1
  let f (i j : I) : Fin 2 := if j = i then 0 else 1
  have he : (fun i => ∏ j, a j (f i j)) = v := by
    funext i
    rw [Finset.prod_eq_single i]
    · simp [f,a]
    · intro j _ h
      simp [f,h,a]
    · simp
  calc
    _ = logHeight (fun i => ∏ j, a j (f i j)) := congrArg _ he.symm
    _ ≤ logHeight (fun t : I → Fin 2 => ∏ i, a i (t i)) := logHeight_comp_le f (fun t : I → Fin 2 => ∏ i, a i (t i))
    _ = _ := by rw [logHeight_fun_prod_eq ha]; simp [a, logHeight₁_eq_logHeight]

private theorem polynomialHeight (p : K[X]) :
    ∃ C ≥ (0 : ℝ), ∀ y, logHeight₁ (p.eval y) ≤ C * (1 + logHeight₁ y) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨A,hA,hp⟩ := hp
    obtain ⟨B,hB,hq⟩ := hq
    let u : ℝ := totalWeight K * Real.log 2
    have hu : 0 ≤ u := by dsimp [u]; positivity
    refine ⟨u+A+B, by positivity, fun y => ?_⟩
    rw [eval_add]
    apply (logHeight₁_add_le _ _).trans
    have hy := zero_le_logHeight₁ y
    dsimp only [u] at *
    nlinarith [hp y,hq y, mul_nonneg hu hy]
  | monomial n a =>
    refine ⟨logHeight₁ a + n, by positivity, fun y => ?_⟩
    rw [eval_monomial]
    apply (logHeight₁_mul_le _ _).trans
    rw [logHeight₁_pow]
    nlinarith [zero_le_logHeight₁ a, zero_le_logHeight₁ y]

private theorem rationalHeight (r : RatFunc K) :
    ∃ C ≥ (0 : ℝ), ∀ y, logHeight₁ (r.eval (RingHom.id K) y) ≤ C * (1 + logHeight₁ y) := by
  obtain ⟨A,hA,ha⟩ := polynomialHeight r.num
  obtain ⟨B,hB,hb⟩ := polynomialHeight r.denom
  refine ⟨A+B, by positivity, fun y => ?_⟩
  simp only [RatFunc.eval, eval₂_id, div_eq_mul_inv]
  apply (logHeight₁_mul_le _ _).trans
  rw [logHeight₁_inv, add_mul]
  exact add_le_add (ha y) (hb y)

private noncomputable def augmented (D : Matrix I I (RatFunc K)) :
    Option I × Option I → RatFunc K
  | (none,none) => 1
  | (some l,some j) => D j l
  | _ => 0

private noncomputable def affineRow (A : Matrix I I K) (i : I) : Option I → K
  | none => 1
  | some j => A i j

/-- Logarithmic heights of all entries grow at most as the orbit exponent.
The constant depends on the system and starting point and is uniform in the iterate. -/
theorem orbitProduct_height [Fintype I] [DecidableEq I] (D : Matrix I I (RatFunc K))
    (α : K) {k : ℕ} (hk : 2 ≤ k) :
    ∃ C ≥ (0 : ℝ), ∀ n i j, logHeight₁ (orbitProduct (fun l => α ^ k ^ l) D n i j) ≤ C * k ^ n := by
  let x (n : ℕ) := α ^ k ^ n
  let A := orbitProduct x D
  let B := augmented D
  choose c hc hcv using fun p => rationalHeight (B p)
  let T : ℝ := ∑ p, c p
  let W : ℝ := totalWeight K * Real.log (Nat.card (Option I))
  have hT : 0 ≤ T := Finset.sum_nonneg fun p _ => hc p
  have hW : 0 ≤ W := by
    apply mul_nonneg (by positivity) (Real.log_nonneg _)
    exact_mod_cast Nat.card_pos (α := Option I)
  let Bn (n : ℕ) (p : Option I × Option I) := (B p).eval (RingHom.id K) (x n)
  have hB (n : ℕ) : logHeight (Bn n) ≤ T * (1 + logHeight₁ (x n)) := by
    apply (tupleHeight_le _).trans
    rw [show T = ∑ p, c p from rfl, Finset.sum_mul]
    exact Finset.sum_le_sum fun p _ => hcv p (x n)
  have hstep (n : ℕ) (i : I) : logHeight (affineRow (A (n+1)) i) ≤
      W + T * (1 + logHeight₁ (x n)) + logHeight (affineRow (A n) i) := by
    have he : affineRow (A (n+1)) i = fun p => ∑ q, Bn n (p,q) * affineRow (A n) i q := by
      funext p
      cases p <;> simp [affineRow, Bn, B, augmented, Fintype.sum_option, A, orbitProduct,
        Matrix.mul_apply, mul_comm]
    rw [he]
    exact (logHeight_linearMap_apply_le _ _).trans (by linarith [hB n])
  let c₀ : ℝ := ∑ i, logHeight (affineRow (A 0) i)
  have hc₀ : 0 ≤ c₀ := Finset.sum_nonneg fun _ _ => logHeight_nonneg _
  let C := c₀ + W + T * (1 + logHeight₁ α)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hkn (n : ℕ) : (1 : ℝ) ≤ (k : ℝ)^n := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ k))
  have hrow (n : ℕ) (i : I) : logHeight (affineRow (A n) i) ≤ C * (k : ℝ)^n := by
    induction n with
    | zero =>
      have hh : logHeight (affineRow (A 0) i) ≤ c₀ :=
        Finset.single_le_sum (fun _ _ => logHeight_nonneg _) (Finset.mem_univ i)
      simp only [pow_zero, mul_one, C]
      linarith [mul_nonneg hT (by positivity : 0 ≤ 1 + logHeight₁ α)]
    | succ n ih =>
      apply (hstep n i).trans
      have hα : logHeight₁ (x n) = (k : ℝ)^n * logHeight₁ α := by simp [x,logHeight₁_pow]
      rw [hα, pow_succ]
      have hinc : W + T * (1 + (k : ℝ)^n * logHeight₁ α) ≤ C * (k : ℝ)^n := by
        dsimp only [C]
        nlinarith [mul_nonneg (add_nonneg hW hT) (sub_nonneg.mpr (hkn n)),
          mul_nonneg hc₀ (zero_le_one.trans (hkn n))]
      have h₂ : (2 : ℝ) ≤ k := by exact_mod_cast hk
      nlinarith [mul_nonneg (mul_nonneg hC (zero_le_one.trans (hkn n))) (sub_nonneg.mpr h₂)]
  refine ⟨C,hC,fun n i j => ?_⟩
  rw [logHeight₁_eq_logHeight]
  let pick : Fin 2 → Option I := ![some j,none]
  have he : ![A n i j,1] = affineRow (A n) i ∘ pick := by
    funext t
    fin_cases t <;> rfl
  rw [he]
  exact (logHeight_comp_le pick _).trans (hrow n i)

end OMA.Bugeaud32RoundFour

namespace OMA.Bugeaud32RoundFour
open Height Polynomial Bugeaud32RoundThree
open scoped BigOperators Classical
variable {K J σ : Type*} [Field K] [AdmissibleAbsValues K]

private theorem powersHeight [Finite J] (t : K) (d : ℕ) (e : J → ℕ) (h : ∀ j, e j ≤ d) :
    logHeight (fun j => t ^ e j) ≤ d * logHeight₁ t := by
  induction d generalizing e with
  | zero =>
    simp [fun j => Nat.eq_zero_of_le_zero (h j), show (fun _ : J => (1 : K)) = 1 from rfl]
  | succ d ih =>
    let a (j : J) := min (e j) d
    let b (j : J) : Fin 2 := if e j ≤ d then 1 else 0
    have he : (fun j => t ^ e j) = (fun j => t ^ a j) * (![t,1] ∘ b) := by
      funext j
      by_cases hj : e j ≤ d
      · simp [a,b,hj]
      · have hj' : e j = d+1 := by have := h j; omega
        simp [a,b,hj',pow_succ]
    rw [he]
    apply (logHeight_mul_le _ _).trans
    have hb := logHeight_comp_le b ![t,1]
    rw [← logHeight₁_eq_logHeight] at hb
    have ha := ih a (fun j => min_le_right (e j) d)
    push_cast
    linarith

private theorem productHeight [Finite J] [Fintype σ] (v : σ → J → K) :
    logHeight (∏ i, v i) ≤ ∑ i, logHeight (v i) := by
  induction (Finset.univ : Finset σ) using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (logHeight_mul_le _ _).trans (add_le_add_right ih _)

/-- A degree bound for each variable gives an additive height bound with one
coefficient-dependent constant. Repeated terms do not increase the slope. -/
theorem monomialSum_height [Fintype σ] [Fintype J] (a : J → K) (e : J → σ → ℕ)
    (d : σ → ℕ) (h : ∀ j i, e j i ≤ d i) :
    ∃ C : ℝ, ∀ x : σ → K, logHeight₁ (∑ j, a j * ∏ i, x i ^ e j i) ≤
      C + ∑ i, (d i : ℝ) * logHeight₁ (x i) := by
  let B : Fin 2 × Option J → K := fun p =>
    if p.1 = 0 then p.2.elim 0 a else p.2.elim 1 (fun _ => 0)
  refine ⟨totalWeight K * Real.log (Nat.card (Option J)) + logHeight B, fun x => ?_⟩
  let v (i : σ) (j : Option J) := x i ^ j.elim 0 (fun l => e l i)
  have he : ![∑ j, a j * ∏ i, x i ^ e j i,1] =
      fun k : Fin 2 => ∑ j, B (k,j) * (∏ i, v i) j := by
    funext k
    fin_cases k <;> simp [B, v, Fintype.sum_option, Finset.prod_apply]
  rw [logHeight₁_eq_logHeight, he]
  apply (logHeight_linearMap_apply_le B _).trans
  apply add_le_add_right
  apply (productHeight v).trans
  exact Finset.sum_le_sum fun i _ => powersHeight (x i) _ _ (fun j => by cases j <;> simp [h])

end OMA.Bugeaud32RoundFour

namespace OMA.Bugeaud32RoundFour
open Height Polynomial Bugeaud32RoundThree
open scoped BigOperators Classical
variable {K σ I : Type*} [Field K] [AdmissibleAbsValues K]

/-- Joint evaluation in the matrix variables and the single series variable. -/
theorem polynomialSample_height [Fintype σ] (P : MvPolynomial σ K[X]) {d b : ℕ}
    (hd : P.totalDegree ≤ d) (hb : ∀ m ∈ P.support, (P.coeff m).natDegree ≤ b) :
    ∃ C : ℝ, ∀ (t : K) (y : σ → K),
      logHeight₁ (P.eval₂ (evalRingHom t) y) ≤ C + b * logHeight₁ t +
        ∑ i, (d : ℝ) * logHeight₁ (y i) := by
  let J := (m : P.support) × (P.coeff m.val).support
  let a (j : J) := (P.coeff j.1.val).coeff j.2.val
  let e (j : J) : Option σ → ℕ := fun i => i.elim j.2.val j.1.val
  let D : Option σ → ℕ := fun i => i.elim b (fun _ => d)
  have he (j : J) (i : Option σ) : e j i ≤ D i := by
    cases i with
    | none => exact (le_natDegree_of_mem_supp _ j.2.prop).trans (hb _ j.1.prop)
    | some i =>
      exact MvPolynomial.degreeOf_le_iff.mp
        ((MvPolynomial.degreeOf_le_totalDegree P i).trans hd) _ j.1.prop
  obtain ⟨C,hC⟩ := monomialSum_height a e D he
  refine ⟨C,fun t y => ?_⟩
  let x (i : Option σ) := i.elim t y
  have huv : ∑ j, a j * ∏ i, x i ^ e j i = P.eval₂ (evalRingHom t) y := by
    rw [MvPolynomial.eval₂_eq', Fintype.sum_sigma]
    simp only [Fintype.prod_option, a, e, x, Option.elim_none, Option.elim_some,
      ← mul_assoc]
    conv_rhs => rw [← Finset.sum_attach]
    apply Finset.sum_congr rfl
    intro m _
    rw [coe_evalRingHom, eval_eq_sum, Polynomial.sum_def, Finset.sum_mul]
    conv_rhs => rw [← Finset.sum_attach]
    rfl
  have hh := hC x
  rw [huv, Fintype.sum_option] at hh
  simpa [D, x, add_assoc] using hh

/-- The degree-dependent slope is uniform over all auxiliary polynomials.
Only the additive constant depends on the particular polynomial. -/
theorem orbitSample_height [Fintype I] [DecidableEq I] (D : Matrix I I (RatFunc K))
    (α : K) {k : ℕ} (hk : 2 ≤ k) :
    ∃ B ≥ (0 : ℝ), ∀ (P : MvPolynomial (I × I) K[X]) (d b : ℕ), P.totalDegree ≤ d →
      (∀ m ∈ P.support, (P.coeff m).natDegree ≤ b) → ∃ C : ℝ, ∀ n,
      logHeight₁ (polynomialSamples (fun l => α ^ k ^ l)
        (orbitProduct (fun l => α ^ k ^ l) D) P n) ≤ C + B * (d+b : ℝ) * k^n := by
  obtain ⟨M,hM,hm⟩ := orbitProduct_height D α hk
  let s : ℝ := Fintype.card (I × I)
  refine ⟨logHeight₁ α + s * M, by dsimp only [s]; positivity, fun P d b hd hb => ?_⟩
  obtain ⟨C,hC⟩ := polynomialSample_height P hd hb
  refine ⟨C,fun n => ?_⟩
  let x (l : ℕ) := α ^ k ^ l
  let A := orbitProduct x D
  apply (hC (x n) (fun ij => A n ij.1 ij.2)).trans
  have hs : ∑ ij : I × I, (d : ℝ) * logHeight₁ (A n ij.1 ij.2) ≤
      s * ((d : ℝ) * (M * (k : ℝ)^n)) := by
    calc
      _ ≤ ∑ _ : I × I, (d : ℝ) * (M * (k : ℝ)^n) := Finset.sum_le_sum fun ij _ =>
        mul_le_mul_of_nonneg_left (hm n ij.1 ij.2) (by positivity)
      _ = _ := by simp [s]
  have hn : logHeight₁ (x n) = (k : ℝ)^n * logHeight₁ α := by simp [x,logHeight₁_pow]
  rw [hn]
  have hspos : 0 ≤ s := by dsimp [s]; positivity
  nlinarith [show 0 ≤ (d : ℝ) * logHeight₁ α * (k : ℝ)^n by positivity,
    show 0 ≤ (b : ℝ) * s * M * (k : ℝ)^n by positivity]

end OMA.Bugeaud32RoundFour

namespace OMA.Bugeaud32RoundFour
open Polynomial Module
open scoped BigOperators Classical
variable {K J V : Type*} [Field K] [Fintype J] [AddCommGroup V] [Module (RatFunc K) V]
    [Module K V] [IsScalarTower K (RatFunc K) V]

/-- Polynomial combinations of a finite list of vectors over the rational function field. -/
noncomputable def polyCombinations (v : J → V) (n : ℕ) :
    (J → degreeLT K n) →ₗ[K] V where
  toFun u := ∑ j, (algebraMap K[X] (RatFunc K) (u j).val) • v j
  map_add' u w := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a u := by
    simp [Finset.smul_sum, ← smul_assoc, Algebra.smul_def, RatFunc.algebraMap_C,
      RatFunc.algebraMap_eq_C]

private theorem degreeLT_rank (K : Type*) [Field K] (n : ℕ) :
    finrank K (degreeLT K n) = n := by
  simpa using Module.finrank_eq_card_basis (degreeLT.basis K n)

/-- A common denominator for the coordinates of the entire list bounds the
dimension of the output by the rational-function rank times the truncation length,
up to an additive constant independent of that length. -/
theorem polyCombinations_bound [FiniteDimensional (RatFunc K) V] (v : J → V) :
    ∃ h : ℕ, ∀ n, finrank K (LinearMap.range (polyCombinations (K := K) v n)) ≤
      finrank (RatFunc K) V * (n+h) := by
  let F := RatFunc K
  let H := finrank F V
  let b := Module.finBasis F V
  let coord (p : J × Fin H) := b.repr (v p.1) p.2
  obtain ⟨q,hq⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors K[X]) coord
  choose Q hQ using hq
  let e := algebraMap K[X] F
  have hne : e q.val ≠ 0 := by
    simp [e,F]
  have hrep (j : J) (i : Fin H) : e (Q (j,i)) = e q.val * b.repr (v j) i := by
    simpa only [Algebra.smul_def] using hQ (j,i)
  let h := Finset.univ.sup fun p => (Q p).natDegree
  let w (i : Fin H) := (e q.val)⁻¹ • b i
  refine ⟨h,fun n => ?_⟩
  have hle : LinearMap.range (polyCombinations (K := K) v n) ≤ LinearMap.range (polyCombinations (K := K) w (n+h)) := by
    rintro _ ⟨u,rfl⟩
    let a (i : Fin H) := ∑ j, (u j).val * Q (j,i)
    have ha (i : Fin H) : a i ∈ degreeLT K (n+h) := by
      apply Submodule.sum_mem
      intro j _
      by_cases hz : Q (j,i) = 0
      · simp [hz]
      rw [mem_degreeLT]
      apply (degree_mul_le _ _).trans_lt
      have h₁ := mem_degreeLT.mp (u j).prop
      have h₂ : (Q (j,i)).degree ≤ (h : ℕ) := degree_le_natDegree.trans (by
        exact_mod_cast Finset.le_sup (f := fun p => (Q p).natDegree) (Finset.mem_univ (j,i)))
      simpa using WithBot.add_lt_add_of_lt_of_le (by simpa using hz) h₁ h₂
    refine ⟨fun i => ⟨a i,ha i⟩,?_⟩
    change ∑ i, e (a i) • w i = ∑ j, e (u j).val • v j
    apply b.ext_elem
    intro i
    simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul, w,
      b.repr_self, Finsupp.single_apply, mul_ite, mul_one, mul_zero]
    simp [a, map_sum, map_mul, hrep, mul_comm, mul_left_comm]
    rw [← Finset.mul_sum, inv_mul_cancel_left₀ hne]
  calc
    _ ≤ finrank K (LinearMap.range (polyCombinations (K := K) w (n+h))) := Submodule.finrank_mono hle
    _ ≤ finrank K (Fin H → degreeLT K (n+h)) := LinearMap.finrank_range_le _
    _ = _ := by simp [finrank_pi_fintype,degreeLT_rank,H,F]

end OMA.Bugeaud32RoundFour

namespace OMA.Bugeaud32RoundFour
open Polynomial Module
open scoped BigOperators Classical
variable {K J U V : Type*} [Field K] [Fintype J] [Fintype U] [Nonempty U]
  [AddCommGroup V] [Module (RatFunc K) V] [Module K V] [IsScalarTower K (RatFunc K) V]
  [FiniteDimensional (RatFunc K) V]

/-- With the quotient doubling constant fixed, truncating at order proportional
to the product of the two degrees still leaves a nontrivial kernel. The threshold
for the second degree depends on the chosen output monomials. -/
theorem auxiliary_dimension_kernel (v : J → V) {A : ℕ} (_hA : 0 < A)
    (hr : finrank (RatFunc K) V ≤ A * Fintype.card U) (d : ℕ) :
    ∀ᶠ b : ℕ in Filter.atTop, let p := ((d+1)*(b+1))/(2*A)
      ∀ T : (Fin (d+1) → U → degreeLT K (b+1)) →ₗ[K]
        LinearMap.range (polyCombinations (K := K) v p), ∃ u ≠ 0, T u = 0 := by
  obtain ⟨h,hv⟩ := polyCombinations_bound (K := K) v
  filter_upwards [Filter.eventually_ge_atTop (2*A*h+1)] with b hb
  let p := ((d+1)*(b+1))/(2*A)
  dsimp only
  intro T
  have h₁ : p * (2*A) ≤ (d+1)*(b+1) := Nat.div_mul_le_self _ _
  have h₂ : 2*A*h < (d+1)*(b+1) := by nlinarith
  have h₃ : A*(p+h) < (d+1)*(b+1) := by nlinarith
  have hdim : finrank K (LinearMap.range (polyCombinations (K := K) v p)) <
      finrank K (Fin (d+1) → U → degreeLT K (b+1)) := by
    apply (hv p).trans_lt
    apply (Nat.mul_le_mul_right _ hr).trans_lt
    simpa [finrank_pi_fintype,degreeLT_rank,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using
      Nat.mul_lt_mul_of_pos_right h₃ (Fintype.card_pos (α := U))
  obtain ⟨u,hu,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt hdim (f := T))
  exact ⟨u,hn,hu⟩

end OMA.Bugeaud32RoundFour

namespace OMA.Bugeaud32RoundFour
open Filter Metric
open scoped Topology

/-- Even when the common Mahler linear form vanishes at the center, division by
its fixed power costs only a constant on a sufficiently small surrounding circle. -/
theorem auxiliary_boundary_division {ξ : ℂ} {H : ℂ → ℂ} (hH : AnalyticAt ℂ H ξ)
    (hn : ¬ ∀ᶠ z in 𝓝 ξ, H z = 0) {R : ℝ} (hR : 0 < R) :
    ∃ r ∈ Set.Ioo 0 R, ∃ b > (0 : ℝ), ∀ (v : ℕ) (E : ℂ → ℂ) (M : ℝ),
      DiffContOnCl ℂ E (ball ξ r) →
      (∀ z ∈ sphere ξ r, ‖E z * H z ^ v‖ ≤ M) → ‖E ξ‖ ≤ M / b ^ v := by
  have hn' := eventually_nhdsWithin_iff.mp (hH.eventually_eq_zero_or_eventually_ne_zero.resolve_left hn)
  obtain ⟨ε,hε,he⟩ := Metric.eventually_nhds_iff.mp (hH.eventually_analyticAt.and hn')
  let r := min ε R / 2
  have hr : 0 < r := by dsimp [r]; positivity
  have hrε : r < ε := by dsimp [r]; linarith [min_le_left ε R]
  have hrR : r < R := by dsimp [r]; linarith [min_le_right ε R]
  have hh (z : ℂ) (hz : z ∈ sphere ξ r) : AnalyticAt ℂ H z ∧ H z ≠ 0 := by
    have hd := mem_sphere.mp hz
    have h := he (hd.trans_lt hrε)
    refine ⟨h.1,h.2 ?_⟩
    simpa using (ne_of_gt (hd.trans_gt hr) : dist z ξ ≠ 0)
  obtain ⟨w,hw,hwmin⟩ := (isCompact_sphere ξ r).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr hr.le)
    (show ContinuousOn (fun z => ‖H z‖) (sphere ξ r) from fun z hz =>
      (hh z hz).1.continuousAt.norm.continuousWithinAt)
  refine ⟨r,⟨hr,hrR⟩,‖H w‖,norm_pos_iff.mpr (hh w hw).2,fun v E M hE hbound => ?_⟩
  apply Complex.norm_le_of_forall_mem_frontier_norm_le (Metric.isBounded_ball) hE _ (subset_closure (mem_ball_self hr))
  intro z hz
  rw [frontier_ball ξ hr.ne'] at hz
  apply (le_div_iff₀ (pow_pos (norm_pos_iff.mpr (hh w hw).2) v)).mpr
  have h := hbound z hz
  rw [norm_mul, norm_pow] at h
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hwmin hz) v) (norm_nonneg _)).trans h

end OMA.Bugeaud32RoundFour

namespace OMA.Bugeaud32RoundFour
open Polynomial Module
open scoped Classical BigOperators
variable {K σ U : Type*} [Field K] [Fintype U]

/-- The auxiliary coefficients are polynomials in the series variable, with
matrix-polynomial coefficients in a chosen complement. -/
noncomputable def auxiliaryPolynomial {b : ℕ} (m : U → MvPolynomial σ K)
    (u : U → degreeLT K b) : (MvPolynomial σ K)[X] :=
  ∑ a, (u a).val.map MvPolynomial.C * Polynomial.C (m a)

private theorem coefficient_aux {b : ℕ} (m : U → MvPolynomial σ K)
    (u : U → degreeLT K b) (l : ℕ) :
    (auxiliaryPolynomial m u).coeff l = ∑ a, MvPolynomial.C ((u a).val.coeff l) * m a := by
  simp [auxiliaryPolynomial, finsetSum_coeff, coeff_mul_C, coeff_map]

private theorem aux_pow_degree (F : PowerSeries (MvPolynomial σ K))
    (hF : ∀ l, (PowerSeries.coeff l F).totalDegree ≤ 1) (j l : ℕ) :
    (PowerSeries.coeff l (F^j)).totalDegree ≤ j := by
  induction j generalizing l with
  | zero =>
    by_cases h : l = 0 <;> simp [PowerSeries.coeff_one,h]
  | succ j ih =>
    rw [pow_succ, PowerSeries.coeff_mul]
    apply MvPolynomial.totalDegree_finsetSum_le
    intro x _
    exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (ih _) (hF _))

noncomputable def auxiliarySeries {d b : ℕ} (m : U → MvPolynomial σ K)
    (F : PowerSeries (MvPolynomial σ K)) (u : Fin (d+1) → U → degreeLT K b) :
    PowerSeries (MvPolynomial σ K) :=
  ∑ j, (auxiliaryPolynomial m (u j) : PowerSeries (MvPolynomial σ K)) * F ^ j.val

private theorem auxiliarySeries_degree {d b : ℕ} (m : U → MvPolynomial σ K)
    (hm : ∀ a, (m a).totalDegree ≤ d) (F : PowerSeries (MvPolynomial σ K))
    (hF : ∀ l, (PowerSeries.coeff l F).totalDegree ≤ 1) (u : Fin (d+1) → U → degreeLT K b)
    (l : ℕ) : (PowerSeries.coeff l (auxiliarySeries m F u)).totalDegree ≤ 2*d := by
  rw [auxiliarySeries, map_sum]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro j _
  rw [PowerSeries.coeff_mul]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro x _
  apply (MvPolynomial.totalDegree_mul _ _).trans
  rw [Polynomial.coeff_coe, coefficient_aux]
  have h₁ : (∑ a, MvPolynomial.C (((u j a).val).coeff x.1) * m a).totalDegree ≤ d :=
    MvPolynomial.totalDegree_finsetSum_le fun a _ => (MvPolynomial.totalDegree_mul _ _).trans
      (by simpa using hm a)
  have h₂ := aux_pow_degree F hF j.val x.2
  omega

noncomputable def auxiliaryCoefficient {d b : ℕ} (m : U → MvPolynomial σ K)
    (hm : ∀ a, (m a).totalDegree ≤ d) (F : PowerSeries (MvPolynomial σ K))
    (hF : ∀ l, (PowerSeries.coeff l F).totalDegree ≤ 1) (l : ℕ) :
    (Fin (d+1) → U → degreeLT K b) →ₗ[K] MvPolynomial.restrictTotalDegree σ K (2*d) where
  toFun u := ⟨_, (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr (auxiliarySeries_degree m hm F hF u l)⟩
  map_add' u v := by
    apply Subtype.ext
    simp [auxiliarySeries,PowerSeries.coeff_mul,coefficient_aux,add_mul,
      Finset.sum_add_distrib,Finset.sum_mul]
  map_smul' c u := by
    apply Subtype.ext
    simp [auxiliarySeries,PowerSeries.coeff_mul,coefficient_aux,Finset.sum_mul,
      Algebra.smul_def, Finset.mul_sum, mul_assoc]

variable {V W : Type*} [AddCommGroup V] [Module (RatFunc K) V] [Module K V]
  [IsScalarTower K (RatFunc K) V] [AddCommGroup W] [Module K W] [FiniteDimensional K W]

private theorem shift_term_mem (ψ : W →ₗ[K] V) (p : ℕ) (i : Fin p) (t : W) :
    (RatFunc.X : RatFunc K)^i.val • ψ t ∈
      LinearMap.range (polyCombinations (K := K) (fun s => ψ (Module.finBasis K W s)) p) := by
  let b := Module.finBasis K W
  let u (s : Fin (finrank K W)) : degreeLT K p := b.repr t s • degreeLT.basis K p i
  refine ⟨u,?_⟩
  change ∑ s, algebraMap K[X] (RatFunc K) (u s).val • ψ (b s) = _ 
  conv_rhs => rw [← b.sum_repr t, map_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro s _
  change (algebraMap K[X] (RatFunc K) (b.repr t s • (degreeLT.basis K p i).val)) • _ = _
  rw [degreeLT.basis_val, Algebra.smul_def, map_mul, map_pow, RatFunc.algebraMap_X,
    map_smul]
  change (algebraMap K[X] (RatFunc K) (Polynomial.C _) * _) • _ = _
  rw [RatFunc.algebraMap_C]
  rw [mul_comm, mul_smul, ← RatFunc.algebraMap_eq_C, IsScalarTower.algebraMap_smul]

/-- Over a fixed number field, the actual truncated sum of powers has a nonzero
coefficient array in the kernel of the translated quotient evaluation. -/
theorem truncatedAuxiliary [FiniteDimensional (RatFunc K) V] [Fintype σ] [Nonempty U] {d A : ℕ}
    (hA : 0 < A) (hr : finrank (RatFunc K) V ≤ A * Fintype.card U)
    (m : U → MvPolynomial σ K) (hm : ∀ a, (m a).totalDegree ≤ d)
    (F : PowerSeries (MvPolynomial σ K)) (hF : ∀ l, (PowerSeries.coeff l F).totalDegree ≤ 1)
    (ψ : MvPolynomial.restrictTotalDegree σ K (2*d) →ₗ[K] V) :
    ∀ᶠ b : ℕ in Filter.atTop, let p := ((d+1)*(b+1))/(2*A)
      ∃ u : Fin (d+1) → U → degreeLT K (b+1), u ≠ 0 ∧
        ∑ l : Fin p, (RatFunc.X : RatFunc K)^l.val •
          ψ (auxiliaryCoefficient m hm F hF l.val u) = 0 := by
  let W := MvPolynomial.restrictTotalDegree σ K (2*d)
  let v s := ψ (Module.finBasis K W s)
  filter_upwards [auxiliary_dimension_kernel (U := U) v hA hr d] with b hb
  let p := ((d+1)*(b+1))/(2*A)
  dsimp only at hb ⊢
  let T : (Fin (d+1) → U → degreeLT K (b+1)) →ₗ[K] V :=
    ∑ l : Fin p, ((RatFunc.X : RatFunc K)^l.val) •
      (ψ.comp (auxiliaryCoefficient m hm F hF l.val))
  have hT (u) : T u ∈ LinearMap.range (polyCombinations (K := K) v p) := by
    simp only [T, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply]
    apply Submodule.sum_mem
    exact fun l _ => shift_term_mem ψ p l _
  obtain ⟨u,hu,he⟩ := hb (T.codRestrict _ hT)
  exact ⟨u,hu,by simpa [T, LinearMap.sum_apply] using congrArg Subtype.val he⟩

end OMA.Bugeaud32RoundFour

namespace OMA.Bugeaud32RoundFour
open MvPolynomial Module Polynomial
open scoped Classical BigOperators
variable {K σ I A : Type*} [Field K] [CommRing A] [Algebra (RatFunc K) A]
    [Algebra K A] [IsScalarTower K (RatFunc K) A]

/-- Evaluate constant-coefficient polynomials through the generic quotient. -/
noncomputable def constantEval (f : MvPolynomial σ (RatFunc K) →ₐ[RatFunc K] A) :
    MvPolynomial σ K →ₐ[K] A :=
  (f.restrictScalars K).comp (MvPolynomial.mapAlgHom (Algebra.ofId K (RatFunc K)))

noncomputable def boundedEval (f : MvPolynomial σ (RatFunc K) →ₐ[RatFunc K] A) (d : ℕ) :
    restrictTotalDegree σ K d →ₗ[K] degreeImage f d :=
  (((constantEval f).toLinearMap).comp (restrictTotalDegree σ K d).subtype).codRestrict
    ((degreeImage f d).restrictScalars K) fun p =>
      ⟨MvPolynomial.map (algebraMap K (RatFunc K)) p.val,
        fun _ hm => p.prop (support_map_subset _ _ hm),rfl⟩

/-- Monomials over the constant field supply an independent input complement
of precisely the generic quotient dimension. -/
theorem monomialComplement [Fintype σ] (f : MvPolynomial σ (RatFunc K) →ₐ[RatFunc K] A) (d : ℕ) :
    ∃ m : Fin (finrank (RatFunc K) (degreeImage f d)) → MvPolynomial σ K,
      (∀ i, (m i).totalDegree ≤ d) ∧ LinearIndependent (RatFunc K) (fun i => constantEval f (m i)) := by
  let S := {n : σ →₀ ℕ | n.sum (fun _ t => t) ≤ d}
  let w (n : σ →₀ ℕ) := f (monomial n 1)
  have hs : Submodule.span (RatFunc K) (w '' S) = degreeImage f d := by
    rw [degreeImage, restrictTotalDegree, restrictSupport_eq_span, Submodule.map_span, Set.image_image]
    rfl
  have : Module.Finite (RatFunc K) (Submodule.span (RatFunc K) (w '' S)) := by
    rw [hs]
    exact inferInstanceAs (Module.Finite (RatFunc K) ((restrictTotalDegree σ (RatFunc K) d).map _))
  have hx := Submodule.exists_fun_fin_finrank_span_eq (RatFunc K) (w '' S)
  rw [hs] at hx
  obtain ⟨v,hv,-,hi⟩ := hx
  choose n hn he using hv
  refine ⟨fun i => monomial (n i) 1,fun i => (totalDegree_monomial_le _ _).trans (hn i), ?_⟩
  have hv' : (fun i => constantEval f (monomial (n i) (1 : K))) = v := by
    funext i
    change f (MvPolynomial.map _ (monomial (n i) 1)) = v i
    simpa only [MvPolynomial.map_monomial, map_one] using (he i)
  rwa [hv']

/-- Substituting the rational-function variable for the series variable. -/
noncomputable def seriesPolynomialEval (f : MvPolynomial σ (RatFunc K) →ₐ[RatFunc K] A) :
    (MvPolynomial σ K)[X] →+* A :=
  eval₂RingHom (constantEval f).toRingHom (algebraMap (RatFunc K) A RatFunc.X)

private theorem eval_input {U : Type*} [Fintype U] (f : MvPolynomial σ (RatFunc K) →ₐ[RatFunc K] A)
    (m : U → MvPolynomial σ K) {b : ℕ} (u : U → degreeLT K b) :
    seriesPolynomialEval f (auxiliaryPolynomial m u) =
      ∑ a, algebraMap K[X] (RatFunc K) (u a).val • constantEval f (m a) := by
  let e := seriesPolynomialEval f
  have he : e.comp (Polynomial.mapRingHom (MvPolynomial.C (σ := σ) (R := K))) =
      (algebraMap (RatFunc K) A).comp (algebraMap K[X] (RatFunc K)) := by
    apply Polynomial.ringHom_ext
    · intro a
      simp [e,seriesPolynomialEval,constantEval,IsScalarTower.algebraMap_apply K (RatFunc K) A,
        RatFunc.algebraMap_eq_C]
    · simp [e,seriesPolynomialEval]
  rw [auxiliaryPolynomial,map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [map_mul]
  have hh := DFunLike.congr_fun he (u a).val
  rw [Algebra.smul_def]
  simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom] at hh
  rw [show seriesPolynomialEval f (Polynomial.C (m a)) = constantEval f (m a) from Polynomial.eval₂_C _ _]
  exact congrArg (· * constantEval f (m a)) hh

set_option maxHeartbeats 500000 in
/-- Existence of an auxiliary series for the translated ideal. Some input
coefficient survives in the original quotient, and the truncation vanishes in
the translated quotient at the product-of-degrees order. -/
theorem translatedAuxiliary_independent [Fintype I] [DecidableEq I] [Nontrivial A]
    (f : MvPolynomial (I × I) (RatFunc K) →ₐ[RatFunc K] A)
    (C : Matrix I I (RatFunc K)) (hC : IsUnit C.det)
    (F : PowerSeries (MvPolynomial (I × I) K)) (hF : ∀ n, (PowerSeries.coeff n F).totalDegree ≤ 1)
    (d : ℕ) :
    ∀ᶠ b : ℕ in Filter.atTop,
      let s := Fintype.card (I × I)
      let p := ((d+1)*(b+1))/(2*(2*s+1)^s)
      ∃ (m : Fin (finrank (RatFunc K) (degreeImage f d)) → MvPolynomial (I × I) K)
        (u : Fin (d+1) → Fin (finrank (RatFunc K) (degreeImage f d)) → degreeLT K (b+1)),
        (∀ a, (m a).totalDegree ≤ d) ∧
        (∀ j, seriesPolynomialEval f (auxiliaryPolynomial m (u j)) = 0 → u j = 0) ∧
        (∃ j, seriesPolynomialEval f (auxiliaryPolynomial m (u j)) ≠ 0) ∧
        seriesPolynomialEval (f.comp (leftSub C)) (PowerSeries.trunc p (auxiliarySeries m F u)) = 0 := by
  let R := RatFunc K
  let n := finrank R (degreeImage f d)
  let s := Fintype.card (I × I)
  let B := (2*s+1)^s
  let g := f.comp (leftSub C)
  let V := degreeImage g (2*d)
  let : Module.Finite R V := inferInstanceAs (Module.Finite R ((restrictTotalDegree _ R _).map _))
  let : Module.Finite R (degreeImage f d) := inferInstanceAs (Module.Finite R ((restrictTotalDegree _ R _).map _))
  have hpos : 0 < n := by
    have hm : (1 : A) ∈ degreeImage f d := ⟨1,(mem_restrictTotalDegree _ _ _).mpr (by simp),map_one f⟩
    exact Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨1,hm⟩,fun h => one_ne_zero (congrArg Subtype.val h)⟩
  let : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hpos
  obtain ⟨m,hm,hi⟩ := monomialComplement f d
  have hr : finrank R V ≤ B * Fintype.card (Fin n) := by
    have eqr := congrArg (fun P : Submodule R A => finrank R P) (degreeImage_leftSub f C hC (2*d))
    change finrank R (degreeImage (f.comp (leftSub C)) (2*d)) ≤ _
    rw [eqr, Fintype.card_fin]
    exact degreeImage_doubling f d
  filter_upwards [truncatedAuxiliary (A := B) (by dsimp [B]; positivity) hr m hm F hF
    (boundedEval g (2*d))] with b hb
  obtain ⟨u,hu,hzero⟩ := hb
  have faithful (j : Fin (d+1)) (hj : seriesPolynomialEval f (auxiliaryPolynomial m (u j)) = 0) :
      u j = 0 := by
    funext a
    rw [eval_input] at hj
    have hh := Fintype.linearIndependent_iff.mp hi _ hj a
    apply Subtype.ext
    exact (FaithfulSMul.algebraMap_injective K[X] R) (hh.trans (map_zero _).symm)
  refine ⟨m,u,hm,faithful,?_,?_⟩
  · by_contra! hn
    apply hu
    funext j
    exact faithful j (hn j)
  · have hz := congrArg Subtype.val hzero
    change (PowerSeries.trunc _ _).eval₂ _ _ = 0
    rw [PowerSeries.eval₂_trunc_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Submodule.coe_zero, Algebra.smul_def, map_pow] at hz
    apply Eq.trans _ hz
    apply Finset.sum_congr rfl
    intro i _
    exact mul_comm _ _

end OMA.Bugeaud32RoundFour

namespace OMA.Bugeaud32RoundFour
open scoped Classical BigOperators NumberField

/-- Strip the first surviving power. Coefficients below it vanish as
polynomials when chosen in the independent input complement. -/
theorem first_auxiliary_power {R : Type*} [CommRing R] {d : ℕ} (P : Fin (d+1) → R)
    (F : R) (h : ∃ j, P j ≠ 0) :
    ∃ v : Fin (d+1), P v ≠ 0 ∧ (∀ j < v, P j = 0) ∧
      (∑ j, P j * F ^ (j.val-v.val)) * F ^ v.val = ∑ j, P j * F ^ j.val := by
  let s := Finset.univ.filter fun j => P j ≠ 0
  have hs : s.Nonempty := by
    obtain ⟨j,hj⟩ := h
    exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
  let v := s.min' hs
  have hv : P v ≠ 0 := (Finset.mem_filter.mp (s.min'_mem hs)).2
  have hprev (j : Fin (d+1)) (hj : j < v) : P j = 0 := by
    by_contra hn
    exact hj.not_ge (s.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩))
  refine ⟨v,hv,hprev,?_⟩
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j < v
  · simp [hprev j hj]
  · rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (le_of_not_gt hj : v.val ≤ j.val)]

end OMA.Bugeaud32RoundFour

namespace OMA.Bugeaud32RoundFour
open Polynomial MvPolynomial Bugeaud32RoundThree
open scoped Classical BigOperators
variable {K σ U : Type*} [Field K] [Fintype U]

/-- Write the auxiliary input with polynomials in the orbit variable as
coefficients, in the representation used by the orbit ideal and height bound. -/
noncomputable def sampleInput {b : ℕ} (m : U → MvPolynomial σ K) (u : U → degreeLT K b) :
    MvPolynomial σ K[X] :=
  ∑ a, MvPolynomial.C (u a).val * MvPolynomial.map (Polynomial.C : K →+* K[X]) (m a)

theorem sampleInput_degrees {b d : ℕ} (m : U → MvPolynomial σ K)
    (hm : ∀ a, (m a).totalDegree ≤ d) (u : U → degreeLT K (b+1)) :
    (sampleInput m u).totalDegree ≤ d ∧ ∀ n, ((sampleInput m u).coeff n).natDegree ≤ b := by
  constructor
  · apply totalDegree_finsetSum_le
    intro a _
    apply (totalDegree_mul _ _).trans
    rw [totalDegree_C, zero_add]
    apply (mem_restrictTotalDegree _ _ _).mp
    exact fun s hs => (mem_restrictTotalDegree _ _ _).mpr (hm a) (support_map_subset _ _ hs)
  · intro n
    unfold sampleInput
    simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map]
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro a _
    apply (Polynomial.natDegree_mul_le ..).trans
    rw [Polynomial.natDegree_C, add_zero]
    by_cases hz : (u a).val = 0
    · simp [hz]
    · exact Nat.le_of_lt_succ ((Polynomial.natDegree_lt_iff_degree_lt hz).mpr (mem_degreeLT.mp (u a).prop))

/-- Both orders of polynomial variables give the same element of the quotient. -/
theorem sampleInput_eval {A : Type*} [CommRing A] [Algebra (RatFunc K) A] [Algebra K A]
    [IsScalarTower K (RatFunc K) A] (f : MvPolynomial σ (RatFunc K) →ₐ[RatFunc K] A)
    {b : ℕ} (m : U → MvPolynomial σ K) (u : U → degreeLT K b) :
    f (MvPolynomial.map (algebraMap K[X] (RatFunc K)) (sampleInput m u)) =
      seriesPolynomialEval f (auxiliaryPolynomial m u) := by
  rw [eval_input, sampleInput, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro a _
  simp only [map_mul, MvPolynomial.map_C, MvPolynomial.map_map, RatFunc.algebraMap_comp_C,
    Algebra.smul_def]
  rw [show f (MvPolynomial.C ((algebraMap K[X] (RatFunc K)) (u a).val)) = _ from f.commutes _]
  rfl

end OMA.Bugeaud32RoundFour

namespace OMA.Bugeaud32RoundFour
open Polynomial Filter Height Bugeaud32RoundThree
open scoped BigOperators Classical
variable {K I : Type*} [Field K] [NumberField K] [Fintype I] [DecidableEq I]

/-- The sampled auxiliary value is exponentially bounded below along arbitrarily
late iterates. The slope is uniform in the polynomial coefficients and degrees. -/
theorem auxiliary_orbit_lower (ι : K →+* ℂ) (D : Matrix I I (RatFunc K))
    (α : K) {k : ℕ} (hk : 2 ≤ k) (hx : Function.Injective (fun n : ℕ => α ^ k ^ n)) :
    ∃ B ≥ (0 : ℝ), ∀ {a d b : ℕ} (P : Fin (a+1) → MvPolynomial (I × I) K[X]),
      (P 0).totalDegree ≤ d → (∀ m ∈ (P 0).support, ((P 0).coeff m).natDegree ≤ b) →
      MvPolynomial.map (algebraMap K[X] (RatFunc K)) (P 0) ∉
        orbitIdeal (fun l => α ^ k ^ l) hx (orbitProduct (fun l => α ^ k ^ l) D) →
      ∃ C : ℝ, ∀ F : ℕ → ℂ, (∀ n, F n = 0) → ∃ᶠ n in atTop,
        Real.exp (-(C + B * (d+b : ℝ) * k^n)) ≤
        ‖∑ j, ι (polynomialSamples (fun l => α ^ k ^ l)
          (orbitProduct (fun l => α ^ k ^ l) D) (P j) n) * F n ^ j.val‖ := by
  obtain ⟨B,hB,h⟩ := orbitSample_height D α hk
  refine ⟨B,hB,fun {a d b} P hd hb hp => ?_⟩
  obtain ⟨C,hC⟩ := h (P 0) d b hd hb
  refine ⟨C,fun F hF => ?_⟩
  apply (auxiliary_sample_lower ι _ hx _ P hp F hF).mono
  intro n hn
  apply le_trans _ hn.2
  rw [← Real.exp_log (mulHeight₁_pos _), ← Real.exp_neg, Real.exp_le_exp]
  exact neg_le_neg (hC n)

end OMA.Bugeaud32RoundFour

namespace OMA.Bugeaud32RoundFour
open Filter Bugeaud32RoundThree
open scoped Topology Classical
variable {I : Type*} [Fintype I] [DecidableEq I]
noncomputable abbrev Qbar := algebraicClosure ℚ ℂ

/-- Work over all algebraic constants for the orbit ideal, but put the
normalizing matrices, the starting point and prescribed value row in one number
field. This allows that number field to be chosen after specializing the branch. -/
theorem normalization_with_germs {x : ℕ → Qbar} (hx : Function.Injective x)
    {k : ℕ} (hk : 0 < k) (hs : ∀ n, x (n+1) = x n ^ k)
    (D : Matrix I I (RatFunc Qbar)) (hu : IsUnit D) (τ : I → Qbar)
    (h : ∀ n i l, (D i l).denom.eval (x n) ≠ 0 ∧ (D⁻¹ i l).denom.eval (x n) ≠ 0) :
    ∀ᶠ n in atTop, ∃ (L : IntermediateField ℚ ℂ) (_ : FiniteDimensional ℚ L)
      (U C : Matrix I I L) (v : ℂ → Matrix I I ℂ),
      (x 0 : ℂ) ∈ L ∧ (∀ i, (τ i : ℂ) ∈ L) ∧ IsUnit U ∧ IsUnit C ∧
      L.val.mapMatrix U = v (x n) ∧
      (∀ i l, AnalyticAt ℂ (fun t => v t i l) (x n : ℂ)) ∧
      (∀ i j, ∃ q : Polynomial (RatFunc Qbar), q.Monic ∧
        q.eval₂ ((rationalGerm (x n : ℂ)).comp extendRat) (Germ.ofFun fun z => v z i j) = 0) ∧
      (∀ p ∈ orbitIdeal x hx (orbitProduct x D), ∀ m : ℕ,
        MvPolynomial.eval₂Hom ((rationalGerm (x n : ℂ)).comp extendRat)
          (fun ij : I × I => Germ.ofFun (fun t => v t ij.1 ij.2)) ((transport k hk D)^[m] p) = 0) ∧
      ∀ m, L.val.mapMatrix C * v (x n) * diskProduct k D (x n) m =
        (algebraMap Qbar ℂ).mapMatrix (orbitProduct x D (n+m)) := by
  obtain ⟨Φ,hΦ,he⟩ := regularOrbitRelations hx hk hs D hu h
  filter_upwards [arithmeticMatrix_germs Φ hΦ x hx] with n hn
  obtain ⟨v,hd,hv,hrel⟩ := hn
  let A := orbitProduct x D n
  let α := (x 0 : ℂ)
  let a (p : Option I ⊕ ((I × I) ⊕ (I × I))) : ℂ := p.elim
    (fun i => i.elim α (fun l => (τ l : ℂ))) (fun t => t.elim
      (fun ij => v (x n) ij.1 ij.2) (fun ij => (A ij.1 ij.2 : ℂ)))
  let L := IntermediateField.adjoin ℚ (Set.range a)
  have hL (p) : a p ∈ L := IntermediateField.subset_adjoin _ _ (Set.mem_range_self p)
  have ha (p) : IsIntegral ℚ (a p) := by
    rcases p with (_|j) | (j|j)
    · exact (x 0).prop
    · exact (τ j).prop
    · let : Algebra.IsAlgebraic ℚ Qbar := algebraicClosure.isAlgebraic ℚ ℂ
      let : Algebra.IsIntegral ℚ Qbar := ⟨fun y => (Algebra.IsAlgebraic.isAlgebraic y).isIntegral⟩
      exact isIntegral_trans (A := Qbar) _ (hv j.1 j.2).2.1.isIntegral
    · exact (A j.1 j.2).prop
  let fin : FiniteDimensional ℚ L := IntermediateField.finiteDimensional_adjoin
    (by rintro _ ⟨p,rfl⟩; exact ha p)
  let U : Matrix I I L := Matrix.of fun i l => ⟨_,hL (.inr (.inl (i,l)))⟩
  let A₀ : Matrix I I L := Matrix.of fun i l => ⟨_,hL (.inr (.inr (i,l)))⟩
  have hU : IsUnit U.det := by
    apply isUnit_iff_ne_zero.mpr
    intro hz
    exact hd ((L.val.map_det U).symm.trans ((congrArg L.val hz).trans (map_zero _)))
  have hA : IsUnit A₀ := by
    apply A₀.isUnit_iff_isUnit_det.mpr
    apply isUnit_iff_ne_zero.mpr
    intro hz
    have hm : L.val.mapMatrix A₀ = (algebraMap Qbar ℂ).mapMatrix A := rfl
    have hh := congrArg L.val hz
    rw [L.val.map_det,hm, ← RingHom.map_det, map_zero, map_eq_zero] at hh
    exact orbitProduct_det x D hu h n hh
  refine ⟨L,fin,U,A₀*U⁻¹,v,hL (.inl none),fun i => hL (.inl (some i)),
    U.isUnit_iff_isUnit_det.mpr hU,hA.mul (Matrix.isUnit_nonsing_inv_iff.mpr
      (U.isUnit_iff_isUnit_det.mpr hU)),rfl,fun i l => (hv i l).1,fun i l => (hv i l).2.2,
    fun p hp m => hrel _ (he p hp m),fun m => ?_⟩
  change L.val.mapMatrix (A₀ * U⁻¹) * L.val.mapMatrix U * _ = _
  rw [← map_mul, Matrix.nonsing_inv_mul_cancel_right _ _ hU]
  exact diskProduct_shift hs D n m

end OMA.Bugeaud32RoundFour

namespace OMA.Bugeaud32RoundFour
open Polynomial Filter Metric
open scoped Classical Topology
variable {K : Type} [Field K] [Algebra K ℂ]

/-- A rational coefficient is holomorphic in a sufficiently small punctured
disk, and a fixed power of the radius bounds its growth there. -/
theorem rational_disk_growth (a : RatFunc K) :
    ∃ M : ℕ, ∃ C > (0 : ℝ), ∀ᶠ z : ℂ in 𝓝[≠] 0,
      AnalyticAt ℂ (fun w => a.eval (algebraMap K ℂ) w) z ∧
        ‖a.eval (algebraMap K ℂ) z‖ ≤ C / ‖z‖ ^ M := by
  let N := a.num.map (algebraMap K ℂ)
  let D := a.denom.map (algebraMap K ℂ)
  have hD : D ≠ 0 := by simpa [D] using (Polynomial.map_injective _ (algebraMap K ℂ).injective).ne a.denom_ne_zero
  obtain ⟨q,hq,hnd⟩ := D.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hD 0
  have hq' : q.eval 0 ≠ 0 := fun h => hnd (Polynomial.dvd_iff_isRoot.mpr h)
  let M := D.rootMultiplicity 0
  have he (z : ℂ) : D.eval z = z^M * q.eval z := by
    conv_lhs => rw [hq]
    simp [M]
  have hv (z : ℂ) : a.eval (algebraMap K ℂ) z = N.eval z / D.eval z := by
    simp [RatFunc.eval, N,D,eval_map]
  have hcont : ContinuousAt (fun z => N.eval z / q.eval z) 0 :=
    N.continuous.continuousAt.div q.continuous.continuousAt hq'
  let C := ‖N.eval 0 / q.eval 0‖ + 1
  refine ⟨M,C,by dsimp [C]; positivity,?_⟩
  have hbound := hcont.norm.eventually_lt_const (show ‖N.eval 0 / q.eval 0‖ < C by dsimp [C]; linarith)
  filter_upwards [hbound.filter_mono nhdsWithin_le_nhds,
    (q.continuous.continuousAt.eventually_ne hq').filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with z hz hqn hzn
  have hzz : z ≠ 0 := hzn
  refine ⟨?_,?_⟩
  · simp_rw [hv]
    exact (N.differentiable.analyticAt _).div (D.differentiable.analyticAt _) (by rw [he]; exact mul_ne_zero (pow_ne_zero _ hzz) hqn)
  · rw [hv,he, ← div_div, norm_div, norm_div, norm_pow]
    rw [div_right_comm]
    exact div_le_div_of_nonneg_right (by simpa [norm_div] using hz.le) (by positivity)

end OMA.Bugeaud32RoundFour

namespace OMA.Bugeaud32RoundFour
open Filter Metric
open scoped Classical Topology BigOperators
variable {K : Type} [Field K] [Algebra K ℂ] {I : Type*} [Fintype I] [DecidableEq I]

/-- All transition products are holomorphic throughout a single punctured disk.
Their entries cost at most a fixed multiple of the orbit exponent in the power
of the reciprocal radius. -/
theorem diskProduct_growth (D : Matrix I I (RatFunc K)) {k : ℕ} (hk : 2 ≤ k) :
    ∃ H : ℕ, ∃ ρ ∈ Set.Ioc (0 : ℝ) 1, ∀ z : ℂ, z ≠ 0 → ‖z‖ < ρ → ∀ n i j,
      AnalyticAt ℂ (fun w => diskProduct k D w n i j) z ∧
      ‖diskProduct k D z n i j‖ ≤ (‖z‖⁻¹)^(H*k^n) := by
  choose M C hC hlocal using fun p : I × I => rational_disk_growth (D p.1 p.2)
  let h := Finset.univ.sup M
  have hM (p : I × I) : M p ≤ h := Finset.le_sup (Finset.mem_univ p)
  have ht : Tendsto (fun z : ℂ => ‖z‖⁻¹) (𝓝[≠] 0) atTop := by
    simpa using (tendsto_norm_inv_nhdsNE_zero_atTop (α := ℂ))
  have hgood : ∀ᶠ z : ℂ in 𝓝[≠] 0, ∀ p : I × I,
      AnalyticAt ℂ (fun w => (D p.1 p.2).eval (algebraMap K ℂ) w) z ∧
      ‖(D p.1 p.2).eval (algebraMap K ℂ) z‖ ≤ (‖z‖⁻¹)^(h+1) := by
    apply eventually_all.mpr
    intro p
    filter_upwards [hlocal p, ht.eventually_ge_atTop (C p),ht.eventually_ge_atTop 1] with z hz hc ho
    refine ⟨hz.1,hz.2.trans ?_⟩
    rw [div_eq_mul_inv, ← inv_pow, pow_succ, mul_comm]
    exact mul_le_mul (pow_le_pow_right₀ ho (hM p)) hc (hC p).le (by positivity)
  obtain ⟨ε,hε,he⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
    (hgood.and (ht.eventually_ge_atTop (Fintype.card I))))
  let ρ := min ε 1
  have hr : 0 < ρ := by dsimp [ρ]; positivity
  have hr1 : ρ ≤ 1 := min_le_right _ _
  refine ⟨h+2,ρ,⟨hr,hr1⟩,fun z hz hρ => ?_⟩
  have hsmall : ‖z‖ < 1 := hρ.trans_le hr1
  have hrz : 1 ≤ ‖z‖⁻¹ := (one_le_inv₀ (norm_pos_iff.mpr hz)).mpr hsmall.le
  have good (w : ℂ) (hn : w ≠ 0) (ha : ‖w‖ < ρ) :=
    he (y := w) (by simpa using ha.trans_le (min_le_left ε 1)) hn
  have hcard := (good z hz hρ).2
  intro n
  induction n with
  | zero =>
    intro i j
    constructor
    · exact analyticAt_const
    · simp only [diskProduct, Matrix.one_apply, apply_ite norm, norm_one, norm_zero]
      split <;> first | exact one_le_pow₀ hrz | positivity
  | succ n ih =>
    have hpos : 0 < k^n := pow_pos (by omega) _
    have htρ : ‖z^(k^n)‖ < ρ := by
      rw [norm_pow]
      exact (pow_le_of_le_one (norm_nonneg _) hsmall.le hpos.ne').trans_lt hρ
    have hg := (good _ (pow_ne_zero _ hz) htρ).1
    intro i j
    constructor
    · apply Finset.analyticAt_fun_sum
      intro l _
      exact (ih i l).1.mul ((hg (l,j)).1.comp (f := fun w => w^(k^n)) (analyticAt_id.pow _))
    · change ‖∑ l, diskProduct k D z n i l * (D l j).eval _ (z ^ k ^ n)‖ ≤ _
      apply (norm_sum_le _ _).trans
      let r := ‖z‖⁻¹
      have hentry (l : I) : ‖diskProduct k D z n i l * (D l j).eval (algebraMap K ℂ) (z ^ k ^ n)‖
          ≤ r^((h+2)*k^n+(h+1)*k^n) := by
        rw [norm_mul,pow_add]
        apply mul_le_mul (ih i l).2 _ (norm_nonneg _) (by positivity)
        simpa [r,norm_pow, ← inv_pow, ← pow_mul,Nat.mul_comm] using (hg (l,j)).2
      apply (Finset.sum_le_sum (fun l _ => hentry l)).trans
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      have hc : (Fintype.card I : ℝ) ≤ r^(k^n) := hcard.trans (le_self_pow₀ hrz hpos.ne')
      apply (mul_le_mul_of_nonneg_right hc (by positivity)).trans
      rw [← pow_add]
      apply pow_le_pow_right₀ hrz
      rw [pow_succ]
      calc
        _ = (h+2)*k^n*2 := by ring
        _ ≤ (h+2)*k^n*k := Nat.mul_le_mul_left _ hk
        _ = _ := by ring

end OMA.Bugeaud32RoundFour

namespace OMA.Bugeaud32RoundFour
open Filter Metric
open scoped Classical BigOperators Topology

/-- A scalar tail, after truncating at order p, has a uniform order-p bound
throughout every smaller disk of absolute convergence. -/
theorem scalar_tail_bound (a : ℕ → ℂ) {r : ℝ} (hr : 0 < r)
    (ha : Summable (fun j => ‖a j‖ * r ^ j)) (p : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ w : ℂ, ‖w‖ ≤ r →
      ‖(∑' j, a j * w ^ j) - ∑ j ∈ Finset.range p, a j * w ^ j‖ ≤ C * ‖w‖ ^ p := by
  let b (j : ℕ) := ‖a (j+p)‖ * r^j
  have hb : Summable b := by
    have hs := (summable_nat_add_iff p).mpr ha
    apply (hs.mul_right (r^p)⁻¹).congr
    intro j
    dsimp [b]
    rw [pow_add]
    field_simp
  refine ⟨∑' j, b j,tsum_nonneg (fun j => by dsimp [b]; positivity),fun w hw => ?_⟩
  have hs : Summable (fun j => a j * w^j) :=
    Summable.of_norm_bounded ha fun j => by
      simp only [norm_mul,norm_pow]
      gcongr
  have h (j : ℕ) : ‖a (j+p) * w^(j+p)‖ ≤ b j * ‖w‖^p := by
    simp only [b,norm_mul,norm_pow,pow_add,← mul_assoc]
    gcongr
  have hb' := hb.mul_right (‖w‖^p)
  have hn := Summable.of_nonneg_of_le (fun j => norm_nonneg _) h hb'
  rw [← hs.sum_add_tsum_nat_add p, add_sub_cancel_left]
  exact (norm_tsum_le_tsum_norm hn).trans ((hn.tsum_le_tsum h hb').trans_eq (tsum_mul_right ..))

/-- Evaluating the truncated remainder on the boundary costs the total matrix
degree times the logarithmic growth of the normalized matrix. -/
theorem auxiliary_tail_majorant {S J : Type*} [Fintype S] [Fintype J] {G q B : ℝ}
    (hG : 1 ≤ G) (hq : 0 ≤ q) (hB : 0 ≤ B) {N d p : ℕ} (e : S → J → ℕ)
    (hd : ∀ s, ∑ j, e s j ≤ d) (c : S → ℂ) (y : J → ℂ)
    (hc : ∀ s, ‖c s‖ ≤ B * (q^N)^p) (hy : ∀ j, ‖y j‖ ≤ G^N) :
    ‖∑ s, c s * ∏ j, y j ^ e s j‖ ≤ Fintype.card S * B * (q^p * G^d)^N := by
  apply (norm_sum_le _ _).trans
  have h₁ (s : S) : ‖∏ j, y j ^ e s j‖ ≤ (G^N)^d := by
    rw [norm_prod]
    calc
      _ ≤ ∏ j, (G^N)^(e s j) := Finset.prod_le_prod (fun _ _ => norm_nonneg _)
        (fun j _ => by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hy j) _)
      _ = (G^N)^(∑ j, e s j) := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ _ := pow_le_pow_right₀ (one_le_pow₀ hG) (hd s)
  calc
    _ ≤ ∑ _ : S, (B*(q^N)^p)*(G^N)^d := Finset.sum_le_sum fun s _ => by
      rw [norm_mul]; exact mul_le_mul (hc s) (h₁ s) (norm_nonneg _) (by positivity)
    _ = _ := by simp [mul_pow,← pow_mul,Nat.mul_comm,mul_assoc]

end OMA.Bugeaud32RoundFour

namespace OMA.Bugeaud32RoundFour
open Bugeaud32RoundOne Bugeaud32RoundTwo Polynomial Filter Metric
open scoped Classical Topology BigOperators

/-- On one late punctured disk the exact denominator-cleared hypotheses imply
the same Mahler linear form after every forward transport. -/
theorem diskProduct_series {I : Type*} [Fintype I] [DecidableEq I] (a : I → ℕ → ℕ)
    (D : Matrix I I (RatFunc ℚ)) {k : ℕ} (hk : 0 < k)
    (heq : ∀ i (z : ℂ), ‖z‖ < 1 → aeval z (rowDen (D i)) * series (a i) z =
      ∑ j, aeval z (rowNum (D i) j) * series (a j) (z^k)) :
    ∃ r ∈ Set.Ioc (0 : ℝ) 1, ∀ z : ℂ, z ≠ 0 → ‖z‖ < r → ∀ n,
      (diskProduct k D z n).mulVec (fun i => series (a i) (z^k^n)) =
        fun i => series (a i) z := by
  have hev : ∀ᶠ w : ℂ in 𝓝[≠] 0, ∀ i j, aeval w (D i j).denom ≠ 0 := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    have hn := (Polynomial.map_injective _ (algebraMap ℚ ℂ).injective).ne (D i j).denom_ne_zero
    have hnn : ((D i j).denom.map (algebraMap ℚ ℂ)) ≠ 0 := by simpa using hn
    have ht := (eventually_cofinite_not_isRoot hnn).filter_mono (nhdsNE_le_cofinite (0 : ℂ))
    exact ht.mono fun w hw => by simpa [Polynomial.IsRoot,eval_map,aeval_def] using hw
  obtain ⟨ε,hε,h⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev)
  let r := min ε 1
  have hr : 0 < r := by dsimp [r]; positivity
  have hr1 : r ≤ 1 := min_le_right _ _
  refine ⟨r,⟨hr,hr1⟩,fun z hz hρ => ?_⟩
  have step (w : ℂ) (hw : w ≠ 0) (hwr : ‖w‖ < r) :
      (D.map (fun q => q.eval (algebraMap ℚ ℂ) w)).mulVec (fun i => series (a i) (w^k)) =
        fun i => series (a i) w := by
    have hn := h (y := w) (by simpa using hwr.trans_le (min_le_left ε 1)) hw
    funext i
    have hden : aeval w (rowDen (D i)) ≠ 0 := by
      simpa [rowDen] using Finset.prod_ne_zero_iff.mpr (fun j (_ : j ∈ (Finset.univ : Finset I)) => hn i j)
    apply mul_left_cancel₀ hden
    rw [heq i w (hwr.trans_le hr1),Matrix.mulVec,dotProduct,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← mul_assoc]
    congr 1
    rw [rowDen, ← Finset.mul_prod_erase Finset.univ (fun l => (D i l).denom) (Finset.mem_univ j)]
    simp only [rowNum,map_mul,map_prod,Matrix.map_apply,RatFunc.eval, ← aeval_def]
    field_simp [hn i j]
  intro n
  induction n with
  | zero => simp [diskProduct]
  | succ n ih =>
    rw [diskProduct, ← Matrix.mulVec_mulVec,pow_succ k, pow_mul, step _ (pow_ne_zero _ hz)
      ((norm_pow z _).trans_le (pow_le_of_le_one (norm_nonneg z) (hρ.trans_le hr1).le
        (pow_pos hk n).ne') |>.trans_lt hρ),ih]

end OMA.Bugeaud32RoundFour

namespace OMA.Bugeaud32RoundFour
open Filter
open scoped Topology

/-- Choose the matrix degree first. For all sufficiently large series degrees,
the product-order exponent beats any fixed linear cost in the two degrees. -/
theorem auxiliary_degree_choice {A : ℕ} (hA : 0 < A) {c B : ℝ} (hc : 0 < c) (hB : 0 ≤ B) :
    ∃ d : ℕ, ∀ᶠ b : ℕ in atTop,
      B * ((d : ℝ)+b) < c * (((((d+1)*(b+1))/(2*A) : ℕ)) : ℝ) := by
  obtain ⟨d,hd⟩ := exists_nat_gt (4*(A : ℝ)*(B+c)/c)
  refine ⟨d,?_⟩
  filter_upwards [eventually_ge_atTop d] with b hb
  let p := ((d+1)*(b+1))/(2*A)
  have hu := Nat.lt_mul_div_succ ((d+1)*(b+1)) (by omega : 0 < 2*A)
  change (d+1)*(b+1) < (2*A)*(p+1) at hu
  have hur : ((d : ℝ)+1)*(b+1) < (2*(A : ℝ))*(p+1) := by exact_mod_cast hu
  have h₁ := (div_lt_iff₀ hc).mp hd
  have h₂ : (d : ℝ) ≤ b := by exact_mod_cast hb
  have h₃ : 0 < (A : ℝ) := by exact_mod_cast hA
  change B*((d : ℝ)+b) < c*p
  apply (lt_of_mul_lt_mul_left (a := 2*(A : ℝ)) _ (by positivity))
  nlinarith [mul_pos hc (sub_pos.mpr hur),
    mul_pos (sub_pos.mpr h₁) (show 0 < (b : ℝ)+1 by positivity),
    mul_nonneg (mul_nonneg h₃.le hB) (sub_nonneg.mpr h₂),
    mul_nonneg (mul_nonneg h₃.le hc.le) (show 0 ≤ (b : ℝ) by positivity)]

/-- Arbitrary polynomial-dependent constants disappear when two strict
exponential slopes are compared along infinitely many late samples. -/
theorem incompatible_orbit_bounds {k : ℕ} (hk : 1 < k)
    {C D u v : ℝ} (h : u < v) (X : ℕ → ℝ)
    (hl : ∃ᶠ n in atTop, Real.exp (-(C+u*(k : ℝ)^n)) ≤ X n)
    (hu : ∀ᶠ n in atTop, X n ≤ Real.exp (D-v*(k : ℝ)^n)) : False := by
  have hp := (tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast hk : 1 < (k : ℝ))).eventually_gt_atTop
    ((C+D)/(v-u))
  obtain ⟨n,h₁,h₂,h₃⟩ := (hl.and_eventually (hu.and hp)).exists
  have h₄ := Real.exp_le_exp.mp (h₁.trans h₂)
  have h₅ := (div_lt_iff₀ (sub_pos.mpr h)).mp h₃
  linarith

end OMA.Bugeaud32RoundFour

namespace OMA.Bugeaud32RoundFour
open Polynomial Filter Bugeaud32RoundThree
open scoped Classical Topology

/-- Off the finite exceptional set of a squarefree polynomial, a single
neighborhood supports all its holomorphic branches, pairwise distinct and
exhausting every root at every point of that neighborhood. -/
theorem ordinary_algebraic_branches (P : ℂ[X][X]) (hd : 0 < P.natDegree)
    (hr : P.resultant P.derivative ≠ 0) :
    ∀ᶠ z : ℂ in cofinite, ∃ φ : Fin P.natDegree → ℂ → ℂ,
      ∀ᶠ t in 𝓝 z, (∀ i, AnalyticAt ℂ (φ i) t) ∧ Function.Injective (fun i => φ i t) ∧
        ∀ w, biEval P (t,w) = 0 ↔ ∃ i, φ i t = w := by
  have hl := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hd)
  obtain ⟨a,b,_,_,hbez⟩ := exists_mul_add_mul_eq_C_resultant P P.derivative le_rfl le_rfl (Or.inl hd.ne')
  filter_upwards [eventually_cofinite_not_isRoot hl,eventually_cofinite_not_isRoot hr] with z hz hres
  let Q (t : ℂ) := P.map (evalRingHom t)
  have hdeg (t : ℂ) (ht : P.leadingCoeff.eval t ≠ 0) : (Q t).natDegree = P.natDegree :=
    natDegree_eq_of_degree_eq (degree_map_eq_of_leadingCoeff_ne_zero _ ht)
  have hsep : (Q z).Separable := by
    have he := congrArg (Polynomial.map (evalRingHom z)) hbez
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, ← derivative_map] at he
    let c := (P.resultant P.derivative).eval z
    have hc : c ≠ 0 := hres
    refine ⟨C c⁻¹ * a.map (evalRingHom z), C c⁻¹ * b.map (evalRingHom z), ?_⟩
    calc
      _ = C c⁻¹ * ((Q z) * a.map (evalRingHom z) + (Q z).derivative * b.map (evalRingHom z)) := by ring
      _ = 1 := by
        rw [he]
        change C c⁻¹ * C c = 1
        rw [← C_mul,inv_mul_cancel₀ hc,C_1]
  have hn : Q z ≠ 0 := ne_zero_of_natDegree_gt ((hdeg z hz).symm ▸ hd)
  let S := (Q z).roots.toFinset
  have hcard : S.card = P.natDegree := by
    rw [show S = (Q z).roots.toFinset from rfl, Multiset.toFinset_card_of_nodup (nodup_roots hsep),
      splits_iff_card_roots.mp (IsAlgClosed.splits _), hdeg z hz]
  let e := (S.equivFinOfCardEq hcard).symm
  have hroot (i : Fin P.natDegree) : (Q z).eval (e i).val = 0 :=
    (mem_roots hn).mp (Multiset.mem_toFinset.mp (e i).prop)
  have hder (i : Fin P.natDegree) : (Q z).derivative.eval (e i).val ≠ 0 :=
    hsep.eval₂_derivative_ne_zero (RingHom.id _) (hroot i)
  choose φ hφ hval hrel using fun i => branch_of_simpleRoot P z (e i).val (hroot i) (hder i)
  have hinj : Function.Injective (fun i => φ i z) := by
    simp only [hval]
    exact fun i j hij => e.injective (Subtype.ext hij)
  have hdiff : ∀ᶠ t in 𝓝 z, ∀ i j, i ≠ j → φ i t ≠ φ j t := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases hij : i = j
    · simp [hij]
    · have hne : φ i z - φ j z ≠ 0 := sub_ne_zero.mpr (hinj.ne hij)
      filter_upwards [((hφ i).continuousAt.sub (hφ j).continuousAt).eventually_ne hne] with t ht using fun _ => sub_ne_zero.mp ht
  refine ⟨φ,?_⟩
  filter_upwards [eventually_all.mpr hrel,hdiff,eventually_all.mpr (fun i => (hφ i).eventually_analyticAt),
    P.leadingCoeff.continuous.continuousAt.eventually_ne (show P.leadingCoeff.eval z ≠ 0 from hz)] with t ht hi ha hl'
  have hnt : Q t ≠ 0 := ne_zero_of_natDegree_gt ((hdeg t hl').symm ▸ hd)
  have hit : Function.Injective (fun i => φ i t) := fun i j he => by_contra fun h => hi i j h he
  refine ⟨ha,hit,fun w => ⟨fun hw => ?_,fun ⟨i,hi⟩ => hi ▸ ht i⟩⟩
  let V := Finset.univ.image (fun i => φ i t)
  have hsub : V ⊆ (Q t).roots.toFinset := by
    rintro _ h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact Multiset.mem_toFinset.mpr ((mem_roots hnt).mpr (ht i))
  have heq : V = (Q t).roots.toFinset := Finset.eq_of_subset_of_card_le hsub (by
    rw [show V = _ from rfl,Finset.card_image_of_injective _ hit,Finset.card_univ,Fintype.card_fin]
    exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans_eq (hdeg t hl')))
  have hmem : w ∈ V := heq ▸ Multiset.mem_toFinset.mpr ((mem_roots hnt).mpr hw)
  simpa [V] using hmem

end OMA.Bugeaud32RoundFour

namespace OMA.Bugeaud32RoundFour
open Polynomial Filter Metric
open scoped Classical BigOperators Topology

/-- The inverse images of a nonzero candidate branch point cannot all lie
in a fixed finite exceptional set. -/
theorem power_fibre_escapes (S : Finset ℂ) {c : ℂ} (hc : c ≠ 0) {n : ℕ} (h : S.card < n) :
    ∃ w ∉ S, w ^ n = c := by
  have hn : 0 < n := (Nat.zero_le _).trans_lt h
  let T := (nthRoots n c).toFinset
  have hζ := Complex.isPrimitiveRoot_exp n hn.ne'
  have hT : T.card = n := by
    rw [show T = _ from rfl,Multiset.toFinset_card_of_nodup (hζ.nthRoots_nodup hc),
      hζ.card_nthRoots,if_pos (IsAlgClosed.exists_pow_nat_eq c hn)]
  obtain ⟨w,hw,hnS⟩ := Finset.not_subset.mp (show ¬ T ⊆ S from fun hs => h.not_ge (hT ▸ Finset.card_le_card hs))
  exact ⟨w,hnS,(mem_nthRoots hn).mp (Multiset.mem_toFinset.mp hw)⟩

/-- An entire branch with polynomial growth at infinity is a polynomial.
Cauchy's estimates annihilate all Taylor coefficients above the growth degree. -/
theorem entire_polynomial_of_growth (g : ℂ → ℂ) (hg : Differentiable ℂ g)
    (d : ℕ) {C R₀ : ℝ} (_hC : 0 ≤ C) (h : ∀ z : ℂ, R₀ ≤ ‖z‖ → ‖g z‖ ≤ C * ‖z‖^d) :
    ∃ P : ℂ[X], ∀ z, P.eval z = g z := by
  have hz (n : ℕ) (hn : d < n) : iteratedDeriv n g 0 = 0 := by
    by_contra hh
    let a := ‖iteratedDeriv n g 0‖
    have ha : 0 < a := norm_pos_iff.mpr hh
    let R := max (max R₀ 1) ((n.factorial : ℝ)*C/a) + 1
    have hr1 : 1 ≤ R := by dsimp [R]; linarith [le_max_right R₀ 1,le_max_left (max R₀ 1) ((n.factorial : ℝ)*C/a)]
    have hr₀ : R₀ ≤ R := by dsimp [R]; linarith [le_max_left R₀ 1,le_max_left (max R₀ 1) ((n.factorial : ℝ)*C/a)]
    have hr : 0 < R := zero_lt_one.trans_le hr1
    have hhR : (n.factorial : ℝ)*C/a < R := by dsimp [R]; linarith [le_max_right (max R₀ 1) ((n.factorial : ℝ)*C/a)]
    have hb : a ≤ n.factorial * (C*R^d) / R^n :=
      Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hg.diffContOnCl (fun z hz => by
        have he : ‖z‖ = R := by simpa using mem_sphere_iff_norm.mp hz
        simpa [he] using h z (he ▸ hr₀))
    have hbad := (le_div_iff₀ (pow_pos hr _)).mp hb
    have hpow : R^(d+1) ≤ R^n := pow_le_pow_right₀ hr1 hn
    have hmul := mul_le_mul_of_nonneg_left hpow ha.le
    rw [pow_succ] at hmul
    have hstrict := mul_lt_mul_of_pos_right ((div_lt_iff₀ ha).mp hhR) (pow_pos hr d)
    nlinarith
  let a (n : ℕ) := (n.factorial : ℂ)⁻¹ * iteratedDeriv n g 0
  refine ⟨∑ i ∈ Finset.range (d+1), Polynomial.C (a i) * X^i, fun z => ?_⟩
  rw [← Complex.taylorSeries_eq_of_entire hg 0 z, tsum_eq_sum (s := Finset.range (d+1))]
  · simp [Polynomial.eval_finsetSum,a,mul_comm,mul_left_comm]
  · intro n hn
    simp [hz n (by simpa using hn : d < n)]

end OMA.Bugeaud32RoundFour

namespace OMA.Bugeaud32RoundFour
open Polynomial Filter Bugeaud32RoundThree
open scoped BigOperators Classical

/-- Multiplication by the leading coefficient gives a uniform bound for every
root, including near points where the specialized polynomial loses degree. -/
theorem root_numerator_bound (P : ℂ[X][X]) (z w : ℂ) (hw : biEval P (z,w) = 0) :
    ‖P.leadingCoeff.eval z * w‖ ≤
      2 * ∑ i ∈ Finset.range (P.natDegree+1), ‖(P.coeff i).eval z‖ := by
  by_cases h : P.leadingCoeff.eval z = 0
  · rw [h,zero_mul,norm_zero]; positivity
  let q := P.map (evalRingHom z)
  have he : q.leadingCoeff = P.leadingCoeff.eval z := leadingCoeff_map_of_leadingCoeff_ne_zero _ h
  have hd : q.natDegree = P.natDegree := natDegree_eq_of_degree_eq (degree_map_eq_of_leadingCoeff_ne_zero _ h)
  have hq : q ≠ 0 := leadingCoeff_ne_zero.mp (he.trans_ne h)
  let B := ∑ i ∈ Finset.range (P.natDegree+1), ‖(P.coeff i).eval z‖₊
  have hc (i : ℕ) (hi : i < P.natDegree+1) : ‖q.coeff i‖₊ ≤ B := by
    change ‖(P.map _).coeff i‖₊ ≤ _
    rw [coeff_map]
    exact Finset.single_le_sum (f := fun i => ‖(P.coeff i).eval z‖₊) (fun _ _ => zero_le) (Finset.mem_range.mpr hi)
  have hs : (Finset.range q.natDegree).sup (fun i => ‖q.coeff i‖₊) ≤ B :=
    Finset.sup_le fun i hi => hc i (by have := Finset.mem_range.mp hi; omega)
  have hl : ‖q.leadingCoeff‖₊ ≤ B := by simpa only [coeff_natDegree] using hc q.natDegree (by omega)
  have hn : 0 < ‖q.leadingCoeff‖₊ := nnnorm_pos.mpr (leadingCoeff_ne_zero.mpr hq)
  have hh := (Polynomial.IsRoot.norm_lt_cauchyBound hq hw).le
  change ‖w‖₊ ≤ _ / ‖q.leadingCoeff‖₊ + 1 at hh
  have h₁ := mul_le_mul_of_nonneg_right hh hn.le
  rw [add_mul,div_mul_cancel₀ _ hn.ne',one_mul] at h₁
  have h₂ : ‖q.leadingCoeff‖₊ * ‖w‖₊ ≤ 2*B := by rw [mul_comm,two_mul]; exact h₁.trans (add_le_add hs hl)
  rw [norm_mul,← he]
  dsimp only [B] at h₂
  simpa using (NNReal.coe_le_coe.mpr h₂)

/-- A polynomial numerator bound simultaneously controls a whole finite tuple
of coefficient polynomials at infinity. -/
private theorem eval_growth (p : ℂ[X]) (z : ℂ) (hz : 1 ≤ ‖z‖) :
    ‖p.eval z‖ ≤ (∑ i ∈ p.support, ‖p.coeff i‖) * ‖z‖^p.natDegree := by
  rw [eval_eq_sum,Polynomial.sum_def]
  apply (norm_sum_le _ _).trans
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  rw [norm_mul,norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz (le_natDegree_of_mem_supp _ hi)) (norm_nonneg _)

end OMA.Bugeaud32RoundFour

namespace OMA.Bugeaud32RoundFour
open Polynomial Filter Metric Bugeaud32RoundThree
open scoped Classical BigOperators Topology

private theorem extend_finite_bounded (S : Finset ℂ) (g : ℂ → ℂ) (B : ℂ → ℝ)
    (hB : Continuous B) (hd : ∀ z ∉ S, DifferentiableAt ℂ g z)
    (h : ∀ z ∉ S, ‖g z‖ ≤ B z) :
    ∃ G : ℂ → ℂ, Differentiable ℂ G ∧ (∀ z ∉ S, G z = g z) ∧ ∀ z, ‖G z‖ ≤ B z := by
  let G (z : ℂ) := if z ∈ S then limUnder (𝓝[≠] z) g else g z
  have he (z : ℂ) (hz : z ∉ S) : G z = g z := by simp [G,hz]
  have hg : Differentiable ℂ G := by
    intro z
    by_cases hz : z ∈ S
    · let U := ((S.erase z : Finset ℂ) : Set ℂ)ᶜ ∩ {w | B w < B z + 1}
      have hzU : U ∈ 𝓝 z := Filter.inter_mem
        ((S.erase z).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp))
        (hB.continuousAt.eventually_lt_const (by linarith : B z < B z+1))
      have hgood (w : ℂ) (hw : w ∈ U) (hn : w ≠ z) : w ∉ S := fun hs =>
        hw.1 (Finset.mem_erase.mpr ⟨hn,hs⟩)
      have hu := Complex.differentiableOn_update_limUnder_of_bddAbove (f := g) hzU
        (fun w hw => (hd w (hgood w hw.1 hw.2)).differentiableWithinAt)
        (show BddAbove (_ '' (U \ {z})) from ⟨B z + 1,by
          rintro _ ⟨w,hw,rfl⟩
          exact (h w (hgood w hw.1 hw.2)).trans hw.1.2.le⟩)
      apply (hu.differentiableAt hzU).congr_of_eventuallyEq
      filter_upwards [hzU] with w hw
      by_cases hn : w = z
      · subst w; simp [G,hz]
      · simp [G,hgood w hw hn, Function.update_of_ne hn]
    · apply (hd z hz).congr_of_eventuallyEq
      filter_upwards [S.finite_toSet.isClosed.isOpen_compl.mem_nhds hz] with w hw using he w hw
  refine ⟨G,hg,he,fun z => ?_⟩
  apply le_of_tendsto_of_tendsto (b := 𝓝[≠] z)
    ((hg z).continuousAt.norm.tendsto.mono_left nhdsWithin_le_nhds)
    (hB.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have ho : ∀ᶠ w : ℂ in cofinite, w ∉ S := S.finite_toSet.compl_mem_cofinite
  filter_upwards [ho.filter_mono (nhdsNE_le_cofinite z)] with w hw
  rw [he w hw]
  exact h w hw

/-- A single-valued algebraic branch holomorphic outside a finite set is rational
there. Multiplying by the leading coefficient removes all remaining poles. -/
theorem single_valued_algebraic_rational (S : Finset ℂ) (P : ℂ[X][X]) (hp : P ≠ 0)
    (g : ℂ → ℂ) (hg : ∀ z ∉ S, DifferentiableAt ℂ g z)
    (he : ∀ z ∉ S, biEval P (z,g z) = 0) :
    P.leadingCoeff ≠ 0 ∧ ∃ N : ℂ[X], ∀ z ∉ S, P.leadingCoeff.eval z * g z = N.eval z := by
  let s := Finset.range (P.natDegree+1)
  let B (z : ℂ) := 2 * ∑ i ∈ s, ‖(P.coeff i).eval z‖
  obtain ⟨G,hG,hGe,hB⟩ := extend_finite_bounded S (fun z => P.leadingCoeff.eval z * g z) B
    (by dsimp [B]; fun_prop) (fun z hz => P.leadingCoeff.differentiableAt.mul (hg z hz))
    (fun z hz => root_numerator_bound P z _ (he z hz))
  let d := s.sup fun i => (P.coeff i).natDegree
  let a (i : ℕ) := ∑ j ∈ (P.coeff i).support, ‖(P.coeff i).coeff j‖
  obtain ⟨N,hN⟩ := entire_polynomial_of_growth G hG d (C := 2*∑ i ∈ s, a i) (R₀ := 1)
    (by dsimp [a]; positivity) (by
      intro z hz
      apply (hB z).trans
      rw [mul_assoc,Finset.sum_mul]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => (eval_growth _ _ hz).trans (by
        apply mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz (Finset.le_sup (f := fun i => (P.coeff i).natDegree) hi))
        positivity)) (by positivity))
  exact ⟨leadingCoeff_ne_zero.mpr hp,N,fun z hz => (hGe z hz).symm.trans (hN z).symm⟩

end OMA.Bugeaud32RoundFour


namespace OMA.Bugeaud32RoundFive
open Bugeaud32RoundThree Bugeaud32RoundFour Polynomial Filter
open scoped Topology Classical BigOperators

variable {K : Type} {I : Type*} [Field K] [Algebra K ℂ]

private theorem genericPower (ξ : ℂ) {N : ℕ} (hN : 0 < N) (p : K[X]) (hp : p ≠ 0) :
    ∀ᶠ z in 𝓝[≠] ξ, p.eval₂ (algebraMap K ℂ) (z^N) ≠ 0 := by
  have hn : p.map (algebraMap K ℂ) ≠ 0 := Polynomial.map_ne_zero hp
  have ht := (eventually_cofinite_not_isRoot ((expand_ne_zero hN).mpr hn)).filter_mono
    (nhdsNE_le_cofinite ξ)
  simpa [Polynomial.IsRoot, expand_eval, eval_map] using ht

/-- Specialize rational coefficients at the varying power on a punctured neighborhood. -/
noncomputable def powerGerm (ξ : ℂ) (N : ℕ) (hN : 0 < N) : RatFunc K →+* PuncturedGerm ξ where
  toFun r := Germ.ofFun fun z => r.eval (algebraMap K ℂ) (z^N)
  map_one' := Germ.coe_eq.mpr (.of_forall (by simp))
  map_zero' := Germ.coe_eq.mpr (.of_forall (by simp))
  map_add' r s := by
    apply Germ.coe_eq.mpr
    filter_upwards [genericPower ξ hN r.denom r.denom_ne_zero,
      genericPower ξ hN s.denom s.denom_ne_zero] with z hr hs
    exact RatFunc.eval_add _ _ hr hs
  map_mul' r s := by
    apply Germ.coe_eq.mpr
    filter_upwards [genericPower ξ hN r.denom r.denom_ne_zero,
      genericPower ξ hN s.denom s.denom_ne_zero] with z hr hs
    exact RatFunc.eval_mul _ _ hr hs

private theorem powerGerm_poly (ξ : ℂ) {N : ℕ} (hN : 0 < N) (p : K[X]) :
    powerGerm ξ N hN (algebraMap K[X] (RatFunc K) p) =
      Germ.ofFun (fun z => p.eval₂ (algebraMap K ℂ) (z^N)) :=
  Germ.coe_eq.mpr (.of_forall fun z => by simp [RatFunc.eval_algebraMap])

private theorem powerGerm_start (ξ : ℂ) :
    powerGerm (K := K) ξ 1 one_pos = (rationalGerm ξ).comp extendRat := by
  apply IsLocalization.ringHom_ext (nonZeroDivisors K[X])
  apply RingHom.ext
  intro p
  simp only [RingHom.comp_apply]
  rw [powerGerm_poly]
  have he : extendRat (algebraMap K[X] (RatFunc K) p) =
      algebraMap ℂ[X] (RatFunc ℂ) (p.map (algebraMap K ℂ)) := by
    unfold extendRat
    exact RatFunc.liftRingHom_algebraMap _ _ _
  rw [he]
  apply Germ.coe_eq.mpr
  apply Eventually.of_forall
  intro z
  simp [RatFunc.eval_algebraMap,aeval_def]

private theorem powerGerm_step (ξ : ℂ) {k N : ℕ} (hk : 0 < k) (hN : 0 < N) :
    (powerGerm (K := K) ξ N hN).comp (powerSub k hk) = powerGerm ξ (N*k) (Nat.mul_pos hN hk) := by
  apply IsLocalization.ringHom_ext (nonZeroDivisors K[X])
  apply RingHom.ext
  intro p
  simp only [RingHom.comp_apply]
  have he : powerSub k hk (algebraMap K[X] (RatFunc K) p) =
      algebraMap K[X] (RatFunc K) (expand K k p) := by
    unfold powerSub
    simp only [RatFunc.coe_mapRingHom_eq_coe_map]
    have hf := RatFunc.map_apply_div (expand K k).toRingHom
      (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (expand_injective hk)) p 1
    simpa using hf
  rw [he,powerGerm_poly,powerGerm_poly]
  apply Germ.coe_eq.mpr
  apply Eventually.of_forall
  intro z
  simp [← eval_map, map_expand, expand_eval, pow_mul]

variable [Fintype I] [DecidableEq I]

private noncomputable def matrixGerm (ξ : ℂ) (Y : ℂ → Matrix I I ℂ) :
    Matrix I I (PuncturedGerm ξ) :=
  Matrix.of fun i j => Germ.ofFun fun z => Y z i j

omit [DecidableEq I] in
private theorem matrixGerm_mul (ξ : ℂ) (Y Z : ℂ → Matrix I I ℂ) :
    matrixGerm ξ (fun z => Y z * Z z) = matrixGerm ξ Y * matrixGerm ξ Z := by
  ext i j
  change Germ.coeRingHom (𝓝[≠] ξ) (fun z => (Y z * Z z) i j) =
    ∑ l, Germ.coeRingHom (𝓝[≠] ξ) (fun z => Y z i l) *
      Germ.coeRingHom (𝓝[≠] ξ) (fun z => Z z l j)
  simp_rw [← map_mul, ← map_sum]
  congr 1
  funext z
  simp [Matrix.mul_apply, Finset.sum_apply]

/-- The iterated substitution evaluates the same polynomial at the analytic matrix
product and the powered series variable, as an equality of punctured germs. -/
theorem transport_germ (ξ : ℂ) {k : ℕ} (hk : 0 < k) (D : Matrix I I (RatFunc K))
    (v : ℂ → Matrix I I ℂ) (n : ℕ) (p : MatrixPoly I K) :
    MvPolynomial.eval₂Hom ((rationalGerm ξ).comp extendRat)
      (fun ij : I × I => Germ.ofFun fun z => v z ij.1 ij.2) ((transport k hk D)^[n] p) =
    MvPolynomial.eval₂Hom (powerGerm ξ (k^n) (pow_pos hk n))
      (fun ij : I × I => Germ.ofFun fun z => (v z * diskProduct k D z n) ij.1 ij.2) p := by
  induction n generalizing p with
  | zero =>
    simp [diskProduct,powerGerm_start]
  | succ n ih =>
    rw [Function.iterate_succ_apply,ih]
    let Y (z : ℂ) := v z * diskProduct k D z n
    let Z (z : ℂ) := D.map (fun r => r.eval (algebraMap K ℂ) (z^(k^n)))
    let E := powerGerm (K := K) ξ (k^n) (pow_pos hk n)
    let ev := MvPolynomial.eval₂Hom E (fun ij : I × I => matrixGerm ξ Y ij.1 ij.2)
    have he : ev.comp (transport k hk D) =
        MvPolynomial.eval₂Hom (powerGerm ξ (k^(n+1)) (pow_pos hk _))
          (fun ij : I × I => matrixGerm ξ (fun z => Y z * Z z) ij.1 ij.2) := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simpa [ev,transport,E,pow_succ] using DFunLike.congr_fun (powerGerm_step (K := K) ξ hk (pow_pos hk n)) r
      · rintro ⟨i,j⟩
        simp [ev,transport,matrixGerm_mul,Matrix.mul_apply]
        rfl
    simpa only [RingHom.comp_apply,ev,E,Y,Z,matrixGerm,Matrix.of_apply, diskProduct,Matrix.mul_assoc] using DFunLike.congr_fun he p

end OMA.Bugeaud32RoundFive

namespace OMA.Bugeaud32RoundFive
open Bugeaud32RoundThree Bugeaud32RoundFour Polynomial Filter
open scoped BigOperators Classical Topology

variable {K σ I R : Type} [Field K] [CommRing R]

/-- Simultaneous evaluation of the matrix variables and the power series variable. -/
noncomputable def jointEval (e : K →+* R) (y : σ → R) (t : R) :
    (MvPolynomial σ K)[X] →+* R :=
  eval₂RingHom (MvPolynomial.eval₂Hom e y) t

private theorem jointEval_map {T : Type} [CommRing T] (f : R →+* T)
    (e : K →+* R) (y : σ → R) (t : R) :
    f.comp (jointEval e y t) = jointEval (f.comp e) (f ∘ y) (f t) := by
  apply Polynomial.ringHom_ext
  · intro p
    simp only [RingHom.comp_apply,jointEval,coe_eval₂RingHom,eval₂_C]
    exact MvPolynomial.eval₂_comp_left .. 
  · simp [jointEval]

noncomputable def formalEval {L : Type} [Field L] [Fintype I] (e : K →+* L)
    (C : Matrix I I L) : (MvPolynomial (I × I) K)[X] →+* MatrixPoly I L :=
  jointEval (MvPolynomial.C.comp (RatFunc.C.comp e))
    (fun ij => ∑ j, MvPolynomial.C (RatFunc.C (C ij.1 j)) * MvPolynomial.X (j,ij.2))
    (MvPolynomial.C RatFunc.X)

private theorem formalEval_spec {L : Type} [Field L] [Fintype I] (e : K →+* L)
    (C : Matrix I I L) (h : RatFunc L →+* R) (y : Matrix I I R) :
    (MvPolynomial.eval₂Hom h (fun ij : I × I => y ij.1 ij.2)).comp (formalEval e C) =
      jointEval ((h.comp RatFunc.C).comp e)
        (fun ij : I × I => (C.map (h.comp RatFunc.C) * y) ij.1 ij.2) (h RatFunc.X) := by
  unfold formalEval
  rw [jointEval_map]
  congr 1
  · ext a
    simp
  · funext ij
    simp [Matrix.mul_apply]
  · simp

private theorem quotient_translation [Fintype I] (C : Matrix I I K) (J : Ideal (MatrixPoly I K)) :
    let f := Ideal.Quotient.mkₐ (RatFunc K) J
    seriesPolynomialEval (f.comp (leftSub (C.map RatFunc.C))) =
      (Ideal.Quotient.mk J).comp (formalEval (RingHom.id K) C) := by
  dsimp only
  apply Polynomial.ringHom_ext
  · intro p
    simp only [seriesPolynomialEval,formalEval, jointEval, RingHom.comp_apply, coe_eval₂RingHom,eval₂_C]
    let f := Ideal.Quotient.mkₐ (RatFunc K) J
    have he : (constantEval (f.comp (leftSub (C.map RatFunc.C)))).toRingHom =
        (Ideal.Quotient.mk J).comp (MvPolynomial.eval₂Hom
          (MvPolynomial.C.comp (RatFunc.C.comp (RingHom.id K)))
          (fun ij : I × I => ∑ j, MvPolynomial.C (RatFunc.C (C ij.1 j)) * MvPolynomial.X (j,ij.2))) := by
      apply MvPolynomial.ringHom_ext
      · intro a
        simp [constantEval,f,leftSub]
        rfl
      · intro ij
        simp [constantEval,f,leftSub]
    exact DFunLike.congr_fun he p
  · simp [seriesPolynomialEval,formalEval,jointEval]
    rfl

/-- A relation in the finite constant field stays a relation over the larger
constant field. Only equality of polynomial sample values is required. -/
theorem changeConstants_orbit [Fintype I] {L : Type} [Field L] (e : K →+* L)
    (x : ℕ → K) (hx : Function.Injective x) (A : ℕ → Matrix I I K)
    (C : Matrix I I K) (p : (MvPolynomial (I × I) K)[X]) :
    formalEval (RingHom.id K) C p ∈ orbitIdeal x hx A ↔
      formalEval e (C.map e) p ∈ orbitIdeal (e ∘ x) (e.injective.comp hx) (fun n => (A n).map e) := by
  let evals {T : Type} [Field T] (s : ℕ → T) (B : ℕ → Matrix I I T) (h : K →+* T) :
      (MvPolynomial (I × I) K)[X] →+* (ℕ → T) :=
    RingHom.pi fun n => jointEval h (fun ij : I × I => B n ij.1 ij.2) (s n)
  have hc {T : Type} [Field T] (s : ℕ → T) (hs : Function.Injective s) (B : ℕ → Matrix I I T)
      (h : K →+* T) (V : Matrix I I T) :
      (orbitEval s hs B).comp (formalEval h V) =
        (Germ.coeRingHom atTop).comp (evals s (fun n => V * B n) h) := by
    apply Polynomial.ringHom_ext
    · intro q
      let f := (orbitEval s hs B).comp (formalEval h V)
      let g := (Germ.coeRingHom atTop).comp (evals s (fun n => V * B n) h)
      have he : f.comp Polynomial.C = g.comp Polynomial.C := by
        apply MvPolynomial.ringHom_ext
        · intro a
          simp only [f,g,RingHom.comp_apply,formalEval,jointEval,coe_eval₂RingHom,eval₂_C,
            MvPolynomial.eval₂Hom_C, orbitEval]
          apply Germ.coe_eq.mpr
          exact Eventually.of_forall fun n => by simp [evals,jointEval,RingHom.pi_apply]
        · intro ij
          change (orbitEval s hs B) (formalEval h V (Polynomial.C (MvPolynomial.X ij))) = _
          simp only [formalEval,jointEval,coe_eval₂RingHom,eval₂_C,MvPolynomial.eval₂Hom_X',map_sum,map_mul,orbitEval,
            MvPolynomial.eval₂Hom_C,MvPolynomial.eval₂Hom_X']
          change (∑ j, Germ.coeRingHom atTop (fun n => (RatFunc.C (V ij.1 j)).eval (RingHom.id T) (s n)) *
            Germ.coeRingHom atTop (fun n => B n j ij.2)) = _
          simp_rw [← map_mul,← map_sum]
          apply Germ.coe_eq.mpr
          exact Eventually.of_forall fun n => by simp [evals,jointEval,RingHom.pi_apply,Matrix.mul_apply,Finset.sum_apply]
      exact DFunLike.congr_fun he q
    · simp only [RingHom.comp_apply,formalEval,jointEval,coe_eval₂RingHom,eval₂_X,orbitEval,
        MvPolynomial.eval₂Hom_C]
      apply Germ.coe_eq.mpr
      exact Eventually.of_forall fun n => by simp [evals,jointEval,RingHom.pi_apply]
  change ((orbitEval x hx A).comp (formalEval _ C)) p = 0 ↔ ((orbitEval _ _ _).comp (formalEval e _)) p = 0
  rw [hc,hc]
  change (Germ.ofFun (fun n => jointEval (RingHom.id K) (fun ij : I × I => (C * A n) ij.1 ij.2) (x n) p) = 0) ↔
    (Germ.ofFun (fun n => jointEval e (fun ij : I × I => (C.map e * (A n).map e) ij.1 ij.2) (e (x n)) p) = 0)
  have hz {T : Type} [Field T] (a : ℕ → T) :
      Germ.ofFun (l := atTop) a = 0 ↔ ∀ᶠ n in atTop, a n = 0 := Germ.coe_eq
  rw [hz,hz]
  apply eventually_congr
  apply Eventually.of_forall
  intro n
  have he := DFunLike.congr_fun (jointEval_map e (RingHom.id K) (fun ij : I × I => (C * A n) ij.1 ij.2) (x n)) p
  have hm : e.mapMatrix (C * A n) = C.map e * (A n).map e := map_mul _ _ _
  simp only [RingHom.comp_id,RingHom.comp_apply] at he
  rw [← hm]
  exact (map_eq_zero e).symm.trans (congrArg (· = 0) he).to_iff

end OMA.Bugeaud32RoundFive

namespace OMA.Bugeaud32RoundFive
open Bugeaud32RoundThree Bugeaud32RoundFour Polynomial Filter
open scoped Topology Classical BigOperators

variable {K L I : Type} [Field K] [Field L] [Algebra L ℂ] [Fintype I] [DecidableEq I]

private noncomputable def constantGerm (ξ : ℂ) : ℂ →+* PuncturedGerm ξ :=
  (Germ.coeRingHom (𝓝[≠] ξ)).comp (RingHom.pi fun _ : ℂ => RingHom.id ℂ)

private theorem powerGerm_constants (ξ : ℂ) {N : ℕ} (hN : 0 < N) :
    (powerGerm (K := L) ξ N hN).comp RatFunc.C =
      (constantGerm ξ).comp (algebraMap L ℂ) := by
  ext c
  apply Germ.coe_eq.mpr
  exact .of_forall fun z => by simp

private theorem powerGerm_variable (ξ : ℂ) {N : ℕ} (hN : 0 < N) :
    powerGerm (K := L) ξ N hN RatFunc.X = Germ.ofFun (fun z => z^N) :=
  Germ.coe_eq.mpr (.of_forall fun z => by simp)

/-- A translated relation over the finite constant field vanishes after every
normalized analytic substitution, as the same two-variable polynomial. -/
theorem normalized_relation (e : K →+* L) (x : ℕ → K) (hx : Function.Injective x)
    (A : ℕ → Matrix I I K) (C : Matrix I I K) (ξ : ℂ)
    {k : ℕ} (hk : 0 < k) (D : Matrix I I (RatFunc L)) (v : ℂ → Matrix I I ℂ)
    (hrel : ∀ p ∈ orbitIdeal (e ∘ x) (e.injective.comp hx) (fun n => (A n).map e), ∀ n : ℕ,
      MvPolynomial.eval₂Hom ((rationalGerm ξ).comp extendRat)
        (fun ij : I × I => Germ.ofFun fun z => v z ij.1 ij.2) ((transport k hk D)^[n] p) = 0)
    (p : (MvPolynomial (I × I) K)[X])
    (hp : formalEval (RingHom.id K) C p ∈ orbitIdeal x hx A) (n : ℕ) :
    ∀ᶠ z in 𝓝[≠] ξ, jointEval ((algebraMap L ℂ).comp e)
      (fun ij : I × I => ((C.map ((algebraMap L ℂ).comp e)) * (v z * diskProduct k D z n)) ij.1 ij.2)
      (z^(k^n)) p = 0 := by
  let ι := (algebraMap L ℂ).comp e
  let V (z : ℂ) := v z * diskProduct k D z n
  let M (z : ℂ) := C.map ι * V z
  have hr := hrel _ ((changeConstants_orbit e x hx A C p).mp hp) n
  rw [transport_germ] at hr
  let H := powerGerm (K := L) ξ (k^n) (pow_pos hk n)
  let y := matrixGerm ξ V
  have he := DFunLike.congr_fun (formalEval_spec e (C.map e) H y) p
  change (MvPolynomial.eval₂Hom H (fun ij : I × I => y ij.1 ij.2)).comp (formalEval e (C.map e)) p = 0 at hr
  rw [he] at hr
  have hM : (C.map e).map (H.comp RatFunc.C) * y = matrixGerm ξ M := by
    rw [show matrixGerm ξ M = matrixGerm ξ (fun _ => C.map ι) * y from matrixGerm_mul ..]
    congr 1
    ext i j
    change ((powerGerm ξ (k^n) (pow_pos hk n)).comp RatFunc.C) (e (C i j)) = _
    rw [powerGerm_constants]
    rfl
  rw [hM] at hr
  change jointEval (((powerGerm ξ (k^n) (pow_pos hk n)).comp RatFunc.C).comp e)
    (fun ij : I × I => matrixGerm ξ M ij.1 ij.2) (powerGerm (K := L) ξ (k^n) (pow_pos hk n) RatFunc.X) p = 0 at hr
  rw [powerGerm_constants,powerGerm_variable] at hr
  let E := RingHom.pi (fun z : ℂ => jointEval ι (fun ij : I × I => M z ij.1 ij.2) (z^k^n))
  have heq : (Germ.coeRingHom (𝓝[≠] ξ)).comp E =
      jointEval (((constantGerm ξ).comp (algebraMap L ℂ)).comp e)
        (fun ij : I × I => matrixGerm ξ M ij.1 ij.2) (Germ.ofFun (fun z : ℂ => z^k^n)) := by
    apply Polynomial.ringHom_ext
    · intro q
      let f := ((Germ.coeRingHom (𝓝[≠] ξ)).comp E).comp Polynomial.C
      have hf : f = MvPolynomial.eval₂Hom (((constantGerm ξ).comp (algebraMap L ℂ)).comp e)
          (fun ij : I × I => matrixGerm ξ M ij.1 ij.2) := by
        apply MvPolynomial.ringHom_ext
        · intro c
          simp only [MvPolynomial.eval₂Hom_C]
          apply Germ.coe_eq.mpr
          exact .of_forall fun z => by simp [E,jointEval,ι,RingHom.pi_apply]
        · intro ij
          rw [MvPolynomial.eval₂Hom_X']
          apply Germ.coe_eq.mpr
          exact .of_forall fun z => by simp [E,jointEval,RingHom.pi_apply]
      simpa [jointEval,f] using DFunLike.congr_fun hf q
    · simp only [jointEval,coe_eval₂RingHom,eval₂_X]
      apply Germ.coe_eq.mpr
      exact .of_forall fun z => by simp [E,jointEval,RingHom.pi_apply]
  rw [← heq] at hr
  exact Germ.coe_eq.mp hr

end OMA.Bugeaud32RoundFive

namespace OMA.Bugeaud32RoundFive
open Bugeaud32RoundThree Bugeaud32RoundFour Polynomial Filter
open scoped Topology Classical BigOperators
variable {K L I : Type} [Field K] [NumberField K] [Field L] [Algebra L ℂ]
  [Fintype I] [DecidableEq I]

/-- The auxiliary tuple in the actual orbit quotient. Its translated truncation
vanishes at every iterated analytic germ, and the first surviving input from
this very tuple satisfies the arithmetic lower bound infinitely often. -/
theorem orbit_auxiliary (e : K →+* L) {k : ℕ} (hk : 2 ≤ k) (α : K)
    (hx : Function.Injective (fun n : ℕ => α ^ k ^ n))
    (D₀ : Matrix I I (RatFunc K)) (D : Matrix I I (RatFunc L))
    (C : Matrix I I K) (hC : IsUnit C) (ξ : ℂ) (v : ℂ → Matrix I I ℂ)
    (hrel : ∀ p ∈ orbitIdeal (e ∘ fun n : ℕ => α^k^n) (e.injective.comp hx)
        (fun n => (orbitProduct (fun l => α^k^l) D₀ n).map e), ∀ n : ℕ,
      MvPolynomial.eval₂Hom ((rationalGerm ξ).comp extendRat)
        (fun ij : I × I => Germ.ofFun fun z => v z ij.1 ij.2)
          ((transport k (by omega : 0 < k) D)^[n] p) = 0)
    (F : PowerSeries (MvPolynomial (I × I) K)) (hF : ∀ n, (PowerSeries.coeff n F).totalDegree ≤ 1) :
    ∃ B ≥ (0 : ℝ), ∀ d : ℕ, ∀ᶠ b : ℕ in atTop,
      let s := Fintype.card (I × I)
      let p := ((d+1)*(b+1))/(2*(2*s+1)^s)
      ∃ (a : ℕ) (m : Fin a → MvPolynomial (I × I) K)
        (u : Fin (d+1) → Fin a → degreeLT K (b+1)) (j₀ : Fin (d+1)),
        (∀ j, (m j).totalDegree ≤ d) ∧ (∀ j < j₀, u j = 0) ∧
        (∃ c : ℝ, ∃ᶠ n in atTop, Real.exp (-(c+B*(d+b : ℝ)*k^n)) ≤
          ‖((algebraMap L ℂ).comp e) (polynomialSamples (fun l => α^k^l)
              (orbitProduct (fun l => α^k^l) D₀) (sampleInput m (u j₀)) n)‖) ∧
        ∀ n : ℕ, ∀ᶠ z in 𝓝[≠] ξ, jointEval ((algebraMap L ℂ).comp e)
          (fun ij : I × I => (C.map ((algebraMap L ℂ).comp e) * (v z * diskProduct k D z n)) ij.1 ij.2)
          (z^(k^n)) (PowerSeries.trunc p (auxiliarySeries m F u)) = 0 := by
  let ι := (algebraMap L ℂ).comp e
  let x (n : ℕ) := α^k^n
  let A := orbitProduct x D₀
  let J := orbitIdeal x hx A
  let f := Ideal.Quotient.mkₐ (RatFunc K) J
  let : Nontrivial (MatrixPoly I K ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr (RingHom.ker_ne_top _)
  have hc : IsUnit (C.map RatFunc.C).det := (C.map RatFunc.C).isUnit_iff_isUnit_det.mp (hC.map RatFunc.C.mapMatrix)
  obtain ⟨B,hB,hl⟩ := auxiliary_orbit_lower ι D₀ α hk hx
  refine ⟨B,hB,fun d => ?_⟩
  filter_upwards [translatedAuxiliary_independent f (C.map RatFunc.C) hc F hF d] with b hb
  obtain ⟨m,u,hm,hinj,hs,ht⟩ := hb
  obtain ⟨j,hj,hprev,_⟩ := first_auxiliary_power (fun j => seriesPolynomialEval f (auxiliaryPolynomial m (u j)))
    (1 : MatrixPoly I K ⧸ J) hs
  let P := sampleInput m (u j)
  have hp : MvPolynomial.map (algebraMap K[X] (RatFunc K)) P ∉ J := by
    intro hh
    exact hj ((sampleInput_eval f m (u j)).symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr hh))
  obtain ⟨hd,hb⟩ := sampleInput_degrees m hm (u j)
  obtain ⟨c,hc'⟩ := hl (a := 0) (d := d) (b := b) (fun _ => P) hd (fun s _ => hb s) hp
  refine ⟨_,m,u,j,hm,fun i hi => hinj i (hprev i hi),⟨c,?_⟩,fun n => ?_⟩
  · simpa [Fin.sum_univ_one,P,ι] using hc' (fun _ => 0) (fun _ => rfl)
  · apply normalized_relation e x hx A C ξ (by omega : 0 < k) D v hrel _ _ n
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    exact (DFunLike.congr_fun (quotient_translation C J) _).symm.trans ht

end OMA.Bugeaud32RoundFive

namespace OMA.Bugeaud32RoundFive
open Bugeaud32RoundOne Bugeaud32RoundFour Polynomial PowerSeries Filter
open scoped Topology Classical BigOperators

noncomputable def term (z : ℂ) (f : PowerSeries ℂ) (n : ℕ) := PowerSeries.coeff n f * z^n

private theorem term_mul (z : ℂ) (f g : PowerSeries ℂ) (n : ℕ) :
    term z (f*g) n = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, term z f ij.1 * term z g ij.2 := by
  rw [term, PowerSeries.coeff_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro ij hij
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hij,pow_add]
  simp only [term]
  ring

/-- Scalar power series absolutely convergent on the closed disk of radius one half. -/
noncomputable def diskSeries : Subring (PowerSeries ℂ) where
  carrier := {f | Summable fun n => ‖term (1/2) f n‖}
  zero_mem' := by simp [term]
  one_mem' := by
    apply summable_of_ne_finset_zero (s := {0})
    intro n hn
    simp_all [term,PowerSeries.coeff_one]
  add_mem' {f g} hf hg := by
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (hf.add hg)
    intro n
    simpa [term,add_mul] using norm_add_le (term (1/2) f n) (term (1/2) g n)
  neg_mem' {f} hf := by simpa [term] using hf
  mul_mem' {f g} hf hg := by
    simpa only [Set.mem_ofPred_eq,term_mul] using summable_norm_sum_mul_antidiagonal_of_summable_norm hf hg

private theorem diskSummable (f : diskSeries) {z : ℂ} (hz : ‖z‖ ≤ 1/2) :
    Summable fun n => ‖term z f.val n‖ := by
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ f.prop
  intro n
  simp only [term,norm_mul,norm_pow]
  gcongr
  simpa using hz

noncomputable def diskEval (z : ℂ) (hz : ‖z‖ ≤ 1/2) : diskSeries →+* ℂ where
  toFun f := ∑' n, term z f.val n
  map_zero' := by simp [term]
  map_one' := by simp [term, PowerSeries.coeff_one,ite_mul]
  map_add' f g := by
    simpa [term,add_mul] using ((diskSummable f hz).of_norm.tsum_add (diskSummable g hz).of_norm)
  map_mul' f g := by
    simpa only [Subring.coe_mul,term_mul] using
      (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (diskSummable f hz) (diskSummable g hz)).symm

noncomputable def diskPoly : ℂ[X] →+* diskSeries := Polynomial.coeToPowerSeries.ringHom.codRestrict _ fun p => by
  apply summable_of_ne_finset_zero (s := p.support)
  intro n hn
  simp [term,Polynomial.notMem_support_iff.mp hn]

theorem diskEval_poly (z : ℂ) (hz : ‖z‖ ≤ 1/2) (p : ℂ[X]) :
    diskEval z hz (diskPoly p) = p.eval z := by
  change (∑' n, PowerSeries.coeff n (p : PowerSeries ℂ) * z^n) = _
  simp only [Polynomial.coeff_coe]
  rw [tsum_eq_sum (s := p.support) (fun n hn => by simp [Polynomial.notMem_support_iff.mp hn])]
  exact Polynomial.eval_eq_sum.symm

noncomputable def digitSeries (a : ℕ → ℕ) {B : ℕ} (h : ∀ n, a n ≤ B) : diskSeries :=
  ⟨PowerSeries.mk (fun n => (a n : ℂ)), by
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _
      ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)).mul_left (B : ℝ))
    intro n
    change ‖term _ _ n‖ ≤ (B : ℝ)*(1/2)^n
    simpa [term,norm_mul,norm_pow] using mul_le_mul_of_nonneg_right (show (a n : ℝ) ≤ B by exact_mod_cast h n) (show 0 ≤ (1/2 : ℝ)^n by positivity)⟩

theorem diskEval_digits (z : ℂ) (hz : ‖z‖ ≤ 1/2) (a : ℕ → ℕ) {B : ℕ} (h : ∀ n, a n ≤ B) :
    diskEval z hz (digitSeries a h) = series a z := by
  simp [diskEval,term,digitSeries,series]

variable {σ : Type} [Fintype σ]

/-- Group a polynomial in the matrix entries by Taylor order in its scalar argument. -/
noncomputable def byOrder :
    MvPolynomial σ diskSeries →+* PowerSeries (MvPolynomial σ ℂ) :=
  MvPolynomial.eval₂Hom ((PowerSeries.map MvPolynomial.C).comp diskSeries.subtype)
    (fun j => PowerSeries.C (MvPolynomial.X j))

private theorem byOrder_coeff (P : MvPolynomial σ diskSeries) (y : σ → ℂ) (n : ℕ) :
    MvPolynomial.eval y (PowerSeries.coeff n (byOrder P)) =
      ∑ s ∈ P.support, PowerSeries.coeff n (P.coeff s).val * ∏ j, y j ^ s j := by
  rw [byOrder,MvPolynomial.coe_eval₂Hom,MvPolynomial.eval₂_eq']
  simp only [map_sum, RingHom.comp_apply]
  apply Finset.sum_congr rfl
  intro s _
  have hc : (∏ j, (PowerSeries.C (MvPolynomial.X j : MvPolynomial σ ℂ)) ^ s j) =
      PowerSeries.C (∏ j, MvPolynomial.X j ^ s j) := by simp
  rw [hc, PowerSeries.coeff_mul_C, PowerSeries.coeff_map]
  simp

/-- After truncation the value is exactly the finite sum of scalar Taylor tails,
with its original matrix monomials. -/
theorem remainder_identity (P : MvPolynomial σ diskSeries) (p : ℕ) (y : σ → ℂ)
    (z : ℂ) (hz : ‖z‖ ≤ 1/2) :
    P.eval₂ (diskEval z hz) y -
        (PowerSeries.trunc p (byOrder P)).eval₂ (MvPolynomial.eval y) z =
      ∑ s ∈ P.support, ((∑' n, term z (P.coeff s).val n) -
        ∑ n ∈ Finset.range p, term z (P.coeff s).val n) * ∏ j, y j ^ s j := by
  rw [MvPolynomial.eval₂_eq',PowerSeries.eval₂_trunc_eq_sum_range]
  simp_rw [byOrder_coeff,Finset.sum_mul]
  rw [Finset.sum_comm]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro s _
  simp only [sub_mul,Finset.sum_mul,term]
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  ring

/-- The scalar-tail estimate for one fixed polynomial is uniform in both the
matrix argument and the iterate. -/
theorem remainder_bound (P : MvPolynomial σ diskSeries) (p : ℕ) :
    ∃ B ≥ (0 : ℝ), ∀ {G q : ℝ} {N d : ℕ}, 1 ≤ G → 0 ≤ q → P.totalDegree ≤ d →
      ∀ (y : σ → ℂ) (z : ℂ) (hz : ‖z‖ ≤ 1/2), ‖z‖ ≤ q^N → (∀ j, ‖y j‖ ≤ G^N) →
      ‖P.eval₂ (diskEval z hz) y -
          (PowerSeries.trunc p (byOrder P)).eval₂ (MvPolynomial.eval y) z‖ ≤
        B*(q^p * G^d)^N := by
  let U := {s // s ∈ P.support}
  choose C hC hbound using fun s : U => scalar_tail_bound
    (fun n => PowerSeries.coeff n (P.coeff s.val).val) (by norm_num : (0 : ℝ) < 1/2)
    (by
      have hh := diskSummable (P.coeff s.val) (z := 1/2) (by norm_num)
      simpa [term,norm_mul,norm_pow] using hh) p
  let M := ∑ s : U, C s
  refine ⟨Fintype.card U * M, mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun i _ => hC i),
    fun {G q N d} hG hq hd y z hz hqz hy => ?_⟩
  rw [remainder_identity,← Finset.sum_attach]
  apply auxiliary_tail_majorant (S := U) hG hq (Finset.sum_nonneg fun i _ => hC i)
    (fun s j => s.val j) _ _ y _ hy
  · intro s
    have h := (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr hd s.prop
    simpa [Finsupp.sum_fintype] using h
  · intro s
    apply (hbound s z hz).trans
    apply mul_le_mul (Finset.single_le_sum (fun i _ => hC i) (Finset.mem_univ s))
      (pow_le_pow_left₀ (norm_nonneg _) hqz _) (by positivity) (Finset.sum_nonneg fun i _ => hC i)

end OMA.Bugeaud32RoundFive

namespace OMA.Bugeaud32RoundFive
open Bugeaud32RoundOne Bugeaud32RoundFour Polynomial
open scoped Classical BigOperators
variable {K I U : Type} [Field K] [Fintype I] [Fintype U]

private noncomputable def intoDisk (ι : K →+* ℂ) : K →+* diskSeries :=
  diskPoly.comp (Polynomial.C.comp ι)

/-- The power series in the auxiliary construction, with its prescribed Mahler coefficients. -/
noncomputable def formalDigitForm (τ : I → K) (a : I → ℕ → ℕ) :
    PowerSeries (MvPolynomial (I × I) K) :=
  PowerSeries.mk fun n => ∑ i, ∑ j, MvPolynomial.C (τ i * a j n) * MvPolynomial.X (i,j)

theorem formalDigitForm_degree (τ : I → K) (a : I → ℕ → ℕ) (n : ℕ) :
    (PowerSeries.coeff n (formalDigitForm τ a)).totalDegree ≤ 1 := by
  rw [formalDigitForm,PowerSeries.coeff_mk]
  exact MvPolynomial.totalDegree_finsetSum_le fun i _ => MvPolynomial.totalDegree_finsetSum_le fun j _ =>
    (MvPolynomial.totalDegree_mul _ _).trans (by rw [MvPolynomial.totalDegree_C,zero_add,MvPolynomial.totalDegree_X])

noncomputable def analyticDigitForm (ι : K →+* ℂ) (τ : I → K) (a : I → ℕ → ℕ)
    {B : ℕ} (ha : ∀ j n, a j n ≤ B) : MvPolynomial (I × I) diskSeries :=
  ∑ i, ∑ j, MvPolynomial.C (intoDisk ι (τ i) * digitSeries (a j) (ha j)) * MvPolynomial.X (i,j)

private theorem intoDisk_coe (ι : K →+* ℂ) (x : K) :
    (intoDisk ι x).val = PowerSeries.C (ι x) := Polynomial.coe_C _

set_option maxHeartbeats 600000 in
private theorem analyticDigitForm_order (ι : K →+* ℂ) (τ : I → K) (a : I → ℕ → ℕ)
    {B : ℕ} (ha : ∀ j n, a j n ≤ B) :
    byOrder (analyticDigitForm ι τ a ha) =
      PowerSeries.map (MvPolynomial.map ι) (formalDigitForm τ a) := by
  apply PowerSeries.ext
  intro n
  simp only [analyticDigitForm,byOrder,map_sum,PowerSeries.coeff_map,formalDigitForm,PowerSeries.coeff_mk]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', PowerSeries.coeff_mul_C]
  change MvPolynomial.C (PowerSeries.coeff n ((intoDisk ι (τ i)).val * (digitSeries (a j) (ha j)).val)) * _ = _
  simp [intoDisk_coe,PowerSeries.coeff_C_mul,digitSeries]

theorem analyticDigitForm_value (ι : K →+* ℂ) (τ : I → K) (a : I → ℕ → ℕ)
    {B : ℕ} (ha : ∀ j n, a j n ≤ B) (w : ℂ) (hw : ‖w‖ ≤ 1/2) (Y : Matrix I I ℂ) :
    (analyticDigitForm ι τ a ha).eval₂ (diskEval w hw) (fun ij => Y ij.1 ij.2) =
      dotProduct (fun i => ι (τ i)) (Y.mulVec (fun j => series (a j) w)) := by
  change MvPolynomial.eval₂Hom _ _ _ = _
  simp only [analyticDigitForm,map_sum,map_mul,MvPolynomial.eval₂Hom_C,MvPolynomial.eval₂Hom_X',
    diskEval_digits,intoDisk,RingHom.comp_apply,diskEval_poly,Polynomial.eval_C,
    dotProduct,Matrix.mulVec,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private noncomputable def analyticInput {σ : Type} (ι : K →+* ℂ) (m : U → MvPolynomial σ K)
    {b : ℕ} (u : U → degreeLT K b) : MvPolynomial σ diskSeries :=
  ∑ a, MvPolynomial.C (diskPoly ((u a).val.map ι)) * MvPolynomial.map (intoDisk ι) (m a)

private theorem byOrder_constants {σ : Type} (ι : K →+* ℂ) :
    (byOrder (σ := σ)).comp (MvPolynomial.map (intoDisk ι)) =
      PowerSeries.C.comp (MvPolynomial.map ι) := by
  apply MvPolynomial.ringHom_ext
  · intro x
    simp [byOrder,intoDisk_coe]
  · intro j
    simp [byOrder]

private theorem analyticInput_order {σ : Type} (ι : K →+* ℂ) (m : U → MvPolynomial σ K)
    {b : ℕ} (u : U → degreeLT K b) :
    byOrder (analyticInput ι m u) =
      PowerSeries.map (MvPolynomial.map ι) (auxiliaryPolynomial m u : PowerSeries (MvPolynomial σ K)) := by
  change byOrder (analyticInput ι m u) = PowerSeries.map _ (Polynomial.coeToPowerSeries.ringHom (auxiliaryPolynomial m u))
  simp only [analyticInput,auxiliaryPolynomial,map_sum,map_mul,Polynomial.coeToPowerSeries.ringHom_apply]
  apply Finset.sum_congr rfl
  intro a _
  have hh := DFunLike.congr_fun (byOrder_constants (σ := σ) ι) (m a)
  rw [show byOrder (MvPolynomial.map (intoDisk ι) (m a)) = _ from hh,Polynomial.coe_C,PowerSeries.map_C]
  congr 1
  ext1 n
  simp only [byOrder,MvPolynomial.eval₂Hom_C,RingHom.comp_apply,PowerSeries.coeff_map]
  change MvPolynomial.C (PowerSeries.coeff n (((u a).val.map ι : ℂ[X]) : PowerSeries ℂ)) = _
  simp

noncomputable def analyticAuxiliary (ι : K →+* ℂ) (m : U → MvPolynomial (I × I) K) {b d : ℕ}
    (u : Fin (d+1) → U → degreeLT K b) (τ : I → K) (a : I → ℕ → ℕ)
    {B : ℕ} (ha : ∀ j n, a j n ≤ B) : MvPolynomial (I × I) diskSeries :=
  ∑ j, analyticInput ι m (u j) * (analyticDigitForm ι τ a ha)^j.val

/-- The matrix polynomial with convergent scalar coefficients has exactly the
formal Taylor series used in the translated orbit quotient. -/
theorem analyticAuxiliary_order (ι : K →+* ℂ) (m : U → MvPolynomial (I × I) K) {b d : ℕ}
    (u : Fin (d+1) → U → degreeLT K b) (τ : I → K) (a : I → ℕ → ℕ)
    {B : ℕ} (ha : ∀ j n, a j n ≤ B) :
    byOrder (analyticAuxiliary ι m u τ a ha) =
      PowerSeries.map (MvPolynomial.map ι) (auxiliarySeries m (formalDigitForm τ a) u) := by
  simp [analyticAuxiliary,auxiliarySeries,analyticInput_order,analyticDigitForm_order]

theorem analyticAuxiliary_degree (ι : K →+* ℂ) (m : U → MvPolynomial (I × I) K) {b d : ℕ}
    (hm : ∀ j, (m j).totalDegree ≤ d) (u : Fin (d+1) → U → degreeLT K b)
    (τ : I → K) (a : I → ℕ → ℕ) {B : ℕ} (ha : ∀ j n, a j n ≤ B) :
    (analyticAuxiliary ι m u τ a ha).totalDegree ≤ 2*d := by
  have hdigit : (analyticDigitForm ι τ a ha).totalDegree ≤ 1 :=
    MvPolynomial.totalDegree_finsetSum_le fun i _ => MvPolynomial.totalDegree_finsetSum_le fun j _ =>
      (MvPolynomial.totalDegree_mul _ _).trans (by rw [MvPolynomial.totalDegree_C,zero_add,MvPolynomial.totalDegree_X])
  apply MvPolynomial.totalDegree_finsetSum_le
  intro j _
  apply (MvPolynomial.totalDegree_mul _ _).trans
  have hin : (analyticInput ι m (u j)).totalDegree ≤ d := by
    apply MvPolynomial.totalDegree_finsetSum_le
    intro l _
    apply (MvPolynomial.totalDegree_mul _ _).trans
    rw [MvPolynomial.totalDegree_C,zero_add]
    exact (MvPolynomial.mem_restrictTotalDegree _ _ _).mp
      (fun s hs => (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr (hm l) (MvPolynomial.support_map_subset _ _ hs))
  have hpow := (MvPolynomial.totalDegree_pow (analyticDigitForm ι τ a ha) j.val).trans
    (Nat.mul_le_mul_left j.val hdigit)
  omega

end OMA.Bugeaud32RoundFive

namespace OMA.Bugeaud32RoundFive
open Bugeaud32RoundOne Bugeaud32RoundThree Bugeaud32RoundFour Polynomial Filter Metric
open scoped Classical Topology BigOperators
variable {K I U : Type} [Field K] [Fintype I] [Fintype U]

omit [Fintype I] in
private theorem input_value (ι : K →+* ℂ) (m : U → MvPolynomial (I × I) K)
    {b : ℕ} (u : U → degreeLT K b) (Y : I × I → ℂ) (w : ℂ) (hw : ‖w‖ ≤ 1/2) :
    (analyticInput ι m u).eval₂ (diskEval w hw) Y = jointEval ι Y w (auxiliaryPolynomial m u) := by
  have hd : (diskEval w hw).comp (intoDisk ι) = ι := by
    ext c
    simp [intoDisk,diskEval_poly]
  have hc : (MvPolynomial.eval₂Hom ι Y).comp MvPolynomial.C = ι := by ext c; simp
  change MvPolynomial.eval₂Hom _ _ _ = _
  simp only [analyticInput,auxiliaryPolynomial,map_sum,map_mul,jointEval,MvPolynomial.eval₂Hom_C,
    coe_eval₂RingHom,Polynomial.eval₂_C,diskEval_poly,Polynomial.eval_map,Polynomial.eval₂_map,
    MvPolynomial.coe_eval₂Hom,MvPolynomial.eval₂_map,hd,hc]

omit [Fintype I] in
private theorem trunc_value (ι : K →+* ℂ) (f : PowerSeries (MvPolynomial (I × I) K))
    (p : ℕ) (Y : I × I → ℂ) (w : ℂ) :
    (PowerSeries.trunc p (PowerSeries.map (MvPolynomial.map ι) f)).eval₂ (MvPolynomial.eval Y) w =
      jointEval ι Y w (PowerSeries.trunc p f) := by
  simp only [jointEval,coe_eval₂RingHom,PowerSeries.eval₂_trunc_eq_sum_range,PowerSeries.coeff_map]
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg (· * w^j) (MvPolynomial.eval₂_eq_eval_map ι Y _).symm

private theorem jointEval_analytic {σ : Type} [Fintype σ] (ι : K →+* ℂ)
    (p : (MvPolynomial σ K)[X]) (Y : ℂ → σ → ℂ) (w : ℂ → ℂ) (t : ℂ)
    (hY : ∀ i, AnalyticAt ℂ (fun z => Y z i) t) (hw : AnalyticAt ℂ w t) :
    AnalyticAt ℂ (fun z => jointEval ι (Y z) (w z) p) t := by
  simp only [jointEval,coe_eval₂RingHom,Polynomial.eval₂_eq_sum_range,
    MvPolynomial.coe_eval₂Hom,MvPolynomial.eval₂_eq']
  apply Finset.analyticAt_fun_sum
  intro j _
  apply AnalyticAt.mul _ (hw.pow _)
  apply Finset.analyticAt_fun_sum
  intro s _
  apply analyticAt_const.mul
  exact Finset.analyticAt_fun_prod _ fun i _ => (hY i).pow _

/-- On a disk supporting all iterates, the vanishing translated truncation
gives an upper bound for the first surviving input evaluated at the center. -/
theorem boundary_input_bound (ι : K →+* ℂ) (τ : I → K) (a : I → ℕ → ℕ)
    {B k : ℕ} (ha : ∀ i n, a i n ≤ B) (hk : 0 < k) {ξ : ℂ} {R q G : ℝ}
    (hR : 0 < R) (hq : 0 ≤ q) (hhalf : q ≤ 1/2) (hG : 1 ≤ G)
    (Y : ℕ → ℂ → Matrix I I ℂ) (H : ℂ → ℂ) (hH : AnalyticOnNhd ℂ H (ball ξ R))
    (hn : ¬ ∀ᶠ z in 𝓝 ξ, H z = 0) (hz : H ξ = 0)
    (hY : ∀ n i j, AnalyticOnNhd ℂ (fun z => Y n z i j) (ball ξ R))
    (hscale : ∀ z ∈ ball ξ R, ‖z‖ ≤ q)
    (hgrowth : ∀ n z, z ∈ ball ξ R → ∀ i j, ‖Y n z i j‖ ≤ G^(k^n))
    (hform : ∀ n z, z ∈ ball ξ R → dotProduct (fun i => ι (τ i))
      ((Y n z).mulVec (fun j => series (a j) (z^k^n))) = H z)
    (m : U → MvPolynomial (I × I) K) {d b p : ℕ} (hm : ∀ j, (m j).totalDegree ≤ d)
    (u : Fin (d+1) → U → degreeLT K b) (v : Fin (d+1)) (hprev : ∀ j < v, u j = 0)
    (htrunc : ∀ n : ℕ, ∀ᶠ z in 𝓝[≠] ξ, jointEval ι (fun ij : I × I => Y n z ij.1 ij.2)
      (z^k^n) (PowerSeries.trunc p (auxiliarySeries m (formalDigitForm τ a) u)) = 0) :
    ∃ C ≥ (0 : ℝ), ∀ n : ℕ,
      ‖jointEval ι (fun ij : I × I => Y n ξ ij.1 ij.2) (ξ^k^n) (auxiliaryPolynomial m (u v))‖ ≤
        C*(q^p*G^(2*d))^(k^n) := by
  let P := analyticAuxiliary ι m u τ a ha
  let Q := PowerSeries.trunc p (auxiliarySeries m (formalDigitForm τ a) u)
  have hξ : ξ ∈ ball ξ R := mem_ball_self hR
  obtain ⟨r,hr,δ,hδ,hdiv⟩ := auxiliary_boundary_division (hH ξ hξ) hn hR
  obtain ⟨M,hM,htail⟩ := remainder_bound P p
  refine ⟨M/δ^v.val,by positivity,fun n => ?_⟩
  let Z (z : ℂ) (ij : I × I) := Y n z ij.1 ij.2
  let w (z : ℂ) := z^k^n
  have hw (z) : AnalyticAt ℂ w z := analyticAt_id.pow _
  have han (T : (MvPolynomial (I × I) K)[X]) : AnalyticOnNhd ℂ (fun z => jointEval ι (Z z) (w z) T) (ball ξ R) :=
    fun z h => jointEval_analytic _ _ _ _ _ (fun ij => hY n ij.1 ij.2 z h) (hw z)
  have hzero (z) (h : z ∈ ball ξ R) : jointEval ι (Z z) (w z) Q = 0 :=
    (han Q).eqOn_zero_of_preconnected_of_frequently_eq_zero (convex_ball ξ R).isPreconnected hξ
      (htrunc n).frequently h
  let T (j : Fin (d+1)) (z : ℂ) := jointEval ι (Z z) (w z) (auxiliaryPolynomial m (u j))
  let E (z : ℂ) := ∑ j, T j z * (H z)^(j.val-v.val)
  have hT (j : Fin (d+1)) (hj : j < v) (z : ℂ) : T j z = 0 := by
    simp [T,hprev j hj,auxiliaryPolynomial]
  have hE : AnalyticOnNhd ℂ E (ball ξ R) := by
    intro z h
    exact Finset.analyticAt_fun_sum _ fun j _ => (han _ z h).mul ((hH z h).pow _)
  have hrestrict : closure (ball ξ r) ⊆ ball ξ R :=
    closure_ball_subset_closedBall.trans (closedBall_subset_ball hr.2)
  have hdiff : DiffContOnCl ℂ E (ball ξ r) :=
    ⟨hE.differentiableOn.mono (ball_subset_ball hr.2.le),hE.continuousOn.mono hrestrict⟩
  have hc : E ξ = T v ξ := by
    unfold E
    rw [Finset.sum_eq_single v]
    · simp
    · intro j _ hj
      rcases lt_or_gt_of_ne hj with h|h
      · simp [hT j h]
      · simp [hz,show j.val-v.val ≠ 0 by omega]
    · simp
  have hb := hdiv v.val E (M*(q^p*G^(2*d))^(k^n)) hdiff (by
    intro z hzr
    have h : z ∈ ball ξ R := (sphere_subset_closedBall.trans (closedBall_subset_ball hr.2)) hzr
    have hwq : ‖w z‖ ≤ q^(k^n) := by simpa [w,norm_pow] using pow_le_pow_left₀ (norm_nonneg z) (hscale z h) (k^n)
    have hwh : ‖w z‖ ≤ 1/2 := hwq.trans ((pow_le_of_le_one hq (by linarith : q ≤ 1) (pow_pos hk n).ne').trans hhalf)
    have hrem := htail hG hq (analyticAuxiliary_degree ι m hm u τ a ha) (Z z) (w z) hwh hwq (fun ij => hgrowth n z h ij.1 ij.2)
    rw [show byOrder P = _ from analyticAuxiliary_order ..,trunc_value,hzero z h,sub_zero] at hrem
    have he : E z * H z ^ v.val = ∑ j, T j z * H z ^ j.val := by
      unfold E
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j < v
      · simp [hT j hj]
      · rw [mul_assoc,← pow_add,Nat.sub_add_cancel (le_of_not_gt hj : v.val ≤ j.val)]
    rw [he]
    convert hrem using 2
    change _ = MvPolynomial.eval₂Hom (diskEval (w z) hwh) (Z z) P
    simp only [P,analyticAuxiliary,map_sum,map_mul,map_pow,MvPolynomial.coe_eval₂Hom,
      input_value,show (analyticDigitForm ι τ a ha).eval₂ (diskEval (w z) hwh) (Z z) = H z from
        (analyticDigitForm_value ι τ a ha _ hwh _).trans (hform n z h)]
    rfl
    )
  rw [hc] at hb
  exact hb.trans_eq (by ring)

end OMA.Bugeaud32RoundFive

namespace OMA.Bugeaud32RoundFive
open MvPolynomial IntermediateField Module
open scoped Classical IntermediateField.algebraAdjoinAdjoin

/-- Algebraic elements that are independent over the base remain independent
after adjoining a transcendence basis. Clear denominators and compare the
coefficient of each monomial in that basis. -/
private theorem independent_over_transcendentals {F E T J : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype J] (x : T → E) (hx : AlgebraicIndependent F x) (v : J → algebraicClosure F E)
    (hv : LinearIndependent F v) :
    LinearIndependent (IntermediateField.adjoin F (Set.range x)) (fun j => (v j : E)) := by
  let A := algebraicClosure F E
  let R := Algebra.adjoin F (Set.range x)
  apply (LinearIndependent.iff_fractionRing (R := R) (K := IntermediateField.adjoin F (Set.range x))).mp
  apply Fintype.linearIndependent_iff.mpr
  intro c hc j
  let p (i : J) := hx.repr (c i)
  let P : MvPolynomial T A := ∑ i, C (v i) * MvPolynomial.map (algebraMap F A) (p i)
  have hm (q : MvPolynomial T F) :
      (aeval x : MvPolynomial T A →ₐ[A] E) (MvPolynomial.map (algebraMap F A) q) = aeval x q := by
    simp [aeval_def,eval₂_map,← IsScalarTower.algebraMap_eq F A E]
  have hp : (aeval x : MvPolynomial T A →ₐ[A] E) P = 0 := by
    simp only [P,map_sum,map_mul,aeval_C,hm,p,hx.aeval_repr]
    change ∑ i, (v i : E) * (c i : E) = 0
    simpa only [mul_comm] using (show ∑ i, (c i : E) * (v i : E) = 0 from hc)
  have hzero : P = 0 := (algebraicIndependent_iff_injective_aeval.mp hx.algebraicClosure)
    (hp.trans (map_zero _).symm)
  have hj : p j = 0 := by
    ext t
    have hz := congrArg (MvPolynomial.coeff t) hzero
    simp only [P,MvPolynomial.coeff_sum,MvPolynomial.coeff_C_mul,MvPolynomial.coeff_map,
      MvPolynomial.coeff_zero] at hz
    have hh := Fintype.linearIndependent_iff.mp hv (fun i => (p i).coeff t)
      (by simpa only [Algebra.smul_def,mul_comm] using hz) j
    simpa using hh
  exact hx.aevalEquiv.symm.injective (hj.trans (map_zero _).symm)

/-- The relative algebraic closure inside a finitely generated field extension
is finite-dimensional over the base. -/
theorem finite_relative_closure (F E : Type*) [Field F] [Field E] [Algebra F E]
    [Algebra.EssFiniteType F E] : FiniteDimensional F (algebraicClosure F E) := by
  obtain ⟨T,x,hx⟩ := exists_isTranscendenceBasis' F E
  let D := IntermediateField.adjoin F (Set.range x)
  let : Algebra.IsAlgebraic D E := hx.isAlgebraic_field
  let : Algebra.EssFiniteType D E := .of_comp F D E
  let : FiniteDimensional D E := Algebra.finite_of_essFiniteType_of_isAlgebraic
  let A := algebraicClosure F E
  have h : Module.rank F A ≤ (finrank D E : Cardinal) := by
    apply rank_le
    intro s hs
    have hh := independent_over_transcendentals x hx.1 (fun j : s => (j.val : A)) hs
    simpa using hh.fintype_card_le_finrank
  let b := Module.Free.chooseBasis F A
  let := (b.nonempty_fintype_index_of_rank_lt_aleph0 (h.trans_lt Cardinal.natCast_lt_aleph0)).some
  exact Module.Finite.of_basis b

end OMA.Bugeaud32RoundFive

namespace OMA.Bugeaud32RoundFive
open Polynomial IntermediateField
open scoped Classical

/-- One algebraic generator works for every iterate of every algebraic member
of a finitely generated function field stable under the substitution. -/
theorem common_primitive_for_iterates {F E I : Type*} [Field F] [CharZero F] [Field E]
    [Algebra F E] [Finite I] (f : I → E) (ρ : F →+* F) (σ : E →+* E)
    (hσ : σ.comp (algebraMap F E) = (algebraMap F E).comp ρ)
    (hf : ∀ i, σ (f i) ∈ IntermediateField.adjoin F (Set.range f)) :
    ∃ θ ∈ IntermediateField.adjoin F (Set.range f), IsIntegral F θ ∧
      ∀ g ∈ IntermediateField.adjoin F (Set.range f), IsIntegral F g →
        ∀ n : ℕ, ∃ p : F[X], σ^[n] g = aeval θ p := by
  let L := IntermediateField.adjoin F (Set.range f)
  let : Algebra.EssFiniteType F L := essFiniteType_iff.mpr (fg_adjoin_of_finite (Set.finite_range f))
  let A := algebraicClosure F L
  let : FiniteDimensional F A := finite_relative_closure F L
  let b := Field.powerBasisOfFiniteOfSeparable F A
  let j := L.val.comp A.val
  have hmem {x : E} (hx : x ∈ L) : σ x ∈ L := by
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      exact hf i
    | algebraMap c => exact (DFunLike.congr_fun hσ c).symm ▸ L.algebraMap_mem _
    | add _ _ _ _ h₁ h₂ => rw [map_add]; exact L.add_mem h₁ h₂
    | inv _ _ h => rw [map_inv₀]; exact L.inv_mem h
    | mul _ _ _ _ h₁ h₂ => rw [map_mul]; exact L.mul_mem h₁ h₂
  have hint {x : E} (hx : IsIntegral F x) : IsIntegral F (σ x) := by
    obtain ⟨p,hp,h⟩ := hx
    refine ⟨p.map ρ,hp.map _,?_⟩
    rw [eval₂_map,← hσ,← hom_eval₂]
    exact (congrArg σ h).trans (map_zero _)
  refine ⟨j b.gen,(b.gen : L).prop,b.isIntegral_gen.map j,fun g hg h n => ?_⟩
  have hs : σ^[n] g ∈ L ∧ IsIntegral F (σ^[n] g) := by
    induction n with
    | zero => exact ⟨hg,h⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨hmem ih.1,hint ih.2⟩
  let t : L := ⟨_,hs.1⟩
  have hI : IsIntegral F t := (isIntegral_algHom_iff L.val L.val.injective).mp hs.2
  let y : A := ⟨t,mem_algebraicClosure_iff.mpr hI.isAlgebraic⟩
  obtain ⟨p,hp⟩ := b.exists_eq_aeval' y
  exact ⟨p,(congrArg j hp).trans (aeval_algHom_apply j b.gen p).symm⟩

end OMA.Bugeaud32RoundFive
namespace OMA.Bugeaud32RoundFive

open Filter Set Polynomial Bugeaud32RoundThree Bugeaud32RoundFour
open scoped Topology Classical unitInterval

end OMA.Bugeaud32RoundFive

namespace OMA.Bugeaud32RoundFive
open scoped Classical
end OMA.Bugeaud32RoundFive

namespace OMA.Bugeaud32RoundFive
open Bugeaud32RoundFour
open scoped Topology Classical unitInterval

end OMA.Bugeaud32RoundFive

namespace OMA.Bugeaud32RoundFive
open Bugeaud32RoundOne Bugeaud32RoundThree Bugeaud32RoundFour Polynomial Filter Metric
open scoped Topology Classical BigOperators

private theorem sample_joint {K σ U : Type} [Field K] [Fintype U] (ι : K →+* ℂ)
    (m : U → MvPolynomial σ K) {b : ℕ} (u : U → degreeLT K b) (y : σ → K) (w : K) :
    ι (MvPolynomial.eval₂ (evalRingHom w) y (sampleInput m u)) =
      jointEval ι (ι ∘ y) (ι w) (auxiliaryPolynomial m u) := by
  rw [← show (ι.comp (jointEval (RingHom.id K) y w)) = jointEval ι (ι ∘ y) (ι w) by
    simpa using jointEval_map ι (RingHom.id K) y w]
  rw [RingHom.comp_apply]
  apply congrArg ι
  change MvPolynomial.eval₂Hom (evalRingHom w) y (sampleInput m u) = _
  have hC : (MvPolynomial.eval₂Hom (RingHom.id K) y).comp MvPolynomial.C = RingHom.id _ := by ext; simp
  have he : (evalRingHom w).comp (Polynomial.C : K →+* K[X]) = RingHom.id _ := by ext; simp
  simp only [sampleInput,auxiliaryPolynomial,jointEval,coe_eval₂RingHom,map_sum,map_mul,
    Polynomial.eval₂_map,Polynomial.eval₂_C,MvPolynomial.eval₂Hom_C,MvPolynomial.coe_eval₂Hom,
    MvPolynomial.eval₂_map,he,hC,eval₂_id,coe_evalRingHom]

private theorem exponential_upper {C G : ℝ} (hG : 1 ≤ G) (d p k n : ℕ) :
    C * ((1/2 : ℝ)^p * G^(2*d))^(k^n) ≤
      Real.exp (Real.log (max 1 C) - (p*Real.log 2-(2*d:ℝ)*Real.log G)*(k:ℝ)^n) := by
  have hc : 0 < max 1 C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hp : 0 < G := lt_of_lt_of_le zero_lt_one hG
  have ht : 0 < (1/2 : ℝ)^p * G^(2*d) := by positivity
  apply le_trans (mul_le_mul_of_nonneg_right (le_max_right 1 C) (pow_nonneg ht.le _))
  apply le_of_eq
  conv_lhs => rw [← Real.exp_log hc,← Real.exp_log (pow_pos ht (k^n)),← Real.exp_add]
  congr 1
  rw [Real.log_pow,Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,one_div,Real.log_inv]
  push_cast
  ring

/-- The upper and lower estimates applied to one auxiliary input force the common
normalized Mahler form to vanish as a germ. The center samples can start at any
fixed later orbit index. -/
theorem normalized_form_zero {K L I : Type} [Field K] [NumberField K] [Field L] [Algebra L ℂ]
    [Fintype I] [DecidableEq I] (e : K →+* L) {k : ℕ} (hk : 2 ≤ k)
    (α : K) (hx : Function.Injective (fun n : ℕ => α ^ k ^ n))
    (D₀ : Matrix I I (RatFunc K)) (D : Matrix I I (RatFunc L))
    (C : Matrix I I K) (hC : IsUnit C) (ξ : ℂ) (v : ℂ → Matrix I I ℂ)
    (hrel : ∀ p ∈ orbitIdeal (e ∘ fun n : ℕ => α^k^n) (e.injective.comp hx)
        (fun n => (orbitProduct (fun l => α^k^l) D₀ n).map e), ∀ n : ℕ,
      MvPolynomial.eval₂Hom ((rationalGerm ξ).comp extendRat)
        (fun ij : I × I => Germ.ofFun fun z => v z ij.1 ij.2)
          ((transport k (by omega : 0 < k) D)^[n] p) = 0)
    (τ : I → K) (a : I → ℕ → ℕ) {B₀ : ℕ} (ha : ∀ j n, a j n ≤ B₀)
    (l : ℕ) (Y : ℕ → ℂ → Matrix I I ℂ)
    (hYeq : ∀ n z, Y n z = C.map ((algebraMap L ℂ).comp e) * (v z * diskProduct k D z n))
    (hξ : ξ = ((algebraMap L ℂ).comp e) (α^k^l))
    (hmat : ∀ n, Y n ξ = (orbitProduct (fun j => α^k^j) D₀ (n+l)).map ((algebraMap L ℂ).comp e))
    {G R : ℝ} (hG : 1 ≤ G) (hR : 0 < R) (H : ℂ → ℂ)
    (hH : AnalyticOnNhd ℂ H (ball ξ R)) (hz : H ξ = 0)
    (hY : ∀ n i j, AnalyticOnNhd ℂ (fun z => Y n z i j) (ball ξ R))
    (hscale : ∀ z ∈ ball ξ R, ‖z‖ ≤ 1/2)
    (hgrowth : ∀ n z, z ∈ ball ξ R → ∀ i j, ‖Y n z i j‖ ≤ G^(k^n))
    (hform : ∀ n z, z ∈ ball ξ R → dotProduct (fun i => ((algebraMap L ℂ).comp e) (τ i))
      ((Y n z).mulVec (fun j => series (a j) (z^k^n))) = H z) :
    ∀ᶠ z in 𝓝 ξ, H z = 0 := by
  by_contra hn
  let ι := (algebraMap L ℂ).comp e
  let s := Fintype.card (I × I)
  let A := (2*s+1)^s
  obtain ⟨B,hB,haux⟩ := orbit_auxiliary e hk α hx D₀ D C hC ξ v hrel (formalDigitForm τ a)
    (formalDigitForm_degree τ a)
  let B' := B*(k:ℝ)^l
  have hB' : 0 ≤ B' := by dsimp [B']; positivity
  have hlog := Real.log_nonneg hG
  obtain ⟨d,hd⟩ := auxiliary_degree_choice (A := A) (by dsimp [A]; positivity) (Real.log_pos (by norm_num : 1 < (2:ℝ)))
    (B := B'+2*Real.log G) (by positivity)
  obtain ⟨b,hs,hh⟩ := (hd.and (haux d)).exists
  let p := ((d+1)*(b+1))/(2*A)
  change (B'+2*Real.log G)*((d:ℝ)+b) < Real.log 2 * p at hs
  obtain ⟨_,m,u,j,hm,hprev,⟨c,hlo⟩,ht⟩ := hh
  obtain ⟨M,_,hup⟩ := boundary_input_bound ι τ a ha (by omega : 0 < k) hR (by norm_num) (le_refl (1/2 : ℝ)) hG
    Y H hH hn hz hY hscale hgrowth hform m hm u j hprev (p := p) (fun n => by
      simpa only [hYeq] using ht n)
  let P := sampleInput m (u j)
  let x (n : ℕ) := α^k^n
  let V (n : ℕ) := ι (polynomialSamples x (orbitProduct x D₀) P (n+l))
  have he (n : ℕ) : V n = jointEval ι (fun ij : I × I => Y n ξ ij.1 ij.2) (ξ^k^n)
      (auxiliaryPolynomial m (u j)) := by
    rw [hmat]
    have hx' : ξ^k^n = ι (x (n+l)) := by
      rw [hξ, ← map_pow,← pow_mul]
      simp [x,pow_add,Nat.mul_comm,ι]
    rw [hx']
    exact sample_joint .. 
  have h₁ : ∃ᶠ n in atTop, Real.exp (-(c+B'*((d:ℝ)+b)*(k:ℝ)^n)) ≤ ‖V n‖ := by
    rw [← map_add_atTop_eq_nat l] at hlo
    have h := frequently_map.mp hlo
    apply h.mono
    intro n h
    convert h using 3
    simp [B',pow_add]
    ring
  apply incompatible_orbit_bounds (by omega : 1 < k)
    (u := B'*((d:ℝ)+b)) (v := p*Real.log 2-(2*d:ℝ)*Real.log G)
    (by nlinarith [mul_nonneg (Nat.cast_nonneg b : 0 ≤ (b:ℝ)) hlog]) (fun n => ‖V n‖) h₁
  exact Eventually.of_forall fun n => by rw [he]; exact (hup n).trans (exponential_upper hG d p k n)

end OMA.Bugeaud32RoundFive

namespace OMA.Bugeaud32RoundFive
open Bugeaud32RoundOne Bugeaud32RoundThree Bugeaud32RoundFour Polynomial Filter Metric
open scoped Topology Classical BigOperators

variable {I K : Type} [Field K] [Algebra K ℂ] [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
private theorem analytic_matrix_product (A B : ℂ → Matrix I I ℂ) (z : ℂ)
    (ha : ∀ i j, AnalyticAt ℂ (fun t => A t i j) z)
    (hb : ∀ i j, AnalyticAt ℂ (fun t => B t i j) z) (i j : I) :
    AnalyticAt ℂ (fun t => (A t * B t) i j) z :=
  Finset.analyticAt_fun_sum _ fun l _ => (ha i l).mul (hb l j)

/-- Starting at any sufficiently small nonzero center, one disk works for
every iterate. Both the exponential growth constant and the disk are chosen
before the auxiliary degrees. -/
theorem normalized_disk (D : Matrix I I (RatFunc K)) {k : ℕ} (hk : 2 ≤ k)
    (a : I → ℕ → ℕ) {B : ℕ} (ha : ∀ i n, a i n ≤ B)
    {r : ℝ} (hr : 0 < r)
    (hstep : ∀ z : ℂ, z ≠ 0 → ‖z‖ < r → ∀ n,
      (diskProduct k D z n).mulVec (fun i => series (a i) (z^k^n)) = fun i => series (a i) z) :
    ∃ ρ > (0 : ℝ), ∀ ξ : ℂ, ξ ≠ 0 → ‖ξ‖ < ρ →
      ∀ (M : ℂ → Matrix I I ℂ), (∀ i j, AnalyticAt ℂ (fun z => M z i j) ξ) → ∀ τ : I → ℂ,
        let Y (n : ℕ) (z : ℂ) := M z * diskProduct k D z n
        let H (z : ℂ) := dotProduct τ ((M z).mulVec (fun j => series (a j) z))
        ∃ R > (0 : ℝ), ∃ G ≥ (1 : ℝ), AnalyticOnNhd ℂ H (ball ξ R) ∧
          (∀ n i j, AnalyticOnNhd ℂ (fun z => Y n z i j) (ball ξ R)) ∧
          (∀ z ∈ ball ξ R, ‖z‖ ≤ 1/2) ∧
          (∀ n z, z ∈ ball ξ R → ∀ i j, ‖Y n z i j‖ ≤ G^(k^n)) ∧
          (∀ n z, z ∈ ball ξ R → dotProduct τ ((Y n z).mulVec (fun j => series (a j) (z^k^n))) = H z) := by
  obtain ⟨h,ε,hε,hprod⟩ := diskProduct_growth D hk
  let ρ := min (min ε r) (1/2)
  have hρ : 0 < ρ := lt_min (lt_min hε.1 hr) (by norm_num)
  refine ⟨ρ,hρ,fun ξ hξ hsmall M hM τ => ?_⟩
  let C := 1+∑ i, ∑ j, ‖M ξ i j‖
  have hC : 0 < C := by dsimp [C]; positivity
  have hentry (i j : I) : ‖M ξ i j‖ < C := by
    have h₁ := Finset.single_le_sum (s := Finset.univ) (f := fun l => ‖M ξ i l‖) (fun l _ => norm_nonneg _) (Finset.mem_univ j)
    have h₂ := Finset.single_le_sum (s := Finset.univ) (f := fun t => ∑ l, ‖M ξ t l‖) (fun t _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i)
    dsimp [C]; linarith
  have good : ∀ᶠ z in 𝓝 ξ, ‖ξ‖/2 < ‖z‖ ∧ ‖z‖ < ρ ∧
      ∀ i j, AnalyticAt ℂ (fun w => M w i j) z ∧ ‖M z i j‖ < C := by
    apply Filter.Eventually.and (continuous_norm.continuousAt.eventually_const_lt (by linarith [norm_pos_iff.mpr hξ]))
    apply Filter.Eventually.and (continuous_norm.continuousAt.eventually_lt_const hsmall)
    exact eventually_all.mpr fun i => eventually_all.mpr fun j => (hM i j).eventually_analyticAt.and
      ((hM i j).continuousAt.norm.eventually_lt_const (hentry i j))
  obtain ⟨R,hR,hball⟩ := Metric.eventually_nhds_iff.mp good
  let L := max 1 (Fintype.card I * C)
  let T := max 1 ((‖ξ‖/2)⁻¹^h)
  let G := L*T
  have hL : 1 ≤ L := le_max_left .. 
  have hT : 1 ≤ T := le_max_left ..
  have hg : 1 ≤ G := one_le_mul_of_one_le_of_one_le hL hT
  have hρ₁ : ρ ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
  have hρ₂ : ρ ≤ r := (min_le_left _ _).trans (min_le_right _ _)
  have hρ₃ : ρ ≤ 1/2 := min_le_right _ _
  have hb {z : ℂ} (hz : z ∈ ball ξ R) := hball (y := z) (mem_ball.mp hz)
  have hne {z : ℂ} (hz : z ∈ ball ξ R) : z ≠ 0 := norm_pos_iff.mp (lt_trans (by positivity) (hb hz).1)
  have hp {z : ℂ} (hz : z ∈ ball ξ R) := hprod z (hne hz) ((hb hz).2.1.trans_le hρ₁)
  refine ⟨R,hR,G,hg,?_,?_,fun _ hz => (hb hz).2.1.le.trans hρ₃,?_,?_⟩
  · intro z hz
    apply Finset.analyticAt_fun_sum
    intro i _
    apply analyticAt_const.mul
    apply Finset.analyticAt_fun_sum
    intro j _
    exact ((hb hz).2.2 i j).1.mul (analytic_series (ha j) z (by
      rw [mem_ball_zero_iff]; exact (hb hz).2.1.trans (by linarith)))
  · intro n i j z hz
    exact analytic_matrix_product _ _ z (fun i j => ((hb hz).2.2 i j).1) (fun i j => (hp hz n i j).1) i j
  · intro n z hz i j
    have hpos : 0 < ‖ξ‖/2 := by positivity
    have hh (l : I) : ‖diskProduct k D z n l j‖ ≤ T^(k^n) := by
      apply (hp hz n l j).2.trans
      rw [pow_mul]
      apply pow_le_pow_left₀ (by positivity)
      exact (pow_le_pow_left₀ (by positivity) (inv_anti₀ hpos (hb hz).1.le) h).trans (le_max_right ..)
    calc
      _ ≤ ∑ l, ‖M z i l * diskProduct k D z n l j‖ := norm_sum_le _ _
      _ ≤ ∑ _ : I, C*T^(k^n) := Finset.sum_le_sum fun l _ => by
        rw [norm_mul]
        exact mul_le_mul ((hb hz).2.2 i l).2.le (hh l) (norm_nonneg _) hC.le
      _ = (Fintype.card I * C) * T^(k^n) := by simp [mul_assoc]
      _ ≤ G^(k^n) := by
        rw [show G = L*T from rfl,mul_pow]
        exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_self_pow₀ hL (pow_pos (by omega : 0 < k) n).ne'))
          (pow_nonneg (zero_le_one.trans hT) _)
  · intro n z hz
    rw [← Matrix.mulVec_mulVec,hstep z (hne hz) ((hb hz).2.1.trans_le hρ₂)]

end OMA.Bugeaud32RoundFive

namespace OMA.Bugeaud32RoundFive
open Polynomial Bugeaud32RoundThree Bugeaud32RoundFour
open scoped BigOperators Classical

variable {F K L I : Type} [Field F] [Field K] [Field L]

noncomputable def liftRat (e : F →+* K) : RatFunc F →+* RatFunc K :=
  RatFunc.mapRingHom (mapRingHom e)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (Polynomial.map_injective _ e.injective))

theorem liftRat_fraction (e : F →+* K) (r : RatFunc F) :
    (liftRat e r).num = r.num.map e ∧ (liftRat e r).denom = r.denom.map e := by
  let s := liftRat e r
  let P := r.num.map e
  let Q := r.denom.map e
  have hQ : Q.Monic := r.monic_denom.map e
  have h : s = algebraMap K[X] (RatFunc K) P / algebraMap K[X] (RatFunc K) Q := by
    unfold s liftRat
    exact RatFunc.map_apply _ (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (Polynomial.map_injective _ e.injective)) _
  have hx := (RatFunc.num_mul_eq_mul_denom_iff hQ.ne_zero).mpr h
  have h₁ : s.denom ∣ Q := (RatFunc.denom_dvd hQ.ne_zero).mpr ⟨P,h⟩
  have hc : IsCoprime Q P := r.isCoprime_num_denom.symm.map (mapRingHom e)
  have h₂ : Q ∣ s.denom := hc.dvd_of_dvd_mul_left (hx ▸ dvd_mul_left _ _)
  have hd := eq_of_monic_of_associated s.monic_denom hQ (associated_of_dvd_dvd h₁ h₂)
  refine ⟨?_,hd⟩
  rw [hd] at hx
  exact mul_right_cancel₀ hQ.ne_zero hx

theorem liftRat_eval (e : F →+* K) (j : K →+* L) (r : RatFunc F) (z : L) :
    (liftRat e r).eval j z = r.eval (j.comp e) z := by
  simp [RatFunc.eval,(liftRat_fraction e r).1,(liftRat_fraction e r).2,eval₂_map]

theorem orbitProduct_change (e : F →+* K) [Fintype I] [DecidableEq I]
    (D : Matrix I I (RatFunc F)) (x : ℕ → F) (n : ℕ) :
    orbitProduct (e ∘ x) (D.map (liftRat e)) n = e.mapMatrix (orbitProduct x D n) := by
  induction n with
  | zero => simp [orbitProduct]
  | succ n ih =>
    rw [orbitProduct,orbitProduct,ih,map_mul]
    congr 1
    ext i j
    change (liftRat e (D i j)).eval (RingHom.id K) (e (x n)) = e ((D i j).eval (RingHom.id F) (x n))
    rw [liftRat_eval]
    simp [RatFunc.eval,eval₂_at_apply]

theorem diskProduct_change (e : F →+* K) [Algebra F ℂ] [Algebra K ℂ]
    (hc : (algebraMap K ℂ).comp e = algebraMap F ℂ)
    [Fintype I] [DecidableEq I] (D : Matrix I I (RatFunc F)) (k n : ℕ) (z : ℂ) :
    diskProduct k (D.map (liftRat e)) z n = diskProduct k D z n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [diskProduct,diskProduct,ih]
    congr 1
    ext i j
    exact (liftRat_eval e (algebraMap K ℂ) _ _).trans (by rw [hc]; rfl)

end OMA.Bugeaud32RoundFive

namespace OMA.Bugeaud32RoundFive
open Bugeaud32RoundOne Bugeaud32RoundThree Bugeaud32RoundFour Polynomial Filter Metric
open scoped Topology Classical BigOperators

/-- Meromorphic germs inside the ring of all punctured-neighborhood germs. -/
def meroRing (ξ : ℂ) : Subring (PuncturedGerm ξ) where
  carrier := {u | ∃ f : ℂ → ℂ, MeromorphicAt f ξ ∧ Germ.ofFun f = u}
  zero_mem' := ⟨_,MeromorphicAt.const 0 ξ,rfl⟩
  one_mem' := ⟨_,MeromorphicAt.const 1 ξ,rfl⟩
  add_mem' := by rintro _ _ ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩; exact ⟨_,hf.add hg,rfl⟩
  mul_mem' := by rintro _ _ ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩; exact ⟨_,hf.mul hg,rfl⟩
  neg_mem' := by rintro _ ⟨f,hf,rfl⟩; exact ⟨_,hf.neg,rfl⟩

abbrev Mero (ξ : ℂ) := ↥(meroRing ξ)

noncomputable instance meroField (ξ : ℂ) : Field (Mero ξ) := Field.ofIsUnitOrEqZero fun u => by
  obtain ⟨f,hf,he⟩ := u.prop
  rcases hf.eventually_eq_zero_or_eventually_ne_zero with h|h
  · right
    exact Subtype.ext (he.symm.trans (Germ.coe_eq.mpr h))
  · left
    refine isUnit_iff_exists_inv.mpr ⟨⟨Germ.ofFun f⁻¹,_,hf.inv,rfl⟩,Subtype.ext ?_⟩
    change u.val * Germ.ofFun f⁻¹ = 1
    rw [← he]
    exact Germ.coe_eq.mpr (h.mono fun z hz => mul_inv_cancel₀ hz)

noncomputable def meroOf {ξ : ℂ} (f : ℂ → ℂ) (hf : MeromorphicAt f ξ) : Mero ξ :=
  ⟨Germ.ofFun f,f,hf,rfl⟩

private theorem meromorphic_rat (r : RatFunc ℂ) (z : ℂ) :
    MeromorphicAt (fun t => r.eval (RingHom.id ℂ) t) z := by
  simp only [RatFunc.eval,Polynomial.eval₂_id]
  exact (r.num.differentiable.analyticAt z).meromorphicAt.div (r.denom.differentiable.analyticAt z).meromorphicAt

noncomputable def rationalMero (ξ : ℂ) : RatFunc ℂ →+* Mero ξ :=
  (rationalGerm ξ).codRestrict _ fun r => ⟨_,meromorphic_rat r ξ,rfl⟩

noncomputable instance meroAlgebra (ξ : ℂ) : Algebra (RatFunc ℂ) (Mero ξ) :=
  (rationalMero ξ).toAlgebra

private theorem tendsto_pow_origin {k : ℕ} (hk : 0 < k) :
    Tendsto (fun z : ℂ => z^k) (𝓝[≠] 0) (𝓝[≠] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have h : ContinuousAt (fun z : ℂ => z^k) 0 := by fun_prop
    simpa [zero_pow hk.ne'] using h.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with z hz using pow_ne_zero k hz

private noncomputable def composePower (k : ℕ) (hk : 0 < k) : PuncturedGerm 0 →+* PuncturedGerm 0 where
  toFun u := u.compTendsto (fun z => z^k) (tendsto_pow_origin hk)
  map_one' := rfl
  map_zero' := rfl
  map_add' u v := Germ.inductionOn₂ u v fun _ _ => rfl
  map_mul' u v := Germ.inductionOn₂ u v fun _ _ => rfl

/-- Power substitution as a field endomorphism of the meromorphic germs at zero. -/
noncomputable def meroPower (k : ℕ) (hk : 0 < k) : Mero 0 →+* Mero 0 :=
  ((composePower k hk).comp (meroRing 0).subtype).codRestrict _ fun u => by
    obtain ⟨f,hf,he⟩ := u.prop
    refine ⟨f ∘ (fun z => z^k),?_,?_⟩
    · apply MeromorphicAt.comp_analyticAt _ (analyticAt_id.pow k)
      simpa [zero_pow hk.ne'] using hf
    · change _ = composePower k hk u.val
      rw [← he]
      rfl

theorem meroPower_rational (k : ℕ) (hk : 0 < k) :
    (meroPower k hk).comp (rationalMero 0) = (rationalMero 0).comp (powerSub k hk) := by
  apply IsLocalization.ringHom_ext (nonZeroDivisors ℂ[X])
  apply RingHom.ext
  intro p
  simp only [RingHom.comp_apply]
  have he : powerSub k hk (algebraMap ℂ[X] (RatFunc ℂ) p) =
      algebraMap ℂ[X] (RatFunc ℂ) (expand ℂ k p) := by
    unfold powerSub
    simp only [RatFunc.coe_mapRingHom_eq_coe_map]
    simpa using RatFunc.map_apply_div (expand ℂ k).toRingHom
      (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (expand_injective hk)) p 1
  rw [he]
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  exact .of_forall fun z => by
    change (RatFunc.eval _ (z^k) (algebraMap ℂ[X] (RatFunc ℂ) p)) =
      (RatFunc.eval _ z (algebraMap ℂ[X] (RatFunc ℂ) (expand ℂ k p)))
    simp [RatFunc.eval_algebraMap,expand_eval]

/-- A bounded digit series as an element of the field of meromorphic germs. -/
noncomputable def seriesMero (a : ℕ → ℕ) {B : ℕ} (ha : ∀ n, a n ≤ B) : Mero 0 :=
  meroOf (series a) ((analytic_series ha) 0 (mem_ball_self one_pos)).meromorphicAt

end OMA.Bugeaud32RoundFive

namespace OMA.Bugeaud32RoundFive
open Bugeaud32RoundOne Bugeaud32RoundTwo Bugeaud32RoundThree Bugeaud32RoundFour
open Polynomial Filter Metric
open scoped Classical Topology BigOperators
variable {I : Type} [Fintype I] [DecidableEq I]

omit [Fintype I] [DecidableEq I] in
private theorem ideal_congr {K : Type} [Field K] {x y : ℕ → K} (h : x = y) (hx : Function.Injective x)
    (hy : Function.Injective y) {A B : ℕ → Matrix I I K} (he : A = B) :
    orbitIdeal x hx A = orbitIdeal y hy B := by subst y; subst B; rfl

/-- A relation at the original rational sample yields a vanishing analytic form
at every sufficiently late center. Its matrix is invertible at the center and
all of its variable entries satisfy monic equations over the rational functions. -/
theorem relation_at_late_centers (D : Matrix I I (RatFunc ℚ)) (hu : IsUnit D)
    {k B : ℕ} (hk : 2 ≤ k) (a : I → ℕ → ℕ) (ha : ∀ i n, a i n ≤ B)
    {β : ℚ} (hp : 0 < β) (hb : β < 1)
    (hstep : ∀ i (z : ℂ), ‖z‖ < 1 → aeval z (rowDen (D i)) * series (a i) z =
      ∑ j, aeval z (rowNum (D i) j) * series (a j) (z^k))
    (hreg : ∀ n i j, (D i j).denom.eval (orbit β k n) ≠ 0 ∧ (D⁻¹ i j).denom.eval (orbit β k n) ≠ 0)
    (τ : I → Qbar) (hτ : dotProduct (fun i => (τ i : ℂ)) (fun j => series (a j) β) = 0) :
    ∀ᶠ l : ℕ in atTop, let ξ := (orbit β k l : ℂ)
      ∃ (C : Matrix I I ℂ) (v : ℂ → Matrix I I ℂ), IsUnit C ∧ IsUnit (v ξ) ∧
        (∀ i j, AnalyticAt ℂ (fun z => v z i j) ξ ∧
          ∃ q : (RatFunc ℂ)[X], q.Monic ∧
            q.eval₂ (rationalGerm ξ) (Germ.ofFun fun z => v z i j) = 0) ∧
        ∀ᶠ z in 𝓝 ξ, dotProduct (fun i => (τ i : ℂ)) ((C * v z).mulVec (fun i => series (a i) z)) = 0 := by
  let q := algebraMap ℚ Qbar
  let x := orbit β k
  let y := q ∘ x
  let D' := D.map (liftRat q)
  have hx : Function.Injective x := orbit_injective hp hb hk
  have hy := q.injective.comp hx
  have hy' (n : ℕ) : y (n+1) = y n ^ k := by simp [y,x,orbit,pow_succ,pow_mul]
  have hk' : 0 < k := by omega
  have hd' : IsUnit D' := hu.map (liftRat q).mapMatrix
  have hi : D'⁻¹ = D⁻¹.map (liftRat q) := by
    apply Matrix.inv_eq_right_inv
    exact (map_mul (liftRat q).mapMatrix D D⁻¹).symm.trans ((congrArg (liftRat q).mapMatrix
      (Matrix.mul_nonsing_inv D (D.isUnit_iff_isUnit_det.mp hu))).trans (map_one _))
  have hden (r : RatFunc ℚ) (n : ℕ) : (liftRat q r).denom.eval (y n) = q (r.denom.eval (x n)) := by
    rw [(liftRat_fraction q r).2,eval_map]
    exact eval₂_at_apply q (x n)
  have hreg' (n i j) : (D' i j).denom.eval (y n) ≠ 0 ∧ (D'⁻¹ i j).denom.eval (y n) ≠ 0 := by
    rw [hi]
    exact ⟨(hden _ _).trans_ne ((map_ne_zero q).mpr (hreg n i j).1),
      (hden _ _).trans_ne ((map_ne_zero q).mpr (hreg n i j).2)⟩
  have hcast : (algebraMap Qbar ℂ).comp q = algebraMap ℚ ℂ := Subsingleton.elim _ _
  have hξc (n) : (y n : ℂ) = (x n : ℂ) := DFunLike.congr_fun hcast (x n)
  obtain ⟨r,hr,hs⟩ := diskProduct_series a D hk' hstep
  obtain ⟨ρ,hρ,hDisk⟩ := normalized_disk D' hk a ha hr.1 (fun z hn hr n => by
    rw [show diskProduct k D' z n = _ from diskProduct_change q hcast D k n z]
    exact hs z hn hr n)
  have hβ : ‖(β : ℂ)‖ < 1 := by
    rw [← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by exact_mod_cast hp)]
    exact_mod_cast hb
  have ht : Tendsto (fun n => (x n : ℂ)) atTop (𝓝 0) := by
    simpa [x,orbit,Function.comp_def] using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hβ).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by omega : 1 < k))
  filter_upwards [normalization_with_germs hy hk' hy' D' hd' τ hreg',ht.eventually (ball_mem_nhds 0 hρ)] with l hl hsmall
  obtain ⟨L,hL,U,C,v,_,hτL,hU,hC,hUv,hv,hva,hrel,hprod⟩ := hl
  let : FiniteDimensional ℚ L := hL
  let : NumberField L := NumberField.of_module_finite ℚ L
  let e := (IntermediateField.inclusion (le_algebraicClosure ℚ ℂ L)).toRingHom
  let ι := (algebraMap Qbar ℂ).comp e
  let α : L := β
  let b (i : I) : L := ⟨_,hτL i⟩
  let ξ := (x l : ℂ)
  have heξ : (y l : ℂ) = ξ := hξc l
  rw [heξ] at hv hUv hva hrel
  let W := D.map (liftRat (algebraMap ℚ L))
  let αs (n : ℕ) := α^k^n
  have hαs : αs = (algebraMap ℚ L) ∘ x := by funext n; simp [αs,α,x,orbit]
  have hαi : Function.Injective αs := hαs ▸ (algebraMap ℚ L).injective.comp hx
  have hmap : e.comp (algebraMap ℚ L) = q := Subsingleton.elim _ _
  have heq : e ∘ αs = y := by funext n; rw [hαs]; exact DFunLike.congr_fun hmap (x n)
  have hA (n) : (orbitProduct αs W n).map e = orbitProduct y D' n := by
    rw [hαs,show orbitProduct _ W n = _ from orbitProduct_change (algebraMap ℚ L) D x n,
      show orbitProduct y D' n = _ from orbitProduct_change q D x n]
    funext i j
    exact DFunLike.congr_fun hmap _
  have hξ : ξ ≠ 0 := by dsimp [ξ,x,orbit]; exact_mod_cast (pow_ne_zero _ hp.ne')
  let M (z : ℂ) := L.val.mapMatrix C * v z
  have hM : ∀ i j, AnalyticAt ℂ (fun z => M z i j) ξ :=
    fun i j => Finset.analyticAt_fun_sum _ fun s _ => analyticAt_const.mul (hv s j)
  obtain ⟨R,hR,G,hG,hH,hY,hscale,hgrowth,hform⟩ := hDisk ξ hξ (by simpa [ξ] using hsmall) M hM (fun i => (τ i : ℂ))
  let Y (n : ℕ) (z : ℂ) := M z * diskProduct k D' z n
  have hcent (n : ℕ) : Y n ξ = (orbitProduct αs W (n+l)).map ι := by
    have h := hprod n
    rw [hξc] at h
    change M ξ * diskProduct k D' ξ n = _
    rw [show M ξ * diskProduct k D' ξ n = _ from h]
    rw [show (orbitProduct αs W (n+l)).map ι =
      (algebraMap Qbar ℂ).mapMatrix ((orbitProduct αs W (n+l)).map e) from rfl,hA,Nat.add_comm n l]
  have hz : dotProduct (fun i => (τ i : ℂ)) ((M ξ).mulVec (fun j => series (a j) ξ)) = 0 := by
    have h := hcent 0
    simp [Y,diskProduct] at h
    rw [h,show (orbitProduct αs W l).map ι =
      (algebraMap Qbar ℂ).mapMatrix ((orbitProduct αs W l).map e) from rfl,hA,
      show orbitProduct y D' l = _ from orbitProduct_change q D x l]
    exact disk_orbit_relation a D hk hp hb hstep (fun n i j => (hreg n i j).1) _ hτ l
  refine ⟨L.val.mapMatrix C,v,hC.map L.val.mapMatrix,?_,?_,?_⟩
  · change IsUnit (v ξ)
    rw [← hUv]
    exact hU.map L.val.mapMatrix
  · intro i j
    obtain ⟨p,hp,hp'⟩ := hva i j
    exact ⟨hv i j,p.map extendRat,hp.map _,by rw [eval₂_map]; exact hp'⟩
  · apply normalized_form_zero e hk α hαi W D' C hC ξ v (fun p hp n => by
      apply hrel p _ n
      exact (ideal_congr heq (e.injective.comp hαi) hy (funext hA)) ▸ hp) b a ha l Y (fun _ _ => Matrix.mul_assoc ..)
      ((hξc l).symm.trans (congrArg (algebraMap Qbar ℂ) (congrFun heq l).symm))
      hcent hG hR _ hH hz hY hscale hgrowth hform

end OMA.Bugeaud32RoundFive

namespace OMA.Bugeaud32RoundFive
open Bugeaud32RoundOne Bugeaud32RoundTwo Bugeaud32RoundThree Bugeaud32RoundFour
open Polynomial Filter Metric IntermediateField
open scoped Classical Topology BigOperators

/-- The bounded series in the actual rational-coefficient system generate a
subfield of meromorphic germs stable under substitution. Its relative algebraic
closure has a common primitive element for every substituted algebraic member. -/
theorem disk_field_iterates {I : Type} [Fintype I] [DecidableEq I] (D : Matrix I I (RatFunc ℚ))
    (hu : IsUnit D) {k B : ℕ} (hk : 0 < k) (a : I → ℕ → ℕ) (ha : ∀ i n, a i n ≤ B)
    (hs : ∀ i (z : ℂ), ‖z‖ < 1 → aeval z (rowDen (D i)) * series (a i) z =
      ∑ j, aeval z (rowNum (D i) j) * series (a j) (z^k)) :
    let f (j : I) := seriesMero (a j) (ha j)
    let L := IntermediateField.adjoin (RatFunc ℂ) (Set.range f)
    ∃ θ ∈ L, IsIntegral (RatFunc ℂ) θ ∧ ∀ g ∈ L, IsIntegral (RatFunc ℂ) g →
      ∀ n : ℕ, ∃ p : (RatFunc ℂ)[X], (meroPower k hk)^[n] g = aeval θ p := by
  let f (j : I) := seriesMero (a j) (ha j)
  let L := IntermediateField.adjoin (RatFunc ℂ) (Set.range f)
  let ι := liftRat (algebraMap ℚ ℂ)
  let A := D.map ι
  let j := algebraMap (RatFunc ℂ) (Mero 0)
  let σ := meroPower k hk
  have hA : IsUnit A := hu.map ι.mapMatrix
  have hAJ : (A⁻¹.map j) * (A.map j) = 1 :=
    (map_mul j.mapMatrix A⁻¹ A).symm.trans ((congrArg j.mapMatrix (Matrix.nonsing_inv_mul A
      (A.isUnit_iff_isUnit_det.mp hA))).trans (map_one _))
  obtain ⟨r,hr,hiter⟩ := diskProduct_series a D hk hs
  have hsys : (A.map j).mulVec (σ ∘ f) = f := by
    funext i
    apply Subtype.ext
    let g := Germ.coeRingHom (𝓝[≠] (0 : ℂ)) (R := ℂ)
    change (meroRing 0).subtype (∑ l, j (A i l) * σ (f l)) = g (series (a i))
    rw [map_sum]
    simp only [map_mul]
    change (∑ l, g (fun z => (A i l).eval (RingHom.id ℂ) z) * g (fun z => series (a l) (z^k))) = _
    simp_rw [← map_mul,← map_sum]
    apply Germ.coe_eq.mpr
    filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (0:ℂ) hr.1),self_mem_nhdsWithin] with z hzr hn
    have he := congrFun (hiter z hn (by simpa using hzr) 1) i
    simp only [diskProduct,pow_zero,pow_one,one_mul, Matrix.mulVec,dotProduct,Matrix.map_apply] at he
    simpa only [Finset.sum_apply,Pi.mul_apply,A,Matrix.map_apply,ι,liftRat_eval,RingHom.id_comp] using he
  apply common_primitive_for_iterates f (powerSub k hk) σ (meroPower_rational k hk)
  intro i
  have h : (A⁻¹.map j).mulVec f = σ ∘ f := by rw [← hsys,Matrix.mulVec_mulVec,hAJ,Matrix.one_mulVec,hsys]
  change (σ ∘ f) i ∈ L
  rw [← h]
  exact L.sum_mem fun t _ => L.mul_mem (L.algebraMap_mem _) (subset_adjoin _ _ (Set.mem_range_self t))

end OMA.Bugeaud32RoundFive

namespace OMA.Bugeaud32RoundFive
open Bugeaud32RoundOne Bugeaud32RoundTwo Bugeaud32RoundThree Bugeaud32RoundFour
open Polynomial Filter Metric
open scoped Classical Topology BigOperators Matrix

private theorem disk_zero_of_germ (f : diskSeries) {ξ : ℂ} (hξ : ‖ξ‖ < 1/2)
    (h : ∀ᶠ z in 𝓝[≠] ξ, (∑' n, PowerSeries.coeff n f.val * z^n) = 0) : f = 0 := by
  let c (n : ℕ) := PowerSeries.coeff n f.val
  let p := FormalMultilinearSeries.ofScalars ℂ c
  let r : NNReal := 1/2
  have hsum : Summable (fun n => ‖c n * (1/2 : ℂ)^n‖) := f.prop
  have hr : (r : ENNReal) ≤ p.radius := by
    apply p.le_radius_of_summable_norm
    simpa [p,r,FormalMultilinearSeries.ofScalars_norm,norm_mul,norm_pow] using hsum
  have hp := (p.hasFPowerSeriesOnBall (lt_of_lt_of_le (by norm_num [r] : (0:ENNReal) < r) hr)).mono
    (by norm_num [r] : (0 : ENNReal) < r) hr
  have han : AnalyticOnNhd ℂ p.sum (ball 0 (1/2)) := fun z hz => hp.analyticAt_of_mem
    (by change z ∈ eball (0 : ℂ) (r : ENNReal); rw [eball_coe]; exact hz)
  have hh : ∀ᶠ z in 𝓝[≠] ξ, p.sum z = 0 := by
    filter_upwards [h] with z hz
    exact (FormalMultilinearSeries.ofScalars_sum_eq c z).trans hz
  have hzh := han.eqOn_zero_of_preconnected_of_frequently_eq_zero (convex_ball _ _).isPreconnected
    (by simpa using hξ : ξ ∈ ball 0 (1/2)) hh.frequently
  have he : p = 0 := hp.hasFPowerSeriesAt.eq_zero_of_eventually
    (by filter_upwards [ball_mem_nhds (0:ℂ) (by norm_num : (0:ℝ) < 1/2)] with z hz using hzh hz)
  have hcoef := FormalMultilinearSeries.ofScalars_series_injective ℂ ℂ
    (he.trans (FormalMultilinearSeries.ofScalars_series_eq_zero_of_scalar_zero ℂ ℂ).symm)
  apply Subtype.ext
  apply PowerSeries.ext
  intro n
  simpa using congrFun hcoef n

noncomputable def localSeries {ξ : ℂ} (hξ : ‖ξ‖ < 1) (a : ℕ → ℕ) {B : ℕ} (ha : ∀ n, a n ≤ B) :
    Mero ξ := meroOf (series a) ((analytic_series ha) ξ (by simpa using hξ)).meromorphicAt

/-- The independence hypothesis on the Taylor coefficients gives independence
over the rational function field at each sufficiently small center. -/
theorem local_series_independent {I : Type} [Fintype I] (a : I → ℕ → ℕ) {B : ℕ}
    (ha : ∀ i n, a i n ≤ B) (hind : ∀ (M : ℕ) (w : I × Fin (M + 1) → ℂ),
      ∑ j, PowerSeries.C (w j) * PowerSeries.map (algebraMap ℚ ℂ)
        (shiftedSeries (a j.1) j.2.val) = 0 → ∀ j, w j = 0)
    {ξ : ℂ} (hξ : ‖ξ‖ < 1/2) :
    LinearIndependent (RatFunc ℂ) (fun i => localSeries (by linarith : ‖ξ‖ < 1) (a i) (ha i)) := by
  let ι := (rationalMero ξ).comp (algebraMap ℂ[X] (RatFunc ℂ))
  let := ι.toAlgebra
  let : IsScalarTower ℂ[X] (RatFunc ℂ) (Mero ξ) := IsScalarTower.of_algebraMap_eq' rfl
  apply (LinearIndependent.iff_fractionRing (R := ℂ[X]) (K := RatFunc ℂ)).mp
  apply Fintype.linearIndependent_iff.mpr
  intro P hP i
  let g := Germ.coeRingHom (𝓝[≠] ξ) (R := ℂ)
  have hg := congrArg (meroRing ξ).subtype hP
  simp only [map_sum,Algebra.smul_def,map_mul,map_zero] at hg
  have hpol (p : ℂ[X]) : (meroRing ξ).subtype (ι p) = g (fun z => p.eval z) := by
    apply Germ.coe_eq.mpr
    exact .of_forall fun z => by simp [RatFunc.eval_algebraMap]
  change (∑ j, (meroRing ξ).subtype (ι (P j)) * g (series (a j))) = 0 at hg
  simp_rw [hpol,← map_mul,← map_sum] at hg
  let f := ∑ j, diskPoly (P j) * digitSeries (a j) (ha j)
  have hf : f = 0 := disk_zero_of_germ f hξ (by
    have hsmall : ∀ᶠ z in 𝓝[≠] ξ, ‖z‖ < 1/2 := (continuous_norm.continuousAt.eventually_lt_const hξ).filter_mono nhdsWithin_le_nhds
    filter_upwards [Germ.coe_eq.mp hg,hsmall] with z hz hsz
    change diskEval z hsz.le f = 0
    simpa [f,diskEval_poly,diskEval_digits,Finset.sum_apply] using hz)
  let M := Finset.univ.sup (fun j => (P j).natDegree)
  have hd (j : I) : (P j).natDegree < M+1 := Nat.lt_succ_of_le (Finset.le_sup (f := fun l => (P l).natDegree) (Finset.mem_univ j))
  let w (j : I × Fin (M+1)) := (P j.1).coeff j.2.val
  have hrep (j : I) : (P j : PowerSeries ℂ) = ∑ l : Fin (M+1),
      PowerSeries.C ((P j).coeff l.val) * PowerSeries.X^l.val := by
    have ht := congrArg (Polynomial.coeToPowerSeries.ringHom (R := ℂ)) ((P j).as_sum_range_C_mul_X_pow' (hd j))
    simp only [map_sum,map_mul,map_pow,Polynomial.coeToPowerSeries.ringHom_apply,Polynomial.coe_C,Polynomial.coe_X] at ht
    rw [← Fin.sum_univ_eq_sum_range] at ht
    exact ht
  have hshift (j : I) (l : ℕ) : PowerSeries.map (algebraMap ℚ ℂ) (shiftedSeries (a j) l) =
      PowerSeries.X^l * (digitSeries (a j) (ha j)).val := by
    simp only [shiftedSeries,map_mul,map_pow,PowerSeries.map_X]
    congr 1
  have hzero : ∑ j, PowerSeries.C (w j) * PowerSeries.map (algebraMap ℚ ℂ)
      (shiftedSeries (a j.1) j.2.val) = 0 := by
    have he := congrArg diskSeries.subtype hf
    simp only [f,map_sum,map_mul,map_zero] at he
    change ∑ j, (P j : PowerSeries ℂ) * (digitSeries (a j) (ha j)).val = 0 at he
    simpa only [hrep,Finset.sum_mul,mul_assoc, Fintype.sum_prod_type,w,hshift] using he
  ext n
  by_cases hn : n < M+1
  · simpa [w] using hind M w hzero (i,⟨n,hn⟩)
  · simpa using (coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le (hd i) (le_of_not_gt hn)))

end OMA.Bugeaud32RoundFive

namespace OMA.Bugeaud32RoundFive
open Bugeaud32RoundOne Bugeaud32RoundTwo Bugeaud32RoundThree Bugeaud32RoundFour
open Polynomial Filter Metric IntermediateField
open scoped Classical Topology BigOperators Matrix
variable {I : Type} [Fintype I] [DecidableEq I]

/-- Relative algebraic closedness is the only extra hypothesis here. The
linear relation is in the same field of meromorphic germs as the series. -/
theorem value_row_zero {ξ : ℂ} (hξ : ‖ξ‖ < 1/2) (a : I → ℕ → ℕ) {B : ℕ} (ha : ∀ j n, a j n ≤ B)
    (hind : ∀ (M : ℕ) (w : I × Fin (M + 1) → ℂ),
      ∑ j, PowerSeries.C (w j) * PowerSeries.map (algebraMap ℚ ℂ)
        (shiftedSeries (a j.1) j.2.val) = 0 → ∀ j, w j = 0)
    (τ : I → ℂ) (C : Matrix I I ℂ) (hC : IsUnit C) (v : ℂ → Matrix I I ℂ) (hV : IsUnit (v ξ))
    (hv : ∀ i j, AnalyticAt ℂ (fun z => v z i j) ξ ∧ ∃ q : (RatFunc ℂ)[X], q.Monic ∧
      q.eval₂ (rationalGerm ξ) (Germ.ofFun fun z => v z i j) = 0)
    (hzero : ∀ᶠ z in 𝓝 ξ, dotProduct τ ((C * v z).mulVec (fun i => series (a i) z)) = 0)
    (hreg :
      let L := IntermediateField.adjoin (RatFunc ℂ)
        (Set.range fun j => localSeries (by linarith : ‖ξ‖ < 1) (a j) (ha j))
      ∀ y : L, IsIntegral (RatFunc ℂ) y → y ∈ (algebraMap (RatFunc ℂ) L).range) :
    τ = 0 := by
  let F := RatFunc ℂ
  let E := Mero ξ
  let s (i : I) := localSeries (by linarith : ‖ξ‖ < 1) (a i) (ha i)
  let L := IntermediateField.adjoin F (Set.range s)
  let f (i : I) : L := ⟨s i,subset_adjoin _ _ (Set.mem_range_self i)⟩
  have hi : LinearIndependent F f := LinearIndependent.of_comp L.val.toLinearMap
    (local_series_independent a ha hind hξ)
  have he := independent_over_algebraic_coefficients L hreg f hi
  let A := algebraicClosure F E
  let V (i j : I) := meroOf (fun z => v z i j) (hv i j).1.meromorphicAt
  have hvA (i j : I) : V i j ∈ A := by
    obtain ⟨q,hq,hr⟩ := (hv i j).2
    apply mem_algebraicClosure_iff.mpr
    apply IsIntegral.isAlgebraic
    refine ⟨q,hq,Subtype.ext ?_⟩
    change (meroRing ξ).subtype (q.eval₂ (rationalMero ξ) (V i j)) = 0
    rw [hom_eval₂]
    exact hr
  let W : Matrix I I A := Matrix.of fun i j => ⟨V i j,hvA i j⟩
  let β := τ ᵥ* C
  let c (z : ℂ) : A := algebraMap F A (RatFunc.C z)
  let u := (fun i => c (β i)) ᵥ* W
  let J := (meroRing ξ).subtype.comp A.val.toRingHom
  let g := Germ.coeRingHom (𝓝[≠] ξ) (R := ℂ)
  have hc (z : ℂ) : J (c z) = g (fun _ => z) :=
    Germ.coe_eq.mpr (.of_forall fun t => RatFunc.eval_C ..)
  have hu (i : I) : J (u i) = g (fun z => (β ᵥ* v z) i) := by
    change J (∑ j, c (β j) * W j i) = _
    rw [map_sum]
    simp_rw [map_mul,hc]
    change (∑ j, g (fun _ => β j) * g (fun z => v z j i)) = _
    simp_rw [← map_mul,← map_sum]
    congr 1
    funext z
    simp [Matrix.vecMul,dotProduct,Finset.sum_apply]
  have hlin : ∑ i, u i • ((L.val ∘ f) i) = 0 := by
    apply Subtype.ext
    change (meroRing ξ).subtype (∑ i, (A.val (u i)) * s i) = 0
    simp only [map_sum,map_mul]
    change (∑ i, J (u i) * g (series (a i))) = 0
    simp_rw [hu,← map_mul,← map_sum]
    apply Germ.coe_eq.mpr
    apply (hzero.filter_mono nhdsWithin_le_nhds).mono
    intro z hz
    rw [Matrix.dotProduct_mulVec,← Matrix.vecMul_vecMul] at hz
    simpa only [Finset.sum_apply,Pi.mul_apply,dotProduct,β] using hz
  have hrow : β ᵥ* v ξ = 0 := by
    funext i
    have h := (hu i).symm.trans ((congrArg J (Fintype.linearIndependent_iff.mp he u hlin i)).trans (map_zero _))
    have hcont : ContinuousAt (fun z => (β ᵥ* v z) i) ξ :=
      (Finset.analyticAt_fun_sum _ fun j _ => analyticAt_const.mul (hv j i).1).continuousAt
    exact tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[≠] ξ) (hcont.tendsto.mono_left nhdsWithin_le_nhds)
      (g := fun _ : ℂ => (0:ℂ)) tendsto_const_nhds (Germ.coe_eq.mp h)
  apply (Matrix.vecMul_injective_iff_isUnit.mpr hC)
  change β = (0 : I → ℂ) ᵥ* C
  rw [Matrix.zero_vecMul]
  apply (Matrix.vecMul_injective_iff_isUnit.mpr hV)
  change β ᵥ* v ξ = (0 : I → ℂ) ᵥ* v ξ
  simpa only [Matrix.zero_vecMul] using hrow

/-- The remaining regularity statement, restricted to the bounded disk systems
appearing in H1. -/
def DiskRegularity : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (k B : ℕ), 2 ≤ k →
  ∀ (a : I → ℕ → ℕ) (ha : ∀ i n, a i n ≤ B) (D : Matrix I I (RatFunc ℚ)), IsUnit D →
    (∀ i (z : ℂ), ‖z‖ < 1 → aeval z (rowDen (D i)) * series (a i) z =
      ∑ j, aeval z (rowNum (D i) j) * series (a j) (z^k)) →
    ∀ (ξ : ℂ) (hξ : ‖ξ‖ < 1/2),
      let L := IntermediateField.adjoin (RatFunc ℂ)
        (Set.range fun j => localSeries (by linarith : ‖ξ‖ < 1) (a j) (ha j))
      ∀ y : L, IsIntegral (RatFunc ℂ) y → y ∈ (algebraMap (RatFunc ℂ) L).range

theorem regularPoint_of_diskRegularity (reg : DiskRegularity) : RegularPointIndependence := by
  intro I _ _ a B k β hk hp hb ha hind D hD hstep hreg
  apply Fintype.linearIndependent_iff.mpr
  intro τ ht j
  have hτ : dotProduct (fun i => (τ i : ℂ)) (fun i => series (a i) β) = 0 := ht
  have hβ : ‖(β : ℂ)‖ < 1 := by
    rw [← Complex.ofReal_ratCast,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by exact_mod_cast hp)]
    exact_mod_cast hb
  have hsmall : ∀ᶠ l in atTop, ‖(orbit β k l : ℂ)‖ < 1/2 := by
    have htend := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hβ).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by omega : 1 < k))
    simpa [orbit,Function.comp_def] using htend.eventually (ball_mem_nhds 0 (by norm_num : (0:ℝ) < 1/2))
  obtain ⟨l,hr,hξ⟩ := ((relation_at_late_centers D hD hk a ha hp hb hstep hreg τ hτ).and hsmall).exists
  obtain ⟨C,v,hC,hV,hv,hzero⟩ := hr
  have hrow := value_row_zero hξ a ha hind (fun i => (τ i : ℂ)) C hC v hV hv hzero
    (reg I k B hk a ha D hD hstep _ hξ)
  exact Subtype.ext (congrFun hrow j)

theorem h1_of_diskRegularity (reg : DiskRegularity) : OMA.R_Bugeaud32_adamczewski_faverjon_R1.H1 :=
  h1_of_regularPoint (regularPoint_of_diskRegularity reg)

end OMA.Bugeaud32RoundFive

namespace OMA.Bugeaud32RoundFive
open Bugeaud32RoundThree Polynomial Filter Metric IntermediateField
open scoped Topology Classical BigOperators

private theorem mero_inverse (ξ : ℂ) (f : ℂ → ℂ) (hf : MeromorphicAt f ξ) :
    meroOf f⁻¹ hf.inv = (meroOf f hf)⁻¹ := by
  rcases hf.eventually_eq_zero_or_eventually_ne_zero with h|h
  · have hz : meroOf f hf = 0 := Subtype.ext (Germ.coe_eq.mpr h)
    rw [hz,inv_zero]
    apply Subtype.ext
    exact Germ.coe_eq.mpr (h.mono fun z hz => by simp [hz])
  · apply eq_inv_of_mul_eq_one_left
    apply Subtype.ext
    exact Germ.coe_eq.mpr (h.mono fun z hz => inv_mul_cancel₀ hz)

private theorem rat_mero (r : RatFunc ℂ) (ξ : ℂ) : MeromorphicAt (fun z => r.eval (RingHom.id ℂ) z) ξ := by
  simp only [RatFunc.eval,Polynomial.eval₂_id]
  exact (r.num.differentiable.analyticAt ξ).meromorphicAt.div (r.denom.differentiable.analyticAt ξ).meromorphicAt

theorem move_zero {U : Set ℂ} (hU : IsPreconnected U) {ξ η : ℂ}
    (hξ : ξ ∈ U) (hη : η ∈ U) {f : ℂ → ℂ} (hf : MeromorphicOn f U)
    (h : meroOf f (hf ξ hξ) = 0) : meroOf f (hf η hη) = 0 := by
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  apply meromorphicOrderAt_eq_top_iff.mp
  by_contra hn
  have hbad := hf.meromorphicOrderAt_ne_top_of_isPreconnected hU hη hξ hn
  exact hbad (meromorphicOrderAt_eq_top_iff.mpr (Germ.coe_eq.mp (congrArg Subtype.val h)))

noncomputable def polyRep (p : (RatFunc ℂ)[X]) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑ n ∈ Finset.range (p.natDegree+1), (p.coeff n).eval (RingHom.id ℂ) z * f z ^ n

theorem polyRep_mero (p : (RatFunc ℂ)[X]) {f : ℂ → ℂ} {z : ℂ} (hf : MeromorphicAt f z) :
    MeromorphicAt (polyRep p f) z := by
  apply MeromorphicAt.fun_sum
  intro n _
  exact (rat_mero _ _).mul (hf.pow _)

theorem polyRep_value (p : (RatFunc ℂ)[X]) {f : ℂ → ℂ} {z : ℂ} (hf : MeromorphicAt f z) :
    meroOf (polyRep p f) (polyRep_mero p hf) = aeval (meroOf f hf) p := by
  apply Subtype.ext
  let g := Germ.coeRingHom (𝓝[≠] z) (R := ℂ)
  change g (polyRep p f) = (meroRing z).subtype (p.eval₂ (rationalMero z) (meroOf f hf))
  rw [Polynomial.eval₂_eq_sum_range,map_sum]
  simp only [map_mul,map_pow]
  change _ = ∑ n ∈ Finset.range (p.natDegree+1),g (fun t => (p.coeff n).eval (RingHom.id ℂ) t) * (g f)^n
  simp_rw [← map_pow,← map_mul,← map_sum]
  congr 1
  funext t
  simp [polyRep,Finset.sum_apply]

/-- A rational expression in meromorphic generators has one representative on
the entire domain. Its germ belongs to the generated field at the other center. -/
theorem domain_representative {U : Set ℂ} {ξ η : ℂ} (hξ : ξ ∈ U) (hη : η ∈ U)
    {I : Type} (f : I → ℂ → ℂ) (hf : ∀ i, MeromorphicOn (f i) U) (a : Mero η)
    (ha : a ∈ IntermediateField.adjoin (RatFunc ℂ) (Set.range fun i => meroOf (f i) (hf i η hη))) :
    ∃ (F : ℂ → ℂ) (hF : MeromorphicOn F U), meroOf F (hF η hη) = a ∧
      meroOf F (hF ξ hξ) ∈ IntermediateField.adjoin (RatFunc ℂ) (Set.range fun i => meroOf (f i) (hf i ξ hξ)) := by
  let A (z : ℂ) (hz : z ∈ U) := IntermediateField.adjoin (RatFunc ℂ) (Set.range fun i => meroOf (f i) (hf i z hz))
  induction ha using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    exact ⟨f i,hf i,rfl,subset_adjoin _ _ (Set.mem_range_self i)⟩
  | algebraMap c => exact ⟨_,(fun z _ => rat_mero c z), rfl, (A ξ hξ).algebraMap_mem c⟩
  | add x y _ _ hx hy =>
    obtain ⟨f,hf,rfl,hx⟩ := hx
    obtain ⟨g,hg,rfl,hy⟩ := hy
    exact ⟨f+g,hf.add hg,rfl,(A ξ hξ).add_mem hx hy⟩
  | mul x y _ _ hx hy =>
    obtain ⟨f,hf,rfl,hx⟩ := hx
    obtain ⟨g,hg,rfl,hy⟩ := hy
    exact ⟨f*g,hf.mul hg,rfl,(A ξ hξ).mul_mem hx hy⟩
  | inv x _ hx =>
    obtain ⟨f,hf,rfl,hx⟩ := hx
    exact ⟨f⁻¹,hf.inv,mero_inverse η f _,(mero_inverse ξ f _).symm ▸ (A ξ hξ).inv_mem hx⟩

/-- Meromorphic expressions in global generators can be represented throughout
a connected open domain. Every polynomial equality between their germs at one
point holds at every other point. In particular, regularity transfers. -/
theorem regularity_change_center {U : Set ℂ} (hU : IsPreconnected U) {ξ η : ℂ} (hξ : ξ ∈ U)
    (hη : η ∈ U) {I : Type} (f : I → ℂ → ℂ) (hf : ∀ i, MeromorphicOn (f i) U)
    (hreg : let A := IntermediateField.adjoin (RatFunc ℂ) (Set.range fun i => meroOf (f i) (hf i ξ hξ))
            ∀ y : A, IsIntegral (RatFunc ℂ) y → y ∈ (algebraMap (RatFunc ℂ) A).range) :
    let A := IntermediateField.adjoin (RatFunc ℂ) (Set.range fun i => meroOf (f i) (hf i η hη))
    ∀ y : A, IsIntegral (RatFunc ℂ) y → y ∈ (algebraMap (RatFunc ℂ) A).range := by
  let A (z : ℂ) (hz : z ∈ U) := IntermediateField.adjoin (RatFunc ℂ) (Set.range fun i => meroOf (f i) (hf i z hz))
  change ∀ y : A η hη, IsIntegral (RatFunc ℂ) y → y ∈ (algebraMap (RatFunc ℂ) (A η hη)).range
  intro y hy
  obtain ⟨F,hF,hvalue,hmem⟩ := domain_representative hξ hη f hf y y.prop
  obtain ⟨p,hp,he⟩ := hy.map (A η hη).val
  have heη : meroOf (polyRep p F) (polyRep_mero p (hF η hη)) = 0 :=
    by rw [polyRep_value p (hF η hη),hvalue]; exact he
  have heξ := move_zero hU hη hξ (fun z hz => polyRep_mero p (hF z hz)) heη
  let y₀ : A ξ hξ := ⟨_,hmem⟩
  have hi : IsIntegral (RatFunc ℂ) y₀ := (isIntegral_algHom_iff (A ξ hξ).val (A ξ hξ).val.injective).mp
    ⟨p,hp,(polyRep_value p (hF ξ hξ)).symm.trans heξ⟩
  obtain ⟨q,hq⟩ := hreg y₀ hi
  let Q (z : ℂ) := q.eval (RingHom.id ℂ) z
  have hQ : MeromorphicOn Q U := fun z _ => rat_mero q z
  have hsub : meroOf (F-Q) ((hF.sub hQ) ξ hξ) = 0 := by
    change meroOf F (hF ξ hξ) - rationalMero ξ q = 0
    exact sub_eq_zero.mpr (congrArg Subtype.val hq).symm
  have hη' := move_zero hU hξ hη (hF.sub hQ) hsub
  refine ⟨q,Subtype.ext ?_⟩
  exact (sub_eq_zero.mp (show meroOf F (hF η hη) - rationalMero η q = 0 from hη')).symm.trans hvalue

end OMA.Bugeaud32RoundFive

namespace OMA.Bugeaud32RoundFive
open Bugeaud32RoundThree Bugeaud32RoundFour Filter Set Polynomial
open scoped Topology Classical

end OMA.Bugeaud32RoundFive

namespace OMA.Bugeaud32RoundFive
open Bugeaud32RoundOne Bugeaud32RoundTwo Bugeaud32RoundThree Bugeaud32RoundFour
open Polynomial Filter Metric IntermediateField Module
open scoped Classical Topology BigOperators

end OMA.Bugeaud32RoundFive

namespace OMA.Bugeaud32RoundFive
open Bugeaud32RoundThree Bugeaud32RoundFour Polynomial Filter
open scoped Topology Classical

/-- One polynomial clears denominators in the primitive element's minimal
polynomial. Its leading coefficient and resultant are nonzero. -/
theorem primitive_polynomial {E : Type*} [Field E] [Algebra (RatFunc ℂ) E] {θ : E}
    (hθ : IsIntegral (RatFunc ℂ) θ) :
    ∃ (P : ℂ[X][X]) (d : RatFunc ℂ), d ≠ 0 ∧
      P.map (algebraMap ℂ[X] (RatFunc ℂ)) = C d * minpoly (RatFunc ℂ) θ ∧
      0 < P.natDegree ∧ P.resultant P.derivative ≠ 0 := by
  let F := RatFunc ℂ
  let p := minpoly F θ
  let e := algebraMap ℂ[X] F
  let P := IsLocalization.integerNormalization (nonZeroDivisors ℂ[X]) p
  obtain ⟨d,hd,hdP⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℂ[X]) p
  have hinj : Function.Injective e := FaithfulSMul.algebraMap_injective _ _
  have hde : e d ≠ 0 := by simpa using hinj.ne (nonZeroDivisors.ne_zero hd)
  have hP : P.map e = C (e d) * p := by
    simpa only [P,e,← algebraMap_smul F d p, smul_eq_C_mul] using hdP
  have hdeg : 0 < P.natDegree := by
    rw [← natDegree_map_eq_of_injective hinj,hP,natDegree_C_mul hde]
    exact minpoly.natDegree_pos hθ
  have hsep : (P.map e).Separable := by
    rw [hP]
    exact ((separable_C _).mpr hde.isUnit).mul (minpoly.irreducible hθ).separable
      ⟨C (e d)⁻¹,0,by simp [← C_mul,hde]⟩
  refine ⟨P,e d,hde,hP,hdeg,fun hz => ?_⟩
  have hmap : (P.map e).resultant (P.derivative.map e) = 0 := by
    rw [natDegree_map_eq_of_injective hinj,natDegree_map_eq_of_injective hinj,resultant_map_map,hz,map_zero]
  exact (resultant_eq_zero_iff.mp hmap).2 (by rwa [← derivative_map])

end OMA.Bugeaud32RoundFive

namespace OMA.Bugeaud32RoundFive
open Bugeaud32RoundThree Bugeaud32RoundFour Polynomial Filter
open scoped Topology Classical

end OMA.Bugeaud32RoundFive

namespace OMA.Bugeaud32RoundFive
open Bugeaud32RoundOne Bugeaud32RoundTwo Bugeaud32RoundThree Bugeaud32RoundFour
open Polynomial Filter Metric IntermediateField
open scoped Classical Topology BigOperators

private theorem mero_iterate_power {k : ℕ} (hk : 0 < k) (n : ℕ) (f : ℂ → ℂ) (hf : MeromorphicAt f 0) :
    (meroPower k hk)^[n] (meroOf f hf) =
      meroOf (fun z => f (z^k^n)) (by
        apply MeromorphicAt.comp_analyticAt (g := fun z : ℂ => z^k^n) _ (analyticAt_id.pow _)
        simpa [zero_pow (pow_pos hk n).ne'] using hf) := by
  induction n with
  | zero => apply Subtype.ext; apply Germ.coe_eq.mpr; exact .of_forall fun z => by simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih]
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    exact .of_forall fun z => by change f ((z^k)^k^n) = f (z^k^(n+1)); rw [← pow_mul,pow_succ,Nat.mul_comm k]

/-- A single primitive representative on the disk satisfies every powered
identity on that whole disk, including at poles in the sense of germs. -/
theorem primitive_disk_identities {I : Type} [Fintype I] [DecidableEq I]
    (D : Matrix I I (RatFunc ℚ)) (hD : IsUnit D) {k B : ℕ} (hk : 0 < k)
    (a : I → ℕ → ℕ) (ha : ∀ i n, a i n ≤ B)
    (hs : ∀ i (z : ℂ), ‖z‖ < 1 → aeval z (rowDen (D i)) * series (a i) z =
      ∑ j, aeval z (rowNum (D i) j) * series (a j) (z^k)) :
    let U := ball (0:ℂ) 1
    let A := IntermediateField.adjoin (RatFunc ℂ) (Set.range fun i => seriesMero (a i) (ha i))
    ∃ (θ : ℂ → ℂ) (hθ : MeromorphicOn θ U), let t := meroOf θ (hθ 0 (mem_ball_self one_pos))
      IsIntegral (RatFunc ℂ) t ∧ t ∈ A ∧
      (∀ y ∈ A, IsIntegral (RatFunc ℂ) y → ∃ p : (RatFunc ℂ)[X], y = aeval t p) ∧
      (∀ n : ℕ, ∃ p : (RatFunc ℂ)[X], ∀ z ∈ U, ∀ᶠ w in 𝓝[≠] z,
        θ (w^k^n) = polyRep p θ w) := by
  let U := ball (0:ℂ) 1
  let A := IntermediateField.adjoin (RatFunc ℂ) (Set.range fun i => seriesMero (a i) (ha i))
  dsimp only
  obtain ⟨t,ht,hint,hrep⟩ := disk_field_iterates D hD hk a ha hs
  have h0 : (0:ℂ) ∈ U := mem_ball_self one_pos
  have hmer (i : I) : MeromorphicOn (series (a i)) U := fun z hz => (analytic_series (ha i) z hz).meromorphicAt
  obtain ⟨θ,hθ,heq,_⟩ := domain_representative h0 h0 (fun i => series (a i)) hmer t ht
  refine ⟨θ,hθ,heq.symm ▸ hint,heq.symm ▸ ht,?_,?_⟩
  · intro y hy hi
    simpa only [heq,Function.iterate_zero_apply] using (hrep y hy hi 0)
  · intro n
    obtain ⟨p,hp⟩ := hrep t ht hint n
    refine ⟨p,fun z hz => ?_⟩
    let f (w : ℂ) := θ (w^k^n)
    let g := polyRep p θ
    have hf : MeromorphicOn f U := by
      intro w hw
      apply MeromorphicAt.comp_analyticAt (g := fun z : ℂ => z^k^n) _ (analyticAt_id.pow _)
      apply hθ
      change w^(k^n) ∈ ball (0:ℂ) 1
      simpa [norm_pow] using pow_lt_one₀ (norm_nonneg w) (mem_ball_zero_iff.mp hw) (pow_pos hk n).ne'
    have hg : MeromorphicOn g U := fun w hw => polyRep_mero p (hθ w hw)
    have he : meroOf f (hf 0 h0) = meroOf g (hg 0 h0) := by
      rw [show meroOf g (hg 0 h0) = _ from polyRep_value p (hθ 0 h0),heq]
      rw [← heq] at hp
      exact (mero_iterate_power hk n θ (hθ 0 h0)).symm.trans (hp.trans (congrArg (fun x => aeval x p) heq))
    have hzero : meroOf (f-g) ((hf.sub hg) 0 h0) = 0 := sub_eq_zero.mpr he
    have hz' := move_zero (convex_ball (0:ℂ) 1).isPreconnected h0 hz (hf.sub hg) hzero
    exact Germ.coe_eq.mp (congrArg Subtype.val (sub_eq_zero.mp (show meroOf f (hf z hz) - meroOf g (hg z hz) = 0 from hz')))

end OMA.Bugeaud32RoundFive

namespace OMA.Bugeaud32RoundFive
open Bugeaud32RoundOne Bugeaud32RoundTwo Bugeaud32RoundThree Bugeaud32RoundFour
open Polynomial Filter Metric IntermediateField
open scoped Classical Topology BigOperators

/-- The outstanding analytic implication for a primitive disk branch with
polynomial expressions for its pullbacks. -/
def PrimitiveDiskRationality : Prop :=
  ∀ (k : ℕ), 2 ≤ k → ∀ (θ : ℂ → ℂ) (hθ : MeromorphicOn θ (ball 0 1)),
    IsIntegral (RatFunc ℂ) (meroOf θ (hθ 0 (mem_ball_self one_pos))) →
    (∀ n : ℕ, ∃ p : (RatFunc ℂ)[X], ∀ z ∈ ball (0:ℂ) 1, ∀ᶠ w in 𝓝[≠] z,
      θ (w^k^n) = polyRep p θ w) → meroOf θ (hθ 0 (mem_ball_self one_pos)) ∈ (rationalMero 0).range

theorem h1_of_primitiveDiskRationality (h : PrimitiveDiskRationality) : OMA.R_Bugeaud32_adamczewski_faverjon_R1.H1 := by
  apply h1_of_diskRegularity
  intro I _ _ k B hk a ha D hD hs ξ hξ
  let F := RatFunc ℂ
  let U := ball (0:ℂ) 1
  have hf (i : I) : MeromorphicOn (series (a i)) U := fun z hz => (analytic_series (ha i) z hz).meromorphicAt
  have hξU : ξ ∈ U := by change ξ ∈ ball 0 1; rw [mem_ball_zero_iff]; linarith
  apply regularity_change_center (convex_ball (0:ℂ) 1).isPreconnected (mem_ball_self one_pos)
    hξU (fun i => series (a i)) hf
  let A := IntermediateField.adjoin F (Set.range fun j => seriesMero (a j) (ha j))
  change ∀ y : A, IsIntegral F y → y ∈ (algebraMap F A).range
  intro y hy
  obtain ⟨θ,hθ,ht,_,hrep,hpow⟩ := primitive_disk_identities D hD (by omega : 0 < k) a ha hs
  obtain ⟨r,hr⟩ := h k hk θ hθ ht hpow
  obtain ⟨p,hp⟩ := hrep y y.prop (hy.map A.val)
  refine ⟨p.eval r,Subtype.ext ?_⟩
  change rationalMero 0 (p.eval r) = y.val
  rw [hp,← hr]
  exact (aeval_algebraMap_apply_eq_algebraMap_eval r p).symm

end OMA.Bugeaud32RoundFive

namespace OMA.Bugeaud32RoundSix
open Bugeaud32RoundThree Bugeaud32RoundFour Bugeaud32RoundFive
open Polynomial Set Metric Filter
open scoped Topology Classical

theorem moveEq {U : Set ℂ} (hU : IsPreconnected U) {a b : ℂ} (ha : a ∈ U) (hb : b ∈ U)
    {f g : ℂ → ℂ} (hf : MeromorphicOn f U) (hg : MeromorphicOn g U)
    (h : f =ᶠ[𝓝[≠] a] g) : f =ᶠ[𝓝[≠] b] g := by
  have he : meroOf f (hf a ha) = meroOf g (hg a ha) := Subtype.ext (Germ.coe_eq.mpr h)
  have hz := move_zero hU ha hb (hf.sub hg) (sub_eq_zero.mpr he)
  exact Germ.coe_eq.mp (congrArg Subtype.val (sub_eq_zero.mp
    (show meroOf f (hf b hb) - meroOf g (hg b hb) = 0 from hz)))

theorem biMero (P : ℂ[X][X]) {f : ℂ → ℂ} {x : ℂ} (h : MeromorphicAt f x) :
    MeromorphicAt (fun t => biEval P (t,f t)) x := by
  simp only [biEval,eval_map,eval₂_eq_sum_range]
  apply MeromorphicAt.fun_sum
  intro n _
  exact ((P.coeff n).differentiable.analyticAt x).meromorphicAt.mul (h.pow n)

theorem diskPolynomial {θ : ℂ → ℂ} (hθ : MeromorphicOn θ (ball 0 1))
    (ht : IsIntegral (RatFunc ℂ) (meroOf θ (hθ 0 (mem_ball_self one_pos)))) :
    ∃ P : ℂ[X][X], 0 < P.natDegree ∧ P.resultant P.derivative ≠ 0 ∧
      ∀ z ∈ ball (0:ℂ) 1, ∀ᶠ t in 𝓝[≠] z, biEval P (t,θ t) = 0 := by
  obtain ⟨P,d,_,he,hd,hr⟩ := primitive_polynomial ht
  refine ⟨P,hd,hr,fun z hz => ?_⟩
  have h0 : (0:ℂ) ∈ ball 0 1 := mem_ball_self one_pos
  apply moveEq (g := fun _ => 0) (convex_ball (0:ℂ) 1).isPreconnected h0 hz
    (fun t h => biMero P (hθ t h)) (fun _ _ => analyticAt_const.meromorphicAt)
  apply Germ.coe_eq.mp
  rw [← polynomial_branch_germ]
  have h : aeval (meroOf θ (hθ 0 h0)) (P.map (algebraMap ℂ[X] (RatFunc ℂ))) = 0 := by
    rw [he,map_mul,minpoly.aeval,mul_zero]
  change (P.map _).eval₂ (rationalMero 0) (meroOf θ _) = 0 at h
  change _ = (0 : PuncturedGerm 0)
  have hv := congrArg (meroRing 0).subtype h
  rw [hom_eval₂,map_zero] at hv
  have hc : (meroRing 0).subtype.comp (rationalMero 0) = rationalGerm 0 := by ext1 q; rfl
  rw [hc] at hv
  exact hv

theorem sheetAt {P : ℂ[X][X]} {f : ℂ → ℂ} {x : ℂ} (hf : MeromorphicAt f x)
    (he : ∀ᶠ t in 𝓝[≠] x, biEval P (t,f t) = 0)
    {φ : Fin P.natDegree → ℂ → ℂ} (ha : ∀ i, AnalyticAt ℂ (φ i) x)
    (hs : ∀ᶠ t in 𝓝 x, ∀ w, biEval P (t,w) = 0 ↔ ∃ i, φ i t = w) :
    ∃ i, f =ᶠ[𝓝[≠] x] φ i := by
  by_contra! h
  have hn (i) : ∀ᶠ t in 𝓝[≠] x, f t ≠ φ i t := by
    rcases (hf.sub (ha i).meromorphicAt).eventually_eq_zero_or_eventually_ne_zero with H|H
    · exact (h i (H.mono fun t ht => sub_eq_zero.mp ht)).elim
    · exact H.mono fun t ht => sub_ne_zero.mp ht
  obtain ⟨t,ht,ht',hall⟩ := (he.and ((hs.filter_mono nhdsWithin_le_nhds).and
    (Filter.eventually_all.mpr hn))).exists
  obtain ⟨i,hi⟩ := (ht' _).mp ht
  exact hall i hi.symm

/-- At one root of unity of order dividing a power of k, all algebraic sheets are ordinary.
The identity theorem on the intersection of the two balls selects a single sheet there. -/
theorem ordinaryArc (k : ℕ) (hk : 2 ≤ k) {P : ℂ[X][X]} (hd : 0 < P.natDegree)
    (hr : P.resultant P.derivative ≠ 0) {θ : ℂ → ℂ} (hθ : MeromorphicOn θ (ball 0 1))
    (he : ∀ z ∈ ball (0:ℂ) 1, ∀ᶠ t in 𝓝[≠] z, biEval P (t,θ t) = 0) :
    ∃ (m : ℕ) (a : ℂ) (r : ℝ) (f : ℂ → ℂ), a^(k^m) = 1 ∧ ‖a‖ = 1 ∧ 0 < r ∧
      AnalyticOnNhd ℂ f (ball a r) ∧ ∀ z ∈ ball a r ∩ ball 0 1, θ =ᶠ[𝓝[≠] z] f := by
  have H := ordinary_algebraic_branches P hd hr
  let S := (mem_cofinite.mp H).toFinset
  obtain ⟨m,hm⟩ := exists_nat_pow_near (show 1 ≤ S.card+1 by omega) (show 1 < k by omega)
  have hlarge : S.card < k^(m+1) := by omega
  obtain ⟨a,ha,hp⟩ := power_fibre_escapes S (c := 1) one_ne_zero hlarge
  have han : ‖a‖ = 1 := by
    have h := congrArg norm hp
    rw [norm_pow,norm_one] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg a) (by positivity : k^(m+1) ≠ 0)).mp h
  have hx := not_not.mp (fun hn => ha ((mem_cofinite.mp H).mem_toFinset.mpr hn))
  obtain ⟨φ,hφ⟩ := hx
  obtain ⟨r,hr',hrb⟩ := Metric.mem_nhds_iff.mp hφ
  have hcl : a ∈ closure (ball (0:ℂ) 1) := by
    rw [closure_ball _ one_ne_zero,mem_closedBall_zero_iff,han]
  obtain ⟨x,hxa,hx0⟩ := Metric.mem_closure_iff.mp hcl r hr'
  have hxB : x ∈ ball a r := by simpa [mem_ball,dist_comm] using hx0
  obtain ⟨i,hi⟩ := sheetAt (hθ x hxa) (he x hxa) (hrb hxB).1
    (Filter.Eventually.mono (isOpen_ball.mem_nhds hxB) fun t ht => (hrb ht).2.2)
  exact ⟨m+1,a,r,φ i,hp,han,hr',fun z hz => (hrb hz).1 i,fun z hz =>
    moveEq ((convex_ball a r).inter (convex_ball 0 1)).isPreconnected ⟨hxB,hxa⟩ hz
      (fun t ht => hθ t ht.2) (fun t ht => ((hrb ht.1).1 i).meromorphicAt) hi⟩

end OMA.Bugeaud32RoundSix

namespace OMA.Bugeaud32RoundSix
open Bugeaud32RoundThree Bugeaud32RoundFour Bugeaud32RoundFive
open Polynomial Set Metric Filter
open scoped Topology Classical

/-- On any bounded disk in the logarithmic variable, a sufficiently large power admits
the inverse branch u(t) = a exp(t/N) into the ordinary sheet. Its N-th power is exp(t). -/
theorem logDisk {k : ℕ} (hk : 2 ≤ k) {θ : ℂ → ℂ} (hθ : MeromorphicOn θ (ball 0 1))
    (hpow : ∀ n : ℕ, ∃ p : (RatFunc ℂ)[X], ∀ z ∈ ball (0:ℂ) 1, ∀ᶠ w in 𝓝[≠] z,
      θ (w^k^n) = polyRep p θ w)
    {m : ℕ} {a : ℂ} {r : ℝ} {f : ℂ → ℂ} (hp : a^(k^m) = 1) (han : ‖a‖ = 1)
    (hr : 0 < r) (hf : AnalyticOnNhd ℂ f (ball a r))
    (he : ∀ z ∈ ball a r ∩ ball 0 1, θ =ᶠ[𝓝[≠] z] f) (R : ℝ) :
    ∃ F : ℂ → ℂ, MeromorphicNFOn F (ball 0 R) ∧ ∀ t ∈ ball (0:ℂ) R, t.re < 0 →
      F t = toMeromorphicNFOn θ (ball 0 1) (Complex.exp t) := by
  have hcon : ContinuousAt (fun z : ℂ => a * Complex.exp z) 0 := by fun_prop
  obtain ⟨δ,hδ,Hδ⟩ := Metric.mem_nhds_iff.mp (hcon.preimage_mem_nhds
    (show ball a r ∈ 𝓝 (a * Complex.exp 0) by simpa using ball_mem_nhds a hr))
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (R/δ) (show 1 < (k:ℝ) by exact_mod_cast (show 1 < k by omega))
  let N := k^(m+j)
  have hNp : 0 < N := pow_pos (by omega) _
  have hN : (N:ℂ) ≠ 0 := by exact_mod_cast hNp.ne'
  have hR : R < δ * (N:ℝ) := by
    have hkj : (k:ℝ)^j ≤ (k:ℝ)^(m+j) := pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ k by omega)) (by omega)
    have h := (div_lt_iff₀ hδ).mp (hj.trans_le hkj)
    simpa [N,mul_comm] using h
  let u (z : ℂ) := a * Complex.exp (z / N)
  have hu (z) : HasDerivAt u (a * (Complex.exp (z / N) * (1 / N))) z :=
    (((Complex.hasDerivAt_exp _).comp z ((hasDerivAt_id z).div_const (N:ℂ))).const_mul a)
  have hua (z : ℂ) : AnalyticAt ℂ u z := by dsimp [u]; fun_prop
  have ha : a ≠ 0 := norm_ne_zero_iff.mp (han.trans_ne one_ne_zero)
  have hup (z) : u z ^ N = Complex.exp z := by
    have hpa : a^N = 1 := by simp [N,pow_add,pow_mul,hp]
    dsimp only [u]
    rw [mul_pow,hpa,one_mul,← Complex.exp_nat_mul]
    congr 1
    field_simp
  have hmap (z : ℂ) (hz : z ∈ ball 0 R) : u z ∈ ball a r := by
    apply Hδ
    rw [mem_ball_zero_iff,norm_div,Complex.norm_natCast,div_lt_iff₀ (by exact_mod_cast hNp : 0 < (N:ℝ))]
    exact (mem_ball_zero_iff.mp hz).trans hR
  obtain ⟨p,hp'⟩ := hpow (m+j)
  let Q := polyRep p f ∘ u
  have hQ : MeromorphicOn Q (ball 0 R) := fun z hz =>
    (polyRep_mero p (hf (u z) (hmap z hz)).meromorphicAt).comp_analyticAt (hua z)
  let D := ball (0:ℂ) 1
  let T := toMeromorphicNFOn θ D
  refine ⟨toMeromorphicNFOn Q (ball 0 R),meromorphicNFOn_toMeromorphicNFOn _ _,fun t ht htr => ?_⟩
  have htd : Complex.exp t ∈ D := by simpa [D,mem_ball_zero_iff,Complex.norm_exp] using htr
  have hud : u t ∈ D := by
    rw [mem_ball_zero_iff]
    by_contra! h
    have hh := one_le_pow₀ (n := N) h
    rw [← norm_pow,hup] at hh
    exact (mem_ball_zero_iff.mp htd).not_ge hh
  have huT := (hu t).tendsto_nhdsNE (mul_ne_zero ha (mul_ne_zero (Complex.exp_ne_zero _) (one_div_ne_zero hN)))
  have hg := (hp' (u t) hud).filter_mono huT
  have htf := (he (u t) ⟨hmap t ht,hud⟩).filter_mono huT
  have htn := (hθ.toMeromorphicNFOn_eq_self_on_nhdsNE htd).filter_mono
    ((Complex.hasDerivAt_exp t).tendsto_nhdsNE (Complex.exp_ne_zero _))
  apply Filter.EventuallyEq.eq_of_nhds (f := toMeromorphicNFOn Q (ball 0 R)) (g := T ∘ Complex.exp)
  apply ((meromorphicNFOn_toMeromorphicNFOn _ _ ht).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
    ((meromorphicNFOn_toMeromorphicNFOn θ D htd).comp_analyticAt (by fun_prop))).mp
  apply (hQ.toMeromorphicNFOn_eq_self_on_nhdsNE ht).trans
  filter_upwards [hg,htf,htn] with z h1 h2 h3
  change θ ((u z)^N) = polyRep p θ (u z) at h1
  rw [hup] at h1
  change θ (u z) = f (u z) at h2
  change T (Complex.exp z) = θ (Complex.exp z) at h3
  change polyRep p f (u z) = T (Complex.exp z)
  rw [h3,h1]
  simp only [polyRep,h2]

end OMA.Bugeaud32RoundSix

namespace OMA.Bugeaud32RoundSix
open Bugeaud32RoundThree Bugeaud32RoundFour Bugeaud32RoundFive
open Polynomial Set Metric Filter
open scoped Topology Classical

/-- The logarithmic disks share an open patch in the left half-plane, so their normalized
meromorphic representatives agree on every overlap. -/
theorem glueLog {T : ℂ → ℂ} (h : ∀ R : ℝ, ∃ F : ℂ → ℂ, MeromorphicNFOn F (ball 0 R) ∧
    ∀ t ∈ ball (0:ℂ) R, t.re < 0 → F t = T (Complex.exp t)) :
    ∃ F : ℂ → ℂ, (∀ z, MeromorphicNFAt F z) ∧ ∀ t : ℂ, t.re < 0 → F t = T (Complex.exp t) := by
  choose f hf he using h
  let R (z : ℂ) := ‖z‖+2
  have hR (z : ℂ) : z ∈ ball 0 (R z) := mem_ball_zero_iff.mpr (by dsimp [R]; linarith)
  let F (z : ℂ) := f (R z) z
  have hcompat {r s : ℝ} (hr : 1 < r) (hs : 1 < s) {z : ℂ}
      (hz : z ∈ ball 0 r ∩ ball 0 s) : f r z = f s z := by
    let U := ball (0:ℂ) r ∩ ball 0 s
    have h0 : (-1:ℂ) ∈ U := by simpa [U,mem_ball_zero_iff] using And.intro hr hs
    have hneg : ∀ᶠ t : ℂ in 𝓝 (-1), t.re < 0 :=
      Complex.continuous_re.continuousAt.eventually_lt_const (by simp)
    have hbase : f r =ᶠ[𝓝 (-1:ℂ)] f s := by
      filter_upwards [(isOpen_ball.inter isOpen_ball).mem_nhds h0,hneg] with t ht hn
      exact (he r t ht.1 hn).trans (he s t ht.2 hn).symm
    exact (((hf r hz.1).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds (hf s hz.2)).mp
      (moveEq ((convex_ball (0:ℂ) r).inter (convex_ball 0 s)).isPreconnected h0 hz
        (fun t ht => (hf r ht.1).meromorphicAt) (fun t ht => (hf s ht.2).meromorphicAt)
        (hbase.filter_mono nhdsWithin_le_nhds))).self_of_nhds
  refine ⟨F,fun z => ?_,fun t ht => he _ _ (hR t) ht⟩
  have h1 (t : ℂ) : 1 < R t := by dsimp [R]; linarith [norm_nonneg t]
  apply (meromorphicNFAt_congr (f := F) (g := f (R z)) _).mpr (hf _ (hR z))
  filter_upwards [isOpen_ball.mem_nhds (hR z)] with t ht
  exact hcompat (h1 t) (h1 z) ⟨hR t,ht⟩

/-- Translations preserving the exponential preserve the selected function on the left
half-plane, hence everywhere. Local logarithms therefore descend it to the punctured
plane, and the original disk representative supplies its value and germ at zero. -/
theorem descendLog {T F : ℂ → ℂ} (hT : MeromorphicNFOn T (ball 0 1))
    (hf : ∀ z, MeromorphicNFAt F z) (he : ∀ t : ℂ, t.re < 0 → F t = T (Complex.exp t)) :
    ∃ g : ℂ → ℂ, (∀ z, MeromorphicNFAt g z) ∧ EqOn g T (ball 0 1) := by
  have hinv {x y : ℂ} (hxy : Complex.exp x = Complex.exp y) : F x = F y := by
    let d := x-y
    have hd : Complex.exp d = 1 := Complex.exp_eq_exp_iff_exp_sub_eq_one.mp hxy
    have hdr : d.re = 0 := by
      have h := congrArg norm hd
      simpa only [Complex.norm_exp,norm_one,Real.exp_eq_one_iff] using h
    let H (z : ℂ) := F (z+d)
    have hH (z : ℂ) : MeromorphicNFAt H z := (hf _).comp_analyticAt (g := fun t => t+d) (by fun_prop)
    have hbase : H =ᶠ[𝓝 (-1:ℂ)] F := by
      filter_upwards [Complex.continuous_re.continuousAt.eventually_lt_const
        (show (-1:ℂ).re < 0 by simp)] with t ht
      change F (t+d) = F t
      rw [he t ht,he (t+d) (by simpa [hdr] using ht),Complex.exp_add,hd,mul_one]
    have hv := moveEq (U := univ) isPreconnected_univ (mem_univ (-1:ℂ)) (mem_univ y)
      (fun z _ => (hH z).meromorphicAt) (fun z _ => (hf z).meromorphicAt) (hbase.filter_mono nhdsWithin_le_nhds)
    have hval := (((hH y).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds (hf y)).mp hv).self_of_nhds
    simpa [H,d] using hval
  let g (z : ℂ) := if z = 0 then T z else F (Complex.log z)
  have hg : EqOn g T (ball 0 1) := by
    intro z hz
    by_cases h : z = 0
    · simp [g,h]
    have he' := Complex.exp_log h
    have hn : (Complex.log z).re < 0 := by
      have := mem_ball_zero_iff.mp hz
      rwa [← he',Complex.norm_exp,Real.exp_lt_one_iff] at this
    simp [g,h,he _ hn,he']
  refine ⟨g,fun z => ?_,hg⟩
  by_cases hz : z = 0
  · subst z
    exact (meromorphicNFAt_congr (hg.eventuallyEq_of_mem (ball_mem_nhds _ one_pos))).mpr (hT (mem_ball_self one_pos))
  let L (w : ℂ) := Complex.log (w/z) + Complex.log z
  have han : AnalyticAt ℂ L z := by
    apply AnalyticAt.add _ analyticAt_const
    apply AnalyticAt.clog (analyticAt_id.div_const (c := z))
    simp [hz]
  apply (meromorphicNFAt_congr (g := F ∘ L) _).mpr ((hf _).comp_analyticAt han)
  filter_upwards [isOpen_compl_singleton.mem_nhds hz] with w hw
  change w ≠ 0 at hw
  simp only [g,if_neg hw,Function.comp_apply]
  apply hinv
  simp [L,Complex.exp_add,Complex.exp_log hw,Complex.exp_log hz,Complex.exp_log (div_ne_zero hw hz),hz]

end OMA.Bugeaud32RoundSix

namespace OMA.Bugeaud32RoundSix
open Bugeaud32RoundThree Bugeaud32RoundFour Bugeaud32RoundFive
open Polynomial Set Metric Filter
open scoped Topology Classical

/-- The descended meromorphic function satisfies the original algebraic equation globally.
It is holomorphic at every ordinary point, so the polynomial growth bound gives rationality. -/
theorem primitiveDiskRationality : PrimitiveDiskRationality := by
  intro k hk θ hθ ht hpow
  obtain ⟨P,hd,hr,hP⟩ := diskPolynomial hθ ht
  obtain ⟨m,a,r,f,hpa,han,hpos,hf,he⟩ := ordinaryArc k hk hd hr hθ hP
  obtain ⟨F,hF,hFe⟩ := glueLog (logDisk hk hθ hpow hpa han hpos hf he)
  obtain ⟨g,hg,hge⟩ := descendLog (meromorphicNFOn_toMeromorphicNFOn _ _) hF hFe
  have h0 : (0:ℂ) ∈ ball 0 1 := mem_ball_self one_pos
  have he0 : g =ᶠ[𝓝[≠] 0] θ := (hge.eventuallyEq_of_mem
    (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds 0 one_pos))).trans
      (hθ.toMeromorphicNFOn_eq_self_on_nhdsNE h0)
  have hpoly (x : ℂ) : ∀ᶠ t in 𝓝[≠] x, biEval P (t,g t) = 0 := by
    apply moveEq (g := fun _ => 0) isPreconnected_univ (mem_univ (0:ℂ)) (mem_univ x)
      (fun t _ => biMero P (hg t).meromorphicAt) (fun _ _ => analyticAt_const.meromorphicAt)
    filter_upwards [he0,hP 0 h0] with z hz h using by simpa only [hz] using h
  have H := ordinary_algebraic_branches P hd hr
  let S := (mem_cofinite.mp H).toFinset
  have hgood (z : ℂ) (hz : z ∉ S) : AnalyticAt ℂ g z ∧ biEval P (z,g z) = 0 := by
    have hx := not_not.mp (fun hn => hz ((mem_cofinite.mp H).mem_toFinset.mpr hn))
    obtain ⟨φ,hφ⟩ := hx
    obtain ⟨i,hi⟩ := sheetAt (hg z).meromorphicAt (hpoly z) hφ.self_of_nhds.1 (hφ.mono fun _ ht => ht.2.2)
    have h := ((hg z).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds (hφ.self_of_nhds.1 i).meromorphicNFAt).mp hi
    exact ⟨(hφ.self_of_nhds.1 i).congr h.symm,(hφ.self_of_nhds.2.2 _).mpr ⟨i,h.self_of_nhds.symm⟩⟩
  obtain ⟨hl,N,hN⟩ := single_valued_algebraic_rational S P (ne_zero_of_natDegree_gt hd) g
    (fun z hz => (hgood z hz).1.differentiableAt) (fun z hz => (hgood z hz).2)
  let e := algebraMap ℂ[X] (RatFunc ℂ)
  have her (p : ℂ[X]) : ((rationalMero 0 (e p)).val : PuncturedGerm 0) = Germ.ofFun (fun t => p.eval t) :=
    Germ.coe_eq.mpr (.of_forall fun t => by simp [e,RatFunc.eval_algebraMap])
  have hlead : e P.leadingCoeff ≠ 0 := by
    simpa [e] using (FaithfulSMul.algebraMap_injective ℂ[X] (RatFunc ℂ)).ne hl
  have hne : rationalMero 0 (e P.leadingCoeff) ≠ 0 := (_root_.map_ne_zero _).mpr hlead
  refine ⟨e N / e P.leadingCoeff,?_⟩
  rw [map_div₀,div_eq_iff hne,mul_comm]
  apply Subtype.ext
  change (rationalMero 0 (e N)).val = (rationalMero 0 (e P.leadingCoeff)).val * Germ.ofFun θ
  rw [her,her]
  apply Germ.coe_eq.mpr
  have hout : ∀ᶠ z : ℂ in cofinite, z ∉ S := S.finite_toSet.compl_mem_cofinite
  filter_upwards [hout.filter_mono (nhdsNE_le_cofinite (0:ℂ)),he0] with z hz hez
  exact ((congrArg (P.leadingCoeff.eval z * ·) hez).symm.trans (hN z hz)).symm

end OMA.Bugeaud32RoundSix

theorem OMA.solution : OMA.R_Bugeaud32_adamczewski_faverjon_R1.H1 :=
  OMA.Bugeaud32RoundFive.h1_of_primitiveDiskRationality OMA.Bugeaud32RoundSix.primitiveDiskRationality
