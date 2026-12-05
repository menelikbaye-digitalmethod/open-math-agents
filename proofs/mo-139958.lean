import OMAStatements.S_mo_139958

/-!
For a root of unity, Selmer's irreducible trinomials remain irreducible after a
base change of coprime degree. For a parameter of infinite order, normalize by
scaling the variable. At a contracting place, a suitable power of every factor
constant tends to one exponentially. At expanding places, the root sizes and
the product formula control the heights of constants and ratios of constants
from nearby degrees. Northcott finiteness and a quadratic finite difference
then rule out reducibility at every degree.

The contracting-place estimate follows the trinomial reduction by UlteriorAI
(https://github.com/lefttosolve2/open-math-agents/pull/118344).
-/

open Polynomial

namespace OMA.Mo139958

open scoped NumberField
open Filter Topology NumberField Real


private theorem selmer_plus {k : ℕ} (hk : 0 < k) :
    Irreducible (X ^ (3 * k + 1) + X + 1 : ℚ[X]) := by
  let n := 3 * k + 1
  have hn : 1 < n := by dsimp [n]; omega
  have heq : (X ^ n + X + 1 : ℤ[X]) = trinomial 0 1 n 1 1 1 := by
    simp [trinomial]
    ring
  have hm : (X ^ n + X + 1 : ℤ[X]).Monic :=
    heq ▸ trinomial_monic zero_lt_one hn
  have hi : Irreducible (X ^ n + X + 1 : ℤ[X]) := by
    rw [heq]
    apply IsUnitTrinomial.irreducible_of_coprime' ⟨0, 1, n, zero_lt_one, hn, 1, 1, 1, rfl⟩
    rintro z ⟨hz, hr⟩
    rw [trinomial_mirror zero_lt_one hn (1 : ℤˣ).ne_zero (1 : ℤˣ).ne_zero] at hr
    simp [trinomial] at hz hr
    have hmul := congrArg (z * ·) hr
    have hquad : z ^ 2 + z + 1 = 0 := by
      simp only [mul_add, mul_one, mul_zero, ← pow_succ', Nat.sub_add_cancel hn.le] at hmul
      linear_combination (z + 1) * hz - hmul
    have hcube : z ^ 3 = 1 := by linear_combination (z - 1) * hquad
    have hzn : z ^ n = z := by simp [n, pow_succ, pow_mul, hcube]
    rw [hzn] at hz
    have : (3 : ℂ) = 0 := by linear_combination 4 * hquad - (2 * z + 1) * hz
    norm_num at this
  have hrat := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hm.isPrimitive).mp hi
  simpa [n] using hrat

private theorem irreducible_map_coprime (K : Type) [Field K] [NumberField K]
    {p : ℚ[X]} (hp : p.Monic) (hi : Irreducible p)
    (hc : p.natDegree.Coprime (Module.finrank ℚ K)) :
    Irreducible (p.map (algebraMap ℚ K)) := by
  let f := p.map (algebraMap ℚ K)
  have hf : f.Monic := hp.map _
  have hd : f.natDegree = p.natDegree := hp.natDegree_map _
  obtain ⟨q, hq, hqi, hdiv⟩ := f.exists_monic_irreducible_factor (by
    intro hu
    exact hi.natDegree_pos.ne' (hd ▸ natDegree_eq_zero_of_isUnit hu))
  let : Fact (Irreducible q) := ⟨hqi⟩
  let L := AdjoinRoot q
  let x : L := AdjoinRoot.root q
  let : FiniteDimensional K L := (AdjoinRoot.powerBasis hqi.ne_zero).finite
  have hfin : Module.finrank K L = q.natDegree :=
    (AdjoinRoot.powerBasis hqi.ne_zero).finrank
  have hpx : aeval x p = 0 := by
    rw [← aeval_map_algebraMap K x]
    change aeval (AdjoinRoot.root q) f = 0
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero]
    exact hdiv
  have hmin := minpoly.eq_of_irreducible_of_monic hi hpx hp
  have hn : p.natDegree ∣ Module.finrank ℚ L := by
    rw [hmin]
    exact minpoly.degree_dvd (show IsIntegral ℚ x from ⟨p, hp, hpx⟩)
  rw [← Module.finrank_mul_finrank ℚ K L, hfin] at hn
  have hle := Nat.le_of_dvd hqi.natDegree_pos (hc.dvd_of_dvd_mul_left hn)
  have hqf := eq_of_monic_of_dvd_of_natDegree_le hq hf hdiv (hd.trans_le hle)
  change Irreducible f
  rwa [hqf]

/-- A root-of-unity parameter always admits an irreducible trinomial. -/
theorem exists_irreducible_of_pow_eq_one {K : Type} [Field K] [NumberField K] {a : K}
    (ha : a ≠ 0) {m : ℕ} (hm : 0 < m) (ham : a ^ m = 1) :
    ∃ n : ℕ, 1 < n ∧ Irreducible ((X : K[X]) ^ n + X + C (a ^ n)) := by
  let d := Module.finrank ℚ K
  let n := 3 * (m * d) + 1
  have hd : 0 < d := Module.finrank_pos
  have hmd := Nat.mul_pos hm hd
  have hn : 1 < n := by dsimp [n]; omega
  let p : ℚ[X] := X ^ n + X + 1
  have hlow : (X + 1 : ℚ[X]).natDegree = 1 := by simpa using natDegree_X_add_C (1 : ℚ)
  have hdeg : p.natDegree = n := by
    change (X ^ n + X + 1 : ℚ[X]).natDegree = n
    rw [add_assoc, natDegree_add_eq_left_of_natDegree_lt, natDegree_X_pow]
    simpa only [hlow, natDegree_X_pow] using hn
  have hmon : p.Monic := by
    change (X ^ n + X + 1 : ℚ[X]).Monic
    rw [add_assoc]
    apply Monic.add_of_left (monic_X_pow _)
    apply degree_lt_degree
    simpa only [hlow, natDegree_X_pow] using hn
  have hc : p.natDegree.Coprime d := by
    rw [hdeg, show n = 1 + (3 * m) * d by dsimp [n]; ring]
    simp
  have hK := irreducible_map_coprime K hmon (selmer_plus hmd) hc
  have hpoly : Irreducible (X ^ n + X + 1 : K[X]) := by simpa [p] using hK
  have han : a ^ n = a := by
    rw [show n = m * (3 * d) + 1 by dsimp [n]; ring, pow_succ, pow_mul, ham, one_pow, one_mul]
  let : Invertible a := invertibleOfNonzero ha
  refine ⟨n, hn, (MulEquiv.irreducible_iff (algEquivCMulXAddC a 0).toMulEquiv).mp ?_⟩
  have he : algEquivCMulXAddC a 0 (X ^ n + X + C (a ^ n)) = (X ^ n + X + 1) * C a := by
    simp [algEquivCMulXAddC_apply, mul_pow, ← C_pow, han]
    ring
  change Irreducible (algEquivCMulXAddC a 0 (X ^ n + X + C (a ^ n)))
  rw [he, irreducible_mul_isUnit (isUnit_C.mpr (isUnit_iff_ne_zero.mpr ha))]
  exact hpoly

private theorem mul_close {F : Type*} [Field F] (v : AbsoluteValue F ℝ)
    {x y : F} {A B : ℝ} (hx : v (x - 1) ≤ A) (hy : v (y - 1) ≤ B) :
    v (x * y - 1) ≤ (1 + A) * (1 + B) - 1 := by
  calc
    _ = v ((x - 1) * (y - 1) + (x - 1) + (y - 1)) := by congr 1; ring
    _ ≤ (v ((x - 1) * (y - 1)) + v (x - 1)) + v (y - 1) :=
      (v.add_le _ _).trans (add_le_add (v.add_le _ _) le_rfl)
    _ ≤ A * B + A + B := by
      have hA := (v.nonneg _).trans hx
      rw [map_mul]
      gcongr
    _ = _ := by ring

private theorem prod_close {F : Type*} [Field F] (v : AbsoluteValue F ℝ) (s : Multiset F)
    (n : ℕ) {ε : ℝ} (he : ∀ z ∈ s, v (-(z ^ n) - 1) ≤ ε) :
    v (s.prod ^ (2 * n) - 1) ≤ (1 + ε) ^ (2 * s.card) - 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    have hz := he z (Multiset.mem_cons_self ..)
    have hz' : v (z ^ (2 * n) - 1) ≤ (1 + ε) ^ 2 - 1 := by
      simpa only [two_mul, pow_add, neg_mul_neg, sq] using mul_close v hz hz
    have hs := ih (fun x hx ↦ he x (Multiset.mem_cons_of_mem hx))
    have h := mul_close v hz' hs
    simpa [mul_pow, Nat.mul_add, Nat.add_mul, pow_add, mul_comm, add_comm] using h

/-- At a contracting place, every root has bounded size and its negative nth power is close to one. -/
private theorem small_place_bound {F : Type*} [Field F] [IsAlgClosed F]
    (v : AbsoluteValue F ℝ) {b : F} (hb : v b ≤ 1) (k : ℕ) {q : F[X]}
    (hq : q.Monic) (hdiv : q ∣ X ^ (k + 2) + C (b ^ (k + 1)) * X + 1)
    (hd : q.natDegree ≤ k + 2) :
    v ((q.coeff 0) ^ (2 * (k + 2)) - 1) ≤
      (1 + 2 * (v b) ^ (k + 1)) ^ (2 * (k + 2)) - 1 := by
  have hroot (z : F) (hz : z ∈ q.roots) : v (-(z ^ (k + 2)) - 1) ≤ 2 * (v b) ^ (k + 1) := by
    have he := ((mem_roots hq.ne_zero).mp hz).dvd hdiv
    have h : z ^ (k + 2) + b ^ (k + 1) * z + 1 = 0 := by simpa [IsRoot] using he
    have hvz : v z ≤ 2 := by
      by_contra! hg
      have hzpow : v z ^ (k + 2) ≤ v z + 1 := calc
        _ = v (-(b ^ (k + 1) * z + 1)) := by rw [← map_pow]; congr 1; linear_combination h
        _ ≤ v (b ^ (k + 1) * z) + v (1 : F) := by rw [map_neg_eq_map]; exact v.add_le _ _
        _ ≤ _ := by
          simp only [map_mul, map_pow, map_one]
          exact add_le_add (mul_le_of_le_one_left (v.nonneg _) (pow_le_one₀ (v.nonneg _) hb)) le_rfl
      have hlow : v z ^ 2 ≤ v z ^ (k + 2) := pow_le_pow_right₀ (by linarith) (by omega)
      nlinarith [hlow.trans hzpow, mul_pos (show 0 < v z - 2 by linarith) (show 0 < v z by linarith)]
    rw [show -(z ^ (k + 2)) - 1 = b ^ (k + 1) * z by linear_combination -h,
      map_mul, map_pow, mul_comm]
    gcongr
  have hs := prod_close v q.roots (k + 2) hroot
  have hsign : ((-1 : F) ^ q.natDegree) ^ (2 * (k + 2)) = 1 := by
    rw [← pow_mul, show q.natDegree * (2 * (k + 2)) = 2 * (q.natDegree * (k + 2)) by ring,
      pow_mul]
    simp
  rw [(IsAlgClosed.splits q).coeff_zero_eq_prod_roots_of_monic hq, mul_pow, hsign, one_mul]
  apply hs.trans
  have he : 1 ≤ 1 + 2 * (v b) ^ (k + 1) :=
    le_add_of_nonneg_right (mul_nonneg (by norm_num) (pow_nonneg (v.nonneg _) _))
  have hcard : q.roots.card ≤ k + 2 := (IsAlgClosed.splits q).natDegree_eq_card_roots ▸ hd
  exact sub_le_sub (pow_le_pow_right₀ he (Nat.mul_le_mul_left 2 hcard)) le_rfl

private theorem normalized_eq {R : Type*} [CommRing R] (b : R) (k : ℕ) :
    X ^ (k + 2) + C (b ^ (k + 1)) * X + 1 =
      trinomial 0 1 (k + 2) 1 (b ^ (k + 1)) 1 := by
  simp [trinomial]
  ring

private theorem scale_normalized {K : Type} [Field K] (b s : K) (k : ℕ) :
    (X ^ (k + 2) + C (b ^ (k + 1)) * X + 1).scaleRoots s =
      trinomial 0 1 (k + 2) (s ^ (k + 2)) ((b * s) ^ (k + 1)) 1 := by
  have hd : (X ^ (k + 2) + C (b ^ (k + 1)) * X + 1).natDegree = k + 2 := by
    rw [normalized_eq]
    exact trinomial_natDegree zero_lt_one (by omega) one_ne_zero
  ext i
  simp only [coeff_scaleRoots, hd, trinomial, pow_zero, mul_one, pow_one, C_1, one_mul,
    coeff_add, coeff_C, coeff_X_pow, coeff_X, coeff_C_mul, coeff_one, mul_pow]
  split_ifs <;> try subst i
  all_goals simp_all [pow_succ]

/-- Scaling roots clears denominators in the constant term of every monic factor. -/
private theorem factor_integral {K : Type} [Field K] [NumberField K] (b : K)
    (u s : 𝓞 K) (hbs : b * (s : K) = (u : K)) (k : ℕ) {q : K[X]}
    (hm : q.Monic) (hd : q.natDegree ≤ k + 2)
    (hdiv : q ∣ X ^ (k + 2) + C (b ^ (k + 1)) * X + 1) :
    IsIntegral ℤ ((s : K) ^ (k + 2) * q.coeff 0) := by
  let P := trinomial 0 1 (k + 2) (s ^ (k + 2)) (u ^ (k + 1)) 1
  have hP : P.Monic := trinomial_monic zero_lt_one (by omega)
  have hdvd : q.scaleRoots (s : K) ∣ P.map (algebraMap (𝓞 K) K) := by
    obtain ⟨g, hg⟩ := hdiv
    refine ⟨g.scaleRoots (s : K), ?_⟩
    rw [← mul_scaleRoots_of_noZeroDivisors, ← hg, scale_normalized, hbs]
    simp [P, trinomial]
  have h := isIntegral_trans (R := ℤ) _
    (isIntegral_coeff_of_dvd P _ hP ((monic_scaleRoots_iff _).2 hm) hdvd 0)
  rw [coeff_scaleRoots, Nat.sub_zero] at h
  have hsint : IsIntegral ℤ (s : K) := s.property
  have hi := h.mul (hsint.pow (k + 2 - q.natDegree))
  rwa [mul_assoc, ← pow_add, Nat.add_sub_of_le hd, mul_comm] at hi

private theorem linear_geometric_limit {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) :
    Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2) * t ^ k) atTop (𝓝 0) := by
  have h := tendsto_pow_const_mul_const_pow_of_abs_lt_one 1
    (show |t| < 1 by rwa [abs_of_nonneg ht])
  have hg := (tendsto_pow_atTop_nhds_zero_of_lt_one ht ht').const_mul (2 : ℝ)
  simpa [add_mul, pow_one] using h.add hg

private theorem small_product_eventually {t r : ℝ} (ht : 0 ≤ t) (htr : t < r) (hr : r < 1) :
    ∀ᶠ k : ℕ in atTop, (1 + 2 * t ^ (k + 1)) ^ (2 * (k + 2)) - 1 ≤ r ^ (k + 2) := by
  have hrp := ht.trans_lt htr
  have h1 := (linear_geometric_limit ht (htr.trans hr)).const_mul (4 * t)
  have h2 := (linear_geometric_limit (div_nonneg ht hrp.le) ((div_lt_one hrp).2 htr)).const_mul (8 * t)
  simp only [mul_zero] at h1 h2
  filter_upwards [h1.eventually_le_const (by norm_num : (0 : ℝ) < 1),
    h2.eventually_le_const (show 0 < r ^ 2 by positivity)] with k hk hk'
  let x := 2 * t ^ (k + 1)
  let m := 2 * (k + 2)
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hm : (m : ℝ) * x = (4 * t) * (((k : ℝ) + 2) * t ^ k) := by
    dsimp [x, m]; push_cast; ring
  have hmx : 0 ≤ (m : ℝ) * x := by positivity
  have hexp := Real.abs_exp_sub_one_le (x := m * x) (by rwa [abs_of_nonneg hmx, hm])
  calc
    (1 + x) ^ m - 1 ≤ (Real.exp x) ^ m - 1 := by
      gcongr
      simpa [add_comm] using Real.add_one_le_exp x
    _ = Real.exp (m * x) - 1 := by rw [Real.exp_nat_mul]
    _ ≤ 2 * ((m : ℝ) * x) := (le_abs_self _).trans (by simpa [abs_of_nonneg hmx] using hexp)
    _ = ((8 * t) * (((k : ℝ) + 2) * (t / r) ^ k)) * r ^ k := by
      rw [hm, div_pow]
      field_simp
      ring
    _ ≤ r ^ 2 * r ^ k := mul_le_mul_of_nonneg_right hk' (pow_nonneg hrp.le _)
    _ = _ := by ring

private theorem large_eventually {B : ℝ} (hB : 1 < B) :
    ∀ᶠ k : ℕ in atTop, ((k + 2 : ℕ) : ℝ) < B ^ (k + 1) := by
  have hBp : 0 < B := zero_lt_one.trans hB
  have h := linear_geometric_limit (inv_nonneg.mpr hBp.le) ((inv_lt_one₀ hBp).2 hB)
  filter_upwards [h.eventually_lt_const hBp] with k hk
  simp only [inv_pow, ← div_eq_mul_inv] at hk
  simpa [pow_succ, mul_comm] using (div_lt_iff₀ (pow_pos hBp k)).mp hk


open NumberField Real

/-- Northcott finiteness gives an expanding place by bounding the heights of all powers. -/
private theorem expanding_base {K : Type} [Field K] [NumberField K] {b : K}
    (hb : b ≠ 0) (ht : ∀ m : ℕ, 0 < m → b ^ m ≠ 1) :
    ∃ v : AbsoluteValue K ℝ, (IsInfinitePlace v ∨ IsFinitePlace v) ∧ 1 < v b := by
  classical
  by_contra! h
  have hi (v : InfinitePlace K) : max (v b) 1 = 1 := max_eq_right (h v.val (Or.inl v.isInfinitePlace))
  have hf (v : FinitePlace K) : max (v b) 1 = 1 := max_eq_right (h v.val (Or.inr v.isFinitePlace))
  have hheight : Height.mulHeight₁ b = 1 := by simp [NumberField.mulHeight₁_eq, hi, hf]
  have hfin := Northcott.finite_le (h := Height.mulHeight₁ (K := K)) 1
  let u : Kˣ := Units.mk0 b hb
  have hu : ¬ IsOfFinOrder u := by
    intro hh
    obtain ⟨m, hm, he⟩ := hh.exists_pow_eq_one
    exact ht m hm (congrArg Units.val he)
  have hinj : Function.Injective (fun k : ℕ ↦ b ^ k) :=
    Units.val_injective.comp (injective_pow_iff_not_isOfFinOrder.mpr hu)
  apply (Set.infinite_range_of_injective hinj)
  apply hfin.subset
  rintro _ ⟨k, rfl⟩
  simp [Height.mulHeight₁_pow, hheight]

private theorem extend_place {K : Type} [Field K] [NumberField K]
    {v : AbsoluteValue K ℝ} (hv : IsInfinitePlace v ∨ IsFinitePlace v)
    : ∃ w : AbsoluteValue (AlgebraicClosure K) ℝ, ∀ x : K,
      w (algebraMap K (AlgebraicClosure K) x) = v x := by
  classical
  rcases hv with ⟨σ, rfl⟩ | ⟨p, rfl⟩
  · let : Algebra K ℂ := σ.toAlgebra
    let φ : AlgebraicClosure K →ₐ[K] ℂ := IsAlgClosed.lift
    refine ⟨place φ.toRingHom, fun x ↦ ?_⟩
    change ‖φ (algebraMap K (AlgebraicClosure K) x)‖ = ‖σ x‖
    rw [φ.commutes]
    rfl
  · let F := p.adicCompletion K
    let σ : K →+* F := FinitePlace.embedding p
    obtain ⟨a, ha, ha₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot p.ne_bot
    have hau : ‖σ (a : K)‖ < 1 := (FinitePlace.norm_lt_one_iff_mem K p a).mpr ha
    have hap : 0 < ‖σ (a : K)‖ := norm_pos_iff.mpr (σ.injective.ne (by exact_mod_cast ha₀))
    let : NontriviallyNormedField F := { (inferInstance : NormedField F) with
      non_trivial := ⟨(σ (a : K))⁻¹, by rw [norm_inv]; exact (one_lt_inv₀ hap).mpr hau⟩ }
    let L := AlgebraicClosure F
    let : NormedField L := spectralNorm.normedField F L
    let ψ : K →+* L := (algebraMap F L).comp σ
    let : Algebra K L := ψ.toAlgebra
    let φ : AlgebraicClosure K →ₐ[K] L := IsAlgClosed.lift
    refine ⟨place φ.toRingHom, fun x ↦ ?_⟩
    change ‖φ (algebraMap K (AlgebraicClosure K) x)‖ = ‖σ x‖
    rw [φ.commutes]
    exact spectralNorm_extends (L := L) (σ x)

/-- Clearing a common denominator for an element and its inverse bounds its finite support. -/
private theorem finite_support_of_integral_multiples {K : Type} [Field K] [NumberField K]
    (s : 𝓞 K) (n : ℕ) {c : K} (hc : c ≠ 0)
    (hi : IsIntegral ℤ ((s : K) ^ n * c))
    (hi' : IsIntegral ℤ ((s : K) ^ n * c⁻¹))
    (w : FinitePlace K) (hw : w (s : K) = 1) : w c = 1 := by
  have hle {x : K} (hx : IsIntegral ℤ ((s : K) ^ n * x)) : w x ≤ 1 := by
    let z : 𝓞 K := ⟨(s : K) ^ n * x, hx⟩
    have h : w (z : K) ≤ 1 :=
      (w.norm_embedding_eq z) ▸ FinitePlace.norm_le_one K w.maximalIdeal z
    change w ((s : K) ^ n * x) ≤ 1 at h
    simpa only [map_mul, map_pow, hw, one_pow, one_mul] using h
  have h := hle hi'
  rw [map_inv₀] at h
  exact le_antisymm (hle hi) ((inv_le_one₀ (w.val.pos hc)).mp h)

private theorem irreducible_of_normalized {K : Type} [Field K] {a : K} (ha : a ≠ 0)
    (k : ℕ) (hk : Irreducible (X ^ (k + 2) + C ((a⁻¹) ^ (k + 1)) * X + 1)) :
    Irreducible ((X : K[X]) ^ (k + 2) + X + C (a ^ (k + 2))) := by
  let : Invertible a := invertibleOfNonzero ha
  apply (MulEquiv.irreducible_iff (algEquivCMulXAddC a 0).toMulEquiv).mp
  change Irreducible (algEquivCMulXAddC a 0 (X ^ (k + 2) + X + C (a ^ (k + 2))))
  have hc : C ((a⁻¹) ^ (k + 1)) * C (a ^ (k + 2)) = C a := by
    rw [← C_mul, pow_succ a (k + 1), ← mul_assoc]
    simp [ha]
  have he : algEquivCMulXAddC a 0 (X ^ (k + 2) + X + C (a ^ (k + 2))) =
      (X ^ (k + 2) + C ((a⁻¹) ^ (k + 1)) * X + 1) * C (a ^ (k + 2)) := by
    simp only [algEquivCMulXAddC_apply, C_0, add_zero, map_add, map_pow, aeval_X, aeval_C,
      Polynomial.algebraMap_eq, mul_pow]
    simp only [map_pow] at hc
    linear_combination -X * hc
  rw [he, irreducible_mul_isUnit (isUnit_C.mpr (isUnit_iff_ne_zero.mpr (pow_ne_zero _ ha)))]
  exact hk


private noncomputable def tri {F : Type*} [Field F] (b : F) (k : ℕ) : F[X] :=
  X ^ (k + 2) + C (b ^ (k + 1)) * X + 1

private theorem tri_monic {F : Type*} [Field F] (b : F) (k : ℕ) : (tri b k).Monic := by
  rw [tri, normalized_eq]
  exact trinomial_monic zero_lt_one (by omega)

private theorem tri_degree {F : Type*} [Field F] (b : F) (k : ℕ) :
    (tri b k).natDegree = k + 2 := by
  rw [tri, normalized_eq]
  exact trinomial_natDegree zero_lt_one (by omega) one_ne_zero

@[simp] private theorem tri_coeff_zero {F : Type*} [Field F] (b : F) (k : ℕ) :
    (tri b k).coeff 0 = 1 := by simp [tri, coeff_X_pow, coeff_X]

@[simp] private theorem map_tri {F L : Type*} [Field F] [Field L] (e : F →+* L)
    (b : F) (k : ℕ) : (tri b k).map e = tri (e b) k := by simp [tri]

private theorem root_eq {F : Type*} [Field F] {b z : F} {k : ℕ} {q : F[X]}
    (hq : q.Monic) (hdiv : q ∣ tri b k) (hz : z ∈ q.roots) :
    z ^ (k + 2) + b ^ (k + 1) * z + 1 = 0 := by
  simpa [tri, IsRoot] using ((mem_roots hq.ne_zero).mp hz).dvd hdiv

private theorem root_ne {F : Type*} [Field F] {b z : F} {k : ℕ} {q : F[X]}
    (hq : q.Monic) (hdiv : q ∣ tri b k) (hz : z ∈ q.roots) : z ≠ 0 := by
  rintro rfl
  have he := root_eq hq hdiv hz
  simp at he

private theorem log_coeff {F : Type*} [Field F] [IsAlgClosed F] (v : AbsoluteValue F ℝ)
    {b : F} {k : ℕ} {q : F[X]} (hq : q.Monic) (hdiv : q ∣ tri b k) :
    log (v (q.coeff 0)) = (q.roots.map (fun z ↦ log (v z))).sum := by
  rw [(IsAlgClosed.splits q).coeff_zero_eq_prod_roots_of_monic hq, map_mul, map_pow]
  simp only [map_neg_eq_map, map_one, one_pow, one_mul, map_multiset_prod]
  rw [log_multiset_prod (by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hx
    exact (v.pos (root_ne hq hdiv hz)).ne')]
  simp

private theorem log_near_one {t : ℝ} (ht : |t - 1| ≤ 1 / 2) : |log t| ≤ 1 := by
  have h := abs_le.mp ht
  have ha : 1 / 2 ≤ t := by linarith
  have hb : t ≤ 2 := by linarith
  have h2 := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  have hl := log_le_log (by norm_num : (0 : ℝ) < 1 / 2) ha
  have hu := log_le_log (by positivity : 0 < t) hb
  rw [log_div (by norm_num) (by norm_num), log_one, zero_sub] at hl
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem le_log_two {F : Type*} [Field F] (v : AbsoluteValue F ℝ)
    {b z : F} {k : ℕ} (hb : v b ≤ 1) (hz : z ^ (k + 2) + b ^ (k + 1) * z + 1 = 0) :
    ((k : ℝ) + 1) * log (v z) ≤ 1 := by
  by_cases h : v z ≤ 1
  · have hh := log_nonpos (v.nonneg z) h
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hh).trans (by norm_num)
  have hz0 : 0 < v z := by linarith
  have he : z ^ (k + 2) = -(b ^ (k + 1) * z + 1) := by linear_combination hz
  have hh : v z ^ (k + 2) ≤ 2 * v z := calc
    _ = v (-(b ^ (k + 1) * z + 1)) := by rw [← map_pow, he]
    _ ≤ v b ^ (k + 1) * v z + 1 := by
      rw [map_neg_eq_map]; simpa only [map_mul, map_pow, map_one] using v.add_le (b ^ (k + 1) * z) 1
    _ ≤ _ := by
      have := mul_le_of_le_one_left hz0.le (pow_le_one₀ (v.nonneg b) hb (n := k + 1))
      linarith
  rw [show k + 2 = (k + 1) + 1 by omega, pow_succ] at hh
  have hle := log_le_log (pow_pos hz0 (k + 1)) (le_of_mul_le_mul_right hh hz0)
  rw [log_pow, Nat.cast_add, Nat.cast_one] at hle
  linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

private theorem log_coeff_upper {F : Type*} [Field F] [IsAlgClosed F] (v : AbsoluteValue F ℝ)
    {b : F} {k : ℕ} (hb : v b ≤ 1) {q : F[X]} (hq : q.Monic) (hdiv : q ∣ tri b k) :
    log (v (q.coeff 0)) ≤ 2 := by
  have hd := (natDegree_le_of_dvd hdiv (tri_monic b k).ne_zero).trans_eq (tri_degree b k)
  rw [log_coeff v hq hdiv]
  have h := Multiset.sum_le_card_nsmul (s := q.roots.map (fun z ↦ log (v z)))
    (n := 1 / ((k : ℝ) + 1)) (by
      simp only [Multiset.mem_map, forall_exists_index, and_imp]
      rintro _ z hz rfl
      apply (le_div_iff₀ (by positivity)).mpr
      rw [mul_comm]
      exact le_log_two v hb (root_eq hq hdiv hz))
  rw [Multiset.card_map, ← (IsAlgClosed.splits q).natDegree_eq_card_roots, nsmul_eq_mul] at h
  have hd' : (q.natDegree : ℝ) ≤ (k : ℝ) + 2 := by exact_mod_cast hd
  refine h.trans ((mul_le_mul_of_nonneg_right hd' (by positivity)).trans ?_)
  rw [mul_one_div, div_le_iff₀ (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) k]

/-- At an expanding place the roots in the unit ball are small, and the other roots
have absolute value close to that of the parameter. -/
private theorem expanded_root {F : Type*} [Field F] (v : AbsoluteValue F ℝ)
    {b z : F} {k : ℕ} (hb : 1 < v b) (hB : 4 ≤ v b ^ (k + 1)) (hzn : z ≠ 0)
    (hz : z ^ (k + 2) + b ^ (k + 1) * z + 1 = 0) :
    |log (v z) - (if v z ≤ 1 then -((k : ℝ) + 1) else 1) * log (v b)| ≤
      if v z ≤ 1 then 1 else 1 / ((k : ℝ) + 1) := by
  have hv := v.pos hzn
  have hb0 : 0 < v b := by linarith
  have hbz : b ^ (k + 1) * z ≠ 0 := by
    exact mul_ne_zero (pow_ne_zero _ (fun h ↦ by norm_num [h] at hb)) hzn
  split_ifs with hs
  · have he : b ^ (k + 1) * z - (-1) = -(z ^ (k + 2)) := by linear_combination hz
    have hu := (v.le_sub (b ^ (k + 1) * z) (-1))
    simp only [he, map_neg_eq_map, map_pow, map_mul, map_one] at hu
    have hpow : v z ^ (k + 2) ≤ 1 := pow_le_one₀ hv.le hs
    have hsmall : v z ≤ 1 / 2 := by
      nlinarith [mul_le_mul_of_nonneg_right hB hv.le]
    have hn : v z ^ (k + 2) ≤ 1 / 2 := by
      rw [pow_succ]
      nlinarith [mul_le_mul_of_nonneg_right (pow_le_one₀ hv.le hs (n := k + 1)) hv.le]
    have h := v.abs_abv_sub_le_abv_sub (b ^ (k + 1) * z) (-1)
    simp only [he, map_neg_eq_map, map_pow, map_one] at h
    have hl := log_near_one (h.trans hn)
    rw [map_mul, map_pow, log_mul (pow_pos hb0 _).ne' hv.ne', log_pow, Nat.cast_add, Nat.cast_one] at hl
    convert hl using 2
    ring
  · have he : z ^ (k + 1) / b ^ (k + 1) - (-1) = - (b ^ (k + 1) * z)⁻¹ := by
      have hb₁ : b ≠ 0 := fun h ↦ by norm_num [h] at hb
      field_simp
      rw [pow_succ z (k + 1)] at hz
      linear_combination hz
    have hr := v.abs_abv_sub_le_abv_sub (z ^ (k + 1) / b ^ (k + 1)) (-1)
    simp only [he, map_neg_eq_map, map_one, map_div₀, map_pow, map_inv₀, map_mul] at hr
    have hp : 4 ≤ v b ^ (k + 1) * v z := by
      exact hB.trans (le_mul_of_one_le_right (pow_nonneg hb0.le _) (le_of_not_ge hs))
    have hhalf : (v b ^ (k + 1) * v z)⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    have h := log_near_one (hr.trans hhalf)
    rw [log_div (pow_pos hv _).ne' (pow_pos hb0 _).ne', log_pow, log_pow,
      Nat.cast_add, Nat.cast_one, ← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (k : ℝ) + 1)] at h
    rw [one_mul, le_div_iff₀ (by positivity), mul_comm]
    exact h

private theorem expanded_sum {F : Type*} [Field F] (v : AbsoluteValue F ℝ)
    {b : F} {k : ℕ} (hb : 1 < v b) (hB : 4 ≤ v b ^ (k + 1)) (s : Multiset F)
    (hs : ∀ z ∈ s, z ≠ 0 ∧ z ^ (k + 2) + b ^ (k + 1) * z + 1 = 0) :
    let m := (s.filter (fun z ↦ v z ≤ 1)).card
    |(s.map (fun z ↦ log (v z))).sum - ((s.card : ℝ) - (k + 2) * m) * log (v b)| ≤
      m + (s.card : ℝ) / ((k : ℝ) + 1) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    have h := hs z (Multiset.mem_cons_self ..)
    have hz := expanded_root v hb hB h.1 h.2
    have hi := ih (fun y hy ↦ hs y (Multiset.mem_cons_of_mem hy))
    dsimp only at hi ⊢
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
    by_cases hz' : v z ≤ 1
    · simp only [hz', if_true, Multiset.filter_cons_of_pos, Multiset.card_cons, Nat.cast_add,
        Nat.cast_one] at hz ⊢
      calc
        _ = |(log (v z) - -((k : ℝ) + 1) * log (v b)) +
            ((s.map (fun z ↦ log (v z))).sum -
              ((s.card : ℝ) - (k + 2) * (s.filter (fun z ↦ v z ≤ 1)).card) * log (v b))| := by
          congr 1
          ring
        _ ≤ _ := (abs_add_le ..).trans (by
          rw [add_div]
          linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 1) (by positivity : 0 ≤ (k : ℝ) + 1)])
    · simp only [hz', if_false, one_mul] at hz
      rw [Multiset.filter_cons_of_neg (p := fun z ↦ v z ≤ 1) _ hz']
      calc
        _ = |(log (v z) - log (v b)) +
            ((s.map (fun z ↦ log (v z))).sum -
              ((s.card : ℝ) - (k + 2) * (s.filter (fun z ↦ v z ≤ 1)).card) * log (v b))| := by
          congr 1
          ring
        _ ≤ _ := (abs_add_le ..).trans (by rw [add_div]; linarith)

private theorem expanded_factor {F : Type*} [Field F] [IsAlgClosed F] (v : AbsoluteValue F ℝ)
    {b : F} {k : ℕ} (hb : 1 < v b) (hB : 4 ≤ v b ^ (k + 1))
    {q : F[X]} (hq : q.Monic) (hdiv : q ∣ tri b k) :
    let m := (q.roots.filter (fun z ↦ v z ≤ 1)).card
    |log (v (q.coeff 0)) - ((q.natDegree : ℝ) - (k + 2) * m) * log (v b)| ≤ m + 2 := by
  have hd := (natDegree_le_of_dvd hdiv (tri_monic b k).ne_zero).trans_eq (tri_degree b k)
  have h := expanded_sum v hb hB q.roots (fun z hz ↦ ⟨root_ne hq hdiv hz, root_eq hq hdiv hz⟩)
  dsimp only at h ⊢
  rw [← log_coeff v hq hdiv, ← (IsAlgClosed.splits q).natDegree_eq_card_roots] at h
  refine h.trans (add_le_add_right ?_ _)
  rw [div_le_iff₀ (by positivity)]
  have hd' : (q.natDegree : ℝ) ≤ (k : ℝ) + 2 := by exact_mod_cast hd
  linarith [Nat.cast_nonneg (α := ℝ) k]

private theorem expanded_count {F : Type*} [Field F] [IsAlgClosed F] (v : AbsoluteValue F ℝ)
    {b : F} {k : ℕ} (hb : 1 < v b) (hB : 4 ≤ v b ^ (k + 1))
    (hk : 5 < ((k : ℝ) + 2) * log (v b)) :
    (((tri b k).roots).filter (fun z ↦ v z ≤ 1)).card = 1 := by
  let m := ((tri b k).roots.filter (fun z ↦ v z ≤ 1)).card
  change m = 1
  have h := expanded_factor v hb hB (tri_monic b k) (dvd_refl _)
  simp only [tri_degree, tri_coeff_zero, map_one, log_one, zero_sub, abs_neg, Nat.cast_add,
    Nat.cast_ofNat] at h
  change |((k : ℝ) + 2 - (k + 2) * (m : ℝ)) * log (v b)| ≤ (m : ℝ) + 2 at h
  rw [show ((k : ℝ) + 2 - (k + 2) * (m : ℝ)) * log (v b) =
    (1 - (m : ℝ)) * ((k + 2) * log (v b)) by ring, abs_mul,
    abs_of_pos (by linarith : 0 < ((k : ℝ) + 2) * log (v b))] at h
  by_contra hn
  rcases Nat.eq_zero_or_pos m with hm | hm
  · simp [hm] at h
    linarith
  · have hm' : (2 : ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
    rw [abs_of_nonpos (by linarith)] at h
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ m - 1 by linarith)
      (show 0 ≤ ((k : ℝ) + 2) * log (v b) - 5 by linarith)]

private abbrev PlaceIndex {K : Type} [Field K] [NumberField K]
    (S : Finset (FinitePlace K)) := InfinitePlace K ⊕ ↥S

private def placeVal {K : Type} [Field K] [NumberField K] {S : Finset (FinitePlace K)} :
    PlaceIndex S → AbsoluteValue K ℝ
  | .inl v => v.val
  | .inr v => v.val.val

private noncomputable def placeWeight {K : Type} [Field K] [NumberField K] {S : Finset (FinitePlace K)} :
    PlaceIndex S → ℕ
  | .inl v => v.mult
  | .inr _ => 1

private theorem placeWeight_pos {K : Type} [Field K] [NumberField K]
    {S : Finset (FinitePlace K)} (i : PlaceIndex S) : 0 < placeWeight i := by
  cases i with
  | inl v => exact v.mult_pos
  | inr v => exact Nat.one_pos

private theorem sum_log_places {K : Type} [Field K] [NumberField K]
    (S : Finset (FinitePlace K)) {x : K} (hx : x ≠ 0)
    (hS : ∀ w ∉ S, (w : FinitePlace K) x = 1) :
    ∑ i : PlaceIndex S, (placeWeight i : ℝ) * log (placeVal i x) = 0 := by
  classical
  have hs : Function.mulSupport (fun w : FinitePlace K ↦ w x) ⊆ S := by
    intro w hw
    by_contra hn
    exact hw (hS w hn)
  have h := NumberField.prod_abs_eq_one hx
  rw [finprod_eq_prod_of_mulSupport_subset _ hs] at h
  have he := congrArg log h
  rw [log_mul (Finset.prod_ne_zero_iff.mpr (fun w _ ↦ pow_ne_zero _ (w.val.pos hx).ne'))
      (Finset.prod_ne_zero_iff.mpr (fun w _ ↦ (w.val.pos hx).ne')),
    log_prod (fun w _ ↦ pow_ne_zero _ (w.val.pos hx).ne'),
    log_prod (fun w _ ↦ (w.val.pos hx).ne'), log_one] at he
  rw [Fintype.sum_sum_type]
  simp only [placeWeight, placeVal, Nat.cast_one, one_mul]
  rw [Finset.sum_coe_sort S (fun w : FinitePlace K ↦ log (w.val x))]
  simpa only [log_pow, InfinitePlace.coe_apply, FinitePlace.coe_apply] using he

private theorem height_of_place_bound {K : Type} [Field K] [NumberField K]
    (S : Finset (FinitePlace K)) {x : K} (hS : ∀ w ∉ S, (w : FinitePlace K) x = 1)
    {B : ℝ} (hB : ∀ i : PlaceIndex S, |log (placeVal i x)| ≤ B) :
    Height.logHeight₁ x ≤ ∑ i : PlaceIndex S, (placeWeight i : ℝ) * B := by
  classical
  have hs : Function.support (fun w : FinitePlace K ↦ log⁺ (w x)) ⊆ S := by
    intro w hw
    by_contra hn
    exact hw (by simp [hS w hn])
  rw [NumberField.logHeight₁_eq, finsum_eq_sum_of_support_subset _ hs, Fintype.sum_sum_type]
  rw [← Finset.sum_coe_sort S (fun w : FinitePlace K ↦ log⁺ (w x))]
  simp only [placeWeight, Nat.cast_one, one_mul]
  refine add_le_add (Finset.sum_le_sum fun w _ ↦ ?_) (Finset.sum_le_sum fun w _ ↦ ?_)
  · apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have h : |log (w x)| ≤ B := hB (.inl w)
    exact max_le ((abs_nonneg _).trans h) ((le_abs_self _).trans h)
  · have h : |log ((w : FinitePlace K) x)| ≤ B := hB (.inr w)
    exact max_le ((abs_nonneg _).trans h) ((le_abs_self _).trans h)

private theorem log_coeff_pos {F : Type*} [Field F] [IsAlgClosed F] (v : AbsoluteValue F ℝ)
    {b : F} {k : ℕ} {q : F[X]} (hq : q.Monic) (hdiv : q ∣ tri b k) (hd : 0 < q.natDegree)
    (hm : (q.roots.filter (fun z ↦ v z ≤ 1)).card = 0) : 0 < log (v (q.coeff 0)) := by
  rw [log_coeff v hq hdiv]
  have hcard : 0 < (q.roots.map (fun z ↦ log (v z))).card := by
    rwa [Multiset.card_map, ← (IsAlgClosed.splits q).natDegree_eq_card_roots]
  have hp : ∀ x ∈ q.roots.map (fun z ↦ log (v z)), 0 < x := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hx
    apply log_pos
    by_contra! h
    have hm' := Multiset.card_eq_zero.mp hm
    have hh := (Multiset.mem_filter (p := fun z ↦ v z ≤ 1)).mpr ⟨hz, h⟩
    rw [hm'] at hh
    exact Multiset.notMem_zero _ hh
  generalize q.roots.map (fun z ↦ log (v z)) = s at hp hcard ⊢
  cases s using Multiset.induction_on with
  | empty => simp at hcard
  | cons x s =>
      rw [Multiset.sum_cons]
      exact add_pos_of_pos_of_nonneg (hp x (Multiset.mem_cons_self ..))
        (Multiset.sum_nonneg fun y hy ↦ (hp y (Multiset.mem_cons_of_mem hy)).le)

private noncomputable def flag (e : Bool) : ℝ := if e then 1 else 0

private theorem factor_choices {K : Type} [Field K] [NumberField K]
    (b : K) (S : Finset (FinitePlace K)) (i₀ : PlaceIndex S) (hi₀ : 1 < placeVal i₀ b)
    (hbad : ∀ k, ¬ Irreducible (tri b k))
    (hS : ∀ (k : ℕ) {q g : K[X]}, q.Monic → g.Monic → q * g = tri b k →
      ∀ w ∉ S, (w : FinitePlace K) (q.coeff 0) = 1)
    (v : AbsoluteValue K ℝ) (hv : IsInfinitePlace v ∨ IsFinitePlace v) (hvb : v b < 1) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ᶠ k : ℕ in atTop,
      ∃ (c : K) (d : ℕ) (e : PlaceIndex S → Bool),
        c ≠ 0 ∧ (∀ w ∉ S, (w : FinitePlace K) c = 1) ∧ e i₀ = false ∧
        0 < log (placeVal i₀ c) ∧
        (∀ i, |log (placeVal i c) -
          ((d : ℝ) - ((k : ℝ) + 2) * flag (e i)) * log (max 1 (placeVal i b))| ≤ 3) ∧
        v (c ^ (2 * (k + 2)) - 1) ≤ r ^ (k + 2) := by
  classical
  let E := algebraMap K (AlgebraicClosure K)
  have hext (i : PlaceIndex S) :
      ∃ V : AbsoluteValue (AlgebraicClosure K) ℝ, ∀ x : K, V (E x) = placeVal i x := by
    cases i with
    | inl w => exact extend_place (Or.inl w.isInfinitePlace)
    | inr w => exact extend_place (Or.inr w.val.isFinitePlace)
  choose V hV using hext
  obtain ⟨W, hW⟩ := extend_place hv
  change ∀ x : K, W (E x) = v x at hW
  let r := (v b + 1) / 2
  have hr₀ : v b < r := by dsimp [r]; linarith
  have hr₁ : r < 1 := by dsimp [r]; linarith
  refine ⟨r, (v.nonneg b).trans hr₀.le, hr₁, ?_⟩
  have hbig : ∀ᶠ k : ℕ in atTop, ∀ i : PlaceIndex S, 1 < placeVal i b →
      4 ≤ (placeVal i b) ^ (k + 1) ∧ 5 < ((k : ℝ) + 2) * log (placeVal i b) := by
    rw [Filter.eventually_all]
    intro i
    by_cases h : 1 < placeVal i b
    · obtain ⟨N, hN⟩ := exists_nat_gt (5 / log (placeVal i b))
      filter_upwards [large_eventually h, eventually_ge_atTop (max 2 N)] with k hk hkn _
      have hN' : (N : ℝ) ≤ k := by exact_mod_cast (le_max_right 2 N).trans hkn
      have hk' : (4 : ℝ) ≤ (k + 2 : ℕ) := by exact_mod_cast (show 4 ≤ k + 2 by omega)
      exact ⟨hk'.trans hk.le, by
        have := (div_lt_iff₀ (log_pos h)).mp (hN.trans_le hN')
        nlinarith [log_pos h]⟩
    · exact Eventually.of_forall fun _ h' ↦ (h h').elim
  filter_upwards [hbig, small_product_eventually (v.nonneg b) hr₀ hr₁] with k hk hsmall
  have fac : ∃ q g : K[X], q.Monic ∧ g.Monic ∧ q * g = tri b k ∧
      0 < q.natDegree ∧ 0 < g.natDegree := by
    have hh := hbad k
    rw [(tri_monic b k).irreducible_iff_natDegree, not_and_or] at hh
    rcases hh with hh | hh
    · push Not at hh
      have hd := tri_degree b k
      rw [hh, natDegree_one] at hd
      omega
    · push Not at hh
      obtain ⟨q, g, hq, hg, he, hqd, hgd⟩ := hh
      exact ⟨q, g, hq, hg, he, Nat.pos_of_ne_zero hqd, Nat.pos_of_ne_zero hgd⟩
  obtain ⟨q, g, hq, hg, he, hqd, hgd⟩ := fac
  let m (i : PlaceIndex S) (p : K[X]) :=
    (((p.map E).roots).filter (fun z ↦ V i z ≤ 1)).card
  have hmap {p t : K[X]} (h : p * t = tri b k) :
      p.map E * t.map E = tri (E b) k := by simpa using congrArg (Polynomial.map E) h
  have hcount {p t : K[X]} (hp : p.Monic) (ht : t.Monic) (h : p * t = tri b k)
      (i : PlaceIndex S) (hi : 1 < placeVal i b) : m i p + m i t = 1 := by
    have hi' : 1 < V i (E b) := (hV i b).symm ▸ hi
    have hh := expanded_count (V i) hi' (by rw [hV]; exact (hk i hi).1)
      (by rw [hV]; exact (hk i hi).2)
    rw [← hmap h, roots_mul (mul_ne_zero (hp.map E).ne_zero (ht.map E).ne_zero),
      Multiset.filter_add, Multiset.card_add] at hh
    exact hh
  have hselect : ∃ p t : K[X], p.Monic ∧ t.Monic ∧ p * t = tri b k ∧
      0 < p.natDegree ∧ m i₀ p = 0 := by
    have hc := hcount hq hg he i₀ hi₀
    by_cases hm : m i₀ q = 0
    · exact ⟨q, g, hq, hg, he, hqd, hm⟩
    · exact ⟨g, q, hg, hq, (mul_comm g q).trans he, hgd, by omega⟩
  obtain ⟨p, t, hp, ht, hpt, hpd, hm₀⟩ := hselect
  have hmul : p.coeff 0 * t.coeff 0 = 1 := by
    simpa [coeff_mul] using congrArg (fun p : K[X] ↦ p.coeff 0) hpt
  have hpn := left_ne_zero_of_mul_eq_one hmul
  have hinv : t.coeff 0 = (p.coeff 0)⁻¹ := eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact hmul)
  let e (i : PlaceIndex S) := decide (1 < placeVal i b ∧ m i p = 1)
  have hdiv : p.map E ∣ tri (E b) k := ⟨t.map E, (hmap hpt).symm⟩
  refine ⟨p.coeff 0, p.natDegree, e, hpn, hS k hp ht hpt, by simp [e, hm₀], ?_, ?_, ?_⟩
  · have hh := log_coeff_pos (V i₀) (hp.map E) hdiv (by simpa using hpd) hm₀
    simpa only [coeff_map, hV] using hh
  · intro i
    by_cases hi : 1 < placeVal i b
    · have hmi := hcount hp ht hpt i hi
      have hh := expanded_factor (V i) (b := E b) (by rwa [hV])
        (by rw [hV]; exact (hk i hi).1) (hp.map E) hdiv
      dsimp only at hh
      simp only [coeff_map, hV, natDegree_map (f := E)] at hh
      change |log (placeVal i (p.coeff 0)) - ((p.natDegree : ℝ) -
        ((k : ℝ) + 2) * (m i p : ℝ)) * log (placeVal i b)| ≤ (m i p : ℝ) + 2 at hh
      rw [max_eq_right hi.le]
      have h_cases : m i p = 0 ∨ m i p = 1 := by omega
      rcases h_cases with hm | hm <;> simpa [e, flag, hi, hm] using hh.trans (by norm_num [hm])
    · have hb : V i (E b) ≤ 1 := (hV i b).trans_le (le_of_not_gt hi)
      have hh := log_coeff_upper (V i) hb (hp.map E) hdiv
      have htdiv : t.map E ∣ tri (E b) k := ⟨p.map E, (hmap hpt).symm.trans (mul_comm ..)⟩
      have hh' := log_coeff_upper (V i) hb (ht.map E) htdiv
      simp only [coeff_map, hV] at hh hh'
      rw [hinv, map_inv₀, log_inv] at hh'
      simp only [max_eq_left (le_of_not_gt hi), log_one, mul_zero, sub_zero]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have hd : p.natDegree ≤ k + 2 :=
      (natDegree_le_of_dvd ⟨t, hpt.symm⟩ (tri_monic b k).ne_zero).trans_eq (tri_degree b k)
    have hh := small_place_bound W (b := E b) (by rw [hW]; exact hvb.le) k
      (hp.map E) (by simpa [tri] using hdiv) (by simpa using hd)
    simp only [coeff_map, ← map_pow, ← map_one E, ← map_sub, hW] at hh
    rw [map_pow] at hh
    exact hh.trans hsmall

/-- A fixed element of infinite order cannot have three shifted quadratic powers
converging to one along the same filter, as their finite difference is a nonzero constant power. -/
private theorem quadratic_avoidance {F A : Type*} [NormedField F] [Finite A]
    (u : A → F) (p q : A → ℕ) (hu : ∀ a i, 0 < i → u a ^ i ≠ 1)
    (z : A → ℕ → F) (hz : ∀ a, Tendsto (z a) atTop (𝓝 1))
    (h : ∀ᶠ n : ℕ in atTop, ∃ a, u a ^ (2 * ((n + p a) * (n + q a))) = z a n) :
    False := by
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have aux (i : ℕ) : ∃ a : A, ∀ᶠ n : ℕ in U,
      u a ^ (2 * ((n + i + p a) * (n + i + q a))) = z a (n + i) := by
    apply Ultrafilter.eventually_exists_iff.mp
    exact ((tendsto_add_atTop_nat i).eventually h).filter_mono hU
  choose color hc using aux
  obtain ⟨a, ha⟩ := Finite.exists_infinite_fiber color
  have ha' : (color ⁻¹' ({a} : Set A)).Infinite := Set.infinite_coe_iff.mp ha
  obtain ⟨i, hi⟩ := ha'.nonempty
  obtain ⟨j, hj, hij⟩ := ha'.exists_gt i
  obtain ⟨k, hk, hjk⟩ := ha'.exists_gt j
  have converge (r : ℕ) (hr : color r = a) :
      Tendsto (fun n : ℕ ↦ u a ^ (2 * ((n + r + p a) * (n + r + q a)))) U (𝓝 1) := by
    have hbound := hc r
    rw [hr] at hbound
    exact (((hz a).comp (tendsto_add_atTop_nat r)).mono_left hU).congr' (hbound.mono fun _ h ↦ h.symm)
  let E (r n : ℕ) := 2 * ((n + r + p a) * (n + r + q a))
  have hi' : Tendsto (fun n ↦ u a ^ E i n) U (𝓝 1) := converge i hi
  have hj' : Tendsto (fun n ↦ u a ^ E j n) U (𝓝 1) := converge j hj
  have hk' : Tendsto (fun n ↦ u a ^ E k n) U (𝓝 1) := converge k hk
  let d := 2 * (j - i) * (k - j) * (k - i)
  have hd : 0 < d := by dsimp [d]; exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.sub_pos_of_lt hij)) (Nat.sub_pos_of_lt hjk)) (Nat.sub_pos_of_lt (hij.trans hjk))
  have he (n : ℕ) :
      E i n * (k - j) + E k n * (j - i) = E j n * (k - i) + d := by
    zify [hij.le, hjk.le, hij.le.trans hjk.le]
    dsimp [E, d]
    push_cast [Int.ofNat_sub hij.le, Int.ofNat_sub hjk.le, Int.ofNat_sub (hij.le.trans hjk.le)]
    ring
  have ht₁ := (hi'.pow (k - j)).mul (hk'.pow (j - i))
  have ht₂ := (hj'.pow (k - i)).mul (tendsto_const_nhds (x := u a ^ d) (f := (U : Filter ℕ)))
  simp only [one_pow, mul_one, one_mul] at ht₁ ht₂
  apply hu a d hd
  refine (tendsto_nhds_unique ht₁ (ht₂.congr ?_)).symm
  intro n
  simp only [← pow_mul, ← pow_add, he]

private theorem near_pow {F : Type*} [Field F] (v : AbsoluteValue F ℝ) (x : F)
    {ε : ℝ} (hx : v (x - 1) ≤ ε) (m : ℕ) :
    v (x ^ m - 1) ≤ (1 + ε) ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_succ]
    have h := mul_close v ih hx
    linarith only [h]

private theorem cross_converges {F : Type*} [NormedField F] (c : ℕ → F)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (T : ℕ)
    (hc : ∀ n, ‖c n ^ (2 * (n + T + 2)) - 1‖ ≤ r ^ (n + T + 2))
    (i j : ℕ) :
    Tendsto (fun n : ℕ ↦ c (n + i) ^ (2 * ((n + i + T + 2) * (n + j + T + 2))))
      atTop (𝓝 1) := by
  let s := (r + 1) / 2
  have hrs : r < s := by dsimp [s]; linarith
  have hs : s < 1 := by dsimp [s]; linarith
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (g := fun n : ℕ ↦ s ^ (n + i + T + 2)) ?_
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (hr.trans hrs.le) hs).comp
      (by simpa [Nat.add_assoc] using tendsto_add_atTop_nat (i + T + 2)))
  have hb := (tendsto_add_atTop_nat (i + T)).eventually (small_product_eventually hr hrs hs)
  filter_upwards [hb, eventually_ge_atTop j] with n hn hn'
  have hexp : n + j + T + 2 ≤ 2 * (n + i + T + 2) := by omega
  have h := near_pow (place (RingHom.id F)) (c (n + i) ^ (2 * (n + i + T + 2)))
    (hc (n + i)) (n + j + T + 2)
  change ‖(c (n + i) ^ (2 * (n + i + T + 2))) ^ (n + j + T + 2) - 1‖ ≤ _ at h
  rw [← pow_mul, Nat.mul_assoc] at h
  apply h.trans
  have hle : r ^ (n + i + T + 2) ≤ 2 * r ^ (n + (i + T) + 1) := by
    rw [show n + i + T + 2 = (n + (i + T) + 1) + 1 by omega, pow_succ]
    exact mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hr _) |>.trans_eq (mul_comm ..)
  refine le_trans (b := (1 + 2 * r ^ (n + (i + T) + 1)) ^
    (2 * (n + (i + T) + 2)) - 1) ?_ (by simpa only [Nat.add_assoc] using hn)
  apply sub_le_sub_right
  exact (pow_le_pow_left₀ (by positivity) (add_le_add_right hle 1) _).trans
    (pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity) : 1 ≤ 1 + 2 * r ^ (n + (i + T) + 1))
      (by omega))

private theorem abs_sub_model {x y a b : ℝ} (hx : |x - a| ≤ 3) (hy : |y - b| ≤ 3) :
    |(x - y) - (a - b)| ≤ 6 := by
  rw [show (x - y) - (a - b) = (x - a) - (y - b) by ring]
  exact (abs_sub ..).trans (by linarith)

private theorem log_eq_zero_of_pow_eq_one {F : Type*} [Field F] (v : AbsoluteValue F ℝ)
    {x : F} {m : ℕ} (hm : 0 < m) (h : x ^ m = 1) :
    log (v x) = 0 := by
  have he := congrArg (fun y ↦ log (v y)) h
  simp only [map_pow, map_one, log_one, log_pow, mul_eq_zero] at he
  exact he.resolve_left (by exact_mod_cast hm.ne')

private theorem model_sum {I : Type*} [Fintype I] (w L v : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (d n : ℝ) (e : I → Bool)
    (hv : ∑ i, w i * v i = 0)
    (h : ∀ i, |v i - (d - n * flag (e i)) * L i| ≤ 3) :
    |d * (∑ i, w i * L i) - n * ∑ i, w i * flag (e i) * L i| ≤ ∑ i, w i * 3 := by
  classical
  have heq : ∑ i, w i * (v i - (d - n * flag (e i)) * L i) =
      -(d * (∑ i, w i * L i) - n * ∑ i, w i * flag (e i) * L i) := by
    conv_lhs =>
      arg 2
      ext i
      rw [show w i * (v i - (d - n * flag (e i)) * L i) =
        w i * v i - (d * (w i * L i) - n * (w i * flag (e i) * L i)) by ring]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, hv, zero_sub]
  rw [← abs_neg, ← heq]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul, abs_of_nonneg (hw i)]
  exact mul_le_mul_of_nonneg_left (h i) (hw i)

/-- The product formula bounds the height of ratios between factors of nearby degrees
when the same places contribute a small root. -/
private theorem impossible_factor_sequence {K : Type} [Field K] [NumberField K]
    (S : Finset (FinitePlace K)) (v : AbsoluteValue K ℝ) (i₀ : PlaceIndex S)
    (L : PlaceIndex S → ℝ) (hL : ∀ i, 0 ≤ L i) (hL₀ : 0 < L i₀)
    (c : ℕ → K) (d : ℕ → ℕ) (e : ℕ → PlaceIndex S → Bool) (T : ℕ) {r : ℝ}
    (hr : 0 ≤ r) (hr' : r < 1)
    (hc : ∀ n, c n ≠ 0) (hunit : ∀ n, ∀ w ∉ S, (w : FinitePlace K) (c n) = 1)
    (he : ∀ n, e n i₀ = false) (hpos : ∀ n, 0 < log (placeVal i₀ (c n)))
    (hmodel : ∀ n i, |log (placeVal i (c n)) -
      ((d n : ℝ) - ((n : ℝ) + T + 2) * flag (e n i)) * L i| ≤ 3)
    (hnear : ∀ n, v (c n ^ (2 * (n + T + 2)) - 1) ≤ r ^ (n + T + 2)) : False := by
  classical
  let I := PlaceIndex S
  let w (i : I) := (placeWeight i : ℝ)
  let A := ∑ i : I, w i * L i
  let B := ∑ i : I, w i * 3
  let R (f : I → Bool) := ∑ i : I, w i * flag (f i) * L i
  have hw (i : I) : 1 ≤ w i := by
    dsimp [w]
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (placeWeight_pos i).ne')
  have hw' (i : I) : 0 ≤ w i := by linarith [hw i]
  have hLA (i : I) : L i ≤ A := calc
    _ ≤ w i * L i := le_mul_of_one_le_left (hL i) (hw i)
    _ ≤ _ := Finset.single_le_sum (fun j _ ↦ mul_nonneg (hw' j) (hL j)) (Finset.mem_univ i)
  have hA : 0 < A := hL₀.trans_le (hLA i₀)
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw' i) (by norm_num)
  have hR (f : I → Bool) : 0 ≤ R f ∧ R f ≤ A := by
    have hh (i : I) : 0 ≤ flag (f i) ∧ flag (f i) ≤ 1 := by cases f i <;> norm_num [flag]
    exact ⟨Finset.sum_nonneg fun i _ ↦ mul_nonneg (mul_nonneg (hw' i) (hh i).1) (hL i),
      Finset.sum_le_sum fun i _ ↦ by
        simpa using mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_right (hw' i) (hh i).2) (hL i)⟩
  have hsum (n : ℕ) : |(d n : ℝ) * A - ((n : ℝ) + T + 2) * R (e n)| ≤ B :=
    model_sum w L (fun i ↦ log (placeVal i (c n))) hw' _ _ (e n)
      (sum_log_places S (hc n) (hunit n)) (hmodel n)
  have hpair (n m : ℕ) (hem : e n = e m) (i : I) :
      |log (placeVal i (c m / c n)) -
        (((d m : ℝ) - d n) - ((m : ℝ) - n) * flag (e n i)) * L i| ≤ 6 := by
    rw [map_div₀, log_div ((placeVal i).pos (hc m)).ne' ((placeVal i).pos (hc n)).ne']
    have hh := abs_sub_model (hmodel m i) (hmodel n i)
    rw [← hem] at hh
    convert hh using 2
    ring
  have hdist (n m : ℕ) (hem : e n = e m) :
      |(d m : ℝ) - d n| * A ≤ 2 * B + |(m : ℝ) - n| * A := by
    have h₁ := hsum m
    rw [← hem] at h₁
    have h₂ := hsum n
    have hh := (abs_sub ((d m : ℝ) * A - ((m : ℝ) + T + 2) * R (e n))
      ((d n : ℝ) * A - ((n : ℝ) + T + 2) * R (e n))).trans (add_le_add h₁ h₂)
    rw [show (d m : ℝ) * A - ((m : ℝ) + T + 2) * R (e n) -
      ((d n : ℝ) * A - ((n : ℝ) + T + 2) * R (e n)) =
      ((d m : ℝ) - d n) * A - ((m : ℝ) - n) * R (e n) by ring] at hh
    calc
      _ = |((d m : ℝ) - d n) * A| := by rw [abs_mul, abs_of_nonneg hA.le]
      _ ≤ |((d m : ℝ) - d n) * A - ((m : ℝ) - n) * R (e n)| +
          |((m : ℝ) - n) * R (e n)| := by
        have h := abs_add_le (((d m : ℝ) - d n) * A - ((m : ℝ) - n) * R (e n))
          (((m : ℝ) - n) * R (e n))
        rwa [sub_add_cancel] at h
      _ ≤ _ := by
        rw [abs_mul, abs_of_nonneg (hR _).1]
        linarith [mul_le_mul_of_nonneg_left (hR (e n)).2 (abs_nonneg ((m : ℝ) - n))]
  have hspacing : ∃ D : ℕ, ∀ i : I, 0 < L i → 6 / L i₀ + 6 / L i < (D : ℝ) := by
    have h (i : I) := exists_nat_gt (6 / L i₀ + 6 / L i)
    choose N hN using h
    exact ⟨∑ i, N i, fun i _ ↦ (hN i).trans_le (by exact_mod_cast
      (Finset.single_le_sum (fun j _ ↦ Nat.zero_le (N j)) (Finset.mem_univ i)))⟩
  obtain ⟨D, hD⟩ := hspacing
  let s := Fintype.card (I → Bool) + 1
  let off (i : Fin s) := D * i.val
  let H : ℝ := (D * s : ℕ)
  let M := 6 + 2 * B + 2 * H * A
  let G := {x : K | Height.logHeight₁ x ≤ ∑ i : I, w i * M ∧ ∀ m : ℕ, 0 < m → x ^ m ≠ 1}
  have hG : G.Finite := (Northcott.finite_le (h := Height.logHeight₁ (K := K)) _).subset
    (fun _ hx ↦ hx.1)
  have : Finite G := hG.to_subtype
  have hoff (i : Fin s) : (off i : ℝ) ≤ H := by
    dsimp [off, H]
    exact_mod_cast (Nat.mul_le_mul_left D i.isLt.le)
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hnone (n : ℕ) (hn : ∀ i : I, flag (e n i) * L i = 0) : c n ∈ G := by
    have hn' : R (e n) = 0 := by
      dsimp [R]
      simp_rw [mul_assoc, hn, mul_zero, Finset.sum_const_zero]
    have hd := hsum n
    rw [hn', mul_zero, sub_zero, abs_of_nonneg (by positivity)] at hd
    refine ⟨height_of_place_bound S (hunit n) fun i ↦ ?_, fun m hm h ↦ ?_⟩
    · have hh := hmodel n i
      rw [sub_mul, mul_assoc, hn, mul_zero, sub_zero] at hh
      have hh' : |(d n : ℝ) * L i| ≤ B := by
        rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (hL i))]
        exact (mul_le_mul_of_nonneg_left (hLA i) (Nat.cast_nonneg _)).trans hd
      have htri := abs_add_le (log (placeVal i (c n)) - (d n : ℝ) * L i) ((d n : ℝ) * L i)
      rw [sub_add_cancel] at htri
      exact htri.trans (by dsimp [M]; nlinarith [mul_nonneg hH hA.le])
    · exact (hpos n).ne' (log_eq_zero_of_pow_eq_one (placeVal i₀) hm h)
  have hratio (k : ℕ) (i j : Fin s) (hij : i < j)
      (hem : e (k + off i) = e (k + off j))
      (hsome : ∃ u : I, flag (e (k + off i) u) * L u ≠ 0) :
      c (k + off j) / c (k + off i) ∈ G := by
    let n := k + off i
    let m := k + off j
    have hgap : (D : ℝ) ≤ (m : ℝ) - n := by
      have h := Nat.mul_le_mul_left D (show i.val + 1 ≤ j.val from hij)
      simp only [Nat.mul_add, Nat.mul_one] at h
      have h' : (n : ℝ) + D ≤ m := by
        exact_mod_cast (show n + D ≤ m by dsimp [n, m, off]; omega)
      linarith
    have hg₀ : 0 ≤ (m : ℝ) - n := (Nat.cast_nonneg D).trans hgap
    have hg₁ : |(m : ℝ) - n| ≤ H := by
      rw [abs_of_nonneg hg₀]
      dsimp [m, n]
      push_cast
      linarith [hoff j, (Nat.cast_nonneg (α := ℝ) (off i))]
    have hsup (i : I) : |((d m : ℝ) - d n)| * L i ≤ 2 * B + H * A :=
      (mul_le_mul_of_nonneg_left (hLA i) (abs_nonneg _)).trans
        ((hdist n m hem).trans (by gcongr))
    have hunit' (p : FinitePlace K) (hp : p ∉ S) : p (c m / c n) = 1 := by
      rw [map_div₀, hunit m p hp, hunit n p hp, one_div_one]
    refine ⟨height_of_place_bound S hunit' fun t ↦ ?_, fun u hu hh ↦ ?_⟩
    · have h := hpair n m hem t
      let x : ℝ := log (placeVal t (c m / c n))
      let y : ℝ := (((d m : ℝ) - d n) - ((m : ℝ) - n) * flag (e n t)) * L t
      change |x - y| ≤ 6 at h
      have hf : 0 ≤ flag (e n t) ∧ flag (e n t) ≤ 1 := by cases e n t <;> norm_num [flag]
      have hterm : |((m : ℝ) - n) * flag (e n t)| * L t ≤ H * A := by
        rw [abs_mul, abs_of_nonneg hf.1]
        have h₁ : |(m : ℝ) - n| * flag (e n t) ≤ H :=
          (mul_le_of_le_one_right (abs_nonneg _) hf.2).trans hg₁
        exact mul_le_mul h₁ (hLA t) (hL t) hH
      have hy : |y| ≤ 2 * B + 2 * H * A := by
        dsimp [y]
        rw [abs_mul, abs_of_nonneg (hL t)]
        have hh := mul_le_mul_of_nonneg_right
          (abs_sub ((d m : ℝ) - d n) (((m : ℝ) - n) * flag (e n t))) (hL t)
        rw [add_mul] at hh
        linarith [hsup t]
      change |x| ≤ M
      have hh := abs_add_le (x - y) y
      rw [sub_add_cancel] at hh
      dsimp [M]
      linarith
    · obtain ⟨t, ht⟩ := hsome
      have hLt : 0 < L t := lt_of_le_of_ne (hL t) (fun h ↦ ht (by simp [← h]))
      have het : e n t = true := by
        cases hh : e n t <;> simp_all [flag, n]
      have ha := hpair n m hem i₀
      have hb := hpair n m hem t
      rw [log_eq_zero_of_pow_eq_one (placeVal i₀) hu hh, he n] at ha
      rw [log_eq_zero_of_pow_eq_one (placeVal t) hu hh, het] at hb
      simp only [flag, Bool.false_eq_true, if_false, if_true, mul_zero, sub_zero, mul_one,
        zero_sub, abs_neg, abs_mul, abs_of_nonneg hL₀.le, abs_of_nonneg hLt.le] at ha hb
      have h₁ := (le_div_iff₀ hL₀).mpr ha
      have h₂ := (le_div_iff₀ hLt).mpr hb
      have h₃ := abs_sub ((d m : ℝ) - d n) (((d m : ℝ) - d n) - ((m : ℝ) - n))
      rw [sub_sub_cancel, abs_of_nonneg hg₀] at h₃
      linarith [hD t hLt]
  let : NormedField K := v.toNormedField
  let P := Fin s × Option (Fin s) × G
  let first (a : P) := off a.1
  let last (a : P) := off (a.2.1.getD a.1)
  let z (a : P) (n : ℕ) :=
    let powAt (i : ℕ) := c (n + i) ^ (2 * ((n + first a + T + 2) * (n + last a + T + 2)))
    powAt (first a) / (a.2.1.elim 1 (fun j ↦ powAt (off j)))
  apply quadratic_avoidance (fun a : P ↦ (a.2.2 : K))
    (fun a ↦ first a + T + 2) (fun a ↦ last a + T + 2) (fun a ↦ a.2.2.property.2) z
  · intro a
    have h₁ : Tendsto (fun n ↦ c (n + first a) ^
        (2 * ((n + first a + T + 2) * (n + last a + T + 2)))) atTop (𝓝 1) :=
      cross_converges c hr hr' T hnear (first a) (last a)
    have h₂ : Tendsto (fun n ↦ c (n + last a) ^
        (2 * ((n + first a + T + 2) * (n + last a + T + 2)))) atTop (𝓝 1) := by
      simpa only [Nat.mul_comm (n := _)] using cross_converges c hr hr' T hnear (last a) (first a)
    rcases a with ⟨i, j, a⟩
    cases j with
    | none => simpa [z] using h₁
    | some j =>
      have hh := h₁.div h₂ one_ne_zero
      change Tendsto (fun n ↦ _ / _) atTop (𝓝 (1 / 1 : K)) at hh
      simpa only [z, last, Option.getD_some, Option.elim_some, one_div_one] using hh
  · apply Eventually.of_forall
    intro k
    obtain ⟨i, j, hlt, hij⟩ :
        ∃ i j : Fin s, i < j ∧ e (k + off i) = e (k + off j) := by
      obtain ⟨i, j, hne, hh⟩ := Fintype.exists_ne_map_eq_of_card_lt
        (fun i : Fin s ↦ e (k + off i)) (by rw [Fintype.card_fin]; exact Nat.lt_succ_self _)
      rcases lt_or_gt_of_ne hne with h | h
      · exact ⟨i, j, h, hh⟩
      · exact ⟨j, i, h, hh.symm⟩
    by_cases h : ∀ t : I, flag (e (k + off i) t) * L t = 0
    · refine ⟨⟨i, none, ⟨c (k + off i), hnone _ h⟩⟩, ?_⟩
      simp [z, first, last, Nat.add_assoc]
    · push Not at h
      refine ⟨⟨j, some i, ⟨c (k + off j) / c (k + off i), hratio k i j hlt hij h⟩⟩, ?_⟩
      simp [z, first, last, Nat.add_assoc, div_pow]

private theorem exists_irreducible_normalized {K : Type} [Field K] [NumberField K]
    {b : K} (hb : b ≠ 0) (ht : ∀ m : ℕ, 0 < m → b ^ m ≠ 1) :
    ∃ k : ℕ, Irreducible (tri b k) := by
  classical
  by_contra! hbad
  obtain ⟨v, hv, hvinv⟩ := expanding_base (inv_ne_zero hb)
    (fun m hm ↦ by simpa using ht m hm)
  have hvb : v b < 1 := by rwa [map_inv₀, one_lt_inv₀ (v.pos hb)] at hvinv
  obtain ⟨V, hV, hVb⟩ := expanding_base hb ht
  obtain ⟨u, s, hs, hbs⟩ := IsFractionRing.div_surjective (𝓞 K) b
  have hs₀ : s ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hs
  have hsK : (s : K) ≠ 0 := by exact_mod_cast hs₀
  have hbs' : b * (s : K) = (u : K) := (eq_div_iff hsK).mp hbs.symm
  let S₀ := (FinitePlace.hasFiniteMulSupport hsK).toFinset
  let Sb := (FinitePlace.hasFiniteMulSupport hb).toFinset
  let S := S₀ ∪ Sb
  have hsupport (k : ℕ) {p q : K[X]} (hp : p.Monic) (hq : q.Monic) (hf : p * q = tri b k) :
      ∀ w ∉ S, (w : FinitePlace K) (p.coeff 0) = 1 := by
    have hdp : p ∣ tri b k := ⟨q, hf.symm⟩
    have hdq : q ∣ tri b k := ⟨p, hf.symm.trans (mul_comm ..)⟩
    have hpd := (natDegree_le_of_dvd hdp (tri_monic b k).ne_zero).trans_eq (tri_degree b k)
    have hqd := (natDegree_le_of_dvd hdq (tri_monic b k).ne_zero).trans_eq (tri_degree b k)
    have hmul : p.coeff 0 * q.coeff 0 = 1 := by
      simpa [coeff_mul] using congrArg (fun p : K[X] ↦ p.coeff 0) hf
    have hinv : q.coeff 0 = (p.coeff 0)⁻¹ :=
      eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact hmul)
    have h₁ := factor_integral b u s hbs' k hp hpd hdp
    have h₂ := factor_integral b u s hbs' k hq hqd hdq
    intro w hw
    apply finite_support_of_integral_multiples s (k + 2) (left_ne_zero_of_mul_eq_one hmul)
      h₁ (hinv ▸ h₂) w
    by_contra hn
    exact hw (Finset.mem_union_left _ ((FinitePlace.hasFiniteMulSupport hsK).mem_toFinset.mpr hn))
  have hi : ∃ i : PlaceIndex S, 1 < placeVal i b := by
    rcases hV with hV | hV
    · exact ⟨.inl ⟨V, hV⟩, hVb⟩
    · let w : FinitePlace K := ⟨V, hV⟩
      have hw : w ∈ Sb := by
        exact (FinitePlace.hasFiniteMulSupport hb).mem_toFinset.mpr (ne_of_gt hVb)
      exact ⟨.inr ⟨w, Finset.mem_union_right _ hw⟩, hVb⟩
  obtain ⟨i₀, hi₀⟩ := hi
  obtain ⟨r, hr, hr', hev⟩ := factor_choices b S i₀ hi₀ hbad hsupport v hv hvb
  obtain ⟨T, hT⟩ := eventually_atTop.mp hev
  have hseq (n : ℕ) := hT (n + T) (by omega)
  choose c d e hc hu he hp hm hn using hseq
  let L (i : PlaceIndex S) := log (max 1 (placeVal i b))
  exact impossible_factor_sequence S v i₀ L (fun _ ↦ log_nonneg (le_max_left ..))
    (log_pos (hi₀.trans_le (le_max_right ..))) c d e T hr hr' hc hu he hp
    (by simpa only [Nat.cast_add, add_assoc] using hm) hn

end OMA.Mo139958

theorem OMA.solution : type_of% @OMA.S_mo_139958.main := by
  intro K _ _ a ha
  by_cases ht : ∃ m : ℕ, 0 < m ∧ a ^ m = 1
  · obtain ⟨m, hm, ham⟩ := ht
    exact OMA.Mo139958.exists_irreducible_of_pow_eq_one ha hm ham
  · have hb (m : ℕ) (hm : 0 < m) : (a⁻¹) ^ m ≠ 1 := by
      simpa using fun h : a ^ m = 1 ↦ ht ⟨m, hm, h⟩
    obtain ⟨k, hk⟩ := OMA.Mo139958.exists_irreducible_normalized (inv_ne_zero ha) hb
    exact ⟨k + 2, by omega, OMA.Mo139958.irreducible_of_normalized ha k hk⟩
