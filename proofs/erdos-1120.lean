import OMAStatements.S_erdos_1120
import Mathlib

/-!
Affirmative answer to erdos-1120: the worst-case path length tends to infinity with the degree.

The qualitative statement was previously claimed by V. S. Pendyala, arXiv 2606.19178 (June 2026);
this file is an independent argument.

Outline.  Radii `rad j = 1 - 1/(j+2)`; `barrier rad J` is the union over `j < J` of the part
`(-1)^j * Re z <= 1/4` of the circle of radius `rad j`, so ring `j` has its gap on the side
`(-1)^j` of the real axis.  The component of `0` in the complement of the barrier is unbounded, so
by a Runge-type lemma some polynomial `h = X * p`, with `p` close to `1/z` on the barrier, satisfies
`Re h >= 1/2` there and `h 0 = 0`.  Then `P = 1 + c * h` with `c > 0` small has no zero in the
closed unit disc and satisfies `1 + c/2 <= |P|` on the barrier.  With `pstar P` the
conjugate-reversed polynomial, `f = P + X^(n-d) * pstar P` (where `d` is the degree of `P`) is
monic of degree `n`, all its roots have norm at most `1` (maximum modulus), and `|f| > 1` on the
barrier for large `n`.  A path from `0` to the unit circle in `|f| <= 1` avoids the barrier, hence
passes through the gaps alternately on the right and on the left, and its length is at least
`(J-1)/2`.

-- Credit: @tomkahl
-/

namespace OMA.E1120

open Polynomial Set

/-! Definitions -/

/-- Union of the ring arcs number `0, ..., J-1` (ring `j` has its gap on the side `(-1)^j`). -/
def barrier (r : ℕ → ℝ) (J : ℕ) : Set ℂ :=
  {z | ∃ j, j < J ∧ ‖z‖ = r j ∧ (-1 : ℝ) ^ j * z.re ≤ 1 / 4}

/-- The concrete radii: `1/2, 2/3, 3/4, ...`. -/
noncomputable def rad (j : ℕ) : ℝ := 1 - 1 / ((j : ℝ) + 2)

/-- The conjugate-reversed polynomial. -/
noncomputable def pstar (P : ℂ[X]) : ℂ[X] := (P.map (starRingEnd ℂ)).reverse

/-! Part 1: approximation, radii, constants -/

/-- Runge with one pole.  `A = C(K, ℂ)`, `S = (polynomialFunctions K).topologicalClosure`,
`x : S` the restriction of `X`; `spectrum ℂ (x : A) = K` by `ContinuousMap.spectrum_eq_range`;
`Subalgebra.spectrum_isBounded_connectedComponentIn` gives `a ∉ spectrum ℂ x`, so
`algebraMap a - x` is a unit of `S`, its inverse lies in `S` and is approximated by polynomials.
(`K = ∅` is allowed: any `p` works.) -/
theorem exists_poly_near_inv (K : Set ℂ) (hK : IsCompact K) (a : ℂ) (ha : a ∉ K)
    (hunb : ¬ Bornology.IsBounded (connectedComponentIn Kᶜ a)) (e : ℝ) (he : 0 < e) :
    ∃ p : ℂ[X], ∀ z ∈ K, ‖p.eval z - (z - a)⁻¹‖ ≤ e := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let S : Subalgebra ℂ C(K, ℂ) := (polynomialFunctions K).topologicalClosure
  have hS : IsClosed (S : Set C(K, ℂ)) := (polynomialFunctions K).isClosed_topologicalClosure
  let x0 : C(K, ℂ) := Polynomial.toContinuousMapOnAlgHom K X
  have hx0 : x0 ∈ S := (polynomialFunctions K).le_topologicalClosure ⟨X, trivial, rfl⟩
  let x : S := ⟨x0, hx0⟩
  have hspec : spectrum ℂ (x : C(K, ℂ)) = K := by
    rw [ContinuousMap.spectrum_eq_range]
    ext z
    simp [x, x0]
  have hnot : a ∉ spectrum ℂ x := by
    intro hmem
    have h1 := Subalgebra.spectrum_isBounded_connectedComponentIn S x hmem
    rw [hspec] at h1
    exact hunb h1
  rw [spectrum.notMem_iff] at hnot
  obtain ⟨u, hu⟩ := hnot
  have hinv : ∀ z : K, (((u⁻¹ : Sˣ) : S) : C(K, ℂ)) z * (a - z) = 1 := by
    intro z
    have h2 : ((u⁻¹ : Sˣ) : S) * (algebraMap ℂ S a - x) = 1 := by
      rw [← hu]
      exact u.inv_mul
    have h3 := congrArg (fun s : S => (s : C(K, ℂ)) z) h2
    simpa [x, x0] using h3
  have hcl : (((u⁻¹ : Sˣ) : S) : C(K, ℂ)) ∈ closure ((polynomialFunctions K : Set C(K, ℂ))) :=
    ((u⁻¹ : Sˣ) : S).2
  obtain ⟨g, hg, hgd⟩ := Metric.mem_closure_iff.mp hcl e he
  obtain ⟨p, -, hp⟩ := hg
  refine ⟨-p, fun z hz => ?_⟩
  have hza : a - z ≠ 0 := by
    intro h
    exact ha ((sub_eq_zero.mp h) ▸ hz)
  have h4 := hinv ⟨z, hz⟩
  have h5 : (((u⁻¹ : Sˣ) : S) : C(K, ℂ)) ⟨z, hz⟩ = (a - z)⁻¹ := eq_inv_of_mul_eq_one_left h4
  have h6 := (ContinuousMap.dist_apply_le_dist (f := (((u⁻¹ : Sˣ) : S) : C(K, ℂ))) (g := g)
    ⟨z, hz⟩)
  have h7 : g ⟨z, hz⟩ = p.eval z := by
    rw [← hp]
    simp
  rw [h5, h7, dist_eq_norm] at h6
  have h8 : (-p).eval z - (z - a)⁻¹ = (a - z)⁻¹ - p.eval z := by
    rw [← neg_sub a z, inv_neg, eval_neg]
    ring
  rw [h8]
  linarith

/-- Helper for `exists_h`: the Runge lemma at `a = 0`, `e = 1/2`. -/
theorem exists_h_approx (B : Set ℂ) (hB : IsCompact B) (hB0 : (0 : ℂ) ∉ B)
    (hunb : ¬ Bornology.IsBounded (connectedComponentIn Bᶜ 0)) :
    ∃ p : ℂ[X], ∀ z ∈ B, ‖p.eval z - z⁻¹‖ ≤ 1 / 2 := by
  obtain ⟨p, hp⟩ := exists_poly_near_inv B hB 0 hB0 hunb (1 / 2) one_half_pos
  refine ⟨p, fun z hz => ?_⟩
  have h1 := hp z hz
  rwa [sub_zero] at h1

/-- Helper for `exists_h`. -/
theorem exists_h_re_aux (z w : ℂ) (hz0 : z ≠ 0) (hz1 : ‖z‖ ≤ 1) (h1 : ‖w - z⁻¹‖ ≤ 1 / 2) :
    1 / 2 ≤ (z * w).re := by
  have h2 : z * w - 1 = z * (w - z⁻¹) := by
    rw [mul_sub, mul_inv_cancel₀ hz0]
  have h3 : ‖z * w - 1‖ ≤ 1 / 2 := by
    rw [h2, norm_mul]
    have h4 : ‖z‖ * ‖w - z⁻¹‖ ≤ 1 * (1 / 2) :=
      mul_le_mul hz1 h1 (norm_nonneg _) zero_le_one
    linarith
  have h5 := (abs_le.mp ((Complex.abs_re_le_norm (z * w - 1)).trans h3)).1
  rw [Complex.sub_re, Complex.one_re] at h5
  linarith

/-- `h = X * p` with `p` within `1/2` of `1/z` on `B` (previous lemma, `a = 0`, `e = 1/2`):
`‖h z - 1‖ ≤ ‖z‖ / 2 ≤ 1/2`. -/
theorem exists_h (B : Set ℂ) (hB : IsCompact B) (hB0 : (0 : ℂ) ∉ B) (hB1 : ∀ z ∈ B, ‖z‖ ≤ 1)
    (hunb : ¬ Bornology.IsBounded (connectedComponentIn Bᶜ 0)) :
    ∃ h : ℂ[X], h.eval 0 = 0 ∧ ∀ z ∈ B, 1 / 2 ≤ (h.eval z).re := by
  obtain ⟨p, hp⟩ := exists_h_approx B hB hB0 hunb
  refine ⟨X * p, by simp, fun z hz => ?_⟩
  have hz0 : z ≠ 0 := fun h => hB0 (h ▸ hz)
  rw [eval_mul, eval_X]
  exact exists_h_re_aux z _ hz0 (hB1 z hz) (hp z hz)

/-- `P = 1 + C c * h`, where `C₀ > 0` bounds `‖h‖` on the closed unit disc and
`c = 1 / (2 * (C₀ + 1))` real; `δ = c / 2`.  `P z = 0` would force `‖c * h z‖ = 1 > 1/2`. -/
theorem exists_P (B : Set ℂ) (h : ℂ[X]) (h0 : h.eval 0 = 0)
    (hre : ∀ z ∈ B, 1 / 2 ≤ (h.eval z).re) :
    ∃ P : ℂ[X], P.eval 0 = 1 ∧ (∀ z : ℂ, ‖z‖ ≤ 1 → P.eval z ≠ 0) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ B, 1 + δ ≤ ‖P.eval z‖ := by
  obtain ⟨C₀, hC₀⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (f := fun z => h.eval z) h.continuous.continuousOn
  have hb : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖h.eval z‖ ≤ C₀ := fun z hz =>
    hC₀ z (by simpa [Metric.mem_closedBall, dist_eq_norm] using hz)
  have hC : 0 ≤ C₀ := (norm_nonneg _).trans (hb 0 (by simp))
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 1 / (2 * (C₀ + 1)) := ⟨_, rfl⟩
  have hc0 : 0 < c := by
    rw [hc]
    positivity
  have hcC : c * (C₀ + 1) = 1 / 2 := by
    rw [hc]
    field_simp
  have hev : ∀ z : ℂ, (1 + C (c : ℂ) * h).eval z = 1 + (c : ℂ) * h.eval z := by
    intro z
    simp
  refine ⟨1 + C (c : ℂ) * h, by rw [hev, h0]; simp, fun z hz h1 => ?_, c / 2, by linarith,
    fun z hz => ?_⟩
  · rw [hev] at h1
    have h2 : (c : ℂ) * h.eval z = -1 := by linear_combination h1
    have h3 : ‖(c : ℂ) * h.eval z‖ = 1 := by
      rw [h2, norm_neg, norm_one]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc0.le] at h3
    have h4 : c * ‖h.eval z‖ ≤ c * C₀ := mul_le_mul_of_nonneg_left (hb z hz) hc0.le
    linarith
  · rw [hev]
    have h2 := Complex.re_le_norm (1 + (c : ℂ) * h.eval z)
    rw [Complex.add_re, Complex.one_re, Complex.re_ofReal_mul] at h2
    have h3 : c * (1 / 2) ≤ c * (h.eval z).re := mul_le_mul_of_nonneg_left (hre z hz) hc0.le
    linarith

theorem rad_strictMono : StrictMono rad := by
  intro i j hij
  have h1 : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
  have h2 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
  have h3 : 1 / ((j : ℝ) + 2) < 1 / ((i : ℝ) + 2) :=
    one_div_lt_one_div_of_lt (by linarith) (by linarith)
  unfold rad
  linarith

theorem rad_ge (j : ℕ) : 1 / 2 ≤ rad j := by
  have h2 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  have h3 : 1 / ((j : ℝ) + 2) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  unfold rad
  linarith

theorem rad_lt (j : ℕ) : rad j < 1 := by
  have h3 : 0 < 1 / ((j : ℝ) + 2) := by positivity
  unfold rad
  linarith

theorem exists_pow_bound (q δ : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) (hδ : 0 < δ) (d : ℕ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, d < n ∧ 1 < (1 - q ^ (n - d)) * (1 + δ) := by
  have h1 : 0 < δ / (1 + δ) := by positivity
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one h1 hq1
  refine ⟨d + N + 1, fun n hn => ⟨by omega, ?_⟩⟩
  have h2 : q ^ (n - d) ≤ q ^ N := pow_le_pow_of_le_one hq0 hq1.le (by omega)
  have h3 : q ^ (n - d) < δ / (1 + δ) := lt_of_le_of_lt h2 hN
  rw [lt_div_iff₀ (by linarith)] at h3
  linarith

/-! Part 2: topology of the barrier -/

theorem barrier_compact (r : ℕ → ℝ) (J : ℕ) : IsCompact (barrier r J) := by
  have h : barrier r J = ⋃ j ∈ {j : ℕ | j < J},
      (Metric.sphere (0 : ℂ) (r j) ∩ {z : ℂ | (-1 : ℝ) ^ j * z.re ≤ 1 / 4}) := by
    ext z
    constructor
    · rintro ⟨j, hj, hn, hre⟩
      exact mem_iUnion₂.mpr ⟨j, hj, mem_sphere_zero_iff_norm.mpr hn, hre⟩
    · intro hz
      obtain ⟨j, hj, hn, hre⟩ := mem_iUnion₂.mp hz
      exact ⟨j, hj, mem_sphere_zero_iff_norm.mp hn, hre⟩
  rw [h]
  refine (Set.finite_lt_nat J).isCompact_biUnion (fun j _ => ?_)
  refine (isCompact_sphere (0 : ℂ) (r j)).inter_right ?_
  exact isClosed_le (continuous_const.mul Complex.continuous_re) continuous_const

theorem zero_notMem_barrier (r : ℕ → ℝ) (h0 : ∀ j, 1 / 2 ≤ r j) (J : ℕ) :
    (0 : ℂ) ∉ barrier r J := by
  rintro ⟨j, -, hj, -⟩
  have := h0 j
  rw [norm_zero] at hj
  linarith

theorem g2_neg_one_pow_mul_self (j : ℕ) : (-1 : ℝ) ^ j * (-1 : ℝ) ^ j = 1 := by
  rw [← mul_pow]
  norm_num

theorem g2_norm_real_sign (j : ℕ) (m : ℝ) (hm : 0 ≤ m) :
    ‖((((-1 : ℝ) ^ j * m : ℝ) : ℂ))‖ = m := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg hm]

/-- A radial segment on the real axis, on the side `(-1)^j`, meeting no circle `r k` other than
perhaps `r j` (`k < J`), avoids the barrier. -/
theorem joinedIn_radial (r : ℕ → ℝ) (h0 : ∀ j, 1 / 2 ≤ r j) (J j : ℕ) (x y : ℝ)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hk : ∀ k, k < J → k ≠ j → ¬ (x ≤ r k ∧ r k ≤ y)) :
    JoinedIn (barrier r J)ᶜ ((((-1 : ℝ) ^ j * x : ℝ) : ℂ)) ((((-1 : ℝ) ^ j * y : ℝ) : ℂ)) := by
  have hcont : Continuous (fun t : ℝ => ((((-1 : ℝ) ^ j * (x + t * (y - x)) : ℝ) : ℂ))) :=
    Complex.continuous_ofReal.comp
      (continuous_const.mul (continuous_const.add (continuous_id.mul continuous_const)))
  refine JoinedIn.ofLine (f := fun t : ℝ => ((((-1 : ℝ) ^ j * (x + t * (y - x)) : ℝ) : ℂ)))
    hcont.continuousOn (by simp) (by simp) ?_
  rintro _ ⟨t, ht, rfl⟩ ⟨k, hkJ, hn, hre⟩
  have ht0 : 0 ≤ t := ht.1
  have ht1 : t ≤ 1 := ht.2
  have h1 : 0 ≤ t * (y - x) := mul_nonneg ht0 (by linarith)
  have h2 : t * (y - x) ≤ y - x := mul_le_of_le_one_left (by linarith) ht1
  replace hn : ‖((((-1 : ℝ) ^ j * (x + t * (y - x)) : ℝ) : ℂ))‖ = r k := hn
  replace hre : (-1 : ℝ) ^ k * ((((-1 : ℝ) ^ j * (x + t * (y - x)) : ℝ) : ℂ)).re ≤ 1 / 4 := hre
  rw [g2_norm_real_sign j _ (by linarith)] at hn
  by_cases hkj : k = j
  · subst hkj
    rw [Complex.ofReal_re, ← mul_assoc, g2_neg_one_pow_mul_self, one_mul] at hre
    have := h0 k
    linarith
  · exact hk k hkJ hkj ⟨by linarith, by linarith⟩

/-- Half a circle whose radius is none of the `r k`, `k < J`. -/
theorem joinedIn_circle (r : ℕ → ℝ) (J j : ℕ) (m : ℝ) (hm : 0 ≤ m) (hk : ∀ k, k < J → r k ≠ m) :
    JoinedIn (barrier r J)ᶜ ((((-1 : ℝ) ^ j * m : ℝ) : ℂ))
      ((((-1 : ℝ) ^ (j + 1) * m : ℝ) : ℂ)) := by
  have hcont : Continuous (fun t : ℝ =>
      ((((-1 : ℝ) ^ j * m : ℝ) : ℂ)) * Complex.exp (((Real.pi * t : ℝ) : ℂ) * Complex.I)) :=
    continuous_const.mul (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const))
  refine JoinedIn.ofLine (f := fun t : ℝ =>
      ((((-1 : ℝ) ^ j * m : ℝ) : ℂ)) * Complex.exp (((Real.pi * t : ℝ) : ℂ) * Complex.I))
    hcont.continuousOn ?_ ?_ ?_
  · simp
  · simp only [mul_one, Complex.exp_pi_mul_I]
    rw [pow_succ]
    push_cast
    ring
  · rintro _ ⟨t, -, rfl⟩ ⟨k, hkJ, hn, -⟩
    replace hn : ‖((((-1 : ℝ) ^ j * m : ℝ) : ℂ)) *
        Complex.exp (((Real.pi * t : ℝ) : ℂ) * Complex.I)‖ = r k := hn
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, g2_norm_real_sign j m hm] at hn
    exact hk k hkJ hn.symm

/-- Induction on `j`: segment `0 → r 0`; then `(-1)^j r_j → (-1)^j m_j` (radial),
`(-1)^j m_j → (-1)^(j+1) m_j` (circle), `(-1)^(j+1) m_j → (-1)^(j+1) r_(j+1)` (radial),
with `m_j = (r j + r (j+1)) / 2`. -/
theorem joinedIn_zero_gap (r : ℕ → ℝ) (hr : StrictMono r) (h0 : ∀ j, 1 / 2 ≤ r j) (J j : ℕ) :
    JoinedIn (barrier r J)ᶜ 0 ((((-1 : ℝ) ^ j * r j : ℝ) : ℂ)) := by
  induction j with
  | zero =>
    have h := joinedIn_radial r h0 J 0 0 (r 0) le_rfl (by linarith [h0 0]) (by
      rintro k - hk0 ⟨-, h2⟩
      have : k ≤ 0 := hr.le_iff_le.mp h2
      omega)
    have e : ((((-1 : ℝ) ^ 0 * 0 : ℝ) : ℂ)) = 0 := by simp
    rw [e] at h
    exact h
  | succ j ih =>
    have hlt : r j < r (j + 1) := hr (Nat.lt_succ_self j)
    have hj0 := h0 j
    have A := joinedIn_radial r h0 J j (r j) ((r j + r (j + 1)) / 2) (by linarith) (by linarith)
      (by
        rintro k - hkj ⟨h1, h2⟩
        have h3 : j ≤ k := hr.le_iff_le.mp h1
        have h4 : j + 1 ≤ k := by omega
        have h5 : r (j + 1) ≤ r k := hr.monotone h4
        linarith)
    have B := joinedIn_circle r J j ((r j + r (j + 1)) / 2) (by linarith) (by
      rintro k - h1
      have h2 : j < k := hr.lt_iff_lt.mp (by linarith)
      have h3 : k < j + 1 := hr.lt_iff_lt.mp (by linarith)
      omega)
    have C := joinedIn_radial r h0 J (j + 1) ((r j + r (j + 1)) / 2) (r (j + 1)) (by linarith)
      (by linarith) (by
        rintro k - hkj ⟨h1, h2⟩
        have h3 : j < k := hr.lt_iff_lt.mp (by linarith)
        have h4 : k ≤ j + 1 := hr.le_iff_le.mp h2
        omega)
    exact ((ih.trans A).trans B).trans C

/-- From `(-1)^J r_J` (beyond all rings) follow the radial ray to infinity; every point of it is
joined to `0`, hence lies in the component of `0`. -/
theorem component_unbounded (r : ℕ → ℝ) (hr : StrictMono r) (h0 : ∀ j, 1 / 2 ≤ r j) (J : ℕ) :
    ¬ Bornology.IsBounded (connectedComponentIn (barrier r J)ᶜ 0) := by
  intro hb
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hb
  have hJ0 := h0 J
  have hy1 : r J ≤ max (r J) (C + 1) := le_max_left _ _
  have hy2 : C + 1 ≤ max (r J) (C + 1) := le_max_right _ _
  have A := joinedIn_radial r h0 J J (r J) (max (r J) (C + 1)) (by linarith) hy1 (by
    rintro k hkJ - ⟨h1, -⟩
    have h2 : r k < r J := hr hkJ
    linarith)
  obtain ⟨p, hp⟩ := (joinedIn_zero_gap r hr h0 J J).trans A
  have hsub : range p ⊆ connectedComponentIn (barrier r J)ᶜ 0 := by
    refine (isPreconnected_range p.continuous).subset_connectedComponentIn ⟨0, p.source⟩ ?_
    rintro _ ⟨t, rfl⟩
    exact hp t
  have h3 := hC _ (hsub ⟨1, p.target⟩)
  rw [g2_norm_real_sign J _ (by linarith)] at h3
  linarith

/-! Part 3: the self-reciprocal polynomial -/

/-- For `z ≠ 0`, `pstar P (z) = z^d * conj (P (1 / conj z))` (`Polynomial.eval₂_reverse_mul_pow`,
`Polynomial.eval_map`, `Polynomial.hom_eval₂`). -/
theorem norm_eval_pstar (P : ℂ[X]) (z : ℂ) (hz : z ≠ 0) :
    ‖(pstar P).eval z‖ = ‖z‖ ^ P.natDegree * ‖P.eval ((starRingEnd ℂ z)⁻¹)‖ := by
  let hI : Invertible (z⁻¹) := invertibleOfNonzero (inv_ne_zero hz)
  have h1 := eval₂_reverse_mul_pow (RingHom.id ℂ) (z⁻¹) (P.map (starRingEnd ℂ))
  have h2 : ⅟(z⁻¹) = z := by
    rw [invOf_eq_inv, inv_inv]
  have h3 : (P.map (starRingEnd ℂ)).natDegree = P.natDegree := natDegree_map _
  have h4 : eval₂ (RingHom.id ℂ) (z⁻¹) (P.map (starRingEnd ℂ))
      = starRingEnd ℂ (P.eval ((starRingEnd ℂ z)⁻¹)) := by
    have h5 : z⁻¹ = starRingEnd ℂ ((starRingEnd ℂ z)⁻¹) := by
      rw [map_inv₀, Complex.conj_conj]
    have h6 : eval₂ (RingHom.id ℂ) (z⁻¹) (P.map (starRingEnd ℂ))
        = eval (z⁻¹) (P.map (starRingEnd ℂ)) := eval₂_id
    rw [h6, eval_map]
    conv_lhs => rw [h5]
    exact eval₂_at_apply (starRingEnd ℂ) ((starRingEnd ℂ z)⁻¹)
  rw [h2, h3, h4] at h1
  have h7 : eval₂ (RingHom.id ℂ) z (P.map (starRingEnd ℂ)).reverse = (pstar P).eval z := eval₂_id
  rw [h7] at h1
  have h8 := congrArg norm h1
  rw [norm_mul, norm_pow, norm_inv, Complex.norm_conj] at h8
  rw [← h8]
  have hz' : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  rw [inv_pow, mul_left_comm, mul_inv_cancel₀ (pow_ne_zero _ hz'), mul_one]

/-- Leading coefficient is `conj (P 0) = 1`. -/
theorem pstar_monic (P : ℂ[X]) (hP0 : P.eval 0 = 1) :
    (pstar P).Monic ∧ (pstar P).natDegree = P.natDegree := by
  have hc : (P.map (starRingEnd ℂ)).coeff 0 = 1 := by
    rw [coeff_map, coeff_zero_eq_eval_zero, hP0, map_one]
  have ht : (P.map (starRingEnd ℂ)).natTrailingDegree = 0 := by
    rw [natTrailingDegree_eq_zero]
    right
    rw [hc]
    exact one_ne_zero
  refine ⟨?_, ?_⟩
  · unfold pstar Monic
    rw [reverse_leadingCoeff, trailingCoeff, ht, hc]
  · unfold pstar
    rw [reverse_natDegree, ht, Nat.sub_zero, natDegree_map]

/-- Maximum modulus for `pstar P / P` on the unit ball
(`Complex.norm_le_of_forall_mem_frontier_norm_le`); on the circle the two norms agree. -/
theorem norm_pstar_le (P : ℂ[X]) (hP : ∀ z : ℂ, ‖z‖ ≤ 1 → P.eval z ≠ 0) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖(pstar P).eval z‖ ≤ ‖P.eval z‖ := by
  have hcl : closure (Metric.ball (0 : ℂ) 1) = Metric.closedBall 0 1 :=
    closure_ball 0 one_ne_zero
  have hfr : frontier (Metric.ball (0 : ℂ) 1) = Metric.sphere 0 1 :=
    frontier_ball 0 one_ne_zero
  have hd : DiffContOnCl ℂ (fun w : ℂ => (pstar P).eval w / P.eval w) (Metric.ball (0 : ℂ) 1) := by
    apply DifferentiableOn.diffContOnCl
    rw [hcl]
    intro w hw
    have hw1 : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.mp hw
    exact (((pstar P).differentiable w).div (P.differentiable w)
      (hP w hw1)).differentiableWithinAt
  have hC : ∀ w ∈ frontier (Metric.ball (0 : ℂ) 1), ‖(pstar P).eval w / P.eval w‖ ≤ 1 := by
    intro w hw
    rw [hfr] at hw
    have hw1 : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw
    have hw0 : w ≠ 0 := by
      intro h
      rw [h, norm_zero] at hw1
      exact zero_ne_one hw1
    have hinv : (starRingEnd ℂ w)⁻¹ = w := by
      apply inv_eq_of_mul_eq_one_left
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hw1]
      norm_num
    have hnn := norm_eval_pstar P w hw0
    rw [hinv, hw1, one_pow, one_mul] at hnn
    rw [norm_div, hnn]
    exact div_self_le_one _
  have hzc : z ∈ closure (Metric.ball (0 : ℂ) 1) := by
    rw [hcl]
    exact mem_closedBall_zero_iff.mpr hz
  have key := Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hd hC hzc
  have hpos : 0 < ‖P.eval z‖ := norm_pos_iff.mpr (hP z hz)
  rw [norm_div, div_le_one hpos] at key
  exact key

/-- For `1 < ‖z‖`, put `w = 1 / conj z`: `‖pstar P z‖ = ‖z‖^d ‖P w‖`, and
`‖P z‖ = ‖z‖^d ‖pstar P w‖ ≤ ‖z‖^d ‖P w‖ < ‖z‖^k ‖z‖^d ‖P w‖`. -/
theorem eval_ne_zero_outside (P : ℂ[X]) (hP : ∀ z : ℂ, ‖z‖ ≤ 1 → P.eval z ≠ 0) (k : ℕ)
    (hk : 0 < k) (z : ℂ) (hz : 1 < ‖z‖) : (P + X ^ k * pstar P).eval z ≠ 0 := by
  intro h
  have hzp : 0 < ‖z‖ := lt_trans one_pos hz
  have hz0 : z ≠ 0 := norm_pos_iff.mp hzp
  have hcz0 : starRingEnd ℂ z ≠ 0 := by
    intro h0
    apply hz0
    rw [← Complex.conj_conj z, h0, map_zero]
  obtain ⟨w, hw⟩ : ∃ w : ℂ, w = (starRingEnd ℂ z)⁻¹ := ⟨_, rfl⟩
  have hw0 : w ≠ 0 := by
    rw [hw]
    exact inv_ne_zero hcz0
  have hwn : ‖w‖ = ‖z‖⁻¹ := by
    rw [hw, norm_inv, Complex.norm_conj]
  have hw1 : ‖w‖ ≤ 1 := by
    rw [hwn]
    exact inv_le_one_of_one_le₀ hz.le
  have hwz : (starRingEnd ℂ w)⁻¹ = z := by
    rw [hw, map_inv₀, Complex.conj_conj, inv_inv]
  have h1 := norm_eval_pstar P z hz0
  rw [← hw] at h1
  have h2 := norm_eval_pstar P w hw0
  rw [hwz, hwn] at h2
  have h3 := norm_pstar_le P hP w hw1
  have hPw : 0 < ‖P.eval w‖ := norm_pos_iff.mpr (hP w hw1)
  have hzd : 0 < ‖z‖ ^ P.natDegree := pow_pos hzp _
  have h4 : ‖P.eval z‖ = ‖z‖ ^ P.natDegree * ‖(pstar P).eval w‖ := by
    rw [h2, inv_pow, ← mul_assoc, mul_inv_cancel₀ hzd.ne', one_mul]
  have h5 : ‖P.eval z‖ ≤ ‖z‖ ^ P.natDegree * ‖P.eval w‖ := by
    rw [h4]
    exact mul_le_mul_of_nonneg_left h3 hzd.le
  have h6 : ‖P.eval z‖ = ‖z‖ ^ k * (‖z‖ ^ P.natDegree * ‖P.eval w‖) := by
    rw [eval_add, eval_mul, eval_pow, eval_X] at h
    rw [eq_neg_of_add_eq_zero_left h, norm_neg, norm_mul, norm_pow, h1]
  have h7 : 1 < ‖z‖ ^ k := one_lt_pow₀ hz hk.ne'
  have h8 : 0 < ‖z‖ ^ P.natDegree * ‖P.eval w‖ := mul_pos hzd hPw
  have h9 : 1 * (‖z‖ ^ P.natDegree * ‖P.eval w‖)
      < ‖z‖ ^ k * (‖z‖ ^ P.natDegree * ‖P.eval w‖) := mul_lt_mul_of_pos_right h7 h8
  rw [one_mul] at h9
  linarith

/-- `f = P + X ^ (n - P.natDegree) * pstar P`.  (`P = 1` gives `1 + X ^ n`.) -/
theorem exists_recip (P : ℂ[X]) (hP0 : P.eval 0 = 1) (hP : ∀ z : ℂ, ‖z‖ ≤ 1 → P.eval z ≠ 0)
    (n : ℕ) (hn : P.natDegree < n) :
    ∃ f : ℂ[X], f.Monic ∧ f.natDegree = n ∧ (∀ z ∈ f.roots, ‖z‖ ≤ 1) ∧
      ∀ z : ℂ, ‖z‖ ≤ 1 → (1 - ‖z‖ ^ (n - P.natDegree)) * ‖P.eval z‖ ≤ ‖f.eval z‖ := by
  obtain ⟨hm, hdeg⟩ := pstar_monic P hP0
  have hQm : (X ^ (n - P.natDegree) * pstar P).Monic := (monic_X_pow _).mul hm
  have hQd : (X ^ (n - P.natDegree) * pstar P).natDegree = n := by
    rw [(monic_X_pow (R := ℂ) (n - P.natDegree)).natDegree_mul hm, natDegree_X_pow, hdeg]
    omega
  have hlt : P.natDegree < (X ^ (n - P.natDegree) * pstar P).natDegree := by
    rw [hQd]
    exact hn
  refine ⟨P + X ^ (n - P.natDegree) * pstar P, hQm.add_of_right (degree_lt_degree hlt), ?_, ?_, ?_⟩
  · rw [natDegree_add_eq_right_of_natDegree_lt hlt, hQd]
  · intro z hz
    by_contra hcon
    have hcon' : 1 < ‖z‖ := not_le.mp hcon
    exact eval_ne_zero_outside P hP (n - P.natDegree) (Nat.sub_pos_of_lt hn) z hcon'
      (isRoot_of_mem_roots hz)
  · intro z hz
    have h1 := norm_pstar_le P hP z hz
    have h2 : ‖P.eval z‖ - ‖z ^ (n - P.natDegree) * (pstar P).eval z‖
        ≤ ‖P.eval z + z ^ (n - P.natDegree) * (pstar P).eval z‖ := by
      have h3 := norm_sub_norm_le (P.eval z) (-(z ^ (n - P.natDegree) * (pstar P).eval z))
      rw [norm_neg, sub_neg_eq_add] at h3
      exact h3
    have h4 : ‖z ^ (n - P.natDegree) * (pstar P).eval z‖
        ≤ ‖z‖ ^ (n - P.natDegree) * ‖P.eval z‖ := by
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left h1 (pow_nonneg (norm_nonneg _) _)
    rw [eval_add, eval_mul, eval_pow, eval_X]
    linarith

/-! Part 4: the path -/

/-- Induction on `j`.  Step: `‖γ s‖ = r (j+1)`, IVT on `[0, s]` gives `t ≤ s` with
`‖γ t‖ = r j`; both points are in the gaps, so `(-1)^j Re γ t > 1/4`, `(-1)^(j+1) Re γ s > 1/4`
and `dist (γ t) (γ s) ≥ 1/2`; conclude with `eVariationOn.Icc_add_Icc` (with `s = univ`) and
`eVariationOn.edist_le`. -/
theorem variation_induction (r : ℕ → ℝ) (hr : StrictMono r) (h0 : ∀ j, 1 / 2 ≤ r j)
    (J : ℕ) (γ : ℝ → ℂ) (hc : ContinuousOn γ (Icc 0 1)) (hγ0 : γ 0 = 0)
    (hav : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∉ barrier r J) (j : ℕ) (hj : j < J) :
    ∀ s ∈ Icc (0 : ℝ) 1, ‖γ s‖ = r j →
      ENNReal.ofReal ((j : ℝ) / 2) ≤ eVariationOn γ (Icc 0 s) := by
  induction j with
  | zero =>
    intro s _ _
    simp
  | succ j ih =>
    intro s hs hsr
    have hj' : j < J := Nat.lt_of_succ_lt hj
    have hcs : ContinuousOn (fun t => ‖γ t‖) (Icc 0 s) :=
      (hc.mono (Icc_subset_Icc_right hs.2)).norm
    have hmem : r j ∈ Icc (‖γ 0‖) (‖γ s‖) := by
      constructor
      · rw [hγ0, norm_zero]
        have := h0 j
        linarith
      · rw [hsr]
        exact (hr (Nat.lt_succ_self j)).le
    obtain ⟨t, ht, htr⟩ := intermediate_value_Icc hs.1 hcs hmem
    have htr' : ‖γ t‖ = r j := htr
    have ht1 : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, le_trans ht.2 hs.2⟩
    have hI := ih hj' t ht1 htr'
    have hgt : 1 / 4 < (-1 : ℝ) ^ j * (γ t).re := by
      by_contra hcon
      exact hav t ht1 ⟨j, hj', htr', not_lt.mp hcon⟩
    have hgs : 1 / 4 < (-1 : ℝ) ^ (j + 1) * (γ s).re := by
      by_contra hcon
      exact hav s hs ⟨j + 1, hj, hsr, not_lt.mp hcon⟩
    have hd : 1 / 2 ≤ dist (γ t) (γ s) := by
      have h1 : |(γ t - γ s).re| ≤ ‖γ t - γ s‖ := Complex.abs_re_le_norm _
      have h2 : |(-1 : ℝ) ^ j * (γ t - γ s).re| = |(γ t - γ s).re| := by
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      have h3 : (-1 : ℝ) ^ j * (γ t - γ s).re
          = (-1 : ℝ) ^ j * (γ t).re + (-1 : ℝ) ^ (j + 1) * (γ s).re := by
        rw [Complex.sub_re, pow_succ]
        ring
      have h4 := le_abs_self ((-1 : ℝ) ^ j * (γ t - γ s).re)
      rw [dist_eq_norm]
      linarith
    have he : ENNReal.ofReal (1 / 2) ≤ eVariationOn γ (Icc t s) := by
      calc ENNReal.ofReal (1 / 2) ≤ ENNReal.ofReal (dist (γ t) (γ s)) :=
            ENNReal.ofReal_le_ofReal hd
        _ = edist (γ t) (γ s) := (edist_dist _ _).symm
        _ ≤ eVariationOn γ (Icc t s) :=
            eVariationOn.edist_le γ (left_mem_Icc.mpr ht.2) (right_mem_Icc.mpr ht.2)
    have hadd := eVariationOn.Icc_add_Icc γ (s := univ) ht.1 ht.2 (mem_univ t)
    simp only [univ_inter] at hadd
    rw [← hadd]
    have hsplit : ENNReal.ofReal (((j + 1 : ℕ) : ℝ) / 2)
        = ENNReal.ofReal ((j : ℝ) / 2) + ENNReal.ofReal (1 / 2) := by
      rw [← ENNReal.ofReal_add (by positivity) (by norm_num)]
      congr 1
      push_cast
      ring
    rw [hsplit]
    exact add_le_add hI he

/-- `J = 0` forces `M < 0`, `ENNReal.ofReal M = 0`.  Otherwise IVT gives `s` with
`‖γ s‖ = r (J-1) < 1`, then `variation_induction` with `j = J - 1` and monotonicity. -/
theorem variation_lower (r : ℕ → ℝ) (hr : StrictMono r) (h0 : ∀ j, 1 / 2 ≤ r j)
    (h1 : ∀ j, r j < 1) (J : ℕ) (γ : ℝ → ℂ) (hc : ContinuousOn γ (Icc 0 1)) (hγ0 : γ 0 = 0)
    (hγ1 : ‖γ 1‖ = 1) (hav : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∉ barrier r J) (M : ℝ)
    (hM : 2 * M + 1 ≤ (J : ℝ)) : ENNReal.ofReal M ≤ eVariationOn γ (Icc 0 1) := by
  cases J with
  | zero =>
    have hM0 : M ≤ 0 := by
      rw [Nat.cast_zero] at hM
      linarith
    rw [ENNReal.ofReal_of_nonpos hM0]
    simp
  | succ j =>
    have hcs : ContinuousOn (fun t => ‖γ t‖) (Icc 0 1) := hc.norm
    have hmem : r j ∈ Icc (‖γ 0‖) (‖γ 1‖) := by
      constructor
      · rw [hγ0, norm_zero]
        have := h0 j
        linarith
      · rw [hγ1]
        exact (h1 j).le
    obtain ⟨s, hs, hsr⟩ := intermediate_value_Icc (zero_le_one' ℝ) hcs hmem
    have hI := variation_induction r hr h0 (j + 1) γ hc hγ0 hav j (Nat.lt_succ_self j) s hs hsr
    have hMj : M ≤ (j : ℝ) / 2 := by
      push_cast at hM
      linarith
    calc ENNReal.ofReal M ≤ ENNReal.ofReal ((j : ℝ) / 2) := ENNReal.ofReal_le_ofReal hMj
      _ ≤ eVariationOn γ (Icc 0 s) := hI
      _ ≤ eVariationOn γ (Icc 0 1) := eVariationOn.mono γ (Icc_subset_Icc_right hs.2)

end OMA.E1120

/-! Assembly -/

open OMA.E1120 Polynomial Set in
theorem OMA.solution : type_of% @OMA.S_erdos_1120.main := by
  intro M
  obtain ⟨J, hJ⟩ := exists_nat_ge (2 * M + 1)
  have hB1 : ∀ z ∈ barrier rad J, ‖z‖ ≤ 1 := by
    rintro z ⟨j, -, hz, -⟩
    rw [hz]
    exact (rad_lt j).le
  obtain ⟨h, hh0, hhre⟩ := exists_h (barrier rad J) (barrier_compact rad J)
    (zero_notMem_barrier rad rad_ge J) hB1 (component_unbounded rad rad_strictMono rad_ge J)
  obtain ⟨P, hP0, hP, δ, hδ, hPB⟩ := exists_P (barrier rad J) h hh0 hhre
  have hq0 : 0 ≤ rad J := le_trans (by norm_num) (rad_ge J)
  obtain ⟨n₀, hn₀⟩ := exists_pow_bound (rad J) δ hq0 (rad_lt J) hδ P.natDegree
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨hdn, hpow⟩ := hn₀ n hn
  obtain ⟨f, hfm, hfd, hfr, hfl⟩ := exists_recip P hP0 hP n hdn
  refine ⟨f, hfm, hfd, hfr, fun γ hc hγ0 hγ1 hE => ?_⟩
  refine variation_lower rad rad_strictMono rad_ge rad_lt J γ hc hγ0 hγ1 (fun t ht hB => ?_) M hJ
  have hle := hE t ht
  have hz1 := hB1 _ hB
  have h2 := hfl _ hz1
  have h3 := hPB _ hB
  obtain ⟨j, hjJ, hz, -⟩ := hB
  have hzq : ‖γ t‖ ≤ rad J := by
    rw [hz]
    exact (rad_strictMono hjJ).le
  have h4 : ‖γ t‖ ^ (n - P.natDegree) ≤ rad J ^ (n - P.natDegree) :=
    pow_le_pow_left₀ (norm_nonneg _) hzq _
  have h5 : rad J ^ (n - P.natDegree) ≤ 1 := pow_le_one₀ hq0 (rad_lt J).le
  have h6 : (1 - rad J ^ (n - P.natDegree)) * (1 + δ)
      ≤ (1 - ‖γ t‖ ^ (n - P.natDegree)) * ‖P.eval (γ t)‖ := by
    apply mul_le_mul (by linarith) h3 (by linarith) (by linarith)
  linarith
