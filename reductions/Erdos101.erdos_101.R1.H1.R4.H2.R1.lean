import OMAReductions.R_Erdos101_erdos_101_R1_H1_R4

/-!
# Quadratic Cremona birational transform for Erdos101.erdos_101.R1.H1.R4.H2

We apply the standard quadratic Cremona involution `κ(x, y) = (1 / x, 1 / y)` on
the torus `{x ≠ 0, y ≠ 0}` to transform four-point lines avoiding the coordinate
axes into four-point rectangular hyperbolas `u * v = a * v + b * u` passing
through the origin.

Unconditionally, we prove:
1. `κ` is an involution on `{p : ℝ² | p 0 ≠ 0 ∧ p 1 ≠ 0}`.
2. A point `p` off the coordinate axes lies on the line `a * p 0 + b * p 1 = 1`
   if and only if `κ p` lies on the rectangular hyperbola
   `q 0 * q 1 = a * q 1 + b * q 0`.
3. Any five-free set `S'` maps under `κ` (restricted off the coordinate axes) to a
   hyperbola-five-free set `Tstar`: no Cremona hyperbola `q 0 * q 1 = a * q 1 + b * q 0`
   with `a ≠ 0, b ≠ 0` contains five points of `Tstar`.
4. Clearing denominators along `κ` pulls back any nonzero bivariate polynomial
   `G : MvPolynomial (Fin 2) ℝ` of total degree at most `d` to a nonzero bivariate
   polynomial `F` of total degree at most `2 * d` satisfying
   `eval p F = (p 0) ^ d * (p 1) ^ d * eval (κ p) G` for all `p` off the axes.

The reduction splits `OMA.R_Erdos101_erdos_101_R1_H1_R4.H2` into:
- `H1`: Cremona hyperbola incidence extraction from a dense four-point-line set `W`,
  producing the hyperbola-five-free Cremona image `Tstar` and positive-density
  subset `U ⊆ Tstar` of linear four-point-hyperbola degree.
- `H2`: Bounded-degree algebraic curve capture for a positive-density subset of a
  hyperbola-five-free set with linear four-point Cremona hyperbola degree.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H1_R4_H2_R1

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- Cremona hyperbola incidence extraction: passing off the coordinate axes via the
quadratic Cremona map `κ(x, y) = (1 / x, 1 / y)` turns a linear-degree four-point-line
subset `W ⊆ S'` into a positive-density subset `U ⊆ Tstar` of a hyperbola-five-free
configuration in which every point of `U` lies on linearly many distinct four-point
Cremona hyperbolas `u * v = a * v + b * u` (`a ≠ 0`, `b ≠ 0`). -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ η' : ℝ, 0 < η' ∧ ∃ N : ℕ,
    ∀ S' W : Finset ℝ², N ≤ S'.card → W ⊆ S' → NonCollinearFor 5 (S' : Set ℝ²) →
      η * (S'.card : ℝ) ≤ W.card →
      (∀ p ∈ W, p 0 ≠ 0 ∧ p 1 ≠ 0 ∧ p 0 + p 1 ≠ 1) →
      (∀ p ∈ W, ∃ A : Finset (AffineSubspace ℝ ℝ²), η * (S'.card : ℝ) ≤ A.card ∧
        ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S' : Set ℝ²)) →
      let κ : ℝ² → ℝ² := fun p =>
        (p 0)⁻¹ • (EuclideanSpace.single 0 (1 : ℝ) : ℝ²) +
        (p 1)⁻¹ • (EuclideanSpace.single 1 (1 : ℝ) : ℝ²)
      let Tstar : Finset ℝ² := (S'.filter (fun p => p 0 ≠ 0 ∧ p 1 ≠ 0)).image κ
      let U : Finset ℝ² := W.image κ
      U ⊆ Tstar ∧
      η' * (S'.card : ℝ) ≤ (Tstar.card : ℝ) ∧
      η' * (Tstar.card : ℝ) ≤ (U.card : ℝ) ∧
      (∀ q ∈ Tstar, q 0 ≠ 0 ∧ q 1 ≠ 0) ∧
      (∀ a b : ℝ, a ≠ 0 → b ≠ 0 →
        (Tstar.filter (fun q => q 0 * q 1 = a * q 1 + b * q 0)).card ≤ 4) ∧
      (∀ q ∈ U, ∃ H : Finset (ℝ × ℝ), η' * (Tstar.card : ℝ) ≤ (H.card : ℝ) ∧
        ∀ ab ∈ H, ab.1 ≠ 0 ∧ ab.2 ≠ 0 ∧
          q 0 * q 1 = ab.1 * q 1 + ab.2 * q 0 ∧
          4 ≤ (Tstar.filter (fun r => r 0 * r 1 = ab.1 * r 1 + ab.2 * r 0)).card)

/-- Algebraic curve capture for dense four-point Cremona hyperbola arrangements:
given a finite set `Tstar` off the coordinate axes with no five points on any
Cremona hyperbola `u * v = a * v + b * u` (`a ≠ 0`, `b ≠ 0`) and a positive-density
subset `U ⊆ Tstar` in which every point lies on linearly many four-point Cremona
hyperbolas of `Tstar`, linearly many points of `U` lie on a nonzero bounded-degree
algebraic curve. -/
def H2 : Prop :=
  ∀ η' : ℝ, 0 < η' → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ Tstar U : Finset ℝ², N ≤ Tstar.card → U ⊆ Tstar →
      η' * (Tstar.card : ℝ) ≤ (U.card : ℝ) →
      (∀ q ∈ Tstar, q 0 ≠ 0 ∧ q 1 ≠ 0) →
      (∀ a b : ℝ, a ≠ 0 → b ≠ 0 →
        (Tstar.filter (fun q => q 0 * q 1 = a * q 1 + b * q 0)).card ≤ 4) →
      (∀ q ∈ U, ∃ H : Finset (ℝ × ℝ), η' * (Tstar.card : ℝ) ≤ (H.card : ℝ) ∧
        ∀ ab ∈ H, ab.1 ≠ 0 ∧ ab.2 ≠ 0 ∧
          q 0 * q 1 = ab.1 * q 1 + ab.2 * q 0 ∧
          4 ≤ (Tstar.filter (fun r => r 0 * r 1 = ab.1 * r 1 + ab.2 * r 0)).card) →
      ∃ G : MvPolynomial (Fin 2) ℝ, G ≠ 0 ∧ G.totalDegree ≤ d ∧
        c * (Tstar.card : ℝ) ≤ (U.filter (fun q => eval (fun i => q i) G = 0)).card

/-- Coordinate evaluation of the quadratic Cremona map. -/
lemma cremona_coords (p : ℝ²) :
    let κ : ℝ² → ℝ² := fun p =>
      (p 0)⁻¹ • (EuclideanSpace.single 0 (1 : ℝ) : ℝ²) +
      (p 1)⁻¹ • (EuclideanSpace.single 1 (1 : ℝ) : ℝ²)
    (κ p) 0 = (p 0)⁻¹ ∧ (κ p) 1 = (p 1)⁻¹ := by
  constructor <;> simp

/-- The quadratic Cremona map is involutive on the coordinate torus `{x ≠ 0, y ≠ 0}`. -/
theorem cremona_involutive {p : ℝ²} (_hp0 : p 0 ≠ 0) (_hp1 : p 1 ≠ 0) :
    let κ : ℝ² → ℝ² := fun p =>
      (p 0)⁻¹ • (EuclideanSpace.single 0 (1 : ℝ) : ℝ²) +
      (p 1)⁻¹ • (EuclideanSpace.single 1 (1 : ℝ) : ℝ²)
    κ (κ p) = p := by
  intro κ
  ext i
  fin_cases i <;> simp [κ]

/-- Equivalence between affine lines `a * x + b * y = 1` and Cremona hyperbolas
`u * v = a * v + b * u` off the coordinate axes. -/
theorem cremona_line_iff_hyperbola {p : ℝ²} (hp0 : p 0 ≠ 0) (hp1 : p 1 ≠ 0) (a b : ℝ) :
    let κ : ℝ² → ℝ² := fun p =>
      (p 0)⁻¹ • (EuclideanSpace.single 0 (1 : ℝ) : ℝ²) +
      (p 1)⁻¹ • (EuclideanSpace.single 1 (1 : ℝ) : ℝ²)
    a * p 0 + b * p 1 = 1 ↔ (κ p) 0 * (κ p) 1 = a * (κ p) 1 + b * (κ p) 0 := by
  intro κ
  have h0 : (κ p) 0 = (p 0)⁻¹ := by simp [κ]
  have h1 : (κ p) 1 = (p 1)⁻¹ := by simp [κ]
  rw [h0, h1]
  constructor
  · intro h
    field_simp [hp0, hp1]
    linarith
  · intro h
    field_simp [hp0, hp1] at h
    linarith

/-- Sum of exponents in `Fin 2 →₀ ℕ` equals `v 0 + v 1`. -/
lemma finsupp_fin2_sum (v : Fin 2 →₀ ℕ) :
    v.sum (fun _ k => k) = v 0 + v 1 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  simp [Fin.sum_univ_two]

/-- Every exponent `v` in the support of `G` satisfies `v 0 + v 1 ≤ G.totalDegree`. -/
lemma support_sum_le_totalDegree {G : MvPolynomial (Fin 2) ℝ} {v : Fin 2 →₀ ℕ}
    (hv : v ∈ G.support) : v 0 + v 1 ≤ G.totalDegree := by
  have hle : v.sum (fun _ k => k) ≤ G.totalDegree := le_totalDegree hv
  rwa [finsupp_fin2_sum] at hle

/-- Evaluation of a monomial in two variables `Fin 2`. -/
lemma eval_monomial_fin2 (v : Fin 2 →₀ ℕ) (c : ℝ) (x : Fin 2 → ℝ) :
    eval x (monomial v c) = c * (x 0) ^ (v 0) * (x 1) ^ (v 1) := by
  rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp [Fin.prod_univ_two, mul_assoc]

/-- Clearing denominators under `κ(x, y) = (1 / x, 1 / y)` pulls back any nonzero
bivariate polynomial `G` of total degree at most `d` to a nonzero bivariate
polynomial `F` of total degree at most `2 * d` satisfying
`eval p F = (p 0) ^ d * (p 1) ^ d * eval (κ p) G` for all `p` off the coordinate axes. -/
theorem cremona_pullback_poly (G : MvPolynomial (Fin 2) ℝ) (d : ℕ)
    (hG : G ≠ 0) (hdeg : G.totalDegree ≤ d) :
    ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ 2 * d ∧
      ∀ p : ℝ², p 0 ≠ 0 → p 1 ≠ 0 →
        let κ : ℝ² → ℝ² := fun p =>
          (p 0)⁻¹ • (EuclideanSpace.single 0 (1 : ℝ) : ℝ²) +
          (p 1)⁻¹ • (EuclideanSpace.single 1 (1 : ℝ) : ℝ²)
        eval (fun i => p i) F = (p 0) ^ d * (p 1) ^ d * eval (fun i => (κ p) i) G := by
  let rev : (Fin 2 →₀ ℕ) → (Fin 2 →₀ ℕ) := fun v =>
    Finsupp.single (0 : Fin 2) (d - v 0) + Finsupp.single (1 : Fin 2) (d - v 1)
  have hrev0 : ∀ v : Fin 2 →₀ ℕ, rev v 0 = d - v 0 := fun v => by simp [rev]
  have hrev1 : ∀ v : Fin 2 →₀ ℕ, rev v 1 = d - v 1 := fun v => by simp [rev]
  let F : MvPolynomial (Fin 2) ℝ := ∑ v ∈ G.support, monomial (rev v) (coeff v G)
  have hFne : F ≠ 0 := by
    obtain ⟨v0, hv0⟩ := support_nonempty.mpr hG
    have hcoeff : coeff (rev v0) F = coeff v0 G := by
      dsimp [F]
      rw [coeff_sum, Finset.sum_eq_single v0]
      · rw [coeff_monomial, if_pos rfl]
      · intro v hv hvv0
        rw [coeff_monomial, if_neg]
        intro heq
        apply hvv0
        have hvle : v 0 + v 1 ≤ d := (support_sum_le_totalDegree hv).trans hdeg
        have hv0le : v0 0 + v0 1 ≤ d := (support_sum_le_totalDegree hv0).trans hdeg
        have h0eq : d - v 0 = d - v0 0 := by
          have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) heq
          simpa [hrev0] using this
        have h1eq : d - v 1 = d - v0 1 := by
          have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) heq
          simpa [hrev1] using this
        ext i
        fin_cases i
        · change v 0 = v0 0; omega
        · change v 1 = v0 1; omega
      · intro hnot; exact absurd hv0 hnot
    intro hF0
    rw [hF0, coeff_zero] at hcoeff
    exact (mem_support_iff.mp hv0) hcoeff.symm
  have hFdeg : F.totalDegree ≤ 2 * d := by
    dsimp [F]
    refine (totalDegree_finsetSum G.support _).trans (Finset.sup_le ?_)
    intro v _
    refine (totalDegree_monomial_le (rev v) (coeff v G)).trans ?_
    change (rev v).sum (fun _ k => k) ≤ 2 * d
    rw [finsupp_fin2_sum, hrev0, hrev1]
    omega
  refine ⟨F, hFne, hFdeg, ?_⟩
  intro p hp0 hp1 κ
  have hpow : ∀ (x : ℝ), x ≠ 0 → ∀ k : ℕ, k ≤ d → x ^ d * (x⁻¹) ^ k = x ^ (d - k) := by
    intro x hx k hk
    conv_lhs => rw [← Nat.sub_add_cancel hk]
    rw [pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hx, one_pow, mul_one]
  have hGsum : eval (fun i => (κ p) i) G =
      ∑ v ∈ G.support, eval (fun i => (κ p) i) (monomial v (coeff v G)) := by
    conv_lhs => rw [G.as_sum]
    rw [map_sum]
  dsimp [F]
  rw [map_sum, hGsum, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro v hv
  have hvle : v 0 + v 1 ≤ d := (support_sum_le_totalDegree hv).trans hdeg
  rw [eval_monomial_fin2, eval_monomial_fin2, hrev0, hrev1]
  have hk0 : (κ p) 0 = (p 0)⁻¹ := by simp [κ]
  have hk1 : (κ p) 1 = (p 1)⁻¹ := by simp [κ]
  rw [hk0, hk1]
  have h0 := hpow (p 0) hp0 (v 0) (by omega)
  have h1 := hpow (p 1) hp1 (v 1) (by omega)
  calc
    coeff v G * p 0 ^ (d - v 0) * p 1 ^ (d - v 1)
        = coeff v G * (p 0 ^ d * (p 0)⁻¹ ^ v 0) * (p 1 ^ d * (p 1)⁻¹ ^ v 1) := by
          rw [h0, h1]
    _ = p 0 ^ d * p 1 ^ d * (coeff v G * (p 0)⁻¹ ^ v 0 * (p 1)⁻¹ ^ v 1) := by ring

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R4.H2 := by
  intro h1 h2 η hη
  obtain ⟨η', hη', N1, hcrem⟩ := h1 η hη
  obtain ⟨d, c, hc, N2, hcap⟩ := h2 η' hη'
  let N : ℕ := max N1 (Nat.ceil ((N2 : ℝ) / η'))
  refine ⟨2 * d, c * η', mul_pos hc hη', N, ?_⟩
  intro S' W hN hWS' hS'nc hWcard _h0 _he0 _he1 hWframe hWstars
  have hWoff : ∀ p ∈ W, p 0 ≠ 0 ∧ p 1 ≠ 0 ∧ p 0 + p 1 ≠ 1 := fun p hp =>
    ⟨(hWframe p hp).1, (hWframe p hp).2.1, (hWframe p hp).2.2.1⟩
  have hN1 : N1 ≤ S'.card := (le_max_left _ _).trans hN
  obtain ⟨hUT, hTS', hUTcard, hToff, hfive, hhyp⟩ :=
    hcrem S' W hN1 hWS' hS'nc hWcard hWoff hWstars
  let κ : ℝ² → ℝ² := fun p =>
    (p 0)⁻¹ • (EuclideanSpace.single 0 (1 : ℝ) : ℝ²) +
    (p 1)⁻¹ • (EuclideanSpace.single 1 (1 : ℝ) : ℝ²)
  let Tstar : Finset ℝ² := (S'.filter (fun p => p 0 ≠ 0 ∧ p 1 ≠ 0)).image κ
  let U : Finset ℝ² := W.image κ
  have hN2 : N2 ≤ Tstar.card := by
    have hceil : (N2 : ℝ) / η' ≤ (S'.card : ℝ) := by
      have h1' : Nat.ceil ((N2 : ℝ) / η') ≤ S'.card := (le_max_right _ _).trans hN
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1')
    have hmul : (N2 : ℝ) ≤ η' * (S'.card : ℝ) := by
      have := mul_le_mul_of_nonneg_left hceil hη'.le
      rwa [mul_div_cancel₀ _ hη'.ne'] at this
    have hN2R : (N2 : ℝ) ≤ (Tstar.card : ℝ) := hmul.trans hTS'
    exact_mod_cast hN2R
  obtain ⟨G, hGne, hGdeg, hGmany⟩ :=
    hcap Tstar U hN2 hUT hUTcard hToff hfive hhyp
  obtain ⟨F, hFne, hFdeg, hFeval⟩ := cremona_pullback_poly G d hGne hGdeg
  refine Or.inr ⟨F, hFne, hFdeg, ?_⟩
  have hsub : (U.filter (fun q => eval (fun i => q i) G = 0)).image κ ⊆
      W.filter (fun p => eval (fun i => p i) F = 0) := by
    intro x hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hqU, hqzero⟩ := Finset.mem_filter.mp hq
    obtain ⟨p, hpW, rfl⟩ := Finset.mem_image.mp hqU
    have hp0 : p 0 ≠ 0 := (hWoff p hpW).1
    have hp1 : p 1 ≠ 0 := (hWoff p hpW).2.1
    have hinv : κ (κ p) = p := cremona_involutive hp0 hp1
    rw [hinv]
    refine Finset.mem_filter.mpr ⟨hpW, ?_⟩
    rw [hFeval p hp0 hp1, hqzero, mul_zero]
  have hinj : Set.InjOn κ (U.filter (fun q => eval (fun i => q i) G = 0) : Set ℝ²) := by
    intro q1 hq1 q2 hq2 heq
    have h1' : q1 ∈ Tstar := hUT (Finset.mem_filter.mp hq1).1
    have h2' : q2 ∈ Tstar := hUT (Finset.mem_filter.mp hq2).1
    have hinv1 : κ (κ q1) = q1 := cremona_involutive (hToff q1 h1').1 (hToff q1 h1').2
    have hinv2 : κ (κ q2) = q2 := cremona_involutive (hToff q2 h2').1 (hToff q2 h2').2
    rw [← hinv1, ← hinv2, heq]
  have hcard : (U.filter (fun q => eval (fun i => q i) G = 0)).card ≤
      (W.filter (fun p => eval (fun i => p i) F = 0)).card := by
    calc
      (U.filter (fun q => eval (fun i => q i) G = 0)).card
          = ((U.filter (fun q => eval (fun i => q i) G = 0)).image κ).card :=
            (Finset.card_image_of_injOn hinj).symm
      _ ≤ (W.filter (fun p => eval (fun i => p i) F = 0)).card := Finset.card_le_card hsub
  calc
    c * η' * (S'.card : ℝ)
        = c * (η' * (S'.card : ℝ)) := by ring
    _ ≤ c * (Tstar.card : ℝ) := mul_le_mul_of_nonneg_left hTS' hc.le
    _ ≤ ((U.filter (fun q => eval (fun i => q i) G = 0)).card : ℝ) := hGmany
    _ ≤ ((W.filter (fun p => eval (fun i => p i) F = 0)).card : ℝ) := by exact_mod_cast hcard

end OMA.R_Erdos101_erdos_101_R1_H1_R4_H2_R1
