import OMAReductions.R_Erdos101_erdos_101_R1

/-!
# General x-position shear normalization and algebraic special-case curve lift

We decouple the bounded-degree algebraic capture problem `OMA.R_Erdos101_erdos_101_R1.H1`
into two independent pieces tailored to algebraic special cases in vertical-free general
`x`-position:

1. `H1` normalizes any point configuration `S` with no five collinear points by an
   explicit horizontal shear `(x, y) ↦ (x + μ y, y)` so that all points of `S` acquire
   pairwise distinct `x`-coordinates while preserving `NonCollinearFor 5`, the subset
   density of `T`, and all linear four-point-line pencils.
2. `H2` asks that any sufficiently large vertical-free configuration with linear
   four-point-line pencils places a positive proportion of `T'` on either a bounded-degree
   univariate polynomial graph `y = P(x)`, a bounded-degree hyperelliptic curve
   `y^2 = P(x)`, or a finite union of at most `k` bounded-degree algebraic curves.

Unconditionally, we prove:
- `cubic_graph_no_four_collinear`: no four distinct points on the graph `y = P(x)` of a
  univariate polynomial of degree `2` or `3` are collinear.
- `poly_graph_to_mvPoly`: any polynomial graph `y = P(x)` lifts to a nonzero bivariate
  polynomial of total degree at most `d`.
- `hyperelliptic_to_mvPoly`: any elliptic or hyperelliptic curve `y^2 = P(x)` lifts to
  a nonzero bivariate polynomial of total degree at most `d`.
- `finite_union_curves_to_mvPoly`: any finite family of at most `k` nonzero curves of
  total degree at most `d` lifts to a single nonzero product curve of degree at most `k * d`.
- `shear_pullback_poly`: pulling back any nonzero bivariate polynomial along a horizontal
  shear preserves nonvanishing, exact total degree, and pointwise evaluation.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H1_R5

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- General `x`-position horizontal shear normalization: there exists a shear parameter
`μ : ℝ` such that the sheared configuration `S.image sh` has pairwise distinct
`x`-coordinates and preserves `NonCollinearFor 5`, the density of `T.image sh`, and all
linear four-point-line pencils. -/
def H1 : Prop :=
  ∀ τ : ℝ, 0 < τ → ∀ S T : Finset ℝ², T ⊆ S → NonCollinearFor 5 (S : Set ℝ²) →
    τ * S.card ≤ T.card →
    (∀ p ∈ T, ∃ A : Finset (AffineSubspace ℝ ℝ²), τ * S.card ≤ A.card ∧
      ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    ∃ μ : ℝ,
      let sh : ℝ² → ℝ² := fun p =>
        (p 0 + μ * p 1) • (EuclideanSpace.single 0 (1 : ℝ) : ℝ²) +
        p 1 • (EuclideanSpace.single 1 (1 : ℝ) : ℝ²)
      (∀ p ∈ S.image sh, ∀ q ∈ S.image sh, p 0 = q 0 → p = q) ∧
      NonCollinearFor 5 ((S.image sh : Finset ℝ²) : Set ℝ²) ∧
      τ * (S.image sh).card ≤ (T.image sh).card ∧
      ∀ p ∈ T.image sh, ∃ A : Finset (AffineSubspace ℝ ℝ²), τ * (S.image sh).card ≤ A.card ∧
        ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 ((S.image sh : Finset ℝ²) : Set ℝ²)

/-- General `x`-position algebraic special-case capture: in any sufficiently large
vertical-free configuration with no five collinear points and linear four-point-line
pencils, a positive fraction of `T'` lies on a bounded-degree polynomial graph
`y = P(x)`, a bounded-degree hyperelliptic curve `y^2 = P(x)`, or a finite union of at
most `k` bounded-degree algebraic curves. -/
def H2 : Prop :=
  ∀ τ : ℝ, 0 < τ → ∃ d k : ℕ, 2 ≤ d ∧ 1 ≤ k ∧ ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ S' T' : Finset ℝ², N ≤ S'.card → T' ⊆ S' →
      (∀ p ∈ S', ∀ q ∈ S', p 0 = q 0 → p = q) →
      NonCollinearFor 5 (S' : Set ℝ²) →
      τ * S'.card ≤ T'.card →
      (∀ p ∈ T', ∃ A : Finset (AffineSubspace ℝ ℝ²), τ * S'.card ≤ A.card ∧
        ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S' : Set ℝ²)) →
      (∃ P : Polynomial ℝ, P.natDegree ≤ d ∧
        c * S'.card ≤ (T'.filter (fun p => p 1 = P.eval (p 0))).card) ∨
      (∃ P : Polynomial ℝ, P.natDegree ≤ d ∧
        c * S'.card ≤ (T'.filter (fun p => (p 1) ^ 2 = P.eval (p 0))).card) ∨
      (∃ fs : Finset (MvPolynomial (Fin 2) ℝ), fs.Nonempty ∧ fs.card ≤ k ∧
        (∀ f ∈ fs, f ≠ 0 ∧ f.totalDegree ≤ d) ∧
        c * S'.card ≤ (T'.filter (fun p => ∃ f ∈ fs, eval (fun i => p i) f = 0)).card)

/-- No four distinct points on the graph `y = P(x)` of a quadratic or cubic univariate
polynomial are collinear. -/
theorem cubic_graph_no_four_collinear (P : Polynomial ℝ)
    (hdeg_lo : 2 ≤ P.natDegree) (hdeg_hi : P.natDegree ≤ 3) :
    NonCollinearFor 4 {p : ℝ² | p 1 = P.eval (p 0)} := by
  intro A hA hAfin hAcard hAcol
  let F : Finset ℝ² := hAfin.toFinset
  have hFcard : F.card = 4 := by
    rw [← Set.ncard_eq_toFinset_card A hAfin]
    exact hAcard
  have hFmem : ∀ p ∈ F, p 1 = P.eval (p 0) := fun p hp => hA ((Set.Finite.mem_toFinset hAfin).mp hp)
  rw [collinear_iff_exists_forall_eq_smul_vadd] at hAcol
  obtain ⟨p0, v, hp0⟩ := hAcol
  by_cases hv0 : v 0 = 0
  · let q : ℝ² :=
      p0 0 • (EuclideanSpace.single 0 (1 : ℝ) : ℝ²) +
      P.eval (p0 0) • (EuclideanSpace.single 1 (1 : ℝ) : ℝ²)
    have hFsub : F ⊆ {q} := by
      intro p hp
      rw [Finset.mem_singleton]
      obtain ⟨r, hr⟩ := hp0 p ((Set.Finite.mem_toFinset hAfin).mp hp)
      have hp0_eq : p 0 = p0 0 := by
        have h0 := congrArg (fun u : ℝ² => u 0) hr
        simpa [vadd_eq_add, hv0] using h0
      have hp1_eq : p 1 = P.eval (p0 0) := by
        rw [hFmem p hp, hp0_eq]
      ext i
      fin_cases i
      · simpa [q] using hp0_eq
      · simpa [q] using hp1_eq
    have hle : F.card ≤ 1 := (Finset.card_le_card hFsub).trans (by simp)
    omega
  · let m : ℝ := v 1 / v 0
    let b : ℝ := p0 1 - m * p0 0
    let L : Polynomial ℝ := Polynomial.C m * Polynomial.X + Polynomial.C b
    let Q : Polynomial ℝ := P - L
    have hLdeg : L.natDegree ≤ 1 := by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · exact (Polynomial.natDegree_mul_le).trans (by simp)
      · simp
    have hLlt : L.natDegree < P.natDegree := by omega
    have hQdeg : Q.natDegree = P.natDegree :=
      Polynomial.natDegree_sub_eq_left_of_natDegree_lt hLlt
    have hQne : Q ≠ 0 := by
      intro hQ0
      rw [hQ0, Polynomial.natDegree_zero] at hQdeg
      omega
    have hFline : ∀ p ∈ F, p 1 = m * p 0 + b := by
      intro p hp
      obtain ⟨r, hr⟩ := hp0 p ((Set.Finite.mem_toFinset hAfin).mp hp)
      have h0 : p 0 = r * v 0 + p0 0 := by
        have := congrArg (fun u : ℝ² => u 0) hr
        simpa [vadd_eq_add] using this
      have h1 : p 1 = r * v 1 + p0 1 := by
        have := congrArg (fun u : ℝ² => u 1) hr
        simpa [vadd_eq_add] using this
      have hmul : m * (r * v 0) = r * v 1 := by
        dsimp [m]
        field_simp [hv0]
      rw [h0, h1]
      dsimp [b]
      linarith
    have hinj : Set.InjOn (fun p : ℝ² => p 0) (F : Set ℝ²) := by
      intro p hp q hq h0
      dsimp only at h0
      have h1 : p 1 = q 1 := by rw [hFmem p hp, hFmem q hq, h0]
      ext i
      fin_cases i
      · exact h0
      · exact h1
    let Xset : Finset ℝ := F.image (fun p => p 0)
    have hXcard : Xset.card = 4 := by
      rw [Finset.card_image_of_injOn hinj, hFcard]
    have hsub : Xset.val ⊆ Q.roots := by
      intro x hx
      obtain ⟨p, hpF, rfl⟩ := Finset.mem_image.mp hx
      refine (Polynomial.mem_roots hQne).mpr ?_
      rw [Polynomial.IsRoot]
      have heval : Q.eval (p 0) = P.eval (p 0) - (m * p 0 + b) := by
        simp [Q, L]
      rw [heval, ← hFmem p hpF, hFline p hpF, sub_self]
    have hle := Polynomial.card_le_degree_of_subset_roots hsub
    omega

/-- Evaluating a univariate polynomial lifted to `X 0` in `MvPolynomial (Fin 2) ℝ`. -/
lemma eval_polynomial_eval₂_C_X0 (R : Polynomial ℝ) (v : Fin 2 → ℝ) :
    eval v (R.eval₂ C (X (0 : Fin 2))) = R.eval (v 0) := by
  induction R using Polynomial.induction_on' with
  | add p q hp hq =>
    simp [Polynomial.eval₂_add, hp, hq]
  | monomial n a =>
    simp [Polynomial.eval₂_monomial, Polynomial.eval_monomial]

/-- Lifting a univariate polynomial to `X 0` does not increase degree. -/
lemma totalDegree_polynomial_eval₂_C_X0_le (R : Polynomial ℝ) :
    (R.eval₂ C (X (0 : Fin 2))).totalDegree ≤ R.natDegree := by
  rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  refine (totalDegree_finsetSum R.support _).trans ?_
  refine Finset.sup_le ?_
  intro n hn
  calc
    (C (R.coeff n) * (X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ n).totalDegree
        ≤ (C (R.coeff n)).totalDegree +
          ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ n).totalDegree :=
      totalDegree_mul _ _
    _ ≤ n := by
      rw [totalDegree_C, zero_add]
      exact (totalDegree_pow _ n).trans (by simp)
    _ ≤ R.natDegree := Polynomial.le_natDegree_of_mem_supp n hn

/-- Lifting a univariate polynomial graph `y = P(x)` of degree at most `d` (`1 ≤ d`) to a
nonzero bivariate polynomial `F(x, y) = y - P(x)` of total degree at most `d`. -/
theorem poly_graph_to_mvPoly (P : Polynomial ℝ) (d : ℕ) (hd : 1 ≤ d)
    (hPdeg : P.natDegree ≤ d) :
    ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
      ∀ p : ℝ², eval (fun i => p i) F = p 1 - P.eval (p 0) := by
  let F : MvPolynomial (Fin 2) ℝ := X (1 : Fin 2) - P.eval₂ C (X (0 : Fin 2))
  have heval : ∀ p : ℝ², eval (fun i => p i) F = p 1 - P.eval (p 0) := by
    intro p
    simp [F, eval_polynomial_eval₂_C_X0]
  have hFne : F ≠ 0 := by
    intro hF0
    have h0 : (0 : ℝ) - P.eval 0 = 0 := by
      have hp0 := heval (0 : ℝ²)
      rw [hF0, map_zero] at hp0
      simpa using hp0.symm
    have h1 : (1 : ℝ) - P.eval 0 = 0 := by
      have hp1 := heval (EuclideanSpace.single 1 (1 : ℝ) : ℝ²)
      rw [hF0, map_zero] at hp1
      simpa using hp1.symm
    linarith
  have hdeg : F.totalDegree ≤ d := by
    refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · simpa using hd
    · exact (totalDegree_polynomial_eval₂_C_X0_le P).trans hPdeg
  exact ⟨F, hFne, hdeg, heval⟩

/-- Lifting an elliptic or hyperelliptic curve `y^2 = P(x)` of degree at most `d`
(`2 ≤ d`) to a nonzero bivariate polynomial `F(x, y) = y^2 - P(x)` of total degree at
most `d`. -/
theorem hyperelliptic_to_mvPoly (P : Polynomial ℝ) (d : ℕ) (hd : 2 ≤ d)
    (hPdeg : P.natDegree ≤ d) :
    ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
      ∀ p : ℝ², eval (fun i => p i) F = (p 1) ^ 2 - P.eval (p 0) := by
  let F : MvPolynomial (Fin 2) ℝ := (X (1 : Fin 2)) ^ 2 - P.eval₂ C (X (0 : Fin 2))
  have heval : ∀ p : ℝ², eval (fun i => p i) F = (p 1) ^ 2 - P.eval (p 0) := by
    intro p
    simp [F, eval_polynomial_eval₂_C_X0]
  have hFne : F ≠ 0 := by
    intro hF0
    have h0 : (0 : ℝ) ^ 2 - P.eval 0 = 0 := by
      have hp0 := heval (0 : ℝ²)
      rw [hF0, map_zero] at hp0
      simpa using hp0.symm
    have h1 : (1 : ℝ) ^ 2 - P.eval 0 = 0 := by
      have hp1 := heval (EuclideanSpace.single 1 (1 : ℝ) : ℝ²)
      rw [hF0, map_zero] at hp1
      simpa using hp1.symm
    linarith
  have hdeg : F.totalDegree ≤ d := by
    refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · exact (totalDegree_pow _ 2).trans (by simpa using hd)
    · exact (totalDegree_polynomial_eval₂_C_X0_le P).trans hPdeg
  exact ⟨F, hFne, hdeg, heval⟩

/-- Lifting any finite union of at most `k` nonzero algebraic curves of total degree at
most `d` to their nonzero product polynomial of total degree at most `k * d`. -/
theorem finite_union_curves_to_mvPoly (fs : Finset (MvPolynomial (Fin 2) ℝ)) (k d : ℕ)
    (hk : fs.card ≤ k) (hfs : ∀ f ∈ fs, f ≠ 0 ∧ f.totalDegree ≤ d) :
    ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ k * d ∧
      ∀ p : ℝ², (∃ f ∈ fs, eval (fun i => p i) f = 0) → eval (fun i => p i) F = 0 := by
  let F : MvPolynomial (Fin 2) ℝ := ∏ f ∈ fs, f
  have hFne : F ≠ 0 := Finset.prod_ne_zero_iff.mpr fun f hf => (hfs f hf).1
  have hdeg : F.totalDegree ≤ k * d := by
    calc
      (∏ f ∈ fs, f).totalDegree ≤ ∑ f ∈ fs, f.totalDegree := totalDegree_finsetProd fs id
      _ ≤ ∑ _f ∈ fs, d := Finset.sum_le_sum fun f hf => (hfs f hf).2
      _ = fs.card * d := by simp
      _ ≤ k * d := Nat.mul_le_mul_right d hk
  refine ⟨F, hFne, hdeg, ?_⟩
  rintro p ⟨f, hf, hfp⟩
  rw [map_prod]
  exact Finset.prod_eq_zero hf hfp

/-- Substituting polynomials of total degree at most `1` does not increase total degree. -/
lemma totalDegree_aeval_le_of_le_one (F : MvPolynomial (Fin 2) ℝ)
    (u : Fin 2 → MvPolynomial (Fin 2) ℝ) (hu : ∀ i, (u i).totalDegree ≤ 1) :
    (MvPolynomial.aeval u F).totalDegree ≤ F.totalDegree := by
  have has : MvPolynomial.aeval u F =
      ∑ v ∈ F.support, MvPolynomial.aeval u (monomial v (coeff v F)) := by
    simpa only [map_sum] using congrArg (MvPolynomial.aeval u) F.as_sum
  rw [has]
  refine (totalDegree_finsetSum F.support _).trans ?_
  refine Finset.sup_le ?_
  intro v hv
  rw [aeval_monomial]
  have halg : algebraMap ℝ (MvPolynomial (Fin 2) ℝ) (coeff v F) = C (coeff v F) := rfl
  rw [halg]
  calc
    (C (coeff v F) * v.prod (fun i k => (u i) ^ k)).totalDegree
        ≤ (C (coeff v F)).totalDegree + (v.prod (fun i k => (u i) ^ k)).totalDegree :=
      totalDegree_mul _ _
    _ = (∏ i ∈ v.support, (u i) ^ (v i)).totalDegree := by
      rw [totalDegree_C, zero_add, Finsupp.prod]
    _ ≤ ∑ i ∈ v.support, ((u i) ^ (v i)).totalDegree :=
      totalDegree_finsetProd v.support _
    _ ≤ ∑ i ∈ v.support, v i * (u i).totalDegree :=
      Finset.sum_le_sum fun i _ => totalDegree_pow (u i) (v i)
    _ ≤ ∑ i ∈ v.support, v i :=
      Finset.sum_le_sum fun i _ => by
        simpa using Nat.mul_le_mul_left (v i) (hu i)
    _ ≤ F.totalDegree := le_totalDegree hv

/-- Each coordinate form of a horizontal shear has total degree at most `1`. -/
lemma totalDegree_shear_subst_le_one (r : ℝ) (i : Fin 2) :
    (if i = 0 then X (0 : Fin 2) + C r * X (1 : Fin 2) else X (1 : Fin 2)).totalDegree ≤ 1 := by
  fin_cases i
  · refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
    calc
      (C r * X (1 : Fin 2)).totalDegree
          ≤ (C r).totalDegree + (X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ).totalDegree :=
        totalDegree_mul _ _
      _ ≤ 1 := by simp
  · simp

/-- Evaluating the horizontal-shear substitution of `F` at `p` equals evaluating `F` at
the horizontally sheared point `(p 0 + r * p 1, p 1)`. -/
lemma eval_aeval_shear (r : ℝ) (F : MvPolynomial (Fin 2) ℝ) (p : ℝ²) :
    eval (fun j => p j) (MvPolynomial.aeval
      (fun i : Fin 2 =>
        if i = 0 then X (0 : Fin 2) + C r * X (1 : Fin 2) else X (1 : Fin 2)) F) =
      eval (fun i =>
        ((p 0 + r * p 1) • (EuclideanSpace.single 0 (1 : ℝ) : ℝ²) +
          p 1 • (EuclideanSpace.single 1 (1 : ℝ) : ℝ²)) i) F := by
  induction F using MvPolynomial.induction_on with
  | C a =>
    simp
  | add f g hf hg =>
    rw [map_add, map_add, map_add, hf, hg]
  | mul_X f i hf =>
    rw [map_mul, map_mul, map_mul, hf, aeval_X, eval_X]
    congr 1
    fin_cases i <;> simp

/-- Pulling back any nonzero bivariate polynomial along the horizontal shear
`p ↦ (p 0 + μ * p 1, p 1)` yields a nonzero polynomial of the exact same total degree
whose evaluation at `p` equals the evaluation of `F` at the sheared point. -/
theorem shear_pullback_poly (μ : ℝ) (F : MvPolynomial (Fin 2) ℝ) (hF : F ≠ 0) :
    ∃ G : MvPolynomial (Fin 2) ℝ, G ≠ 0 ∧ G.totalDegree = F.totalDegree ∧
      ∀ p : ℝ², eval (fun i => p i) G =
        eval (fun i =>
          ((p 0 + μ * p 1) • (EuclideanSpace.single 0 (1 : ℝ) : ℝ²) +
            p 1 • (EuclideanSpace.single 1 (1 : ℝ) : ℝ²)) i) F := by
  let u : Fin 2 → MvPolynomial (Fin 2) ℝ := fun i =>
    if i = 0 then X (0 : Fin 2) + C μ * X (1 : Fin 2) else X (1 : Fin 2)
  let uInv : Fin 2 → MvPolynomial (Fin 2) ℝ := fun i =>
    if i = 0 then X (0 : Fin 2) + C (-μ) * X (1 : Fin 2) else X (1 : Fin 2)
  let G : MvPolynomial (Fin 2) ℝ := MvPolynomial.aeval u F
  have hcomp_all : ∀ H : MvPolynomial (Fin 2) ℝ,
      MvPolynomial.aeval uInv (MvPolynomial.aeval u H) = H := by
    intro H
    induction H using MvPolynomial.induction_on with
    | C a =>
      simp
    | add f g hf hg =>
      rw [map_add, map_add, hf, hg]
    | mul_X f i hf =>
      rw [map_mul, map_mul, hf, aeval_X]
      congr 1
      fin_cases i
      · simp [u, uInv]
      · simp [u, uInv]
  have hcomp : MvPolynomial.aeval uInv G = F := hcomp_all F
  have hGne : G ≠ 0 := by
    intro hG0
    apply hF
    rw [← hcomp, hG0, map_zero]
  have hle1 : G.totalDegree ≤ F.totalDegree :=
    totalDegree_aeval_le_of_le_one F u (totalDegree_shear_subst_le_one μ)
  have hle2 : F.totalDegree ≤ G.totalDegree := by
    rw [← hcomp]
    exact totalDegree_aeval_le_of_le_one G uInv (totalDegree_shear_subst_le_one (-μ))
  refine ⟨G, hGne, le_antisymm hle1 hle2, ?_⟩
  intro p
  exact eval_aeval_shear μ F p

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1.H1 := by
  intro h1 h2 τ hτ
  obtain ⟨d, k, hd2, hk1, c, hc, N, hcap⟩ := h2 τ hτ
  refine ⟨k * d, c, hc, N, ?_⟩
  intro S T hN hTS hS hT hstars
  obtain ⟨μ, hxinj, hS'nc, hT'card, hT'stars⟩ := h1 τ hτ S T hTS hS hT hstars
  let sh : ℝ² → ℝ² := fun p =>
    (p 0 + μ * p 1) • (EuclideanSpace.single 0 (1 : ℝ) : ℝ²) +
    p 1 • (EuclideanSpace.single 1 (1 : ℝ) : ℝ²)
  have hsh_inj : Function.Injective sh := by
    intro p q hpq
    have h1eq : p 1 = q 1 := by
      have := congrArg (fun v : ℝ² => v 1) hpq
      simpa [sh] using this
    have h0eq : p 0 + μ * p 1 = q 0 + μ * q 1 := by
      have := congrArg (fun v : ℝ² => v 0) hpq
      simpa [sh] using this
    have h0 : p 0 = q 0 := by
      rw [h1eq] at h0eq
      linarith
    ext i
    fin_cases i
    · exact h0
    · exact h1eq
  let S' : Finset ℝ² := S.image sh
  let T' : Finset ℝ² := T.image sh
  have hS'card : S'.card = S.card := Finset.card_image_of_injective S hsh_inj
  have hN' : N ≤ S'.card := hS'card.symm ▸ hN
  have hT'S' : T' ⊆ S' := Finset.image_subset_image hTS
  have hdisj := hcap S' T' hN' hT'S' hxinj hS'nc hT'card hT'stars
  have hd_le : d ≤ k * d := by
    simpa using Nat.mul_le_mul_right d hk1
  have hcurve : ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ k * d ∧
      c * S'.card ≤ (T'.filter (fun p => eval (fun i => p i) F = 0)).card := by
    rcases hdisj with ⟨P, hPdeg, hpoly⟩ | ⟨P, hPdeg, hhyp⟩ | ⟨fs, _, hfs_card, hfs_prop, hunion⟩
    · obtain ⟨F, hFne, hFdeg, hFeval⟩ := poly_graph_to_mvPoly P d (by omega) hPdeg
      refine ⟨F, hFne, hFdeg.trans hd_le, hpoly.trans ?_⟩
      exact_mod_cast Finset.card_le_card (by
        intro p hp
        obtain ⟨hpT', hpeq⟩ := Finset.mem_filter.mp hp
        refine Finset.mem_filter.mpr ⟨hpT', ?_⟩
        rw [hFeval p, hpeq, sub_self])
    · obtain ⟨F, hFne, hFdeg, hFeval⟩ := hyperelliptic_to_mvPoly P d hd2 hPdeg
      refine ⟨F, hFne, hFdeg.trans hd_le, hhyp.trans ?_⟩
      exact_mod_cast Finset.card_le_card (by
        intro p hp
        obtain ⟨hpT', hpeq⟩ := Finset.mem_filter.mp hp
        refine Finset.mem_filter.mpr ⟨hpT', ?_⟩
        rw [hFeval p, hpeq, sub_self])
    · obtain ⟨F, hFne, hFdeg, hFzero⟩ := finite_union_curves_to_mvPoly fs k d hfs_card hfs_prop
      refine ⟨F, hFne, hFdeg, hunion.trans ?_⟩
      exact_mod_cast Finset.card_le_card (by
        intro p hp
        obtain ⟨hpT', hex⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_filter.mpr ⟨hpT', hFzero p hex⟩)
  obtain ⟨F, hFne, hFdeg, hFmany⟩ := hcurve
  obtain ⟨G, hGne, hGdeg, hGeval⟩ := shear_pullback_poly μ F hFne
  refine ⟨G, hGne, hGdeg.symm ▸ hFdeg, ?_⟩
  have hfilt : T'.filter (fun q => eval (fun i => q i) F = 0) =
      (T.filter (fun p => eval (fun i => p i) G = 0)).image sh := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_image, T']
    constructor
    · rintro ⟨⟨p, hpT, rfl⟩, hzero⟩
      refine ⟨p, ⟨hpT, ?_⟩, rfl⟩
      rw [hGeval p]
      exact hzero
    · rintro ⟨p, ⟨hpT, hzero⟩, rfl⟩
      refine ⟨⟨p, hpT, rfl⟩, ?_⟩
      rw [← hGeval p]
      exact hzero
  have hcard_eq : (T'.filter (fun q => eval (fun i => q i) F = 0)).card =
      (T.filter (fun p => eval (fun i => p i) G = 0)).card := by
    rw [hfilt, Finset.card_image_of_injective _ hsh_inj]
  rw [hS'card, hcard_eq] at hFmany
  exact hFmany

end OMA.R_Erdos101_erdos_101_R1_H1_R5
