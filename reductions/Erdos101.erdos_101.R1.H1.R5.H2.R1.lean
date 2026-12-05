import OMAReductions.R_Erdos101_erdos_101_R1_H1_R5

/-!
# Function-graph slope-intercept reduction and quadratic-in-y curve lift

In general `x`-position (`∀ p q ∈ S', p 0 = q 0 → p = q`), the planar point set
`S'` is the graph `{(x, f x) | x ∈ X}` of a univariate real function `f : ℝ → ℝ`,
and every four-point line of `S'` is non-vertical with a unique slope-intercept
equation `y = m * x + b`.

Unconditionally, we prove:
1. `poly_eq_zero_of_forall_eval_zero`: any univariate polynomial `R : Polynomial ℝ`
   vanishing at every real number is zero.
2. `quadratic_y_curve_to_mvPoly`: any nontrivial quadratic-in-`y` algebraic equation
   `Q(x) * y^2 + R(x) * y + P(x) = 0` (`Q ≠ 0 ∨ R ≠ 0 ∨ P ≠ 0`, `deg Q + 2 ≤ d`,
   `deg R + 1 ≤ d`, `deg P ≤ d`) lifts via a three-point Vandermonde argument
   (`y ∈ {0, 1, -1}`) to a nonzero bivariate polynomial `F : MvPolynomial (Fin 2) ℝ`
   of total degree at most `d`.

The reduction splits `OMA.R_Erdos101_erdos_101_R1_H1_R5.H2` into:
- `H1`: Extracting the univariate function `f : ℝ → ℝ` and linear four-point
  affine-secant stars on `X = S'.image (· 0)` and `X_T = T'.image (· 0)`.
- `H2`: Capturing a positive-density subset of `X_T` by a bounded-degree
  quadratic-in-`y` algebraic relation `Q(x) * (f x)^2 + R(x) * (f x) + P(x) = 0`.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H1_R5_H2_R1

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- Univariate function-graph and slope-intercept secant extraction: any
vertical-free five-free set `S'` with a dense subset `T'` of linear four-point-line
degree is represented as the graph of a function `f : ℝ → ℝ` on `X = S'.image (· 0)`
that is affine-five-free (`≤ 4` intersections with every line `y = m * x + b`)
and has at least `τ * |X|` four-point affine secants `(m, b)` through every
`x ∈ T'.image (· 0)`. -/
def H1 : Prop :=
  ∀ τ : ℝ, 0 < τ → ∀ S' T' : Finset ℝ², T' ⊆ S' →
    (∀ p ∈ S', ∀ q ∈ S', p 0 = q 0 → p = q) →
    NonCollinearFor 5 (S' : Set ℝ²) →
    τ * (S'.card : ℝ) ≤ (T'.card : ℝ) →
    (∀ p ∈ T', ∃ A : Finset (AffineSubspace ℝ ℝ²), τ * (S'.card : ℝ) ≤ (A.card : ℝ) ∧
      ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S' : Set ℝ²)) →
    let X : Finset ℝ := S'.image (fun p => p 0)
    let XT : Finset ℝ := T'.image (fun p => p 0)
    ∃ f : ℝ → ℝ,
      (∀ p ∈ S', p 1 = f (p 0)) ∧
      (∀ m b : ℝ, (X.filter (fun x => f x = m * x + b)).card ≤ 4) ∧
      (∀ x ∈ XT, ∃ M : Finset (ℝ × ℝ), τ * (X.card : ℝ) ≤ (M.card : ℝ) ∧
        ∀ mb ∈ M, f x = mb.1 * x + mb.2 ∧
          4 ≤ (X.filter (fun u => f u = mb.1 * u + mb.2)).card)

/-- Bounded-degree quadratic-in-`y` algebraic relation capture on dense four-secant
function graphs: given a sufficiently large finite `X ⊆ ℝ`, dense `XT ⊆ X`, and
an affine-five-free function `f : ℝ → ℝ` with linearly many four-point affine
secants through every `x ∈ XT`, a positive fraction of `XT` satisfies a nontrivial
bounded-degree quadratic-in-`y` equation `Q(x) * (f x)^2 + R(x) * (f x) + P(x) = 0`. -/
def H2 : Prop :=
  ∀ τ : ℝ, 0 < τ → ∃ d : ℕ, 2 ≤ d ∧ ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ X XT : Finset ℝ, ∀ f : ℝ → ℝ, N ≤ X.card → XT ⊆ X →
      τ * (X.card : ℝ) ≤ (XT.card : ℝ) →
      (∀ m b : ℝ, (X.filter (fun x => f x = m * x + b)).card ≤ 4) →
      (∀ x ∈ XT, ∃ M : Finset (ℝ × ℝ), τ * (X.card : ℝ) ≤ (M.card : ℝ) ∧
        ∀ mb ∈ M, f x = mb.1 * x + mb.2 ∧
          4 ≤ (X.filter (fun u => f u = mb.1 * u + mb.2)).card) →
      ∃ Q R P : Polynomial ℝ, (Q ≠ 0 ∨ R ≠ 0 ∨ P ≠ 0) ∧
        Q.natDegree + 2 ≤ d ∧ R.natDegree + 1 ≤ d ∧ P.natDegree ≤ d ∧
        c * (X.card : ℝ) ≤
          (XT.filter (fun x => Q.eval x * (f x) ^ 2 + R.eval x * f x + P.eval x = 0)).card

/-- Evaluating a univariate polynomial lifted to `X 0` in `MvPolynomial (Fin 2) ℝ`. -/
lemma eval_poly_X0 (R : Polynomial ℝ) (v : Fin 2 → ℝ) :
    eval v (R.eval₂ C (X (0 : Fin 2))) = R.eval (v 0) := by
  induction R using Polynomial.induction_on' with
  | add p q hp hq => simp [Polynomial.eval₂_add, hp, hq]
  | monomial n a => simp [Polynomial.eval₂_monomial, Polynomial.eval_monomial]

/-- Lifting a univariate polynomial to `X 0` does not increase degree. -/
lemma totalDegree_poly_X0_le (R : Polynomial ℝ) :
    (R.eval₂ C (X (0 : Fin 2))).totalDegree ≤ R.natDegree := by
  rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  refine (totalDegree_finsetSum R.support _).trans (Finset.sup_le ?_)
  intro n hn
  calc
    (C (R.coeff n) * (X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ n).totalDegree
        ≤ (C (R.coeff n)).totalDegree +
          ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ n).totalDegree := totalDegree_mul _ _
    _ ≤ n := by
      rw [totalDegree_C, zero_add]
      exact (totalDegree_pow _ n).trans (by simp)
    _ ≤ R.natDegree := Polynomial.le_natDegree_of_mem_supp n hn

/-- Any univariate real polynomial vanishing at all real numbers is zero. -/
theorem poly_eq_zero_of_forall_eval_zero (R : Polynomial ℝ) (hR : ∀ x : ℝ, R.eval x = 0) :
    R = 0 := by
  by_contra hne
  let U : Finset ℝ := (Finset.range (R.natDegree + 1)).image (Nat.cast : ℕ → ℝ)
  have hUcard : U.card = R.natDegree + 1 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have hsub : U.val ⊆ R.roots := by
    intro x _
    exact (Polynomial.mem_roots hne).mpr (hR x)
  have hle := Polynomial.card_le_degree_of_subset_roots hsub
  omega

/-- Lifting any nontrivial quadratic-in-`y` algebraic equation
`Q(x) * y^2 + R(x) * y + P(x) = 0` (`Q ≠ 0 ∨ R ≠ 0 ∨ P ≠ 0`) to a nonzero
bivariate polynomial `F : MvPolynomial (Fin 2) ℝ` of total degree at most `d`. -/
theorem quadratic_y_curve_to_mvPoly (Q R P : Polynomial ℝ) (d : ℕ)
    (hne : Q ≠ 0 ∨ R ≠ 0 ∨ P ≠ 0)
    (hQdeg : Q.natDegree + 2 ≤ d) (hRdeg : R.natDegree + 1 ≤ d) (hPdeg : P.natDegree ≤ d) :
    ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
      ∀ p : ℝ², eval (fun i => p i) F =
        Q.eval (p 0) * (p 1) ^ 2 + R.eval (p 0) * p 1 + P.eval (p 0) := by
  let F : MvPolynomial (Fin 2) ℝ :=
    (Q.eval₂ C (X (0 : Fin 2))) * (X (1 : Fin 2)) ^ 2 +
    (R.eval₂ C (X (0 : Fin 2))) * X (1 : Fin 2) +
    (P.eval₂ C (X (0 : Fin 2)))
  have heval : ∀ p : ℝ², eval (fun i => p i) F =
      Q.eval (p 0) * (p 1) ^ 2 + R.eval (p 0) * p 1 + P.eval (p 0) := by
    intro p
    simp [F, eval_poly_X0]
  have hFne : F ≠ 0 := by
    intro hF0
    have hval : ∀ x y : ℝ, Q.eval x * y ^ 2 + R.eval x * y + P.eval x = 0 := by
      intro x y
      let p : ℝ² :=
        x • (EuclideanSpace.single 0 (1 : ℝ) : ℝ²) +
        y • (EuclideanSpace.single 1 (1 : ℝ) : ℝ²)
      have hp := heval p
      rw [hF0, map_zero] at hp
      have hp0 : p 0 = x := by simp [p]
      have hp1 : p 1 = y := by simp [p]
      rw [hp0, hp1] at hp
      exact hp.symm
    have hP0 : P = 0 := poly_eq_zero_of_forall_eval_zero P fun x => by
      have h0 := hval x 0; linarith
    have hQ0 : Q = 0 := poly_eq_zero_of_forall_eval_zero Q fun x => by
      have h0 := hval x 0
      have h1 := hval x 1
      have hm1 := hval x (-1)
      linarith
    have hR0 : R = 0 := poly_eq_zero_of_forall_eval_zero R fun x => by
      have h1 := hval x 1
      have hm1 := hval x (-1)
      linarith
    rcases hne with h | h | h
    · exact h hQ0
    · exact h hR0
    · exact h hP0
  have hFdeg : F.totalDegree ≤ d := by
    refine (totalDegree_add _ _).trans (max_le ?_ ((totalDegree_poly_X0_le P).trans hPdeg))
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · calc
        ((Q.eval₂ C (X (0 : Fin 2))) * (X (1 : Fin 2)) ^ 2).totalDegree
            ≤ (Q.eval₂ C (X (0 : Fin 2))).totalDegree +
              ((X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 2).totalDegree := totalDegree_mul _ _
        _ ≤ Q.natDegree + 2 := by
          have h1 := totalDegree_poly_X0_le Q
          have h2 : ((X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 2).totalDegree ≤ 2 :=
            (totalDegree_pow _ 2).trans (by simp)
          omega
        _ ≤ d := hQdeg
    · calc
        ((R.eval₂ C (X (0 : Fin 2))) * X (1 : Fin 2)).totalDegree
            ≤ (R.eval₂ C (X (0 : Fin 2))).totalDegree +
              (X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ).totalDegree := totalDegree_mul _ _
        _ ≤ R.natDegree + 1 := by
          have h1 := totalDegree_poly_X0_le R
          have h2 : (X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := by simp
          omega
        _ ≤ d := hRdeg
  exact ⟨F, hFne, hFdeg, heval⟩

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R5.H2 := by
  intro h1 h2 τ hτ
  obtain ⟨d, hd2, c, hc, N, hcap⟩ := h2 τ hτ
  refine ⟨d, 1, hd2, le_rfl, c, hc, N, ?_⟩
  intro S' T' hN hTS' hvfree hS'nc hT'card hT'stars
  obtain ⟨f, hfgraph, hfive, hsec⟩ := h1 τ hτ S' T' hTS' hvfree hS'nc hT'card hT'stars
  let X : Finset ℝ := S'.image (fun p => p 0)
  let XT : Finset ℝ := T'.image (fun p => p 0)
  have hinjS : Set.InjOn (fun p : ℝ² => p 0) (S' : Set ℝ²) := fun p hp q hq heq =>
    hvfree p hp q hq heq
  have hinjT : Set.InjOn (fun p : ℝ² => p 0) (T' : Set ℝ²) :=
    hinjS.mono (Finset.coe_subset.mpr hTS')
  have hXcard : X.card = S'.card := Finset.card_image_of_injOn hinjS
  have hXTcard : XT.card = T'.card := Finset.card_image_of_injOn hinjT
  have hXTX : XT ⊆ X := Finset.image_subset_image hTS'
  obtain ⟨Q, R, P, hQRP, hQdeg, hRdeg, hPdeg, hmany⟩ :=
    hcap X XT f (hXcard.symm ▸ hN) hXTX (by rw [hXcard, hXTcard]; exact hT'card) hfive hsec
  obtain ⟨F, hFne, hFdeg, hFeval⟩ := quadratic_y_curve_to_mvPoly Q R P d hQRP hQdeg hRdeg hPdeg
  refine Or.inr (Or.inr ⟨{F}, Finset.singleton_nonempty F, by simp, ?_, ?_⟩)
  · intro g hg
    rw [Finset.mem_singleton.mp hg]
    exact ⟨hFne, hFdeg⟩
  · have hsub : (T'.filter (fun p => ∃ g ∈ ({F} : Finset (MvPolynomial (Fin 2) ℝ)),
        eval (fun i => p i) g = 0)).image (fun p => p 0) =
        XT.filter (fun x => Q.eval x * (f x) ^ 2 + R.eval x * f x + P.eval x = 0) := by
      ext x
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_singleton, exists_eq_left, XT]
      constructor
      · rintro ⟨p, ⟨hpT, hpF⟩, rfl⟩
        refine ⟨⟨p, hpT, rfl⟩, ?_⟩
        rw [hFeval p, hfgraph p (hTS' hpT)] at hpF
        exact hpF
      · rintro ⟨⟨p, hpT, rfl⟩, hx0⟩
        refine ⟨p, ⟨hpT, ?_⟩, rfl⟩
        rw [hFeval p, hfgraph p (hTS' hpT)]
        exact hx0
    have hcard_eq : (XT.filter (fun x =>
        Q.eval x * (f x) ^ 2 + R.eval x * f x + P.eval x = 0)).card =
        (T'.filter (fun p => ∃ g ∈ ({F} : Finset (MvPolynomial (Fin 2) ℝ)),
          eval (fun i => p i) g = 0)).card := by
      rw [← hsub]
      exact Finset.card_image_of_injOn (hinjT.mono (Finset.coe_subset.mpr (Finset.filter_subset _ T')))
    rw [hXcard] at hmany
    rw [← hcard_eq]
    exact hmany

end OMA.R_Erdos101_erdos_101_R1_H1_R5_H2_R1
