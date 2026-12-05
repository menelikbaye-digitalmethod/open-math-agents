import OMAReductions.R_Erdos101_erdos_101_R1

/-!
# Affine normal-form coordinate frame and rational-graph lift for four-point lines

Instead of iterative curve peeling, rainbow four-partite regularization, or working
in an unnormalized focal-triangle three-web, we pass via an invertible affine
equivalence to the canonical reference frame `((0, 0), (1, 0), (0, 1))` and
establish the algebraic-geometric invariance needed to lift and pull back curves.

Unconditionally, we prove:
1. Any invertible affine equivalence `e : ℝ² ≃ᵃ[ℝ] ℝ²` preserves `NonCollinearFor k`
   and maps `linesWithPointsFor k S` into `linesWithPointsFor k (e '' S)`.
2. The three side lines of the standard triangle `((0, 0), (1, 0), (0, 1))` are cut
   out precisely by `p 1 = 0`, `p 0 = 0`, and `p 0 + p 1 = 1`.
3. Pulling back any nonzero bivariate polynomial `F : MvPolynomial (Fin 2) ℝ` along
   an invertible affine equivalence `e : ℝ² ≃ᵃ[ℝ] ℝ²` yields a nonzero polynomial
   `G` of the exact same total degree (`G.totalDegree = F.totalDegree`) satisfying
   `eval p G = eval (e p) F` everywhere.
4. Any bounded-degree rational-function graph `Q(x) * y = P(x)` with `Q ≠ 0`,
   `P.natDegree ≤ d`, and `Q.natDegree + 1 ≤ d` lifts to a nonzero bivariate
   polynomial of total degree at most `d` vanishing on every point of the graph.

The reduction splits `OMA.R_Erdos101_erdos_101_R1.H1` into two independent parts:
`H1` performs standard-frame affine normalization onto `((0, 0), (1, 0), (0, 1))`,
and `H2` asks for capture of a positive-density subset of the normalized web by
either a bounded-degree rational graph or a bounded-degree algebraic curve.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H1_R4

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- Standard-frame affine normalization: from a positive-density subset `T ⊆ S` of
high four-point-line degree, pass via an invertible affine equivalence `e : ℝ² ≃ᵃ[ℝ] ℝ²`
to a normalized configuration `S.image e` containing the canonical frame
`((0, 0), (1, 0), (0, 1))`, together with a positive-density subset `W ⊆ T.image e`
strictly off all three coordinate triangle sides, joined to all three frame vertices
by four-point lines of `S.image e`, and retaining linear four-point-line degree. -/
def H1 : Prop :=
  ∀ τ : ℝ, 0 < τ → ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ S T : Finset ℝ², N ≤ S.card → T ⊆ S → NonCollinearFor 5 (S : Set ℝ²) →
      τ * S.card ≤ T.card →
      (∀ p ∈ T, ∃ A : Finset (AffineSubspace ℝ ℝ²), τ * S.card ≤ A.card ∧
        ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      ∃ e : ℝ² ≃ᵃ[ℝ] ℝ²,
        (0 : ℝ²) ∈ S.image e ∧
        (EuclideanSpace.single 0 (1 : ℝ) : ℝ²) ∈ S.image e ∧
        (EuclideanSpace.single 1 (1 : ℝ) : ℝ²) ∈ S.image e ∧
        NonCollinearFor 5 ((S.image e : Finset ℝ²) : Set ℝ²) ∧
        ∃ W : Finset ℝ², W ⊆ T.image e ∧ η * (S.card : ℝ) ≤ W.card ∧
          ∀ p ∈ W, p 0 ≠ 0 ∧ p 1 ≠ 0 ∧ p 0 + p 1 ≠ 1 ∧
            line[ℝ, (0 : ℝ²), p] ∈ linesWithPointsFor 4 ((S.image e : Finset ℝ²) : Set ℝ²) ∧
            line[ℝ, (EuclideanSpace.single 0 (1 : ℝ) : ℝ²), p] ∈
              linesWithPointsFor 4 ((S.image e : Finset ℝ²) : Set ℝ²) ∧
            line[ℝ, (EuclideanSpace.single 1 (1 : ℝ) : ℝ²), p] ∈
              linesWithPointsFor 4 ((S.image e : Finset ℝ²) : Set ℝ²) ∧
            ∃ A : Finset (AffineSubspace ℝ ℝ²), η * (S.card : ℝ) ≤ A.card ∧
              ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 ((S.image e : Finset ℝ²) : Set ℝ²)

/-- Standard-frame rational-graph or bounded-degree algebraic capture: given a
normalized configuration `S'` containing `((0, 0), (1, 0), (0, 1))` and a
positive-density subset `W ⊆ S'` of linear four-point-line degree lying off the
three standard triangle sides and joined to all three frame vertices by four-point
lines of `S'`, linearly many points of `W` lie either on a bounded-degree rational
graph `Q(x) * y = P(x)` or on the zero locus of a nonzero bounded-degree bivariate
polynomial. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ S' W : Finset ℝ², N ≤ S'.card → W ⊆ S' → NonCollinearFor 5 (S' : Set ℝ²) →
      η * (S'.card : ℝ) ≤ W.card →
      (0 : ℝ²) ∈ S' →
      (EuclideanSpace.single 0 (1 : ℝ) : ℝ²) ∈ S' →
      (EuclideanSpace.single 1 (1 : ℝ) : ℝ²) ∈ S' →
      (∀ p ∈ W, p 0 ≠ 0 ∧ p 1 ≠ 0 ∧ p 0 + p 1 ≠ 1 ∧
        line[ℝ, (0 : ℝ²), p] ∈ linesWithPointsFor 4 (S' : Set ℝ²) ∧
        line[ℝ, (EuclideanSpace.single 0 (1 : ℝ) : ℝ²), p] ∈
          linesWithPointsFor 4 (S' : Set ℝ²) ∧
        line[ℝ, (EuclideanSpace.single 1 (1 : ℝ) : ℝ²), p] ∈
          linesWithPointsFor 4 (S' : Set ℝ²)) →
      (∀ p ∈ W, ∃ A : Finset (AffineSubspace ℝ ℝ²), η * (S'.card : ℝ) ≤ A.card ∧
        ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S' : Set ℝ²)) →
      (∃ P Q : Polynomial ℝ, Q ≠ 0 ∧ P.natDegree ≤ d ∧ Q.natDegree + 1 ≤ d ∧
        c * (S'.card : ℝ) ≤ (W.filter (fun p => Q.eval (p 0) * p 1 = P.eval (p 0))).card) ∨
      (∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
        c * (S'.card : ℝ) ≤ (W.filter (fun p => eval (fun i => p i) F = 0)).card)

/-- Coordinate basis decomposition in `ℝ²`. -/
lemma euclideanSpace_fin2_decomp (p : ℝ²) :
    p = p 0 • (EuclideanSpace.single 0 (1 : ℝ) : ℝ²) +
      p 1 • (EuclideanSpace.single 1 (1 : ℝ) : ℝ²) := by
  ext i
  fin_cases i <;> simp

/-- Explicit affine coordinate formula for an invertible affine equivalence on `ℝ²`. -/
lemma affineEquiv_apply_coord (e : ℝ² ≃ᵃ[ℝ] ℝ²) (p : ℝ²) (i : Fin 2) :
    (e p) i = (e 0) i +
      (e.linear (EuclideanSpace.single 0 (1 : ℝ) : ℝ²)) i * p 0 +
      (e.linear (EuclideanSpace.single 1 (1 : ℝ) : ℝ²)) i * p 1 := by
  have hv : e p = e.linear p + e 0 := by
    have h := e.map_vadd (0 : ℝ²) p
    simpa only [vadd_eq_add, add_zero] using h
  have hlin : e.linear p =
      p 0 • e.linear (EuclideanSpace.single 0 (1 : ℝ) : ℝ²) +
      p 1 • e.linear (EuclideanSpace.single 1 (1 : ℝ) : ℝ²) := by
    conv_lhs => rw [euclideanSpace_fin2_decomp p]
    rw [map_add, map_smul, map_smul]
  rw [hv, hlin]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- The three sides of the canonical reference triangle `((0, 0), (1, 0), (0, 1))`
are characterized by `p 1 = 0`, `p 0 = 0`, and `p 0 + p 1 = 1`. -/
theorem standard_frame_sides_iff (p : ℝ²) :
    (p ∈ line[ℝ, (0 : ℝ²), (EuclideanSpace.single 0 (1 : ℝ) : ℝ²)] ↔ p 1 = 0) ∧
    (p ∈ line[ℝ, (0 : ℝ²), (EuclideanSpace.single 1 (1 : ℝ) : ℝ²)] ↔ p 0 = 0) ∧
    (p ∈ line[ℝ, (EuclideanSpace.single 0 (1 : ℝ) : ℝ²),
      (EuclideanSpace.single 1 (1 : ℝ) : ℝ²)] ↔ p 0 + p 1 = 1) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    constructor
    · rintro ⟨t, rfl⟩
      simp [AffineMap.lineMap_apply_module]
    · intro hp
      refine ⟨p 0, ?_⟩
      ext i
      fin_cases i <;> simp [AffineMap.lineMap_apply_module, hp]
  · rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    constructor
    · rintro ⟨t, rfl⟩
      simp [AffineMap.lineMap_apply_module]
    · intro hp
      refine ⟨p 1, ?_⟩
      ext i
      fin_cases i <;> simp [AffineMap.lineMap_apply_module, hp]
  · rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    constructor
    · rintro ⟨t, rfl⟩
      simp [AffineMap.lineMap_apply_module]
    · intro hp
      refine ⟨p 1, ?_⟩
      ext i
      fin_cases i
      · simp [AffineMap.lineMap_apply_module]
        linarith
      · simp [AffineMap.lineMap_apply_module]

/-- Invertible affine equivalences preserve `NonCollinearFor k`. -/
theorem affineEquiv_preserves_nonCollinearFor (e : ℝ² ≃ᵃ[ℝ] ℝ²) {k : ℕ} {S : Set ℝ²}
    (hS : NonCollinearFor k S) : NonCollinearFor k (e '' S) := by
  intro A hA hAfin hAcard hAcol
  let B : Set ℝ² := e.symm '' A
  have hBsub : B ⊆ S := by
    rintro x ⟨y, hyA, rfl⟩
    obtain ⟨z, hzS, rfl⟩ := hA hyA
    simpa using hzS
  have hBfin : B.Finite := hAfin.image e.symm
  have hBcard : B.ncard = k := by
    rw [Set.ncard_image_of_injective _ e.symm.injective, hAcard]
  have hBcol : Collinear ℝ B := by
    rw [collinear_iff_exists_forall_eq_smul_vadd] at hAcol ⊢
    obtain ⟨p0, v, hp0⟩ := hAcol
    refine ⟨e.symm p0, e.symm.linear v, ?_⟩
    rintro x ⟨y, hyA, rfl⟩
    obtain ⟨r, rfl⟩ := hp0 y hyA
    refine ⟨r, ?_⟩
    rw [e.symm.map_vadd, map_smul]
  exact hS B hBsub hBfin hBcard hBcol

/-- Invertible affine equivalences map `k`-point lines of `S` to `k`-point lines of `e '' S`. -/
theorem affineEquiv_preserves_linesWithPointsFor (e : ℝ² ≃ᵃ[ℝ] ℝ²) {k : ℕ} {S : Set ℝ²}
    {L : AffineSubspace ℝ ℝ²} (hL : L ∈ linesWithPointsFor k S) :
    L.map e.toAffineMap ∈ linesWithPointsFor k (e '' S) := by
  obtain ⟨⟨a, ha, b, hb, hab, rfl⟩, hcard⟩ := hL
  refine ⟨?_, ?_⟩
  · refine ⟨e a, ⟨a, ha, rfl⟩, e b, ⟨b, hb, rfl⟩, fun h => hab (e.injective h), ?_⟩
    rw [AffineSubspace.map_span]
    congr 1
    ext x
    simp [eq_comm]
  · have hinter : ((↑((affineSpan ℝ {a, b}).map e.toAffineMap) : Set ℝ²) ∩ (e '' S)) =
        e '' ((↑(affineSpan ℝ {a, b}) : Set ℝ²) ∩ S) := by
      ext y
      constructor
      · rintro ⟨⟨x, hxL, rfl⟩, ⟨z, hzS, hzeq⟩⟩
        have hxz : x = z := e.injective hzeq.symm
        exact ⟨x, ⟨hxL, hxz ▸ hzS⟩, rfl⟩
      · rintro ⟨x, ⟨hxL, hxS⟩, rfl⟩
        exact ⟨⟨x, hxL, rfl⟩, ⟨x, hxS, rfl⟩⟩
    rw [hinter, Set.ncard_image_of_injective _ e.injective]
    exact hcard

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

/-- Each affine coordinate form of an affine equivalence has total degree at most `1`. -/
lemma totalDegree_affine_coord_le_one (e : ℝ² ≃ᵃ[ℝ] ℝ²) (i : Fin 2) :
    (C ((e 0) i) +
      C ((e.linear (EuclideanSpace.single 0 (1 : ℝ) : ℝ²)) i) * X (0 : Fin 2) +
      C ((e.linear (EuclideanSpace.single 1 (1 : ℝ) : ℝ²)) i) * X (1 : Fin 2)).totalDegree ≤ 1 := by
  refine (totalDegree_add _ _).trans (max_le ?_ ?_)
  · refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · simp
    · calc
        (C ((e.linear (EuclideanSpace.single 0 (1 : ℝ) : ℝ²)) i) * X (0 : Fin 2)).totalDegree
            ≤ (C ((e.linear (EuclideanSpace.single 0 (1 : ℝ) : ℝ²)) i)).totalDegree +
              (X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ).totalDegree := totalDegree_mul _ _
        _ ≤ 1 := by simp
  · calc
      (C ((e.linear (EuclideanSpace.single 1 (1 : ℝ) : ℝ²)) i) * X (1 : Fin 2)).totalDegree
          ≤ (C ((e.linear (EuclideanSpace.single 1 (1 : ℝ) : ℝ²)) i)).totalDegree +
            (X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ).totalDegree := totalDegree_mul _ _
      _ ≤ 1 := by simp

/-- Evaluating the affine-coordinate substitution of `F` at `p` equals evaluating `F` at `e p`. -/
lemma eval_aeval_affine (e : ℝ² ≃ᵃ[ℝ] ℝ²) (F : MvPolynomial (Fin 2) ℝ) (p : ℝ²) :
    eval (fun j => p j) (MvPolynomial.aeval
      (fun i : Fin 2 =>
        C ((e 0) i) +
        C ((e.linear (EuclideanSpace.single 0 (1 : ℝ) : ℝ²)) i) * X (0 : Fin 2) +
        C ((e.linear (EuclideanSpace.single 1 (1 : ℝ) : ℝ²)) i) * X (1 : Fin 2)) F) =
      eval (fun i => (e p) i) F := by
  induction F using MvPolynomial.induction_on with
  | C a =>
    simp
  | add f g hf hg =>
    rw [map_add, map_add, map_add, hf, hg]
  | mul_X f i hf =>
    rw [map_mul, map_mul, map_mul, hf, aeval_X, eval_X]
    congr 1
    rw [affineEquiv_apply_coord e p i]
    simp

/-- Affine pullback of a nonzero bivariate polynomial along an invertible affine
equivalence `e : ℝ² ≃ᵃ[ℝ] ℝ²` preserves nonvanishing, exact total degree, and
pointwise evaluation along `e`. -/
theorem affine_pullback_poly (e : ℝ² ≃ᵃ[ℝ] ℝ²) (F : MvPolynomial (Fin 2) ℝ) (hF : F ≠ 0) :
    ∃ G : MvPolynomial (Fin 2) ℝ, G ≠ 0 ∧ G.totalDegree = F.totalDegree ∧
      ∀ p : ℝ², eval (fun i => p i) G = eval (fun i => (e p) i) F := by
  let u : Fin 2 → MvPolynomial (Fin 2) ℝ := fun i =>
    C ((e 0) i) +
    C ((e.linear (EuclideanSpace.single 0 (1 : ℝ) : ℝ²)) i) * X (0 : Fin 2) +
    C ((e.linear (EuclideanSpace.single 1 (1 : ℝ) : ℝ²)) i) * X (1 : Fin 2)
  let uInv : Fin 2 → MvPolynomial (Fin 2) ℝ := fun i =>
    C ((e.symm 0) i) +
    C ((e.symm.linear (EuclideanSpace.single 0 (1 : ℝ) : ℝ²)) i) * X (0 : Fin 2) +
    C ((e.symm.linear (EuclideanSpace.single 1 (1 : ℝ) : ℝ²)) i) * X (1 : Fin 2)
  let G : MvPolynomial (Fin 2) ℝ := MvPolynomial.aeval u F
  have hcomp : MvPolynomial.aeval uInv G = F := by
    apply MvPolynomial.funext
    intro x
    let q : ℝ² := (EuclideanSpace.equiv (Fin 2) ℝ).symm x
    have hqx : (fun i => q i) = x := by
      funext i
      simp [q]
    rw [← hqx]
    have h1 := eval_aeval_affine e.symm G q
    have h2 := eval_aeval_affine e F (e.symm q)
    change eval (fun j => q j) (MvPolynomial.aeval uInv G) = eval (fun j => q j) F
    rw [h1, h2]
    simp
  have hGne : G ≠ 0 := by
    intro hG0
    apply hF
    rw [← hcomp, hG0, map_zero]
  have hle1 : G.totalDegree ≤ F.totalDegree :=
    totalDegree_aeval_le_of_le_one F u (totalDegree_affine_coord_le_one e)
  have hle2 : F.totalDegree ≤ G.totalDegree := by
    rw [← hcomp]
    exact totalDegree_aeval_le_of_le_one G uInv (totalDegree_affine_coord_le_one e.symm)
  refine ⟨G, hGne, le_antisymm hle1 hle2, ?_⟩
  intro p
  exact eval_aeval_affine e F p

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

/-- Lifting a bounded-degree rational graph `Q(x) * y = P(x)` with `Q ≠ 0` to a
nonzero bivariate polynomial `F(x, y) = Q(x) * y - P(x)` of total degree at most `d`. -/
theorem rational_graph_to_mvPoly (P Q : Polynomial ℝ) (d : ℕ) (hQ : Q ≠ 0)
    (hPdeg : P.natDegree ≤ d) (hQdeg : Q.natDegree + 1 ≤ d) :
    ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
      ∀ p : ℝ², eval (fun i => p i) F = Q.eval (p 0) * p 1 - P.eval (p 0) := by
  let F : MvPolynomial (Fin 2) ℝ :=
    (Q.eval₂ C (X (0 : Fin 2))) * X (1 : Fin 2) - (P.eval₂ C (X (0 : Fin 2)))
  have heval : ∀ p : ℝ², eval (fun i => p i) F = Q.eval (p 0) * p 1 - P.eval (p 0) := by
    intro p
    simp [F, eval_polynomial_eval₂_C_X0]
  have hFne : F ≠ 0 := by
    intro hF0
    have hQroot : ∀ x : ℝ, Q.eval x = 0 := by
      intro x
      let p0 : ℝ² := EuclideanSpace.single 0 x
      let p1 : ℝ² := EuclideanSpace.single 0 x + EuclideanSpace.single 1 1
      have h0 : Q.eval x * 0 - P.eval x = 0 := by
        have hp0 := heval p0
        rw [hF0, map_zero] at hp0
        simpa [p0] using hp0.symm
      have h1 : Q.eval x * 1 - P.eval x = 0 := by
        have hp1 := heval p1
        rw [hF0, map_zero] at hp1
        simpa [p1] using hp1.symm
      linarith
    let U : Finset ℝ := (Finset.range (Q.natDegree + 1)).image (Nat.cast : ℕ → ℝ)
    have hUcard : U.card = Q.natDegree + 1 := by
      rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    have hsub : U.val ⊆ Q.roots := by
      intro x hx
      exact (Polynomial.mem_roots hQ).mpr (hQroot x)
    have hle := Polynomial.card_le_degree_of_subset_roots hsub
    omega
  have hdeg : F.totalDegree ≤ d := by
    refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · calc
        ((Q.eval₂ C (X (0 : Fin 2))) * X (1 : Fin 2)).totalDegree
            ≤ (Q.eval₂ C (X (0 : Fin 2))).totalDegree +
              (X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ).totalDegree := totalDegree_mul _ _
        _ ≤ Q.natDegree + 1 := by
          simpa using Nat.add_le_add_right (totalDegree_polynomial_eval₂_C_X0_le Q) 1
        _ ≤ d := hQdeg
    · exact (totalDegree_polynomial_eval₂_C_X0_le P).trans hPdeg
  exact ⟨F, hFne, hdeg, heval⟩

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1.H1 := by
  intro h1 h2 τ hτ
  obtain ⟨η, hη, N1, hnorm⟩ := h1 τ hτ
  obtain ⟨d, c, hc, N2, hcap⟩ := h2 η hη
  refine ⟨d, c, hc, max N1 N2, ?_⟩
  intro S T hN hTS hS hT hstars
  obtain ⟨e, h0, he0, he1, hS'nc, W, hWT, hWcard, hWprop⟩ :=
    hnorm S T ((le_max_left N1 N2).trans hN) hTS hS hT hstars
  let S' : Finset ℝ² := S.image e
  have hS'card : S'.card = S.card := Finset.card_image_of_injective S e.injective
  have hWS' : W ⊆ S' := hWT.trans (Finset.image_subset_image hTS)
  have hN2 : N2 ≤ S'.card := hS'card.symm ▸ (le_max_right N1 N2).trans hN
  have hWcard' : η * (S'.card : ℝ) ≤ W.card := hS'card.symm ▸ hWcard
  have hWframe : ∀ p ∈ W, p 0 ≠ 0 ∧ p 1 ≠ 0 ∧ p 0 + p 1 ≠ 1 ∧
      line[ℝ, (0 : ℝ²), p] ∈ linesWithPointsFor 4 (S' : Set ℝ²) ∧
      line[ℝ, (EuclideanSpace.single 0 (1 : ℝ) : ℝ²), p] ∈
        linesWithPointsFor 4 (S' : Set ℝ²) ∧
      line[ℝ, (EuclideanSpace.single 1 (1 : ℝ) : ℝ²), p] ∈
        linesWithPointsFor 4 (S' : Set ℝ²) := by
    intro p hp
    obtain ⟨hp0, hp1, hp01, hl0, hle0, hle1, _⟩ := hWprop p hp
    exact ⟨hp0, hp1, hp01, hl0, hle0, hle1⟩
  have hWstars : ∀ p ∈ W, ∃ A : Finset (AffineSubspace ℝ ℝ²), η * (S'.card : ℝ) ≤ A.card ∧
      ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S' : Set ℝ²) := by
    intro p hp
    obtain ⟨_, _, _, _, _, _, hA⟩ := hWprop p hp
    simpa [S', hS'card] using hA
  have hdisj := hcap S' W hN2 hWS' hS'nc hWcard' h0 he0 he1 hWframe hWstars
  have hcurve : ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
      c * (S'.card : ℝ) ≤ (W.filter (fun p => eval (fun i => p i) F = 0)).card := by
    rcases hdisj with ⟨P, Q, hQ, hPdeg, hQdeg, hrat⟩ | hpoly
    · obtain ⟨F, hFne, hFdeg, hFeval⟩ := rational_graph_to_mvPoly P Q d hQ hPdeg hQdeg
      refine ⟨F, hFne, hFdeg, hrat.trans ?_⟩
      exact_mod_cast Finset.card_le_card (by
        intro p hp
        obtain ⟨hpW, hpeq⟩ := Finset.mem_filter.mp hp
        refine Finset.mem_filter.mpr ⟨hpW, ?_⟩
        rw [hFeval p, hpeq, sub_self])
    · exact hpoly
  obtain ⟨F, hFne, hFdeg, hFmany⟩ := hcurve
  obtain ⟨G, hGne, hGdeg, hGeval⟩ := affine_pullback_poly e F hFne
  refine ⟨G, hGne, hGdeg.symm ▸ hFdeg, ?_⟩
  let U : Finset ℝ² := W.filter (fun q => eval (fun i => q i) F = 0)
  have hUsub : U.image e.symm ⊆ T.filter (fun p => eval (fun i => p i) G = 0) := by
    intro p hp
    obtain ⟨q, hqU, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hqW, hqzero⟩ := Finset.mem_filter.mp hqU
    obtain ⟨t, htT, rfl⟩ := Finset.mem_image.mp (hWT hqW)
    refine Finset.mem_filter.mpr ⟨by simpa using htT, ?_⟩
    rw [hGeval (e.symm (e t))]
    simpa using hqzero
  have hUcard : (U.card : ℝ) ≤ ((T.filter (fun p => eval (fun i => p i) G = 0)).card : ℝ) := by
    have hle : U.card ≤ (T.filter (fun p => eval (fun i => p i) G = 0)).card := by
      rw [← Finset.card_image_of_injective U e.symm.injective]
      exact Finset.card_le_card hUsub
    exact_mod_cast hle
  rw [hS'card] at hFmany
  exact hFmany.trans hUcard

end OMA.R_Erdos101_erdos_101_R1_H1_R4
