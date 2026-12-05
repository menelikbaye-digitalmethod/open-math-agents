import OMAStatements.S_mo_13394

/-!
For the real Dosev–Johnson conjecture, subtract scalars from the two factors
and apply Pietsch factorization to their product-valued map. The trace comparison takes
place on the actual finite-dimensional range of the commutator.

Bill Johnson suggested scalar-plus-nuclear operators in the original question
(https://mathoverflow.net/questions/13394). The factorization route uses
A. Pietsch, Absolut p-summierende Abbildungen in normierten Räumen (1967),
https://doi.org/10.4064/sm-28-3-333-353. For the trace ideal formed by products
of two 2-summing operators see Pietsch, Traces of operators and their history,
section 11, https://doi.org/10.12697/ACUTM.2014.18.06.
-/

namespace OMA.R_mo_13394_R1

open scoped InnerProductSpace
open OMA.S_mo_13394

section Diagonal

variable {H ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem hasSum_coordinates (b : HilbertBasis ι ℝ H) (f : H →L[ℝ] ℝ) (x : H) :
    HasSum (fun i => ⟪b i, x⟫_ℝ * f (b i)) (f x) := by
  simpa only [map_smul, smul_eq_mul, HilbertBasis.repr_apply_apply] using
    f.hasSum (b.hasSum_repr x)

/-- The diagonal sum of a map factored through a finite-dimensional space
is the ordinary trace after reversing the factors. -/
theorem hasSum_finite_trace {R : Type} [NormedAddCommGroup R] [NormedSpace ℝ R]
    [FiniteDimensional ℝ R] (b : HilbertBasis ι ℝ H) (v : R →L[ℝ] H) (s : H →L[ℝ] R) :
    HasSum (fun i => ⟪b i, v (s (b i))⟫_ℝ)
      (LinearMap.trace ℝ R (s.toLinearMap ∘ₗ v.toLinearMap)) := by
  classical
  let c := Module.finBasis ℝ R
  let f (j : Fin (Module.finrank ℝ R)) := (LinearMap.toContinuousLinearMap (c.coord j)).comp s
  have hsum := hasSum_sum (s := Finset.univ) (fun j _ => hasSum_coordinates b (f j) (v (c j)))
  convert hsum using 1
  · funext i
    have hexp := congrArg (fun x : R => ⟪b i, v x⟫_ℝ) (c.sum_repr (s (b i)))
    change ⟪b i, v (s (b i))⟫_ℝ = ∑ j, ⟪b i, v (c j)⟫_ℝ * (c.repr (s (b i))) j
    simpa only [map_sum, map_smul, inner_sum, real_inner_smul_right, mul_comm] using hexp.symm
  · simp [LinearMap.trace_eq_matrix_trace ℝ c, Matrix.trace, LinearMap.toMatrix_apply, f]

/-- Parseval turns square summability of the columns into square summability
of all matrix entries. -/
private theorem summable_matrix_sq (b : HilbertBasis ι ℝ H) (D : H →L[ℝ] H)
    (hD : Summable fun i => ‖D (b i)‖ ^ 2) :
    Summable fun ij : ι × ι => ⟪b ij.2, D (b ij.1)⟫_ℝ ^ 2 := by
  have col (i : ι) : HasSum (fun j => ⟪b j, D (b i)⟫_ℝ ^ 2) (‖D (b i)‖ ^ 2) := by
    simpa only [real_inner_self_eq_norm_sq, pow_two, real_inner_comm (b _) (D (b i))]
      using b.hasSum_inner_mul_inner (D (b i)) (D (b i))
  refine (summable_prod_of_nonneg (fun ij => sq_nonneg _)).2 ⟨fun i => (col i).summable, ?_⟩
  simpa only [fun i => (col i).tsum_eq] using hD

/-- The diagonal of a Hilbert–Schmidt commutator sums to zero. -/
theorem hasSum_commutator_zero (b : HilbertBasis ι ℝ H) (D E : H →L[ℝ] H)
    (hD : Summable fun i => ‖D (b i)‖ ^ 2) (hE : Summable fun i => ‖E (b i)‖ ^ 2) :
    HasSum (fun i => ⟪b i, D (E (b i)) - E (D (b i))⟫_ℝ) 0 := by
  let m (ij : ι × ι) := ⟪b ij.2, E (b ij.1)⟫_ℝ * ⟪b ij.1, D (b ij.2)⟫_ℝ
  have hm : Summable m := by
    apply Summable.of_norm_bounded ((summable_matrix_sq b E hE).add (summable_matrix_sq b D hD).prod_symm)
    intro ij
    dsimp [m, Function.comp_def]
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (⟪b ij.2, E (b ij.1)⟫_ℝ + ⟪b ij.1, D (b ij.2)⟫_ℝ),
      sq_nonneg (⟪b ij.2, E (b ij.1)⟫_ℝ - ⟪b ij.1, D (b ij.2)⟫_ℝ)]
  have row (i : ι) : HasSum (fun j => m (i, j)) ⟪b i, D (E (b i))⟫_ℝ :=
    hasSum_coordinates b ((innerSL ℝ (b i)).comp D) (E (b i))
  have col (i : ι) : HasSum (fun j => m (j, i)) ⟪b i, E (D (b i))⟫_ℝ := by
    simpa only [m, mul_comm, ContinuousLinearMap.comp_apply, innerSL_apply_apply] using
      hasSum_coordinates b ((innerSL ℝ (b i)).comp E) (D (b i))
  have hrow := hm.hasSum.prod_fiberwise row
  have hcol := ((Equiv.prodComm ι ι).hasSum_iff.mpr hm.hasSum).prod_fiberwise col
  simpa only [inner_sub_right, sub_self] using hrow.sub hcol

end Diagonal

/-- Density extends the range containment for the reversed factorization
from the image of the Banach space to the whole Hilbert space. -/
theorem rangeTrace_zero_of_factorization
    {X H ι : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (b : HilbertBasis ι ℝ H)
    (T : X →L[ℝ] X) [FiniteDimensional ℝ (LinearMap.range T.toLinearMap)]
    (q : X →L[ℝ] H) (hq : DenseRange q) (v w : H →L[ℝ] X)
    (hv : Summable fun i => ‖q (v (b i))‖ ^ 2) (hw : Summable fun i => ‖q (w (b i))‖ ^ 2)
    (hT : ∀ x, T x = v (q (w (q x))) - w (q (v (q x)))) : rangeTrace T = 0 := by
  let R := LinearMap.range T.toLinearMap
  let c : H →L[ℝ] X := v.comp (q.comp w) - w.comp (q.comp v)
  have hc (x : X) : c (q x) = T x := (hT x).symm
  have hmem (y : H) : c y ∈ R := by
    refine hq.induction_on (p := fun z => c z ∈ R) y
      (R.closed_of_finiteDimensional.preimage c.continuous) ?_
    intro x
    rw [hc]
    exact LinearMap.mem_range_self T.toLinearMap x
  let s : H →L[ℝ] R := c.codRestrict R hmem
  let t : R →L[ℝ] H := q.comp R.subtypeL
  have htrace : LinearMap.trace ℝ R (s.toLinearMap ∘ₗ t.toLinearMap) = rangeTrace T := by
    unfold rangeTrace
    congr 1
    apply LinearMap.ext
    intro x
    exact Subtype.ext (hc x)
  have diag := hasSum_finite_trace b t s
  have heq (y : H) : t (s y) = (q.comp v) ((q.comp w) y) - (q.comp w) ((q.comp v) y) :=
    map_sub q _ _
  rw [htrace] at diag
  simp_rw [heq] at diag
  exact diag.unique (hasSum_commutator_zero b (q.comp v) (q.comp w) hv hw)

/-- A bounded operator carries an orthonormal family to a weakly 2-summable
family. Bessel's inequality gives a bound uniform in the finite subset. -/
private theorem weak_sq_bound {X H ι : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (b : HilbertBasis ι ℝ H) (z : H →L[ℝ] X) (s : Finset ι)
    (f : X →L[ℝ] ℝ) (hf : ‖f‖ ≤ 1) : ∑ i ∈ s, (f (z (b i))) ^ 2 ≤ ‖z‖ ^ 2 := by
  let g := f.comp z
  have h := b.orthonormal.sum_inner_products_le (s := s) ((InnerProductSpace.toDual ℝ H).symm g)
  have hg : ‖g‖ ≤ ‖z‖ :=
    (f.opNorm_comp_le z).trans (by simpa using mul_le_mul_of_nonneg_right hf (norm_nonneg z))
  apply le_trans _ (pow_le_pow_left₀ (norm_nonneg g) hg 2)
  simpa only [real_inner_comm ((InnerProductSpace.toDual ℝ H).symm g) (b _),
    InnerProductSpace.toDual_symm_apply,
    LinearIsometryEquiv.norm_map, Real.norm_eq_abs, sq_abs, g,
    ContinuousLinearMap.comp_apply] using h

/-- Existence of a real Banach space on which every operator is scalar
modulo an absolutely 2-summing operator. M bounds the squared weak 2-norm
of the finite family and C is a bound for the squared 2-summing norm. -/
def H1 : Prop :=
  ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : CompleteSpace X),
    ¬ FiniteDimensional ℝ X ∧ ∀ A : X →L[ℝ] X, ∃ (a C : ℝ), 0 ≤ C ∧
      ∀ (ι : Type) (s : Finset ι) (x : ι → X) (M : ℝ), 0 ≤ M →
        (∀ f : X →L[ℝ] ℝ, ‖f‖ ≤ 1 → ∑ i ∈ s, (f (x i)) ^ 2 ≤ M) →
          ∑ i ∈ s, ‖A (x i) - a • x i‖ ^ 2 ≤ C * M

/-- Pietsch factorization at p = 2. The first factor is 2-summing and has
dense range in a real Hilbert space. -/
def H2 : Prop :=
  ∀ (X Y : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] (L : X →L[ℝ] Y),
    (∃ C : ℝ, 0 ≤ C ∧ ∀ (ι : Type) (s : Finset ι) (x : ι → X) (M : ℝ), 0 ≤ M →
      (∀ f : X →L[ℝ] ℝ, ‖f‖ ≤ 1 → ∑ i ∈ s, (f (x i)) ^ 2 ≤ M) →
        ∑ i ∈ s, ‖L (x i)‖ ^ 2 ≤ C * M) →
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (q : X →L[ℝ] H) (p : H →L[ℝ] Y), DenseRange q ∧ L = p.comp q ∧
      ∃ K : ℝ, 0 ≤ K ∧ ∀ (ι : Type) (s : Finset ι) (x : ι → X) (M : ℝ), 0 ≤ M →
        (∀ f : X →L[ℝ] ℝ, ‖f‖ ≤ 1 → ∑ i ∈ s, (f (x i)) ^ 2 ≤ M) →
          ∑ i ∈ s, ‖q (x i)‖ ^ 2 ≤ K * M

theorem main : H1 → H2 → type_of% @OMA.S_mo_13394.main := by
  rintro ⟨X, hgroup, hspace, hcomplete, hinf, hscalar⟩ hfactor
  refine ⟨X, hgroup, hspace, hcomplete, hinf, ?_⟩
  intro T A B hfin hcomm
  let := hfin
  obtain ⟨a, C, hC, hA⟩ := hscalar A
  obtain ⟨b, K, hK, hB⟩ := hscalar B
  let D := A - a • ContinuousLinearMap.id ℝ X
  let E := B - b • ContinuousLinearMap.id ℝ X
  obtain ⟨H, hgH, hiH, hcH, q, p, hdense, hpair, J, _, hq⟩ := hfactor X (X × X) (D.prod E)
    ⟨C + K, add_nonneg hC hK, fun ι s x M hM hx => by
      calc
        ∑ i ∈ s, ‖(D.prod E) (x i)‖ ^ 2 ≤ ∑ i ∈ s, (‖D (x i)‖ ^ 2 + ‖E (x i)‖ ^ 2) := by
          apply Finset.sum_le_sum
          intro i _
          change (max ‖D (x i)‖ ‖E (x i)‖) ^ 2 ≤ _
          rcases le_total ‖D (x i)‖ ‖E (x i)‖ with h | h
          · rw [max_eq_right h]
            exact le_add_of_nonneg_left (sq_nonneg _)
          · rw [max_eq_left h]
            exact le_add_of_nonneg_right (sq_nonneg _)
        _ ≤ (C + K) * M := by
          rw [Finset.sum_add_distrib, add_mul]
          exact add_le_add (hA ι s x M hM hx) (hB ι s x M hM hx)⟩
  let v := (ContinuousLinearMap.fst ℝ X X).comp p
  let w := (ContinuousLinearMap.snd ℝ X X).comp p
  have hD : D = v.comp q := by
    ext x
    exact congrArg (fun L : X →L[ℝ] X × X => (L x).1) hpair
  have hE : E = w.comp q := by
    ext x
    exact congrArg (fun L : X →L[ℝ] X × X => (L x).2) hpair
  obtain ⟨ι, basis, _⟩ := exists_hilbertBasis ℝ H
  have hHS (z : H →L[ℝ] X) : Summable fun i => ‖q (z (basis i))‖ ^ 2 :=
    summable_of_sum_le (fun i => sq_nonneg _) (fun s =>
      hq ι s (fun i => z (basis i)) (‖z‖ ^ 2) (sq_nonneg _) (weak_sq_bound basis z s))
  have hshift : D * E - E * D = A * B - B * A := by
    ext x
    simp [D, E, smul_sub, smul_smul, mul_comm a b]
    abel
  apply rangeTrace_zero_of_factorization basis T q hdense v w (hHS v) (hHS w)
  intro x
  rw [hcomm, ← hshift, hD, hE]
  rfl

end OMA.R_mo_13394_R1
