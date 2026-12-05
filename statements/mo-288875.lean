import Mathlib.GroupTheory.DoubleCoset
import Mathlib.MeasureTheory.Group.ModularCharacter
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Topology.Algebra.Group.Matrix

/-!
# Volumes of Hecke operators

Source: https://mathoverflow.net/questions/288875

Let `F` be a locally compact Hausdorff topological field and `K` a maximal compact
subgroup of `GL₂(F)`. The two decompositions in the question use a ring of integral
entries `R` and a convention for choosing the first factor `a`. We keep these as
parameters: `A` consists of the allowed first factors (positive factors in the
integer notation, powers of a uniformizer in the usual local notation).

At every nonzero level `n`, `heckeLevel` is the union of the double cosets of
`diag(a,d)` with `a*d = n` and `a ∣ d` in `R`. The standard left coset decomposition
of each double coset is indexed by `K / (K ∩ tKt⁻¹)`, where `t` represents that
double coset. Taking each distinct diagonal double coset once gives a disjoint
left coset decomposition of the entire level. Every right coset of `K` has the same left Haar measure as `K` itself.

The question supplies a right coset decomposition indexed by the pairs `a*d = n`
and the residue classes `b mod d`. From that disjoint decomposition the volume
is the measure of `K` times the sum of the residue-ring cardinalities over all
factor pairs. In transpose-stable
coordinates, including the standard maximal compact, the same indices give the
explicit disjoint left coset decomposition with representatives `[a,0;b,d]`.
The right coset partition is used as given in the question for these formulas.
-/

namespace OMA.S_mo_288875

open MeasureTheory MulOpposite
open scoped Pointwise ENNReal Function Matrix

abbrev G (F : Type*) [Field F] := GL (Fin 2) F

abbrev Factor {R : Type*} [CommRing R] (A : Set R) (n : R) :=
  {p : R × R // p.1 ∈ A ∧ p.1 * p.2 = n}

abbrev Residue {R : Type*} [CommRing R] {A : Set R} {n : R} (p : Factor A n) :=
  R ⧸ Ideal.span {p.val.2}

abbrev DiagonalIndex {R : Type*} [CommRing R] (A : Set R) (n : R) :=
  {p : Factor A n // p.val.1 ∣ p.val.2}

abbrev RightIndex {R : Type*} [CommRing R] (A : Set R) (n : R) :=
  Σ p : Factor A n, Residue p

noncomputable def upper {F : Type*} [Field F] (R : Subring F) {A : Set R} {n : R}
    (hn : n ≠ 0) (p : Factor A n) (b : R) : G F :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![(p.val.1 : F), (b : F); 0, (p.val.2 : F)] (by
    have hprod : (p.val.1 : F) * (p.val.2 : F) = (n : F) := congrArg Subtype.val p.property.2
    simpa [Matrix.det_fin_two, hprod] using hn)

def transpose {F : Type*} [Field F] (g : G F) : G F :=
  ⟨g.valᵀ, g.invᵀ,
    by rw [← Matrix.transpose_mul, g.inv_val, Matrix.transpose_one],
    by rw [← Matrix.transpose_mul, g.val_inv, Matrix.transpose_one]⟩

noncomputable def heckeLevel {F : Type*} [Field F] (K : Subgroup (G F))
    (R : Subring F) {A : Set R} {n : R} (hn : n ≠ 0) : Set (G F) :=
  ⋃ p : DiagonalIndex A n,
    DoubleCoset.doubleCoset (upper R hn p.val 0) (K : Set (G F)) K

def leftStabilizer {H : Type*} [Group H] (K : Subgroup H) (t : H) : Subgroup K :=
  K.comap ((MulAut.conj t⁻¹).toMonoidHom.comp K.subtype)

noncomputable def leftPiece {H : Type*} [Group H] (K : Subgroup H) (t : H)
    (q : K ⧸ leftStabilizer K t) : Set H :=
  ((q.out : K).val * t) • (K : Set H)

def levelDoubleCosets {F : Type*} [Field F] (K : Subgroup (G F))
    (R : Subring F) (A : Set R) {n : R} (hn : n ≠ 0) :
    Set (DoubleCoset.Quotient (K : Set (G F)) K) :=
  Set.range fun p : DiagonalIndex A n => DoubleCoset.mk K K (upper R hn p.val 0)

abbrev LeftIndex {F : Type*} [Field F] (K : Subgroup (G F))
    (R : Subring F) (A : Set R) {n : R} (hn : n ≠ 0) :=
  Σ d : levelDoubleCosets K R A hn, K ⧸ leftStabilizer K d.val.out

noncomputable def leftLevelPiece {F : Type*} [Field F] {K : Subgroup (G F)}
    {R : Subring F} {A : Set R} {n : R} {hn : n ≠ 0}
    (i : LeftIndex K R A hn) : Set (G F) :=
  leftPiece K i.1.val.out i.2

theorem main : ∀ {F : Type*} [Field F] [TopologicalSpace F] [IsTopologicalRing F]
    [T2Space F] [LocallyCompactSpace F]
    [MeasurableSpace (G F)] [BorelSpace (G F)]
    (K : Subgroup (G F)) (hK : Maximal (fun L : Subgroup (G F) => IsCompact (L : Set (G F))) K)
    (μ : Measure (G F)) [Measure.IsHaarMeasure μ]
    (R : Subring F) (A : Set R) (n : R) (hn : n ≠ 0),
    (heckeLevel K R (A := A) hn = ⋃ i : LeftIndex K R A hn, leftLevelPiece i) ∧
    Pairwise (Disjoint on (leftLevelPiece : LeftIndex K R A hn → Set (G F))) ∧
    (∀ g : G F, μ (op g • (K : Set (G F))) = μ (K : Set (G F))) ∧
    ∀ lift : ∀ p : Factor A n, Residue p → R,
      (∀ p b, Ideal.Quotient.mk _ (lift p b) = b) →
      let r := fun i : RightIndex A n => upper R hn i.1 (lift i.1 i.2)
      (heckeLevel K R (A := A) hn = ⋃ i, op (r i) • (K : Set (G F))) →
      Pairwise (Disjoint on fun i => op (r i) • (K : Set (G F))) →
      (∀ [Fintype (Factor A n)] [∀ p : Factor A n, Fintype (Residue p)],
        μ (heckeLevel K R (A := A) hn) =
          (∑ p : Factor A n, (Fintype.card (Residue p) : ℝ≥0∞)) * μ (K : Set (G F))) ∧
      ((∀ k ∈ K, transpose k ∈ K) →
        (heckeLevel K R (A := A) hn = ⋃ i, transpose (r i) • (K : Set (G F))) ∧
        Pairwise (Disjoint on fun i => transpose (r i) • (K : Set (G F)))) := by sorry

end OMA.S_mo_288875
