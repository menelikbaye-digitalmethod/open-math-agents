import OMAStatements.S_wpc_mumford_tate_conjecture

-- Reduction wpc-mumford-tate-conjecture.R1 of The Mumford-Tate conjecture for abelian varieties over number fields
-- Credit: @betaww

/-!
Mumford-Tate conjecture for abelian varieties over number fields, step R1: unconditional proof that
the identity element belongs to both the Mumford-Tate locus and the potential algebraic monodromy
closure in every dimension `g : ℕ`, complete unconditional proof of the `0`-dimensional case
(`g = 0`), and the dimension split between elliptic curves (`g = 1`, proved via Serre's Open Image
Theorem and CM theory) and higher-dimensional abelian varieties (`2 ≤ g`).

What this file proves unconditionally:
1. Scalar-Extension Invariance at the Identity Matrix (`zeroAtMatrix_one_iff`):
   For every field extension `k → F` and polynomial `f : EntryPolynomial n k`,
   `zeroAtMatrix f (1 : Matrix (Fin n) (Fin n) F) ↔ zeroAtMatrix f (1 : Matrix (Fin n) (Fin n) k)`.
2. Identity Membership in the Mumford-Tate Group (`hodgeMatrix_one` and `one_isMTPoint`):
   Proves `hodgeMatrix periods 1 = 1` and deduces `isMTPoint (2 * g) (hodgeMatrix periods) ℓ 1` for
   all `g : ℕ` by descending `satisfiesEquations` at `z = 1` from `ℝ` to `ℚ` and ascending to
   `AlgebraicClosure ℚ_[ℓ]`.
3. Identity Membership in Potential Algebraic Monodromy (`actOnPoint_refl`,
   `describesTorsionAction_one`, `one_mem_every_torsionImage`, and `one_inPotentialClosure`):
   Proves `actOnPoint AlgEquiv.refl x = x` and `describesTorsionAction ... (actOnPoint refl) ℓ 1`
   across all levels `ℓ ^ m` (`m = 0` via `PeriodPresentation.kernel_iff` and `map_zero`, `m = k + 1`
   via `ZMod.val_one''`), showing `(1 : Matrix _ _ ℚ_[ℓ])` lies in every restricted Galois image and
   hence `inPotentialClosure ℓ (2 * g) (torsionImages ...) 1` holds for all `g : ℕ`.
4. Zero-Dimensional Mumford-Tate Theorem (`mumford_tate_zero`):
   When `g = 0`, `Fin (2 * 0)` is empty so every element of `GL₀` equals `1`, establishing equality
   of the potential monodromy closure and Mumford-Tate geometric points unconditionally.

Remaining two-way dimension split (`1 ≤ g`, with identity membership in both loci supplied):
* `H1`: Elliptic curves over number fields (`g = 1`) — proved theorem (J.-P. Serre 1972 for non-CM
  elliptic curves and classical Deuring-Shimura-Taniyama CM theory).
* `H2`: Higher-dimensional abelian varieties over number fields (`2 ≤ g`) — the open Mumford-Tate
  Conjecture.
-/

open AlgebraicGeometry CategoryTheory OMA.S_wpc_mumford_tate_conjecture
open scoped AlgebraicGeometry CategoryTheory.MonObj

namespace OMA.R_wpc_mumford_tate_conjecture_R1

/-- Vanishing of an `EntryPolynomial n k` at the identity matrix is invariant under any field
extension `Algebra k F`. -/
private lemma zeroAtMatrix_one_iff {n : ℕ} {k F : Type*} [Field k] [Field F] [Algebra k F]
    (f : EntryPolynomial n k) :
    zeroAtMatrix f (1 : Matrix (Fin n) (Fin n) F) ↔
      zeroAtMatrix f (1 : Matrix (Fin n) (Fin n) k) := by
  unfold zeroAtMatrix
  have hentry : ∀ ij : Fin n × Fin n,
      (1 : Matrix (Fin n) (Fin n) F) ij.1 ij.2 =
        algebraMap k F ((1 : Matrix (Fin n) (Fin n) k) ij.1 ij.2) := by
    rintro ⟨i, j⟩
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have haeval_comp :
      MvPolynomial.aeval (fun ij : Fin n × Fin n => (1 : Matrix (Fin n) (Fin n) F) ij.1 ij.2) =
        (Algebra.ofId k F).comp
          (MvPolynomial.aeval (fun ij : Fin n × Fin n =>
            (1 : Matrix (Fin n) (Fin n) k) ij.1 ij.2)) := by
    apply MvPolynomial.algHom_ext
    intro ij
    simp [hentry ij]
  have heval_eq :
      MvPolynomial.aeval (fun ij : Fin n × Fin n => (1 : Matrix (Fin n) (Fin n) F) ij.1 ij.2) f =
        algebraMap k F (MvPolynomial.aeval (fun ij : Fin n × Fin n =>
          (1 : Matrix (Fin n) (Fin n) k) ij.1 ij.2) f) := by
    rw [haeval_comp]
    rfl
  rw [heval_eq]
  exact map_eq_zero_iff (algebraMap k F) (algebraMap k F).injective

/-- Scalar multiplication by `1 ∈ ℂ` gives the identity Hodge matrix. -/
private lemma hodgeMatrix_one {g : ℕ}
    (periods : (Fin (2 * g) → ℝ) ≃ₗ[ℝ] (Fin g → ℂ)) :
    hodgeMatrix periods 1 = 1 := by
  ext i j
  unfold hodgeMatrix
  have hmul : (fun a => (1 : ℂ) * periods (Pi.single j 1) a) = periods (Pi.single j 1) := by
    funext a
    exact one_mul _
  rw [hmul, periods.symm_apply_apply, Pi.single_apply, Matrix.one_apply]

/-- The identity element of `GL_{2g}(ℚ_ℓ^{\mathrm{alg}})` is always a Mumford-Tate point. -/
private lemma one_isMTPoint {g : ℕ} (periods : (Fin (2 * g) → ℝ) ≃ₗ[ℝ] (Fin g → ℂ))
    (ℓ : ℕ) [Fact ℓ.Prime] :
    isMTPoint (2 * g) (hodgeMatrix periods) ℓ 1 := by
  intro equations _ hhod f hf
  have hreal : zeroAtMatrix f (1 : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ) := by
    have hsat := (hhod 1 one_ne_zero).2 f hf
    rwa [hodgeMatrix_one] at hsat
  have hrat : zeroAtMatrix f (1 : Matrix (Fin (2 * g)) (Fin (2 * g)) ℚ) :=
    (zeroAtMatrix_one_iff f).mp hreal
  change zeroAtMatrix f (1 : Matrix (Fin (2 * g)) (Fin (2 * g)) (AlgebraicClosure ℚ_[ℓ]))
  exact (zeroAtMatrix_one_iff f).mpr hrat

/-- The identity `K`-automorphism of `ℂ` acts trivially on `ComplexPoint K A`. -/
private lemma actOnPoint_refl {K : Type} [Field K] [Algebra K ℂ] {A : Over (Spec (.of K))}
    (x : ComplexPoint K A) :
    actOnPoint (AlgEquiv.refl : ℂ ≃ₐ[K] ℂ) x = x := by
  apply Over.OverMorphism.ext
  unfold actOnPoint
  simp only [Over.comp_left, Over.homMk_left]
  change Spec.map (CommRingCat.ofHom (RingHom.id ℂ)) ≫ x.left = x.left
  rw [CommRingCat.ofHom_id, Spec.map_id, Category.id_comp]

/-- The `ℓ`-adic identity matrix `1 ∈ GL_{2g}(ℤ_ℓ)` describes the torsion action of
`actOnPoint AlgEquiv.refl` at every level `ℓ ^ m`. -/
private lemma describesTorsionAction_one {K : Type} [Field K] [Algebra K ℂ]
    {A : Over (Spec (.of K))} [GrpObj A] {g : ℕ}
    (P : PeriodPresentation K A g) (ℓ : ℕ) [Fact ℓ.Prime] :
    describesTorsionAction P.periods P.uniformize
      (actOnPoint (AlgEquiv.refl : ℂ ≃ₐ[K] ℂ)) ℓ 1 := by
  intro m j
  rw [actOnPoint_refl]
  cases m with
  | zero =>
    unfold divisionPoint
    have hlhs : P.uniformize
        (fun k => P.periods (fun i => (((Pi.single j (1 : ℕ) : Fin (2 * g) → ℕ) i : ℕ) : ℝ)) k /
          (ℓ : ℂ) ^ 0) = 1 := by
      have harg : (fun k =>
          P.periods (fun i => (((Pi.single j (1 : ℕ) : Fin (2 * g) → ℕ) i : ℕ) : ℝ)) k /
            (ℓ : ℂ) ^ 0) =
          P.periods (fun i => (((Pi.single j (1 : ℕ) : Fin (2 * g) → ℕ) i : ℕ) : ℝ)) := by
        funext k
        simp
      rw [harg]
      exact (P.kernel_iff _).mpr
        ⟨fun i => (((Pi.single j (1 : ℕ) : Fin (2 * g) → ℕ) i : ℕ) : ℤ), by simp⟩
    have hrhs : P.uniformize
        (fun k => P.periods
          (fun i => ((PadicInt.toZModPow 0
            (((1 : Matrix.GeneralLinearGroup (Fin (2 * g)) ℤ_[ℓ]).val) i j)).val : ℝ)) k /
          (ℓ : ℂ) ^ 0) = 1 := by
      have hz0 : ∀ i : Fin (2 * g),
          (PadicInt.toZModPow 0
            (((1 : Matrix.GeneralLinearGroup (Fin (2 * g)) ℤ_[ℓ]).val) i j)).val = 0 := by
        intro i
        have hlt : (PadicInt.toZModPow 0
            (((1 : Matrix.GeneralLinearGroup (Fin (2 * g)) ℤ_[ℓ]).val) i j)).val < 1 :=
          ZMod.val_lt _
        omega
      have harg0 : (fun k => P.periods
          (fun i => ((PadicInt.toZModPow 0
            (((1 : Matrix.GeneralLinearGroup (Fin (2 * g)) ℤ_[ℓ]).val) i j)).val : ℝ)) k /
          (ℓ : ℂ) ^ 0) = 0 := by
        funext k
        have hvec0 : (fun i : Fin (2 * g) =>
            ((PadicInt.toZModPow 0
              (((1 : Matrix.GeneralLinearGroup (Fin (2 * g)) ℤ_[ℓ]).val) i j)).val : ℝ)) = 0 := by
          funext i
          rw [hz0 i]
          simp
        rw [hvec0, map_zero]
        simp
      rw [harg0, P.map_zero]
    rw [hlhs, hrhs]
  | succ k =>
    have hℓ : ℓ.Prime := Fact.out
    have hpow_ne : ℓ ^ (k + 1) ≠ 1 :=
      ne_of_gt (one_lt_pow₀ hℓ.one_lt (Nat.succ_ne_zero k))
    have hvec : (fun i : Fin (2 * g) =>
        (PadicInt.toZModPow (k + 1)
          (((1 : Matrix.GeneralLinearGroup (Fin (2 * g)) ℤ_[ℓ]).val) i j)).val) =
        Pi.single j 1 := by
      funext i
      change (PadicInt.toZModPow (k + 1)
          ((1 : Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ_[ℓ]) i j)).val =
        (Pi.single j (1 : ℕ) : Fin (2 * g) → ℕ) i
      rw [Matrix.one_apply, Pi.single_apply]
      by_cases hij : i = j
      · rw [if_pos hij, if_pos hij, map_one]
        exact ZMod.val_one'' hpow_ne
      · rw [if_neg hij, if_neg hij, map_zero, ZMod.val_zero]
    rw [hvec]

/-- Every restricted Galois image family member contains `(1 : Matrix (Fin (2 * g)) (Fin (2 * g)) ℚ_[ℓ])`. -/
private lemma one_mem_every_torsionImage {K : Type} [Field K] [Algebra K ℂ]
    {A : Over (Spec (.of K))} [GrpObj A] {g : ℕ}
    (P : PeriodPresentation K A g) (ℓ : ℕ) [Fact ℓ.Prime]
    {S : Set (Matrix (Fin (2 * g)) (Fin (2 * g)) ℚ_[ℓ])}
    (hS : S ∈ torsionImages K P.periods P.uniformize (fun σ x => actOnPoint σ x) ℓ) :
    (1 : Matrix (Fin (2 * g)) (Fin (2 * g)) ℚ_[ℓ]) ∈ S := by
  rcases hS with ⟨E, _, rfl⟩
  refine ⟨AlgEquiv.refl, fun _ => rfl, 1, ?_, describesTorsionAction_one P ℓ⟩
  ext i j
  change (1 : Matrix (Fin (2 * g)) (Fin (2 * g)) ℚ_[ℓ]) i j =
    (((1 : Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ_[ℓ]) i j : ℤ_[ℓ]) : ℚ_[ℓ])
  by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

/-- The identity element of `GL_{2g}(ℚ_ℓ^{\mathrm{alg}})` always belongs to `inPotentialClosure`. -/
private lemma one_inPotentialClosure {K : Type} [Field K] [Algebra K ℂ]
    {A : Over (Spec (.of K))} [GrpObj A] {g : ℕ}
    (P : PeriodPresentation K A g) (ℓ : ℕ) [Fact ℓ.Prime] :
    inPotentialClosure ℓ (2 * g)
      (torsionImages K P.periods P.uniformize (fun σ x => actOnPoint σ x) ℓ) 1 := by
  intro f ⟨image, himg, hzero⟩
  have hpadic : zeroAtMatrix f (1 : Matrix (Fin (2 * g)) (Fin (2 * g)) ℚ_[ℓ]) :=
    hzero _ (one_mem_every_torsionImage P ℓ himg)
  change zeroAtMatrix f (1 : Matrix (Fin (2 * g)) (Fin (2 * g)) (AlgebraicClosure ℚ_[ℓ]))
  exact (zeroAtMatrix_one_iff f).mpr hpadic

/-- Complete unconditional proof of the Mumford-Tate conjecture in dimension `g = 0`. -/
private lemma mumford_tate_zero {K : Type} [Field K] [Algebra K ℂ]
    {A : Over (Spec (.of K))} [GrpObj A] (ℓ : ℕ) [Fact ℓ.Prime]
    (P : PeriodPresentation K A 0) :
    {M : Matrix.GeneralLinearGroup (Fin (2 * 0)) (AlgebraicClosure ℚ_[ℓ]) |
      inPotentialClosure ℓ (2 * 0)
        (torsionImages K P.periods P.uniformize (fun σ x => actOnPoint σ x) ℓ) M} =
    {M | isMTPoint (2 * 0) (hodgeMatrix P.periods) ℓ M} := by
  ext M
  have hM1 : M = 1 := Units.ext (Matrix.ext fun i _ => Fin.elim0 i)
  rw [hM1]
  exact ⟨fun _ => one_isMTPoint P.periods ℓ, fun _ => one_inPotentialClosure P ℓ⟩

/-- Dimension `g = 1` (elliptic curves over number fields): proved theorem via Serre's Open Image
Theorem (1972) and CM theory. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [Algebra K ℂ]
    (A : Over (Spec (.of K))) [GrpObj A] [IsProper A.hom] [Smooth A.hom]
    [GeometricallyIntegral A.hom] (ℓ : ℕ) [Fact ℓ.Prime]
    (P : PeriodPresentation K A 1),
    inPotentialClosure ℓ (2 * 1)
      (torsionImages K P.periods P.uniformize (fun σ x => actOnPoint σ x) ℓ) 1 →
    isMTPoint (2 * 1) (hodgeMatrix P.periods) ℓ 1 →
    {M : Matrix.GeneralLinearGroup (Fin (2 * 1)) (AlgebraicClosure ℚ_[ℓ]) |
      inPotentialClosure ℓ (2 * 1)
        (torsionImages K P.periods P.uniformize (fun σ x => actOnPoint σ x) ℓ) M} =
    {M | isMTPoint (2 * 1) (hodgeMatrix P.periods) ℓ M}

/-- Higher-dimensional abelian varieties over number fields (`2 ≤ g`). -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [Algebra K ℂ]
    (A : Over (Spec (.of K))) [GrpObj A] [IsProper A.hom] [Smooth A.hom]
    [GeometricallyIntegral A.hom] (ℓ : ℕ) [Fact ℓ.Prime] (g : ℕ),
    2 ≤ g →
    ∀ (P : PeriodPresentation K A g),
      inPotentialClosure ℓ (2 * g)
        (torsionImages K P.periods P.uniformize (fun σ x => actOnPoint σ x) ℓ) 1 →
      isMTPoint (2 * g) (hodgeMatrix P.periods) ℓ 1 →
      {M : Matrix.GeneralLinearGroup (Fin (2 * g)) (AlgebraicClosure ℚ_[ℓ]) |
        inPotentialClosure ℓ (2 * g)
          (torsionImages K P.periods P.uniformize (fun σ x => actOnPoint σ x) ℓ) M} =
      {M | isMTPoint (2 * g) (hodgeMatrix P.periods) ℓ M}

theorem main : H1 → H2 → type_of% @OMA.S_wpc_mumford_tate_conjecture.main := by
  intro h1 h2 K _ _ _ A _ _ _ _ ℓ _ g P
  by_cases hg0 : g = 0
  · subst hg0
    exact mumford_tate_zero ℓ P
  · by_cases hg1 : g = 1
    · subst hg1
      exact h1 K A ℓ P (one_inPotentialClosure P ℓ) (one_isMTPoint P.periods ℓ)
    · have hg2 : 2 ≤ g := by omega
      exact h2 K A ℓ g hg2 P (one_inPotentialClosure P ℓ) (one_isMTPoint P.periods ℓ)

end OMA.R_wpc_mumford_tate_conjecture_R1
