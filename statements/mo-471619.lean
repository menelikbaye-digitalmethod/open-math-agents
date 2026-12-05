import Mathlib

/-!
# Are dualizable topological vector spaces finite-dimensional?

Source: https://mathoverflow.net/questions/471619
Credit: @Andyi955

The question asks whether every dualizable object in the symmetric monoidal category TVS of
complete Hausdorff topological vector spaces equipped with the completed projective, injective,
or inductive tensor product is finite-dimensional.

Formalization conventions:
* We work over `ℂ` in the category of complete Hausdorff locally convex topological vector spaces
  (`UniformSpace`, `CompleteSpace`, `T2Space`, `IsUniformAddGroup`, `ContinuousSMul ℂ`,
  `LocallyConvexSpace ℝ`).
* For two locally convex `ℂ`-vector spaces `V` and `W`, we define on the algebraic tensor product
  `V ⊗[ℂ] W` the three standard Grothendieck tensor seminorm families:
  1. `projFamily V W`: the projective tensor seminorms `p ⊗_π q`, where `projSeminorm p q` is
     the largest seminorm `s` on `V ⊗[ℂ] W` satisfying `s (v ⊗ₜ w) ≤ p v * q w`.
  2. `injFamily V W`: the injective tensor seminorms `p ⊗_ε q`, where `injSeminorm p q` is
     the supremum of `z ↦ ‖(φ ⊗ ψ) z‖` over continuous functionals `φ ∈ V'`, `ψ ∈ W'`
     bounded by `p` and `q`.
  3. `indFamily V W`: all seminorms `s` on `V ⊗[ℂ] W` that are separately continuous in each
     tensor factor (`IsInductiveSeminorm s`).
* Each seminorm family `P` induces a uniform structure `seminormUniformSpace P` on `V ⊗[ℂ] W`,
  whose Hausdorff completion `UniformSpace.Completion (V ⊗[ℂ] W)` is the corresponding completed
  tensor product `V ⊗̂ W`.
* `IsDualizableWith P Q` expresses dualizability of `V` with dual `W`: existence of a continuous
  evaluation `ev : W ⊗̂ V → ℂ` (equivalently a continuous linear map `TensorProduct.lift ev` on
  `W ⊗[ℂ] V` for `Q`), a coevaluation element `coev ∈ V ⊗̂ W` (representing `coev(1)`), and
  continuous extensions of the left and right contractions satisfying both zig-zag (triangle)
  identities.
* `theorem main` states the affirmative answer for all three tensor products:
  (1) completed projective tensor product on all complete Hausdorff locally convex spaces,
  (2) completed injective tensor product on all complete Hausdorff locally convex spaces, and
  (3) completed inductive tensor product on all Fréchet spaces (complete first-countable
      Hausdorff locally convex spaces, where the completed inductive tensor product forms a
      symmetric monoidal category).
-/

open scoped TensorProduct

namespace OMA.S_mo_471619

/-- Continuous `ℂ`-seminorms on a topological `ℂ`-vector space `V`. -/
abbrev ContSeminorm (V : Type) [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] : Type :=
  { p : Seminorm ℂ V // Continuous p }

/-- The projective tensor seminorm `p ⊗_π q` on `V ⊗[ℂ] W`: the largest seminorm `s`
satisfying `s (v ⊗ₜ w) ≤ p v * q w` for all `v : V` and `w : W`. -/
noncomputable def projSeminorm {V W : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (p : Seminorm ℂ V) (q : Seminorm ℂ W) :
    Seminorm ℂ (V ⊗[ℂ] W) :=
  sSup { s : Seminorm ℂ (V ⊗[ℂ] W) | ∀ v w, s (v ⊗ₜ[ℂ] w) ≤ p v * q w }

/-- The family of projective tensor seminorms on `V ⊗[ℂ] W`. -/
noncomputable def projFamily (V W : Type) [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    [AddCommGroup W] [Module ℂ W] [TopologicalSpace W] :
    SeminormFamily ℂ (V ⊗[ℂ] W) (ContSeminorm V × ContSeminorm W) :=
  fun pq => projSeminorm pq.1.1 pq.2.1

/-- The injective tensor seminorm `p ⊗_ε q` on `V ⊗[ℂ] W`: the supremum of
`z ↦ ‖(φ ⊗ ψ) z‖` over continuous linear functionals `φ : V →L[ℂ] ℂ` and `ψ : W →L[ℂ] ℂ`
bounded by `p` and `q` respectively. -/
noncomputable def injSeminorm {V W : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    [AddCommGroup W] [Module ℂ W] [TopologicalSpace W] (p : Seminorm ℂ V) (q : Seminorm ℂ W) :
    Seminorm ℂ (V ⊗[ℂ] W) :=
  sSup { s : Seminorm ℂ (V ⊗[ℂ] W) |
    ∃ (φ : V →L[ℂ] ℂ) (ψ : W →L[ℂ] ℂ),
      (∀ v, ‖φ v‖ ≤ p v) ∧ (∀ w, ‖ψ w‖ ≤ q w) ∧
      s = (normSeminorm ℂ ℂ).comp
        (TensorProduct.lift ((LinearMap.mul ℂ ℂ).compl₁₂ φ.toLinearMap ψ.toLinearMap)) }

/-- The family of injective tensor seminorms on `V ⊗[ℂ] W`. -/
noncomputable def injFamily (V W : Type) [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    [AddCommGroup W] [Module ℂ W] [TopologicalSpace W] :
    SeminormFamily ℂ (V ⊗[ℂ] W) (ContSeminorm V × ContSeminorm W) :=
  fun pq => injSeminorm pq.1.1 pq.2.1

/-- A seminorm `s` on `V ⊗[ℂ] W` is an inductive tensor seminorm if `v ↦ s (v ⊗ₜ w)` and
`w ↦ s (v ⊗ₜ w)` are separately continuous. -/
def IsInductiveSeminorm {V W : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    [AddCommGroup W] [Module ℂ W] [TopologicalSpace W] (s : Seminorm ℂ (V ⊗[ℂ] W)) : Prop :=
  (∀ v : V, Continuous (fun w : W => s (v ⊗ₜ[ℂ] w))) ∧
  (∀ w : W, Continuous (fun v : V => s (v ⊗ₜ[ℂ] w)))

/-- The family of all inductive tensor seminorms on `V ⊗[ℂ] W`. -/
def indFamily (V W : Type) [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    [AddCommGroup W] [Module ℂ W] [TopologicalSpace W] :
    SeminormFamily ℂ (V ⊗[ℂ] W) { s : Seminorm ℂ (V ⊗[ℂ] W) // IsInductiveSeminorm s } :=
  fun s => s.1

/-- The uniform structure on a `ℂ`-vector space `E` induced by a seminorm family `P`. -/
abbrev seminormUniformSpace {E ι : Type*} [AddCommGroup E] [Module ℂ E]
    (P : SeminormFamily ℂ E ι) : UniformSpace E :=
  ⨅ i, (P i).toSeminormedAddCommGroup.toUniformSpace

/-- Continuity of a map `f : E → F` with respect to the topology induced by `P` on `E`. -/
def ContinuousFor {E F ι : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace F]
    (P : SeminormFamily ℂ E ι) (f : E → F) : Prop :=
  letI : UniformSpace E := seminormUniformSpace P
  Continuous f

/-- Left contraction `a ⊗ₜ b ↦ ev b v • a` on `V ⊗[ℂ] W`. -/
def leftContract {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (ev : W →ₗ[ℂ] V →ₗ[ℂ] ℂ) (v : V) : V ⊗[ℂ] W →ₗ[ℂ] V :=
  TensorProduct.lift (((LinearMap.lsmul ℂ V).flip).compl₂ (ev.flip v))

/-- Right contraction `a ⊗ₜ b ↦ ev w a • b` on `V ⊗[ℂ] W`. -/
def rightContract {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (ev : W →ₗ[ℂ] V →ₗ[ℂ] ℂ) (w : W) : V ⊗[ℂ] W →ₗ[ℂ] W :=
  TensorProduct.lift ((LinearMap.lsmul ℂ W).comp (ev w))

/-- `V` is dualizable with dual `W` with respect to the completed tensor products induced by
seminorm families `P` on `V ⊗[ℂ] W` and `Q` on `W ⊗[ℂ] V`. -/
def IsDualizableWith {V W ι ι' : Type}
    [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    [AddCommGroup W] [Module ℂ W] [TopologicalSpace W]
    (P : SeminormFamily ℂ (V ⊗[ℂ] W) ι)
    (Q : SeminormFamily ℂ (W ⊗[ℂ] V) ι') : Prop :=
  letI : UniformSpace (V ⊗[ℂ] W) := seminormUniformSpace P
  ∃ (ev : W →ₗ[ℂ] V →ₗ[ℂ] ℂ) (coev : UniformSpace.Completion (V ⊗[ℂ] W)),
    ContinuousFor Q (TensorProduct.lift ev) ∧
    (∀ v : V, ∃ Φ : UniformSpace.Completion (V ⊗[ℂ] W) → V,
      Continuous Φ ∧
      (∀ t : V ⊗[ℂ] W, Φ (t : UniformSpace.Completion (V ⊗[ℂ] W)) = leftContract ev v t) ∧
      Φ coev = v) ∧
    (∀ w : W, ∃ Ψ : UniformSpace.Completion (V ⊗[ℂ] W) → W,
      Continuous Ψ ∧
      (∀ t : V ⊗[ℂ] W, Ψ (t : UniformSpace.Completion (V ⊗[ℂ] W)) = rightContract ev w t) ∧
      Ψ coev = w)

/-- Every dualizable complete Hausdorff locally convex `ℂ`-vector space under the completed
projective or completed injective tensor product, and every dualizable Fréchet space under
the completed inductive tensor product, is finite-dimensional. -/
theorem main :
    (∀ (V W : Type)
      [AddCommGroup V] [Module ℂ V] [UniformSpace V] [CompleteSpace V] [T2Space V]
      [IsUniformAddGroup V] [ContinuousSMul ℂ V] [LocallyConvexSpace ℝ V]
      [AddCommGroup W] [Module ℂ W] [UniformSpace W] [CompleteSpace W] [T2Space W]
      [IsUniformAddGroup W] [ContinuousSMul ℂ W] [LocallyConvexSpace ℝ W],
      IsDualizableWith (projFamily V W) (projFamily W V) → FiniteDimensional ℂ V) ∧
    (∀ (V W : Type)
      [AddCommGroup V] [Module ℂ V] [UniformSpace V] [CompleteSpace V] [T2Space V]
      [IsUniformAddGroup V] [ContinuousSMul ℂ V] [LocallyConvexSpace ℝ V]
      [AddCommGroup W] [Module ℂ W] [UniformSpace W] [CompleteSpace W] [T2Space W]
      [IsUniformAddGroup W] [ContinuousSMul ℂ W] [LocallyConvexSpace ℝ W],
      IsDualizableWith (injFamily V W) (injFamily W V) → FiniteDimensional ℂ V) ∧
    (∀ (V W : Type)
      [AddCommGroup V] [Module ℂ V] [UniformSpace V] [CompleteSpace V] [T2Space V]
      [IsUniformAddGroup V] [ContinuousSMul ℂ V] [LocallyConvexSpace ℝ V]
      [FirstCountableTopology V]
      [AddCommGroup W] [Module ℂ W] [UniformSpace W] [CompleteSpace W] [T2Space W]
      [IsUniformAddGroup W] [ContinuousSMul ℂ W] [LocallyConvexSpace ℝ W]
      [FirstCountableTopology W],
      IsDualizableWith (indFamily V W) (indFamily W V) → FiniteDimensional ℂ V) := by
  sorry

end OMA.S_mo_471619
