import Mathlib

/-!
The continuous trivial-bundle embedding in Section 4.3, diagram (33), of
"On Extensions of Yang-Mills-Type Theories, Their Spaces and Their Categories"
(https://arxiv.org/abs/2007.01660). The inputs to the construction are the
spaces of forms and connections, the gauge pullback, the original action
functional, and the induced Fréchet metric on the equivariant forms of the compact extended
bundle. The source and the target of the trivializing map both have the
initial topology of the domain projection. Restriction in (32) is represented
by its graph, so that (33) specifies a continuous section with linear fiber
maps.

Equation (20) defines a fiber element. The intersection of correction
subspaces and the pointwise operations are those of Section 4.1.
-/

namespace OMA.S_arxiv_2007_01660

open Set

variable {A C H : Type} [AddCommGroup C]

def Domain (conn : Set A) (pullback : H → A → A) :=
  {D : Set A // conn ⊆ D ∧ ∀ g a, a ∈ D → pullback g a ∈ D}

structure Extension (action : C → ℝ) (pullback : H → A → A) (D : Set A) where
  correctionDomain : Set D
  nonempty : correctionDomain.Nonempty
  extendedAction : D → ℝ
  gaugeInvariant : ∀ g (a : D) (h : pullback g a ∈ D),
    extendedAction ⟨pullback g a, h⟩ = extendedAction a
  correction : correctionDomain → ℝ
  delta : correctionDomain → C
  agrees : ∀ a : correctionDomain, extendedAction a = action (delta a) + correction a

def IsSum {S : C → ℝ} {g : H → A → A} {D : Set A}
    (z x y : Extension S g D) : Prop :=
  (∀ a, z.extendedAction a = x.extendedAction a + y.extendedAction a) ∧
  (∀ a : D, a ∈ z.correctionDomain ↔
    a ∈ x.correctionDomain ∧ a ∈ y.correctionDomain) ∧
  ∀ (a : D) (hx : a ∈ x.correctionDomain) (hy : a ∈ y.correctionDomain)
      (hz : a ∈ z.correctionDomain),
    z.correction ⟨a, hz⟩ = x.correction ⟨a, hx⟩ + y.correction ⟨a, hy⟩ ∧
    z.delta ⟨a, hz⟩ = x.delta ⟨a, hx⟩ + y.delta ⟨a, hy⟩

def full (conn : Set A) (g : H → A → A) : Domain conn g :=
  ⟨univ, subset_univ _, fun _ _ _ => mem_univ _⟩

def Total (S : C → ℝ) (conn : Set A) (g : H → A → A) :=
  (d : Domain conn g) × Extension S g d.val

def Trivial (S : C → ℝ) (conn : Set A) (g : H → A → A) :=
  Domain conn g × Extension S g (univ : Set A)

def restricts {S : C → ℝ} {conn : Set A} {g : H → A → A}
    {D : Domain conn g} (f : Extension S g (univ : Set A))
    (e : Extension S g D.val) : Prop :=
  (∀ a : D.val, f.extendedAction ⟨a, mem_univ _⟩ = e.extendedAction a) ∧
  (∀ a : D.val, a ∈ e.correctionDomain ↔
    (⟨a, mem_univ _⟩ : (univ : Set A)) ∈ f.correctionDomain) ∧
  ∀ (a : D.val) (he : a ∈ e.correctionDomain)
      (hf : (⟨a, mem_univ _⟩ : (univ : Set A)) ∈ f.correctionDomain),
    f.correction ⟨⟨a, mem_univ _⟩, hf⟩ = e.correction ⟨a, he⟩ ∧
    f.delta ⟨⟨a, mem_univ _⟩, hf⟩ = e.delta ⟨a, he⟩

abbrev powerSetTopology (A : Type) [MetricSpace A] : TopologicalSpace (Set A) :=
  TopologicalSpace.generateFrom
    {U | ∃ (D : Set A) (r : ENNReal), 0 < r ∧
      U = {E | Metric.hausdorffEDist E D < r}}

def Embedding (S : C → ℝ) (conn : Set A) (g : H → A → A)
    (top : TopologicalSpace (Set A)) : Prop :=
  letI : TopologicalSpace (Total S conn g) :=
    top.induced fun a => a.1.val
  letI : TopologicalSpace (Trivial S conn g) :=
    top.induced fun a => a.1.val
  ∃ (R Γ : Type) (_ : CommRing R) (_ : Group Γ)
    (_ : DistribMulAction Γ ℝ)
    (add : ∀ d : Domain conn g, AddCommGroup (Extension S g d.val))
    (module : ∀ d : Domain conn g, @Module (MonoidAlgebra R Γ) (Extension S g d.val)
      inferInstance (add d).toAddCommMonoid),
    Module.Injective (MonoidAlgebra R Γ) (Extension S g (full conn g).val) ∧
    (∀ d : Domain conn g, d.val ≠ univ →
      Module.Projective (MonoidAlgebra R Γ) (Extension S g d.val)) ∧
    (∀ (d : Domain conn g) (x y z : Extension S g d.val), IsSum z x y →
      @HAdd.hAdd _ _ _ (@instHAdd _ (add d).toAdd) x y = z) ∧
    ∃ s : Total S conn g → Trivial S conn g,
      Continuous s ∧ ∀ d : Domain conn g,
        ∃ l : @LinearMap (MonoidAlgebra R Γ) (MonoidAlgebra R Γ)
          inferInstance inferInstance (RingHom.id _) (Extension S g d.val)
          (Extension S g (full conn g).val) (add d).toAddCommMonoid
          (add (full conn g)).toAddCommMonoid (module d) (module (full conn g)),
          ∀ e : Extension S g d.val, s ⟨d, e⟩ = (d, l e) ∧ restricts (l e) e

/-- Equation (3), expressed using the curvature, pairing and integration maps. -/
def ymtAction {F B : Type} [AddCommGroup F] [Module ℝ F]
    [AddCommGroup B] [Module ℝ B]
    (curvature : C → F) (pairing : F →ₗ[ℝ] F →ₗ[ℝ] B)
    (integrate : B →ₗ[ℝ] ℝ) (D : C) : ℝ :=
  integrate (pairing (curvature D) (curvature D))

/-- Normalize the equivariant forms by their action on fundamental vertical
tangent vectors. The other inputs are presented on the spaces of smooth
forms and connections of the fixed theory and basic extension. -/
theorem main : ∀ (P A C H G Ghat V F B : Type) [TopologicalSpace P] [CompactSpace P]
    [MetricSpace A] [CompleteSpace A] [AddCommGroup C] [Group H] [MulAction H A]
    [Group G] [Group Ghat] [AddCommGroup F] [Module ℝ F]
    [AddCommGroup B] [Module ℝ B]
    (includeGauge : G →* Ghat) (vertical : A → P → V → V)
    (curvature : C → F) (pairing : F →ₗ[ℝ] F →ₗ[ℝ] B)
    (integrate : B →ₗ[ℝ] ℝ),
    Function.Injective includeGauge →
    {a | ∀ p v, vertical a p v = v}.Nonempty →
    Embedding (ymtAction curvature pairing integrate)
      {a | ∀ p v, vertical a p v = v} (fun (h : H) (a : A) => h • a)
      (powerSetTopology A) := by
  sorry

end OMA.S_arxiv_2007_01660
