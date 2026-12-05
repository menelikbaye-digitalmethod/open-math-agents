import Mathlib

namespace OMA.S_mo_460941

open CategoryTheory

/-- A Noetherian local commutative ring is Gorenstein if it has finite self-injective dimension. -/
def IsGorensteinLocalRing (R : Type) [CommRing R] [IsNoetherianRing R] [IsLocalRing R] : Prop :=
  ∃ n : ℕ, HasInjectiveDimensionLE (ModuleCat.of R R) n

/-- Over a local Gorenstein ring, a finitely generated module is maximal Cohen-Macaulay
iff all higher Ext groups into the ring vanish. -/
def IsMCM (R : Type) [CommRing R] (M : Type) [AddCommGroup M] [Module R M] : Prop :=
  Module.Finite R M ∧
    ∀ n : ℕ, 0 < n → Subsingleton (Abelian.Ext (ModuleCat.of R M) (ModuleCat.of R R) n)

/-- A linear map factors through a finitely generated projective module. -/
def FactorsThroughProjective {R : Type} [CommRing R]
    {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) : Prop :=
  ∃ (P : Type) (_ : AddCommGroup P) (_ : Module R P),
    Module.Finite R P ∧ Module.Projective R P ∧
    ∃ (g : M →ₗ[R] P) (h : P →ₗ[R] N), f = h.comp g

/-- Equality of morphisms in the stable category of maximal Cohen-Macaulay modules. -/
def StableEq {R : Type} [CommRing R]
    {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f g : M →ₗ[R] N) : Prop :=
  FactorsThroughProjective (f - g)

/-- Two modules are projectively isomorphic if they become isomorphic after adding
finitely generated projective summands. -/
def ProjectivelyIso (R : Type) [CommRing R]
    (M N : Type) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] : Prop :=
  ∃ (P Q : Type) (_ : AddCommGroup P) (_ : Module R P) (_ : AddCommGroup Q) (_ : Module R Q),
    Module.Finite R P ∧ Module.Projective R P ∧
    Module.Finite R Q ∧ Module.Projective R Q ∧
    Nonempty ((M × P) ≃ₗ[R] (N × Q))

/-- A short exact sequence of R-modules 0 -> A -> B -> C -> 0. -/
def IsShortExact {R : Type} [CommRing R]
    {A B C : Type} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] (f : A →ₗ[R] B) (g : B →ₗ[R] C) : Prop :=
  Function.Injective f ∧ Function.Surjective g ∧ Function.Exact f g

/-- An exact (distinguished) triangle M -> N -> L -> ΣM in the stable category of maximal
Cohen-Macaulay modules over a local Gorenstein ring: a triangle in the stable category
isomorphic to a Happel standard triangle obtained by pushing out a cosyzygy short exact
sequence 0 -> M₀ -> I₀ -> ΣM₀ -> 0 (with I₀ finitely generated projective) along a morphism
f : M₀ -> N₀. -/
def IsExactTriangle (R : Type) [CommRing R]
    (M N L SM : Type)
    [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N]
    [AddCommGroup L] [Module R L]
    [AddCommGroup SM] [Module R SM]
    (u : M →ₗ[R] N) (v : N →ₗ[R] L) (w : L →ₗ[R] SM) : Prop :=
  IsMCM R M ∧ IsMCM R N ∧ IsMCM R L ∧ IsMCM R SM ∧
  (∃ (I_M : Type) (_ : AddCommGroup I_M) (_ : Module R I_M)
      (i_M : M →ₗ[R] I_M) (p_M : I_M →ₗ[R] SM),
    Module.Finite R I_M ∧ Module.Projective R I_M ∧ IsShortExact i_M p_M ∧
    ∃ (M₀ N₀ I₀ SM₀ C : Type)
      (_ : AddCommGroup M₀) (_ : Module R M₀)
      (_ : AddCommGroup N₀) (_ : Module R N₀)
      (_ : AddCommGroup I₀) (_ : Module R I₀)
      (_ : AddCommGroup SM₀) (_ : Module R SM₀)
      (_ : AddCommGroup C) (_ : Module R C)
      (i₀ : M₀ →ₗ[R] I₀) (p₀ : I₀ →ₗ[R] SM₀)
      (f : M₀ →ₗ[R] N₀) (g : N₀ →ₗ[R] C) (q : I₀ →ₗ[R] C) (h : C →ₗ[R] SM₀),
      IsMCM R M₀ ∧ IsMCM R N₀ ∧ IsMCM R SM₀ ∧
      Module.Finite R I₀ ∧ Module.Projective R I₀ ∧
      IsShortExact i₀ p₀ ∧
      IsPushout (ModuleCat.ofHom f) (ModuleCat.ofHom i₀)
        (ModuleCat.ofHom g) (ModuleCat.ofHom q) ∧
      h.comp g = 0 ∧ h.comp q = p₀ ∧
      ∃ (α : M →ₗ[R] M₀) (α' : M₀ →ₗ[R] M)
        (β : N →ₗ[R] N₀) (β' : N₀ →ₗ[R] N)
        (γ : L →ₗ[R] C) (γ' : C →ₗ[R] L)
        (δ : SM →ₗ[R] SM₀) (δ' : SM₀ →ₗ[R] SM)
        (k : I_M →ₗ[R] I₀),
        StableEq (α'.comp α) LinearMap.id ∧ StableEq (α.comp α') LinearMap.id ∧
        StableEq (β'.comp β) LinearMap.id ∧ StableEq (β.comp β') LinearMap.id ∧
        StableEq (γ'.comp γ) LinearMap.id ∧ StableEq (γ.comp γ') LinearMap.id ∧
        StableEq (δ'.comp δ) LinearMap.id ∧ StableEq (δ.comp δ') LinearMap.id ∧
        k.comp i_M = i₀.comp α ∧ p₀.comp k = δ.comp p_M ∧
        StableEq (β.comp u) (f.comp α) ∧
        StableEq (γ.comp v) (g.comp β) ∧
        StableEq (δ.comp w) (h.comp γ))

theorem main :
    ∀ (R : Type) [CommRing R] [IsNoetherianRing R] [IsLocalRing R],
      IsGorensteinLocalRing R →
    ∀ (M N L SM : Type)
      [AddCommGroup M] [Module R M]
      [AddCommGroup N] [Module R N]
      [AddCommGroup L] [Module R L]
      [AddCommGroup SM] [Module R SM]
      (u : M →ₗ[R] N) (v : N →ₗ[R] L) (w : L →ₗ[R] SM),
      IsExactTriangle R M N L SM u v w →
      ∃ (M' N' L' : Type)
        (_ : AddCommGroup M') (_ : Module R M')
        (_ : AddCommGroup N') (_ : Module R N')
        (_ : AddCommGroup L') (_ : Module R L')
        (φ : M' →ₗ[R] N') (ψ : N' →ₗ[R] L'),
        IsMCM R M' ∧ IsMCM R N' ∧ IsMCM R L' ∧
        IsShortExact φ ψ ∧
        ProjectivelyIso R M M' ∧
        ProjectivelyIso R N N' ∧
        ProjectivelyIso R L L' := by
  sorry

end OMA.S_mo_460941
