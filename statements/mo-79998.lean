import Mathlib

/-!
# Weil's descent criteria for covers from the critereon for varieties?

Source: https://mathoverflow.net/questions/79998 (Randall, 4 November 2011)
Credit: @sobrien032

Question (MathOverflow 79998).

> (1) How do we know we have $\Gamma_0\subseteq V_0\times W_0$ for some models $V_0,W_0$ of $V,W$ (we can get the models of $V$ and $W$ over $k_0$ from the covering data). And further that it is the graph of a morphism $V_0\rightarrow W_0$.
>
> (2) How do we know that the map $\varphi$ corresponds to a morphism of covers of $W$?

`main` states both conclusions for the models with the descent data in the question.

Conventions

* `K` and `L` are the fields $k_0$ and $k$. The extension is finite Galois. A variety is
  an integral, separated scheme of finite type over the indicated field. The projectivity
  condition is a closed immersion over $L$ into $\operatorname{Proj}(L[X_0,\ldots,X_n])$ for
  some $n\geq 0$, with the ordinary grading. The graph has the same projectivity as $V$
  via its first projection. A cover here is the morphism $f$ in the question, with morphisms of
  covers given by commuting triangles.
* `Model` is a scheme over $K$ with a specified isomorphism from its base change over $L$.
  The premise uses the graph model from Weil's theorem and the models of $V$ and $W$ from
  the covering data. Each specified isomorphism realizes the corresponding descent datum.
  The scheme $\Gamma_f$ is presented by $V$ with graph morphism
  $(\mathrm{id}_V,f)$ into $V\times_L W$. Under this presentation `Γ₀.iso` is $\varphi$,
  and the map from the graph to $W$ is $f$.
* On the base change of a model, `galoisAction` fixes the projection to the model and applies
  the scheme automorphism of $\operatorname{Spec}L$ induced by a field automorphism on the
  other projection. The two equivariance hypotheses express that $f$ is compatible with the
  cover data and that the first graph projection uses the induced data on $V$.
  In the source's right-action notation, setting $d_\sigma=f_{\sigma,1}$ gives
  $f_{\tau,\sigma}=d_\tau d_\sigma^{-1}$ by (i) and
  $d_{\sigma\omega}=\omega(d_\sigma)d_\omega$ by (ii). The automorphisms of $k_0^{sep}$ act
  here through their restrictions to $L$. Once models with these data are given, writing the
  datum as the action on their base changes gives the equivariance conditions in `main`.
* The first conclusion gives the closed graph over $K$ by its first projection, the graph
  equation, and recovery of the original first projection and map after base change.
  The last equality is exactly the commuting triangle over $W$ for the specified $\varphi$.
  The historical references and request for exposition have no independent mathematical
  assertion. The quoted Weil theorem is used at the point where the question obtains
  $\Gamma_0$ and $\varphi$.
-/

namespace OMA.S_mo_79998

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

noncomputable abbrev fieldMap (K L : Type u) [Field K] [Field L] [Algebra K L] :
    Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K) :=
  Spec.map (CommRingCat.ofHom (algebraMap K L))

noncomputable def fieldAut (K L : Type u) [Field K] [Field L] [Algebra K L]
    (s : L ≃ₐ[K] L) : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of L) :=
  Spec.map (CommRingCat.ofHom s.toRingHom)

noncomputable def galoisAction (K L : Type u) [Field K] [Field L] [Algebra K L]
    {X : Scheme.{u}} (x : X ⟶ Spec (CommRingCat.of K)) (s : L ≃ₐ[K] L) :
    pullback x (fieldMap K L) ⟶ pullback x (fieldMap K L) :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ fieldAut K L s) (by
    have hs : fieldAut K L s ≫ fieldMap K L = fieldMap K L := by
      rw [fieldAut, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 2
      ext t
      exact s.commutes t
    rw [Category.assoc, hs, pullback.condition])

def Equivariant (K L : Type u) [Field K] [Field L] [Algebra K L]
    {X Y : Scheme.{u}} (x : X ⟶ Spec (CommRingCat.of K)) (y : Y ⟶ Spec (CommRingCat.of K))
    (f : pullback x (fieldMap K L) ⟶ pullback y (fieldMap K L)) : Prop :=
  ∀ s : L ≃ₐ[K] L, galoisAction K L x s ≫ f = f ≫ galoisAction K L y s

noncomputable def baseChangeMap {S T X Y : Scheme.{u}} (b : T ⟶ S)
    (x : X ⟶ S) (y : Y ⟶ S) (f : X ⟶ Y) (hf : f ≫ y = x) :
    pullback x b ⟶ pullback y b :=
  pullback.lift (pullback.fst _ _ ≫ f) (pullback.snd _ _)
    (by rw [Category.assoc, hf, pullback.condition])

structure Model {S T X : Scheme.{u}} (b : T ⟶ S) (x : X ⟶ T) where
  scheme : Scheme.{u}
  map : scheme ⟶ S
  iso : pullback map b ≅ X
  iso_comp : iso.hom ≫ x = pullback.snd map b

def IsVariety {S X : Scheme.{u}} (x : X ⟶ S) : Prop :=
  IsIntegral X ∧ IsSeparated x ∧ LocallyOfFiniteType x ∧ QuasiCompact x

noncomputable def projectiveSpace (L : Type u) [Field L] (n : ℕ) : Scheme.{u} :=
  letI := MvPolynomial.gradedAlgebra (σ := Fin (n + 1)) (R := L)
  Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) L)

noncomputable def projectiveSpaceMap (L : Type u) [Field L] (n : ℕ) :
    projectiveSpace L n ⟶ Spec (CommRingCat.of L) :=
  letI := MvPolynomial.gradedAlgebra (σ := Fin (n + 1)) (R := L)
  Proj.toSpecZero _ ≫ Spec.map (CommRingCat.ofHom
    ((GradedRing.projZeroRingHom' (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) L)).comp
      MvPolynomial.C))

def IsProjective {L : Type u} [Field L] {X : Scheme.{u}}
    (x : X ⟶ Spec (CommRingCat.of L)) : Prop :=
  ∃ (n : ℕ) (i : X ⟶ projectiveSpace L n),
    IsClosedImmersion i ∧ i ≫ projectiveSpaceMap L n = x

theorem main : ∀ (K L : Type u) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (V W : Scheme.{u}) (v : V ⟶ Spec (CommRingCat.of L)) (w : W ⟶ Spec (CommRingCat.of L)),
    IsVariety v → IsVariety w → IsProjective v →
    ∀ (f : V ⟶ W), f ≫ w = v →
    ∀ (V₀ : Model (fieldMap K L) v) (W₀ : Model (fieldMap K L) w)
      (Γ₀ : Model (fieldMap K L) v),
    IsVariety V₀.map → IsVariety W₀.map → IsVariety Γ₀.map →
    Equivariant K L V₀.map W₀.map (V₀.iso.hom ≫ f ≫ W₀.iso.inv) →
    Equivariant K L Γ₀.map V₀.map (Γ₀.iso.hom ≫ V₀.iso.inv) →
    ∃ (j : Γ₀.scheme ⟶ pullback V₀.map W₀.map) (f₀ : V₀.scheme ⟶ W₀.scheme)
      (hf₀ : f₀ ≫ W₀.map = V₀.map)
      (h₁ : (j ≫ pullback.fst V₀.map W₀.map) ≫ V₀.map = Γ₀.map)
      (h₂ : (j ≫ pullback.snd V₀.map W₀.map) ≫ W₀.map = Γ₀.map),
      IsClosedImmersion j ∧ IsIso (j ≫ pullback.fst V₀.map W₀.map) ∧
      j ≫ pullback.snd V₀.map W₀.map = (j ≫ pullback.fst V₀.map W₀.map) ≫ f₀ ∧
      baseChangeMap (fieldMap K L) Γ₀.map V₀.map (j ≫ pullback.fst V₀.map W₀.map) h₁ ≫
          V₀.iso.hom = Γ₀.iso.hom ∧
      baseChangeMap (fieldMap K L) V₀.map W₀.map f₀ hf₀ ≫ W₀.iso.hom =
          V₀.iso.hom ≫ f ∧
      baseChangeMap (fieldMap K L) Γ₀.map W₀.map (j ≫ pullback.snd V₀.map W₀.map) h₂ ≫
          W₀.iso.hom = Γ₀.iso.hom ≫ f := by
  sorry

end OMA.S_mo_79998
