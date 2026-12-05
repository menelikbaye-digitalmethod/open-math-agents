import Mathlib

/-!
# Homotopy equivalence of chain complexes from subcomplexes and quotient complexes

Let `C₁` be a chain complex over a field `k` (e.g. `ℂ`), `S₁ ⊆ C₁` a subcomplex, and
`Q₁ = C₁ / S₁` the quotient complex. Given chain homotopy equivalences `S₁ ≃ S₂` via
`(f₁, g₁)` and `Q₁ ≃ Q₂` via `(f₂, g₂)`:
1. There exists a chain complex `C₂` fitting into a short exact sequence
   `0 → S₂ → C₂ → Q₂ → 0` and a chain homotopy equivalence `(f, g) : C₁ ≃ C₂` such that
   `f` restricts to `f₁` on `S₁` and induces `f₂` on `Q₁` (and `g` restricts to `g₁` and
   induces `g₂`).
2. More generally, for any finite filtration `0 = F₀ C₁ ⊆ F₁ C₁ ⊆ ... ⊆ F_m C₁ = C₁` and
   chain homotopy equivalences `f_j : gr_j(C₁) ≃ G_j` on the associated graded pieces, there
   exist a filtered chain complex `(C₂, F₂)` and a filtered chain homotopy equivalence
   `(f, g) : C₁ ≃ C₂` whose associated graded maps agree with `f_j` (and `g_j`).

Source: https://mathoverflow.net/questions/456246
-/

namespace OMA.S_mo_456246

noncomputable section

universe u v

/-- A `ℤ`-graded chain complex over a field `k`. -/
structure ChainComplexData (k : Type u) [Field k] where
  V : ℤ → Type v
  [addCommGroup : ∀ n : ℤ, AddCommGroup (V n)]
  [module : ∀ n : ℤ, Module k (V n)]
  d : ∀ n : ℤ, V n →ₗ[k] V (n - 1)
  d_sq : ∀ (n : ℤ) (x : V n), d (n - 1) (d n x) = 0

instance {k : Type u} [Field k] (C : ChainComplexData.{u, v} k) (n : ℤ) :
    AddCommGroup (C.V n) :=
  C.addCommGroup n

instance {k : Type u} [Field k] (C : ChainComplexData.{u, v} k) (n : ℤ) :
    Module k (C.V n) :=
  C.module n

/-- Linear isomorphism casting along degree equality `a = b` in a chain complex. -/
def castV {k : Type*} [Field k] (C : ChainComplexData k) {a b : ℤ} (hab : a = b) :
    C.V a ≃ₗ[k] C.V b := by
  subst hab
  exact LinearEquiv.refl k _

/-- A chain map between `ℤ`-graded chain complexes over `k`. -/
structure ChainMap {k : Type*} [Field k] (C₁ C₂ : ChainComplexData k) where
  f : ∀ n : ℤ, C₁.V n →ₗ[k] C₂.V n
  comm : ∀ (n : ℤ) (x : C₁.V n), C₂.d n (f n x) = f (n - 1) (C₁.d n x)

/-- Composition of chain maps. -/
def ChainMap.comp {k : Type*} [Field k] {C₁ C₂ C₃ : ChainComplexData k}
    (g : ChainMap C₂ C₃) (f : ChainMap C₁ C₂) : ChainMap C₁ C₃ where
  f n := (g.f n).comp (f.f n)
  comm n x := by
    simp only [LinearMap.coe_comp, Function.comp_apply]
    rw [g.comm, f.comm]

/-- Identity chain map. -/
def ChainMap.id {k : Type*} [Field k] (C : ChainComplexData k) : ChainMap C C where
  f _ := LinearMap.id
  comm _ _ := rfl

/-- A chain homotopy `f - g = d ∘ h + h ∘ d`. -/
def IsChainHomotopy {k : Type*} [Field k] {C₁ C₂ : ChainComplexData k}
    (f g : ChainMap C₁ C₂) (h : ∀ n : ℤ, C₁.V n →ₗ[k] C₂.V (n + 1)) : Prop :=
  ∀ (n : ℤ) (x : C₁.V n),
    f.f n x - g.f n x =
      castV C₂ (by omega) (C₂.d (n + 1) (h n x)) +
        castV C₂ (by omega) (h (n - 1) (C₁.d n x))

/-- An isomorphism of chain complexes. -/
structure ChainIso {k : Type*} [Field k] (C₁ C₂ : ChainComplexData k) where
  toMap : ChainMap C₁ C₂
  invMap : ChainMap C₂ C₁
  left_inv : ∀ (n : ℤ) (x : C₁.V n), invMap.f n (toMap.f n x) = x
  right_inv : ∀ (n : ℤ) (y : C₂.V n), toMap.f n (invMap.f n y) = y

/-- A subcomplex of a chain complex `C`. -/
structure Subcomplex {k : Type*} [Field k] (C : ChainComplexData k) where
  S : ∀ n : ℤ, Submodule k (C.V n)
  closed : ∀ (n : ℤ) {x : C.V n}, x ∈ S n → C.d n x ∈ S (n - 1)

/-- The chain complex underlying a subcomplex. -/
def Subcomplex.toComplex {k : Type*} [Field k] {C : ChainComplexData k}
    (S : Subcomplex C) : ChainComplexData k where
  V n := S.S n
  d n :=
    { toFun := fun x => ⟨C.d n x.1, S.closed n x.2⟩
      map_add' := fun x y => Subtype.ext (map_add (C.d n) x.1 y.1)
      map_smul' := fun r x => Subtype.ext (map_smul (C.d n) r x.1) }
  d_sq n x := Subtype.ext (C.d_sq n x.1)

/-- Inclusion chain map `S → C`. -/
def Subcomplex.incl {k : Type*} [Field k] {C : ChainComplexData k}
    (S : Subcomplex C) : ChainMap S.toComplex C where
  f n := (S.S n).subtype
  comm _ _ := rfl

/-- The quotient chain complex `C / S`. -/
def Subcomplex.quot {k : Type*} [Field k] {C : ChainComplexData k}
    (S : Subcomplex C) : ChainComplexData k where
  V n := C.V n ⧸ S.S n
  d n := Submodule.mapQ (S.S n) (S.S (n - 1)) (C.d n) (fun x hx => S.closed n hx)
  d_sq n q := by
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective (S.S n) q
    change Submodule.mkQ (S.S (n - 1 - 1)) (C.d (n - 1) (C.d n x)) = 0
    rw [C.d_sq n x, map_zero]

/-- Quotient projection chain map `C → C / S`. -/
def Subcomplex.proj {k : Type*} [Field k] {C : ChainComplexData k}
    (S : Subcomplex C) : ChainMap C S.quot where
  f n := Submodule.mkQ (S.S n)
  comm _ _ := rfl

/-- A finite increasing filtration `0 = F₀ ⊆ F₁ ⊆ ... ⊆ F_m = C` of a chain complex. -/
structure FiniteFiltration {k : Type*} [Field k] (C : ChainComplexData k) (m : ℕ) where
  F : Fin (m + 1) → Subcomplex C
  bot_eq : ∀ n : ℤ, (F 0).S n = ⊥
  top_eq : ∀ n : ℤ, (F ⟨m, Nat.lt_succ_self m⟩).S n = ⊤
  mono : ∀ (j : Fin m) (n : ℤ), (F j.castSucc).S n ≤ (F j.succ).S n

/-- The `j`-th subcomplex `F_j` restricted as a subcomplex of `F_{j+1}`. -/
def FiniteFiltration.stepSub {k : Type*} [Field k] {C : ChainComplexData k} {m : ℕ}
    (fil : FiniteFiltration C m) (j : Fin m) :
    Subcomplex (fil.F j.succ).toComplex where
  S n := ((fil.F j.castSucc).S n).comap ((fil.F j.succ).S n).subtype
  closed n _ hx := (fil.F j.castSucc).closed n hx

/-- The `j`-th associated graded quotient complex `F_{j+1} / F_j`. -/
def FiniteFiltration.gr {k : Type*} [Field k] {C : ChainComplexData k} {m : ℕ}
    (fil : FiniteFiltration C m) (j : Fin m) : ChainComplexData k :=
  (fil.stepSub j).quot

theorem main :
    (∀ {k : Type u} [Field k]
      (C₁ : ChainComplexData.{u, v} k) (S₁ : Subcomplex C₁)
      (S₂ Q₂ : ChainComplexData.{u, v} k)
      (f₁ : ChainMap S₁.toComplex S₂) (g₁ : ChainMap S₂ S₁.toComplex)
      (h₁ : ∀ n : ℤ, S₁.toComplex.V n →ₗ[k] S₁.toComplex.V (n + 1))
      (k₁ : ∀ n : ℤ, S₂.V n →ₗ[k] S₂.V (n + 1))
      (f₂ : ChainMap S₁.quot Q₂) (g₂ : ChainMap Q₂ S₁.quot)
      (h₂ : ∀ n : ℤ, S₁.quot.V n →ₗ[k] S₁.quot.V (n + 1))
      (k₂ : ∀ n : ℤ, Q₂.V n →ₗ[k] Q₂.V (n + 1)),
      IsChainHomotopy (g₁.comp f₁) (ChainMap.id S₁.toComplex) h₁ →
      IsChainHomotopy (f₁.comp g₁) (ChainMap.id S₂) k₁ →
      IsChainHomotopy (g₂.comp f₂) (ChainMap.id S₁.quot) h₂ →
      IsChainHomotopy (f₂.comp g₂) (ChainMap.id Q₂) k₂ →
      ∃ (C₂ : ChainComplexData.{u, v} k) (S₂_sub : Subcomplex C₂)
        (eS : ChainIso S₂ S₂_sub.toComplex) (eQ : ChainIso S₂_sub.quot Q₂)
        (f : ChainMap C₁ C₂) (g : ChainMap C₂ C₁)
        (H : ∀ n : ℤ, C₁.V n →ₗ[k] C₁.V (n + 1))
        (K : ∀ n : ℤ, C₂.V n →ₗ[k] C₂.V (n + 1)),
        IsChainHomotopy (g.comp f) (ChainMap.id C₁) H ∧
        IsChainHomotopy (f.comp g) (ChainMap.id C₂) K ∧
        (∀ (n : ℤ) (s : S₁.toComplex.V n),
          f.f n (S₁.incl.f n s) = S₂_sub.incl.f n (eS.toMap.f n (f₁.f n s))) ∧
        (∀ (n : ℤ) (x : C₁.V n),
          eQ.toMap.f n (S₂_sub.proj.f n (f.f n x)) = f₂.f n (S₁.proj.f n x)) ∧
        (∀ (n : ℤ) (s' : S₂.V n),
          g.f n (S₂_sub.incl.f n (eS.toMap.f n s')) = S₁.incl.f n (g₁.f n s')) ∧
        (∀ (n : ℤ) (y : C₂.V n),
          S₁.proj.f n (g.f n y) = g₂.f n (eQ.toMap.f n (S₂_sub.proj.f n y)))) ∧
    (∀ {k : Type u} [Field k] {m : ℕ}
      (C₁ : ChainComplexData.{u, v} k) (fil₁ : FiniteFiltration C₁ m)
      (G : Fin m → ChainComplexData.{u, v} k)
      (f_gr : ∀ j : Fin m, ChainMap (fil₁.gr j) (G j))
      (g_gr : ∀ j : Fin m, ChainMap (G j) (fil₁.gr j))
      (h_gr : ∀ (j : Fin m) (n : ℤ), (fil₁.gr j).V n →ₗ[k] (fil₁.gr j).V (n + 1))
      (k_gr : ∀ (j : Fin m) (n : ℤ), (G j).V n →ₗ[k] (G j).V (n + 1)),
      (∀ j : Fin m, IsChainHomotopy ((g_gr j).comp (f_gr j)) (ChainMap.id (fil₁.gr j)) (h_gr j)) →
      (∀ j : Fin m, IsChainHomotopy ((f_gr j).comp (g_gr j)) (ChainMap.id (G j)) (k_gr j)) →
      ∃ (C₂ : ChainComplexData.{u, v} k) (fil₂ : FiniteFiltration C₂ m)
        (eGr : ∀ j : Fin m, ChainIso (G j) (fil₂.gr j))
        (f : ChainMap C₁ C₂) (g : ChainMap C₂ C₁)
        (H : ∀ n : ℤ, C₁.V n →ₗ[k] C₁.V (n + 1))
        (K : ∀ n : ℤ, C₂.V n →ₗ[k] C₂.V (n + 1)),
        IsChainHomotopy (g.comp f) (ChainMap.id C₁) H ∧
        IsChainHomotopy (f.comp g) (ChainMap.id C₂) K ∧
        (∀ (j : Fin (m + 1)) (n : ℤ) (x : C₁.V n),
          x ∈ (fil₁.F j).S n → f.f n x ∈ (fil₂.F j).S n) ∧
        (∀ (j : Fin (m + 1)) (n : ℤ) (y : C₂.V n),
          y ∈ (fil₂.F j).S n → g.f n y ∈ (fil₁.F j).S n) ∧
        (∀ (j : Fin (m + 1)) (n : ℤ) (x : C₁.V n),
          x ∈ (fil₁.F j).S n → H n x ∈ (fil₁.F j).S (n + 1)) ∧
        (∀ (j : Fin (m + 1)) (n : ℤ) (y : C₂.V n),
          y ∈ (fil₂.F j).S n → K n y ∈ (fil₂.F j).S (n + 1)) ∧
        (∀ (j : Fin m) (n : ℤ) (x : (fil₁.F j.succ).toComplex.V n)
          (hx : f.f n x.1 ∈ (fil₂.F j.succ).S n),
          (fil₂.stepSub j).proj.f n ⟨f.f n x.1, hx⟩ =
            (eGr j).toMap.f n ((f_gr j).f n ((fil₁.stepSub j).proj.f n x))) ∧
        (∀ (j : Fin m) (n : ℤ) (y : (fil₂.F j.succ).toComplex.V n)
          (hy : g.f n y.1 ∈ (fil₁.F j.succ).S n),
          (fil₁.stepSub j).proj.f n ⟨g.f n y.1, hy⟩ =
            (g_gr j).f n ((eGr j).invMap.f n ((fil₂.stepSub j).proj.f n y)))) := by
  sorry

end

end OMA.S_mo_456246
