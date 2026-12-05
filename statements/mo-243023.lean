import Mathlib
/-! # Description of connecting maps of Derived functors
https://mathoverflow.net/questions/243023
-/
namespace OMA.S_mo_243023
open CategoryTheory CategoryTheory.Limits
universe u v
variable {C : Type u} [Category.{v} C] [Abelian C]
/-- Coordinates of augmented, termwise split injective resolutions. In the middle
resolution the off-diagonal entry of the differential is b. -/
structure Data (S : ShortComplex C) where
  I : ℕ → C
  K : ℕ → C
  d : ∀ n, I n ⟶ I (n+1)
  e : ∀ n, K n ⟶ K (n+1)
  a : S.X₁ ⟶ I 0
  c : S.X₃ ⟶ K 0
  lift : S.X₂ ⟶ I 0
  injI : ∀ n, Injective (I n)
  injK : ∀ n, Injective (K n)
  ma : Mono a
  mc : Mono c
  dd : ∀ n, d n ≫ d (n+1) = 0
  ee : ∀ n, e n ≫ e (n+1) = 0
  ad : a ≫ d 0 = 0
  ce : c ≫ e 0 = 0
  exI : ∀ n, (ShortComplex.mk _ _ (dd n)).Exact
  exK : ∀ n, (ShortComplex.mk _ _ (ee n)).Exact
  exA : (ShortComplex.mk _ _ ad).Exact
  exC : (ShortComplex.mk _ _ ce).Exact
  fl : S.f ≫ lift = a
  b : ∀ n, K n ⟶ I (n+1)
  aug : lift ≫ d 0 + S.g ≫ c ≫ b 0 = 0
  square : ∀ n, b n ≫ d (n+1) + e n ≫ b (n+1) = 0
/-- The two operators on cycles agree modulo boundaries. In split coordinates
lifting a cycle into the middle summand and differentiating gives F(b n). -/
theorem main : ∀ [EnoughInjectives C] (S : ShortComplex C) (_ : S.ShortExact) (D : Data S)
    (t : S.X₂ ⟶ D.I 0) (_ : S.f ≫ t = D.a)
    (p : ∀ n, D.K n ⟶ D.I (n+1)) (_ : S.g ≫ D.c ≫ p 0 = t ≫ D.d 0)
    (_ : ∀ n, p n ≫ D.d (n+1) = D.e n ≫ p (n+1))
    {E : Type u} [Category.{v} E] [Abelian E] (F : C ⥤ E) [F.Additive] [PreservesFiniteLimits F]
    (n : ℕ) (T : E) (z : T ⟶ F.obj (D.K n)), z ≫ F.map (D.e n) = 0 →
    ∃ w : T ⟶ F.obj (D.I n), z ≫ F.map (D.b n) - (-1 : ℤ)^(n+1) • (z ≫ F.map (p n)) = w ≫ F.map (D.d n) := by sorry
end OMA.S_mo_243023
