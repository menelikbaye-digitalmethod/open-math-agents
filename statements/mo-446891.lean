import Mathlib

/-!
# Fixed and anti-fixed parts of a finite abelian group

Source: https://mathoverflow.net/questions/446891
Credit: @marcusbuffett

For an involutive automorphism of a finite abelian group in additive notation,
the fixed and anti-fixed subgroups give a decomposition up to groups killed
by two. The sum contains all doubles, and its presentation as a quotient of
the direct product identifies the two copies of the common subgroup.
-/

namespace OMA.S_mo_446891

def fixed {G : Type} [AddCommGroup G] (σ : G ≃+ G) : AddSubgroup G :=
  (σ.toAddMonoidHom - AddMonoidHom.id G).ker

def antiFixed {G : Type} [AddCommGroup G] (σ : G ≃+ G) : AddSubgroup G :=
  (σ.toAddMonoidHom + AddMonoidHom.id G).ker

def addition {G : Type} [AddCommGroup G] (σ : G ≃+ G) :
    fixed σ × antiFixed σ →+ G :=
  (fixed σ).subtype.coprod (antiFixed σ).subtype

theorem main : ∀ (G : Type) [AddCommGroup G] [Finite G] (σ : G ≃+ G),
    Function.Involutive σ →
    let F := fixed σ
    let A := antiFixed σ
    let m := addition σ
    m.range = F ⊔ A ∧
    (∀ x : G, x + x ∈ m.range) ∧
    (∀ x : G, x ∈ F ⊓ A → x + x = 0) ∧
    (∀ z : F × A, z ∈ m.ker ↔ (z.1 : G) = -(z.2 : G)) ∧
    Nonempty ((F × A) ⧸ m.ker ≃+ m.range) := by sorry

end OMA.S_mo_446891
