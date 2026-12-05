import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.AlgebraicTopology.SimplexCategory.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Order.Hom.Set
import Mathlib.Order.Preorder.Finite
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Localization.Module

/-!
# Inverting x can fail to preserve a split derived totalization

Take R = C[x] and M_n = R/(x^(n+1)). The cosimplicial cochain complex has
in bidegree (m,-n) one copy of M_n per monotone surjection [m] → [n],
and zero internal differential. Precomposition gives the coface and
codegeneracy maps and assigns zero when a composite is nonsurjective.
The normalized components are the common kernels of codegeneracies
into smaller degrees. This is equivalent to taking the elementary
codegeneracies since they generate all ordinal surjections.

For this explicit diagram the product total complex has only degree
zero. Product totalization of the normalized bicomplex computes the
homotopy limit in derived modules. Restriction to the principal open
is flat localization at x. It kills each cosimplicial degree, so the
localized diagram is split, and preserves a nonzero element of the
totalization. The Lean statement gives the coordinate calculation for
the maps and the two localization conclusions.

Question: Peng Zhou.
Source: https://mathoverflow.net/questions/443459
Formalization: Maurizio Parton with Codex.
-/

open CategoryTheory Function Polynomial

namespace OMA.S_mo_443459

noncomputable section

abbrev Ordinal (m : ℕ) := Fin (m + 1)
abbrev Surjection (m n : ℕ) := {u : Ordinal m →o Ordinal n // Surjective u}

def identity (n : ℕ) : Surjection n n := ⟨OrderHom.id, surjective_id⟩

noncomputable def coface {m l n : ℕ} {M : Type*} [Zero M]
    (f : Ordinal m →o Ordinal l) (v : Surjection m n → M) : Surjection l n → M := by
  classical
  exact fun a ↦ if h : Surjective (a.val.comp f) then v ⟨a.val.comp f, h⟩ else 0

def normalized {m n : ℕ} {M : Type*} [Zero M] (v : Surjection m n → M) : Prop :=
  ∀ l < m, ∀ q : Surjection m l, coface q.val v = 0

abbrev R := ℂ[X]

def truncationIdeal (n : ℕ) : Ideal R := Ideal.span {X ^ (n + 1)}

abbrev Truncation (n : ℕ) := R ⧸ truncationIdeal n

noncomputable def cofaceLinear {m l n : ℕ} (f : Ordinal m →o Ordinal l) :
    (Surjection m n → Truncation n) →ₗ[R] (Surjection l n → Truncation n) where
  toFun := coface f
  map_add' v w := by
    classical
    funext a
    by_cases h : Surjective (a.val.comp f)
    · simp only [coface, dif_pos h, Pi.add_apply]
    · simp only [Pi.add_apply, coface, dif_neg h, add_zero]
  map_smul' c v := by
    classical
    funext a
    by_cases h : Surjective (a.val.comp f)
    · simp only [coface, dif_pos h, Pi.smul_apply, RingHom.id_apply]
    · simp only [Pi.smul_apply, coface, dif_neg h, smul_zero]

def normalizedSubmodule (m n : ℕ) : Submodule R (Surjection m n → Truncation n) where
  carrier := {v | normalized v}
  zero_mem' := by
    intro l hl q
    exact (cofaceLinear q.val).map_zero
  add_mem' := by
    intro v w hv hw l hl q
    change (cofaceLinear q.val) (v+w) = 0
    rw [map_add]
    change coface q.val v + coface q.val w = 0
    rw [hv l hl q, hw l hl q, zero_add]
  smul_mem' := by
    intro c v hv l hl q
    change (cofaceLinear q.val) (c • v) = 0
    rw [map_smul]
    change c • coface q.val v = 0
    rw [hv l hl q, smul_zero]

abbrev Bidegree (d : ℤ) := {q : ℕ × ℕ // (q.1 : ℤ) - (q.2 : ℤ) = d}

abbrev productTotal (d : ℤ) :=
  (q : Bidegree d) → normalizedSubmodule q.val.1 q.val.2

theorem main :
    (∀ m n (v : Surjection m n → Truncation n),
      coface (OrderHom.id : Ordinal m →o Ordinal m) v = v) ∧
    (∀ m l r n (f : Ordinal m →o Ordinal l) (g : Ordinal l →o Ordinal r)
      (v : Surjection m n → Truncation n), coface g (coface f v) = coface (g.comp f) v) ∧
    (∀ m (v : (n : ℕ) → Surjection m n → Truncation n),
      LocalizedModule.mk (S := Submonoid.powers (X : R)) v 1 = 0) ∧
    (∀ d : ℤ, d ≠ 0 → ∀ v : productTotal d, v = 0) ∧
    ∃ v : productTotal 0, LocalizedModule.mk (S := Submonoid.powers (X : R)) v 1 ≠ 0 := by
  sorry

end

end OMA.S_mo_443459
