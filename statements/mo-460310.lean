import Mathlib

/-! # Differentials in the Atiyah--Hirzebruch spectral sequence for a bounded generalized cohomology theory
Source: https://mathoverflow.net/questions/460310

We formalize the exact-couple calculation behind the answer.  In one
cohomological bidegree, `incl`, `proj`, and `k₀` are the first Postnikov
fiber, truncation, and connecting maps, while `forget` and `k₁` are the next
truncation and connecting maps.  Exactness says that a representative of the
third differential is obtained by lifting through `proj` and applying `k₁`.
The result is well-defined only modulo the image of `k₁ ∘ incl`; this is the
usual indeterminacy.  The graph formula and the last equivalence also record
that the full second k-invariant (not only its restriction) controls the
third differential and its survival criterion.
-/
namespace OMA.S_mo_460310

theorem main :
    ∀ (B T A U V C : Type*) [AddCommGroup B] [AddCommGroup T]
      [AddCommGroup A] [AddCommGroup U] [AddCommGroup V] [AddCommGroup C]
      (incl : B →+ T) (proj : T →+ A) (k₀ : A →+ U)
      (forget : V →+ T) (k₁ : T →+ C),
      Function.Exact incl proj → Function.Exact proj k₀ →
      Function.Exact forget k₁ →
      ∃! d₃ : k₀.ker →+ C ⧸ (k₁.comp incl).range,
        (∀ (x : k₀.ker) (c : C),
          d₃ x = (c : C ⧸ (k₁.comp incl).range) ↔
            ∃ t, proj t = x.val ∧ k₁ t = c) ∧
        (∀ x : k₀.ker, d₃ x = 0 ↔
          ∃ v, proj (forget v) = x.val) := by sorry

end OMA.S_mo_460310
