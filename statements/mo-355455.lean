import Mathlib

/-! # The Seiberg-Witten equations for forms
https://mathoverflow.net/questions/355455

`R` models the ring of smooth real functions on an oriented Riemannian
four-manifold, `E`, `F`, `H` its modules of one-, two-, and three-forms.
`G` models positive smooth functions and `A` nowhere-zero two-forms, so the
pointwise norm `n` is invertible there. `W` is the wedge, `d` is exterior
derivative, `C` is self-dual projection of exterior derivative, `P` is
self-dual projection, and `L u = du/u`. The theorem concerns gauge
invariants of solutions on a fixed Riemannian manifold.
-/
namespace OMA.S_mo_355455
variable {R E F H : Type*} [CommRing R] [AddCommGroup E] [Module R E] [AddCommGroup F] [Module R F] [AddCommGroup H] [Module R H]
def gaugePair (L : Rˣ → E) (u : Rˣ) (a : F) (t : E) : F × E := ((u : R) • a, t - L u)
def normalized (L : Rˣ → E) (n : F → Rˣ) (a : F) (t : E) : F × E := ((((n a)⁻¹ : Rˣ) : R) • a, t + L (n a))
def Sol (W : E →ₗ[R] F →ₗ[R] H) (d : F → H) (C : E →+ F) (P : F →ₗ[R] F) (n : F → Rˣ) (a : F) (t : E) : Prop := d a + W t a = 0 ∧ C t = (((n a)⁻¹ : Rˣ) : R) • P a

theorem main :
    ∀ (G : Subgroup Rˣ) (A : Set F) (W : E →ₗ[R] F →ₗ[R] H)
      (d : F → H) (C : E →+ F) (P : F →ₗ[R] F) (L : Rˣ → E)
      (n : F → Rˣ),
      (∀ u v, L (u * v) = L u + L v) →
      (∀ u, C (L u) = 0) →
      (∀ (u : Rˣ) a, d ((u : R) • a) = (u : R) • (d a + W (L u) a)) →
      (∀ a ∈ A, n a ∈ G) →
      (∀ u ∈ G, ∀ a ∈ A, (u : R) • a ∈ A ∧ n ((u : R) • a) = u * n a) →
      (∀ u ∈ G, ∀ a ∈ A, ∀ t,
        let b := gaugePair L u a t
        b.1 ∈ A ∧ (Sol W d C P n b.1 b.2 ↔ Sol W d C P n a t) ∧
          normalized L n b.1 b.2 = normalized L n a t) ∧
      (∀ a ∈ A, ∀ t,
        let b := normalized L n a t
        b.1 ∈ A ∧ n b.1 = 1 ∧ (Sol W d C P n b.1 b.2 ↔ Sol W d C P n a t)) ∧
      (∀ a ∈ A, ∀ b ∈ A, ∀ t s,
        normalized L n a t = normalized L n b s ↔
          ∃ u ∈ G, gaugePair L u a t = (b, s)) := by sorry
end OMA.S_mo_355455
