import Mathlib

/-! # Iterated Tangent Category Construction
https://mathoverflow.net/questions/131399 -/

namespace OMA.S_mo_131399
universe u

/-- The fiber product of a module over a base module with itself. -/
def fibers {R : Type u} [Ring R] {E B : Type u} [AddCommGroup E] [Module R E]
    [AddCommGroup B] [Module R B] (p : E →ₗ[R] B) : Submodule R (E × E) :=
  LinearMap.ker ((p.comp (LinearMap.fst R E E)) - (p.comp (LinearMap.snd R E E)))

/-- An abelian group object in modules over `B`, with its structure maps written as
linear maps. The laws below are the ordinary fiberwise group laws. -/
structure FiberGroup {R : Type u} [Ring R] {E B : Type u} [AddCommGroup E] [Module R E]
    [AddCommGroup B] [Module R B] (p : E →ₗ[R] B) where
  zero : B →ₗ[R] E
  add : fibers p →ₗ[R] E
  neg : E →ₗ[R] E
  over_zero : ∀ b, p (zero b) = b
  over_add : ∀ t, p (add t) = p t.val.1
  over_neg : ∀ x, p (neg x) = p x
  left_unit : ∀ x, add ⟨(zero (p x), x), by simpa [fibers] using sub_eq_zero.mpr (over_zero (p x))⟩ = x
  right_unit : ∀ x, add ⟨(x, zero (p x)), by simpa [fibers] using sub_eq_zero.mpr (over_zero (p x)).symm⟩ = x
  assoc : ∀ (t v : fibers p) (h : t.val.2 = v.val.1),
    add ⟨(add t, v.val.2), by
      have ht : p t.val.1 = p t.val.2 := sub_eq_zero.mp t.property
      have hv : p v.val.1 = p v.val.2 := sub_eq_zero.mp v.property
      exact sub_eq_zero.mpr ((over_add t).trans (ht.trans ((congrArg p h).trans hv)))⟩ =
    add ⟨(t.val.1, add v), by
      have ht : p t.val.1 = p t.val.2 := sub_eq_zero.mp t.property
      exact sub_eq_zero.mpr (ht.trans ((congrArg p h).trans (over_add v).symm))⟩
  comm : ∀ t, add ⟨(t.val.2, t.val.1), sub_eq_zero.mpr (sub_eq_zero.mp t.property).symm⟩ = add t
  inverse : ∀ x, add ⟨(x, neg x), sub_eq_zero.mpr (over_neg x).symm⟩ = zero (p x)

/-- The module of compatible sequences in a countable tower. -/
def compatible {R : Type u} [Ring R] {E : ℕ → Type u} [∀ n, AddCommGroup (E n)]
    [∀ n, Module R (E n)] (p : ∀ n, E (n+1) →ₗ[R] E n) : Submodule R (∀ n, E n) where
  carrier := {x | ∀ n, p n (x (n+1)) = x n}
  zero_mem' := by intro n; exact map_zero (p n)
  add_mem' := by
    intro x y hx hy n
    change p n (x (n+1) + y (n+1)) = x n + y n
    rw [map_add, hx n, hy n]
  smul_mem' := by
    intro r x hx n
    change p n (r • x (n+1)) = r • x n
    rw [map_smul, hx n]

/-- Starting with the known first tangent category (`R`-modules), each further tangent
category at any base module is described by kernel coordinates. This includes the
base module `R` corresponding to the dual numbers. Maps preserving the projection
and section preserve the displayed fiberwise operations automatically. At countable
length, the inverse limit of a tower of these split projections is a product. -/
theorem main :
  ∀ (R : Type u) [CommRing R],
  (∀ (E B : Type u) [AddCommGroup E] [Module R E] [AddCommGroup B] [Module R B]
    (p : E →ₗ[R] B),
    (∀ g : FiberGroup p,
      (∀ t, g.add t = t.val.1 + t.val.2 - g.zero (p t.val.1)) ∧
      (∀ x, g.neg x = g.zero (p x) + g.zero (p x) - x)) ∧
    ∀ (s : B →ₗ[R] E), (∀ b, p (s b) = b) →
      (∃ g : FiberGroup p, g.zero = s) ∧
      ∃ e : E ≃ₗ[R] B × LinearMap.ker p,
        (∀ x, (e x).1 = p x) ∧ (∀ b, e (s b) = (b, 0))) ∧
  (∀ (K L B : Type u) [AddCommGroup K] [Module R K] [AddCommGroup L] [Module R L]
    [AddCommGroup B] [Module R B],
    ∃ e : (K →ₗ[R] L) ≃
      {f : (B × K) →ₗ[R] (B × L) // (∀ x, (f x).1 = x.1) ∧ (∀ b, f (b, 0) = (b, 0))},
      ∀ f x, (e f).val x = (x.1, f x.2)) ∧
  (∀ (E : ℕ → Type u) [∀ n, AddCommGroup (E n)] [∀ n, Module R (E n)]
    (p : ∀ n, E (n+1) →ₗ[R] E n) (s : ∀ n, E n →ₗ[R] E (n+1)),
    (∀ n x, p n (s n x) = x) →
    ∃ e : (compatible p) ≃ₗ[R] (E 0 × (∀ n, LinearMap.ker (p n))),
      ∀ x, (e x).1 = x.val 0 ∧ ∀ n, ((e x).2 n).val = x.val (n+1) - s n (x.val n)) := by sorry
end OMA.S_mo_131399
