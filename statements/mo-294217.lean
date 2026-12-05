import Mathlib

/-!
# Galois invariants in étale cohomology
Source: https://mathoverflow.net/questions/294217

The invariant subgroup of the inverse limit of an equivariant tower is
canonically the inverse limit of the invariant subgroups. For the source
question take A n = H^j(X̄, μ_{ℓ^n}), using the inverse-limit definition of
ℓ-adic cohomology and the Galois action on its finite-coefficient groups.
-/
namespace OMA.S_mo_294217

variable {G : Type*} [Group G] {A : ℕ → Type*} [∀ n, AddCommGroup (A n)]

def tower (f : ∀ n, A (n + 1) →+ A n) : AddSubgroup (∀ n, A n) where
  carrier := {x | ∀ n, f n (x (n + 1)) = x n}
  zero_mem' := by intro n; exact map_zero (f n)
  add_mem' := by
    intro x y hx hy n
    change f n (x (n + 1) + y (n + 1)) = x n + y n
    rw [map_add, hx n, hy n]
  neg_mem' := by
    intro x hx n
    change f n (-x (n + 1)) = -x n
    rw [map_neg, hx n]

def fixed (ρ : ∀ n, G →* AddMonoid.End (A n)) (n : ℕ) : AddSubgroup (A n) where
  carrier := {a | ∀ g, ρ n g a = a}
  zero_mem' := by intro g; exact map_zero (ρ n g)
  add_mem' := by
    intro a b ha hb g
    change ρ n g (a + b) = a + b
    rw [map_add, ha g, hb g]
  neg_mem' := by
    intro a ha g
    change ρ n g (-a) = -a
    rw [map_neg, ha g]

def fixedTower (f : ∀ n, A (n + 1) →+ A n)
    (ρ : ∀ n, G →* AddMonoid.End (A n)) : AddSubgroup (tower f) where
  carrier := {x | ∀ g, (fun n => ρ n g (x.val n)) = x.val}
  zero_mem' := by
    intro g
    funext n
    exact map_zero (ρ n g)
  add_mem' := by
    intro x y hx hy g
    funext n
    change ρ n g (x.val n + y.val n) = x.val n + y.val n
    rw [map_add, congrFun (hx g) n, congrFun (hy g) n]
  neg_mem' := by
    intro x hx g
    funext n
    change ρ n g (-x.val n) = -x.val n
    rw [map_neg, congrFun (hx g) n]

def restrictTransition (f : ∀ n, A (n + 1) →+ A n)
    (ρ : ∀ n, G →* AddMonoid.End (A n))
    (h : ∀ n g a, f n (ρ (n + 1) g a) = ρ n g (f n a))
    (n : ℕ) : fixed ρ (n + 1) →+ fixed ρ n where
  toFun x := ⟨f n x.val, fun g => (h n g x.val).symm.trans (congrArg (f n) (x.property g))⟩
  map_zero' := Subtype.ext (map_zero (f n))
  map_add' x y := Subtype.ext (map_add (f n) x.val y.val)

/-- The canonical comparison of inverse limits is an additive isomorphism. -/
theorem main :
    ∀ (f : ∀ n, A (n + 1) →+ A n)
      (ρ : ∀ n, G →* AddMonoid.End (A n))
      (h : ∀ n g a, f n (ρ (n + 1) g a) = ρ n g (f n a)),
      ∃ e : fixedTower f ρ ≃+ tower (A := fun n => ↥(fixed ρ n)) (restrictTransition f ρ h),
        ∀ (x : fixedTower f ρ) (n : ℕ),
          Subtype.val (Subtype.val (e x) n) = Subtype.val (Subtype.val x) n := by
  sorry

end OMA.S_mo_294217
