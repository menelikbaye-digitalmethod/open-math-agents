import Mathlib

/-! # Resolving quotient singularities without the quotient
Source: https://mathoverflow.net/questions/231753

Toric formulation of the fixed-locus blowup question, restricted to diagonal
cyclic quotients of affine three-space. Coordinates in the quotient lattice
are multiplied by the group order. A certified resolution is a succession of
interior star subdivisions with height-one rays, ending in unimodular cones.
-/
namespace OMA.S_mo_231753

abbrev V := ℤ × ℤ × ℤ
abbrev Cone := V × V × V

def ht (v : V) : ℤ := v.1 + v.2.1 + v.2.2

def det (a b c : V) : ℤ :=
  a.1 * (b.2.1*c.2.2-b.2.2*c.2.1) - a.2.1 * (b.1*c.2.2-b.2.2*c.1) + a.2.2 * (b.1*c.2.1-b.2.1*c.1)

def lat (r a b c : ℤ) (v : V) : Prop :=
  ∃ j : ℤ, r ∣ v.1-j*a ∧ r ∣ v.2.1-j*b ∧ r ∣ v.2.2-j*c

def scale (k : ℤ) (v : V) : V := (k*v.1,k*v.2.1,k*v.2.2)

def add (u v : V) : V := (u.1+v.1,u.2.1+v.2.1,u.2.2+v.2.2)

def initial (r : ℤ) : Cone := ((r,0,0),(0,r,0),(0,0,r))

inductive Resolves (r a b c : ℤ) : Cone → Prop
  | smooth (u v w : V) : (det u v w).natAbs = (r*r).natAbs → Resolves r a b c (u,v,w)
  | split (u v w p : V) (d i j k : ℤ) :
      0 < d → 0 < i → 0 < j → 0 < k →
      scale d p = add (scale i u) (add (scale j v) (scale k w)) →
      lat r a b c p → ht p = r →
      Resolves r a b c (p,v,w) → Resolves r a b c (u,p,w) →
      Resolves r a b c (u,v,p) → Resolves r a b c (u,v,w)

/-- For an isolated cyclic special-linear quotient, the reduced fixed locus is
    the origin. Its ordinary blowup adds the diagonal ray. Even if a crepant
    resolution exists, the primitive generator of this ray need not have
    height one, which is necessary for a crepant quotient of that blowup. -/
theorem main :
    ∀ (r a b c : ℤ), 1 < r → a + b + c = r →
      IsCoprime r a → IsCoprime r b → IsCoprime r c →
      Resolves r a b c (initial r) →
      ∃ t : ℤ, 0 < t ∧ lat r a b c (t,t,t) ∧ ht (t,t,t) = r := by
  sorry
end OMA.S_mo_231753
