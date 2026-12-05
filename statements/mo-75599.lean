import Mathlib

/-!
# about the fppf-hom sheaf `Hom(X, G_a)`
Source: https://mathoverflow.net/questions/75599

We use the explicit affine descent presentation of the Hom sheaf in the
question. The character lattice of the norm-one torus is `ℤ` with sign
involution. For every commutative `ℚ`-algebra `R`, the splitting cover is
`R[i] = R[t]/(t²+1)`, and sections are additive maps from `ℤ` to `R[i]`
intertwining sign and conjugation. The theorem identifies this functor with
the additive-group functor, hence gives representability by `G_a`.
The isomorphism is prescribed by the imaginary coordinate of `f(1)`;
the last clause explicitly records compatibility with arbitrary base maps.
In particular its global sections are `ℚ`, not the trivial group.
-/
namespace OMA.S_mo_75599

abbrev Split (R : Type) [CommRing R] := QuadraticAlgebra R (-1) 0

def sections (R : Type) [CommRing R] : AddSubgroup (ℤ →+ Split R) where
  carrier := {f | ∀ n, star (f n) = f (-n)}
  zero_mem' := by simp
  add_mem' := by intro f g hf hg n; simp [hf n, hg n]
  neg_mem' := by intro f hf n; simp [hf n]

def baseMap {R S : Type} [CommRing R] [CommRing S]
    (φ : R →+* S) : Split R →+ Split S where
  toFun z := ⟨φ z.re, φ z.im⟩
  map_zero' := by ext <;> simp
  map_add' := by intro x y; ext <;> simp

def sectionsMap {R S : Type} [CommRing R] [CommRing S]
    (φ : R →+* S) : sections R →+ sections S where
  toFun f := ⟨(baseMap φ).comp f.1, by
    intro n
    change star (baseMap φ (f.1 n)) = baseMap φ (f.1 (-n))
    have hstar : baseMap φ (star (f.1 n)) = star (baseMap φ (f.1 n)) := by
      ext <;> simp [baseMap]
    rw [← hstar, f.2 n]⟩
  map_zero' := by apply Subtype.ext; ext <;> simp
  map_add' := by intro f g; apply Subtype.ext; ext <;> simp

/-- The descended Hom functor is represented by the additive group. -/
theorem main :
    (∀ (R : Type) [CommRing R] [Algebra ℚ R],
      ∃ e : sections R ≃+ R, ∀ f : sections R, e f = (f.1 1).im) ∧
    (∀ (R S : Type) [CommRing R] [CommRing S]
      [Algebra ℚ R] [Algebra ℚ S] (φ : R →ₐ[ℚ] S) (f : sections R),
      ((sectionsMap φ.toRingHom f).1 1).im = φ ((f.1 1).im)) := by
  sorry

end OMA.S_mo_75599
