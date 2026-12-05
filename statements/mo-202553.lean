import Mathlib

/-!
# Scheme-theoretic closure of an intersection with matching boundary restrictions

MathOverflow question 202553
https://mathoverflow.net/questions/202553

In an affine normal variety, let the closed boundary be defined by the ideal D.
On each distinguished open where s in D is invertible, membership in the extended
ideal I is witnessed by multiplication by a power of s. Contracting from those
opens gives the defining ideal of the scheme-theoretic closure. Intersection with
the closed boundary is expressed by adding D.
-/

namespace OMA.S_mo_202553

def closureIdeal {R : Type*} [CommRing R] (D I : Ideal R) : Ideal R where
  carrier := {f | ∀ s ∈ D, ∃ n : ℕ, s ^ n * f ∈ I}
  zero_mem' := fun s _ => ⟨0, by simp⟩
  add_mem' := by
    intro f g hf hg s hs
    obtain ⟨m, hm⟩ := hf s hs
    obtain ⟨n, hn⟩ := hg s hs
    refine ⟨m + n, ?_⟩
    convert I.add_mem (I.mul_mem_left (s ^ n) hm) (I.mul_mem_left (s ^ m) hn) using 1
    rw [pow_add]
    ring
  smul_mem' := by
    intro a f hf s hs
    obtain ⟨n, hn⟩ := hf s hs
    exact ⟨n, by simpa only [smul_eq_mul, mul_left_comm (s ^ n)] using I.mul_mem_left a hn⟩

theorem main :
    ∀ (k R ι : Type) [Field k] [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
      [Algebra k R] [Algebra.FiniteType k R] (D : Ideal R) (H : ι → Ideal R),
      (∀ i, closureIdeal D (⨆ j, H j) ⊔ D = closureIdeal D (H i) ⊔ D) →
      closureIdeal D (⨆ i, H i) = ⨆ i, closureIdeal D (H i) := by
  sorry

end OMA.S_mo_202553
