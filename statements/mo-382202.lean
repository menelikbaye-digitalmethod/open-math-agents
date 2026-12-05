import Mathlib

/-! # Effaceing group cohomology of restricted representations
https://mathoverflow.net/questions/382202

A sufficient condition: the normal subgroup is finite. We express cohomology
using the homogeneous bar complex: cochains are diagonally equivariant, and
killing a class means that the image of its cocycle is a coboundary. -/
namespace OMA.S_mo_382202

universe u v w

def Equivariant {K : Type u} [Group K] {k : Type v} [Field k]
    {V : Type w} [AddCommGroup V] [Module k V]
    (ρ : Representation k K V) {r : ℕ} (f : (Fin r → K) → V) : Prop :=
  ∀ g x, f (fun i => g * x i) = ρ g (f x)

def differential {K : Type u} {V : Type w} [AddCommGroup V] {r : ℕ}
    (f : (Fin (r+1) → K) → V) (x : Fin (r+2) → K) : V :=
  ∑ i : Fin (r+2), (-1 : ℤ)^i.val • f (x ∘ i.succAbove)

theorem main :
    ∀ {k : Type v} [Field k] [CharZero k] {G : Type u} [Group G]
      (N : Subgroup G) [N.Normal] [Finite N] {V : Type w} [AddCommGroup V] [Module k V]
      [FiniteDimensional k V] (ρ : Representation k G V) (m : ℕ)
      (a : (Fin (m+2) → N) → V),
    Equivariant (ρ.comp N.subtype) a → differential a = 0 →
    ∃ (W : Type w) (_ : AddCommGroup W) (_ : Module k W) (_ : FiniteDimensional k W)
      (σ : Representation k G W) (j : V →ₗ[k] W), Function.Injective j ∧
      (∀ g v, j (ρ g v) = σ g (j v)) ∧
      ∃ b : (Fin (m+1) → N) → W, Equivariant (σ.comp N.subtype) b ∧
        ∀ x, differential b x = j (a x) := by sorry

end OMA.S_mo_382202
