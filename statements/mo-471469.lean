import Mathlib
/-! # The cone of the c-identity has zero cohomology
Source: https://mathoverflow.net/questions/471469

Objectwise and degreewise formulation. A,B,C,D are four successive graded
Hom spaces. p,q,r are unary operations and f,g are composition with the
closed c-identity. The cocycle identity gives hc; the c-identity acts on
cohomology by the sign scalars s,t, expressed by hf,hg. Exactness of the
cone is expressed as every unary cycle being a unary boundary.
-/
namespace OMA.S_mo_471469
 theorem main : ∀ {K A B C D : Type*} [Field K]
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    [AddCommGroup C] [Module K C] [AddCommGroup D] [Module K D]
    (p : A →ₗ[K] B) (q : B →ₗ[K] C) (r : C →ₗ[K] D)
    (f : B →ₗ[K] B) (g : C →ₗ[K] C)
    (hp : ∀ a, q (p a) = 0) (hq : ∀ b, r (q b) = 0)
    (hc : ∀ b, q (f b) + g (q b) = 0)
    (s t : K) (hs : s ≠ 0) (ht : t ≠ 0)
    (hf : ∀ b, q b = 0 → ∃ a, f b = s • b + p a)
    (hg : ∀ x, r x = 0 → ∃ b, g x = t • x + q b),
    ∀ (x : C) (y : B), (r x = 0 ∧ q y + g x = 0) ↔
      ∃ (u : B) (v : A), q u = x ∧ p v + f u = y := by sorry
end OMA.S_mo_471469
