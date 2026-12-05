import Mathlib

/-! Source: https://mathoverflow.net/questions/477765 . A sufficient condition on the
automorphism action: there are at most [G:H] distinct images of H. Meeting all A-orbits
means that every element of G is an image of an element of H under some a in A. -/
namespace OMA.S_mo_477765

theorem main : ∀ (G : Type) [Group G] [Finite G] (A : Subgroup (MulAut G)) (H : Subgroup G),
    (∀ x : G, ∃ (a : A) (h : H), a.val h.val = x) →
    Nat.card {K : Subgroup G // ∃ a : A, H.map a.val.toMonoidHom = K} ≤ H.index → H = ⊤ := by
  sorry

end OMA.S_mo_477765
