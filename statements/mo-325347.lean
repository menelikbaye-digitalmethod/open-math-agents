import Mathlib

/-! # Conjugacy in metaplectic groups
https://mathoverflow.net/questions/325347

We work uniformly for central sign covers, in particular for Gelbart's cover of
GL(2,F). The section `s` gives the cocycle `c`; the two lifts are specified
by their base points `a,b` and their signs `e,f`. Fix any base conjugator `t`.
-/
namespace OMA.S_mo_325347

theorem main : ∀ {G E : Type*} [Group G] [Group E]
    (p : E →* G) (i : ℤˣ →* E), Function.Injective i →
    (∀ x, p x = 1 ↔ ∃ v, i v = x) →
    (∀ v (x : E), i v * x = x * i v) →
    ∀ (s : G → E), (∀ x, p (s x) = x) →
    ∀ (c : G → G → ℤˣ), (∀ x y, s x * s y = i (c x y) * s (x*y)) →
    ∀ (a b t : G) (e f : ℤˣ), t*a = b*t →
    (IsConj (i e * s a) (i f * s b) ↔
      ∃ h : G, h*a = a*h ∧
        f = e * (c t a / c b t) * (c h a / c a h)) := by sorry

end OMA.S_mo_325347
