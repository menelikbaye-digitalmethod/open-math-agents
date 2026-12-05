import Mathlib
/-! # Torsors for nonabelian groups and maps to contracted products
https://mathoverflow.net/questions/396178

We work in the topos of H-sets, for an arbitrary group H and a constant
structure group G. The H-actions encode descent; no invariant point of P
is assumed. A right action is written explicitly in postfix argument order.
-/
namespace OMA.S_mo_396178
universe u
structure Context (H G X P : Type u) [Group H] [Group G] [MulAction H X]
    [MulAction H P] [MulAction G P] where
  r : X → G → X
  one : ∀ x, r x 1 = x
  mul : ∀ x g k, r (r x g) k = r x (g*k)
  hr : ∀ (h : H) x g, h • r x g = r (h • x) g
  hp : ∀ (h : H) (g : G) (p : P), h • (g • p) = g • (h • p)
  inhabitedP : Nonempty P
  principal : ∀ p p' : P, ∃! g : G, g • p = p'
variable {H G X P T : Type u} [Group H] [Group G] [MulAction H X] [MulAction H P]
  [MulAction G P] [MulAction H T]
def OrbitRel (c : Context H G X P) (a b : X × P) : Prop :=
  ∃ g : G, b.1 = c.r a.1 g⁻¹ ∧ b.2 = g • a.2
abbrev Twist (c : Context H G X P) := Quot (OrbitRel c)
def shift (c : Context H G X P) (h : H) : Twist c → Twist c :=
  Quot.map (fun a : X × P => (h • a.1, h • a.2)) (by
    intro a b ⟨g,hx,hp⟩
    exact ⟨g, by simpa only [hx] using c.hr h a.1 g⁻¹, by simpa only [hp] using c.hp h g a.2⟩)
structure Datum (c : Context H G X P) (T : Type u) [MulAction H T] where
  Q : Type u
  ha : MulAction H Q
  ga : MulAction G Q
  base : Q → T
  x : Q → X
  p : Q → P
  comm : ∀ (h : H) (g : G) (q : Q), h • (g • q) = g • (h • q)
  bh : ∀ (h : H) q, base (h • q) = h • base q
  xh : ∀ (h : H) q, x (h • q) = h • x q
  ph : ∀ (h : H) q, p (h • q) = h • p q
  bg : ∀ (g : G) q, base (g • q) = base q
  xg : ∀ (g : G) q, x (g • q) = c.r (x q) g⁻¹
  pg : ∀ (g : G) q, p (g • q) = g • p q
  cover : Function.Surjective base
  principal : ∀ q q', base q = base q' → ∃! g : G, g • q = q'
def Represents {c : Context H G X P} (d : Datum c T) (f : T → Twist c) : Prop :=
  ∀ q, f (d.base q) = Quot.mk _ (d.x q, d.p q)
def Isomorphic {c : Context H G X P} (a b : Datum c T) : Prop :=
  letI := a.ha; letI := b.ha; letI := a.ga; letI := b.ga
  ∃ e : a.Q ≃ b.Q, (∀ (h : H) q, e (h • q) = h • e q) ∧
    (∀ (g : G) q, e (g • q) = g • e q) ∧ ∀ q,
      b.base (e q) = a.base q ∧ b.x (e q) = a.x q ∧ b.p (e q) = a.p q
theorem main : ∀ (H G X P T : Type u) [Group H] [Group G] [MulAction H X]
    [MulAction H P] [MulAction G P] [MulAction H T] (c : Context H G X P),
    (∀ d : Datum c T, ∃! f : T → Twist c, (∀ (h : H) t, f (h • t) = shift c h (f t)) ∧ Represents d f) ∧
    (∀ f : T → Twist c, (∀ (h : H) t, f (h • t) = shift c h (f t)) → ∃ d : Datum c T, Represents d f) ∧
    (∀ (a b : Datum c T) (f : T → Twist c), Represents a f → Represents b f → Isomorphic a b) := by sorry
end OMA.S_mo_396178
