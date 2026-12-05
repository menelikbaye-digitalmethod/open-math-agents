import Mathlib
/-! # Quasi-inverse and homotopy invariance of Shapiro's lemma map
https://mathoverflow.net/questions/261797

Use homogeneous bar coordinates: in degree n a list has n+1 vertices.
Evaluation at 1 identifies G-equivariant coinduced-valued homogeneous cochains
with H-equivariant scalar functions on G-tuples (recover the value at x by
left translating the tuple by x⁻¹). Shapiro is then vertexwise inclusion pullback.
We package degrees as functions on lists; adjacent repetitions are degeneracies.
-/
namespace OMA.S_mo_261797
variable {X Y A : Type*}
def pull (f : X → Y) (c : List Y → A) (l : List X) := c (l.map f)
def diff [AddCommGroup A] (c : List X → A) : List X → A
  | [] => 0
  | x :: l => c l - diff (fun t => c (x :: t)) l
def prism [AddCommGroup A] (f : X → X) (c : List X → A) : List X → A
  | [] => 0
  | x :: l => c (f x :: x :: l) - prism f (fun t => c (f x :: t)) l
def Normal [Zero A] (c : List X → A) := ∀ (s : List X) (x : X) (t : List X), c (s ++ x :: x :: t) = 0
def EquivC {H : Type*} [Group H] [MulAction H X] [MulAction H A] (c : List X → A) := ∀ (h : H) (l : List X), c (l.map (h • ·)) = h • c l

theorem main : ∀ (G : Type*) [Group G] [Finite G] (H : Subgroup G) (k : Type*) [Field k] [IsAlgClosed k] [CharZero k] [DistribMulAction H (Additive kˣ)],
  ∃ r : G → H, (∀ h : H, r h = h) ∧ (∀ (h : H) (x : G), r (h • x) = h * r x) ∧
    (∀ c : List H → Additive kˣ, pull (Subtype.val : H → G) (pull r c) = c ∧ diff (pull r c) = pull r (diff c) ∧ (Normal c → Normal (pull r c)) ∧ (EquivC (H := H) c → EquivC (H := H) (pull r c))) ∧
    (∀ c : List G → Additive kˣ, let p := prism (fun x => (r x : G));
      (Normal c → Normal (p c)) ∧ (EquivC (H := H) c → EquivC (H := H) (p c)) ∧
      ∀ l, diff (p c) l + p (diff c) l = c l - pull r (pull Subtype.val c) l) := by sorry
end OMA.S_mo_261797
