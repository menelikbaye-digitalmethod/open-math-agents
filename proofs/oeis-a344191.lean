import OMAStatements.S_oeis_a344191
import Mathlib.Combinatorics.Enumerative.Catalan.Tree
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod


open Finset
open scoped BigOperators

namespace CombCatalan

def rightSpine : BinaryTree Unit → ℕ
  | .nil => 0
  | .node _ _ r => rightSpine r + 1

def graft : BinaryTree Unit → BinaryTree Unit → BinaryTree Unit
  | .nil, s => s
  | .node _ l r, s => .node () l (graft r s)

def cut : BinaryTree Unit → ℕ → BinaryTree Unit × BinaryTree Unit
  | t, 0 => (.nil,t)
  | .nil, _ + 1 => (.nil,.nil)
  | .node _ l r, k + 1 => let (a,b) := cut r k; (.node () l a,b)

theorem graft_nodes (t s : BinaryTree Unit) :
    (graft t s).numNodes = t.numNodes + s.numNodes := by
  induction t with
  | nil => simp [graft]
  | node x l r hl hr => simp [graft, hr]; omega

theorem graft_spine (t s : BinaryTree Unit) :
    rightSpine (graft t s) = rightSpine t + rightSpine s := by
  induction t with
  | nil => simp [graft, rightSpine]
  | node x l r hl hr => simp [graft, rightSpine, hr]; omega

theorem cut_graft (t s : BinaryTree Unit) :
    cut (graft t s) (rightSpine t) = (t,s) := by
  induction t with
  | nil => simp [graft, rightSpine, cut]
  | node x l r hl hr => cases x; simp [graft, rightSpine, cut, hr]

theorem cut_valid (t : BinaryTree Unit) (j : ℕ) (hj : j ≤ rightSpine t) :
    graft (cut t j).1 (cut t j).2 = t ∧ rightSpine (cut t j).1 = j := by
  induction t generalizing j with
  | nil =>
      have : j = 0 := Nat.eq_zero_of_le_zero hj
      subst j
      exact ⟨rfl,rfl⟩
  | node x l r hl hr =>
      cases x
      cases j with
      | zero => exact ⟨rfl,rfl⟩
      | succ j =>
          have h := hr j (by simp [rightSpine] at hj; omega)
          simp only [cut, graft, rightSpine] at *
          cases hc : cut r j with
          | mk a b => simp [hc] at h ⊢; exact h

theorem spine_le_nodes (t : BinaryTree Unit) : rightSpine t ≤ t.numNodes := by
  induction t with
  | nil => exact Nat.le_refl _
  | node x l r hl hr => simp [rightSpine]; omega

def toTree (n : ℕ)
    (p : Σ t : ↥(BinaryTree.treesOfNumNodesEq n), Fin (rightSpine t.val + 1)) :
    ↥(BinaryTree.treesOfNumNodesEq (n+1)) := by
  obtain ⟨⟨t,ht⟩,⟨j,hj⟩⟩ := p
  have h := (cut_valid t j (Nat.le_of_lt_succ hj)).1
  have hn := graft_nodes (cut t j).1 (cut t j).2
  rw [h] at hn
  exact ⟨.node () (cut t j).1 (cut t j).2, by simpa [← hn] using ht⟩

def fromTree (n : ℕ) (p : ↥(BinaryTree.treesOfNumNodesEq (n+1))) :
    Σ t : ↥(BinaryTree.treesOfNumNodesEq n), Fin (rightSpine t.val + 1) := by
  obtain ⟨t,ht⟩ := p
  cases t with
  | nil => simp at ht
  | node x l r =>
      exact ⟨⟨graft l r, by simpa [graft_nodes] using ht⟩,
        ⟨rightSpine l, by rw [graft_spine]; omega⟩⟩

def markedEquiv (n : ℕ) :
    (Σ t : ↥(BinaryTree.treesOfNumNodesEq n), Fin (rightSpine t.val + 1)) ≃
      ↥(BinaryTree.treesOfNumNodesEq (n+1)) where
  toFun := toTree n
  invFun := fromTree n
  left_inv := by
    rintro ⟨⟨t,ht⟩,⟨j,hj⟩⟩
    have h := cut_valid t j (Nat.le_of_lt_succ hj)
    apply Sigma.ext
    · exact Subtype.ext h.1
    · apply (Fin.heq_ext_iff (by
        change rightSpine (graft (cut t j).1 (cut t j).2) + 1 = rightSpine t + 1
        rw [h.1])).2
      exact h.2
  right_inv := by
    rintro ⟨t,ht⟩
    cases t with
    | nil => simp at ht
    | node x l r =>
      cases x
      apply Subtype.ext
      change BinaryTree.node () (cut (graft l r) (rightSpine l)).1
        (cut (graft l r) (rightSpine l)).2 = BinaryTree.node () l r
      simp [cut_graft]

theorem spine_sum (n : ℕ) :
    (∑ s ∈ BinaryTree.treesOfNumNodesEq n, (rightSpine s + 1)) = catalan (n+1) := by
  classical
  have h := Fintype.card_congr (markedEquiv n)
  rw [Fintype.card_sigma, Fintype.card_coe, BinaryTree.treesOfNumNodesEq_card_eq_catalan] at h
  simp only [Fintype.card_fin] at h
  exact (Finset.sum_attach _ (fun s => rightSpine s + 1)).symm.trans h

theorem catalan_ratio (n : ℕ) : (n+2)*catalan (n+1) = 2*(2*n+1)*catalan n := by
  have h := Nat.succ_mul_centralBinom_succ n
  rw [← succ_mul_catalan_eq_centralBinom, ← succ_mul_catalan_eq_centralBinom] at h
  apply Nat.eq_of_mul_eq_mul_left (show 0<n+1 by omega)
  rw [mul_left_comm (n+1) (2*(2*n+1))]; simpa [mul_assoc] using h

theorem aggregate (n : ℕ) :
    (n+2) * (∑ s ∈ BinaryTree.treesOfNumNodesEq n, (s.numNodes + 1 - rightSpine s)) =
      catalan n * (n^2+2) := by
  have hsum :
      (∑ s ∈ BinaryTree.treesOfNumNodesEq n, (s.numNodes + 1 - rightSpine s)) + catalan (n+1) =
        (n+2)*catalan n := by
    rw [← spine_sum n, ← Finset.sum_add_distrib]
    calc
      _ = ∑ _ ∈ BinaryTree.treesOfNumNodesEq n, (n+2) := by
        apply Finset.sum_congr rfl
        intro s hs
        have hn := BinaryTree.mem_treesOfNumNodesEq.mp hs
        have hle := spine_le_nodes s
        omega
      _ = _ := by simp [BinaryTree.treesOfNumNodesEq_card_eq_catalan, mul_comm]
  have hh := congrArg ((n+2)*·) hsum
  rw [mul_add, catalan_ratio] at hh
  have ringid : (n+2)*((n+2)*catalan n) =
      catalan n * (n^2+2) + 2*(2*n+1)*catalan n := by ring
  exact Nat.add_right_cancel (hh.trans ringid)


end CombCatalan


namespace CombInterval
open OMA.S_oeis_a344191

abbrev T := BinaryTree Unit
abbrev Forest := List T

def spine : T → Forest
  | .nil => []
  | .node _ l r => l :: spine r

def spineTree : Forest → T
  | [] => .nil
  | t::s => .node () t (spineTree s)

@[simp] theorem spine_tree (f : Forest) : spine (spineTree f) = f := by
  induction f with
  | nil => rfl
  | cons x f ih => simp [spine,spineTree,ih]

@[simp] theorem tree_spine (t : T) : spineTree (spine t) = t := by
  induction t with
  | nil => rfl
  | node u l r il ir => cases u; simp [spine,spineTree,ir]

inductive Split : Forest → Forest → Prop
  | here (x y : T) (f : Forest) : Split (.node () x y :: f) (x :: y :: f)
  | there (x : T) {f g : Forest} : Split f g → Split (x::f) (x::g)

theorem split_spine {s t : T} (h : RightArmRotation s t) : Split (spine s) (spine t) := by
  induction h with
  | root x y z => exact .here x y (spine z)
  | right l _ h => exact .there l h

theorem rotation_split {f g : Forest} (h : Split f g) : RightArmRotation (spineTree f) (spineTree g) := by
  induction h with
  | here x y f => exact .root x y (spineTree f)
  | there x h ih => exact .right x ih

def BelowF := Relation.ReflTransGen Split

theorem below_iff {s t : T} : Below s t ↔ BelowF (spine s) (spine t) := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ rot ih => exact .tail ih (split_spine rot)
  · intro h
    have hm : ∀ f g, BelowF f g → Below (spineTree f) (spineTree g) := by
      intro f g h
      induction h with
      | refl => exact .refl
      | tail _ rot ih => exact .tail ih (rotation_split rot)
    simpa using hm _ _ h

def leaves (f : Forest) : ℕ := (f.map BinaryTree.numLeaves).sum

@[simp] theorem leaves_nil : leaves [] = 0 := rfl
@[simp] theorem leaves_cons (t : T) (f : Forest) :
    leaves (t::f) = t.numLeaves + leaves f := rfl
@[simp] theorem leaves_append (f g : Forest) :
    leaves (f++g) = leaves f+leaves g := by simp [leaves]

theorem append_inj_of_leaves {a b c d : Forest} (h₁ : a++b=c++d) (h₂ : leaves a=leaves c) :
    a=c ∧ b=d := by
  induction a generalizing c with
  | nil =>
    cases c with
    | nil => exact ⟨rfl,h₁⟩
    | cons x c => have := x.numLeaves_pos; simp at h₂; omega
  | cons a f ih =>
    cases c with
    | nil => have := a.numLeaves_pos; simp at h₂; omega
    | cons c g =>
      have he := List.cons.inj h₁
      have hh := he.1
      subst c
      have hc : leaves f=leaves g := by simp at h₂; exact h₂
      obtain ⟨rfl,rfl⟩ := ih he.2 hc
      exact ⟨rfl,rfl⟩

def Cut : T → Type
  | .nil => Unit
  | .node _ l r => Option (Cut l × Cut r)

def zeroCut : (t : T) → Cut t
  | .nil => ()
  | .node .. => none

def CutF : Forest → Type
  | [] => Unit
  | t::f => Cut t × CutF f

def zeroCutF : (f : Forest) → CutF f
  | [] => ()
  | t::f => (zeroCut t,zeroCutF f)

def render : (t : T) → Cut t → Forest
  | .nil, _ => [.nil]
  | .node u l r, c => match c with
    | none => [.node u l r]
    | some (a,b) => render l a ++ render r b

def renderF : (f : Forest) → CutF f → Forest
  | [], _ => []
  | t::f, (a,b) => render t a ++ renderF f b

@[simp] theorem render_zero (t : T) : render t (zeroCut t) = [t] := by cases t <;> rfl

@[simp] theorem renderF_zero (f : Forest) : renderF f (zeroCutF f) = f := by
  induction f with
  | nil => rfl
  | cons t f ih => simp [renderF,zeroCutF,ih]

@[simp] theorem leaves_render (t : T) (a : Cut t) : leaves (render t a) = t.numLeaves := by
  induction t with
  | nil => rfl
  | node u l r il ir =>
    change Option (Cut l × Cut r) at a
    cases a with
    | none => simp [render]
    | some c => rcases c with ⟨a,b⟩; simp [render,il,ir,BinaryTree.numLeaves]

theorem render_ne (t : T) (a : Cut t) : render t a ≠ [] := by
  intro h
  have hp := t.numLeaves_pos
  rw [← leaves_render t a,h,leaves_nil] at hp
  omega

theorem render_inj (t : T) : Function.Injective (render t) := by
  induction t with
  | nil => intro a b h; change Unit at a b; cases a; cases b; rfl
  | node u l r il ir =>
    intro a b h
    change Option (Cut l × Cut r) at a b
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some b =>
        rcases b with ⟨x,y⟩
        change [.node u l r] = render l x ++ render r y at h
        have lp : 0 < (render l x).length := List.length_pos_iff.mpr (render_ne l x)
        have rp : 0 < (render r y).length := List.length_pos_iff.mpr (render_ne r y)
        have len := congrArg List.length h
        simp at len
        omega
    | some a =>
      cases b with
      | none =>
        rcases a with ⟨x,y⟩
        change render l x ++ render r y = [.node u l r] at h
        have lp : 0 < (render l x).length := List.length_pos_iff.mpr (render_ne l x)
        have rp : 0 < (render r y).length := List.length_pos_iff.mpr (render_ne r y)
        have len := congrArg List.length h
        simp at len
        omega
      | some b =>
        rcases a with ⟨a₁,a₂⟩
        rcases b with ⟨b₁,b₂⟩
        change render l a₁ ++ render r a₂ = render l b₁ ++ render r b₂ at h
        obtain ⟨h₁,h₂⟩ := append_inj_of_leaves h (by simp)
        rw [il h₁,ir h₂]

theorem renderF_inj (f : Forest) : Function.Injective (renderF f) := by
  induction f with
  | nil => intro a b _; change Unit at a b; cases a; cases b; rfl
  | cons t f ih =>
    rintro ⟨a,b⟩ ⟨a',b'⟩ h
    change render t a ++ renderF f b = render t a' ++ renderF f b' at h
    obtain ⟨h₁,h₂⟩ := append_inj_of_leaves h (by simp)
    exact Prod.ext (render_inj t h₁) (ih h₂)


theorem split_left {a b : Forest} (h : Split a b) (c : Forest) : Split (a++c) (b++c) := by
  induction h with
  | here x y f => exact .here x y (f++c)
  | there x _ ih => exact .there x ih

theorem split_right {a b : Forest} (h : Split a b) (c : Forest) : Split (c++a) (c++b) := by
  induction c with
  | nil => exact h
  | cons x c ih => exact .there x ih

theorem split_cases {a b g : Forest} (h : Split (a++b) g) :
    (∃ a', Split a a' ∧ g=a'++b) ∨ (∃ b', Split b b' ∧ g=a++b') := by
  induction a generalizing g with
  | nil => exact Or.inr ⟨g,h,rfl⟩
  | cons x a ih =>
    cases h with
    | here i j => exact Or.inl ⟨i::j::a,.here i j a,rfl⟩
    | there _ h =>
      rcases ih h with ⟨a',ha,rfl⟩ | ⟨b',hb,rfl⟩
      · exact Or.inl ⟨_ :: a',.there _ ha,rfl⟩
      · exact Or.inr ⟨b',hb,rfl⟩

theorem below_left {a b : Forest} (h : BelowF a b) (c : Forest) :
    BelowF (a++c) (b++c) := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact .tail ih (split_left h c)

theorem below_right {a b : Forest} (h : BelowF a b) (c : Forest) :
    BelowF (c++a) (c++b) := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact .tail ih (split_right h c)

theorem below_concat {a b c d : Forest} (h : BelowF a b) (g : BelowF c d) :
    BelowF (a++c) (b++d) :=
  (below_left h c).trans (below_right g b)

def cutLe : (t : T) → Cut t → Cut t → Prop
  | .nil, _, _ => True
  | .node _ l r, a, b => match a,b with
    | none,_ => True
    | some _,none => False
    | some (x,y),some (z,w) => cutLe l x z ∧ cutLe r y w

def cutLeF : (f : Forest) → CutF f → CutF f → Prop
  | [], _, _ => True
  | t::f,(x,y),(z,w) => cutLe t x z ∧ cutLeF f y w

theorem cutLe_refl (t : T) (a : Cut t) : cutLe t a a := by
  induction t with
  | nil => trivial
  | node u l r il ir =>
    change Option (Cut l × Cut r) at a
    cases a with
    | none => trivial
    | some a => exact ⟨il a.1,ir a.2⟩

theorem cutLe_zero (t : T) (a : Cut t) : cutLe t (zeroCut t) a := by cases t <;> trivial

theorem cutLe_to_zero (t : T) (a : Cut t) (h : cutLe t a (zeroCut t)) :
    a=zeroCut t := by
  cases t with
  | nil => change Unit at a; cases a; rfl
  | node u l r =>
    change Option (Cut l × Cut r) at a
    cases a with
    | none => rfl
    | some => exact h.elim

theorem cutLe_trans (t : T) {a b c : Cut t}
    (h₁ : cutLe t a b) (h₂ : cutLe t b c) : cutLe t a c := by
  induction t with
  | nil => trivial
  | node u l r il ir =>
    change Option (Cut l × Cut r) at a b c
    rcases a with _ | a
    · trivial
    rcases b with _ | b
    · exact h₁.elim
    rcases c with _ | c
    · exact h₂.elim
    exact ⟨il h₁.1 h₂.1,ir h₁.2 h₂.2⟩

theorem cutLeF_refl (f : Forest) (a : CutF f) : cutLeF f a a := by
  induction f with
  | nil => trivial
  | cons t f ih => exact ⟨cutLe_refl t a.1,ih a.2⟩

theorem cutLeF_trans (f : Forest) {a b c : CutF f}
    (h₁ : cutLeF f a b) (h₂ : cutLeF f b c) : cutLeF f a c := by
  induction f with
  | nil => trivial
  | cons t f ih => exact ⟨cutLe_trans t h₁.1 h₂.1,ih h₁.2 h₂.2⟩

theorem cutLeF_zero (f : Forest) (a : CutF f) : cutLeF f (zeroCutF f) a := by
  induction f with
  | nil => trivial
  | cons t f ih => exact ⟨cutLe_zero t a.1,ih a.2⟩

theorem cutLeF_to_zero (f : Forest) (a : CutF f) (h : cutLeF f a (zeroCutF f)) :
    a=zeroCutF f := by
  induction f with
  | nil => change Unit at a; cases a; rfl
  | cons t f ih => exact Prod.ext (cutLe_to_zero t a.1 h.1) (ih a.2 h.2)

theorem cut_sound (t : T) {a b : Cut t} (h : cutLe t a b) :
    BelowF (render t a) (render t b) := by
  induction t with
  | nil => exact .refl
  | node u l r il ir =>
    cases u
    change Option (Cut l × Cut r) at a b
    rcases a with _ | a
    · rcases b with _ | ⟨x,y⟩
      · exact .refl
      · have hstart : BelowF [BinaryTree.node () l r] ([l]++[r]) :=
          .single (.here l r [])
        exact hstart.trans (below_concat
          (by simpa using il (cutLe_zero l x))
          (by simpa using ir (cutLe_zero r y)))
    · rcases b with _ | ⟨x,y⟩
      · exact h.elim
      · exact below_concat (il h.1) (ir h.2)

theorem cutF_sound (f : Forest) {a b : CutF f} (h : cutLeF f a b) :
    BelowF (renderF f a) (renderF f b) := by
  induction f with
  | nil => exact .refl
  | cons t f ih => exact below_concat (cut_sound t h.1) (ih h.2)

theorem lift_split (t : T) (a : Cut t) {g : Forest} (h : Split (render t a) g) :
    ∃ b : Cut t, cutLe t a b ∧ g=render t b := by
  induction t generalizing g with
  | nil =>
    change Split [BinaryTree.nil] g at h
    cases h with
    | there _ h => cases h
  | node u l r il ir =>
    cases u
    change Option (Cut l × Cut r) at a
    rcases a with _ | ⟨a,b⟩
    · change Split [BinaryTree.node () l r] g at h
      cases h with
      | here =>
        refine ⟨some (zeroCut l,zeroCut r), trivial, ?_⟩
        change l::r::[] = render l (zeroCut l) ++ render r (zeroCut r)
        simp
      | there _ step => cases step
    · change Split (render l a ++ render r b) g at h
      rcases split_cases h with ⟨x,hx,rfl⟩ | ⟨y,hy,rfl⟩
      · obtain ⟨x,hxx,rfl⟩ := il a hx
        exact ⟨some (x,b),⟨hxx,cutLe_refl r b⟩,rfl⟩
      · obtain ⟨y,hyy,rfl⟩ := ir b hy
        exact ⟨some (a,y),⟨cutLe_refl l a,hyy⟩,rfl⟩

theorem lift_splitF (f : Forest) (a : CutF f) {g : Forest} (h : Split (renderF f a) g) :
    ∃ b : CutF f, cutLeF f a b ∧ g=renderF f b := by
  induction f generalizing g with
  | nil => cases h
  | cons t f ih =>
    rcases a with ⟨a,b⟩
    change Split (render t a ++ renderF f b) g at h
    rcases split_cases h with ⟨x,hx,rfl⟩ | ⟨y,hy,rfl⟩
    · obtain ⟨x,hxx,rfl⟩ := lift_split t a hx
      exact ⟨(x,b),⟨hxx,cutLeF_refl f b⟩,rfl⟩
    · obtain ⟨y,hyy,rfl⟩ := ih b hy
      exact ⟨(a,y),⟨cutLe_refl t a,hyy⟩,rfl⟩

theorem lift_belowF (f : Forest) (a : CutF f) {g : Forest}
    (h : BelowF (renderF f a) g) : ∃ b, cutLeF f a b ∧ g=renderF f b := by
  induction h with
  | refl => exact ⟨a,cutLeF_refl f a,rfl⟩
  | tail _ step ih =>
    obtain ⟨b,hb,rfl⟩ := ih
    obtain ⟨c,hc,rfl⟩ := lift_splitF f b step
    exact ⟨c,cutLeF_trans f hb hc,rfl⟩

theorem renderF_iff (f : Forest) (a b : CutF f) :
    BelowF (renderF f a) (renderF f b) ↔ cutLeF f a b := by
  refine ⟨fun h => ?_,cutF_sound f⟩
  obtain ⟨c,hc,hc'⟩ := lift_belowF f a h
  simpa only [← renderF_inj f hc'] using hc


def LinearAt {α : Type*} (r : α → α → Prop) (a : α) : Prop :=
  ∀ b c, r b a → r c a → r b c ∨ r c b

theorem linear_prod {α β : Type*} {r : α → α → Prop} {s : β → β → Prop}
    {z : α} {w : β} (rr : ∀ x, r x x) (ss : ∀ y, s y y) (rmin : ∀ x, r z x) (smin : ∀ y, s w y)
    (rz : ∀ x, r x z → x=z) (sz : ∀ y, s y w → y=w) (a : α) (b : β) :
    LinearAt (fun x y : α×β => r x.1 y.1 ∧ s x.2 y.2) (a,b) ↔
      LinearAt r a ∧ LinearAt s b ∧ (a=z ∨ b=w) := by
  constructor
  · intro h
    refine ⟨?_,?_,?_⟩
    · intro x y hx hy
      rcases h (x,w) (y,w) ⟨hx,smin b⟩ ⟨hy,smin b⟩ with h'|h'
      · exact Or.inl h'.1
      · exact Or.inr h'.1
    · intro x y hx hy
      rcases h (z,x) (z,y) ⟨rmin a,hx⟩ ⟨rmin a,hy⟩ with h'|h'
      · exact Or.inl h'.2
      · exact Or.inr h'.2
    · have hr : r a a := rr a
      have hs : s b b := ss b
      rcases h (a,w) (z,b) ⟨hr,smin b⟩ ⟨rmin a,hs⟩ with h'|h'
      · exact Or.inl (rz _ h'.1)
      · exact Or.inr (sz _ h'.2)
  · rintro ⟨hr,hs,he⟩ ⟨a₁,b₁⟩ ⟨a₂,b₂⟩ ⟨ha₁,hb₁⟩ ⟨ha₂,hb₂⟩
    rcases he with rfl|rfl
    · have e₁ : a₁ = a := rz _ ha₁
      have e₂ : a₂ = a := rz _ ha₂
      subst a₁
      subst a₂
      exact (hs _ _ hb₁ hb₂).imp (fun hb => ⟨rmin _,hb⟩) (fun hb => ⟨rmin _,hb⟩)
    · have e₁ : b₁ = b := sz _ hb₁
      have e₂ : b₂ = b := sz _ hb₂
      subst b₁
      subst b₂
      exact (hr _ _ ha₁ ha₂).imp (fun ha => ⟨ha,smin _⟩) (fun ha => ⟨ha,smin _⟩)

theorem linear_cut_zero (t : T) : LinearAt (cutLe t) (zeroCut t) := by
  intro b c hb hc
  rw [cutLe_to_zero t b hb,cutLe_to_zero t c hc]
  exact Or.inl (cutLe_refl t _)

theorem linear_cutF_zero (f : Forest) : LinearAt (cutLeF f) (zeroCutF f) := by
  intro b c hb hc
  rw [cutLeF_to_zero f b hb,cutLeF_to_zero f c hc]
  exact Or.inl (cutLeF_refl f _)

theorem linear_cut_some (u : Unit) (l r : T) (a : Cut l) (b : Cut r) :
    LinearAt (cutLe (.node u l r)) (some (a,b)) ↔
    LinearAt (cutLe l) a ∧ LinearAt (cutLe r) b ∧ (a=zeroCut l ∨ b=zeroCut r) := by
  refine Iff.trans ?_ (linear_prod (cutLe_refl l) (cutLe_refl r)
    (cutLe_zero l) (cutLe_zero r) (cutLe_to_zero l) (cutLe_to_zero r) a b)
  constructor
  · intro h x y hx hy
    exact h (some x) (some y) hx hy
  · intro h x y hx hy
    change Option (Cut l × Cut r) at x y
    rcases x with _ | x
    · exact Or.inl trivial
    rcases y with _ | y
    · exact Or.inr trivial
    exact h x y hx hy

theorem linear_cutF_cons (t : T) (f : Forest) (a : Cut t) (b : CutF f) :
    LinearAt (cutLeF (t::f)) (a,b) ↔
    LinearAt (cutLe t) a ∧ LinearAt (cutLeF f) b ∧ (a=zeroCut t ∨ b=zeroCutF f) :=
  linear_prod (cutLe_refl t) (cutLeF_refl f) (cutLe_zero t) (cutLeF_zero f)
    (cutLe_to_zero t) (cutLeF_to_zero f) a b

abbrev NonzeroCuts (t : T) := {a : Cut t // LinearAt (cutLe t) a ∧ a ≠ zeroCut t}
abbrev NonzeroCutsF (f : Forest) := {a : CutF f // LinearAt (cutLeF f) a ∧ a ≠ zeroCutF f}

noncomputable def eqSum {α β : Type*} {p : α → Prop} {q : β → Prop}
    {z : α} {w : β} (pz : p z) (qw : q w) :
    {v : α×β // p v.1 ∧ q v.2 ∧ (v.1=z ∨ v.2=w)}
      ≃ Unit ⊕ ({a : α // p a ∧ a≠z} ⊕ {b : β // q b ∧ b≠w}) := by
  classical
  refine (Equiv.ofBijective (fun x =>
    match x with
    | .inl _ => (⟨(z,w),pz,qw,Or.inl rfl⟩ :
        {v : α×β // p v.1 ∧ q v.2 ∧ (v.1=z ∨ v.2=w)})
    | .inr (.inl a) => ⟨(a,w),a.prop.1,qw,Or.inr rfl⟩
    | .inr (.inr b) => ⟨(z,b),pz,b.prop.1,Or.inl rfl⟩) ⟨?_,?_⟩).symm
  · intro a b h
    rcases a with u| a <;> rcases b with v|b
    · cases u; cases v; rfl
    · rcases b with b|b
      · exact (b.prop.2 (congrArg (fun (x : {v : α×β // p v.1 ∧ q v.2 ∧ (v.1=z ∨ v.2=w)}) =>
          x.val.1) h).symm).elim
      · exact (b.prop.2 (congrArg (fun (x : {v : α×β // p v.1 ∧ q v.2 ∧ (v.1=z ∨ v.2=w)}) =>
          x.val.2) h).symm).elim
    · rcases a with a|a
      · exact (a.prop.2 (congrArg (fun (x : {v : α×β // p v.1 ∧ q v.2 ∧ (v.1=z ∨ v.2=w)}) =>
          x.val.1) h)).elim
      · exact (a.prop.2 (congrArg (fun (x : {v : α×β // p v.1 ∧ q v.2 ∧ (v.1=z ∨ v.2=w)}) =>
          x.val.2) h)).elim
    · rcases a with a|a <;> rcases b with b|b
      · congr 2
        exact Subtype.ext (congrArg (fun (x : {v : α×β // p v.1 ∧ q v.2 ∧ (v.1=z ∨ v.2=w)}) =>
          x.val.1) h)
      · exact (a.prop.2 (congrArg (fun (x : {v : α×β // p v.1 ∧ q v.2 ∧ (v.1=z ∨ v.2=w)}) =>
          x.val.1) h)).elim
      · exact (b.prop.2 (congrArg (fun (x : {v : α×β // p v.1 ∧ q v.2 ∧ (v.1=z ∨ v.2=w)}) =>
          x.val.1) h).symm).elim
      · congr 2
        exact Subtype.ext (congrArg (fun (x : {v : α×β // p v.1 ∧ q v.2 ∧ (v.1=z ∨ v.2=w)}) =>
          x.val.2) h)
  · rintro ⟨⟨a,b⟩,ha,hb,he⟩
    by_cases ea : a=z
    · by_cases eb : b=w
      · exact ⟨.inl (),Subtype.ext (Prod.ext ea.symm eb.symm)⟩
      · exact ⟨.inr (.inr ⟨b,hb,eb⟩),Subtype.ext (Prod.ext ea.symm rfl)⟩
    · have eb := he.resolve_left ea
      exact ⟨.inr (.inl ⟨a,ha,ea⟩),Subtype.ext (Prod.ext rfl eb.symm)⟩


private noncomputable def cutFintype (t : T) : Fintype (Cut t) := by
  induction t with
  | nil => exact inferInstanceAs (Fintype Unit)
  | node u l r il ir =>
    letI := il
    letI := ir
    exact inferInstanceAs (Fintype (Option (Cut l × Cut r)))

private noncomputable def forestFintype (f : Forest) : Fintype (CutF f) := by
  induction f with
  | nil => exact inferInstanceAs (Fintype Unit)
  | cons t f ih =>
    letI := cutFintype t
    letI := ih
    exact inferInstanceAs (Fintype (Cut t × CutF f))

noncomputable def strictNodeEquiv (u : Unit) (l r : T) :
  NonzeroCuts (.node u l r) ≃
    {p : Cut l × Cut r // LinearAt (cutLe l) p.1 ∧ LinearAt (cutLe r) p.2 ∧
                         (p.1=zeroCut l ∨ p.2=zeroCut r)} where
  toFun p := by
    obtain ⟨c,hc,ne⟩ := p
    change Option (Cut l × Cut r) at c
    rcases c with _|⟨a,b⟩
    · exact (ne rfl).elim
    · exact ⟨(a,b),(linear_cut_some u l r a b).1 hc⟩
  invFun p := ⟨some p.val,(linear_cut_some u l r p.val.1 p.val.2).2 p.prop, Option.some_ne_none _⟩
  left_inv p := by
    obtain ⟨c,hc,ne⟩ := p
    change Option (Cut l × Cut r) at c
    rcases c with _|⟨a,b⟩
    · exact (ne rfl).elim
    · rfl
  right_inv p := by rcases p with ⟨⟨a,b⟩,hp⟩; rfl

theorem strictNodeCount (t : T) : Nat.card (NonzeroCuts t) = t.numNodes := by
  classical
  induction t with
  | nil =>
    have : IsEmpty (NonzeroCuts (.nil : T)) := ⟨fun a => a.prop.2 (by let a' : Unit := a.val; cases e : a'; exact e)⟩
    simp [BinaryTree.numNodes]
  | node u l r il ir =>
    letI := cutFintype l
    letI := cutFintype r
    have h := Nat.card_congr ((strictNodeEquiv u l r).trans
      (eqSum (linear_cut_zero l) (linear_cut_zero r)))
    have hu : Nat.card Unit = 1 := Nat.card_unique
    rw [Nat.card_sum,Nat.card_sum,hu,il,ir] at h
    rw [h]
    simp [BinaryTree.numNodes, Nat.add_comm]

noncomputable def strictSomeEquiv {α : Type*} {p : α → Prop} {z : α} (h : p z) :
    {a : α // p a} ≃ Unit ⊕ {a : α // p a ∧ a≠z} := by
  classical
  refine (Equiv.ofBijective (fun x =>
    match x with
    | Sum.inl _ => (⟨z,h⟩ : {a : α // p a})
    | Sum.inr a => ⟨a.val,a.prop.1⟩) ⟨?_,?_⟩).symm
  · intro a b he
    rcases a with a|a <;> rcases b with b|b
    · cases a; cases b; rfl
    · exact (b.prop.2 (congrArg Subtype.val he).symm).elim
    · exact (a.prop.2 (congrArg Subtype.val he)).elim
    · have hv := congrArg (fun x : {a : α // p a} => x.val) he
      have e : a = b := Subtype.ext hv
      exact congrArg Sum.inr e
  · rintro ⟨a,ha⟩
    by_cases eq : a=z
    · exact ⟨.inl (),Subtype.ext eq.symm⟩
    · exact ⟨.inr ⟨a,ha,eq⟩,rfl⟩

def nodesF (f : Forest) : ℕ := (f.map BinaryTree.numNodes).sum

theorem strictForestCount (f : Forest) : Nat.card (NonzeroCutsF f) = nodesF f := by
  classical
  induction f with
  | nil =>
    have : IsEmpty (NonzeroCutsF []) := ⟨fun a => a.prop.2 (by let a' : Unit := a.val; cases e : a'; exact e)⟩
    simp [nodesF]
  | cons t f ih =>
    letI := cutFintype t
    letI := forestFintype f
    letI := forestFintype (t::f)
    have hu : Nat.card Unit = 1 := Nat.card_unique
    have h₁ := Nat.card_congr (strictSomeEquiv (linear_cutF_zero (t::f)))
    rw [Nat.card_sum,hu] at h₁
    let e : {x : CutF (t::f) // LinearAt (cutLeF (t::f)) x} ≃
      {v : Cut t × CutF f // LinearAt (cutLe t) v.1 ∧ LinearAt (cutLeF f) v.2 ∧
                         (v.1=zeroCut t ∨ v.2=zeroCutF f)} :=
      Equiv.subtypeEquivRight (fun x => linear_cutF_cons t f x.1 x.2)
    have h₂ := Nat.card_congr (e.trans (eqSum (linear_cut_zero t) (linear_cutF_zero f)))
    rw [Nat.card_sum,Nat.card_sum,hu,strictNodeCount,ih] at h₂
    rw [h₁] at h₂
    change 1+Nat.card (NonzeroCutsF (t::f)) = 1+(t.numNodes+nodesF f) at h₂
    change Nat.card (NonzeroCutsF (t::f)) = t.numNodes + nodesF f
    omega

theorem allForestCount (f : Forest) :
    Nat.card {a : CutF f // LinearAt (cutLeF f) a} = 1+nodesF f := by
  letI := forestFintype f
  have hu : Nat.card Unit = 1 := Nat.card_unique
  rw [Nat.card_congr (strictSomeEquiv (linear_cutF_zero f)), Nat.card_sum, hu,
    strictForestCount]

theorem split_preserves_leaves {f g : Forest} (h : Split f g) : leaves f = leaves g := by
  induction h with
  | here x y f => simp [BinaryTree.numLeaves, Nat.add_assoc]
  | there x _ ih => simp [ih]

theorem belowF_preserves_leaves {f g : Forest} (h : BelowF f g) : leaves f = leaves g := by
  induction h with
  | refl => rfl
  | tail _ step ih => exact ih.trans (split_preserves_leaves step)

theorem leaves_spine (s : T) : leaves (spine s) = s.numNodes := by
  induction s with
  | nil => rfl
  | node u l r il ir =>
    simp [spine,ir,BinaryTree.numLeaves_eq_numNodes_succ,BinaryTree.numNodes]
    omega

theorem below_preserves_nodes {s t : T} (h : Below s t) : s.numNodes = t.numNodes := by
  rw [← leaves_spine s,← leaves_spine t]
  exact belowF_preserves_leaves (below_iff.mp h)

theorem nodes_spine_add (s : T) : nodesF (spine s)+(spine s).length = s.numNodes := by
  induction s with
  | nil => rfl
  | node u l r il ir =>
    simp [spine,nodesF] at *
    omega

theorem lin_render (s : T) (a : CutF (spine s)) :
    IsLinearInterval s (spineTree (renderF (spine s) a)) ↔
      LinearAt (cutLeF (spine s)) a := by
  let f := spine s
  have eq : renderF f (zeroCutF f) = f := renderF_zero f
  have h (b : CutF f) : Below s (spineTree (renderF f b)) := by
    apply below_iff.mpr
    rw [spine_tree]
    simpa only [renderF_zero] using cutF_sound f (cutLeF_zero f b)
  constructor
  · rintro ⟨_,ho⟩ b c hb hc
    refine (ho _ _ (h b) ?_ (h c) ?_).imp (fun h => ?_) (fun h => ?_)
    · simpa only [below_iff,spine_tree] using cutF_sound f hb
    · simpa only [below_iff,spine_tree] using cutF_sound f hc
    · exact (renderF_iff f b c).mp (by simpa only [below_iff,spine_tree] using h)
    · exact (renderF_iff f c b).mp (by simpa only [below_iff,spine_tree] using h)
  · refine fun ho => ⟨h a,?_⟩
    intro u v hu hut hv hvt
    have hu' : BelowF (renderF f (zeroCutF f)) (spine u) := by simpa only [eq] using below_iff.mp hu
    have hv' : BelowF (renderF f (zeroCutF f)) (spine v) := by simpa only [eq] using below_iff.mp hv
    obtain ⟨b,_,hb⟩ := lift_belowF f (zeroCutF f) hu'
    obtain ⟨c,_,hc⟩ := lift_belowF f (zeroCutF f) hv'
    have hb' := (renderF_iff f b a).mp (by simpa only [below_iff,spine_tree,hb] using hut)
    have hc' := (renderF_iff f c a).mp (by simpa only [below_iff,spine_tree,hc] using hvt)
    simpa only [below_iff,hb,hc,renderF_iff] using ho b c hb' hc'

noncomputable def linEquiv (s : T) :
    {t : T // IsLinearInterval s t} ≃ {a : CutF (spine s) // LinearAt (cutLeF (spine s)) a} := by
  refine (Equiv.ofBijective (fun a : {a : CutF (spine s) // LinearAt (cutLeF (spine s)) a} =>
    (⟨spineTree (renderF (spine s) a.val),(lin_render s a.val).2 a.prop⟩ :
      {t : T // IsLinearInterval s t})) ⟨?_,?_⟩).symm
  · intro a b h
    apply Subtype.ext
    apply renderF_inj
    have q := congrArg (fun t : {t : T // IsLinearInterval s t} => spine t.val) h
    simpa using q
  · rintro ⟨t,ht⟩
    have hf : BelowF (renderF (spine s) (zeroCutF (spine s))) (spine t) := by
      simpa using below_iff.mp ht.1
    obtain ⟨a,_,ha⟩ := lift_belowF _ _ hf
    have e : spineTree (renderF (spine s) a) = t := by rw [← ha,tree_spine]
    exact ⟨⟨a,(lin_render s a).1 (e.symm ▸ ht)⟩,Subtype.ext e⟩

theorem tree_count (s : T) :
    Nat.card {t : T // IsLinearInterval s t} = s.numNodes+1-(spine s).length := by
  rw [Nat.card_congr (linEquiv s),allForestCount]
  have h := nodes_spine_add s
  omega


end CombInterval

namespace OMA.S_oeis_a344191

open scoped BigOperators

def fiber (n : ℕ) (s : BinaryTree Unit) : Set (BinaryTree Unit) :=
  {t | t.numNodes = n ∧ IsLinearInterval s t}

theorem fiber_finite (n : ℕ) (s : BinaryTree Unit) : (fiber n s).Finite :=
  (BinaryTree.treesOfNumNodesEq n).finite_toSet.subset (fun _ ht =>
    BinaryTree.mem_treesOfNumNodesEq.mpr ht.1)

def intervalsEquiv (n : ℕ) : ↑(linearIntervals n) ≃
    Σ s : ↥(BinaryTree.treesOfNumNodesEq n), ↑(fiber n s.val) where
  toFun p := ⟨⟨p.val.1, BinaryTree.mem_treesOfNumNodesEq.mpr p.property.1⟩,
    ⟨p.val.2, p.property.2⟩⟩
  invFun q := ⟨(q.1.val, q.2.val), BinaryTree.mem_treesOfNumNodesEq.mp q.1.property, q.2.property⟩
  left_inv := by rintro ⟨⟨s,t⟩,h⟩; rfl
  right_inv := by rintro ⟨⟨s,hs⟩,⟨t,ht⟩⟩; rfl

theorem count_from_fibers (n : ℕ)
    (h : ∀ s, s.numNodes = n → (fiber n s).ncard = s.numNodes+1-CombCatalan.rightSpine s) :
    (n + 2) * (linearIntervals n).ncard = catalan n * (n ^ 2 + 2) := by
  classical
  let (s : ↥(BinaryTree.treesOfNumNodesEq n)) : Fintype (fiber n s.val) :=
    (fiber_finite n s.val).fintype
  let : Fintype (linearIntervals n) := Fintype.ofEquiv _ (intervalsEquiv n).symm
  have hc := Fintype.card_congr (intervalsEquiv n)
  rw [Fintype.card_sigma] at hc
  have he : (linearIntervals n).ncard =
      ∑ s ∈ BinaryTree.treesOfNumNodesEq n, (s.numNodes+1-CombCatalan.rightSpine s) := by
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_card, hc]
    calc
      _ = ∑ s : ↥(BinaryTree.treesOfNumNodesEq n), (s.val.numNodes+1-CombCatalan.rightSpine s.val) := by
        apply Finset.sum_congr rfl
        intro s _
        rw [← h s.val (BinaryTree.mem_treesOfNumNodesEq.mp s.property)]
        rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
      _ = _ := Finset.sum_attach (BinaryTree.treesOfNumNodesEq n) (fun s => s.numNodes+1-CombCatalan.rightSpine s)
  rw [he, CombCatalan.aggregate]

end OMA.S_oeis_a344191

private theorem comb_spine_eq (s : BinaryTree Unit) :
    (CombInterval.spine s).length = CombCatalan.rightSpine s := by
  induction s with
  | nil => rfl
  | node u l r il ir => simp [CombInterval.spine,CombCatalan.rightSpine,ir]

open OMA.S_oeis_a344191 in
theorem OMA.solution : type_of% @OMA.S_oeis_a344191.main := by
  intro n
  apply count_from_fibers n
  intro s hs
  have eq : fiber n s = {t | IsLinearInterval s t} := by
    ext t
    change (t.numNodes=n ∧ IsLinearInterval s t) ↔ IsLinearInterval s t
    exact ⟨And.right, fun h => ⟨(CombInterval.below_preserves_nodes h.1).symm.trans hs,h⟩⟩
  rw [eq, ← Nat.card_coe_set_eq, ← comb_spine_eq]
  exact CombInterval.tree_count s
