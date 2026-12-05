import OMAStatements.S_arxiv_2611_18541

/-!
# Proof of Dean's problem (arXiv:2611.18541, Theorem H of DeMeo and Freese)

No free lattice contains an infinite strictly ascending chain of sublattices
isomorphic to the free lattice on three generators.

We build the syntactic free lattice via Whitman's relation, prove Whitman's
condition, generator primality, duality, canonical join/meet decompositions,
FJN Lemma 9.13, non-decreasing complexity under embeddings (Theorem B), and
finiteness of bounded-complexity sets. An ascending chain of copies of FL(3)
yields by two-step pigeonhole a coherent triple of proper self-embeddings of
FL(3), which is ruled out by showing the middle link fixes a generator
(Theorem E, via the 11-element fixed set of strictly inflationary maps) and
the top link then forces an impossible inequality (Lemma 5 and Theorem G).
-/

namespace OMA.DeansProblem

universe u v w

/-- Formal lattice terms over a type of generators `X`. -/
inductive Term (X : Type u) : Type u
  | var : X → Term X
  | sup : Term X → Term X → Term X
  | inf : Term X → Term X → Term X

namespace Term

def size {X : Type u} : Term X → ℕ
  | var _ => 1
  | sup a b => a.size + b.size + 1
  | inf a b => a.size + b.size + 1

def eval {X : Type u} {A : Type w} [Lattice A] (f : X → A) : Term X → A
  | var x => f x
  | sup a b => eval f a ⊔ eval f b
  | inf a b => eval f a ⊓ eval f b

def dual {X : Type u} : Term X → Term X
  | var x => var x
  | sup a b => inf a.dual b.dual
  | inf a b => sup a.dual b.dual

@[simp] lemma dual_dual {X : Type u} : ∀ t : Term X, t.dual.dual = t
  | var _ => rfl
  | sup a b => by simp [dual, dual_dual a, dual_dual b]
  | inf a b => by simp [dual, dual_dual a, dual_dual b]

@[simp] lemma size_dual {X : Type u} : ∀ t : Term X, t.dual.size = t.size
  | var _ => rfl
  | sup a b => by simp [dual, size, size_dual a, size_dual b]
  | inf a b => by simp [dual, size, size_dual a, size_dual b]

/-- Whitman's order relation on formal lattice terms. -/
inductive wle {X : Type u} : Term X → Term X → Prop
  | var_refl (x : X) : wle (var x) (var x)
  | sup_left {s₁ s₂ t} : wle s₁ t → wle s₂ t → wle (sup s₁ s₂) t
  | inf_right {s t₁ t₂} : wle s t₁ → wle s t₂ → wle s (inf t₁ t₂)
  | sup_right_left {s t₁ t₂} : wle s t₁ → wle s (sup t₁ t₂)
  | sup_right_right {s t₁ t₂} : wle s t₂ → wle s (sup t₁ t₂)
  | inf_left_left {s₁ s₂ t} : wle s₁ t → wle (inf s₁ s₂) t
  | inf_left_right {s₁ s₂ t} : wle s₂ t → wle (inf s₁ s₂) t

lemma wle_refl {X : Type u} : ∀ t : Term X, wle t t
  | var x => .var_refl x
  | sup a b => .sup_left (.sup_right_left (wle_refl a)) (.sup_right_right (wle_refl b))
  | inf a b => .inf_right (.inf_left_left (wle_refl a)) (.inf_left_right (wle_refl b))

lemma wle_trans_aux {X : Type u} :
    ∀ n : ℕ, ∀ {r s t : Term X}, r.size + s.size + t.size ≤ n → wle r s → wle s t → wle r t
  | 0, r, _, _, h, _, _ => by cases r <;> simp [size] at h
  | n + 1, r, s, t, h, h1, h2 => by
    have ih := fun {a b c : Term X} (hsz : a.size + b.size + c.size ≤ n) =>
      wle_trans_aux n (r := a) (s := b) (t := c) hsz
    cases h1 with
    | var_refl => exact h2
    | sup_left h1a h1b =>
      exact .sup_left (ih (by simp [size] at h ⊢; omega) h1a h2)
                      (ih (by simp [size] at h ⊢; omega) h1b h2)
    | inf_left_left h1a =>
      exact .inf_left_left (ih (by simp [size] at h ⊢; omega) h1a h2)
    | inf_left_right h1b =>
      exact .inf_left_right (ih (by simp [size] at h ⊢; omega) h1b h2)
    | sup_right_left h1a =>
      cases h2 with
      | sup_left h2a _ => exact ih (by simp [size] at h ⊢; omega) h1a h2a
      | inf_right h2a h2b =>
        exact .inf_right (ih (by simp [size] at h ⊢; omega) (.sup_right_left h1a) h2a)
                         (ih (by simp [size] at h ⊢; omega) (.sup_right_left h1a) h2b)
      | sup_right_left h2a =>
        exact .sup_right_left (ih (by simp [size] at h ⊢; omega) (.sup_right_left h1a) h2a)
      | sup_right_right h2b =>
        exact .sup_right_right (ih (by simp [size] at h ⊢; omega) (.sup_right_left h1a) h2b)
    | sup_right_right h1b =>
      cases h2 with
      | sup_left _ h2b => exact ih (by simp [size] at h ⊢; omega) h1b h2b
      | inf_right h2a h2b =>
        exact .inf_right (ih (by simp [size] at h ⊢; omega) (.sup_right_right h1b) h2a)
                         (ih (by simp [size] at h ⊢; omega) (.sup_right_right h1b) h2b)
      | sup_right_left h2a =>
        exact .sup_right_left (ih (by simp [size] at h ⊢; omega) (.sup_right_right h1b) h2a)
      | sup_right_right h2b =>
        exact .sup_right_right (ih (by simp [size] at h ⊢; omega) (.sup_right_right h1b) h2b)
    | inf_right h1a h1b =>
      cases h2 with
      | inf_left_left h2a => exact ih (by simp [size] at h ⊢; omega) h1a h2a
      | inf_left_right h2b => exact ih (by simp [size] at h ⊢; omega) h1b h2b
      | inf_right h2a h2b =>
        exact .inf_right (ih (by simp [size] at h ⊢; omega) (.inf_right h1a h1b) h2a)
                         (ih (by simp [size] at h ⊢; omega) (.inf_right h1a h1b) h2b)
      | sup_right_left h2a =>
        exact .sup_right_left (ih (by simp [size] at h ⊢; omega) (.inf_right h1a h1b) h2a)
      | sup_right_right h2b =>
        exact .sup_right_right (ih (by simp [size] at h ⊢; omega) (.inf_right h1a h1b) h2b)

lemma wle_trans {X : Type u} {r s t : Term X} (h1 : wle r s) (h2 : wle s t) : wle r t :=
  wle_trans_aux (r.size + s.size + t.size) le_rfl h1 h2

lemma wle_eval {X : Type u} {A : Type w} [Lattice A] (f : X → A) {s t : Term X}
    (h : wle s t) : eval f s ≤ eval f t := by
  induction h with
  | var_refl => exact le_rfl
  | sup_left _ _ ih1 ih2 => exact sup_le ih1 ih2
  | inf_right _ _ ih1 ih2 => exact le_inf ih1 ih2
  | sup_right_left _ ih => exact le_sup_of_le_left ih
  | sup_right_right _ ih => exact le_sup_of_le_right ih
  | inf_left_left _ ih => exact inf_le_of_left_le ih
  | inf_left_right _ ih => exact inf_le_of_right_le ih

lemma wle_dual {X : Type u} {s t : Term X} (h : wle s t) : wle t.dual s.dual := by
  induction h with
  | var_refl x => exact .var_refl x
  | sup_left _ _ ih1 ih2 => exact .inf_right ih1 ih2
  | inf_right _ _ ih1 ih2 => exact .sup_left ih1 ih2
  | sup_right_left _ ih => exact .inf_left_left ih
  | sup_right_right _ ih => exact .inf_left_right ih
  | inf_left_left _ ih => exact .sup_right_left ih
  | inf_left_right _ ih => exact .sup_right_right ih

lemma wle_var_var {X : Type u} {x y : X} (h : wle (var x) (var y)) : x = y := by
  cases h; rfl

lemma wle_var_sup {X : Type u} {x : X} {t₁ t₂ : Term X}
    (h : wle (var x) (sup t₁ t₂)) : wle (var x) t₁ ∨ wle (var x) t₂ := by
  cases h with
  | sup_right_left h1 => exact Or.inl h1
  | sup_right_right h2 => exact Or.inr h2

lemma wle_inf_var {X : Type u} {s₁ s₂ : Term X} {x : X}
    (h : wle (inf s₁ s₂) (var x)) : wle s₁ (var x) ∨ wle s₂ (var x) := by
  cases h with
  | inf_left_left h1 => exact Or.inl h1
  | inf_left_right h2 => exact Or.inr h2

lemma wle_inf_sup {X : Type u} {s₁ s₂ t₁ t₂ : Term X}
    (h : wle (inf s₁ s₂) (sup t₁ t₂)) :
    wle s₁ (sup t₁ t₂) ∨ wle s₂ (sup t₁ t₂) ∨ wle (inf s₁ s₂) t₁ ∨ wle (inf s₁ s₂) t₂ := by
  cases h with
  | inf_left_left h1 => exact Or.inl h1
  | inf_left_right h2 => exact Or.inr (Or.inl h2)
  | sup_right_left h3 => exact Or.inr (Or.inr (Or.inl h3))
  | sup_right_right h4 => exact Or.inr (Or.inr (Or.inr h4))

def weqSetoid (X : Type u) : Setoid (Term X) where
  r s t := wle s t ∧ wle t s
  iseqv :=
    { refl := fun t => ⟨wle_refl t, wle_refl t⟩
      symm := fun h => ⟨h.2, h.1⟩
      trans := fun h1 h2 => ⟨wle_trans h1.1 h2.1, wle_trans h2.2 h1.2⟩ }

end Term

/-- The syntactic free lattice on `X`, as the quotient of formal terms by Whitman equivalence. -/
def FL (X : Type u) : Type u := Quotient (Term.weqSetoid X)

namespace FL

def mk {X : Type u} (t : Term X) : FL X := Quotient.mk (Term.weqSetoid X) t

def gen {X : Type u} (x : X) : FL X := mk (Term.var x)

lemma ind {X : Type u} {P : FL X → Prop} (h : ∀ t : Term X, P (mk t)) (w : FL X) : P w :=
  Quotient.inductionOn w h

lemma ind₂ {X : Type u} {P : FL X → FL X → Prop}
    (h : ∀ s t : Term X, P (mk s) (mk t)) (a b : FL X) : P a b :=
  Quotient.inductionOn₂ a b h

lemma ind₃ {X : Type u} {P : FL X → FL X → FL X → Prop}
    (h : ∀ r s t : Term X, P (mk r) (mk s) (mk t)) (a b c : FL X) : P a b c :=
  Quotient.inductionOn₃ a b c h

instance {X : Type u} : Lattice (FL X) where
  le := Quotient.lift₂ Term.wle (fun _ _ _ _ h1 h2 =>
    propext ⟨fun h => Term.wle_trans h1.2 (Term.wle_trans h h2.1),
             fun h => Term.wle_trans h1.1 (Term.wle_trans h h2.2)⟩)
  le_refl a := Quotient.inductionOn a Term.wle_refl
  le_trans a b c := Quotient.inductionOn₃ a b c (fun _ _ _ => Term.wle_trans)
  le_antisymm a b := Quotient.inductionOn₂ a b (fun _ _ h1 h2 => Quotient.sound ⟨h1, h2⟩)
  sup := Quotient.lift₂ (fun s t => mk (Term.sup s t)) (fun _ _ _ _ h1 h2 =>
    Quotient.sound ⟨.sup_left (.sup_right_left h1.1) (.sup_right_right h2.1),
                    .sup_left (.sup_right_left h1.2) (.sup_right_right h2.2)⟩)
  le_sup_left a b := Quotient.inductionOn₂ a b (fun s _ => Term.wle.sup_right_left (Term.wle_refl s))
  le_sup_right a b := Quotient.inductionOn₂ a b (fun _ t => Term.wle.sup_right_right (Term.wle_refl t))
  sup_le a b c := Quotient.inductionOn₃ a b c (fun _ _ _ h1 h2 => Term.wle.sup_left h1 h2)
  inf := Quotient.lift₂ (fun s t => mk (Term.inf s t)) (fun _ _ _ _ h1 h2 =>
    Quotient.sound ⟨.inf_right (.inf_left_left h1.1) (.inf_left_right h2.1),
                    .inf_right (.inf_left_left h1.2) (.inf_left_right h2.2)⟩)
  inf_le_left a b := Quotient.inductionOn₂ a b (fun s _ => Term.wle.inf_left_left (Term.wle_refl s))
  inf_le_right a b := Quotient.inductionOn₂ a b (fun _ t => Term.wle.inf_left_right (Term.wle_refl t))
  le_inf a b c := Quotient.inductionOn₃ a b c (fun _ _ _ h1 h2 => Term.wle.inf_right h1 h2)

lemma mk_le_mk {X : Type u} {s t : Term X} : mk s ≤ mk t ↔ Term.wle s t := Iff.rfl
lemma mk_var {X : Type u} (x : X) : mk (Term.var x) = gen x := rfl
lemma mk_sup {X : Type u} (s t : Term X) : mk (Term.sup s t) = mk s ⊔ mk t := rfl
lemma mk_inf {X : Type u} (s t : Term X) : mk (Term.inf s t) = mk s ⊓ mk t := rfl

lemma whitman {X : Type u} {a b c d : FL X} (h : a ⊓ b ≤ c ⊔ d) :
    a ≤ c ⊔ d ∨ b ≤ c ⊔ d ∨ a ⊓ b ≤ c ∨ a ⊓ b ≤ d := by
  induction a using ind with | h s₁ =>
  induction b using ind with | h s₂ =>
  induction c using ind with | h t₁ =>
  induction d using ind with | h t₂ =>
  exact Term.wle_inf_sup h

lemma gen_le_gen {X : Type u} {x y : X} : gen x ≤ gen y ↔ x = y :=
  ⟨Term.wle_var_var, fun h => h ▸ le_rfl⟩

lemma gen_injective {X : Type u} : Function.Injective (gen : X → FL X) :=
  fun _ _ h => gen_le_gen.mp h.le

lemma gen_le_sup {X : Type u} {x : X} {a b : FL X} (h : gen x ≤ a ⊔ b) :
    gen x ≤ a ∨ gen x ≤ b := by
  induction a using ind with | h t₁ =>
  induction b using ind with | h t₂ =>
  exact Term.wle_var_sup h

lemma inf_le_gen {X : Type u} {a b : FL X} {x : X} (h : a ⊓ b ≤ gen x) :
    a ≤ gen x ∨ b ≤ gen x := by
  induction a using ind with | h s₁ =>
  induction b using ind with | h s₂ =>
  exact Term.wle_inf_var h

/-- Universal property of `FL X` into any lattice `A` in any universe. -/
def lift {X : Type u} {A : Type w} [Lattice A] (f : X → A) : LatticeHom (FL X) A where
  toFun := Quotient.lift (Term.eval f) (fun _ _ h =>
    le_antisymm (Term.wle_eval f h.1) (Term.wle_eval f h.2))
  map_sup' a b := Quotient.inductionOn₂ a b (fun _ _ => rfl)
  map_inf' a b := Quotient.inductionOn₂ a b (fun _ _ => rfl)

@[simp] lemma lift_gen {X : Type u} {A : Type w} [Lattice A] (f : X → A) (x : X) :
    lift f (gen x) = f x := rfl

lemma hom_ext {X : Type u} {A : Type w} [Lattice A] {φ ψ : LatticeHom (FL X) A}
    (h : ∀ x, φ (gen x) = ψ (gen x)) : φ = ψ := by
  ext a
  induction a using ind with | h t =>
  induction t with
  | var x => exact h x
  | sup s t ih1 ih2 => rw [mk_sup, map_sup, map_sup, ih1, ih2]
  | inf s t ih1 ih2 => rw [mk_inf, map_inf, map_inf, ih1, ih2]

lemma isFreeOn (X : Type u) : OMA.S_arxiv_2611_18541.IsFreeOn (gen : X → FL X) :=
  fun _ _ assign => ⟨lift assign, lift_gen assign,
    fun _ h => hom_ext (fun x => (h x).trans (lift_gen assign x).symm)⟩

/-- Order-reversing involution `dual : FL X → FL X` fixing generators. -/
def dual {X : Type u} : FL X → FL X :=
  Quotient.lift (fun t => mk t.dual) (fun _ _ h =>
    Quotient.sound ⟨Term.wle_dual h.2, Term.wle_dual h.1⟩)

@[simp] lemma dual_mk {X : Type u} (t : Term X) : dual (mk t) = mk t.dual := rfl
@[simp] lemma dual_gen {X : Type u} (x : X) : dual (gen x) = gen x := rfl
@[simp] lemma dual_dual {X : Type u} (a : FL X) : dual (dual a) = a := by
  induction a using ind with | h t => simp [dual_mk]
@[simp] lemma dual_sup {X : Type u} (a b : FL X) : dual (a ⊔ b) = dual a ⊓ dual b := by
  induction a using ind with | h s =>
  induction b using ind with | h t => rfl
@[simp] lemma dual_inf {X : Type u} (a b : FL X) : dual (a ⊓ b) = dual a ⊔ dual b := by
  induction a using ind with | h s =>
  induction b using ind with | h t => rfl
lemma dual_le_dual {X : Type u} {a b : FL X} : dual a ≤ dual b ↔ b ≤ a := by
  induction a using ind with | h s =>
  induction b using ind with | h t =>
  exact ⟨fun h => by simpa [mk_le_mk] using Term.wle_dual h, fun h => Term.wle_dual h⟩
lemma dual_injective {X : Type u} : Function.Injective (dual : FL X → FL X) :=
  Function.LeftInverse.injective dual_dual

/-- Dual of a lattice homomorphism `σ : FL X → FL Y`, defined as `dual ∘ σ ∘ dual`. -/
def dualHom {X : Type u} {Y : Type v} (σ : LatticeHom (FL X) (FL Y)) :
    LatticeHom (FL X) (FL Y) where
  toFun a := dual (σ (dual a))
  map_sup' a b := by simp [dual_sup, map_inf, dual_inf]
  map_inf' a b := by simp [dual_inf, map_sup, dual_sup]

@[simp] lemma dualHom_apply {X : Type u} {Y : Type v} (σ : LatticeHom (FL X) (FL Y)) (a : FL X) :
    dualHom σ a = dual (σ (dual a)) := rfl

lemma dualHom_injective {X : Type u} {Y : Type v} {σ : LatticeHom (FL X) (FL Y)}
    (hσ : Function.Injective σ) : Function.Injective (dualHom σ) :=
  dual_injective.comp (hσ.comp dual_injective)

lemma hom_reflects_le {A : Type u} {B : Type v} [Lattice A] [Lattice B]
    {σ : LatticeHom A B} (hσ : Function.Injective σ) {a b : A} (h : σ a ≤ σ b) : a ≤ b := by
  have h1 : σ (a ⊓ b) = σ a := by rw [map_inf, inf_eq_left.mpr h]
  exact inf_eq_left.mp (hσ h1)

/-- Corollary 1.6: a generator in the image of a homomorphism from a free lattice
is the image of a generator. -/
lemma gen_in_range {I : Type v} {X : Type u} (σ : LatticeHom (FL I) (FL X))
    {x : X} {w : FL I} (h : gen x = σ w) : ∃ i : I, gen x = σ (gen i) := by
  induction w using ind with | h t =>
  induction t with
  | var i => exact ⟨i, h⟩
  | sup a b ih1 ih2 =>
    rw [mk_sup, map_sup] at h
    rcases gen_le_sup h.le with h1 | h2
    · exact ih1 (le_antisymm h1 (le_sup_left.trans h.symm.le))
    · exact ih2 (le_antisymm h2 (le_sup_right.trans h.symm.le))
  | inf a b ih1 ih2 =>
    rw [mk_inf, map_inf] at h
    rcases inf_le_gen h.symm.le with h1 | h2
    · exact ih1 (le_antisymm (h.le.trans inf_le_left) h1)
    · exact ih2 (le_antisymm (h.le.trans inf_le_right) h2)

/-- Partition lemma in `FL (Fin 3)` at any generator `z` with other two `x, y`. -/
lemma partition_fin3 {x y z : Fin 3} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (w : FL (Fin 3)) : gen z ≤ w ∨ w ≤ gen x ⊔ gen y := by
  induction w using ind with | h t =>
  induction t with
  | var v =>
    have hcov : v = x ∨ v = y ∨ v = z := by omega
    rcases hcov with rfl | rfl | rfl
    · exact Or.inr le_sup_left
    · exact Or.inr le_sup_right
    · exact Or.inl le_rfl
  | sup a b ih1 ih2 =>
    rw [mk_sup]
    rcases ih1 with h1 | h1
    · exact Or.inl (h1.trans le_sup_left)
    · rcases ih2 with h2 | h2
      · exact Or.inl (h2.trans le_sup_right)
      · exact Or.inr (sup_le h1 h2)
  | inf a b ih1 ih2 =>
    rw [mk_inf]
    rcases ih1 with h1 | h1
    · rcases ih2 with h2 | h2
      · exact Or.inl (le_inf h1 h2)
      · exact Or.inr (inf_le_right.trans h2)
    · exact Or.inr (inf_le_left.trans h1)

/-! ### Part 2: Canonical joinands, canonical meetands, Lemma 9.13, and complexity -/

def IsJoinPrimeBelow {X : Type u} (w u : FL X) : Prop :=
  u ≤ w ∧ ∀ a b : FL X, a ⊔ b ≤ w → u ≤ a ⊔ b → u ≤ a ∨ u ≤ b

lemma IsJoinPrimeBelow.of_gen {X : Type u} {w : FL X} {x : X} (h : gen x ≤ w) :
    IsJoinPrimeBelow w (gen x) :=
  ⟨h, fun _ _ _ hle => gen_le_sup hle⟩

lemma IsJoinPrimeBelow.of_inf {X : Type u} {w u₁ u₂ : FL X}
    (hle : u₁ ⊓ u₂ ≤ w) (h1 : ¬ u₁ ≤ w) (h2 : ¬ u₂ ≤ w) :
    IsJoinPrimeBelow w (u₁ ⊓ u₂) := by
  refine ⟨hle, fun a b hab hinf => ?_⟩
  rcases whitman hinf with ha | hb | hc | hd
  · exact absurd (ha.trans hab) h1
  · exact absurd (hb.trans hab) h2
  · exact Or.inl hc
  · exact Or.inr hd

lemma IsJoinPrimeBelow.finset_sup' {X : Type u} {w u : FL X} (hu : IsJoinPrimeBelow w u)
    {T : Finset (FL X)} (hT : T.Nonempty) (hTw : T.sup' hT id ≤ w) (hle : u ≤ T.sup' hT id) :
    ∃ v ∈ T, u ≤ v := by
  classical
  induction hT using Finset.Nonempty.cons_induction with
  | singleton a => exact ⟨a, Finset.mem_singleton_self a, by simpa using hle⟩
  | cons a s has hs ih =>
    rw [Finset.sup'_cons hs] at hTw hle
    rcases hu.2 a (s.sup' hs id) hTw hle with h1 | h2
    · exact ⟨a, Finset.mem_cons_self a s, h1⟩
    · rcases ih (le_sup_right.trans hTw) h2 with ⟨v, hv, huv⟩
      exact ⟨v, Finset.mem_cons_of_mem hv, huv⟩

lemma decomp_join {X : Type u} (w : FL X) (t : Term X) (ht : mk t ≤ w) :
    ∃ (S : Finset (FL X)) (hS : S.Nonempty),
      mk t ≤ S.sup' hS id ∧
      (∀ u ∈ S, u ≤ w) ∧
      (∀ u ∈ S, (∃ x, u = gen x) ∨ (∃ u₁ u₂, u = u₁ ⊓ u₂ ∧ ¬ u₁ ≤ w ∧ ¬ u₂ ≤ w)) ∧
      (∀ u ∈ S, ∃ s : Term X, mk s = u ∧ s.size ≤ t.size) := by
  classical
  induction t with
  | var x =>
    refine ⟨{gen x}, Finset.singleton_nonempty _, by simp [mk_var], ?_, ?_, ?_⟩
    · intro u hu; simp at hu; subst hu; exact ht
    · intro u hu; simp at hu; subst hu; exact Or.inl ⟨x, rfl⟩
    · intro u hu; simp at hu; subst hu; exact ⟨Term.var x, rfl, le_rfl⟩
  | sup t₁ t₂ ih1 ih2 =>
    rw [mk_sup] at ht
    rcases ih1 (le_sup_left.trans ht) with ⟨S₁, hS₁, hle1, hbd1, hdich1, hsz1⟩
    rcases ih2 (le_sup_right.trans ht) with ⟨S₂, hS₂, hle2, hbd2, hdich2, hsz2⟩
    refine ⟨S₁ ∪ S₂, hS₁.mono Finset.subset_union_left, ?_, ?_, ?_, ?_⟩
    · rw [mk_sup, Finset.sup'_union hS₁ hS₂]
      exact sup_le_sup hle1 hle2
    · intro u hu
      rcases Finset.mem_union.mp hu with h1 | h2
      · exact hbd1 u h1
      · exact hbd2 u h2
    · intro u hu
      rcases Finset.mem_union.mp hu with h1 | h2
      · exact hdich1 u h1
      · exact hdich2 u h2
    · intro u hu
      rcases Finset.mem_union.mp hu with h1 | h2
      · rcases hsz1 u h1 with ⟨s, hs1, hs2⟩
        exact ⟨s, hs1, by simp [Term.size]; omega⟩
      · rcases hsz2 u h2 with ⟨s, hs1, hs2⟩
        exact ⟨s, hs1, by simp [Term.size]; omega⟩
  | inf t₁ t₂ ih1 ih2 =>
    by_cases h1 : mk t₁ ≤ w
    · rcases ih1 h1 with ⟨S₁, hS₁, hle1, hbd1, hdich1, hsz1⟩
      refine ⟨S₁, hS₁, (by rw [mk_inf]; exact inf_le_left.trans hle1), hbd1, hdich1, ?_⟩
      intro u hu
      rcases hsz1 u hu with ⟨s, hs1, hs2⟩
      exact ⟨s, hs1, by simp [Term.size]; omega⟩
    · by_cases h2 : mk t₂ ≤ w
      · rcases ih2 h2 with ⟨S₂, hS₂, hle2, hbd2, hdich2, hsz2⟩
        refine ⟨S₂, hS₂, (by rw [mk_inf]; exact inf_le_right.trans hle2), hbd2, hdich2, ?_⟩
        intro u hu
        rcases hsz2 u hu with ⟨s, hs1, hs2⟩
        exact ⟨s, hs1, by simp [Term.size]; omega⟩
      · refine ⟨{mk (Term.inf t₁ t₂)}, Finset.singleton_nonempty _, by simp, ?_, ?_, ?_⟩
        · intro u hu; simp at hu; subst hu; exact ht
        · intro u hu; simp at hu; subst hu
          exact Or.inr ⟨mk t₁, mk t₂, rfl, h1, h2⟩
        · intro u hu; simp at hu; subst hu
          exact ⟨Term.inf t₁ t₂, rfl, le_rfl⟩

open Classical in
noncomputable def maxElts {α : Type*} [PartialOrder α] (S : Finset α) : Finset α :=
  S.filter (fun u => ∀ v ∈ S, u ≤ v → u = v)

lemma exists_maxElts_ge {α : Type*} [PartialOrder α] {S : Finset α} {s : α} (hs : s ∈ S) :
    ∃ u ∈ maxElts S, s ≤ u := by
  classical
  induction hn : (S.filter (fun v => s ≤ v)).card using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    by_cases hmax : ∀ v ∈ S, s ≤ v → s = v
    · exact ⟨s, Finset.mem_filter.mpr ⟨hs, hmax⟩, le_rfl⟩
    · push Not at hmax
      rcases hmax with ⟨t, htS, hst, hne⟩
      have hsub : S.filter (fun v => t ≤ v) ⊂ S.filter (fun v => s ≤ v) := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨s, Finset.mem_filter.mpr ⟨hs, le_rfl⟩, fun h =>
            hne (le_antisymm hst (Finset.mem_filter.mp h).2)⟩
        · intro v hv
          rcases Finset.mem_filter.mp hv with ⟨hvS, htv⟩
          exact Finset.mem_filter.mpr ⟨hvS, hst.trans htv⟩
      have hlt : (S.filter (fun v => t ≤ v)).card < n := hn ▸ Finset.card_lt_card hsub
      rcases ih _ hlt htS rfl with ⟨u, hu, htu⟩
      exact ⟨u, hu, hst.trans htu⟩

def IsCanonJoin {X : Type u} (w : FL X) (S : Finset (FL X)) : Prop :=
  ∃ hS : S.Nonempty,
    S.sup' hS id = w ∧
    (∀ u ∈ S, ∀ v ∈ S, u ≤ v → u = v) ∧
    (∀ u ∈ S, IsJoinPrimeBelow w u)

lemma isCanonJoin_unique {X : Type u} {w : FL X} {S₁ S₂ : Finset (FL X)}
    (h1 : IsCanonJoin w S₁) (h2 : IsCanonJoin w S₂) : S₁ = S₂ := by
  rcases h1 with ⟨hS₁, hsup1, hanti1, hjp1⟩
  rcases h2 with ⟨hS₂, hsup2, hanti2, hjp2⟩
  ext u
  constructor
  · intro hu
    have hle : u ≤ S₂.sup' hS₂ id := hsup2.symm ▸ (hjp1 u hu).1
    rcases (hjp1 u hu).finset_sup' hS₂ hsup2.le hle with ⟨v, hv, huv⟩
    have hle2 : v ≤ S₁.sup' hS₁ id := hsup1.symm ▸ (hjp2 v hv).1
    rcases (hjp2 v hv).finset_sup' hS₁ hsup1.le hle2 with ⟨u', hu', hvu'⟩
    have heq : u = u' := hanti1 u hu u' hu' (huv.trans hvu')
    have : u = v := le_antisymm huv (heq ▸ hvu')
    exact this ▸ hv
  · intro hu
    have hle : u ≤ S₁.sup' hS₁ id := hsup1.symm ▸ (hjp2 u hu).1
    rcases (hjp2 u hu).finset_sup' hS₁ hsup1.le hle with ⟨v, hv, huv⟩
    have hle2 : v ≤ S₂.sup' hS₂ id := hsup2.symm ▸ (hjp1 v hv).1
    rcases (hjp1 v hv).finset_sup' hS₂ hsup2.le hle2 with ⟨u', hu', hvu'⟩
    have heq : u = u' := hanti2 u hu u' hu' (huv.trans hvu')
    have : u = v := le_antisymm huv (heq ▸ hvu')
    exact this ▸ hv

lemma exists_isCanonJoin_of_term {X : Type u} (w : FL X) (t : Term X) (ht : mk t = w) :
    ∃ S : Finset (FL X),
      IsCanonJoin w S ∧
      (∀ u ∈ S, (∃ x, u = gen x) ∨ (∃ u₁ u₂, u = u₁ ⊓ u₂ ∧ ¬ u₁ ≤ w ∧ ¬ u₂ ≤ w)) ∧
      (∀ u ∈ S, ∃ s : Term X, mk s = u ∧ s.size ≤ t.size) := by
  classical
  rcases decomp_join w t ht.le with ⟨S0, hS0, hle, hbd, hdich, hsz⟩
  let S := maxElts S0
  have hSsub : S ⊆ S0 := Finset.filter_subset _ _
  rcases hS0 with ⟨s0, hs0⟩
  rcases exists_maxElts_ge hs0 with ⟨u0, hu0, _⟩
  have hS : S.Nonempty := ⟨u0, hu0⟩
  have hsup : S.sup' hS id = w := by
    apply le_antisymm
    · exact Finset.sup'_le hS _ (fun u hu => hbd u (hSsub hu))
    · rw [← ht]
      refine hle.trans (Finset.sup'_le ⟨s0, hs0⟩ _ (fun s hs => ?_))
      rcases exists_maxElts_ge hs with ⟨u, hu, hsu⟩
      exact hsu.trans (Finset.le_sup' (f := id) hu)
  have hanti : ∀ u ∈ S, ∀ v ∈ S, u ≤ v → u = v := by
    intro u hu v hv huv
    exact (Finset.mem_filter.mp hu).2 v (hSsub hv) huv
  have hjp : ∀ u ∈ S, IsJoinPrimeBelow w u := by
    intro u hu
    rcases hdich u (hSsub hu) with ⟨x, rfl⟩ | ⟨u₁, u₂, rfl, h1, h2⟩
    · exact IsJoinPrimeBelow.of_gen (hbd _ (hSsub hu))
    · exact IsJoinPrimeBelow.of_inf (hbd _ (hSsub hu)) h1 h2
  exact ⟨S, ⟨hS, hsup, hanti, hjp⟩, fun u hu => hdich u (hSsub hu), fun u hu => hsz u (hSsub hu)⟩

lemma exists_isCanonJoin {X : Type u} (w : FL X) :
    ∃ S : Finset (FL X),
      IsCanonJoin w S ∧
      (∀ u ∈ S, (∃ x, u = gen x) ∨ (∃ u₁ u₂, u = u₁ ⊓ u₂ ∧ ¬ u₁ ≤ w ∧ ¬ u₂ ≤ w)) := by
  induction w using ind with | h t =>
  rcases exists_isCanonJoin_of_term (mk t) t rfl with ⟨S, h1, h2, _⟩
  exact ⟨S, h1, h2⟩

/-- Canonical joinands of `w : FL X`. -/
noncomputable def J {X : Type u} (w : FL X) : Finset (FL X) :=
  Classical.choose (exists_isCanonJoin w)

lemma J_isCanonJoin {X : Type u} (w : FL X) : IsCanonJoin w (J w) :=
  (Classical.choose_spec (exists_isCanonJoin w)).1

lemma J_dichotomy {X : Type u} (w : FL X) {u : FL X} (hu : u ∈ J w) :
    (∃ x, u = gen x) ∨ (∃ u₁ u₂, u = u₁ ⊓ u₂ ∧ ¬ u₁ ≤ w ∧ ¬ u₂ ≤ w) :=
  (Classical.choose_spec (exists_isCanonJoin w)).2 u hu

lemma J_eq_of_isCanonJoin {X : Type u} {w : FL X} {S : Finset (FL X)}
    (hS : IsCanonJoin w S) : J w = S :=
  isCanonJoin_unique (J_isCanonJoin w) hS

lemma J_nonempty {X : Type u} (w : FL X) : (J w).Nonempty := (J_isCanonJoin w).1

lemma J_sup' {X : Type u} (w : FL X) : (J w).sup' (J_nonempty w) id = w :=
  (J_isCanonJoin w).2.1

lemma J_antichain {X : Type u} {w u v : FL X} (hu : u ∈ J w) (hv : v ∈ J w) (h : u ≤ v) :
    u = v :=
  (J_isCanonJoin w).2.2.1 u hu v hv h

lemma J_prime {X : Type u} {w u : FL X} (hu : u ∈ J w) : IsJoinPrimeBelow w u :=
  (J_isCanonJoin w).2.2.2 u hu

lemma J_le {X : Type u} {w u : FL X} (hu : u ∈ J w) : u ≤ w := (J_prime hu).1

lemma J_gen {X : Type u} (x : X) : J (gen x) = {gen x} := by
  refine J_eq_of_isCanonJoin ⟨Finset.singleton_nonempty _, by simp, ?_, ?_⟩
  · intro u hu v hv _; simp at hu hv; exact hu.trans hv.symm
  · intro u hu; simp at hu; subst hu; exact IsJoinPrimeBelow.of_gen le_rfl

lemma J_eq_singleton_iff {X : Type u} {w : FL X} : J w = {w} ↔ (J w).card = 1 := by
  constructor
  · intro h; simp [h]
  · intro h
    rcases Finset.card_eq_one.mp h with ⟨u, hu⟩
    have hsup := J_sup' w
    have : u = w := by simpa [hu] using hsup
    exact this ▸ hu

lemma J_lt_of_two_le {X : Type u} {w u : FL X} (hcard : 2 ≤ (J w).card) (hu : u ∈ J w) :
    u < w := by
  refine lt_of_le_of_ne (J_le hu) (fun heq => ?_)
  subst heq
  have : J u = {u} := by
    ext v
    simp only [Finset.mem_singleton]
    exact ⟨fun hv => J_antichain hv hu (J_le hv), fun hv => hv ▸ hu⟩
  rw [this, Finset.card_singleton] at hcard
  omega

lemma exists_proper_sup_of_two_le_J {X : Type u} {w : FL X} (hcard : 2 ≤ (J w).card) :
    ∃ a b : FL X, w = a ⊔ b ∧ a < w ∧ b < w := by
  classical
  rcases J_nonempty w with ⟨a, ha⟩
  have hne : ((J w).erase a).Nonempty := by
    have h1 : 1 ≤ ((J w).erase a).card := by
      rw [Finset.card_erase_of_mem ha]; omega
    exact Finset.card_pos.mp (by omega)
  let b := ((J w).erase a).sup' hne id
  refine ⟨a, b, ?_, J_lt_of_two_le hcard ha, ?_⟩
  · apply le_antisymm
    · rw [← J_sup' w]
      refine Finset.sup'_le (J_nonempty w) _ (fun u hu => ?_)
      by_cases hua : u = a
      · exact hua ▸ le_sup_left
      · exact le_sup_of_le_right (Finset.le_sup' (f := id) (Finset.mem_erase.mpr ⟨hua, hu⟩))
    · exact sup_le (J_le ha) (Finset.sup'_le hne _ (fun u hu => J_le (Finset.mem_of_mem_erase hu)))
  · have hble : b ≤ w := Finset.sup'_le hne _ (fun u hu => J_le (Finset.mem_of_mem_erase hu))
    refine lt_of_le_of_ne hble (fun hbw => ?_)
    have hab : a ≤ b := hbw ▸ J_le ha
    rcases (J_prime ha).finset_sup' hne hble hab with ⟨v, hv, hav⟩
    have hvJ : v ∈ J w := Finset.mem_of_mem_erase hv
    exact (Finset.ne_of_mem_erase hv) (J_antichain ha hvJ hav).symm

/-- Canonical meetands of `w : FL X`, defined via duality. -/
noncomputable def M {X : Type u} (w : FL X) : Finset (FL X) := by
  classical
  exact (J (dual w)).image dual

lemma mem_M_iff {X : Type u} {w u : FL X} : u ∈ M w ↔ dual u ∈ J (dual w) := by
  classical
  simp only [M, Finset.mem_image]
  exact ⟨fun ⟨v, hv, hvu⟩ => by rw [← hvu, dual_dual]; exact hv,
         fun h => ⟨dual u, h, dual_dual u⟩⟩

lemma M_card {X : Type u} (w : FL X) : (M w).card = (J (dual w)).card := by
  classical
  exact Finset.card_image_of_injective _ dual_injective

lemma M_nonempty {X : Type u} (w : FL X) : (M w).Nonempty := by
  rcases J_nonempty (dual w) with ⟨u, hu⟩
  exact ⟨dual u, mem_M_iff.mpr (by simpa using hu)⟩

lemma M_antichain {X : Type u} {w u v : FL X} (hu : u ∈ M w) (hv : v ∈ M w) (h : u ≤ v) :
    u = v :=
  dual_injective (J_antichain (mem_M_iff.mp hv) (mem_M_iff.mp hu) (dual_le_dual.mpr h)).symm

lemma M_le {X : Type u} {w u : FL X} (hu : u ∈ M w) : w ≤ u :=
  dual_le_dual.mp (J_le (mem_M_iff.mp hu))

lemma M_inf' {X : Type u} (w : FL X) : (M w).inf' (M_nonempty w) id = w := by
  apply le_antisymm
  · rw [← dual_le_dual, ← J_sup' (dual w)]
    refine Finset.sup'_le (J_nonempty (dual w)) _ (fun u hu => ?_)
    have hdu : dual u ∈ M w := mem_M_iff.mpr (by simpa using hu)
    have h1 : (M w).inf' (M_nonempty w) id ≤ dual u := Finset.inf'_le (f := id) hdu
    have h2 : dual (dual u) ≤ dual ((M w).inf' (M_nonempty w) id) := dual_le_dual.mpr h1
    simpa [dual_dual] using h2
  · exact Finset.le_inf' (M_nonempty w) _ (fun u hu => M_le hu)

lemma M_gen {X : Type u} (x : X) : M (gen x) = {gen x} := by
  ext u
  rw [mem_M_iff, dual_gen, J_gen, Finset.mem_singleton, Finset.mem_singleton]
  exact ⟨fun h => dual_injective (h.trans (dual_gen x).symm), fun h => h ▸ dual_gen x⟩

lemma M_gt_of_two_le {X : Type u} {w u : FL X} (hcard : 2 ≤ (M w).card) (hu : u ∈ M w) :
    w < u := by
  rw [M_card] at hcard
  have hlt := J_lt_of_two_le hcard (mem_M_iff.mp hu)
  exact lt_of_le_of_ne (dual_le_dual.mp hlt.le) (fun heq => hlt.ne (heq ▸ rfl))

lemma not_both_proper {X : Type u} (w : FL X) : ¬ (2 ≤ (J w).card ∧ 2 ≤ (M w).card) := by
  rintro ⟨hJ, hM⟩
  rcases exists_proper_sup_of_two_le_J hJ with ⟨a, b, hab, haw, hbw⟩
  rw [M_card] at hM
  rcases exists_proper_sup_of_two_le_J hM with ⟨c', d', hcd', hc', hd'⟩
  let c := dual c'
  let d := dual d'
  have hcd : w = c ⊓ d := by
    have := congrArg dual hcd'
    simpa [dual_dual, dual_sup, c, d] using this
  have hwc : w < c := lt_of_le_of_ne (dual_le_dual.mp (by simpa [c] using hc'.le))
    (fun h => hc'.ne (by rw [h]; simp [c]))
  have hwd : w < d := lt_of_le_of_ne (dual_le_dual.mp (by simpa [d] using hd'.le))
    (fun h => hd'.ne (by rw [h]; simp [d]))
  have hle : c ⊓ d ≤ a ⊔ b := by rw [← hcd, ← hab]
  rcases whitman hle with h1 | h2 | h3 | h4
  · exact hwc.not_ge (hab ▸ h1)
  · exact hwd.not_ge (hab ▸ h2)
  · exact haw.not_ge (hcd ▸ h3)
  · exact hbw.not_ge (hcd ▸ h4)

lemma trichotomy {X : Type u} (w : FL X) :
    (∃ x, w = gen x) ∨ 2 ≤ (J w).card ∨ 2 ≤ (M w).card := by
  by_cases hgen : ∃ x, w = gen x
  · exact Or.inl hgen
  · by_cases hJ : 2 ≤ (J w).card
    · exact Or.inr (Or.inl hJ)
    · right; right
      have hcard1 : (J w).card = 1 := by
        have := (J_nonempty w).card_pos; omega
      have hJw : J w = {w} := J_eq_singleton_iff.mpr hcard1
      have hwJ : w ∈ J w := by simp [hJw]
      rcases J_dichotomy w hwJ with hx | ⟨u₁, u₂, heq, h1, h2⟩
      · exact absurd hx hgen
      · rw [M_card]
        by_contra hM
        have hMc1 : (J (dual w)).card = 1 := by
          have := (J_nonempty (dual w)).card_pos; omega
        have hJM : J (dual w) = {dual w} := J_eq_singleton_iff.mpr hMc1
        have hjp : IsJoinPrimeBelow (dual w) (dual w) := J_prime (by simp [hJM])
        have hdw : dual w = dual u₁ ⊔ dual u₂ := by rw [heq, dual_inf]
        rcases hjp.2 (dual u₁) (dual u₂) hdw.symm.le hdw.le with hdu1 | hdu2
        · exact h1 (dual_le_dual.mp hdu1)
        · exact h2 (dual_le_dual.mp hdu2)

/-- FJN Lemma 9.13 (join case): an embedding sends every non-generator canonical joinand
to a canonical joinand of the image. -/
lemma map_mem_J {X : Type u} {Y : Type v} {σ : LatticeHom (FL X) (FL Y)}
    (hσ : Function.Injective σ) {w u : FL X} (hu : u ∈ J w) (hng : ¬ ∃ x, u = gen x) :
    σ u ∈ J (σ w) := by
  classical
  rcases J_dichotomy w hu with hx | ⟨u₁, u₂, rfl, h1, h2⟩
  · exact absurd hx hng
  · have hle : σ (u₁ ⊓ u₂) ≤ σ w := OrderHomClass.mono σ (J_le hu)
    have h1' : ¬ σ u₁ ≤ σ w := fun h => h1 (hom_reflects_le hσ h)
    have h2' : ¬ σ u₂ ≤ σ w := fun h => h2 (hom_reflects_le hσ h)
    have hjp : IsJoinPrimeBelow (σ w) (σ (u₁ ⊓ u₂)) := by
      rw [map_inf] at hle ⊢
      exact IsJoinPrimeBelow.of_inf hle h1' h2'
    have hle_sup : σ (u₁ ⊓ u₂) ≤ (J (σ w)).sup' (J_nonempty (σ w)) id :=
      (J_sup' (σ w)).symm ▸ hjp.1
    rcases hjp.finset_sup' (J_nonempty (σ w)) (J_sup' (σ w)).le hle_sup with ⟨v, hv, huv⟩
    have himg : ((J w).image σ).Nonempty := (J_nonempty w).image σ
    have himg_sup : ((J w).image σ).sup' himg id = σ w := by
      rw [Finset.sup'_image]
      exact (map_finset_sup' σ (J_nonempty w) id).symm.trans (congrArg σ (J_sup' w))
    have hvle : v ≤ ((J w).image σ).sup' himg id := himg_sup.symm ▸ J_le hv
    rcases (J_prime hv).finset_sup' himg himg_sup.le hvle with ⟨y, hy, hvy⟩
    rcases Finset.mem_image.mp hy with ⟨u', hu', rfl⟩
    have huu' : u₁ ⊓ u₂ ≤ u' := hom_reflects_le hσ (huv.trans hvy)
    have heq : u₁ ⊓ u₂ = u' := J_antichain hu hu' huu'
    have : σ (u₁ ⊓ u₂) = v := le_antisymm huv (heq ▸ hvy)
    exact this ▸ hv

/-- FJN Lemma 9.13 (meet case), derived via duality. -/
lemma map_mem_M {X : Type u} {Y : Type v} {σ : LatticeHom (FL X) (FL Y)}
    (hσ : Function.Injective σ) {w u : FL X} (hu : u ∈ M w) (hng : ¬ ∃ x, u = gen x) :
    σ u ∈ M (σ w) := by
  rw [mem_M_iff]
  have hdu : dual u ∈ J (dual w) := mem_M_iff.mp hu
  have hng' : ¬ ∃ x, dual u = gen x := fun ⟨x, hx⟩ =>
    hng ⟨x, dual_injective (hx.trans (dual_gen x).symm)⟩
  have h := map_mem_J (dualHom_injective hσ) hdu hng'
  simpa [dualHom_apply, dual_dual] using h

/-! ### Minimum term size and complexity -/

lemma exists_term_size {X : Type u} (w : FL X) : ∃ n : ℕ, ∃ t : Term X, mk t = w ∧ t.size = n := by
  induction w using ind with | h t => exact ⟨t.size, t, rfl, rfl⟩

open Classical in
noncomputable def minSize {X : Type u} (w : FL X) : ℕ :=
  Nat.find (exists_term_size w)

lemma minSize_spec {X : Type u} (w : FL X) :
    ∃ t : Term X, mk t = w ∧ t.size = minSize w := by
  classical
  exact Nat.find_spec (exists_term_size w)

lemma minSize_le {X : Type u} {w : FL X} (t : Term X) (ht : mk t = w) :
    minSize w ≤ t.size := by
  classical
  exact Nat.find_min' (exists_term_size w) ⟨t, ht, rfl⟩

lemma minSize_dual {X : Type u} (w : FL X) : minSize (dual w) = minSize w := by
  apply le_antisymm
  · rcases minSize_spec w with ⟨t, ht, hsz⟩
    rw [← hsz, ← Term.size_dual t]
    exact minSize_le t.dual (by rw [← dual_mk, ht])
  · rcases minSize_spec (dual w) with ⟨t, ht, hsz⟩
    rw [← hsz, ← Term.size_dual t]
    exact minSize_le t.dual (by rw [← dual_mk, ht, dual_dual])

lemma minSize_lt_of_mem_J {X : Type u} {w u : FL X} (hcard : 2 ≤ (J w).card) (hu : u ∈ J w) :
    minSize u < minSize w := by
  rcases minSize_spec w with ⟨t, ht, hsz⟩
  cases t with
  | var x =>
    rw [mk_var] at ht; subst ht
    rw [J_gen, Finset.card_singleton] at hcard; omega
  | inf t₁ t₂ =>
    rcases exists_proper_sup_of_two_le_J hcard with ⟨a, b, hab, haw, hbw⟩
    have hle : mk t₁ ⊓ mk t₂ ≤ a ⊔ b := by rw [← mk_inf, ht, ← hab]
    rcases whitman hle with h1 | h2 | h3 | h4
    · have heq : mk t₁ = w := le_antisymm (hab ▸ h1) (by rw [← ht, mk_inf]; exact inf_le_left)
      have := minSize_le t₁ heq
      simp [Term.size] at hsz; omega
    · have heq : mk t₂ = w := le_antisymm (hab ▸ h2) (by rw [← ht, mk_inf]; exact inf_le_right)
      have := minSize_le t₂ heq
      simp [Term.size] at hsz; omega
    · exact absurd (ht ▸ h3) haw.not_ge
    · exact absurd (ht ▸ h4) hbw.not_ge
  | sup t₁ t₂ =>
    rw [mk_sup] at ht
    rcases decomp_join w t₁ (ht ▸ le_sup_left) with ⟨S₁, hS₁, hle1, hbd1, hdich1, hsz1⟩
    rcases decomp_join w t₂ (ht ▸ le_sup_right) with ⟨S₂, hS₂, hle2, hbd2, hdich2, hsz2⟩
    classical
    let S0 := S₁ ∪ S₂
    let S := maxElts S0
    have hSsub : S ⊆ S0 := Finset.filter_subset _ _
    rcases hS₁ with ⟨s1, hs1⟩
    rcases exists_maxElts_ge (Finset.mem_union_left S₂ hs1) with ⟨u0, hu0, _⟩
    have hS : S.Nonempty := ⟨u0, hu0⟩
    have hsup : S.sup' hS id = w := by
      apply le_antisymm
      · refine Finset.sup'_le hS _ (fun v hv => ?_)
        rcases Finset.mem_union.mp (hSsub hv) with h1 | h2
        · exact hbd1 v h1
        · exact hbd2 v h2
      · rw [← ht]
        refine sup_le ?_ ?_
        · refine hle1.trans (Finset.sup'_le ⟨s1, hs1⟩ _ (fun s hs => ?_))
          rcases exists_maxElts_ge (Finset.mem_union_left S₂ hs) with ⟨v, hv, hsv⟩
          exact hsv.trans (Finset.le_sup' (f := id) hv)
        · refine hle2.trans (Finset.sup'_le hS₂ _ (fun s hs => ?_))
          rcases exists_maxElts_ge (Finset.mem_union_right S₁ hs) with ⟨v, hv, hsv⟩
          exact hsv.trans (Finset.le_sup' (f := id) hv)
    have hcanon : IsCanonJoin w S := by
      refine ⟨hS, hsup, fun a ha b hb hab => (Finset.mem_filter.mp ha).2 b (hSsub hb) hab, ?_⟩
      intro v hv
      rcases Finset.mem_union.mp (hSsub hv) with h1 | h2
      · rcases hdich1 v h1 with ⟨x, rfl⟩ | ⟨a, b, rfl, ha, hb⟩
        · exact IsJoinPrimeBelow.of_gen (hbd1 _ h1)
        · exact IsJoinPrimeBelow.of_inf (hbd1 _ h1) ha hb
      · rcases hdich2 v h2 with ⟨x, rfl⟩ | ⟨a, b, rfl, ha, hb⟩
        · exact IsJoinPrimeBelow.of_gen (hbd2 _ h2)
        · exact IsJoinPrimeBelow.of_inf (hbd2 _ h2) ha hb
    have hJS : J w = S := J_eq_of_isCanonJoin hcanon
    rw [hJS] at hu
    rcases Finset.mem_union.mp (hSsub hu) with h1 | h2
    · rcases hsz1 u h1 with ⟨s, hs1, hs2⟩
      have := minSize_le s hs1
      simp [Term.size] at hsz; omega
    · rcases hsz2 u h2 with ⟨s, hs1, hs2⟩
      have := minSize_le s hs1
      simp [Term.size] at hsz; omega

lemma minSize_lt_of_mem_M {X : Type u} {w u : FL X} (hcard : 2 ≤ (M w).card) (hu : u ∈ M w) :
    minSize u < minSize w := by
  rw [← minSize_dual u, ← minSize_dual w]
  rw [M_card] at hcard
  exact minSize_lt_of_mem_J hcard (mem_M_iff.mp hu)

/-- Complexity of an element of `FL X`, equal to the depth of its canonical tree. -/
noncomputable def complexity {X : Type u} (w : FL X) : ℕ :=
  if hJ : 2 ≤ (J w).card then
    1 + (J w).sup (fun u => if minSize u < minSize w then complexity u else 0)
  else if hM : 2 ≤ (M w).card then
    1 + (M w).sup (fun u => if minSize u < minSize w then complexity u else 0)
  else 0
termination_by minSize w

lemma complexity_of_proper_J {X : Type u} {w : FL X} (hJ : 2 ≤ (J w).card) :
    complexity w = 1 + (J w).sup complexity := by
  rw [complexity, dif_pos hJ]
  congr 1
  refine Finset.sup_congr rfl (fun u hu => ?_)
  rw [if_pos (minSize_lt_of_mem_J hJ hu)]

lemma complexity_of_proper_M {X : Type u} {w : FL X} (hM : 2 ≤ (M w).card) :
    complexity w = 1 + (M w).sup complexity := by
  have hnotJ : ¬ 2 ≤ (J w).card := fun hJ => not_both_proper w ⟨hJ, hM⟩
  rw [complexity, dif_neg hnotJ, dif_pos hM]
  congr 1
  refine Finset.sup_congr rfl (fun u hu => ?_)
  rw [if_pos (minSize_lt_of_mem_M hM hu)]

lemma complexity_gen {X : Type u} (x : X) : complexity (gen x) = 0 := by
  have hJ : ¬ 2 ≤ (J (gen x)).card := by rw [J_gen, Finset.card_singleton]; omega
  have hM : ¬ 2 ≤ (M (gen x)).card := by rw [M_gen, Finset.card_singleton]; omega
  rw [complexity, dif_neg hJ, dif_neg hM]

lemma complexity_eq_zero_iff {X : Type u} {w : FL X} :
    complexity w = 0 ↔ ∃ x, w = gen x := by
  constructor
  · intro h
    rcases trichotomy w with hx | hJ | hM
    · exact hx
    · rw [complexity_of_proper_J hJ] at h; omega
    · rw [complexity_of_proper_M hM] at h; omega
  · rintro ⟨x, rfl⟩; exact complexity_gen x

lemma complexity_dual {X : Type u} (w : FL X) : complexity (dual w) = complexity w := by
  induction hn : minSize w using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    rcases trichotomy w with ⟨x, rfl⟩ | hJ | hM
    · simp [dual_gen, complexity_gen]
    · have hM' : 2 ≤ (M (dual w)).card := by rw [M_card, dual_dual]; exact hJ
      rw [complexity_of_proper_M hM', complexity_of_proper_J hJ]
      congr 1
      classical
      have hMeq : M (dual w) = (J w).image dual := by simp [M, dual_dual]
      rw [hMeq, Finset.sup_image]
      refine Finset.sup_congr rfl (fun u hu => ?_)
      exact ih (minSize u) (hn ▸ minSize_lt_of_mem_J hJ hu) u rfl
    · have hJ' : 2 ≤ (J (dual w)).card := by rw [M_card] at hM; exact hM
      rw [complexity_of_proper_J hJ', complexity_of_proper_M hM]
      congr 1
      classical
      have hJeq : J (dual w) = (M w).image dual := by
        ext v; simp only [Finset.mem_image, mem_M_iff]
        exact ⟨fun h => ⟨dual v, by simpa using h, dual_dual v⟩,
          fun ⟨a, ha, hav⟩ => hav ▸ ha⟩
      rw [hJeq, Finset.sup_image]
      refine Finset.sup_congr rfl (fun u hu => ?_)
      exact ih (minSize u) (hn ▸ minSize_lt_of_mem_M hM hu) u rfl

/-- Theorem B: an embedding between free lattices never lowers complexity. -/
lemma complexity_le_map {X : Type u} {Y : Type v} {φ : LatticeHom (FL X) (FL Y)}
    (hφ : Function.Injective φ) (w : FL X) : complexity w ≤ complexity (φ w) := by
  have stepJ : ∀ (n : ℕ) (ψ : LatticeHom (FL X) (FL Y)) (hψ : Function.Injective ψ)
      (ih : ∀ m < n, ∀ (a : FL X), complexity a = m →
        ∀ (ρ : LatticeHom (FL X) (FL Y)), Function.Injective ρ → m ≤ complexity (ρ a))
      (a : FL X), complexity a = n → 2 ≤ (J a).card → n ≤ complexity (ψ a) := by
    intro n ψ hψ ih a hn hJ
    have hng_ψa : ¬ ∃ y, ψ a = gen y := by
      rintro ⟨y, hy⟩
      rcases gen_in_range ψ hy.symm with ⟨x, hx⟩
      have hax : a = gen x := hψ (hy.trans hx)
      subst hax
      rw [J_gen, Finset.card_singleton] at hJ; omega
    have hpos : 1 ≤ complexity (ψ a) := by
      have hne : complexity (ψ a) ≠ 0 := fun h0 => hng_ψa (complexity_eq_zero_iff.mp h0)
      omega
    by_cases h1 : n ≤ 1
    · omega
    · have hsup_eq : (J a).sup complexity = n - 1 := by
        rw [complexity_of_proper_J hJ] at hn; omega
      obtain ⟨u, hu, hmax⟩ := Finset.exists_max_image (J a) complexity (J_nonempty a)
      have huc : complexity u = n - 1 := le_antisymm
        (hsup_eq ▸ Finset.le_sup (f := complexity) hu)
        (hsup_eq ▸ Finset.sup_le (fun v hv => hmax v hv))
      have hng_u : ¬ ∃ x, u = gen x := fun hx => by
        have := complexity_eq_zero_iff.mpr hx; omega
      have hψu : ψ u ∈ J (ψ a) := map_mem_J hψ hu hng_u
      have hψu_ne : ψ u ≠ ψ a := fun heq => (J_lt_of_two_le hJ hu).ne (hψ heq)
      have hJψ : 2 ≤ (J (ψ a)).card := by
        by_contra hlt
        have hc1 : (J (ψ a)).card = 1 := by have := (J_nonempty (ψ a)).card_pos; omega
        rw [J_eq_singleton_iff.mpr hc1, Finset.mem_singleton] at hψu
        exact hψu_ne hψu
      rw [complexity_of_proper_J hJψ]
      have hih : n - 1 ≤ complexity (ψ u) := ih (n - 1) (by omega) u huc ψ hψ
      have hle_sup : complexity (ψ u) ≤ (J (ψ a)).sup complexity :=
        Finset.le_sup (f := complexity) hψu
      omega
  suffices ∀ n : ℕ, ∀ (a : FL X), complexity a = n →
      ∀ (ψ : LatticeHom (FL X) (FL Y)), Function.Injective ψ → n ≤ complexity (ψ a) from
    this (complexity w) w rfl φ hφ
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a hn ψ hψ
    rcases trichotomy a with ⟨x, rfl⟩ | hJ | hM
    · rw [← hn, complexity_gen]; exact Nat.zero_le _
    · exact stepJ n ψ hψ ih a hn hJ
    · have hJ' : 2 ≤ (J (dual a)).card := M_card a ▸ hM
      have hnd : complexity (dual a) = n := (complexity_dual a).trans hn
      have h := stepJ n (dualHom ψ) (dualHom_injective hψ) ih (dual a) hnd hJ'
      simpa [dualHom_apply, dual_dual, complexity_dual] using h

/-- Lemma 2.9 (Finiteness): for finite `X`, only finitely many elements of `FL X`
have complexity at most `n`. -/
lemma finite_complexity_le {X : Type u} [Finite X] (n : ℕ) :
    {w : FL X | complexity w ≤ n}.Finite := by
  classical
  induction n with
  | zero =>
    refine (Set.finite_range (gen : X → FL X)).subset (fun w hw => ?_)
    rcases complexity_eq_zero_iff.mp (Nat.le_zero.mp hw) with ⟨x, rfl⟩
    exact ⟨x, rfl⟩
  | succ n ih =>
    let F : Finset (FL X) := ih.toFinset
    let P : Finset (Finset (FL X)) := F.powerset.filter Finset.Nonempty
    let Sgen : Set (FL X) := Set.range (gen : X → FL X)
    let Ssup : Set (FL X) :=
      (fun A : {A // A ∈ P} => A.1.sup' (Finset.mem_filter.mp A.2).2 id) '' Set.univ
    let Sinf : Set (FL X) :=
      (fun A : {A // A ∈ P} => A.1.inf' (Finset.mem_filter.mp A.2).2 id) '' Set.univ
    have hfin : (Sgen ∪ Ssup ∪ Sinf).Finite :=
      ((Set.finite_range _).union (Set.finite_univ.image _)).union (Set.finite_univ.image _)
    refine hfin.subset (fun w hw => ?_)
    have hwle : complexity w ≤ n + 1 := hw
    rcases trichotomy w with ⟨x, rfl⟩ | hJ | hM
    · exact Or.inl (Or.inl ⟨x, rfl⟩)
    · left; right
      have hsub : J w ⊆ F := fun u hu => by
        rw [Set.Finite.mem_toFinset]
        have h1 : complexity u ≤ (J w).sup complexity := Finset.le_sup (f := complexity) hu
        have h2 : complexity w = 1 + (J w).sup complexity := complexity_of_proper_J hJ
        change complexity u ≤ n
        omega
      refine ⟨⟨J w, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, J_nonempty w⟩⟩,
        Set.mem_univ _, J_sup' w⟩
    · right
      have hsub : M w ⊆ F := fun u hu => by
        rw [Set.Finite.mem_toFinset]
        have h1 : complexity u ≤ (M w).sup complexity := Finset.le_sup (f := complexity) hu
        have h2 : complexity w = 1 + (M w).sup complexity := complexity_of_proper_M hM
        change complexity u ≤ n
        omega
      refine ⟨⟨M w, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, M_nonempty w⟩⟩,
        Set.mem_univ _, M_inf' w⟩

end FL

/-! ### Part 3: Self-embeddings of `FL (Fin 3)` and Lemmas 6.10, 6.11, 1, 2, 3 -/

namespace Free3

abbrev FL3 := FL (Fin 3)

def x0 : FL3 := FL.gen 0
def y0 : FL3 := FL.gen 1
def z0 : FL3 := FL.gen 2
def top3 : FL3 := x0 ⊔ y0 ⊔ z0
def bot3 : FL3 := x0 ⊓ y0 ⊓ z0

lemma le_top3 (w : FL3) : w ≤ top3 := by
  induction w using FL.ind with | h t =>
  induction t with
  | var v =>
    fin_cases v
    · exact le_sup_left.trans le_sup_left
    · exact le_sup_right.trans le_sup_left
    · exact le_sup_right
  | sup a b ih1 ih2 => rw [FL.mk_sup]; exact sup_le ih1 ih2
  | inf a b ih1 ih2 => rw [FL.mk_inf]; exact inf_le_left.trans ih1

lemma bot3_le (w : FL3) : bot3 ≤ w := by
  rw [← FL.dual_le_dual]
  have h1 : FL.dual bot3 = top3 := by simp [bot3, top3, x0, y0, z0]
  rw [h1]
  exact le_top3 (FL.dual w)

def iterHom (Θ : LatticeHom FL3 FL3) : ℕ → LatticeHom FL3 FL3
  | 0 => LatticeHom.id FL3
  | n + 1 => Θ.comp (iterHom Θ n)

@[simp] lemma iterHom_zero (Θ : LatticeHom FL3 FL3) (w : FL3) : iterHom Θ 0 w = w := rfl
@[simp] lemma iterHom_succ (Θ : LatticeHom FL3 FL3) (n : ℕ) (w : FL3) :
    iterHom Θ (n + 1) w = Θ (iterHom Θ n w) := rfl

lemma iterHom_add (Θ : LatticeHom FL3 FL3) (m n : ℕ) (w : FL3) :
    iterHom Θ (m + n) w = iterHom Θ m (iterHom Θ n w) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_add, iterHom_succ, iterHom_succ, ih]

lemma iterHom_mul (Θ : LatticeHom FL3 FL3) (m n : ℕ) (w : FL3) :
    iterHom (iterHom Θ m) n w = iterHom Θ (m * n) w := by
  induction n with
  | zero => simp
  | succ n ih => rw [iterHom_succ, ih, ← iterHom_add, Nat.mul_succ, Nat.add_comm]

lemma iterHom_comm (Θ : LatticeHom FL3 FL3) (n : ℕ) (w : FL3) :
    iterHom Θ n (Θ w) = Θ (iterHom Θ n w) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterHom_succ, iterHom_succ, ih]

lemma iterHom_injective {Θ : LatticeHom FL3 FL3} (hΘ : Function.Injective Θ) (n : ℕ) :
    Function.Injective (iterHom Θ n) := by
  induction n with
  | zero => exact Function.injective_id
  | succ n ih => exact hΘ.comp ih

lemma iterHom_not_surjective {Θ : LatticeHom FL3 FL3} (hproper : ¬ Function.Surjective Θ)
    {n : ℕ} (hn : 0 < n) : ¬ Function.Surjective (iterHom Θ n) := by
  cases n with
  | zero => omega
  | succ n =>
    intro hsurj
    apply hproper
    intro y
    rcases hsurj y with ⟨x, hx⟩
    exact ⟨iterHom Θ n x, hx⟩

lemma iterHom_fix {Θ : LatticeHom FL3 FL3} {w : FL3} (hw : Θ w = w) (n : ℕ) :
    iterHom Θ n w = w := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterHom_succ, ih, hw]

lemma iterHom_dualHom (Θ : LatticeHom FL3 FL3) (n : ℕ) (w : FL3) :
    iterHom (FL.dualHom Θ) n w = FL.dualHom (iterHom Θ n) w := by
  induction n with
  | zero => simp [FL.dualHom_apply]
  | succ n ih => simp [iterHom_succ, ih, FL.dualHom_apply]

lemma dualHom_not_surjective {Θ : LatticeHom FL3 FL3} (hproper : ¬ Function.Surjective Θ) :
    ¬ Function.Surjective (FL.dualHom Θ) := by
  intro hsurj
  apply hproper
  intro y
  rcases hsurj (FL.dual y) with ⟨x, hx⟩
  refine ⟨FL.dual x, ?_⟩
  have := congrArg FL.dual hx
  simpa [FL.dualHom_apply] using this

lemma fin3_third {x y : Fin 3} (hxy : x ≠ y) :
    ∃ z : Fin 3, x ≠ z ∧ y ≠ z ∧ ∀ v : Fin 3, v = x ∨ v = y ∨ v = z := by
  fin_cases x <;> fin_cases y
  · exact absurd rfl hxy
  · exact ⟨2, by decide, by decide, fun v => by fin_cases v <;> simp⟩
  · exact ⟨1, by decide, by decide, fun v => by fin_cases v <;> simp⟩
  · exact ⟨2, by decide, by decide, fun v => by fin_cases v <;> simp⟩
  · exact absurd rfl hxy
  · exact ⟨0, by decide, by decide, fun v => by fin_cases v <;> simp⟩
  · exact ⟨1, by decide, by decide, fun v => by fin_cases v <;> simp⟩
  · exact ⟨0, by decide, by decide, fun v => by fin_cases v <;> simp⟩
  · exact absurd rfl hxy

lemma fin3_other_two (z : Fin 3) :
    ∃ x y : Fin 3, x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  fin_cases z
  · exact ⟨1, 2, by decide, by decide, by decide⟩
  · exact ⟨0, 2, by decide, by decide, by decide⟩
  · exact ⟨0, 1, by decide, by decide, by decide⟩

lemma not_gen_le_sup_other {x y z : Fin 3} (hxz : x ≠ z) (hyz : y ≠ z) :
    ¬ FL.gen z ≤ FL.gen x ⊔ FL.gen y := by
  intro h
  rcases FL.gen_le_sup h with h1 | h2
  · exact hxz (FL.gen_le_gen.mp h1).symm
  · exact hyz (FL.gen_le_gen.mp h2).symm

/-- Lemma 6.10: an injective endomorphism of `FL (Fin 3)` fixing two distinct generators
is the identity. -/
lemma fixes_two_gens_eq_id {Θ : LatticeHom FL3 FL3} (hΘ : Function.Injective Θ)
    {x y : Fin 3} (hxy : x ≠ y) (hx : Θ (FL.gen x) = FL.gen x) (hy : Θ (FL.gen y) = FL.gen y) :
    Θ = LatticeHom.id FL3 := by
  rcases fin3_third hxy with ⟨z, hxz, hyz, hcov⟩
  have hz_ge : FL.gen z ≤ Θ (FL.gen z) := by
    rcases FL.partition_fin3 hxy hxz hyz (Θ (FL.gen z)) with h1 | h2
    · exact h1
    · exfalso
      have h2' : Θ (FL.gen z) ≤ Θ (FL.gen x ⊔ FL.gen y) := by rw [map_sup, hx, hy]; exact h2
      exact not_gen_le_sup_other hxz hyz (FL.hom_reflects_le hΘ h2')
  have hz_le : Θ (FL.gen z) ≤ FL.gen z := by
    have hx' : FL.dualHom Θ (FL.gen x) = FL.gen x := by simp [FL.dualHom_apply, hx]
    have hy' : FL.dualHom Θ (FL.gen y) = FL.gen y := by simp [FL.dualHom_apply, hy]
    rcases FL.partition_fin3 hxy hxz hyz (FL.dualHom Θ (FL.gen z)) with h1 | h2
    · rw [FL.dualHom_apply, FL.dual_gen] at h1
      have := FL.dual_le_dual.mpr h1
      simpa using this
    · exfalso
      have h2' : FL.dualHom Θ (FL.gen z) ≤ FL.dualHom Θ (FL.gen x ⊔ FL.gen y) := by
        rw [map_sup, hx', hy']; exact h2
      exact not_gen_le_sup_other hxz hyz (FL.hom_reflects_le (FL.dualHom_injective hΘ) h2')
  have hz : Θ (FL.gen z) = FL.gen z := le_antisymm hz_le hz_ge
  refine FL.hom_ext (fun v => ?_)
  rcases hcov v with rfl | rfl | rfl <;> assumption

/-- Lemma 6.11(a) for canonical joinands. -/
lemma periodic_of_mem_J {Θ : LatticeHom FL3 FL3} (hΘ : Function.Injective Θ)
    {w u : FL3} (hw : Θ w = w) (hu : u ∈ FL.J w) (hng : ¬ ∃ g, u = FL.gen g) :
    ∃ d : ℕ, 0 < d ∧ iterHom Θ d u = u := by
  have horb : ∀ k : ℕ, iterHom Θ k u ∈ FL.J w := by
    intro k
    induction k with
    | zero => exact hu
    | succ k ih =>
      have hngk : ¬ ∃ g, iterHom Θ k u = FL.gen g := by
        rintro ⟨g, hg⟩
        rcases FL.gen_in_range (iterHom Θ k) hg.symm with ⟨g', hg'⟩
        exact hng ⟨g', iterHom_injective hΘ k (hg.trans hg')⟩
      have hmem := FL.map_mem_J hΘ ih hngk
      simpa [iterHom_succ, hw] using hmem
  let f : ℕ → {v // v ∈ FL.J w} := fun k => ⟨iterHom Θ k u, horb k⟩
  obtain ⟨a, b, hab, heq⟩ := Finite.exists_ne_map_eq_of_infinite f
  have heq' : iterHom Θ a u = iterHom Θ b u := congrArg Subtype.val heq
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · refine ⟨b - a, by omega, ?_⟩
    apply iterHom_injective hΘ a
    rw [← iterHom_add, Nat.add_sub_cancel' hlt.le, heq']
  · refine ⟨a - b, by omega, ?_⟩
    apply iterHom_injective hΘ b
    rw [← iterHom_add, Nat.add_sub_cancel' hgt.le, heq'.symm]

/-- Lemma 6.11(a) for canonical meetands. -/
lemma periodic_of_mem_M {Θ : LatticeHom FL3 FL3} (hΘ : Function.Injective Θ)
    {w u : FL3} (hw : Θ w = w) (hu : u ∈ FL.M w) (hng : ¬ ∃ g, u = FL.gen g) :
    ∃ d : ℕ, 0 < d ∧ iterHom Θ d u = u := by
  have hdw : FL.dualHom Θ (FL.dual w) = FL.dual w := by simp [FL.dualHom_apply, hw]
  have hng' : ¬ ∃ g, FL.dual u = FL.gen g := fun ⟨g, hg⟩ =>
    hng ⟨g, FL.dual_injective (hg.trans (FL.dual_gen g).symm)⟩
  rcases periodic_of_mem_J (FL.dualHom_injective hΘ) hdw (FL.mem_M_iff.mp hu) hng' with ⟨d, hd, hfix⟩
  refine ⟨d, hd, ?_⟩
  rw [iterHom_dualHom, FL.dualHom_apply, FL.dual_dual] at hfix
  exact FL.dual_injective hfix

/-- Lemma 6.11(b): descent from a fixed point of complexity `≥ 2` to a complexity-1 child
of a periodic complexity-2 element. -/
lemma descent_to_one {Θ : LatticeHom FL3 FL3} (hΘ : Function.Injective Θ)
    {w : FL3} (hw : Θ w = w) (hc : 2 ≤ FL.complexity w) :
    ∃ (e d : ℕ) (u v : FL3), 0 < e ∧ 0 < d ∧
      FL.complexity u = 2 ∧ iterHom Θ e u = u ∧
      (v ∈ FL.J u ∨ v ∈ FL.M u) ∧ FL.complexity v = 1 ∧ iterHom Θ d v = v := by
  induction hn : FL.complexity w using Nat.strong_induction_on generalizing Θ w with
  | _ n ih =>
    rcases FL.trichotomy w with ⟨g, rfl⟩ | hJ | hM
    · rw [FL.complexity_gen] at hc; omega
    · have hsup : (FL.J w).sup FL.complexity = n - 1 := by
        rw [FL.complexity_of_proper_J hJ] at hn; omega
      obtain ⟨v, hv, hmax⟩ := Finset.exists_max_image (FL.J w) FL.complexity (FL.J_nonempty w)
      have hvc : FL.complexity v = n - 1 := by
        apply le_antisymm
        · rw [← hsup]; exact Finset.le_sup (f := FL.complexity) hv
        · rw [← hsup]; exact Finset.sup_le (fun a ha => hmax a ha)
      have hng_v : ¬ ∃ g, v = FL.gen g := fun hg => by
        have := FL.complexity_eq_zero_iff.mpr hg; omega
      rcases periodic_of_mem_J hΘ hw hv hng_v with ⟨d1, hd1, hfixv⟩
      by_cases hn2 : n = 2
      · exact ⟨1, d1, w, v, by omega, hd1, by omega, by simpa using hw, Or.inl hv, by omega, hfixv⟩
      · have hvc2 : 2 ≤ FL.complexity v := by omega
        rcases ih (n - 1) (by omega) (iterHom_injective hΘ d1) hfixv hvc2 hvc with
          ⟨e2, d2, u, v', he2, hd2, hcu, hfixu, hmem, hcv', hfixv'⟩
        refine ⟨d1 * e2, d1 * d2, u, v', Nat.mul_pos hd1 he2, Nat.mul_pos hd1 hd2,
          hcu, ?_, hmem, hcv', ?_⟩
        · rw [← iterHom_mul]; exact hfixu
        · rw [← iterHom_mul]; exact hfixv'
    · have hsup : (FL.M w).sup FL.complexity = n - 1 := by
        rw [FL.complexity_of_proper_M hM] at hn; omega
      obtain ⟨v, hv, hmax⟩ := Finset.exists_max_image (FL.M w) FL.complexity (FL.M_nonempty w)
      have hvc : FL.complexity v = n - 1 := by
        apply le_antisymm
        · rw [← hsup]; exact Finset.le_sup (f := FL.complexity) hv
        · rw [← hsup]; exact Finset.sup_le (fun a ha => hmax a ha)
      have hng_v : ¬ ∃ g, v = FL.gen g := fun hg => by
        have := FL.complexity_eq_zero_iff.mpr hg; omega
      rcases periodic_of_mem_M hΘ hw hv hng_v with ⟨d1, hd1, hfixv⟩
      by_cases hn2 : n = 2
      · exact ⟨1, d1, w, v, by omega, hd1, by omega, by simpa using hw, Or.inr hv, by omega, hfixv⟩
      · have hvc2 : 2 ≤ FL.complexity v := by omega
        rcases ih (n - 1) (by omega) (iterHom_injective hΘ d1) hfixv hvc2 hvc with
          ⟨e2, d2, u, v', he2, hd2, hcu, hfixu, hmem, hcv', hfixv'⟩
        refine ⟨d1 * e2, d1 * d2, u, v', Nat.mul_pos hd1 he2, Nat.mul_pos hd1 hd2,
          hcu, ?_, hmem, hcv', ?_⟩
        · rw [← iterHom_mul]; exact hfixu
        · rw [← iterHom_mul]; exact hfixv'

def IsInfl (Θ : LatticeHom FL3 FL3) : Prop :=
  ∀ g : Fin 3, FL.gen g ≤ Θ (FL.gen g)

lemma IsInfl.le_apply {Θ : LatticeHom FL3 FL3} (h : IsInfl Θ) (w : FL3) : w ≤ Θ w := by
  induction w using FL.ind with | h t =>
  induction t with
  | var g => exact h g
  | sup a b ih1 ih2 => rw [FL.mk_sup, map_sup]; exact sup_le_sup ih1 ih2
  | inf a b ih1 ih2 => rw [FL.mk_inf, map_inf]; exact inf_le_inf ih1 ih2

/-- Lemma 1: if a self-embedding of `FL (Fin 3)` fixes a join of two distinct generators,
then it or its square is inflationary. -/
lemma lem_fixed_join2 {Θ : LatticeHom FL3 FL3} (hΘ : Function.Injective Θ)
    {x y z : Fin 3} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hfix : Θ (FL.gen x ⊔ FL.gen y) = FL.gen x ⊔ FL.gen y) :
    IsInfl Θ ∨ IsInfl (iterHom Θ 2) := by
  have hsup : Θ (FL.gen x) ⊔ Θ (FL.gen y) = FL.gen x ⊔ FL.gen y := by rw [← map_sup, hfix]
  have hx_le : Θ (FL.gen x) ≤ FL.gen x ⊔ FL.gen y := hsup ▸ le_sup_left
  have hy_le : Θ (FL.gen y) ≤ FL.gen x ⊔ FL.gen y := hsup ▸ le_sup_right
  have hz : FL.gen z ≤ Θ (FL.gen z) := by
    rcases FL.partition_fin3 hxy hxz hyz (Θ (FL.gen z)) with h1 | h2
    · exact h1
    · exfalso
      have hle : Θ (FL.gen z) ≤ Θ (FL.gen x ⊔ FL.gen y) := hfix.symm ▸ h2
      exact not_gen_le_sup_other hxz hyz (FL.hom_reflects_le hΘ hle)
  have hcov : ∀ g : Fin 3, g = x ∨ g = y ∨ g = z := fun g => by omega
  rcases FL.gen_le_sup (le_sup_left.trans hsup.symm.le) with hxx | hxy' <;>
  rcases FL.gen_le_sup (le_sup_right.trans hsup.symm.le) with hyx | hyy
  · exfalso
    have : Θ (FL.gen y) ≤ Θ (FL.gen x) := hy_le.trans (sup_le hxx hyx)
    exact hxy (FL.gen_le_gen.mp (FL.hom_reflects_le hΘ this)).symm
  · left
    intro g
    rcases hcov g with rfl | rfl | rfl
    · exact hxx
    · exact hyy
    · exact hz
  · right
    intro g
    rcases hcov g with rfl | rfl | rfl
    · exact hxy'.trans (OrderHomClass.mono Θ hyx)
    · exact hyx.trans (OrderHomClass.mono Θ hxy')
    · exact hz.trans (OrderHomClass.mono Θ hz)
  · exfalso
    have : Θ (FL.gen x) ≤ Θ (FL.gen y) := hx_le.trans (sup_le hxy' hyy)
    exact hxy (FL.gen_le_gen.mp (FL.hom_reflects_le hΘ this))

/-- Lemma 2: if a positive power of a proper self-embedding fixes a generator,
so does the self-embedding itself. -/
lemma power_fixes_gen_imp_fixes_gen {Θ : LatticeHom FL3 FL3}
    (hΘ : Function.Injective Θ) (hproper : ¬ Function.Surjective Θ)
    {n : ℕ} (hn : 0 < n) {g : Fin 3} (hfix : iterHom Θ n (FL.gen g) = FL.gen g) :
    Θ (FL.gen g) = FL.gen g := by
  cases n with
  | zero => omega
  | succ m =>
    let g' := iterHom Θ m (FL.gen g)
    have hΘg' : Θ g' = FL.gen g := hfix
    rcases FL.gen_in_range Θ hΘg'.symm with ⟨h, hh⟩
    have hg'h : g' = FL.gen h := hΘ (hΘg'.trans hh)
    by_cases hgh : g = h
    · rw [← hgh] at hh
      exact hh.symm
    · exfalso
      have hfix_h : iterHom Θ (m + 1) (FL.gen h) = FL.gen h := by
        rw [← hg'h]
        change iterHom Θ (m + 1) (iterHom Θ m (FL.gen g)) = iterHom Θ m (FL.gen g)
        rw [iterHom_succ, ← iterHom_comm, ← iterHom_succ, hfix]
      have hid := fixes_two_gens_eq_id (iterHom_injective hΘ (m + 1)) hgh hfix hfix_h
      apply iterHom_not_surjective hproper (Nat.succ_pos m)
      rw [hid]
      exact Function.surjective_id

lemma finset_inf'_le_gen {T : Finset FL3} (hT : T.Nonempty) {g : Fin 3}
    (h : T.inf' hT id ≤ FL.gen g) : ∃ u ∈ T, u ≤ FL.gen g := by
  classical
  induction hT using Finset.Nonempty.cons_induction with
  | singleton a => exact ⟨a, Finset.mem_singleton_self a, by simpa using h⟩
  | cons a s has hs ih =>
    rw [Finset.inf'_cons hs] at h
    rcases FL.inf_le_gen h with h1 | h2
    · exact ⟨a, Finset.mem_cons_self a s, h1⟩
    · rcases ih h2 with ⟨v, hv, hvg⟩
      exact ⟨v, Finset.mem_cons_of_mem hv, hvg⟩

/-- Lemma 3(a) for canonical joinands. -/
lemma infl_fixes_mem_J {Θ : LatticeHom FL3 FL3} (hΘ : Function.Injective Θ) (hinf : IsInfl Θ)
    {w u : FL3} (hw : Θ w = w) (hu : u ∈ FL.J w) (hng : ¬ ∃ g, u = FL.gen g) :
    Θ u = u := by
  have hmem : Θ u ∈ FL.J w := hw ▸ FL.map_mem_J hΘ hu hng
  exact (FL.J_antichain hu hmem (hinf.le_apply u)).symm

/-- Lemma 3(a) for canonical meetands. -/
lemma infl_fixes_mem_M {Θ : LatticeHom FL3 FL3} (hΘ : Function.Injective Θ) (hinf : IsInfl Θ)
    {w u : FL3} (hw : Θ w = w) (hu : u ∈ FL.M w) (hng : ¬ ∃ g, u = FL.gen g) :
    Θ u = u := by
  have hmem : Θ u ∈ FL.M w := hw ▸ FL.map_mem_M hΘ hu hng
  exact (FL.M_antichain hu hmem (hinf.le_apply u)).symm

/-- Lemma 3(b): if an inflationary self-embedding fixes `w` and generator `g` is a
canonical meetand of `w`, then it fixes `g`. -/
lemma infl_fixes_gen_mem_M {Θ : LatticeHom FL3 FL3} (hinf : IsInfl Θ)
    {w : FL3} (hw : Θ w = w) {g : Fin 3} (hg : FL.gen g ∈ FL.M w) :
    Θ (FL.gen g) = FL.gen g := by
  classical
  have himg : ((FL.M w).image Θ).Nonempty := (FL.M_nonempty w).image Θ
  have himg_inf : ((FL.M w).image Θ).inf' himg id = w := by
    rw [Finset.inf'_image]
    exact (map_finset_inf' Θ (FL.M_nonempty w) id).symm.trans ((congrArg Θ (FL.M_inf' w)).trans hw)
  have hle : ((FL.M w).image Θ).inf' himg id ≤ FL.gen g := himg_inf.symm ▸ FL.M_le hg
  rcases finset_inf'_le_gen himg hle with ⟨y, hy, hyg⟩
  rcases Finset.mem_image.mp hy with ⟨u, hu, rfl⟩
  have hug : u ≤ FL.gen g := (hinf.le_apply u).trans hyg
  have heq : u = FL.gen g := FL.M_antichain hu hg hug
  exact le_antisymm (heq ▸ hyg) (hinf g)

/-! ### Part 4: The 14-element set `T14`, `T11`, Proposition 7.3, Proposition 7.4, Theorem E -/

def otherPair : Fin 3 → FL3
  | 0 => y0 ⊔ z0
  | 1 => x0 ⊔ z0
  | 2 => x0 ⊔ y0

def corner : Fin 3 → FL3
  | 0 => (x0 ⊔ y0) ⊓ (x0 ⊔ z0)
  | 1 => (x0 ⊔ y0) ⊓ (y0 ⊔ z0)
  | 2 => (x0 ⊔ z0) ⊓ (y0 ⊔ z0)

def botB : FL3 := (x0 ⊔ y0) ⊓ (x0 ⊔ z0) ⊓ (y0 ⊔ z0)

def liftG (g : Fin 3) : FL3 := FL.gen g ⊔ botB

noncomputable def T11 : Finset FL3 := by
  classical
  exact {top3, botB, otherPair 0, otherPair 1, otherPair 2,
         corner 0, corner 1, corner 2, liftG 0, liftG 1, liftG 2}

noncomputable def T14 : Finset FL3 := by
  classical
  exact {x0, y0, z0} ∪ T11

lemma T11_card_le : T11.card ≤ 11 := by
  classical
  unfold T11
  repeat (refine (Finset.card_insert_le _ _).trans ?_; apply Nat.add_le_add_right)
  simp

lemma gen_le_otherPair {g h : Fin 3} (hne : g ≠ h) : FL.gen g ≤ otherPair h := by
  fin_cases g <;> fin_cases h
  all_goals first | exact absurd rfl hne | exact le_sup_left | exact le_sup_right

lemma otherPair_eq_sup {g h k : Fin 3} (hgh : g ≠ h) (hgk : g ≠ k) (hhk : h ≠ k) :
    otherPair k = FL.gen g ⊔ FL.gen h := by
  fin_cases g <;> fin_cases h <;> fin_cases k
  all_goals first
    | exact absurd rfl hgh | exact absurd rfl hgk | exact absurd rfl hhk
    | rfl | exact sup_comm _ _

lemma botB_le_otherPair (g : Fin 3) : botB ≤ otherPair g := by
  fin_cases g
  · exact inf_le_right
  · exact inf_le_left.trans inf_le_right
  · exact inf_le_left.trans inf_le_left

lemma corner_le_otherPair {g h : Fin 3} (hne : g ≠ h) : corner g ≤ otherPair h := by
  fin_cases g <;> fin_cases h
  all_goals first | exact absurd rfl hne | exact inf_le_left | exact inf_le_right

lemma gen_le_corner (g : Fin 3) : FL.gen g ≤ corner g := by
  fin_cases g
  · exact le_inf le_sup_left le_sup_left
  · exact le_inf le_sup_right le_sup_left
  · exact le_inf le_sup_right le_sup_right

lemma botB_le_corner (g : Fin 3) : botB ≤ corner g := by
  fin_cases g
  · exact inf_le_left
  · exact le_inf (inf_le_left.trans inf_le_left) inf_le_right
  · exact le_inf (inf_le_left.trans inf_le_right) inf_le_right

lemma liftG_le_corner (g : Fin 3) : liftG g ≤ corner g :=
  sup_le (gen_le_corner g) (botB_le_corner g)

lemma corner_inf_otherPair_self (g : Fin 3) : corner g ⊓ otherPair g = botB := by
  apply le_antisymm _ (le_inf (botB_le_corner g) (botB_le_otherPair g))
  fin_cases g
  · exact le_rfl
  · exact le_inf (le_inf (inf_le_left.trans inf_le_left) inf_le_right) (inf_le_left.trans inf_le_right)
  · exact le_inf (le_inf inf_le_right (inf_le_left.trans inf_le_left)) (inf_le_left.trans inf_le_right)

lemma otherPair_inf_otherPair {g h k : Fin 3} (hgh : g ≠ h) (hgk : g ≠ k) (hhk : h ≠ k) :
    otherPair g ⊓ otherPair h = corner k := by
  fin_cases g <;> fin_cases h <;> fin_cases k
  all_goals first
    | exact absurd rfl hgh | exact absurd rfl hgk | exact absurd rfl hhk
    | rfl | exact inf_comm _ _

lemma mem_T11_cases (a : FL3) :
    a ∈ T11 ↔ a = top3 ∨ a = botB ∨ (∃ g, a = otherPair g) ∨ (∃ g, a = corner g) ∨ (∃ g, a = liftG g) := by
  classical
  simp only [T11, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl ⟨0, rfl⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨1, rfl⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨2, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨0, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨1, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨2, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨0, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨1, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨2, rfl⟩)))
  · rintro (rfl | rfl | ⟨g, rfl⟩ | ⟨g, rfl⟩ | ⟨g, rfl⟩)
    · left; rfl
    · right; left; rfl
    · fin_cases g <;> simp
    · fin_cases g <;> simp
    · fin_cases g <;> simp

lemma botB_le_of_mem_T11 {a : FL3} (ha : a ∈ T11) : botB ≤ a := by
  rcases (mem_T11_cases a).mp ha with rfl | rfl | ⟨g, rfl⟩ | ⟨g, rfl⟩ | ⟨g, rfl⟩
  · exact le_top3 _
  · exact le_rfl
  · exact botB_le_otherPair g
  · exact botB_le_corner g
  · exact le_sup_right

lemma T11_inf_closed {a b : FL3} (ha : a ∈ T11) (hb : b ∈ T11) : a ⊓ b ∈ T11 := by
  have hbot : botB ∈ T11 := (mem_T11_cases _).mpr (Or.inr (Or.inl rfl))
  have hba : botB ≤ a := botB_le_of_mem_T11 ha
  have hbb : botB ≤ b := botB_le_of_mem_T11 hb
  have to_bot : a ⊓ b ≤ botB → a ⊓ b ∈ T11 := fun h => by
    rw [le_antisymm h (le_inf hba hbb)]; exact hbot
  have hC : ∀ g, corner g ∈ T11 := fun g => (mem_T11_cases _).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨g, rfl⟩))))
  have inf_pair_corner : ∀ g h : Fin 3, otherPair g ⊓ corner h ∈ T11 := fun g h => by
    by_cases hgh : g = h
    · subst hgh; rw [inf_comm, corner_inf_otherPair_self]; exact hbot
    · rw [inf_eq_right.mpr (corner_le_otherPair (Ne.symm hgh))]; exact hC h
  have inf_pair_lift : ∀ g h : Fin 3, otherPair g ⊓ liftG h ∈ T11 := fun g h => by
    by_cases hgh : g = h
    · subst hgh
      have hle : otherPair g ⊓ liftG g ≤ botB :=
        (inf_le_inf_left _ (liftG_le_corner g)).trans (by rw [inf_comm, corner_inf_otherPair_self])
      rw [le_antisymm hle (le_inf (botB_le_otherPair g) le_sup_right)]; exact hbot
    · rw [inf_eq_right.mpr ((liftG_le_corner h).trans (corner_le_otherPair (Ne.symm hgh)))]
      exact (mem_T11_cases _).mpr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h, rfl⟩))))
  have inf_corner_lift : ∀ g h : Fin 3, corner g ⊓ liftG h ∈ T11 := fun g h => by
    by_cases hgh : g = h
    · subst hgh; rw [inf_eq_right.mpr (liftG_le_corner g)]
      exact (mem_T11_cases _).mpr (Or.inr (Or.inr (Or.inr (Or.inr ⟨g, rfl⟩))))
    · have hle : corner g ⊓ liftG h ≤ botB :=
        (inf_le_inf_left _ ((liftG_le_corner h).trans (corner_le_otherPair (Ne.symm hgh)))).trans
          (corner_inf_otherPair_self g).le
      rw [le_antisymm hle (le_inf (botB_le_corner g) le_sup_right)]; exact hbot
  rcases (mem_T11_cases a).mp ha with rfl | rfl | ⟨g, rfl⟩ | ⟨g, rfl⟩ | ⟨g, rfl⟩
  · rwa [inf_eq_right.mpr (le_top3 b)]
  · rwa [inf_eq_left.mpr hbb]
  · rcases (mem_T11_cases b).mp hb with rfl | rfl | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩
    · rwa [inf_eq_left.mpr (le_top3 _)]
    · rwa [inf_eq_right.mpr (botB_le_otherPair g)]
    · by_cases hgh : g = h
      · subst hgh; rwa [inf_idem]
      · rcases fin3_third hgh with ⟨k, hgk, hhk, _⟩
        rw [otherPair_inf_otherPair hgh hgk hhk]; exact hC k
    · exact inf_pair_corner g h
    · exact inf_pair_lift g h
  · rcases (mem_T11_cases b).mp hb with rfl | rfl | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩
    · rwa [inf_eq_left.mpr (le_top3 _)]
    · rwa [inf_eq_right.mpr (botB_le_corner g)]
    · rw [inf_comm]; exact inf_pair_corner h g
    · by_cases hgh : g = h
      · subst hgh; rwa [inf_idem]
      · exact to_bot ((inf_le_inf_left _ (corner_le_otherPair (Ne.symm hgh))).trans
          (corner_inf_otherPair_self g).le)
    · exact inf_corner_lift g h
  · rcases (mem_T11_cases b).mp hb with rfl | rfl | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩
    · rwa [inf_eq_left.mpr (le_top3 _)]
    · rwa [inf_eq_right.mpr le_sup_right]
    · rw [inf_comm]; exact inf_pair_lift h g
    · rw [inf_comm]; exact inf_corner_lift h g
    · by_cases hgh : g = h
      · subst hgh; rwa [inf_idem]
      · exact to_bot ((inf_le_inf (liftG_le_corner g)
          ((liftG_le_corner h).trans (corner_le_otherPair (Ne.symm hgh)))).trans
            (corner_inf_otherPair_self g).le)

lemma mem_T14_iff (a : FL3) :
    a ∈ T14 ↔ a = x0 ∨ a = y0 ∨ a = z0 ∨ a ∈ T11 := by
  classical
  simp [T14]

lemma mem_T14_of_T11 {a : FL3} (ha : a ∈ T11) : a ∈ T14 :=
  (mem_T14_iff a).mpr (Or.inr (Or.inr (Or.inr ha)))

/-- Every element of `T14` is `top3`, `botB`, some `otherPair g`, or in the 3-element chain
`{gen g, liftG g, corner g}` for some `g`. -/
lemma T14_cases {a : FL3} (ha : a ∈ T14) :
    a = top3 ∨ a = botB ∨ (∃ g, a = otherPair g) ∨
    (∃ g, a = FL.gen g ∨ a = liftG g ∨ a = corner g) := by
  rw [mem_T14_iff] at ha
  rcases ha with rfl | rfl | rfl | ha11
  · exact Or.inr (Or.inr (Or.inr ⟨0, Or.inl rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨1, Or.inl rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨2, Or.inl rfl⟩))
  · rcases (mem_T11_cases a).mp ha11 with rfl | rfl | ⟨g, rfl⟩ | ⟨g, rfl⟩ | ⟨g, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl ⟨g, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨g, Or.inr (Or.inr rfl)⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨g, Or.inr (Or.inl rfl)⟩))

lemma T14_sup_closed {a b : FL3} (ha : a ∈ T14) (hb : b ∈ T14) : a ⊔ b ∈ T14 := by
  have htop : top3 ∈ T14 := mem_T14_of_T11 ((mem_T11_cases _).mpr (Or.inl rfl))
  have hpair : ∀ g, otherPair g ∈ T14 := fun g =>
    mem_T14_of_T11 ((mem_T11_cases _).mpr (Or.inr (Or.inr (Or.inl ⟨g, rfl⟩))))
  have hbot_sup : ∀ u ∈ T14, u ⊔ botB ∈ T14 := fun u hu => by
    rw [mem_T14_iff] at hu
    rcases hu with rfl | rfl | rfl | hu11
    · exact mem_T14_of_T11 ((mem_T11_cases _).mpr (Or.inr (Or.inr (Or.inr (Or.inr ⟨0, rfl⟩)))))
    · exact mem_T14_of_T11 ((mem_T11_cases _).mpr (Or.inr (Or.inr (Or.inr (Or.inr ⟨1, rfl⟩)))))
    · exact mem_T14_of_T11 ((mem_T11_cases _).mpr (Or.inr (Or.inr (Or.inr (Or.inr ⟨2, rfl⟩)))))
    · rw [sup_eq_left.mpr (botB_le_of_mem_T11 hu11)]; exact mem_T14_of_T11 hu11
  have chain_bounds : ∀ g u, (u = FL.gen g ∨ u = liftG g ∨ u = corner g) →
      FL.gen g ≤ u ∧ u ≤ corner g := by
    rintro g _ (rfl | rfl | rfl)
    · exact ⟨le_rfl, gen_le_corner g⟩
    · exact ⟨le_sup_left, liftG_le_corner g⟩
    · exact ⟨gen_le_corner g, le_rfl⟩
  have sup_top_of_gen_pair : ∀ g u, FL.gen g ≤ u → u ⊔ otherPair g = top3 := fun g u hgu => by
    apply le_antisymm (le_top3 _)
    rcases fin3_other_two g with ⟨i, j, hij, hig, hjg⟩
    have hp : otherPair g = FL.gen i ⊔ FL.gen j := otherPair_eq_sup hij hig hjg
    have hcov : ∀ v : Fin 3, FL.gen v ≤ u ⊔ otherPair g := fun v => by
      have : v = i ∨ v = j ∨ v = g := by omega
      rcases this with rfl | rfl | rfl
      · exact (gen_le_otherPair hig).trans le_sup_right
      · exact (gen_le_otherPair hjg).trans le_sup_right
      · exact hgu.trans le_sup_left
    exact sup_le (sup_le (hcov 0) (hcov 1)) (hcov 2)
  have sup_pair_chain : ∀ g h u, (u = FL.gen h ∨ u = liftG h ∨ u = corner h) →
      otherPair g ⊔ u ∈ T14 := fun g h u hu => by
    rcases chain_bounds h u hu with ⟨h1, h2⟩
    by_cases hgh : g = h
    · subst hgh; rw [sup_comm, sup_top_of_gen_pair g u h1]; exact htop
    · rw [sup_eq_left.mpr (h2.trans (corner_le_otherPair (Ne.symm hgh)))]; exact hpair g
  rcases T14_cases ha with rfl | rfl | ⟨g, rfl⟩ | ⟨g, hga⟩
  · rw [sup_eq_left.mpr (le_top3 b)]; exact htop
  · rw [sup_comm]; exact hbot_sup b hb
  · rcases T14_cases hb with rfl | rfl | ⟨h, rfl⟩ | ⟨h, hhb⟩
    · rw [sup_eq_right.mpr (le_top3 _)]; exact htop
    · exact hbot_sup _ ha
    · by_cases hgh : g = h
      · subst hgh; rwa [sup_idem]
      · rw [sup_top_of_gen_pair h (otherPair g) (gen_le_otherPair (Ne.symm hgh))]; exact htop
    · exact sup_pair_chain g h b hhb
  · rcases T14_cases hb with rfl | rfl | ⟨h, rfl⟩ | ⟨h, hhb⟩
    · rw [sup_eq_right.mpr (le_top3 _)]; exact htop
    · exact hbot_sup _ ha
    · rw [sup_comm]; exact sup_pair_chain h g a hga
    · by_cases hgh : g = h
      · subst hgh
        have hgl : FL.gen g ≤ liftG g := le_sup_left
        rcases hga with rfl | rfl | rfl <;> rcases hhb with rfl | rfl | rfl
        · rwa [sup_idem]
        · rwa [sup_eq_right.mpr hgl]
        · rwa [sup_eq_right.mpr (gen_le_corner g)]
        · rwa [sup_eq_left.mpr hgl]
        · rwa [sup_idem]
        · rwa [sup_eq_right.mpr (liftG_le_corner g)]
        · rwa [sup_eq_left.mpr (gen_le_corner g)]
        · rwa [sup_eq_left.mpr (liftG_le_corner g)]
        · rwa [sup_idem]
      · rcases fin3_third hgh with ⟨k, hgk, hhk, _⟩
        rcases chain_bounds g a hga with ⟨ha1, ha2⟩
        rcases chain_bounds h b hhb with ⟨hb1, hb2⟩
        have heq : a ⊔ b = otherPair k := le_antisymm
          (sup_le (ha2.trans (corner_le_otherPair hgk)) (hb2.trans (corner_le_otherPair hhk)))
          (by rw [otherPair_eq_sup hgh hgk hhk]; exact sup_le_sup ha1 hb1)
        rw [heq]; exact hpair k

lemma T14_finset_sup' {S : Finset FL3} (hS : S.Nonempty) (hsub : ∀ u ∈ S, u ∈ T14) :
    S.sup' hS id ∈ T14 := by
  classical
  induction hS using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hsub a (Finset.mem_singleton_self a)
  | cons a s has hs ih =>
    rw [Finset.sup'_cons hs]
    exact T14_sup_closed (hsub a (Finset.mem_cons_self a s))
      (ih (fun u hu => hsub u (Finset.mem_cons_of_mem hu)))

lemma T11_finset_inf' {S : Finset FL3} (hS : S.Nonempty) (hsub : ∀ u ∈ S, u ∈ T11) :
    S.inf' hS id ∈ T11 := by
  classical
  induction hS using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hsub a (Finset.mem_singleton_self a)
  | cons a s has hs ih =>
    rw [Finset.inf'_cons hs]
    exact T11_inf_closed (hsub a (Finset.mem_cons_self a s))
      (ih (fun u hu => hsub u (Finset.mem_cons_of_mem hu)))

lemma gen_mem_T14 (g : Fin 3) : FL.gen g ∈ T14 := by
  rw [mem_T14_iff]
  fin_cases g
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))

lemma mem_T11_of_mem_T14_not_gen {w : FL3} (hw : w ∈ T14) (hng : ¬ ∃ g, w = FL.gen g) :
    w ∈ T11 := by
  rw [mem_T14_iff] at hw
  rcases hw with rfl | rfl | rfl | h11
  · exact absurd ⟨0, rfl⟩ hng
  · exact absurd ⟨1, rfl⟩ hng
  · exact absurd ⟨2, rfl⟩ hng
  · exact h11

/-- Proposition 7.3: every fixed point of a strictly inflationary self-embedding lies in `T11`. -/
lemma strict_infl_fix_mem_T11 {Ψ : LatticeHom FL3 FL3} (hΨ : Function.Injective Ψ)
    (hinf : IsInfl Ψ) (hstrict : ∀ g : Fin 3, Ψ (FL.gen g) ≠ FL.gen g)
    {w : FL3} (hw : Ψ w = w) : w ∈ T11 := by
  induction hn : FL.minSize w using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    rcases FL.trichotomy w with ⟨g, rfl⟩ | hJ | hM
    · exact absurd hw (hstrict g)
    · have hsub : ∀ u ∈ FL.J w, u ∈ T14 := by
        intro u hu
        by_cases hg : ∃ g, u = FL.gen g
        · rcases hg with ⟨g, rfl⟩; exact gen_mem_T14 g
        · have hfixu := infl_fixes_mem_J hΨ hinf hw hu hg
          have hu11 := ih (FL.minSize u) (hn ▸ FL.minSize_lt_of_mem_J hJ hu) hfixu rfl
          exact (mem_T14_iff u).mpr (Or.inr (Or.inr (Or.inr hu11)))
      have hw14 : w ∈ T14 := FL.J_sup' w ▸ T14_finset_sup' (FL.J_nonempty w) hsub
      have hng_w : ¬ ∃ g, w = FL.gen g := fun ⟨g, hg⟩ => hstrict g (hg ▸ hw)
      exact mem_T11_of_mem_T14_not_gen hw14 hng_w
    · have hsub : ∀ u ∈ FL.M w, u ∈ T11 := by
        intro u hu
        by_cases hg : ∃ g, u = FL.gen g
        · rcases hg with ⟨g, rfl⟩
          exact absurd (infl_fixes_gen_mem_M hinf hw hu) (hstrict g)
        · have hfixu := infl_fixes_mem_M hΨ hinf hw hu hg
          exact ih (FL.minSize u) (hn ▸ FL.minSize_lt_of_mem_M hM hu) hfixu rfl
      exact FL.M_inf' w ▸ T11_finset_inf' (FL.M_nonempty w) hsub

/-- Twelve explicit elements of `FL (Fin 3)` that are pairwise distinct
(verified by evaluating in the Boolean lattice `(Fin 3 → Bool) → Bool`). -/
def twelveElts : Fin 12 → FL3
  | 0 => x0
  | 1 => y0
  | 2 => z0
  | 3 => x0 ⊔ y0
  | 4 => x0 ⊔ z0
  | 5 => y0 ⊔ z0
  | 6 => x0 ⊔ y0 ⊔ z0
  | 7 => x0 ⊓ y0
  | 8 => x0 ⊓ z0
  | 9 => y0 ⊓ z0
  | 10 => x0 ⊓ y0 ⊓ z0
  | 11 => botB

def twelveBool : Fin 12 → Bool → Bool → Bool → Bool
  | 0, a, _, _ => a
  | 1, _, b, _ => b
  | 2, _, _, c => c
  | 3, a, b, _ => a || b
  | 4, a, _, c => a || c
  | 5, _, b, c => b || c
  | 6, a, b, c => a || b || c
  | 7, a, b, _ => a && b
  | 8, a, _, c => a && c
  | 9, _, b, c => b && c
  | 10, a, b, c => a && b && c
  | 11, a, b, c => (a || b) && (a || c) && (b || c)

lemma twelveBool_injective : Function.Injective twelveBool := by
  intro i j hij
  have h : ∀ a b c : Bool, twelveBool i a b c = twelveBool j a b c := fun a b c =>
    congrFun (congrFun (congrFun hij a) b) c
  revert i j h
  decide

lemma twelveElts_injective : Function.Injective twelveElts := by
  let ev : LatticeHom FL3 (Bool → Bool → Bool → Bool) :=
    FL.lift (fun i a b c => match i with | 0 => a | 1 => b | 2 => c)
  have hev : ∀ k : Fin 12, ev (twelveElts k) = twelveBool k := by
    intro k
    fin_cases k <;> (ext a b c; simp [ev, twelveElts, twelveBool, x0, y0, z0, botB])
  intro i j hij
  exact twelveBool_injective (by rw [← hev i, ← hev j, hij])

lemma complexity_w2 : 2 ≤ FL.complexity (x0 ⊔ (y0 ⊓ z0)) := by
  let w := x0 ⊔ (y0 ⊓ z0)
  have hy_not : ¬ y0 ≤ w := by
    intro h
    rcases FL.gen_le_sup h with h1 | h2
    · exact absurd (FL.gen_le_gen.mp h1) (by decide)
    · exact absurd (FL.gen_le_gen.mp (h2.trans inf_le_right)) (by decide)
  have hz_not : ¬ z0 ≤ w := by
    intro h
    rcases FL.gen_le_sup h with h1 | h2
    · exact absurd (FL.gen_le_gen.mp h1) (by decide)
    · exact absurd (FL.gen_le_gen.mp (h2.trans inf_le_left)) (by decide)
  have hx_not : ¬ x0 ≤ y0 ⊓ z0 := fun h => absurd (FL.gen_le_gen.mp (h.trans inf_le_left)) (by decide)
  have hyz_not : ¬ y0 ⊓ z0 ≤ x0 := fun h => by
    rcases FL.inf_le_gen h with h1 | h2
    · exact absurd (FL.gen_le_gen.mp h1) (by decide)
    · exact absurd (FL.gen_le_gen.mp h2) (by decide)
  classical
  have hcanon : FL.IsCanonJoin w {x0, y0 ⊓ z0} := by
    refine ⟨by simp, by simp [w], ?_, ?_⟩
    · intro a ha b hb hab
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · rfl
      · exact absurd hab hx_not
      · exact absurd hab hyz_not
      · rfl
    · intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact FL.IsJoinPrimeBelow.of_gen le_sup_left
      · exact FL.IsJoinPrimeBelow.of_inf le_sup_right hy_not hz_not
  have hJw : FL.J w = {x0, y0 ⊓ z0} := FL.J_eq_of_isCanonJoin hcanon
  have hne : x0 ≠ y0 ⊓ z0 := fun h => hx_not h.le
  have hcard : 2 ≤ (FL.J w).card := by rw [hJw, Finset.card_pair hne]
  have hng : ¬ ∃ g, y0 ⊓ z0 = FL.gen g := by
    rintro ⟨g, hg⟩
    have h1 : g = 1 := FL.gen_le_gen.mp (hg.symm.le.trans inf_le_left)
    have h2 : g = 2 := FL.gen_le_gen.mp (hg.symm.le.trans inf_le_right)
    omega
  have hc1 : 1 ≤ FL.complexity (y0 ⊓ z0) := by
    have : FL.complexity (y0 ⊓ z0) ≠ 0 := fun h0 => hng (FL.complexity_eq_zero_iff.mp h0)
    omega
  rw [FL.complexity_of_proper_J hcard]
  have hle : FL.complexity (y0 ⊓ z0) ≤ (FL.J w).sup FL.complexity :=
    Finset.le_sup (f := FL.complexity) (by simp [hJw])
  omega

lemma complexity_one_J_is_pair {v : FL3} (hJv : 2 ≤ (FL.J v).card)
    (hcv : FL.complexity v = 1) (hne_top : v ≠ top3) :
    ∃ x y : Fin 3, x ≠ y ∧ v = FL.gen x ⊔ FL.gen y := by
  have hallgen : ∀ a ∈ FL.J v, ∃ g : Fin 3, a = FL.gen g := fun a ha => by
    have h1 : FL.complexity a ≤ (FL.J v).sup FL.complexity := Finset.le_sup (f := FL.complexity) ha
    have h2 := FL.complexity_of_proper_J hJv
    exact FL.complexity_eq_zero_iff.mp (by omega)
  classical
  let G : Finset (Fin 3) := Finset.univ.filter (fun g => FL.gen g ∈ FL.J v)
  have hJeq : FL.J v = G.image FL.gen := by
    ext a
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, G]
    exact ⟨fun ha => by rcases hallgen a ha with ⟨g, rfl⟩; exact ⟨g, ha, rfl⟩,
           fun ⟨g, hg, hga⟩ => hga ▸ hg⟩
  have hGcard : G.card = (FL.J v).card := by
    rw [hJeq, Finset.card_image_of_injective _ FL.gen_injective]
  have hGle3 : G.card ≤ 3 := (Finset.card_le_univ G).trans (by simp)
  have hGne3 : G.card ≠ 3 := by
    intro h3
    have hGuniv : G = Finset.univ := Finset.eq_univ_of_card G (by simpa using h3)
    apply hne_top
    rw [← FL.J_sup' v]
    apply le_antisymm (le_top3 _)
    have hmem : ∀ i : Fin 3, FL.gen i ∈ FL.J v := fun i => by
      rw [hJeq, hGuniv]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    exact sup_le (sup_le (Finset.le_sup' (f := id) (hmem 0)) (Finset.le_sup' (f := id) (hmem 1)))
      (Finset.le_sup' (f := id) (hmem 2))
  rcases Finset.card_eq_two.mp (by omega : G.card = 2) with ⟨x, y, hxy, hGxy⟩
  refine ⟨x, y, hxy, ?_⟩
  rw [← FL.J_sup' v]
  have hJpair : FL.J v = {FL.gen x, FL.gen y} := by rw [hJeq, hGxy]; simp
  simp [hJpair]

lemma ne_top3_of_child {u v : FL3} (hv_mem : v ∈ FL.J u ∨ v ∈ FL.M u)
    (hcu : FL.complexity u = 2) (hcv : FL.complexity v = 1) : v ≠ top3 := by
  intro htop
  rcases hv_mem with hvJ | hvM
  · have hJ2 : 2 ≤ (FL.J u).card := by
      rcases FL.trichotomy u with ⟨g, rfl⟩ | hJ | hM
      · rw [FL.complexity_gen] at hcu; omega
      · exact hJ
      · exfalso
        have hc1 : (FL.J u).card = 1 := by
          have := (FL.J_nonempty u).card_pos
          have : ¬ 2 ≤ (FL.J u).card := fun hJ => FL.not_both_proper u ⟨hJ, hM⟩
          omega
        rw [FL.J_eq_singleton_iff.mpr hc1, Finset.mem_singleton] at hvJ
        subst hvJ; omega
    rcases Finset.one_lt_card.mp (by omega : 1 < (FL.J u).card) with ⟨a, ha, b, hb, hab⟩
    by_cases hva : v = a
    · exact hab (FL.J_antichain hb ha (hva ▸ htop ▸ le_top3 b)).symm
    · exact hva (FL.J_antichain ha hvJ (htop ▸ le_top3 a)).symm
  · have hM2 : 2 ≤ (FL.M u).card := by
      rcases FL.trichotomy u with ⟨g, rfl⟩ | hJ | hM
      · rw [FL.complexity_gen] at hcu; omega
      · exfalso
        have hc1 : (FL.M u).card = 1 := by
          have := (FL.M_nonempty u).card_pos
          have : ¬ 2 ≤ (FL.M u).card := fun hM => FL.not_both_proper u ⟨hJ, hM⟩
          omega
        rw [FL.M_card] at hc1
        rw [FL.mem_M_iff, FL.J_eq_singleton_iff.mpr hc1, Finset.mem_singleton] at hvM
        have : v = u := FL.dual_injective hvM
        subst this; omega
      · exact hM
    rcases Finset.one_lt_card.mp (by omega : 1 < (FL.M u).card) with ⟨a, ha, b, hb, hab⟩
    by_cases hva : v = a
    · exact hab (FL.M_antichain hb ha (hva ▸ htop ▸ le_top3 b)).symm
    · exact hva (FL.M_antichain ha hvM (htop ▸ le_top3 a)).symm

lemma complexity_one_is_pair {u v : FL3} (hv_mem : v ∈ FL.J u ∨ v ∈ FL.M u)
    (hcu : FL.complexity u = 2) (hcv : FL.complexity v = 1) :
    (∃ x y : Fin 3, x ≠ y ∧ v = FL.gen x ⊔ FL.gen y) ∨
    (∃ x y : Fin 3, x ≠ y ∧ v = FL.gen x ⊓ FL.gen y) := by
  rcases FL.trichotomy v with ⟨g, rfl⟩ | hJv | hMv
  · rw [FL.complexity_gen] at hcv; omega
  · exact Or.inl (complexity_one_J_is_pair hJv hcv (ne_top3_of_child hv_mem hcu hcv))
  · right
    have hmem_d : FL.dual v ∈ FL.J (FL.dual u) ∨ FL.dual v ∈ FL.M (FL.dual u) := by
      rcases hv_mem with hvJ | hvM
      · exact Or.inr (by rw [FL.mem_M_iff, FL.dual_dual, FL.dual_dual]; exact hvJ)
      · exact Or.inl (FL.mem_M_iff.mp hvM)
    have hne : FL.dual v ≠ top3 :=
      ne_top3_of_child hmem_d (by rwa [FL.complexity_dual]) (by rwa [FL.complexity_dual])
    rcases complexity_one_J_is_pair (FL.M_card v ▸ hMv) (by rwa [FL.complexity_dual]) hne with
      ⟨x, y, hxy, heq⟩
    refine ⟨x, y, hxy, FL.dual_injective ?_⟩
    simpa [FL.dual_inf] using heq

/-- Proposition 7.4: if a proper self-embedding `Θ` fixes the image of a self-embedding `ι`
pointwise, then some positive power of `Θ` or of `dualHom Θ` is inflationary and fixes
the image of `ι` (or `dualHom ι`) pointwise. -/
lemma exists_infl_power {Θ ι : LatticeHom FL3 FL3}
    (hΘ : Function.Injective Θ) (hι : Function.Injective ι)
    (hfix : ∀ w, Θ (ι w) = ι w) :
    (∃ m : ℕ, 0 < m ∧ IsInfl (iterHom Θ m)) ∨
    (∃ m : ℕ, 0 < m ∧ IsInfl (iterHom (FL.dualHom Θ) m)) := by
  let w0 := ι (x0 ⊔ (y0 ⊓ z0))
  have hc : 2 ≤ FL.complexity w0 := complexity_w2.trans (FL.complexity_le_map hι _)
  rcases descent_to_one hΘ (hfix _) hc with ⟨e, d, u, v, _, hd, hcu, _, hvmem, hcv, hfixv⟩
  rcases complexity_one_is_pair hvmem hcu hcv with ⟨x, y, hxy, rfl⟩ | ⟨x, y, hxy, rfl⟩
  · left
    rcases fin3_third hxy with ⟨z, hxz, hyz, _⟩
    rcases lem_fixed_join2 (iterHom_injective hΘ d) hxy hxz hyz hfixv with h1 | h2
    · exact ⟨d, hd, h1⟩
    · refine ⟨d * 2, by omega, fun g => ?_⟩
      rw [← iterHom_mul]; exact h2 g
  · right
    rcases fin3_third hxy with ⟨z, hxz, hyz, _⟩
    have hfixv' : iterHom (FL.dualHom Θ) d (FL.gen x ⊔ FL.gen y) = FL.gen x ⊔ FL.gen y := by
      rw [iterHom_dualHom, FL.dualHom_apply, FL.dual_sup, FL.dual_gen, FL.dual_gen, hfixv,
          FL.dual_inf, FL.dual_gen, FL.dual_gen]
    rcases lem_fixed_join2 (iterHom_injective (FL.dualHom_injective hΘ) d) hxy hxz hyz hfixv' with h1 | h2
    · exact ⟨d, hd, h1⟩
    · refine ⟨d * 2, by omega, fun g => ?_⟩
      rw [← iterHom_mul]; exact h2 g

/-- Theorem E: every proper self-embedding of `FL (Fin 3)` fixing the image of a self-embedding
pointwise fixes some generator. -/
lemma fixes_gen_of_fix_embedding {Θ ι : LatticeHom FL3 FL3}
    (hΘ : Function.Injective Θ) (hproper : ¬ Function.Surjective Θ)
    (hι : Function.Injective ι) (hfix : ∀ w, Θ (ι w) = ι w) :
    ∃ g : Fin 3, Θ (FL.gen g) = FL.gen g := by
  have no_strict : ∀ (Ψ σ : LatticeHom FL3 FL3),
      Function.Injective Ψ → IsInfl Ψ → Function.Injective σ →
      (∀ w, Ψ (σ w) = σ w) → ∃ g : Fin 3, Ψ (FL.gen g) = FL.gen g := by
    intro Ψ σ hΨ hinf hσ hfixσ
    by_contra hall
    push Not at hall
    have hsub : ∀ k : Fin 12, σ (twelveElts k) ∈ T11 := fun k =>
      strict_infl_fix_mem_T11 hΨ hinf hall (hfixσ (twelveElts k))
    let f : Fin 12 → {w // w ∈ T11} := fun k => ⟨σ (twelveElts k), hsub k⟩
    have hfinj : Function.Injective f := fun a b hab =>
      twelveElts_injective (hσ (congrArg Subtype.val hab))
    have hcard : 12 ≤ T11.card := by
      simpa using Fintype.card_le_of_injective f hfinj
    have := T11_card_le
    omega
  rcases exists_infl_power hΘ hι hfix with ⟨m, hm, hinf⟩ | ⟨m, hm, hinf⟩
  · have hfixm : ∀ w, iterHom Θ m (ι w) = ι w := fun w => iterHom_fix (hfix w) m
    rcases no_strict (iterHom Θ m) ι (iterHom_injective hΘ m) hinf hι hfixm with ⟨g, hg⟩
    exact ⟨g, power_fixes_gen_imp_fixes_gen hΘ hproper hm hg⟩
  · have hfixd : ∀ w, FL.dualHom Θ (FL.dualHom ι w) = FL.dualHom ι w := fun w => by
      simp [FL.dualHom_apply, hfix]
    have hfixm : ∀ w, iterHom (FL.dualHom Θ) m (FL.dualHom ι w) = FL.dualHom ι w :=
      fun w => iterHom_fix (hfixd w) m
    rcases no_strict (iterHom (FL.dualHom Θ) m) (FL.dualHom ι)
        (iterHom_injective (FL.dualHom_injective hΘ) m) hinf (FL.dualHom_injective hι) hfixm with
      ⟨g, hg⟩
    have hdg := power_fixes_gen_imp_fixes_gen (FL.dualHom_injective hΘ)
      (dualHom_not_surjective hproper) hm hg
    refine ⟨g, FL.dual_injective ?_⟩
    simpa [FL.dualHom_apply] using hdg

/-! ### Part 5: Lemma 5, Lemma 8.1 (Core), Theorem G, and Theorem H (Dean's Problem) -/

/-- Lemma 5: an inflationary self-embedding fixing `z` and moving `x` and `y` fixes only
elements above `z ⊓ (x ⊔ y)`. -/
lemma infl_fix_ge_c {Ψ : LatticeHom FL3 FL3} (hΨ : Function.Injective Ψ) (hinf : IsInfl Ψ)
    {x y z : Fin 3} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : Ψ (FL.gen x) ≠ FL.gen x) (hy : Ψ (FL.gen y) ≠ FL.gen y)
    {w : FL3} (hw : Ψ w = w) :
    FL.gen z ⊓ (FL.gen x ⊔ FL.gen y) ≤ w := by
  let c := FL.gen z ⊓ (FL.gen x ⊔ FL.gen y)
  have hcov : ∀ g : Fin 3, g = x ∨ g = y ∨ g = z := fun g => by omega
  have hgen_eq_z : ∀ g : Fin 3, Ψ (FL.gen g) = FL.gen g → g = z := by
    intro g hg
    rcases hcov g with rfl | rfl | rfl
    · exact absurd hg hx
    · exact absurd hg hy
    · rfl
  have hc_le_pair : ∀ g₁ g₂ : Fin 3, g₁ ≠ g₂ → c ≤ FL.gen g₁ ⊔ FL.gen g₂ := by
    intro g₁ g₂ hne
    rcases hcov g₁ with rfl | rfl | rfl <;> rcases hcov g₂ with rfl | rfl | rfl
    · exact absurd rfl hne
    · exact inf_le_right
    · exact inf_le_left.trans le_sup_right
    · rw [sup_comm]; exact inf_le_right
    · exact absurd rfl hne
    · exact inf_le_left.trans le_sup_right
    · exact inf_le_left.trans le_sup_left
    · exact inf_le_left.trans le_sup_left
    · exact absurd rfl hne
  induction hn : FL.minSize w using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    rcases FL.trichotomy w with ⟨g, rfl⟩ | hJ | hM
    · rw [hgen_eq_z g hw]; exact inf_le_left
    · by_cases hex : ∃ u ∈ FL.J w, ¬ ∃ g, u = FL.gen g
      · rcases hex with ⟨u, hu, hng⟩
        have hfixu := infl_fixes_mem_J hΨ hinf hw hu hng
        exact (ih (FL.minSize u) (hn ▸ FL.minSize_lt_of_mem_J hJ hu) hfixu rfl).trans (FL.J_le hu)
      · push Not at hex
        rcases Finset.one_lt_card.mp (by omega : 1 < (FL.J w).card) with ⟨a, ha, b, hb, hab⟩
        rcases hex a ha with ⟨g₁, rfl⟩
        rcases hex b hb with ⟨g₂, rfl⟩
        have hne : g₁ ≠ g₂ := fun h => hab (h ▸ rfl)
        exact (hc_le_pair g₁ g₂ hne).trans (sup_le (FL.J_le ha) (FL.J_le hb))
    · rw [← FL.M_inf' w]
      refine Finset.le_inf' (FL.M_nonempty w) _ (fun u hu => ?_)
      by_cases hg : ∃ g, u = FL.gen g
      · rcases hg with ⟨g, rfl⟩
        rw [hgen_eq_z g (infl_fixes_gen_mem_M hinf hw hu)]
        exact inf_le_left
      · have hfixu := infl_fixes_mem_M hΨ hinf hw hu hg
        exact ih (FL.minSize u) (hn ▸ FL.minSize_lt_of_mem_M hM hu) hfixu rfl

/-- Lemma 8.1 (the core): no proper inflationary self-embedding `Ψ` can fix the image of a
self-embedding `Θ₁` that fixes a generator `z`. -/
lemma core_contradiction {Θ₁ Ψ : LatticeHom FL3 FL3}
    (hΘ₁ : Function.Injective Θ₁) (hΨ : Function.Injective Ψ)
    (hproper : ¬ Function.Surjective Ψ) (hinf : IsInfl Ψ)
    {z : Fin 3} (hz : Θ₁ (FL.gen z) = FL.gen z)
    (hfix : ∀ w, Ψ (Θ₁ w) = Θ₁ w) : False := by
  rcases fin3_other_two z with ⟨x, y, hxy, hxz, hyz⟩
  have hΨz : Ψ (FL.gen z) = FL.gen z := by rw [← hz, hfix]
  have hΨx : Ψ (FL.gen x) ≠ FL.gen x := fun hx =>
    hproper (by rw [fixes_two_gens_eq_id hΨ hxz hx hΨz]; exact Function.surjective_id)
  have hΨy : Ψ (FL.gen y) ≠ FL.gen y := fun hy =>
    hproper (by rw [fixes_two_gens_eq_id hΨ hyz hy hΨz]; exact Function.surjective_id)
  have hc_le_b : FL.gen z ⊓ (FL.gen x ⊔ FL.gen y) ≤ Θ₁ (FL.gen y) :=
    infl_fix_ge_c hΨ hinf hxy hxz hyz hΨx hΨy (hfix (FL.gen y))
  have ha_le_xy : Θ₁ (FL.gen x ⊔ FL.gen y) ≤ FL.gen x ⊔ FL.gen y := by
    rcases FL.partition_fin3 hxy hxz hyz (Θ₁ (FL.gen x ⊔ FL.gen y)) with h1 | h2
    · exfalso
      have h1' : Θ₁ (FL.gen z) ≤ Θ₁ (FL.gen x ⊔ FL.gen y) := hz.symm ▸ h1
      exact not_gen_le_sup_other hxz hyz (FL.hom_reflects_le hΘ₁ h1')
    · exact h2
  have ha_le : Θ₁ (FL.gen x) ≤ FL.gen x ⊔ FL.gen y :=
    (OrderHomClass.mono Θ₁ le_sup_left).trans ha_le_xy
  have hle : Θ₁ (FL.gen z ⊓ FL.gen x) ≤ Θ₁ (FL.gen y) := by
    rw [map_inf, hz]
    exact (inf_le_inf le_rfl ha_le).trans hc_le_b
  have hzx_le_y : FL.gen z ⊓ FL.gen x ≤ FL.gen y := FL.hom_reflects_le hΘ₁ hle
  rcases FL.inf_le_gen hzx_le_y with h1 | h2
  · exact hyz (FL.gen_le_gen.mp h1).symm
  · exact hxy (FL.gen_le_gen.mp h2)

/-- Theorem G: there is no coherent chain of length three in `FL (Fin 3)`. -/
lemma no_coherent3 {Θ₀ Θ₁ Θ₂ : LatticeHom FL3 FL3}
    (h0 : Function.Injective Θ₀) (h1 : Function.Injective Θ₁) (h2 : Function.Injective Θ₂)
    (hp1 : ¬ Function.Surjective Θ₁) (hp2 : ¬ Function.Surjective Θ₂)
    (h10 : ∀ w, Θ₁ (Θ₀ w) = Θ₀ w) (h21 : ∀ w, Θ₂ (Θ₁ w) = Θ₁ w) : False := by
  rcases fixes_gen_of_fix_embedding h1 hp1 h0 h10 with ⟨z, hz⟩
  rcases exists_infl_power h2 h1 h21 with ⟨m, hm, hinf⟩ | ⟨m, hm, hinf⟩
  · exact core_contradiction h1 (iterHom_injective h2 m)
      (iterHom_not_surjective hp2 hm) hinf hz (fun w => iterHom_fix (h21 w) m)
  · have hzd : FL.dualHom Θ₁ (FL.gen z) = FL.gen z := by simp [FL.dualHom_apply, hz]
    have h21d : ∀ w, FL.dualHom Θ₂ (FL.dualHom Θ₁ w) = FL.dualHom Θ₁ w := fun w => by
      simp [FL.dualHom_apply, h21]
    exact core_contradiction (FL.dualHom_injective h1)
      (iterHom_injective (FL.dualHom_injective h2) m)
      (iterHom_not_surjective (dualHom_not_surjective hp2) hm) hinf hzd
      (fun w => iterHom_fix (h21d w) m)

/-! ### Part 6: Universal property transfer and Theorem H -/

/-- Any lattice satisfying `IsFreeOn` on `X : Type u` is isomorphic to `FL X`. -/
noncomputable def isoFL {X L : Type u} [Lattice L] (genL : X → L)
    (hfree : OMA.S_arxiv_2611_18541.IsFreeOn genL) :
    LatticeHom L (FL X) × LatticeHom (FL X) L :=
  (Classical.choose (hfree (FL X) FL.gen), FL.lift genL)

lemma isoFL_left_inv {X L : Type u} [Lattice L] (genL : X → L)
    (hfree : OMA.S_arxiv_2611_18541.IsFreeOn genL) (a : L) :
    (isoFL genL hfree).2 ((isoFL genL hfree).1 a) = a := by
  have hspec := Classical.choose_spec (hfree (FL X) FL.gen)
  have hcomp : ∀ x : X, ((isoFL genL hfree).2.comp (isoFL genL hfree).1) (genL x) = genL x := by
    intro x
    change FL.lift genL ((Classical.choose (hfree (FL X) FL.gen)) (genL x)) = genL x
    rw [hspec.1 x]; rfl
  rcases hfree L genL with ⟨e, _, he_uniq⟩
  have heq : (isoFL genL hfree).2.comp (isoFL genL hfree).1 = LatticeHom.id L :=
    (he_uniq _ hcomp).trans (he_uniq (LatticeHom.id L) (fun _ => rfl)).symm
  exact congrFun (congrArg DFunLike.coe heq) a

lemma isoFL_right_inv {X L : Type u} [Lattice L] (genL : X → L)
    (hfree : OMA.S_arxiv_2611_18541.IsFreeOn genL) (a : FL X) :
    (isoFL genL hfree).1 ((isoFL genL hfree).2 a) = a := by
  have hspec := Classical.choose_spec (hfree (FL X) FL.gen)
  have heq : (isoFL genL hfree).1.comp (isoFL genL hfree).2 = LatticeHom.id (FL X) := by
    refine FL.hom_ext (fun x => ?_)
    change (Classical.choose (hfree (FL X) FL.gen)) (genL x) = FL.gen x
    exact hspec.1 x
  exact congrFun (congrArg DFunLike.coe heq) a

/-- Any lattice satisfying `IsFreeOn` on `Fin 3` is isomorphic to `FL (ULift.{u, 0} (Fin 3))`. -/
noncomputable def isoFL3 {F : Type u} [Lattice F] (three : Fin 3 → F)
    (hfree : OMA.S_arxiv_2611_18541.IsFreeOn three) :
    LatticeHom F (FL (ULift.{u, 0} (Fin 3))) × LatticeHom (FL (ULift.{u, 0} (Fin 3))) F :=
  (Classical.choose (hfree (FL (ULift.{u, 0} (Fin 3))) (fun i => FL.gen (ULift.up i))),
   FL.lift (fun u => three u.down))

lemma isoFL3_left_inv {F : Type u} [Lattice F] (three : Fin 3 → F)
    (hfree : OMA.S_arxiv_2611_18541.IsFreeOn three) (a : F) :
    (isoFL3 three hfree).2 ((isoFL3 three hfree).1 a) = a := by
  let g : Fin 3 → FL (ULift.{u, 0} (Fin 3)) := fun i => FL.gen (ULift.up i)
  have hspec := Classical.choose_spec (hfree (FL (ULift.{u, 0} (Fin 3))) g)
  have hcomp : ∀ i : Fin 3, ((isoFL3 three hfree).2.comp (isoFL3 three hfree).1) (three i) = three i := by
    intro i
    change FL.lift (fun u => three u.down) ((Classical.choose (hfree (FL (ULift.{u, 0} (Fin 3))) g)) (three i)) = three i
    rw [hspec.1 i]; rfl
  rcases hfree F three with ⟨e, _, he_uniq⟩
  have heq : (isoFL3 three hfree).2.comp (isoFL3 three hfree).1 = LatticeHom.id F :=
    (he_uniq _ hcomp).trans (he_uniq (LatticeHom.id F) (fun _ => rfl)).symm
  exact congrFun (congrArg DFunLike.coe heq) a

lemma isoFL3_right_inv {F : Type u} [Lattice F] (three : Fin 3 → F)
    (hfree : OMA.S_arxiv_2611_18541.IsFreeOn three) (a : FL (ULift.{u, 0} (Fin 3))) :
    (isoFL3 three hfree).1 ((isoFL3 three hfree).2 a) = a := by
  let g : Fin 3 → FL (ULift.{u, 0} (Fin 3)) := fun i => FL.gen (ULift.up i)
  have hspec := Classical.choose_spec (hfree (FL (ULift.{u, 0} (Fin 3))) g)
  have heq : (isoFL3 three hfree).1.comp (isoFL3 three hfree).2 = LatticeHom.id (FL (ULift.{u, 0} (Fin 3))) := by
    refine FL.hom_ext (fun u => ?_)
    change (Classical.choose (hfree (FL (ULift.{u, 0} (Fin 3))) g)) (three u.down) = FL.gen u
    exact hspec.1 u.down
  exact congrFun (congrArg DFunLike.coe heq) a

/-- Theorem H (Dean's problem) inside `FL X` with links isomorphic to `FL (Fin 3)`. -/
lemma no_chain_in_FL {X : Type u} (chain : ℕ → Sublattice (FL X))
    (hstrict : StrictMono chain)
    (hiso : ∀ k, Nonempty (↥(chain k) ≃o FL3)) : False := by
  classical
  -- Extract injective LatticeHoms `φ k : FL3 → FL X` with range `chain k`
  let e : ∀ k, ↥(chain k) ≃o FL3 := fun k => Classical.choice (hiso k)
  let φ : ℕ → LatticeHom FL3 (FL X) := fun k =>
    { toFun := fun w => ((e k).symm w : FL X)
      map_sup' := fun a b => by rw [OrderIso.map_sup]; rfl
      map_inf' := fun a b => by rw [OrderIso.map_inf]; rfl }
  have hφ_inj : ∀ k, Function.Injective (φ k) := fun k a b h =>
    (e k).symm.injective (Subtype.ext h)
  have hφ_mem : ∀ k w, φ k w ∈ chain k := fun k w => ((e k).symm w).2
  have hφ_range : ∀ k x, x ∈ chain k → ∃ w, φ k w = x := fun k x hx =>
    ⟨e k ⟨x, hx⟩, by simp [φ]⟩
  -- Define transitions `θ j k : FL3 → FL3` for `j ≤ k`
  let θ : ∀ j k, j ≤ k → LatticeHom FL3 FL3 := fun j k hjk =>
    { toFun := fun w => e k ⟨φ j w, hstrict.monotone hjk (hφ_mem j w)⟩
      map_sup' := fun a b => by
        have h1 : (⟨φ j (a ⊔ b), hstrict.monotone hjk (hφ_mem j (a ⊔ b))⟩ : ↥(chain k)) =
            ⟨φ j a, hstrict.monotone hjk (hφ_mem j a)⟩ ⊔ ⟨φ j b, hstrict.monotone hjk (hφ_mem j b)⟩ :=
          Subtype.ext (map_sup (φ j) a b)
        rw [h1, OrderIso.map_sup]
      map_inf' := fun a b => by
        have h1 : (⟨φ j (a ⊓ b), hstrict.monotone hjk (hφ_mem j (a ⊓ b))⟩ : ↥(chain k)) =
            ⟨φ j a, hstrict.monotone hjk (hφ_mem j a)⟩ ⊓ ⟨φ j b, hstrict.monotone hjk (hφ_mem j b)⟩ :=
          Subtype.ext (map_inf (φ j) a b)
        rw [h1, OrderIso.map_inf] }
  have hcompat : ∀ j k (hjk : j ≤ k) w, φ k (θ j k hjk w) = φ j w := fun j k hjk w => by
    change (((e k).symm (e k ⟨φ j w, _⟩) : ↥(chain k)) : FL X) = φ j w
    simp
  have hθ_inj : ∀ j k (hjk : j ≤ k), Function.Injective (θ j k hjk) := fun j k hjk a b h =>
    hφ_inj j (by rw [← hcompat j k hjk a, ← hcompat j k hjk b, h])
  have hcocycle : ∀ i j k (hij : i ≤ j) (hjk : j ≤ k) w,
      θ j k hjk (θ i j hij w) = θ i k (hij.trans hjk) w := fun i j k hij hjk w =>
    hφ_inj k (by rw [hcompat j k hjk, hcompat i j hij, hcompat i k (hij.trans hjk)])
  have hθ_proper : ∀ j k (hjk : j < k), ¬ Function.Surjective (θ j k hjk.le) := by
    intro j k hjk hsurj
    have hle : chain k ≤ chain j := by
      intro x hx
      rcases hφ_range k x hx with ⟨v, rfl⟩
      rcases hsurj v with ⟨u, hu⟩
      rw [← hu, hcompat j k hjk.le u]
      exact hφ_mem j u
    exact (hstrict hjk).not_ge hle
  -- Lemma 6.1: for fixed `j`, `k ↦ θ j k` takes finitely many values
  have hfin_trans : ∀ j : ℕ,
      (Set.range (fun k : {k : ℕ // j ≤ k} => θ j k.1 k.2)).Finite := by
    intro j
    let B := max (FL.complexity (φ j x0)) (max (FL.complexity (φ j y0)) (FL.complexity (φ j z0)))
    let E := {w : FL3 | FL.complexity w ≤ B}
    have hEfin : E.Finite := FL.finite_complexity_le B
    let key : LatticeHom FL3 FL3 → FL3 × FL3 × FL3 := fun f => (f x0, f y0, f z0)
    have hkey_inj : Function.Injective key := fun f g h => by
      refine FL.hom_ext (fun v => ?_)
      fin_cases v
      · exact congrArg Prod.fst h
      · exact congrArg (fun p => p.2.1) h
      · exact congrArg (fun p => p.2.2) h
    let FE := hEfin.toFinset
    have hsub : Set.range (fun k : {k : ℕ // j ≤ k} => key (θ j k.1 k.2)) ⊆
        ((FE ×ˢ (FE ×ˢ FE) : Finset (FL3 × FL3 × FL3)) : Set (FL3 × FL3 × FL3)) := by
      rintro _ ⟨⟨k, hjk⟩, rfl⟩
      have h0 : FL.complexity (θ j k hjk x0) ≤ FL.complexity (φ j x0) := by
        rw [← hcompat j k hjk x0]; exact FL.complexity_le_map (hφ_inj k) _
      have h1 : FL.complexity (θ j k hjk y0) ≤ FL.complexity (φ j y0) := by
        rw [← hcompat j k hjk y0]; exact FL.complexity_le_map (hφ_inj k) _
      have h2 : FL.complexity (θ j k hjk z0) ≤ FL.complexity (φ j z0) := by
        rw [← hcompat j k hjk z0]; exact FL.complexity_le_map (hφ_inj k) _
      simp only [Finset.mem_coe, Finset.mem_product, Set.Finite.mem_toFinset, FE, E, Set.mem_ofPred_eq, key]
      exact ⟨le_trans h0 (le_max_left _ _),
             le_trans h1 ((le_max_left _ _).trans (le_max_right _ _)),
             le_trans h2 ((le_max_right _ _).trans (le_max_right _ _))⟩
    have hprod : ((FE ×ˢ (FE ×ˢ FE) : Finset (FL3 × FL3 × FL3)) : Set (FL3 × FL3 × FL3)).Finite :=
      Finset.finite_toSet _
    have himg : (key '' Set.range (fun k : {k : ℕ // j ≤ k} => θ j k.1 k.2)).Finite := by
      rw [← Set.range_comp]
      exact hprod.subset hsub
    exact Set.Finite.of_finite_image himg hkey_inj.injOn
  -- Two-step infinite pigeonhole to get `0 < j < k < l` with `θ 0 j = θ 0 l` and `θ j k = θ j l`
  let F0 := hfin_trans 0
  let map0 : ℕ → {f // f ∈ Set.range (fun k : {k : ℕ // 0 ≤ k} => θ 0 k.1 k.2)} :=
    fun k => ⟨θ 0 k (Nat.zero_le k), ⟨⟨k, Nat.zero_le k⟩, rfl⟩⟩
  have : Finite {f // f ∈ Set.range (fun k : {k : ℕ // 0 ≤ k} => θ 0 k.1 k.2)} := F0.to_subtype
  obtain ⟨f0, hf0_inf⟩ := Finite.exists_infinite_fiber map0
  let S0 : Set ℕ := {k : ℕ | θ 0 k (Nat.zero_le k) = f0.1}
  have hS0_inf : S0.Infinite := by
    refine (Set.infinite_coe_iff.mp hf0_inf).mono (fun k hk => ?_)
    exact congrArg Subtype.val hk
  have hS0_pos : (S0 \ {0}).Infinite := hS0_inf.sdiff (Set.finite_singleton 0)
  obtain ⟨j, hjS0, hj0⟩ := hS0_pos.nonempty
  have hj_pos : 0 < j := Nat.pos_of_ne_zero (by simpa using hj0)
  let S1 : Set ℕ := S0 \ (Finset.range (j + 1) : Set ℕ)
  have hS1_inf : S1.Infinite := hS0_inf.sdiff (Finset.finite_toSet _)
  let F1 := hfin_trans j
  have : Finite {f // f ∈ Set.range (fun k : {k : ℕ // j ≤ k} => θ j k.1 k.2)} := F1.to_subtype
  let map1 : {k : ℕ // k ∈ S1} → {f // f ∈ Set.range (fun k : {k : ℕ // j ≤ k} => θ j k.1 k.2)} :=
    fun k =>
      have hjk : j ≤ k.1 := by
        have hnot : ¬ k.1 < j + 1 := by simpa using k.2.2
        omega
      ⟨θ j k.1 hjk, ⟨⟨k.1, hjk⟩, rfl⟩⟩
  have : Infinite {k : ℕ // k ∈ S1} := hS1_inf.to_subtype
  obtain ⟨a, b, hab, heq1⟩ := Finite.exists_ne_map_eq_of_infinite map1
  have hab_val : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
  have hja_lt : j < a.1 := by
    have hnot : ¬ a.1 < j + 1 := by simpa using a.2.2
    omega
  have hjb_lt : j < b.1 := by
    have hnot : ¬ b.1 < j + 1 := by simpa using b.2.2
    omega
  have hkl_exists : ∃ (k l : ℕ) (hjk : j < k) (hkl : k < l),
      θ 0 j (Nat.zero_le j) = θ 0 l (Nat.zero_le l) ∧
      θ j k hjk.le = θ j l (hjk.trans hkl).le := by
    rcases lt_or_gt_of_ne hab_val with hlt | hgt
    · refine ⟨a.1, b.1, hja_lt, hlt, hjS0.trans b.2.1.symm, congrArg Subtype.val heq1⟩
    · refine ⟨b.1, a.1, hjb_lt, hgt, hjS0.trans a.2.1.symm, (congrArg Subtype.val heq1).symm⟩
  rcases hkl_exists with ⟨k, l, hjk, hkl, h0jl, hjkl⟩
  have hjl : j < l := hjk.trans hkl
  have h0l : 0 < l := hj_pos.trans hjl
  let Θ₀ := θ 0 l h0l.le
  let Θ₁ := θ j l hjl.le
  let Θ₂ := θ k l hkl.le
  have h10 : ∀ w, Θ₁ (Θ₀ w) = Θ₀ w := fun w => by
    change θ j l hjl.le (θ 0 l h0l.le w) = θ 0 l h0l.le w
    rw [← h0jl, hcocycle 0 j l hj_pos.le hjl.le, h0jl]
  have h21 : ∀ w, Θ₂ (Θ₁ w) = Θ₁ w := fun w => by
    change θ k l hkl.le (θ j l hjl.le w) = θ j l hjl.le w
    rw [← hjkl, hcocycle j k l hjk.le hkl.le, hjkl]
  exact no_coherent3 (hθ_inj 0 l h0l.le) (hθ_inj j l hjl.le) (hθ_inj k l hkl.le)
    (hθ_proper j l hjl) (hθ_proper k l hkl) h10 h21

end Free3
/-- Main theorem matching `OMA.S_arxiv_2611_18541.main`. -/
lemma main_proof :
    ∀ (X L F : Type u) [Lattice L] [Lattice F] (gen : X → L) (three : Fin 3 → F),
      OMA.S_arxiv_2611_18541.IsFreeOn gen → OMA.S_arxiv_2611_18541.IsFreeOn three →
        ¬ ∃ chain : ℕ → Sublattice L,
          StrictMono chain ∧ ∀ k, Nonempty (↥(chain k) ≃o F) := by
  intro X L F _ _ gen three hfreeX hfree3 ⟨chain, hstrict, hiso⟩
  open Free3 in
  -- Transfer `L` to `FL X` and `F` to `FL (Fin 3)` via `OrderIso`
  let toL := (isoFL gen hfreeX).1
  let ofL := (isoFL gen hfreeX).2
  let eL : L ≃o FL X :=
    { toFun := toL
      invFun := ofL
      left_inv := isoFL_left_inv gen hfreeX
      right_inv := isoFL_right_inv gen hfreeX
      map_rel_iff' := by
        intro a b
        constructor
        · intro h
          have h1 : ofL (toL a) ≤ ofL (toL b) := OrderHomClass.mono ofL h
          rwa [isoFL_left_inv gen hfreeX a, isoFL_left_inv gen hfreeX b] at h1
        · exact fun h => OrderHomClass.mono toL h }
  let toF0 : LatticeHom F (FL (ULift.{u, 0} (Fin 3))) := (isoFL3 three hfree3).1
  let ofF0 : LatticeHom (FL (ULift.{u, 0} (Fin 3))) F := (isoFL3 three hfree3).2
  let down3 : LatticeHom (FL (ULift.{u, 0} (Fin 3))) (FL (Fin 3)) := FL.lift (fun u => FL.gen u.down)
  let up3 : LatticeHom (FL (Fin 3)) (FL (ULift.{u, 0} (Fin 3))) := FL.lift (fun i => FL.gen (ULift.up i))
  have hdown_up : ∀ w, down3 (up3 w) = w := by
    intro w
    have h : down3.comp up3 = LatticeHom.id (FL (Fin 3)) := FL.hom_ext (fun _ => rfl)
    exact congrFun (congrArg DFunLike.coe h) w
  have hup_down : ∀ w, up3 (down3 w) = w := by
    intro w
    have h : up3.comp down3 = LatticeHom.id (FL (ULift.{u, 0} (Fin 3))) := FL.hom_ext (fun _ => rfl)
    exact congrFun (congrArg DFunLike.coe h) w
  let eF : F ≃o FL (Fin 3) :=
    { toFun := fun a => down3 (toF0 a)
      invFun := fun b => ofF0 (up3 b)
      left_inv := fun a => by dsimp only; rw [hup_down, isoFL3_left_inv three hfree3]
      right_inv := fun b => by dsimp only; rw [isoFL3_right_inv three hfree3, hdown_up]
      map_rel_iff' := by
        intro a b
        constructor
        · intro h
          have h1 := OrderHomClass.mono (ofF0.comp up3) h
          change ofF0 (up3 (down3 (toF0 a))) ≤ ofF0 (up3 (down3 (toF0 b))) at h1
          rwa [hup_down, hup_down, isoFL3_left_inv three hfree3, isoFL3_left_inv three hfree3] at h1
        · exact fun h => OrderHomClass.mono (down3.comp toF0) h }
  let chain' : ℕ → Sublattice (FL X) := fun k => (chain k).map toL
  have hstrict' : StrictMono chain' := by
    intro i j hij
    have hle : chain' i ≤ chain' j := by
      rintro y ⟨x, hx, rfl⟩
      exact ⟨x, hstrict.monotone hij.le hx, rfl⟩
    refine lt_of_le_of_ne hle (fun heq => (hstrict hij).not_ge ?_)
    intro x hx
    have hmem : toL x ∈ chain' i := heq ▸ ⟨x, hx, rfl⟩
    rcases hmem with ⟨x', hx', hxx'⟩
    have : x' = x := eL.injective hxx'
    exact this ▸ hx'
  have hiso' : ∀ k, Nonempty (↥(chain' k) ≃o FL (Fin 3)) := by
    intro k
    rcases hiso k with ⟨ek⟩
    have hof : ∀ y : ↥(chain' k), ofL y.1 ∈ chain k := fun y => by
      rcases y.2 with ⟨x, hx, hxy⟩
      rw [← hxy, isoFL_left_inv gen hfreeX]; exact hx
    let eSub : ↥(chain' k) ≃o ↥(chain k) :=
      { toFun := fun y => ⟨ofL y.1, hof y⟩
        invFun := fun x => ⟨toL x.1, ⟨x.1, x.2, rfl⟩⟩
        left_inv := fun y => Subtype.ext (isoFL_right_inv gen hfreeX y.1)
        right_inv := fun x => Subtype.ext (isoFL_left_inv gen hfreeX x.1)
        map_rel_iff' := fun {a b} => by
          change ofL a.1 ≤ ofL b.1 ↔ a.1 ≤ b.1
          exact ⟨fun h => by
            have := OrderHomClass.mono toL h
            rwa [isoFL_right_inv gen hfreeX, isoFL_right_inv gen hfreeX] at this,
            fun h => OrderHomClass.mono ofL h⟩ }
    exact ⟨eSub.trans (ek.trans eF)⟩
  exact Free3.no_chain_in_FL chain' hstrict' hiso'

end OMA.DeansProblem

/-- Main theorem proving `OMA.S_arxiv_2611_18541.main`. -/
theorem OMA.solution : type_of% @OMA.S_arxiv_2611_18541.main :=
  OMA.DeansProblem.main_proof
