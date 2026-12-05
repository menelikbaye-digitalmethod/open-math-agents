import OMAStatements.S_oeis_a393669
import Mathlib

/-!
# Disproof of `oeis-a393669`

We prove `¬ Tendsto (fun n => Real.log (count (n + 1)) / count n) atTop (nhds 1)`.

For every `n` with `Finite (Quotient (termSetoid n))`, let `F n := Quotient (termSetoid n)` be the
free implicative semilattice on `n` generators and let
`G n := {u : F n | ∀ k : Fin n, ¬ (u ≤ ⟦Term.generator k⟧)}`.
1. Each principal downset `↓⟦Term.generator k⟧` embeds into `F (n - 1)` by substituting `⊤` for
   generator `k`, so `Nat.card (G n) ≥ count n - n * count (n - 1)`.
2. For each pair `(i, u) : Fin (n + 1) × G n`, we construct a Heyting algebra `WithTopH (LowerSet (F n))`
   with unique coatom `coatom`, a valuation `v_{i, u}`, and a term `φ_{i, u} : Term (n + 1)` such
   that `evaluate (v i u) (φ i u) = coatom ≠ top` while `evaluate (v j w) (φ i u) = top` for every
   `(j, w) ≠ (i, u)`. Taking meets over subsets `S ⊆ Fin (n + 1) × G n` yields an injection
   `Finset (Fin (n + 1) × G n) → F (n + 1)`, hence `2 ^ ((n + 1) * Nat.card (G n)) ≤ count (n + 1)`.
3. If `Real.log (count (n + 1)) / count n → 1`, then for sufficiently large `n` we have
   `count (n - 1) ≥ n - 1 ≥ 100`, `count n ≥ exp (count (n - 1) / 2) ≥ 2 * n * count (n - 1)`,
   so `Nat.card (G n) ≥ count n / 2` and `count (n + 1) ≥ 2 ^ (50 * count n)`, contradicting
   `Real.log (count (n + 1)) / count n < 3 / 2`.
-/

namespace OMA.D_oeis_a393669

open Filter OMA.S_oeis_a393669
open scoped Heyting Classical

/-! ### Section 1: Adjoining a new top element to a Heyting algebra -/

inductive WithTopH (H : Type) : Type where
  | coe : H → WithTopH H
  | top : WithTopH H

namespace WithTopH

variable {H : Type} [HeytingAlgebra H]

private def leRel : WithTopH H → WithTopH H → Prop
  | _, top => True
  | top, coe _ => False
  | coe a, coe b => a ≤ b

private def supOp : WithTopH H → WithTopH H → WithTopH H
  | top, _ => top
  | _, top => top
  | coe a, coe b => coe (a ⊔ b)

private def infOp : WithTopH H → WithTopH H → WithTopH H
  | top, y => y
  | x, top => x
  | coe a, coe b => coe (a ⊓ b)

private noncomputable def himpOp : WithTopH H → WithTopH H → WithTopH H
  | top, top => top
  | top, coe b => coe b
  | coe _, top => top
  | coe a, coe b => if a ≤ b then top else coe (a ⇨ b)

noncomputable instance : HeytingAlgebra (WithTopH H) where
  le := leRel
  le_refl x := by cases x with | coe a => exact le_refl a | top => trivial
  le_trans x y z hxy hyz := by
    cases x <;> cases y <;> cases z <;> simp only [leRel] at hxy hyz ⊢
    exact le_trans hxy hyz
  le_antisymm x y hxy hyx := by
    cases x <;> cases y <;> simp only [leRel] at hxy hyx
    · exact congrArg coe (le_antisymm hxy hyx)
    · rfl
  sup := supOp
  le_sup_left x y := by cases x <;> cases y <;> simp [leRel, supOp]
  le_sup_right x y := by cases x <;> cases y <;> simp [leRel, supOp]
  sup_le x y z hxz hyz := by
    cases x <;> cases y <;> cases z <;> simp only [leRel, supOp] at hxz hyz ⊢
    exact sup_le hxz hyz
  inf := infOp
  inf_le_left x y := by cases x <;> cases y <;> simp [leRel, infOp]
  inf_le_right x y := by cases x <;> cases y <;> simp [leRel, infOp]
  le_inf x y z hxy hxz := by
    cases x <;> cases y <;> cases z <;> simp only [leRel, infOp] at hxy hxz ⊢
    · exact le_inf hxy hxz
    · exact hxy
    · exact hxz
  top := top
  le_top x := by cases x <;> trivial
  bot := coe ⊥
  bot_le x := by cases x <;> simp [leRel]
  himp := himpOp
  le_himp_iff z x y := by
    change leRel z (himpOp x y) ↔ leRel (infOp z x) y
    cases x with
    | top =>
      cases y with
      | top => cases z <;> simp [leRel, infOp, himpOp]
      | coe b => cases z <;> simp [leRel, infOp, himpOp]
    | coe a =>
      cases y with
      | top => cases z <;> simp [leRel, infOp, himpOp]
      | coe b =>
        change leRel z (if a ≤ b then top else coe (a ⇨ b)) ↔ leRel (infOp z (coe a)) (coe b)
        split_ifs with hab
        · constructor
          · intro _
            cases z with
            | top => exact hab
            | coe c => exact inf_le_right.trans hab
          · intro _; cases z <;> trivial
        · cases z with
          | top =>
            simp only [leRel, infOp]
            exact ⟨False.elim, hab⟩
          | coe c =>
            simp only [leRel, infOp]
            exact le_himp_iff
  compl x := himpOp x (coe ⊥)
  himp_bot _ := rfl

def coatom : WithTopH H := coe ⊤

lemma coatom_ne_top : (coatom : WithTopH H) ≠ ⊤ := by
  intro h; cases h

lemma coe_le_coatom (a : H) : coe a ≤ (coatom : WithTopH H) := le_top

noncomputable def liftVal (a : H) : WithTopH H := if a = ⊤ then ⊤ else coe a

lemma liftVal_top : liftVal (⊤ : H) = ⊤ := by simp [liftVal]

lemma liftVal_inf (a b : H) : liftVal (a ⊓ b) = liftVal a ⊓ liftVal b := by
  unfold liftVal
  by_cases ha : a = ⊤ <;> by_cases hb : b = ⊤
  · subst ha; subst hb; simp
  · subst ha; simp [hb]
  · subst hb; simp [ha]
  · have hab : a ⊓ b ≠ ⊤ := fun h => ha (top_unique (h ▸ inf_le_left))
    simp [ha, hb, hab]; rfl

lemma liftVal_himp (a b : H) : liftVal (a ⇨ b) = liftVal a ⇨ liftVal b := by
  unfold liftVal
  by_cases ha : a = ⊤ <;> by_cases hb : b = ⊤
  · subst ha; subst hb; simp
  · subst ha; simp [hb]
  · subst hb; simp [ha]
  · by_cases hab : a ≤ b
    · have htop : a ⇨ b = ⊤ := himp_eq_top_iff.mpr hab
      simp only [ha, hb, htop, ↓reduceIte]
      change top = himpOp (coe a) (coe b)
      simp [himpOp, hab]
    · have hntop : a ⇨ b ≠ ⊤ := fun h => hab (himp_eq_top_iff.mp h)
      simp only [ha, hb, hntop, ↓reduceIte]
      change coe (a ⇨ b) = himpOp (coe a) (coe b)
      simp [himpOp, hab]

lemma liftVal_eq_top_iff (a : H) : liftVal a = ⊤ ↔ a = ⊤ := by
  unfold liftVal
  split_ifs with h
  · simp [h]
  · constructor
    · intro hc; exact nomatch hc
    · intro ha; exact absurd ha h

lemma coatom_himp_coe {a : H} (ha : a ≠ ⊤) : (coatom : WithTopH H) ⇨ coe a = coe a := by
  have hle : ¬ ((⊤ : H) ≤ a) := fun h => ha (top_unique h)
  change (if (⊤ : H) ≤ a then top else coe ((⊤ : H) ⇨ a)) = coe a
  simp [hle]

lemma coe_himp_coatom (a : H) : coe a ⇨ (coatom : WithTopH H) = ⊤ :=
  himp_eq_top_iff.mpr (coe_le_coatom a)

lemma top_himp_coatom : (⊤ : WithTopH H) ⇨ (coatom : WithTopH H) = coatom := rfl

end WithTopH

/-! ### Section 2: Principal downset Heyting algebra inside a Heyting algebra -/

structure DownH {H : Type} [HeytingAlgebra H] (c : H) : Type where
  val : H
  le_c : val ≤ c

namespace DownH

variable {H : Type} [HeytingAlgebra H] {c : H}

lemma ext {x y : DownH c} (h : x.val = y.val) : x = y := by
  cases x; cases y; simp at h; subst h; rfl

instance : PartialOrder (DownH c) where
  le x y := x.val ≤ y.val
  le_refl x := le_refl x.val
  le_trans _ _ _ := le_trans
  le_antisymm _ _ h1 h2 := ext (le_antisymm h1 h2)

instance : HeytingAlgebra (DownH c) where
  sup x y := ⟨x.val ⊔ y.val, sup_le x.le_c y.le_c⟩
  le_sup_left _ _ := le_sup_left
  le_sup_right _ _ := le_sup_right
  sup_le _ _ _ := sup_le
  inf x y := ⟨x.val ⊓ y.val, inf_le_left.trans x.le_c⟩
  inf_le_left _ _ := inf_le_left
  inf_le_right _ _ := inf_le_right
  le_inf _ _ _ := le_inf
  top := ⟨c, le_rfl⟩
  le_top x := x.le_c
  bot := ⟨⊥, bot_le⟩
  bot_le _ := bot_le
  himp x y := ⟨(x.val ⇨ y.val) ⊓ c, inf_le_right⟩
  le_himp_iff z x y := by
    change z.val ≤ (x.val ⇨ y.val) ⊓ c ↔ z.val ⊓ x.val ≤ y.val
    rw [le_inf_iff, le_himp_iff]
    exact ⟨fun h => h.1, fun h => ⟨h, z.le_c⟩⟩
  compl x := ⟨(x.val ⇨ ⊥) ⊓ c, inf_le_right⟩
  himp_bot _ := rfl

def proj (c : H) (y : H) : DownH c := ⟨y ⊓ c, inf_le_right⟩

lemma proj_top (c : H) : proj c ⊤ = ⊤ := ext (by simp [proj, Top.top])

lemma proj_inf (c a b : H) : proj c (a ⊓ b) = proj c a ⊓ proj c b := by
  apply ext
  change (a ⊓ b) ⊓ c = (a ⊓ c) ⊓ (b ⊓ c)
  rw [inf_inf_distrib_right]

lemma proj_himp (c a b : H) : proj c (a ⇨ b) = proj c a ⇨ proj c b := by
  apply ext
  change (a ⇨ b) ⊓ c = ((a ⊓ c) ⇨ (b ⊓ c)) ⊓ c
  apply le_antisymm
  · rw [le_inf_iff, le_himp_iff]
    refine ⟨?_, inf_le_right⟩
    rw [le_inf_iff]
    refine ⟨?_, inf_le_right.trans inf_le_right⟩
    calc ((a ⇨ b) ⊓ c) ⊓ (a ⊓ c) ≤ (a ⇨ b) ⊓ a := inf_le_inf inf_le_left inf_le_left
      _ ≤ b := himp_inf_le
  · rw [le_inf_iff, le_himp_iff]
    refine ⟨?_, inf_le_right⟩
    have h1 : (((a ⊓ c) ⇨ (b ⊓ c)) ⊓ c) ⊓ a = (((a ⊓ c) ⇨ (b ⊓ c)) ⊓ c) ⊓ (a ⊓ c) := by
      apply le_antisymm
      · exact le_inf inf_le_left (le_inf inf_le_right (inf_le_left.trans inf_le_right))
      · exact inf_le_inf le_rfl inf_le_left
    rw [h1]
    calc (((a ⊓ c) ⇨ (b ⊓ c)) ⊓ c) ⊓ (a ⊓ c)
        ≤ ((a ⊓ c) ⇨ (b ⊓ c)) ⊓ (a ⊓ c) := inf_le_inf inf_le_left le_rfl
      _ ≤ b ⊓ c := himp_inf_le
      _ ≤ b := inf_le_left

end DownH

/-! ### Section 3: Implicative semilattice structure on `F n := Quotient (termSetoid n)` -/

abbrev F (n : ℕ) : Type := Quotient (termSetoid n)

namespace F

def mk {n : ℕ} (t : Term n) : F n := Quotient.mk (termSetoid n) t

lemma mk_eq_iff {n : ℕ} {s t : Term n} :
    mk s = mk t ↔ ∀ (H : Type) [HeytingAlgebra H] (v : Fin n → H), evaluate v s = evaluate v t :=
  Quotient.eq

def eval {n : ℕ} {H : Type} [HeytingAlgebra H] (v : Fin n → H) : F n → H :=
  Quotient.lift (evaluate v) (fun _ _ h => h H v)

@[simp] lemma eval_mk {n : ℕ} {H : Type} [HeytingAlgebra H] (v : Fin n → H) (t : Term n) :
    eval v (mk t) = evaluate v t := rfl

lemma ext {n : ℕ} {x y : F n}
    (h : ∀ (H : Type) [HeytingAlgebra H] (v : Fin n → H), eval v x = eval v y) : x = y := by
  induction x using Quotient.ind with | _ s =>
  induction y using Quotient.ind with | _ t =>
  exact Quotient.sound h

private def infF {n : ℕ} : F n → F n → F n :=
  Quotient.lift₂ (fun s t => mk (.meet s t)) fun _ _ _ _ hs ht =>
    Quotient.sound fun H _ v => by simp [evaluate, hs H v, ht H v]

instance {n : ℕ} : HImp (F n) :=
  ⟨Quotient.lift₂ (fun s t => mk (.implies s t)) fun _ _ _ _ hs ht =>
    Quotient.sound fun H _ v => by simp [evaluate, hs H v, ht H v]⟩

private def leF {n : ℕ} (x y : F n) : Prop :=
  ∀ (H : Type) [HeytingAlgebra H] (v : Fin n → H), eval v x ≤ eval v y

instance {n : ℕ} : SemilatticeInf (F n) where
  le := leF
  le_refl x _ _ _ := le_refl _
  le_trans _ _ _ h1 h2 H _ v := le_trans (h1 H v) (h2 H v)
  le_antisymm _ _ h1 h2 := ext fun H _ v => le_antisymm (h1 H v) (h2 H v)
  inf := infF
  inf_le_left x y H _ v := by
    induction x using Quotient.ind; induction y using Quotient.ind
    exact inf_le_left
  inf_le_right x y H _ v := by
    induction x using Quotient.ind; induction y using Quotient.ind
    exact inf_le_right
  le_inf x y z h1 h2 H _ v := by
    induction x using Quotient.ind; induction y using Quotient.ind; induction z using Quotient.ind
    exact le_inf (h1 H v) (h2 H v)

instance {n : ℕ} : OrderTop (F n) where
  top := mk .top
  le_top x H _ v := by exact le_top

@[simp] lemma eval_top {n : ℕ} {H : Type} [HeytingAlgebra H] (v : Fin n → H) :
    eval v (⊤ : F n) = ⊤ := rfl

@[simp] lemma eval_inf {n : ℕ} {H : Type} [HeytingAlgebra H] (v : Fin n → H) (x y : F n) :
    eval v (x ⊓ y) = eval v x ⊓ eval v y := by
  induction x using Quotient.ind; induction y using Quotient.ind; rfl

@[simp] lemma eval_himp {n : ℕ} {H : Type} [HeytingAlgebra H] (v : Fin n → H) (x y : F n) :
    eval v (x ⇨ y) = eval v x ⇨ eval v y := by
  induction x using Quotient.ind; induction y using Quotient.ind; rfl

lemma le_himp_iff_F {n : ℕ} {z x y : F n} : z ≤ x ⇨ y ↔ z ⊓ x ≤ y := by
  constructor <;> intro h H _ v
  · rw [eval_inf]; exact le_himp_iff.mp (by simpa [eval_himp] using h H v)
  · rw [eval_himp]; exact le_himp_iff.mpr (by simpa [eval_inf] using h H v)

lemma himp_eq_top_iff_F {n : ℕ} {x y : F n} : x ⇨ y = ⊤ ↔ x ≤ y := by
  constructor
  · intro h H _ v
    have hv := congrArg (eval v) h
    rw [eval_himp, eval_top] at hv
    exact himp_eq_top_iff.mp hv
  · intro h
    apply ext
    intro H _ v
    rw [eval_himp, eval_top]
    exact himp_eq_top_iff.mpr (h H v)

lemma himp_himp_F {n : ℕ} (u a b : F n) : (u ⇨ a) ⇨ (u ⇨ b) = u ⇨ (a ⇨ b) := by
  apply ext
  intro H _ v
  simp only [eval_himp]
  apply le_antisymm
  · rw [le_himp_iff, le_himp_iff]
    calc ((eval v u ⇨ eval v a) ⇨ (eval v u ⇨ eval v b)) ⊓ eval v u ⊓ eval v a
        ≤ ((eval v u ⇨ eval v a) ⇨ (eval v u ⇨ eval v b)) ⊓ (eval v u ⇨ eval v a) ⊓ eval v u := by
          refine le_inf (le_inf (inf_le_left.trans inf_le_left) ?_) (inf_le_left.trans inf_le_right)
          exact le_himp_iff.mpr (inf_le_left.trans inf_le_right)
      _ ≤ (eval v u ⇨ eval v b) ⊓ eval v u := inf_le_inf himp_inf_le le_rfl
      _ ≤ eval v b := himp_inf_le
  · rw [le_himp_iff, le_himp_iff]
    calc (eval v u ⇨ (eval v a ⇨ eval v b)) ⊓ (eval v u ⇨ eval v a) ⊓ eval v u
        ≤ ((eval v u ⇨ (eval v a ⇨ eval v b)) ⊓ eval v u) ⊓ ((eval v u ⇨ eval v a) ⊓ eval v u) :=
          le_inf (le_inf (inf_le_left.trans inf_le_left) inf_le_right)
            (le_inf (inf_le_left.trans inf_le_right) inf_le_right)
      _ ≤ (eval v a ⇨ eval v b) ⊓ eval v a := inf_le_inf himp_inf_le himp_inf_le
      _ ≤ eval v b := himp_inf_le

lemma himp_inf_F {n : ℕ} (u a b : F n) : u ⇨ (a ⊓ b) = (u ⇨ a) ⊓ (u ⇨ b) := by
  apply ext
  intro H _ v
  simp only [eval_himp, eval_inf, himp_inf_distrib]

lemma himp_top_F {n : ℕ} (u : F n) : u ⇨ ⊤ = ⊤ :=
  himp_eq_top_iff_F.mpr le_top

/-! ### Section 4: LowerSet embedding of `F n` into a `HeytingAlgebra` in `Type` -/

noncomputable instance {n : ℕ} : HeytingAlgebra (LowerSet (F n)) :=
  { (inferInstance : Lattice (LowerSet (F n))),
    (inferInstance : BoundedOrder (LowerSet (F n))) with
    himp A B := ⟨{x | ∀ y ≤ x, y ∈ A → y ∈ B},
      fun _ _ hle hx z hzy hz => hx z (hzy.trans hle) hz⟩
    le_himp_iff C A B :=
      ⟨fun h x ⟨hxC, hxA⟩ => h hxC x le_rfl hxA,
       fun h x hxC y hyx hyA => h ⟨C.lower hyx hxC, hyA⟩⟩
    compl A := ⟨{x | ∀ y ≤ x, y ∉ A},
      fun _ _ hle hx z hzy hz => hx z (hzy.trans hle) hz⟩
    himp_bot A := by
      ext x
      change (∀ y ≤ x, y ∈ A → False) ↔ (∀ y ≤ x, y ∉ A)
      rfl }

def qMap {n : ℕ} (u a : F n) : LowerSet (F n) := LowerSet.Iic (u ⇨ a)

lemma qMap_top {n : ℕ} (u : F n) : qMap u ⊤ = ⊤ := by
  ext x
  simp [qMap, himp_top_F]

lemma qMap_inf {n : ℕ} (u a b : F n) : qMap u (a ⊓ b) = qMap u a ⊓ qMap u b := by
  ext x
  simp [qMap, himp_inf_F, le_inf_iff]

lemma qMap_himp {n : ℕ} (u a b : F n) : qMap u (a ⇨ b) = qMap u a ⇨ qMap u b := by
  apply le_antisymm
  · rw [le_himp_iff]
    intro x hx
    rcases hx with ⟨h1, h2⟩
    change x ≤ u ⇨ (a ⇨ b) at h1
    change x ≤ u ⇨ a at h2
    change x ≤ u ⇨ b
    rw [← himp_himp_F] at h1
    exact le_himp_iff_F.mp h1 |>.trans' (le_inf le_rfl h2)
  · intro x hx
    have hle : LowerSet.Iic x ≤ qMap u a ⇨ qMap u b := by
      intro y hy
      exact (qMap u a ⇨ qMap u b).lower hy hx
    rw [le_himp_iff] at hle
    have hmem : x ⊓ (u ⇨ a) ∈ LowerSet.Iic x ⊓ qMap u a :=
      ⟨(inf_le_left : x ⊓ (u ⇨ a) ≤ x), (inf_le_right : x ⊓ (u ⇨ a) ≤ u ⇨ a)⟩
    have hxb : x ⊓ (u ⇨ a) ≤ u ⇨ b := hle hmem
    change x ≤ u ⇨ (a ⇨ b)
    rw [← himp_himp_F]
    exact le_himp_iff_F.mpr hxb

lemma qMap_eq_top_iff {n : ℕ} (u a : F n) : qMap u a = ⊤ ↔ u ≤ a := by
  rw [← himp_eq_top_iff_F]
  constructor
  · intro h
    have hmem : (⊤ : F n) ∈ qMap u a := by rw [h]; trivial
    exact top_unique hmem
  · intro h
    ext x
    simp [qMap, h]

end F

/-! ### Section 5: Term lifting and substituting `⊤` for a generator -/

def liftTerm {n : ℕ} (i : Fin (n + 1)) : Term n → Term (n + 1)
  | .generator k => .generator (i.succAbove k)
  | .top => .top
  | .meet s t => .meet (liftTerm i s) (liftTerm i t)
  | .implies s t => .implies (liftTerm i s) (liftTerm i t)

lemma evaluate_liftTerm {n : ℕ} {H : Type} [HeytingAlgebra H] (i : Fin (n + 1))
    (v : Fin (n + 1) → H) (t : Term n) :
    evaluate v (liftTerm i t) = evaluate (fun k => v (i.succAbove k)) t := by
  induction t with
  | generator k => rfl
  | top => rfl
  | meet s t ihs iht => simp [liftTerm, evaluate, ihs, iht]
  | implies s t ihs iht => simp [liftTerm, evaluate, ihs, iht]

def substTop {n : ℕ} (k : Fin (n + 1)) : Term (n + 1) → Term n
  | .generator i => k.succAboveCases .top .generator i
  | .top => .top
  | .meet s t => .meet (substTop k s) (substTop k t)
  | .implies s t => .implies (substTop k s) (substTop k t)

lemma evaluate_substTop {n : ℕ} {H : Type} [HeytingAlgebra H] (k : Fin (n + 1))
    (v : Fin (n + 1) → H) (t : Term (n + 1)) :
    DownH.proj (v k) (evaluate v t) =
      evaluate (fun j => DownH.proj (v k) (v (k.succAbove j))) (substTop k t) := by
  induction t with
  | generator i =>
    refine k.succAboveCases ?_ ?_ i
    · simp [substTop, evaluate, DownH.proj, Top.top]
    · intro j
      simp [substTop, evaluate]
  | top =>
    simp [substTop, evaluate, DownH.proj_top]
  | meet s t ihs iht =>
    simp [substTop, evaluate, DownH.proj_inf, ihs, iht]
  | implies s t ihs iht =>
    simp [substTop, evaluate, DownH.proj_himp, ihs, iht]

/-- The principal downset `↓⟦generator k⟧` in `F (n + 1)` embeds into `F n`. -/
lemma card_down_gen_le {n : ℕ} (k : Fin (n + 1)) [Finite (F n)] :
    Nat.card {u : F (n + 1) // u ≤ F.mk (.generator k)} ≤ count n := by
  let f : {u : F (n + 1) // u ≤ F.mk (.generator k)} → F n :=
    fun u => F.mk (substTop k (Quotient.out u.1))
  have hinj : Function.Injective f := by
    intro u₁ u₂ heq
    apply Subtype.ext
    have hs₁ : F.mk (Quotient.out u₁.1) = u₁.1 := Quotient.out_eq u₁.1
    have hs₂ : F.mk (Quotient.out u₂.1) = u₂.1 := Quotient.out_eq u₂.1
    rw [← hs₁, ← hs₂]
    apply Quotient.sound
    intro H _ v
    have hsub := F.mk_eq_iff.mp heq (DownH (v k)) (fun j => DownH.proj (v k) (v (k.succAbove j)))
    rw [← evaluate_substTop, ← evaluate_substTop] at hsub
    have hval := congrArg DownH.val hsub
    change evaluate v (Quotient.out u₁.1) ⊓ v k = evaluate v (Quotient.out u₂.1) ⊓ v k at hval
    have hle₁ : evaluate v (Quotient.out u₁.1) ≤ v k := by
      have h := u₁.2 H v
      rwa [← hs₁] at h
    have hle₂ : evaluate v (Quotient.out u₂.1) ≤ v k := by
      have h := u₂.2 H v
      rwa [← hs₂] at h
    rw [inf_eq_left.mpr hle₁, inf_eq_left.mpr hle₂] at hval
    exact hval
  exact Nat.card_le_card_of_injective f hinj

/-- Every generator is distinct in `F n` (via `Bool` evaluations), so `n ≤ count n` when `F n` is finite. -/
lemma le_count {n : ℕ} [Finite (F n)] : n ≤ count n := by
  let f : Fin n → F n := fun k => F.mk (.generator k)
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have h := F.mk_eq_iff.mp hij Bool (fun k => decide (k = i))
    simp [evaluate] at h
    exact hne h.symm
  have hle := Nat.card_le_card_of_injective f hinj
  simpa [count] using hle

/-! ### Section 6: Exponential lower bound `2 ^ ((n + 1) * |G n|) ≤ count (n + 1)` -/

abbrev G (n : ℕ) : Type := {u : F n // ∀ k : Fin n, ¬ (u ≤ F.mk (.generator k))}

lemma card_G_ge {n : ℕ} [Finite (F (n + 1))] [Finite (F n)] :
    count (n + 1) ≤ Nat.card (G (n + 1)) + (n + 1) * count n := by
  classical
  letI := Fintype.ofFinite (F (n + 1))
  letI := Fintype.ofFinite (F n)
  let bad : Fin (n + 1) → Finset (F (n + 1)) :=
    fun k => Finset.univ.filter (fun u => u ≤ F.mk (.generator k))
  let good : Finset (F (n + 1)) :=
    Finset.univ.filter (fun u => ∀ k : Fin (n + 1), ¬ (u ≤ F.mk (.generator k)))
  have hcov : (Finset.univ : Finset (F (n + 1))) ⊆ good ∪ Finset.univ.biUnion bad := by
    intro u _
    by_cases h : ∀ k : Fin (n + 1), ¬ (u ≤ F.mk (.generator k))
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h⟩)
    · push Not at h
      obtain ⟨k, hk⟩ := h
      exact Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hk⟩⟩)
  have hcard_good : good.card = Nat.card (G (n + 1)) := by
    rw [Nat.card_eq_fintype_card]
    simp [good, G, Fintype.card_subtype]
  have hcard_bad : ∀ k : Fin (n + 1), (bad k).card ≤ count n := by
    intro k
    have h1 : (bad k).card = Nat.card {u : F (n + 1) // u ≤ F.mk (.generator k)} := by
      rw [Nat.card_eq_fintype_card]
      simp [bad, Fintype.card_subtype]
    rw [h1]
    exact card_down_gen_le k
  have hsum : (Finset.univ.biUnion bad).card ≤ (n + 1) * count n := by
    calc (Finset.univ.biUnion bad).card
        ≤ ∑ k : Fin (n + 1), (bad k).card := Finset.card_biUnion_le
      _ ≤ ∑ _k : Fin (n + 1), count n := Finset.sum_le_sum fun k _ => hcard_bad k
      _ = (n + 1) * count n := by simp
  have htot : count (n + 1) = (Finset.univ : Finset (F (n + 1))).card := by
    rw [count, Nat.card_eq_fintype_card, Finset.card_univ]
  have hle := Finset.card_le_card hcov
  have hunion := Finset.card_union_le good (Finset.univ.biUnion bad)
  omega

/-- Big meet of a list of terms. -/
def meetList {m : ℕ} : List (Term m) → Term m
  | [] => .top
  | t :: ts => .meet t (meetList ts)

lemma evaluate_meetList_eq_top {m : ℕ} {H : Type} [HeytingAlgebra H] (v : Fin m → H)
    (ts : List (Term m)) :
    evaluate v (meetList ts) = ⊤ ↔ ∀ t ∈ ts, evaluate v t = ⊤ := by
  induction ts with
  | nil => simp [meetList, evaluate]
  | cons t ts ih =>
    simp [meetList, evaluate, inf_eq_top_iff, ih]

lemma evaluate_meetList_le {m : ℕ} {H : Type} [HeytingAlgebra H] (v : Fin m → H)
    {ts : List (Term m)} {t : Term m} (ht : t ∈ ts) :
    evaluate v (meetList ts) ≤ evaluate v t := by
  induction ts with
  | nil => cases ht
  | cons a as ih =>
    simp only [List.mem_cons] at ht
    rcases ht with rfl | h
    · exact inf_le_left
    · exact inf_le_right.trans (ih h)

/-- Valuation `v_{i, u} : Fin (n + 1) → WithTopH (LowerSet (F n))`. -/
noncomputable def valIU {n : ℕ} (i : Fin (n + 1)) (u : F n) :
    Fin (n + 1) → WithTopH (LowerSet (F n)) :=
  i.succAboveCases WithTopH.coatom (fun k => WithTopH.liftVal (F.qMap u (F.mk (.generator k))))

lemma valIU_self {n : ℕ} (i : Fin (n + 1)) (u : F n) :
    valIU i u i = WithTopH.coatom := by
  simp [valIU]

lemma valIU_succAbove {n : ℕ} (i : Fin (n + 1)) (u : F n) (k : Fin n) :
    valIU i u (i.succAbove k) = WithTopH.liftVal (F.qMap u (F.mk (.generator k))) := by
  simp [valIU]

lemma evaluate_valIU_liftTerm {n : ℕ} (i : Fin (n + 1)) (u : F n) (t : Term n) :
    evaluate (valIU i u) (liftTerm i t) = WithTopH.liftVal (F.qMap u (F.mk t)) := by
  induction t with
  | generator k =>
    simp [liftTerm, evaluate, valIU_succAbove]
  | top =>
    change ⊤ = WithTopH.liftVal (F.qMap u ⊤)
    rw [F.qMap_top, WithTopH.liftVal_top]
  | meet s t ihs iht =>
    simp only [liftTerm, evaluate, ihs, iht]
    rw [← WithTopH.liftVal_inf, ← F.qMap_inf]
    rfl
  | implies s t ihs iht =>
    simp only [liftTerm, evaluate, ihs, iht]
    rw [← WithTopH.liftVal_himp, ← F.qMap_himp]
    rfl

lemma evaluate_valIU_lift_imp_self {n : ℕ} (i : Fin (n + 1)) (u : F n) (t : Term n) :
    evaluate (valIU i u) (.implies (liftTerm i t) (.generator i)) =
      if u ≤ F.mk t then WithTopH.coatom else ⊤ := by
  simp only [evaluate, evaluate_valIU_liftTerm, valIU_self]
  by_cases h : u ≤ F.mk t
  · have hq : F.qMap u (F.mk t) = ⊤ := (F.qMap_eq_top_iff u (F.mk t)).mpr h
    simp [h, hq, WithTopH.liftVal_top, WithTopH.top_himp_coatom]
  · have hq : F.qMap u (F.mk t) ≠ ⊤ := fun hc => h ((F.qMap_eq_top_iff u (F.mk t)).mp hc)
    simp [h, WithTopH.liftVal, hq, WithTopH.coe_himp_coatom]

lemma valIU_ne_self_of_G {n : ℕ} (i j : Fin (n + 1)) (hij : j ≠ i) (u : G n) :
    ∃ a : LowerSet (F n), a ≠ ⊤ ∧ valIU i u.1 j = WithTopH.coe a := by
  obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij
  refine ⟨F.qMap u.1 (F.mk (.generator k)), ?_, ?_⟩
  · intro hc
    exact u.2 k ((F.qMap_eq_top_iff u.1 (F.mk (.generator k))).mp hc)
  · rw [valIU_succAbove, WithTopH.liftVal]
    have hne : F.qMap u.1 (F.mk (.generator k)) ≠ ⊤ := fun hc =>
      u.2 k ((F.qMap_eq_top_iff u.1 (F.mk (.generator k))).mp hc)
    simp [hne]

/-- The separating term `φ_{i, u}` for `(i, u) ∈ Fin (n + 1) × G n`. -/
noncomputable def sepTerm {n : ℕ} [Fintype (F n)] (i : Fin (n + 1)) (u : G n) : Term (n + 1) :=
  let outerList : List (Term (n + 1)) :=
    ((Finset.univ : Finset (Fin (n + 1))).erase i).toList.map fun j =>
      .implies (.implies (.generator i) (.generator j)) (.generator i)
  let innerList : List (Term (n + 1)) :=
    (Finset.univ.filter (fun s : F n => ¬ (u.1 ≤ s))).toList.map fun s =>
      .implies (liftTerm i (Quotient.out s)) (.generator i)
  let psi : Term (n + 1) :=
    .implies (meetList innerList) (.implies (liftTerm i (Quotient.out u.1)) (.generator i))
  .implies (meetList outerList) psi

lemma eval_sepTerm_self {n : ℕ} [Fintype (F n)] (i : Fin (n + 1)) (u : G n) :
    evaluate (valIU i u.1) (sepTerm i u) = WithTopH.coatom := by
  unfold sepTerm
  dsimp only
  have houter : evaluate (valIU i u.1)
      (meetList (((Finset.univ : Finset (Fin (n + 1))).erase i).toList.map fun j =>
        .implies (.implies (.generator i) (.generator j)) (.generator i))) = ⊤ := by
    rw [evaluate_meetList_eq_top]
    intro t ht
    rw [List.mem_map] at ht
    obtain ⟨j, hj, rfl⟩ := ht
    have hji : j ≠ i := (Finset.mem_erase.mp (Finset.mem_toList.mp hj)).1
    obtain ⟨a, ha, hval⟩ := valIU_ne_self_of_G i j hji u
    simp only [evaluate, valIU_self, hval]
    rw [WithTopH.coatom_himp_coe ha, WithTopH.coe_himp_coatom]
  have hinner : evaluate (valIU i u.1)
      (meetList ((Finset.univ.filter (fun s : F n => ¬ (u.1 ≤ s))).toList.map fun s =>
        .implies (liftTerm i (Quotient.out s)) (.generator i))) = ⊤ := by
    rw [evaluate_meetList_eq_top]
    intro t ht
    rw [List.mem_map] at ht
    obtain ⟨s, hs, rfl⟩ := ht
    have hns : ¬ (u.1 ≤ s) := (Finset.mem_filter.mp (Finset.mem_toList.mp hs)).2
    rw [evaluate_valIU_lift_imp_self]
    have hns' : ¬ (u.1 ≤ F.mk (Quotient.out s)) := by rwa [F.mk, Quotient.out_eq]
    simp [hns']
  have hrhs : evaluate (valIU i u.1) (.implies (liftTerm i (Quotient.out u.1)) (.generator i)) =
      WithTopH.coatom := by
    rw [evaluate_valIU_lift_imp_self]
    have hle : u.1 ≤ F.mk (Quotient.out u.1) := by rw [F.mk, Quotient.out_eq]
    simp [hle]
  change evaluate (valIU i u.1) _ ⇨ (evaluate (valIU i u.1) _ ⇨ evaluate (valIU i u.1) _) =
    WithTopH.coatom
  rw [houter, hinner, hrhs, WithTopH.top_himp_coatom, WithTopH.top_himp_coatom]

lemma eval_sepTerm_ne {n : ℕ} [Fintype (F n)] (i j : Fin (n + 1)) (u w : G n)
    (hne : (j, w) ≠ (i, u)) :
    evaluate (valIU j w.1) (sepTerm i u) = ⊤ := by
  unfold sepTerm
  dsimp only
  by_cases hij : j = i
  · subst hij
    have hwu : w.1 ≠ u.1 := fun h => hne (Prod.ext rfl (Subtype.ext h))
    have hpsi : evaluate (valIU j w.1)
        (.implies
          (meetList ((Finset.univ.filter (fun s : F n => ¬ (u.1 ≤ s))).toList.map fun s =>
            .implies (liftTerm j (Quotient.out s)) (.generator j)))
          (.implies (liftTerm j (Quotient.out u.1)) (.generator j))) = ⊤ := by
      change evaluate (valIU j w.1) _ ⇨ evaluate (valIU j w.1) _ = ⊤
      rw [himp_eq_top_iff]
      by_cases hle : w.1 ≤ u.1
      · have hnw : ¬ (u.1 ≤ w.1) := fun h => hwu (le_antisymm hle h)
        have hmem : Term.implies (liftTerm j (Quotient.out w.1)) (.generator j) ∈
            (Finset.univ.filter (fun s : F n => ¬ (u.1 ≤ s))).toList.map fun s =>
              .implies (liftTerm j (Quotient.out s)) (.generator j) := by
          rw [List.mem_map]
          exact ⟨w.1, Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnw⟩), rfl⟩
        have h1 := evaluate_meetList_le (valIU j w.1) hmem
        have h2 : evaluate (valIU j w.1) (.implies (liftTerm j (Quotient.out w.1)) (.generator j)) =
            WithTopH.coatom := by
          rw [evaluate_valIU_lift_imp_self]
          have : w.1 ≤ F.mk (Quotient.out w.1) := by rw [F.mk, Quotient.out_eq]
          simp [this]
        have h3 : evaluate (valIU j w.1) (.implies (liftTerm j (Quotient.out u.1)) (.generator j)) =
            WithTopH.coatom := by
          rw [evaluate_valIU_lift_imp_self]
          have : w.1 ≤ F.mk (Quotient.out u.1) := by rwa [F.mk, Quotient.out_eq]
          simp [this]
        rw [h2] at h1
        rw [h3]
        exact h1
      · have h3 : evaluate (valIU j w.1) (.implies (liftTerm j (Quotient.out u.1)) (.generator j)) = ⊤ := by
          rw [evaluate_valIU_lift_imp_self]
          have : ¬ (w.1 ≤ F.mk (Quotient.out u.1)) := by rwa [F.mk, Quotient.out_eq]
          simp [this]
        rw [h3]
        exact le_top
    change evaluate (valIU j w.1) _ ⇨ evaluate (valIU j w.1) _ = ⊤
    rw [hpsi, himp_top]
  · -- j ≠ i
    change evaluate (valIU j w.1) _ ⇨ evaluate (valIU j w.1) _ = ⊤
    rw [himp_eq_top_iff]
    have hmem : Term.implies (.implies (.generator i) (.generator j)) (.generator i) ∈
        ((Finset.univ : Finset (Fin (n + 1))).erase i).toList.map fun k =>
          .implies (.implies (.generator i) (.generator k)) (.generator i) := by
      rw [List.mem_map]
      exact ⟨j, Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ _⟩), rfl⟩
    have h1 := evaluate_meetList_le (valIU j w.1) hmem
    obtain ⟨a, ha, hval⟩ := valIU_ne_self_of_G j i (Ne.symm hij) w
    have h2 : evaluate (valIU j w.1)
        (.implies (.implies (.generator i) (.generator j)) (.generator i)) = WithTopH.coe a := by
      simp only [evaluate, valIU_self, hval, WithTopH.coe_himp_coatom]
      rfl
    rw [h2] at h1
    have h3 : WithTopH.coe a ≤
        evaluate (valIU j w.1)
          (.implies
            (meetList ((Finset.univ.filter (fun s : F n => ¬ (u.1 ≤ s))).toList.map fun s =>
              .implies (liftTerm i (Quotient.out s)) (.generator i)))
            (.implies (liftTerm i (Quotient.out u.1)) (.generator i))) := by
      simp only [evaluate, hval]
      exact le_himp_iff.mpr (inf_le_left.trans (le_himp_iff.mpr inf_le_left))
    exact h1.trans h3

/-- Exponential lower bound: `2 ^ ((n + 1) * Nat.card (G n)) ≤ count (n + 1)`. -/
lemma two_pow_le_count {n : ℕ} [Finite (F n)] [Finite (F (n + 1))] :
    2 ^ ((n + 1) * Nat.card (G n)) ≤ count (n + 1) := by
  classical
  letI := Fintype.ofFinite (F n)
  letI := Fintype.ofFinite (F (n + 1))
  letI : Fintype (G n) := Subtype.fintype _
  let f : Finset (Fin (n + 1) × G n) → F (n + 1) :=
    fun S => F.mk (meetList (S.toList.map fun p => sepTerm p.1 p.2))
  have hinj : Function.Injective f := by
    intro S₁ S₂ heq
    ext ⟨j, w⟩
    have hv := F.mk_eq_iff.mp heq (WithTopH (LowerSet (F n))) (valIU j w.1)
    have hiff : ∀ S : Finset (Fin (n + 1) × G n),
        evaluate (valIU j w.1) (meetList (S.toList.map fun p => sepTerm p.1 p.2)) = ⊤ ↔
          (j, w) ∉ S := by
      intro S
      rw [evaluate_meetList_eq_top]
      constructor
      · intro hall hmem
        have h1 := hall (sepTerm j w)
          (List.mem_map.mpr ⟨(j, w), Finset.mem_toList.mpr hmem, rfl⟩)
        rw [eval_sepTerm_self] at h1
        exact WithTopH.coatom_ne_top h1
      · intro hnmem t ht
        rw [List.mem_map] at ht
        obtain ⟨⟨i, u⟩, hiu, rfl⟩ := ht
        have hne : (j, w) ≠ (i, u) := fun h => hnmem (h ▸ Finset.mem_toList.mp hiu)
        exact eval_sepTerm_ne i j u w hne
    have hnot : (j, w) ∉ S₁ ↔ (j, w) ∉ S₂ := by
      rw [← hiff S₁, ← hiff S₂, hv]
    tauto
  have hle := Nat.card_le_card_of_injective f hinj
  rw [Nat.card_eq_fintype_card, Fintype.card_finset, Fintype.card_prod, Fintype.card_fin,
    ← Nat.card_eq_fintype_card] at hle
  exact hle

/-! ### Section 7: Final asymptotic contradiction -/

lemma real_log_two_ge_half : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h : (2 : ℝ) ≥ Real.exp (1 / 2) := by
    have h1 : Real.exp (1 / 2) < 2 := by
      have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
        rw [← Real.exp_nat_mul]; norm_num
      have he1 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      nlinarith [Real.exp_pos (1 / 2)]
    exact h1.le
  calc (1 / 2 : ℝ) = Real.log (Real.exp (1 / 2)) := (Real.log_exp _).symm
    _ ≤ Real.log 2 := Real.log_le_log (Real.exp_pos _) h

end OMA.D_oeis_a393669

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a393669.main) := by
  intro hlim
  open Filter OMA.S_oeis_a393669 OMA.D_oeis_a393669 in
  have hev : ∀ᶠ n : ℕ in atTop,
      (1 / 2 : ℝ) < Real.log (count (n + 1) : ℝ) / (count n : ℝ) ∧
      Real.log (count (n + 1) : ℝ) / (count n : ℝ) < 3 / 2 := by
    have h1 := hlim.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
    have h2 := hlim.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 3 / 2))
    exact h1.and h2
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  let m : ℕ := max N₀ 100
  let n : ℕ := m + 1
  have hm_ge : N₀ ≤ m := le_max_left _ _
  have hm_100 : 100 ≤ m := le_max_right _ _
  have hn_ge : N₀ ≤ n := by omega
  have h1 := (hN₀ m hm_ge).1
  have h2 := (hN₀ n hn_ge).1
  have h2_upper := (hN₀ n hn_ge).2
  have hcm_ne : count m ≠ 0 := by
    intro hz
    rw [hz] at h1
    norm_num at h1
  have hcn_ne : count n ≠ 0 := by
    intro hz
    rw [hz] at h2
    norm_num at h2
  have hcn1_ne : count (n + 1) ≠ 0 := by
    intro hz
    rw [hz] at h2
    norm_num at h2
  haveI : Finite (F m) := Nat.finite_of_card_ne_zero hcm_ne
  haveI : Finite (F n) := Nat.finite_of_card_ne_zero hcn_ne
  haveI : Finite (F (n + 1)) := Nat.finite_of_card_ne_zero hcn1_ne
  have hm_le_cm : m ≤ count m := le_count
  have hcm_100 : 100 ≤ count m := le_trans hm_100 hm_le_cm
  have hcm_pos : (0 : ℝ) < (count m : ℝ) := by exact_mod_cast (by omega : 0 < count m)
  have hcn_pos : (0 : ℝ) < (count n : ℝ) := by exact_mod_cast (by omega : 0 < count n)
  have hlog_cn : (1 / 2 : ℝ) * (count m : ℝ) < Real.log (count n : ℝ) := by
    have := (lt_div_iff₀ hcm_pos).mp h1
    linarith
  have hexp_lt : Real.exp ((1 / 2 : ℝ) * (count m : ℝ)) < (count n : ℝ) := by
    have := Real.exp_lt_exp.mpr hlog_cn
    rwa [Real.exp_log hcn_pos] at this
  -- Bound exp(y / 2) ≥ (y / 2)^3 / 6 = y^3 / 48 ≥ 2 * (y + 1) * y ≥ 2 * n * count m
  have hy3 : ((count m : ℝ) / 2) ^ 3 / (Nat.factorial 3 : ℝ) ≤
      Real.exp ((1 / 2 : ℝ) * (count m : ℝ)) := by
    have hx : (0 : ℝ) ≤ (count m : ℝ) / 2 := by positivity
    simpa [div_eq_mul_inv, mul_comm] using Real.pow_div_factorial_le_exp ((count m : ℝ) / 2) hx 3
  have hcm_ge100R : (100 : ℝ) ≤ (count m : ℝ) := by exact_mod_cast hcm_100
  have hn_le_cm1 : (n : ℝ) ≤ (count m : ℝ) + 1 := by exact_mod_cast (by omega : n ≤ count m + 1)
  have hdom : 2 * (n : ℝ) * (count m : ℝ) ≤ ((count m : ℝ) / 2) ^ 3 / (Nat.factorial 3 : ℝ) := by
    have hfac : (Nat.factorial 3 : ℝ) = 6 := by norm_num
    rw [hfac]
    have h1' : 2 * (n : ℝ) * (count m : ℝ) ≤ 2 * ((count m : ℝ) + 1) * (count m : ℝ) := by
      nlinarith only [hn_le_cm1, hcm_pos]
    have h2' : 2 * ((count m : ℝ) + 1) * (count m : ℝ) ≤ (count m : ℝ) ^ 3 / 48 := by
      have : 96 * ((count m : ℝ) + 1) ≤ (count m : ℝ) ^ 2 := by nlinarith only [hcm_ge100R]
      nlinarith only [this, hcm_pos]
    have h3' : ((count m : ℝ) / 2) ^ 3 / 6 = (count m : ℝ) ^ 3 / 48 := by ring
    linarith only [h1', h2', h3']
  have h2n_lt : 2 * n * count m < count n := by
    have hR : (2 * n * count m : ℝ) < (count n : ℝ) := by
      push_cast
      linarith only [hdom, hy3, hexp_lt]
    exact_mod_cast hR
  -- Therefore Nat.card (G n) ≥ count n / 2
  have hG_ge : count n ≤ Nat.card (G n) + n * count m := card_G_ge
  have h2G : count n ≤ 2 * Nat.card (G n) := by nlinarith only [h2n_lt, hG_ge]
  have h50 : 50 * count n ≤ (n + 1) * Nat.card (G n) := by
    have hn101 : 100 ≤ n + 1 := by omega
    nlinarith only [h2G, hn101]
  have hpow : 2 ^ (50 * count n) ≤ count (n + 1) :=
    (Nat.pow_le_pow_right (by decide) h50).trans two_pow_le_count
  have hpowR : (2 : ℝ) ^ (50 * count n) ≤ (count (n + 1) : ℝ) := by exact_mod_cast hpow
  have hlog_ge : (25 : ℝ) * (count n : ℝ) ≤ Real.log (count (n + 1) : ℝ) := by
    have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (50 * count n) := by positivity
    have hl := Real.log_le_log hpos2 hpowR
    rw [Real.log_pow] at hl
    push_cast at hl
    have hlog2 := real_log_two_ge_half
    nlinarith only [hl, hlog2, hcn_pos]
  have hdiv_ge : (25 : ℝ) ≤ Real.log (count (n + 1) : ℝ) / (count n : ℝ) :=
    (le_div_iff₀ hcn_pos).mpr hlog_ge
  linarith only [hdiv_ge, h2_upper]
