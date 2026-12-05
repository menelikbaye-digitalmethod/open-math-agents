import OMAStatements.S_oeis_a105974
import Mathlib

/-!
Rotate disjoint blocks of prime size independently. Inclusion–exclusion
counts posets fixed by none of the individual rotations as a finite
difference of the ordinary poset counts. A stabilizer is constrained by
comparisons involving at most two blocks, which gives the needed prime
powers in the orbit sizes. In the sharp binary case, order reversal pairs
the smallest orbits and gives one more factor of two. The finite-difference
bounds imply the claimed periods modulo each prime power.
-/

section

namespace PosetPeriod

abbrev Rot (p : ℕ) (I : Type*) := I → ZMod p

variable {p : ℕ} {I C : Type*} [Fintype I] [DecidableEq I]

def axis (p : ℕ) (i : I) : Rot p I := fun j => if j = i then 1 else 0

def Supported (S : Finset I) (K : AddSubgroup (Rot p I)) : Prop :=
  ∀ g h : Rot p I, (∀ i ∈ S, g i = h i) → (g ∈ K ↔ h ∈ K)

omit [Fintype I] in
omit [Fintype I] in
lemma axis_mem_outside {S : Finset I} {K : AddSubgroup (Rot p I)}
    (hs : Supported S K) {i : I} (hi : i ∉ S) : axis p i ∈ K := by
  apply (hs _ 0 ?_).2 K.zero_mem
  intro j hj
  simp [axis, show j ≠ i by exact fun h => hi (h ▸ hj)]

lemma rotation_card (hp : p.Prime) : Nat.card (Rot p I) = p ^ Fintype.card I := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card]

private lemma relIndex_dvd_rot (hp : p.Prime) (J L : AddSubgroup (Rot p I)) :
    J.relIndex L ∣ p ^ Fintype.card I := by
  rw [← rotation_card (I := I) hp]
  exact (J.relIndex_dvd_card L).trans ⟨L.index, by simpa [Nat.mul_comm] using L.index_mul_card.symm⟩

lemma prime_dvd_relIndex_of_not_le (hp : p.Prime) (J L : AddSubgroup (Rot p I))
    (hn : ¬ L ≤ J) : p ∣ J.relIndex L := by
  obtain ⟨e, _, he⟩ := (Nat.dvd_prime_pow hp).1 (relIndex_dvd_rot hp J L)
  cases e with
  | zero => exact (hn ((AddSubgroup.relIndex_eq_one).1 (by simpa using he))).elim
  | succ e => rw [he, pow_succ]; exact dvd_mul_left _ _

lemma sparse_relIndex (hp : p.Prime) (H : AddSubgroup (Rot p I))
    (supports : C → Finset I) (groups : C → AddSubgroup (Rot p I))
    (hwidth : ∀ c, (supports c).card ≤ 2)
    (hsupport : ∀ c, Supported (supports c) (groups c))
    (hH : ∀ c, H ≤ groups c)
    (hexclude : ∀ i, ∃ c, axis p i ∉ groups c)
    (S : Finset I) (L : AddSubgroup (Rot p I)) (hL : H ≤ L)
    (hfree : ∀ i ∈ S, axis p i ∈ L) : p ^ ((S.card + 1) / 2) ∣ H.relIndex L := by
  classical
  induction hn : S.card using Nat.strong_induction_on generalizing S L with
  | h n ih =>
    by_cases hS : S.Nonempty
    · obtain ⟨i, hi⟩ := hS
      obtain ⟨c, hc⟩ := hexclude i
      have his : i ∈ supports c := by
        by_contra hout
        exact hc (axis_mem_outside (hsupport c) hout)
      let U := S \ supports c
      have hlt : U.card < S.card := by
        apply Finset.card_lt_card
        exact Finset.ssubset_iff_subset_ne.2
          ⟨Finset.sdiff_subset, fun h => (Finset.mem_sdiff.1 (show i ∈ U from h ▸ hi)).2 his⟩
      have hcard : S.card ≤ U.card + (supports c).card := Finset.card_le_card_sdiff_add_card
      let J := groups c ⊓ L
      have hCJ : H ≤ J := le_inf (hH c) hL
      have hJL : J ≤ L := inf_le_right
      have hproper : ¬ L ≤ J := fun h => hc (h (hfree _ hi)).1
      have hpstep := prime_dvd_relIndex_of_not_le hp J L hproper
      have hstep := ih U.card (hn ▸ hlt) U J hCJ (fun a ha => by
        rw [Finset.mem_sdiff] at ha
        exact ⟨axis_mem_outside (hsupport c) ha.2, hfree a ha.1⟩) rfl
      have htotal : p ^ ((U.card + 1) / 2 + 1) ∣ H.relIndex L := by
        rw [← AddSubgroup.relIndex_mul_relIndex H J L hCJ hJL, pow_succ]
        exact mul_dvd_mul hstep hpstep
      exact (pow_dvd_pow p (by have := hwidth c; omega)).trans htotal
    · have hn0 : n = 0 := by simpa [Finset.not_nonempty_iff_eq_empty.1 hS] using hn.symm
      rw [hn0]
      simp

end PosetPeriod

end

section

namespace PosetPeriod

abbrev Vtx (p n j : ℕ) := Fin n ⊕ (Fin j × ZMod p)

abbrev PO (V : Type*) := {r : V → V → Prop // IsPartialOrder V r}

variable {p n j : ℕ}

def move (g : Rot p (Fin j)) : Vtx p n j → Vtx p n j
  | .inl a => .inl a
  | .inr (i, x) => .inr (i, x + g i)

@[simp] lemma move_zero (x : Vtx p n j) : move 0 x = x := by
  cases x with
  | inl x => rfl
  | inr x => rcases x with ⟨i, z⟩; simp [move]

lemma move_add (g h : Rot p (Fin j)) (x : Vtx p n j) :
    move (g + h) x = move g (move h x) := by
  cases x with
  | inl x => rfl
  | inr x => rcases x with ⟨i, z⟩; simp [move]; abel

lemma move_injective (g : Rot p (Fin j)) : Function.Injective (move (n := n) g) := by
  intro x y h
  simpa [← move_add] using congrArg (move (-g)) h

def Fixed (P : PO (Vtx p n j)) (g : Rot p (Fin j)) : Prop :=
  ∀ x y, P.1 (move g x) (move g y) ↔ P.1 x y

abbrev Free (p n j : ℕ) := {P : PO (Vtx p n j) // ∀ i : Fin j, ¬ Fixed P (axis p i)}

instance posetFinite (V : Type*) [Finite V] : Finite (PO V) := inferInstance

def tag : Vtx p n j → Option (Fin j)
  | .inl _ => none
  | .inr (i, _) => some i

@[simp] lemma tag_move (g : Rot p (Fin j)) (x : Vtx p n j) : tag (move g x) = tag x := by
  cases x <;> rfl

def slice (P : PO (Vtx p n j)) (u v : Option (Fin j)) : AddSubgroup (Rot p (Fin j)) where
  carrier := {g | ∀ x y, tag x = u → tag y = v → (P.1 (move g x) (move g y) ↔ P.1 x y)}
  zero_mem' := by
    simp
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    intro x y hx hy
    simp only [move_add]
    exact (ha _ _ (by simpa using hx) (by simpa using hy)).trans (hb x y hx hy)
  neg_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at ha ⊢
    intro x y hx hy
    have hh := (ha (move (-a) x) (move (-a) y) (by simpa using hx) (by simpa using hy)).symm
    simpa [← move_add] using hh

def stabilizing (P : PO (Vtx p n j)) : AddSubgroup (Rot p (Fin j)) :=
  ⨅ c : Option (Fin j) × Option (Fin j), slice P c.1 c.2

lemma mem_stabilizing (P : PO (Vtx p n j)) (g : Rot p (Fin j)) :
    g ∈ stabilizing P ↔ Fixed P g := by
  rw [stabilizing, AddSubgroup.mem_iInf]
  change (∀ c : Option (Fin j) × Option (Fin j),
    ∀ x y, tag x = c.1 → tag y = c.2 → (P.1 (move g x) (move g y) ↔ P.1 x y)) ↔ _
  constructor
  · intro h x y
    exact h (tag x, tag y) x y rfl rfl
  · intro h c x y _ _
    exact h x y

lemma fixed_single_shift (hp : p.Prime) (P : PO (Vtx p n j)) (i : Fin j)
    (h : Fixed P (axis p i)) (a : ZMod p) : Fixed P (fun k => if k = i then a else 0) := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  rw [← mem_stabilizing] at h ⊢
  convert (stabilizing P).nsmul_mem h a.val using 1
  ext k
  by_cases hk : k = i <;> simp [axis, hk, nsmul_eq_mul]

def tagSupport : Option (Fin j) → Finset (Fin j)
  | none => ∅
  | some i => {i}

def support (c : Option (Fin j) × Option (Fin j)) : Finset (Fin j) :=
  tagSupport c.1 ∪ tagSupport c.2

lemma support_card (c : Option (Fin j) × Option (Fin j)) : (support c).card ≤ 2 := by
  have h (u : Option (Fin j)) : (tagSupport u).card ≤ 1 := by cases u <;> simp [tagSupport]
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add (h _) (h _))

private lemma move_of_agrees (g h : Rot p (Fin j)) (x : Vtx p n j)
    (hc : ∀ i ∈ tagSupport (tag x), g i = h i) : move g x = move h x := by
  cases x with
  | inl x => rfl
  | inr x => rcases x with ⟨i,z⟩; simp [move, hc i (by simp [tag, tagSupport])]

lemma slice_supported (P : PO (Vtx p n j)) (c : Option (Fin j) × Option (Fin j)) :
    Supported (support c) (slice P c.1 c.2) := by
  intro g h hgh
  have hmove₁ (x : Vtx p n j) (hx : tag x = c.1) : move g x = move h x :=
    move_of_agrees g h x (fun i hi => hgh i (Finset.mem_union_left _ (hx ▸ hi)))
  have hmove₂ (y : Vtx p n j) (hy : tag y = c.2) : move g y = move h y :=
    move_of_agrees g h y (fun i hi => hgh i (Finset.mem_union_right _ (hy ▸ hi)))
  constructor <;> intro hab x y hx hy
  · simpa only [hmove₁ x hx, hmove₂ y hy] using hab x y hx hy
  · simpa only [← hmove₁ x hx, ← hmove₂ y hy] using hab x y hx hy

end PosetPeriod

end

section

namespace PosetPeriod

variable {V : Type*} {p n j : ℕ}

/-- Reverse every comparison of a partial order. -/
def dual (P : PO V) : PO V :=
  ⟨fun x y => P.val y x,
    { refl := P.property.refl
      trans := fun _ _ _ h₁ h₂ => P.property.trans _ _ _ h₂ h₁
      antisymm := fun _ _ h₁ h₂ => (P.property.antisymm _ _ h₁ h₂).symm }⟩

@[simp] lemma dual_dual (P : PO V) : dual (dual P) = P := rfl

/-- Pull back a poset along the coordinate translations. -/
def relabel (g : Rot p (Fin j)) (P : PO (Vtx p n j)) : PO (Vtx p n j) :=
  ⟨fun x y => P.val (move g x) (move g y),
    { refl := fun x => P.property.refl (move g x)
      trans := fun _ _ _ h₁ h₂ => P.property.trans _ _ _ h₁ h₂
      antisymm := fun _ _ h₁ h₂ => move_injective g (P.property.antisymm _ _ h₁ h₂) }⟩

@[simp] lemma relabel_zero (P : PO (Vtx p n j)) : relabel 0 P = P := by
  apply Subtype.ext
  funext x y
  simp [relabel]

lemma relabel_add (a b : Rot p (Fin j)) (P : PO (Vtx p n j)) :
    relabel (a + b) P = relabel a (relabel b P) := by
  apply Subtype.ext
  funext x y
  simp [relabel, add_comm a b, move_add]

@[simp] lemma relabel_dual (g : Rot p (Fin j)) (P : PO (Vtx p n j)) :
    relabel g (dual P) = dual (relabel g P) := rfl

lemma relabel_eq_iff (g : Rot p (Fin j)) (P : PO (Vtx p n j)) :
    relabel g P = P ↔ Fixed P g := by
  constructor
  · intro h x y
    change (relabel g P).val x y ↔ P.val x y
    rw [h]
  · intro h
    apply Subtype.ext
    funext x y
    exact propext (h x y)

lemma fixed_relabel (a b : Rot p (Fin j)) (P : PO (Vtx p n j)) :
    Fixed (relabel b P) a ↔ Fixed P a := by
  rw [← relabel_eq_iff, ← relabel_eq_iff, ← relabel_add, add_comm a b, relabel_add]
  constructor
  · intro h
    have h := congrArg (relabel (-b)) h
    simpa [← relabel_add] using h
  · intro h
    rw [h]

lemma fixed_dual (a : Rot p (Fin j)) (P : PO (Vtx p n j)) :
    Fixed (dual P) a ↔ Fixed P a :=
  ⟨fun h x y => h y x, fun h x y => h y x⟩

def freeRelabel (g : Rot p (Fin j)) (P : Free p n j) : Free p n j :=
  ⟨relabel g P.val, fun i h => P.property i ((fixed_relabel _ _ _).1 h)⟩

def freeDual (P : Free p n j) : Free p n j :=
  ⟨dual P.val, fun i h => P.property i ((fixed_dual _ _).1 h)⟩

@[simp] lemma freeRelabel_zero (P : Free p n j) : freeRelabel 0 P = P :=
  Subtype.ext (relabel_zero _)

lemma freeRelabel_add (a b : Rot p (Fin j)) (P : Free p n j) :
    freeRelabel (a + b) P = freeRelabel a (freeRelabel b P) :=
  Subtype.ext (relabel_add _ _ _)

@[simp] lemma freeDual_freeDual (P : Free p n j) : freeDual (freeDual P) = P := rfl

@[simp] lemma freeRelabel_freeDual (g : Rot p (Fin j)) (P : Free p n j) :
    freeRelabel g (freeDual P) = freeDual (freeRelabel g P) := rfl

instance rotateFree : AddAction (Rot p (Fin j)) (Free p n j) where
  vadd := freeRelabel
  zero_vadd := freeRelabel_zero
  add_vadd := freeRelabel_add

lemma stabilizer_free (P : Free p n j) :
    AddAction.stabilizer (Rot p (Fin j)) P = stabilizing P.val := by
  ext g
  change g +ᵥ P = P ↔ _
  rw [mem_stabilizing]
  exact ⟨fun h => (relabel_eq_iff _ _).mp (congrArg Subtype.val h),
    fun h => Subtype.ext ((relabel_eq_iff _ _).mpr h)⟩

lemma slices_exclude (P : Free p n j) (i : Fin j) :
    ∃ c : Option (Fin j) × Option (Fin j), axis p i ∉ slice P.val c.1 c.2 := by
  by_contra! h
  apply P.property i
  rwa [← mem_stabilizing, stabilizing, AddSubgroup.mem_iInf]

lemma sparse_stabilizer_index (hp : p.Prime) (P : Free p n j) :
    p ^ ((j + 1) / 2) ∣ (stabilizing P.val).index := by
  have h := sparse_relIndex hp (stabilizing P.val) support (fun c => slice P.val c.1 c.2)
    support_card (slice_supported _) (fun c => iInf_le _ c) (slices_exclude P)
    Finset.univ ⊤ le_top (fun _ _ => AddSubgroup.mem_top _)
  simpa using h

lemma dvd_card_of_dvd_addStabilizerIndex {G X : Type*} [AddGroup G] [AddAction G X]
    [Finite X] (d : ℕ) (h : ∀ x : X, d ∣ (AddAction.stabilizer G x).index) :
    d ∣ Nat.card X := by
  classical
  let _ : Fintype (AddAction.orbitRel.Quotient G X) := Fintype.ofFinite _
  rw [Nat.card_congr (AddAction.selfEquivSigmaOrbits G X), Nat.card_sigma]
  apply Finset.dvd_sum
  intro w _
  simpa [AddAction.index_stabilizer, Nat.card_coe_set_eq] using h w.out

theorem free_card_dvd (hp : p.Prime) : p ^ ((j + 1) / 2) ∣ Nat.card (Free p n j) := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  apply dvd_card_of_dvd_addStabilizerIndex (G := Rot p (Fin j))
  intro P
  rw [stabilizer_free]
  exact sparse_stabilizer_index hp P

end PosetPeriod

end

section

namespace PosetPeriod

variable {n j : ℕ}

private lemma binary_eq_or_flip (x y : ZMod 2) : x = y ∨ x + 1 = y :=
  (by decide : ∀ x y : ZMod 2, x = y ∨ x + 1 = y) x y

private lemma binary_nonzero_is_one (x : ZMod 2) (hx : x ≠ 0) : x = 1 :=
  (by decide : ∀ x : ZMod 2, x ≠ 0 → x = 1) x hx

private lemma binary_one_add_one : (1 : ZMod 2) + 1 = 0 := by decide

private lemma within_antichain (P : PO (Vtx 2 n j)) (g : Rot 2 (Fin j))
    (hfg : Fixed P g) (a : Fin j) (ha : g a = 1) (x y : ZMod 2)
    (hxy : P.val (.inr (a, x)) (.inr (a, y))) : x = y := by
  rcases binary_eq_or_flip x y with h | h
  · exact h
  · have hrev := (hfg (.inr (a, x)) (.inr (a, y))).2 hxy
    have hflip : y + 1 = x := by rw [← h, add_assoc, binary_one_add_one, add_zero]
    simp only [move, ha, h, hflip] at hrev
    have hxy := P.property.antisymm _ _ hxy hrev
    simpa using hxy

private lemma no_reverse_cross (P : PO (Vtx 2 n j)) (g : Rot 2 (Fin j))
    (hfg : Fixed P g) {a b : Fin j} (hab : a ≠ b) (ha : g a = 1) (hb : g b = 1)
    {x y s t : ZMod 2} (hforward : P.val (.inr (a, x)) (.inr (b, y)))
    (hbackward : P.val (.inr (b, s)) (.inr (a, t))) : False := by
  have aligned (z : ZMod 2) (h : P.val (.inr (b, y)) (.inr (a, z))) : False := by
    have ht := within_antichain P g hfg a ha x z (P.property.trans _ _ _ hforward h)
    rw [← ht] at h
    have hbad := P.property.antisymm _ _ hforward h
    exact hab (by simpa [tag] using congrArg (tag (p := 2) (n := n) (j := j)) hbad)
  rcases binary_eq_or_flip s y with h | h
  · exact aligned t (h ▸ hbackward)
  · exact aligned (t + 1) (by
      have hr := (hfg (.inr (b,s)) (.inr (a,t))).2 hbackward
      simpa only [move, ha, hb, h] using hr)

lemma no_dual_of_nonzero_stabilizer (P : Free 2 n j) {w : Rot 2 (Fin j)}
    (hw : Fixed P.val w) (hn : w ≠ 0) (g : Rot 2 (Fin j)) :
    relabel g P.val ≠ dual P.val := by
  have hcoord : ∃ i, w i ≠ 0 := by
    by_contra! h
    exact hn (funext h)
  obtain ⟨i, hi⟩ := hcoord
  have hi1 := binary_nonzero_is_one (w i) hi
  have hcross : ∃ a b : Fin j, a ≠ b ∧ w a = 1 ∧ w b = 1 ∧
      ∃ x y : ZMod 2, P.val.val (.inr (a,x)) (.inr (b,y)) := by
    by_contra! hnone
    apply P.property i
    intro x y
    cases x with
    | inl au =>
      cases y with
      | inl bu => simp [move]
      | inr by' =>
        rcases by' with ⟨b, y⟩
        by_cases hb : b = i
        · subst b
          simpa [move, axis, hi1] using hw (.inl au) (.inr (i,y))
        · simp [move, axis, hb]
    | inr ax =>
      rcases ax with ⟨a, x⟩
      cases y with
      | inl bu =>
        by_cases ha : a = i
        · subst a
          simpa [move, axis, hi1] using hw (.inr (i,x)) (.inl bu)
        · simp [move, axis, ha]
      | inr by' =>
        rcases by' with ⟨b, y⟩
        by_cases ha : a = i
        · subst a
          by_cases hb : b = i
          · subst b
            simpa [move, axis, hi1] using hw (.inr (i,x)) (.inr (i,y))
          · by_cases hwb : w b = 0
            · simpa [move, axis, hi1, hb, hwb] using hw (.inr (i,x)) (.inr (b,y))
            · have hib : i ≠ b := fun h => hb h.symm
              simp [move, hnone i b hib hi1 (binary_nonzero_is_one _ hwb)]
        · by_cases hb : b = i
          · subst b
            by_cases hwa : w a = 0
            · simpa [move, axis, hi1, ha, hwa] using hw (.inr (a,x)) (.inr (i,y))
            · simp [move, hnone a i ha (binary_nonzero_is_one _ hwa) hi1]
          · simp [move, axis, ha, hb]
  obtain ⟨a, b, hab, hwa, hwb, x, y, hx⟩ := hcross
  intro heq
  have hrev : P.val.val (.inr (b,y+g b)) (.inr (a,x+g a)) := by
    change (relabel g P.val).val (.inr (b,y)) (.inr (a,x))
    rw [heq]
    exact hx
  exact no_reverse_cross P.val w hw hab hwa hwb hx hrev

def turnBy {X : Type*} (τ : X → X) (d : ZMod 2) (x : X) : X :=
  if d = 0 then x else τ x

lemma turnBy_add {X : Type*} (τ : X → X) (hinv : Function.Involutive τ)
    (a b : ZMod 2) (x : X) : turnBy τ (a+b) x = turnBy τ a (turnBy τ b x) := by
  by_cases ha : a = 0
  · subst a; simp [turnBy]
  by_cases hb : b = 0
  · subst b; simp [turnBy]
  obtain rfl := binary_nonzero_is_one a ha
  obtain rfl := binary_nonzero_is_one b hb
  simp [turnBy, binary_one_add_one, hinv x]

abbrev RotDual (j : ℕ) := Rot 2 (Fin j) × ZMod 2

instance rotateDualFree : AddAction (RotDual j) (Free 2 n j) where
  vadd g P := turnBy freeDual g.2 (freeRelabel g.1 P)
  zero_vadd P := by
    change turnBy freeDual 0 (freeRelabel 0 P) = P
    simp [turnBy]
  add_vadd g h P := by
    change turnBy freeDual (g.2 + h.2) (freeRelabel (g.1 + h.1) P) =
      turnBy freeDual g.2 (freeRelabel g.1 (turnBy freeDual h.2 (freeRelabel h.1 P)))
    rw [turnBy_add freeDual freeDual_freeDual, freeRelabel_add]
    by_cases hh : h.2 = 0 <;> simp [turnBy, hh]

@[simp] private lemma rotDual_vadd (g : Rot 2 (Fin j)) (d : ZMod 2) (P : Free 2 n j) :
    (g, d) +ᵥ P = turnBy freeDual d (freeRelabel g P) := rfl

private def includeRot (j : ℕ) : Rot 2 (Fin j) →+ RotDual j where
  toFun g := (g, 0)
  map_zero' := rfl
  map_add' g h := by simp

private lemma index_includeRot (j : ℕ) : (includeRot j).range.index = 2 := by
  let q : RotDual j →+ ZMod 2 := AddMonoidHom.snd _ _
  have hker : (includeRot j).range = q.ker := by
    ext ⟨g,d⟩
    constructor
    · rintro ⟨h, hh⟩
      change d = 0
      exact (congrArg Prod.snd hh).symm
    · intro hd
      change d = 0 at hd
      exact ⟨g, by simp [includeRot, hd]⟩
  have hsurj : Function.Surjective q := fun d => ⟨(0,d), rfl⟩
  rw [hker, AddSubgroup.index_ker, AddMonoidHom.range_eq_top.2 hsurj]
  simp [ZMod.card]

private lemma comap_rotate_dual (P : Free 2 n j) :
    (AddAction.stabilizer (RotDual j) P).comap (includeRot j) = stabilizing P.val := by
  ext g
  rw [AddSubgroup.mem_comap, AddAction.mem_stabilizer_iff, mem_stabilizing, ← relabel_eq_iff]
  change freeRelabel g P = P ↔ relabel g P.val = P.val
  exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

lemma free_card_dvd_binary (hj : 0 < j) (heven : Even j) :
    2 ^ (j / 2 + 1) ∣ Nat.card (Free 2 n j) := by
  apply dvd_card_of_dvd_addStabilizerIndex (G := RotDual j)
  intro P
  let S := AddAction.stabilizer (RotDual j) P
  let H := stabilizing P.val
  have hrel : S.relIndex (includeRot j).range = H.index := by
    rw [← S.index_comap, comap_rotate_dual]
  have hdiv : H.index ∣ S.index := by
    rw [← hrel]
    exact S.relIndex_dvd_index_of_normal _
  by_cases hH : H = ⊥
  · have hi : H.index = 2 ^ j := by
      rw [hH, AddSubgroup.index_bot, rotation_card (I := Fin j) Nat.prime_two, Fintype.card_fin]
    have hj' : j / 2 + 1 ≤ j := by obtain ⟨a, ha⟩ := heven; omega
    have hpow : 2 ^ (j / 2 + 1) ∣ H.index := by rw [hi]; exact pow_dvd_pow 2 hj'
    exact hpow.trans hdiv
  have hex : ∃ w ∈ H, w ≠ 0 := by
    by_contra! h
    apply hH
    exact le_antisymm (fun w hw => AddSubgroup.mem_bot.2 (h w hw)) bot_le
  obtain ⟨w, hw, hne⟩ := hex
  have hS : S ≤ (includeRot j).range := by
    intro z hz
    rcases z with ⟨g,d⟩
    change turnBy freeDual d (freeRelabel g P) = P at hz
    by_cases hd : d = 0
    · exact ⟨g, by simp [includeRot, hd]⟩
    · exfalso
      have hd := congrArg (fun x : Free 2 n j => (freeDual x).val) hz
      simp [turnBy, ‹d ≠ 0›, freeRelabel] at hd
      exact no_dual_of_nonzero_stabilizer P ((mem_stabilizing _ _).1 hw) hne g hd
  change 2 ^ (j / 2 + 1) ∣ S.index
  rw [← AddSubgroup.relIndex_mul_index hS, hrel, index_includeRot, pow_succ]
  apply mul_dvd_mul _ (dvd_refl 2)
  have hbase := sparse_stabilizer_index Nat.prime_two P
  exact (pow_dvd_pow 2 (show j / 2 ≤ (j + 1) / 2 by omega)).trans hbase

end PosetPeriod

end

section

namespace PosetPeriod

variable {V : Type*}

def eqPoset (V : Type*) : PO V :=
  ⟨Eq, { refl := fun _ => rfl
         trans := fun _ _ _ h₁ h₂ => h₁.trans h₂
         antisymm := fun _ _ h₁ _ => h₁ }⟩

@[simp] lemma dual_eqPoset (V : Type*) : dual (eqPoset V) = eqPoset V := by
  apply Subtype.ext
  funext x y
  exact propext eq_comm

lemma eqPoset_of_dual_eq (P : PO V) (h : dual P = P) : P = eqPoset V := by
  apply Subtype.ext
  funext x y
  apply propext
  constructor
  · intro hxy
    exact P.property.antisymm _ _ hxy (by
      change (dual P).val x y
      rw [h]
      exact hxy)
  · intro hxy
    cases hxy
    exact P.property.refl _

abbrev NonEqPO (V : Type*) := {P : PO V // P ≠ eqPoset V}

def dualNonEq (P : NonEqPO V) : NonEqPO V :=
  ⟨dual P.val, fun h => P.property (by simpa using congrArg dual h)⟩

@[simp] lemma dualNonEq_involutive (P : NonEqPO V) : dualNonEq (dualNonEq P) = P := rfl

@[simp] lemma dualNonEq_ne_self (P : NonEqPO V) : dualNonEq P ≠ P :=
  fun h => P.property (eqPoset_of_dual_eq _ (congrArg Subtype.val h))

instance dualActions : AddAction (ZMod 2) (NonEqPO V) where
  vadd d P := turnBy dualNonEq d P
  zero_vadd _ := rfl
  add_vadd d e P := turnBy_add dualNonEq dualNonEq_involutive d e P

lemma poset_count_odd (V : Type*) [Finite V] : Odd (Nat.card (PO V)) := by
  classical
  have hcard : Nat.card (PO V) = Nat.card (NonEqPO V) + 1 := by
    let _ : Fintype (PO V) := Fintype.ofFinite _
    let _ : Fintype (NonEqPO V) := Fintype.ofFinite _
    simpa only [Nat.card_eq_fintype_card, Fintype.card_option] using
      (Nat.card_congr (Equiv.optionSubtypeNe (eqPoset V))).symm
  have heven : 2 ∣ Nat.card (NonEqPO V) := by
    apply dvd_card_of_dvd_addStabilizerIndex (G := ZMod 2)
    intro P
    have hbot : AddAction.stabilizer (ZMod 2) P = ⊥ := by
      ext d
      rw [AddAction.mem_stabilizer_iff, AddSubgroup.mem_bot]
      change turnBy dualNonEq d P = P ↔ d = 0
      by_cases h : d = 0 <;> simp [turnBy, h]
    rw [hbot, AddSubgroup.index_bot]
    simp [ZMod.card]
  obtain ⟨m, hm⟩ := heven
  exact ⟨m, by rw [hcard, hm]⟩

end PosetPeriod

end

section

open Finset

namespace PosetPeriod

def fdiff (d j : ℕ) (P : ℕ → ℤ) (n : ℕ) : ℤ :=
  ((fun (f : ℕ → ℤ) (x : ℕ) => f (x + d) - f x)^[j]) P n

private def shift (d : ℕ) : Module.End ℤ (ℕ → ℤ) where
  toFun P n := P (n + d)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def delta (d : ℕ) : Module.End ℤ (ℕ → ℤ) := shift d - 1

private theorem shift_pow (d j : ℕ) (P : ℕ → ℤ) (n : ℕ) :
    ((shift d) ^ j) P n = P (n + d * j) := by
  induction j generalizing n with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply]
    change ((shift d) ^ j) P (n + d) = _
    rw [ih]
    congr 1
    ring

private theorem delta_pow (d j : ℕ) (P : ℕ → ℤ) (n : ℕ) :
    ((delta d) ^ j) P n = fdiff d j P n := by
  induction j generalizing n with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply]
    change ((delta d) ^ j) P (n + d) - ((delta d) ^ j) P n = _
    rw [ih, ih]
    exact (congrFun (Function.iterate_succ_apply' (f := fun (f : ℕ → ℤ) (x : ℕ) =>
      f (x + d) - f x) j P) n).symm

theorem shift_expansion (d j : ℕ) (P : ℕ → ℤ) (n : ℕ) :
    P (n + d * j) - P n =
      ∑ l ∈ range j, (j.choose (l + 1) : ℤ) * fdiff d (l + 1) P n := by
  let D := delta d
  have hS : D + 1 = shift d := sub_add_cancel _ _
  have hEq : (shift d) ^ j = ∑ l ∈ range (j + 1),
      D ^ l * (j.choose l : Module.End ℤ (ℕ → ℤ)) := by
    simpa only [hS, one_pow, mul_one] using (Commute.one_right D).add_pow j
  have hv : P (n + d * j) = ∑ l ∈ range (j + 1), (j.choose l : ℤ) * fdiff d l P n := by
    rw [← shift_pow d j P n, hEq]
    simp only [LinearMap.sum_apply, Finset.sum_apply, Module.End.mul_apply,
      Module.End.natCast_apply]
    apply sum_congr rfl
    intro l _
    rw [map_nsmul]
    change (j.choose l) • (((delta d) ^ l) P n) = _
    rw [delta_pow, nsmul_eq_mul]
  rw [hv, Finset.sum_range_succ']
  simp [fdiff]

theorem fdiff_expansion (d j : ℕ) (P : ℕ → ℤ) (n : ℕ) :
    fdiff d j P n = ∑ k ∈ range (j + 1),
      (-1 : ℤ) ^ k * (j.choose k : ℤ) * P (n + d * (j - k)) := by
  let S := shift d
  have hD : delta d = (-1) + S := by
    dsimp [delta, S]
    rw [sub_eq_add_neg, add_comm]
  have hc : Commute (-1 : Module.End ℤ (ℕ → ℤ)) S := (Commute.one_left S).neg_left
  rw [← delta_pow d j P n, hD, hc.add_pow]
  simp only [LinearMap.sum_apply, Finset.sum_apply]
  apply sum_congr rfl
  intro k _
  have hn : (-1 : Module.End ℤ (ℕ → ℤ)) ^ k =
      (((-1 : ℤ) ^ k : ℤ) : Module.End ℤ (ℕ → ℤ)) := by push_cast; rfl
  rw [hn]
  simp only [Module.End.mul_apply, Module.End.intCast_apply, Module.End.natCast_apply, map_nsmul]
  change (j.choose k) • (((-1 : ℤ) ^ k) • (((shift d) ^ (j - k)) P n)) = _
  rw [shift_pow, zsmul_eq_mul, nsmul_eq_mul]
  simp only [Int.cast_id]
  ring

private theorem odd_power_room (p l : ℕ) (hp : 3 ≤ p) :
    2 * l + 1 ≤ p ^ l := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [pow_succ]
    have h := Nat.mul_le_mul ih hp
    omega

private theorem two_power_room (l : ℕ) : 2 * l ≤ 2 ^ l := by
  induction l with
  | zero => simp
  | succ l ih =>
    cases l with
    | zero => decide
    | succ l =>
      rw [pow_succ]
      omega

private theorem enough_valuation {p j : ℕ} (hp : p.Prime) (hj : 0 < j)
    {P : ℕ → ℤ}
    (hgeneral : ∀ n, (p : ℤ) ^ ((j + 1) / 2) ∣ fdiff (p - 1) j P (n + j))
    (htwo : p = 2 → Even j → ∀ n, (p : ℤ) ^ (j / 2 + 1) ∣ fdiff (p - 1) j P (n + j)) :
    ∀ n, (p : ℤ) ^ (j.factorization p + 1) ∣ fdiff (p - 1) j P (n + j) := by
  let e := j.factorization p
  have hpow : p ^ e ≤ j := Nat.le_of_dvd hj (Nat.ordProj_dvd j p)
  intro n
  by_cases h : p = 2
  · by_cases he : Even j
    · have h2 : 2 * e ≤ j := (two_power_room e).trans (h ▸ hpow)
      exact (pow_dvd_pow _ (show e + 1 ≤ j / 2 + 1 by omega)).trans (htwo h he n)
    · have hz : e = 0 := by
        apply Nat.factorization_eq_zero_of_not_dvd
        rw [h, ← even_iff_two_dvd]
        exact he
      exact (pow_dvd_pow _ (show e + 1 ≤ (j + 1) / 2 by omega)).trans (hgeneral n)
  · have hp3 : 3 ≤ p := by have := hp.two_le; omega
    have hh : 2 * e + 1 ≤ j := (odd_power_room p e hp3).trans hpow
    exact (pow_dvd_pow _ (show e + 1 ≤ (j + 1) / 2 by omega)).trans (hgeneral n)

theorem prime_power_period {P : ℕ → ℤ} {p : ℕ} (hp : p.Prime)
    (hgeneral : ∀ j n, 0 < j → (p : ℤ) ^ ((j + 1) / 2) ∣ fdiff (p - 1) j P (n + j))
    (htwo : p = 2 → ∀ j n, 0 < j → Even j →
      (p : ℤ) ^ (j / 2 + 1) ∣ fdiff (p - 1) j P (n + j))
    (r n : ℕ) (hn : p ^ r ≤ n) :
    (p : ℤ) ^ (r + 1) ∣ P (n + (p - 1) * p ^ r) - P n := by
  rw [shift_expansion]
  refine Finset.dvd_sum fun l hl => ?_
  let j := l + 1
  have hjₚ : j ≤ p ^ r := by
    have := mem_range.mp hl
    omega
  have hj0 : 0 < j := Nat.succ_pos _
  have hjn : j ≤ n := hjₚ.trans hn
  let c := (p ^ r).choose j
  let v := c.factorization p
  have hv : v + j.factorization p = r :=
    Nat.factorization_choose_prime_pow_add_factorization hp hjₚ hj0.ne'
  have hd₁ : (p : ℤ) ^ v ∣ (c : ℤ) := by
    exact_mod_cast Nat.ordProj_dvd c p
  have hd₂ : (p : ℤ) ^ (j.factorization p + 1) ∣ fdiff (p - 1) j P n := by
    have h := enough_valuation hp hj0 (fun m => hgeneral j m hj0)
      (fun hp₂ hj₂ m => htwo hp₂ j m hj0 hj₂) (n - j)
    rwa [Nat.sub_add_cancel hjn] at h
  have hd := mul_dvd_mul hd₁ hd₂
  rw [← pow_add, show v + (j.factorization p + 1) = r + 1 by omega] at hd
  exact hd


private theorem period_multiple {a : ℕ → ℕ} {m d N : ℕ}
    (h : ∀ n ≥ N, a n ≡ a (n + d) [MOD m]) {n L : ℕ} (hn : N ≤ n) (hd : d ∣ L) :
    a n ≡ a (n + L) [MOD m] := by
  obtain ⟨k, rfl⟩ := hd
  induction k with
  | zero =>
    rw [Nat.mul_zero, Nat.add_zero]
  | succ k ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc]
    exact ih.trans (h _ (hn.trans (Nat.le_add_right _ _)))

private theorem prime_power_odd_period {a : ℕ → ℕ} {P : ℕ → ℤ}
    (hP : ∀ n, P n = 2 * (a n : ℤ) + 1) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hg : ∀ j n, 0 < j → (p : ℤ) ^ ((j + 1) / 2) ∣ fdiff (p - 1) j P (n + j))
    (r n : ℕ) (hn : p ^ r ≤ n) :
    a n ≡ a (n + p ^ r * (p - 1)) [MOD p ^ (r + 1)] := by
  have h := prime_power_period hp hg (fun h => (hp2 h).elim) r n hn
  have he : p ^ r * (p - 1) = (p - 1) * p ^ r := Nat.mul_comm _ _
  apply Nat.ModEq.cancel_left_of_coprime
    (((Nat.coprime_primes hp Nat.prime_two).mpr hp2).pow_left (r + 1))
  apply Nat.modEq_iff_dvd.mpr
  simp only [Nat.cast_pow, Nat.cast_mul, he]
  rw [hP, hP] at h
  have hsub : 2 * (a (n + (p - 1) * p ^ r) : ℤ) + 1 - (2 * (a n : ℤ) + 1) =
      2 * (a (n + (p - 1) * p ^ r) : ℤ) - 2 * (a n : ℤ) := by ring
  exact hsub ▸ h

private theorem prime_power_two_period {a : ℕ → ℕ} {P : ℕ → ℤ}
    (hP : ∀ n, P n = 2 * (a n : ℤ) + 1)
    (hg : ∀ j n, 0 < j → (2 : ℤ) ^ ((j + 1) / 2) ∣ fdiff 1 j P (n + j))
    (he : ∀ j n, 0 < j → Even j → (2 : ℤ) ^ (j / 2 + 1) ∣ fdiff 1 j P (n + j))
    (k n : ℕ) (hn : 2 ^ k ≤ n) :
    a n ≡ a (n + 2 ^ k) [MOD 2 ^ k] := by
  have h := prime_power_period Nat.prime_two
    (fun j m hj => by simpa using hg j m hj)
    (fun _ j m hj hj' => by simpa using he j m hj hj') k n hn
  norm_num only [Nat.cast_ofNat, Nat.reduceSub, one_mul] at h
  rw [hP, hP, pow_succ, mul_comm ((2 : ℤ) ^ k) 2] at h
  have hsub : 2 * (a (n + 2 ^ k) : ℤ) + 1 - (2 * (a n : ℤ) + 1) =
      2 * ((a (n + 2 ^ k) : ℤ) - (a n : ℤ)) := by ring
  rw [hsub] at h
  have hd := (mul_dvd_mul_iff_left (by norm_num : (2 : ℤ) ≠ 0)).mp h
  apply Nat.modEq_iff_dvd.mpr
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using hd

private theorem modEq_from_prime_powers {m x y : ℕ} (hm : m ≠ 0)
    (h : ∀ p ∈ m.primeFactors, x ≡ y [MOD p ^ m.factorization p]) :
    x ≡ y [MOD m] := by
  rw [Nat.modEq_iff_dvd, ← Int.dvd_natAbs, Int.natCast_dvd_natCast]
  let z := ((y : ℤ) - (x : ℤ)).natAbs
  change m ∣ z
  by_cases hz : z = 0
  · simp [hz]
  · apply (Nat.factorization_prime_le_iff_dvd hm hz).mp
    intro p hp
    by_cases hpm : p ∈ m.primeFactors
    · have hd := Nat.modEq_iff_dvd.mp (h p hpm)
      rw [← Int.dvd_natAbs, Int.natCast_dvd_natCast] at hd
      exact (hp.pow_dvd_iff_le_factorization hz).mp hd
    · have hzero : m.factorization p = 0 := by
        by_contra hne
        apply hpm
        change p ∈ m.factorization.support
        exact Finsupp.mem_support_iff.mpr hne
      simp [hzero]

open Classical in
private theorem two_power_dvd_period {m e : ℕ} (hm : m ≠ 0) (he : 0 < e)
    (heq : m.factorization 2 = e) :
    2 ^ e ∣ (if ∃ k : ℕ, m = 2 ^ k then 2 * m.totient else m.totient) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  let u := m / 2 ^ (k + 1)
  have hmfu : 2 ^ (k + 1) * u = m := by
    have h := Nat.ordProj_mul_ordCompl_eq_self m 2
    change 2 ^ m.factorization 2 * (m / 2 ^ m.factorization 2) = m at h
    rw [heq] at h
    exact h
  have hnot : ¬ 2 ∣ u := by
    have h := Nat.not_dvd_ordCompl Nat.prime_two hm
    change ¬ 2 ∣ m / 2 ^ m.factorization 2 at h
    rw [heq] at h
    exact h
  have hc : (2 ^ (k + 1)).Coprime u :=
    ((Nat.prime_two.coprime_iff_not_dvd).mpr hnot).pow_left _
  by_cases hp : ∃ k : ℕ, m = 2 ^ k
  · rw [if_pos hp]
    have hu : u = 1 := by
      obtain ⟨r, hr⟩ := hp
      have hrk : r = k + 1 := by
        rw [hr, Nat.prime_two.factorization_pow, Finsupp.single_eq_same] at heq
        exact heq
      simp [u, hr, hrk]
    have hm' : m = 2 ^ (k + 1) := by simpa [hu] using hmfu.symm
    rw [hm', Nat.totient_prime_pow_succ Nat.prime_two, show 2 - 1 = 1 by decide, mul_one,
      pow_succ, mul_comm]
  · rw [if_neg hp]
    have hu3 : 2 < u := by
      by_contra! hu
      interval_cases u
      · simp at hmfu
        exact hm hmfu.symm
      · exact hp ⟨k + 1, by simpa using hmfu.symm⟩
      · exact hnot (dvd_refl _)
    have ht : 2 ∣ u.totient := (even_iff_two_dvd).mp (Nat.totient_even hu3)
    rw [← hmfu, Nat.totient_mul hc, Nat.totient_prime_pow_succ Nat.prime_two,
      show 2 - 1 = 1 by decide, mul_one, pow_succ]
    exact Nat.mul_dvd_mul_left _ ht

open Classical in
theorem period_from_bounds {a : ℕ → ℕ} {P : ℕ → ℤ}
    (hP : ∀ n, P n = 2 * (a n : ℤ) + 1)
    (hg : ∀ (p j n : ℕ), p.Prime → 0 < j →
      (p : ℤ) ^ ((j + 1) / 2) ∣ fdiff (p - 1) j P (n + j))
    (he : ∀ j n, 0 < j → Even j → (2 : ℤ) ^ (j / 2 + 1) ∣ fdiff 1 j P (n + j))
    (m : ℕ) (hm : 1 ≤ m) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      a (n + (if ∃ k : ℕ, m = 2 ^ k then 2 * m.totient else m.totient)) ≡ a n [MOD m] := by
  refine ⟨m, ?_⟩
  intro n hn
  classical
  apply Nat.ModEq.symm
  apply modEq_from_prime_powers (by omega : m ≠ 0)
  intro p hp
  have pp := Nat.prime_of_mem_primeFactors hp
  let e := m.factorization p
  have ep : 0 < e := pp.factorization_pos_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)
  have hd : p ^ e ∣ m := Nat.ordProj_dvd _ _
  have hs : p ^ e ≤ m := Nat.le_of_dvd (by omega) hd
  let L := if ∃ k : ℕ, m = 2 ^ k then 2 * m.totient else m.totient
  change a n ≡ a (n + L) [MOD p ^ e]
  by_cases hp2 : p = 2
  · subst p
    apply period_multiple
      (fun j hj => prime_power_two_period hP (fun k m hk => by simpa using hg 2 k m Nat.prime_two hk)
        he e j (hs.trans hj)) hn
    exact two_power_dvd_period (by omega) ep rfl
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero ep.ne'
    rw [hk] at hd hs ⊢
    have hkM : p ^ k ≤ m := (Nat.pow_le_pow_right pp.pos (Nat.le_succ _)).trans hs
    apply period_multiple (fun j hj => prime_power_odd_period hP pp hp2
      (fun l b hl => hg p l b pp hl) k j (hkM.trans hj)) hn
    have hdiv := Nat.totient_dvd_of_dvd hd
    rw [Nat.totient_prime_pow_succ pp] at hdiv
    by_cases hex : ∃ j : ℕ, m = 2 ^ j
    · exact hdiv.trans (by simp [L, hex])
    · simpa [L, hex] using hdiv

end PosetPeriod

end

section

namespace PosetPeriod

variable {p n j : ℕ}

abbrev FixedFamily (p n j : ℕ) (s : Finset (Fin j)) :=
  {P : PO (Vtx p n j) // ∀ i ∈ s, Fixed P (axis p i)}

private abbrev Collapsed (p n j : ℕ) (s : Finset (Fin j)) :=
  Fin n ⊕ ({i : Fin j // i ∈ s} ⊕ ({i : Fin j // i ∉ s} × ZMod p))

private def collapse (s : Finset (Fin j)) : Vtx p n j → Collapsed p n j s
  | .inl a => .inl a
  | .inr (i, z) =>
      if h : i ∈ s then .inr (.inl ⟨i, h⟩) else .inr (.inr (⟨i, h⟩, z))

private def representative (s : Finset (Fin j)) : Collapsed p n j s → Vtx p n j
  | .inl a => .inl a
  | .inr (.inl i) => .inr (i, 0)
  | .inr (.inr (i, z)) => .inr (i, z)

private theorem collapse_representative (s : Finset (Fin j)) (x : Collapsed p n j s) :
    collapse s (representative s x) = x := by
  rcases x with x | (i | ⟨i,z⟩)
  · rfl
  · simp [collapse, representative, i.property]
  · simp [collapse, representative, i.property]

private theorem representative_injective (s : Finset (Fin j)) :
    Function.Injective (representative (p := p) (n := n) s) :=
  Function.LeftInverse.injective (collapse_representative s)

private theorem collapse_move (s : Finset (Fin j)) {i : Fin j} (hi : i ∈ s)
    (a : ZMod p) (x : Vtx p n j) :
    collapse s (move (fun k => if k = i then a else 0) x) = collapse s x := by
  rcases x with x | ⟨k,z⟩
  · rfl
  · by_cases hk : k = i
    · subst k
      simp [move, collapse, hi]
    · simp [move, hk]

/-- A nontrivial relation inside a rotated cycle would also hold in reverse. -/
private theorem comparable_in_cycle (hp : p.Prime) (P : PO (Vtx p n j))
    (i : Fin j) (hi : Fixed P (axis p i)) (a b : ZMod p)
    (hab : P.1 (.inr (i, a)) (.inr (i, b))) : (Sum.inr (i, a) : Vtx p n j) = .inr (i, b) := by
  let v (k : ℕ) : Vtx p n j := .inr (i, a + (k : ZMod p) * (b - a))
  have hstep (k : ℕ) : P.1 (v k) (v (k + 1)) := by
    have hs := (fixed_single_shift hp P i hi ((k : ZMod p) * (b - a)) _ _).mpr hab
    have he : b + (k : ZMod p) * (b - a) = a + ((k + 1 : ℕ) : ZMod p) * (b - a) := by
      push_cast
      ring
    simpa [v, move, he] using hs
  have hwalk (k : ℕ) : P.1 (v 1) (v (k + 1)) := by
    induction k with
    | zero => exact P.2.refl _
    | succ k ih => exact P.2.trans _ _ _ ih (hstep (k + 1))
  have hback : P.1 (v 1) (v p) := by
    simpa only [Nat.sub_add_cancel hp.one_le] using hwalk (p - 1)
  have hOne : v 1 = .inr (i, b) := by simp [v]
  have hPeriod : v p = .inr (i, a) := by simp [v]
  exact P.2.antisymm _ _ hab (hOne ▸ hPeriod ▸ hback)

private theorem comparable_same_fiber (hp : p.Prime) {s : Finset (Fin j)}
    (P : FixedFamily p n j s) {x y : Vtx p n j} (hxy : collapse s x = collapse s y)
    (hrel : P.1.1 x y) : x = y := by
  rcases x with a | ⟨i,a⟩ <;> rcases y with b | ⟨k,b⟩
  · simpa [collapse] using hxy
  · by_cases hk : k ∈ s <;> simp [collapse, hk] at hxy
  · by_cases hi : i ∈ s <;> simp [collapse, hi] at hxy
  · by_cases hi : i ∈ s <;> by_cases hk : k ∈ s
    · have hik : i = k := by simpa [collapse, hi, hk] using hxy
      subst k
      exact comparable_in_cycle hp P.1 i (P.2 i hi) a b hrel
    · simp [collapse, hi, hk] at hxy
    · simp [collapse, hi, hk] at hxy
    · simpa [collapse, hi, hk] using hxy

/-- Between different fibers, replacing just one vertex by its representative
preserves both directions of comparison. -/
private theorem replace_vertex (hp : p.Prime) {s : Finset (Fin j)}
    (P : FixedFamily p n j s) (x y : Vtx p n j) (hxy : collapse s x ≠ collapse s y) :
    (P.1.1 (representative s (collapse s x)) y ↔ P.1.1 x y) ∧
      (P.1.1 y (representative s (collapse s x)) ↔ P.1.1 y x) := by
  rcases x with x | ⟨i,a⟩
  · exact ⟨Iff.rfl, Iff.rfl⟩
  · by_cases hi : i ∈ s
    · let g : Rot p (Fin j) := fun k => if k = i then -a else 0
      have hfixed : Fixed P.1 g := fixed_single_shift hp P.1 i (P.2 i hi) (-a)
      have hx : move g (.inr (i, a) : Vtx p n j) =
          representative s (collapse s (.inr (i, a) : Vtx p n j)) := by
        simp [g, move, collapse, representative, hi]
      have hy : move g y = y := by
        rcases y with y | ⟨k,b⟩
        · rfl
        · have hki : k ≠ i := by
            rintro rfl
            exact hxy (by simp [collapse, hi])
          simp [g, move, hki]
      exact ⟨by simpa only [hx, hy] using hfixed (.inr (i,a)) y,
        by simpa only [hx, hy] using hfixed y (.inr (i,a))⟩
    · simp [collapse, representative, hi]

private def compress (s : Finset (Fin j)) (P : FixedFamily p n j s) : PO (Collapsed p n j s) :=
  ⟨fun x y => P.1.1 (representative s x) (representative s y), by
    let _ : IsPartialOrder (Vtx p n j) P.1.1 := P.1.2
    exact (representative_injective s).isPartialOrder_onFun P.1.1⟩

private def expand (s : Finset (Fin j)) (Q : PO (Collapsed p n j s)) : PO (Vtx p n j) :=
  ⟨fun x y => x = y ∨ (collapse s x ≠ collapse s y ∧ Q.1 (collapse s x) (collapse s y)),
    { refl := fun _ => Or.inl rfl
      trans := by
        intro x y z hxy hyz
        rcases hxy with rfl | ⟨hxy, hxyR⟩
        · exact hyz
        rcases hyz with rfl | ⟨hyz, hyzR⟩
        · exact Or.inr ⟨hxy, hxyR⟩
        apply Or.inr
        exact ⟨fun hxz => hxy (Q.2.antisymm _ _ hxyR (hxz ▸ hyzR)),
          Q.2.trans _ _ _ hxyR hyzR⟩
      antisymm := by
        intro x y hxy hyx
        rcases hxy with h | ⟨hne, hxy⟩
        · exact h
        rcases hyx with h | ⟨_, hyx⟩
        · exact h.symm
        exact (hne (Q.2.antisymm _ _ hxy hyx)).elim }⟩

private def expandFixed (s : Finset (Fin j)) (Q : PO (Collapsed p n j s)) :
    FixedFamily p n j s :=
  ⟨expand s Q, by
    intro i hi x y
    have hinj : Function.Injective (move (n := n) (axis p i)) := by
      intro a b h
      simpa [← move_add] using congrArg (move (n := n) (-axis p i)) h
    have hcollapse : ∀ v : Vtx p n j, collapse s (move (axis p i) v) = collapse s v :=
      collapse_move s hi 1
    simp only [expand, hcollapse, hinj.eq_iff]⟩

private theorem expand_compress (hp : p.Prime) (s : Finset (Fin j))
    (P : FixedFamily p n j s) : expandFixed s (compress s P) = P := by
  apply Subtype.ext
  apply Subtype.ext
  funext x y
  apply propext
  change (x = y ∨ (collapse s x ≠ collapse s y ∧
    P.1.1 (representative s (collapse s x)) (representative s (collapse s y)))) ↔ P.1.1 x y
  by_cases hxy : collapse s x = collapse s y
  · simpa [hxy] using (show x = y ↔ P.1.1 x y from
      ⟨fun h => h ▸ P.1.2.refl x, comparable_same_fiber hp P hxy⟩)
  · have hne : x ≠ y := fun h => hxy (congrArg (collapse s) h)
    have hx := (replace_vertex hp P x y hxy).1
    have hy := (replace_vertex hp P y (representative s (collapse s x))
      (by simpa only [collapse_representative] using Ne.symm hxy)).2
    simpa [hne, hxy] using hy.trans hx

private theorem compress_expand (s : Finset (Fin j)) (Q : PO (Collapsed p n j s)) :
    compress s (expandFixed s Q) = Q := by
  apply Subtype.ext
  funext x y
  apply propext
  change (representative s x = representative s y ∨
    (collapse s (representative s x) ≠ collapse s (representative s y) ∧
      Q.1 (collapse s (representative s x)) (collapse s (representative s y)))) ↔ Q.1 x y
  rw [collapse_representative, collapse_representative, (representative_injective s).eq_iff]
  exact ⟨by rintro (rfl | ⟨_, h⟩); exacts [Q.2.refl _, h],
    fun h => (eq_or_ne x y).elim Or.inl (fun hne => Or.inr ⟨hne, h⟩)⟩

private def compressEquiv (hp : p.Prime) (s : Finset (Fin j)) :
    FixedFamily p n j s ≃ PO (Collapsed p n j s) where
  toFun := compress s
  invFun := expandFixed s
  left_inv := expand_compress hp s
  right_inv := compress_expand s

private def relabelCompressed {V W : Type*} (e : V ≃ W) : PO V ≃ PO W where
  toFun P := ⟨fun x y => P.1 (e.symm x) (e.symm y), by
    let _ : IsPartialOrder V P.1 := P.2
    exact e.symm.injective.isPartialOrder_onFun P.1⟩
  invFun Q := ⟨fun x y => Q.1 (e x) (e y), by
    let _ : IsPartialOrder W Q.1 := Q.2
    exact e.injective.isPartialOrder_onFun Q.1⟩
  left_inv P := by apply Subtype.ext; funext x y; simp
  right_inv P := by apply Subtype.ext; funext x y; simp

private theorem collapsed_card [NeZero p] (hp : p.Prime) (s : Finset (Fin j)) :
    Fintype.card (Collapsed p n j s) = n + j + (p - 1) * (j - s.card) := by
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin,
    Fintype.card_fin, ZMod.card]
  have hs : s.card ≤ j := by simpa using Finset.card_le_univ s
  calc
    _ = n + (s.card + (j - s.card)) + (p - 1) * (j - s.card) := by
      conv_lhs => rw [← Nat.sub_add_cancel hp.one_le]
      ring
    _ = _ := by rw [Nat.add_sub_of_le hs]

/-- Each fixed cycle compresses to one vertex. -/
theorem card_fixedFamily (p n j : ℕ) (hp : p.Prime) (s : Finset (Fin j)) :
    Nat.card (FixedFamily p n j s) =
      OMA.S_oeis_a105974.numPosets (n + j + (p - 1) * (j - s.card)) := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  exact Nat.card_congr ((compressEquiv hp s).trans
    (relabelCompressed (Fintype.equivFinOfCardEq (collapsed_card hp s))))

end PosetPeriod

end

section

namespace PosetPeriod

open Finset

/-- The complement count, grouped by the number of cycles fixed. -/
theorem card_free_sum (p n j : ℕ) (hp : p.Prime) :
    (Nat.card (Free p n j) : ℤ) =
      ∑ k ∈ range (j + 1),
        (-1 : ℤ) ^ k * (j.choose k : ℤ) *
          (OMA.S_oeis_a105974.numPosets (n + j + (p - 1) * (j - k)) : ℤ) := by
  classical
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let _ : Fintype (PO (Vtx p n j)) := Fintype.ofFinite _
  let F (i : Fin j) : Finset (PO (Vtx p n j)) := univ.filter (fun P => Fixed P (axis p i))
  let U : Finset (Fin j) := univ
  have freeCard : Nat.card (Free p n j) = (U.inf fun i => (F i)ᶜ).card := by
    calc
      _ = Nat.card (↥(U.inf fun i => (F i)ᶜ)) := Nat.card_congr
        (Equiv.subtypeEquivRight fun P => by simp [U, F, Finset.mem_inf])
      _ = _ := Nat.card_eq_fintype_card.trans (Fintype.card_coe _)
  have fixedCard (s : Finset (Fin j)) :
      (s.inf F).card = OMA.S_oeis_a105974.numPosets (n + j + (p - 1) * (j - s.card)) := by
    calc
      _ = Nat.card (↥(s.inf F)) :=
        (Nat.card_eq_fintype_card.trans (Fintype.card_coe _)).symm
      _ = Nat.card (FixedFamily p n j s) := Nat.card_congr
        (Equiv.subtypeEquivRight fun P => by simp [F, Finset.mem_inf])
      _ = _ := card_fixedFamily p n j hp s
  calc
    (Nat.card (Free p n j) : ℤ) = ((U.inf fun i => (F i)ᶜ).card : ℤ) := by
      exact_mod_cast freeCard
    _ = ∑ s ∈ U.powerset, (-1 : ℤ) ^ s.card * ((s.inf F).card : ℤ) :=
      Finset.inclusion_exclusion_card_inf_compl U F
    _ = _ := by
      simp_rw [fixedCard]
      rw [Finset.sum_powerset]
      have hU : U.card = j := by simp [U]
      rw [hU]
      refine Finset.sum_congr rfl fun k _ => ?_
      have h := Finset.sum_powersetCard k U
        (fun m => (-1 : ℤ) ^ m *
          (OMA.S_oeis_a105974.numPosets (n + j + (p - 1) * (j - m)) : ℤ))
      simpa [hU, nsmul_eq_mul, mul_assoc, mul_comm, mul_left_comm] using h

/-- The free-poset count is the forward difference of the ordinary poset counts. -/
theorem card_free_fdiff (p n j : ℕ) (hp : p.Prime) :
    (Nat.card (Free p n j) : ℤ) =
      fdiff (p - 1) j (fun m => (OMA.S_oeis_a105974.numPosets m : ℤ)) (n + j) := by
  rw [card_free_sum p n j hp, fdiff_expansion]

end PosetPeriod

end

section

namespace PosetPeriod

open OMA.S_oeis_a105974

private lemma normalized_count (n : ℕ) : (numPosets n : ℤ) = 2 * (a n : ℤ) + 1 := by
  obtain ⟨k, hk⟩ := poset_count_odd (Fin n)
  change numPosets n = 2 * k + 1 at hk
  have ha : a n = k := by unfold a; rw [hk]; omega
  rw [ha, hk]
  push_cast
  ring

theorem result : type_of% @OMA.S_oeis_a105974.main := by
  intro m hm
  classical
  unfold periodLength
  apply period_from_bounds normalized_count _ _ m hm
  · intro p j n hp hj
    rw [← card_free_fdiff p n j hp]
    exact_mod_cast (free_card_dvd (n := n) (j := j) hp)
  · intro j n hj he
    have hc := card_free_fdiff 2 n j Nat.prime_two
    change (Nat.card (Free 2 n j) : ℤ) = fdiff 1 j (fun m => (numPosets m : ℤ)) (n + j) at hc
    rw [← hc]
    exact_mod_cast (free_card_dvd_binary (n := n) hj he)

end PosetPeriod

theorem OMA.solution : type_of% @OMA.S_oeis_a105974.main := PosetPeriod.result

end
