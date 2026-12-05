import OMAStatements.S_oeis_a364281

/-!
Alois P. Heinz's program for OEIS A364281 weights each distinct length set
by k! (n-k)!. We derive the weight from the permutation definition and
prove Vaclav Kotesovec's conjectured asymptotic.

The first slot of every cycle contains its unique marked label. Reading
cyclically gives a bijection with fillings of the marked and unmarked slots.
For k+1 ordered parts of n+1, the unrestricted count is n.choose k.
A repeated pair is determined by the other k-1 entries and the total,
so the proportion of collisions tends to zero for each fixed k. The
normalized layers are bounded by 1/k!, permitting dominated convergence.

Source: https://oeis.org/A364281. The ordered-composition interpretation
is also described in https://github.com/lefttosolve2/open-math-agents/pull/45010.
-/

namespace OMA.S_oeis_a364281
open Equiv.Perm Finset

abbrev orbitSize {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n) :=
  (Finset.univ.filter (fun y => σ.SameCycle x y)).card

theorem orbitSize_eq {n} {σ : Equiv.Perm (Fin n)} {x y} (h : σ.SameCycle x y) :
    orbitSize σ x = orbitSize σ y := by
  apply congrArg Finset.card
  ext z
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨h.symm.trans, h.trans⟩

abbrev Mark {n} (σ : Equiv.Perm (Fin n)) := {y : Fin n // y.val + 1 ∈ cycLens σ}

theorem existsUnique_mark {n} {σ : Equiv.Perm (Fin n)} (h : valid σ) (x : Fin n) :
    ∃! y : Mark σ, σ.SameCycle x y.val := by
  obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (h.2 x)
  have mem_iff (z : Fin n) : σ.SameCycle x z ∧ z.val + 1 ∈ cycLens σ ↔ z = y := by
    simpa using Finset.ext_iff.mp hy z
  obtain ⟨hxy, hm⟩ := (mem_iff y).mpr rfl
  exact ⟨⟨y, hm⟩, hxy, fun z hz => Subtype.ext ((mem_iff z.val).mp ⟨hz, z.property⟩)⟩

noncomputable def assignLengths {n} (σ : Equiv.Perm (Fin n)) (h : valid σ) :
    Mark σ ≃ ↥(cycLens σ) := by
  let f (x : Mark σ) : ↥(cycLens σ) :=
    ⟨orbitSize σ x.val, Finset.mem_image.mpr ⟨x.val, mem_univ _, rfl⟩⟩
  apply Equiv.ofBijective f
  constructor
  · intro x y he
    have hc := h.1 x.val y.val (congrArg Subtype.val he)
    exact (existsUnique_mark h x.val).unique (SameCycle.refl σ x.val) hc
  · intro l
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp l.property
    obtain ⟨y, hy, _⟩ := existsUnique_mark h x
    exact ⟨y, Subtype.ext ((orbitSize_eq hy).symm.trans hx)⟩

end OMA.S_oeis_a364281

namespace OMA.S_oeis_a364281

open Equiv.Perm Finset

/-- `toList` omits fixed points. Put their one-element orbit back in. -/
noncomputable def walk {n} (σ : Equiv.Perm (Fin n)) (x : Fin n) : List (Fin n) :=
  if x ∈ σ.support then σ.toList x else [x]

theorem walk_mem {n} (σ : Equiv.Perm (Fin n)) (x y : Fin n) :
    y ∈ walk σ x ↔ σ.SameCycle x y := by
  by_cases h : x ∈ σ.support
  · simp [walk, h, mem_toList_iff]
  · have hf := notMem_support.mp h
    simpa [walk, h] using (show y = x ↔ σ.SameCycle x y from
      ⟨fun he => he.symm.sameCycle _, fun hc => (hc.eq_of_left hf).symm⟩)

theorem walk_nodup {n} (σ : Equiv.Perm (Fin n)) (x : Fin n) : (walk σ x).Nodup := by
  by_cases h : x ∈ σ.support
  · simpa only [walk, if_pos h] using σ.nodup_toList x
  · simp [walk, h]

theorem walk_length {n} (σ : Equiv.Perm (Fin n)) (x : Fin n) :
    (walk σ x).length = orbitSize σ x := by
  rw [← List.toFinset_card_of_nodup (walk_nodup σ x)]
  apply congrArg Finset.card
  ext y
  simp [walk_mem]

theorem walk_get {n} (σ : Equiv.Perm (Fin n)) (x : Fin n) (i : ℕ)
    (hi : i < (walk σ x).length) : (walk σ x)[i] = (σ ^ i) x := by
  by_cases h : x ∈ σ.support
  · simpa [walk, h] using getElem_toList σ x i (by simpa [walk, h] using hi)
  · have : i = 0 := by simpa [walk, h] using hi
    subst i
    simp [walk, h]

theorem pow_orbit_bijective {n} (σ : Equiv.Perm (Fin n)) (x : Fin n) :
    Function.Bijective (fun i : Fin (orbitSize σ x) =>
      (⟨(σ ^ i.val) x, (SameCycle.refl σ x).pow_right⟩ : {y // σ.SameCycle x y})) := by
  constructor
  · intro i j he
    have hget := List.nodup_iff_injective_getElem.mp (walk_nodup σ x)
    have hi : i.val < (walk σ x).length := (walk_length σ x).symm ▸ i.isLt
    have hj : j.val < (walk σ x).length := (walk_length σ x).symm ▸ j.isLt
    have he' : (walk σ x)[i.val] = (walk σ x)[j.val] := by
      simpa only [walk_get] using congrArg Subtype.val he
    exact Fin.ext (congrArg (fun t : Fin (walk σ x).length => t.val) (hget (a₁ := ⟨_, hi⟩) (a₂ := ⟨_, hj⟩) he'))
  · rintro ⟨y, hy⟩
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp ((walk_mem σ x y).mpr hy)
    exact ⟨⟨i, walk_length σ x ▸ hi⟩, Subtype.ext ((walk_get σ x i hi).symm.trans he)⟩

end OMA.S_oeis_a364281

namespace OMA.S_oeis_a364281
open Equiv.Perm Finset

abbrev Slots {n} (s : Finset (Fin n)) := Σ l : ↥s, Fin (l.val.val + 1)
abbrev sizeSet {n} (s : Finset (Fin n)) := s.image (fun x => x.val + 1)
abbrev IsFrame {n} (s : Finset (Fin n)) (e : Slots s ≃ Fin n) :=
  ∀ p, e p ∈ s ↔ p.2 = 0

theorem sizeSet_mem {n} (s : Finset (Fin n)) (x : Fin n) :
    x.val + 1 ∈ sizeSet s ↔ x ∈ s := by
  constructor
  · intro h
    obtain ⟨z, hz, he⟩ := Finset.mem_image.mp h
    exact (show z = x from Fin.ext (Nat.succ.inj he)) ▸ hz
  · exact fun h => Finset.mem_image.mpr ⟨x, h, rfl⟩

abbrev rotateSlots {n} (s : Finset (Fin n)) : Equiv.Perm (Slots s) :=
  Equiv.sigmaCongrRight fun l => finRotate (l.val.val + 1)

abbrev readFrame {n} {s : Finset (Fin n)} (e : Slots s ≃ Fin n) :=
  e.permCongr (rotateSlots s)

open Fin.NatCast

theorem readFrame_pow {n} {s : Finset (Fin n)} (e : Slots s ≃ Fin n)
    (l : ↥s) (j : Fin (l.val.val + 1)) (i : ℕ) :
    (readFrame e ^ i) (e ⟨l, j⟩) = e ⟨l, j + (i : Fin (l.val.val + 1))⟩ := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', mul_apply, ih]
    simp [readFrame, rotateSlots, finRotate_apply, Nat.cast_succ, add_assoc]

theorem readFrame_same {n} {s : Finset (Fin n)} (e : Slots s ≃ Fin n) (p q : Slots s) :
    (readFrame e).SameCycle (e p) (e q) ↔ p.1 = q.1 := by
  obtain ⟨l, i⟩ := p
  obtain ⟨m, j⟩ := q
  constructor
  · intro hc
    obtain ⟨k, hk⟩ := hc.exists_nat_pow_eq
    rw [readFrame_pow] at hk
    have hh := e.injective hk
    have hfst := congrArg (fun t : Slots s => t.1) hh
    exact hfst
  · intro h
    change l = m at h
    subst m
    let k := j - i
    have he : (readFrame e ^ k.val) (e ⟨l, i⟩) = e ⟨l, j⟩ := by
      rw [readFrame_pow]
      congr 2
      simp [k]
    exact he ▸ (SameCycle.refl _ _).pow_right

theorem readFrame_size {n} {s : Finset (Fin n)} (e : Slots s ≃ Fin n) (p : Slots s) :
    orbitSize (readFrame e) (e p) = p.1.val.val + 1 := by
  let block : Fin (p.1.val.val + 1) ↪ Fin n :=
    ⟨fun j => e ⟨p.1, j⟩, fun _ _ h => sigma_mk_injective (β := fun z : ↥s => Fin (z.val.val + 1)) (e.injective h)⟩
  have he : Finset.univ.filter (fun y => (readFrame e).SameCycle (e p) y) = univ.map block := by
    ext y
    obtain ⟨⟨l,j⟩, rfl⟩ := e.surjective y
    simp only [mem_filter, mem_univ, true_and, readFrame_same, mem_map]
    constructor
    · rintro hl
      change p.1 = l at hl
      subst l
      exact ⟨j, rfl⟩
    · rintro ⟨i, hi⟩
      exact congrArg Sigma.fst (e.injective hi)
  unfold orbitSize
  rw [he]
  simp

end OMA.S_oeis_a364281

namespace OMA.S_oeis_a364281
open Equiv.Perm Finset

theorem readFrame_lens {n} {s : Finset (Fin n)} (e : Slots s ≃ Fin n) :
    cycLens (readFrame e) = sizeSet s := by
  ext k
  constructor
  · intro hk
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hk
    obtain ⟨p, rfl⟩ := e.surjective x
    exact mem_image.mpr ⟨p.1.val, p.1.property, (readFrame_size e p).symm.trans hx⟩
  · intro hk
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hk
    let p : Slots s := ⟨⟨l, hl⟩, 0⟩
    exact mem_image.mpr ⟨e p, mem_univ _, readFrame_size e p⟩

theorem readFrame_valid {n} {s : Finset (Fin n)} (e : Slots s ≃ Fin n) (h : IsFrame s e) :
    valid (readFrame e) := by
  constructor
  · intro x y hxy
    obtain ⟨p, rfl⟩ := e.surjective x
    obtain ⟨q, rfl⟩ := e.surjective y
    change orbitSize _ _ = orbitSize _ _ at hxy
    rw [readFrame_size, readFrame_size] at hxy
    exact (readFrame_same e p q).mpr (Subtype.ext (Fin.ext (Nat.succ.inj hxy)))
  · intro x
    obtain ⟨p, rfl⟩ := e.surjective x
    apply card_eq_one.mpr
    refine ⟨e ⟨p.1, 0⟩, ?_⟩
    ext y
    obtain ⟨⟨l,j⟩, rfl⟩ := e.surjective y
    simp only [mem_filter, mem_univ, true_and, readFrame_same, readFrame_lens, sizeSet_mem,
      h, mem_singleton, e.injective.eq_iff]
    constructor
    · rintro ⟨hl, hj⟩
      change p.1 = l at hl
      subst l
      exact congrArg (Sigma.mk p.1) hj
    · intro he
      cases he
      exact ⟨rfl, rfl⟩

end OMA.S_oeis_a364281

namespace OMA.S_oeis_a364281
open Equiv.Perm Finset

abbrev Fiber {n} (s : Finset (Fin n)) :=
  {σ : Equiv.Perm (Fin n) // valid σ ∧ cycLens σ = sizeSet s}

abbrev Frame {n} (s : Finset (Fin n)) := {e : Slots s ≃ Fin n // IsFrame s e}

def decode {n} {s : Finset (Fin n)} (e : Frame s) : Fiber s :=
  ⟨readFrame e.val, readFrame_valid e.val e.property, readFrame_lens e.val⟩

theorem unique_base {n} {s : Finset (Fin n)} (σ : Fiber s) (l : ↥s) :
    ∃! x : Fin n, x ∈ s ∧ orbitSize σ.val x = l.val.val + 1 := by
  let L : ↥(cycLens σ.val) :=
    ⟨l.val.val + 1, by rw [σ.property.2]; exact (sizeSet_mem s l.val).mpr l.property⟩
  let f := assignLengths σ.val σ.property.1
  let b := f.symm L
  have bsize : orbitSize σ.val b.val = l.val.val + 1 := congrArg Subtype.val (f.apply_symm_apply L)
  have marked (y : Fin n) : y.val + 1 ∈ cycLens σ.val ↔ y ∈ s := by
    rw [σ.property.2, sizeSet_mem]
  refine ⟨b.val, ⟨(marked _).mp b.property, bsize⟩, ?_⟩
  intro y hy
  let m : Mark σ.val := ⟨y, (marked y).mpr hy.1⟩
  have hm : f m = f b := Subtype.ext (hy.2.trans bsize.symm)
  exact congrArg Subtype.val (f.injective hm)

noncomputable def base {n} {s : Finset (Fin n)} (σ : Fiber s) (l : ↥s) : Fin n :=
  (unique_base σ l).exists.choose

theorem base_spec {n} {s : Finset (Fin n)} (σ : Fiber s) (l : ↥s) :
    base σ l ∈ s ∧ orbitSize σ.val (base σ l) = l.val.val + 1 :=
  (unique_base σ l).exists.choose_spec

theorem framed_base {n} {s : Finset (Fin n)} (e : Frame s) (l : ↥s) :
    base (decode e) l = e.val ⟨l, 0⟩ :=
  (unique_base (decode e) l).unique (base_spec _ _)
    ⟨(e.property ⟨l, 0⟩).mpr rfl, readFrame_size e.val ⟨l, 0⟩⟩

noncomputable def traceSlot {n} {s : Finset (Fin n)} (σ : Fiber s) (p : Slots s) : Fin n :=
  (σ.val ^ p.2.val) (base σ p.1)

theorem trace_decode {n} {s : Finset (Fin n)} (e : Frame s) (p : Slots s) :
    traceSlot (decode e) p = e.val p := by
  obtain ⟨l, i⟩ := p
  simp only [traceSlot, framed_base]
  change (readFrame e.val ^ i.val) (e.val ⟨l, 0⟩) = _
  rw [readFrame_pow]
  simp

theorem trace_size {n} {s : Finset (Fin n)} (σ : Fiber s) (p : Slots s) :
    orbitSize σ.val (traceSlot σ p) = p.1.val.val + 1 :=
  (orbitSize_eq ((SameCycle.refl σ.val (base σ p.1)).pow_right)).symm.trans (base_spec σ p.1).2

theorem trace_bijective {n} {s : Finset (Fin n)} (σ : Fiber s) :
    Function.Bijective (traceSlot σ) := by
  constructor
  · rintro ⟨l,i⟩ ⟨m,j⟩ he
    have hh := (trace_size σ ⟨l,i⟩).symm.trans
      ((congrArg (orbitSize σ.val) he).trans (trace_size σ ⟨m,j⟩))
    have hl : l = m := Subtype.ext (Fin.ext (Nat.succ.inj hh))
    subst m
    have hs := (base_spec σ l).2
    let i' : Fin (orbitSize σ.val (base σ l)) := ⟨i.val, by simpa only [hs] using i.isLt⟩
    let j' : Fin (orbitSize σ.val (base σ l)) := ⟨j.val, by simpa only [hs] using j.isLt⟩
    have hij := (pow_orbit_bijective σ.val (base σ l)).injective (a₁ := i') (a₂ := j') (Subtype.ext he)
    exact congrArg (Sigma.mk l) (Fin.ext (congrArg (fun t => t.val) hij))
  · intro y
    have hy : orbitSize σ.val y ∈ sizeSet s := by
      have hm : orbitSize σ.val y ∈ cycLens σ.val := mem_image.mpr ⟨y, mem_univ _, rfl⟩
      exact (congrArg (fun t : Finset ℕ => orbitSize σ.val y ∈ t) σ.property.2).mp hm
    obtain ⟨z, hz, he⟩ := mem_image.mp hy
    let l : ↥s := ⟨z, hz⟩
    have hs := (base_spec σ l).2
    have hc := σ.property.1.1 _ _ (hs.trans he)
    obtain ⟨i, hi⟩ := (pow_orbit_bijective σ.val (base σ l)).surjective ⟨y, hc⟩
    exact ⟨⟨l, ⟨i.val, by simpa only [hs] using i.isLt⟩⟩, congrArg Subtype.val hi⟩

end OMA.S_oeis_a364281

namespace OMA.S_oeis_a364281
open Equiv.Perm Finset

theorem trace_isFrame {n} {s : Finset (Fin n)} (σ : Fiber s) (l : ↥s)
    (i : Fin (l.val.val + 1)) : traceSlot σ ⟨l, i⟩ ∈ s ↔ i = 0 := by
  have h0 : traceSlot σ ⟨l, 0⟩ = base σ l := by simp [traceSlot]
  constructor
  · intro hi
    have h := (unique_base σ l).unique ⟨hi, trace_size σ ⟨l,i⟩⟩ (base_spec σ l)
    have he := (trace_bijective σ).injective (h.trans h0.symm)
    exact sigma_mk_injective (β := fun l : ↥s => Fin (l.val.val + 1)) he
  · rintro rfl
    exact h0 ▸ (base_spec σ l).1

noncomputable def encode {n} {s : Finset (Fin n)} (σ : Fiber s) : Frame s :=
  ⟨Equiv.ofBijective (traceSlot σ) (trace_bijective σ), fun ⟨l,i⟩ => trace_isFrame σ l i⟩

theorem orbitSize_pow_mod {n} (σ : Equiv.Perm (Fin n)) (x : Fin n) (k : ℕ) :
    (σ ^ (k % orbitSize σ x)) x = (σ ^ k) x := by
  by_cases h : x ∈ σ.support
  · have hs := walk_length σ x
    rw [walk, if_pos h, Equiv.Perm.length_toList] at hs
    rw [← hs]
    exact pow_mod_card_support_cycleOf_self_apply σ k x
  · simp only [pow_apply_eq_self_of_apply_eq_self (notMem_support.mp h)]

theorem decode_encode {n} {s : Finset (Fin n)} (σ : Fiber s) : decode (encode σ) = σ := by
  apply Subtype.ext
  apply Equiv.ext
  intro x
  obtain ⟨⟨l, i⟩, rfl⟩ := (encode σ).val.surjective x
  change (readFrame (encode σ).val) ((encode σ).val ⟨l,i⟩) = σ.val (traceSlot σ ⟨l,i⟩)
  rw [show readFrame (encode σ).val ((encode σ).val ⟨l,i⟩) =
    (encode σ).val ⟨l, finRotate _ i⟩ by simp [readFrame,rotateSlots]]
  change (σ.val ^ (finRotate _ i).val) (base σ l) = σ.val ((σ.val ^ i.val) (base σ l))
  rw [← mul_apply, ← pow_succ', finRotate_apply]
  have hi : (i + 1).val = (i.val + 1) % (l.val.val + 1) := by
    simp [Fin.val_add, Nat.add_mod_mod]
  rw [hi]
  simpa only [(base_spec σ l).2] using orbitSize_pow_mod σ.val (base σ l) (i.val + 1)

noncomputable def frameEquiv {n} (s : Finset (Fin n)) : Frame s ≃ Fiber s where
  toFun := decode
  invFun := encode
  left_inv e := Subtype.ext (Equiv.ext (trace_decode e))
  right_inv := decode_encode

end OMA.S_oeis_a364281

namespace OMA.S_oeis_a364281
open Finset

section
variable {A B : Type} (P : A → Prop) (Q : B → Prop)
abbrev SplitMap := {e : A ≃ B // ∀ a, P a ↔ Q (e a)}
abbrev SplitParts := (Subtype P ≃ Subtype Q) × ({a // ¬ P a} ≃ {b // ¬ Q b})

noncomputable def joinParts (t : SplitParts P Q) : A ≃ B := by
  classical
  exact (Equiv.sumCompl P).symm.trans ((Equiv.sumCongr t.1 t.2).trans (Equiv.sumCompl Q))

theorem join_pos (t : SplitParts P Q) (a : A) (ha : P a) :
    joinParts P Q t a = (t.1 ⟨a,ha⟩).val := by
  classical
  simp [joinParts, Equiv.sumCompl_symm_apply_of_pos ha]

theorem join_neg (t : SplitParts P Q) (a : A) (ha : ¬P a) :
    joinParts P Q t a = (t.2 ⟨a,ha⟩).val := by
  classical
  simp [joinParts, Equiv.sumCompl_symm_apply_of_neg ha]

noncomputable def splitEquiv : SplitMap P Q ≃ SplitParts P Q where
  toFun e := ⟨e.val.subtypeEquiv e.property, e.val.subtypeEquiv fun a => not_congr (e.property a)⟩
  invFun t := ⟨joinParts P Q t, fun a => by
    by_cases ha : P a
    · rw [join_pos P Q t a ha]
      exact iff_of_true ha (t.1 ⟨a,ha⟩).property
    · rw [join_neg P Q t a ha]
      exact iff_of_false ha (t.2 ⟨a,ha⟩).property⟩
  left_inv e := by
    apply Subtype.ext
    apply Equiv.ext
    intro a
    by_cases ha : P a
    · exact join_pos P Q _ a ha
    · exact join_neg P Q _ a ha
  right_inv t := by
    apply Prod.ext
    · apply Equiv.ext
      intro ⟨a,ha⟩
      exact Subtype.ext (join_pos P Q t a ha)
    · apply Equiv.ext
      intro ⟨a,ha⟩
      exact Subtype.ext (join_neg P Q t a ha)
end

abbrev starts {n} {s : Finset (Fin n)} (p : Slots s) := p.2 = 0

def startsEquiv {n} (s : Finset (Fin n)) : {p : Slots s // starts p} ≃ ↥s where
  toFun p := p.val.1
  invFun l := ⟨⟨l,0⟩,rfl⟩
  left_inv := by rintro ⟨⟨l,i⟩,h⟩; exact Subtype.ext (congrArg (Sigma.mk l) h.symm)
  right_inv _ := rfl

noncomputable def frameParts {n} (s : Finset (Fin n)) :
    Frame s ≃ SplitParts (@starts n s) (· ∈ s) :=
  (Equiv.subtypeEquivRight (fun _ => forall_congr' fun _ => Iff.comm)).trans
    (splitEquiv _ _)

theorem card_fiber {n} (s : Finset (Fin n)) (hs : ∑ l ∈ s, (l.val + 1) = n) :
    Nat.card (Fiber s) = s.card.factorial * (n - s.card).factorial := by
  classical
  let P := @starts n s
  let Q := fun x : Fin n => x ∈ s
  have hP : Fintype.card (Subtype P) = s.card := (Fintype.card_congr (startsEquiv s)).trans (Fintype.card_coe s)
  have hT : Fintype.card (Slots s) = n := by
    simp only [Slots, Fintype.card_sigma, Fintype.card_fin]
    exact (Finset.sum_attach s (fun l : Fin n => l.val + 1)).trans hs
  have hnP : Fintype.card {a // ¬P a} = n - s.card := by
    rw [Fintype.card_subtype_compl, hT, hP]
  have hnQ : Fintype.card {a // ¬Q a} = n - s.card := by
    rw [Fintype.card_subtype_compl]
    simp [Q]
  let f := Fintype.equivOfCardEq (hnP.trans hnQ.symm)
  have eqCount := Nat.card_congr ((frameEquiv s).symm.trans (frameParts s))
  rw [eqCount, Nat.card_eq_fintype_card, Fintype.card_prod]
  rw [Fintype.card_equiv (startsEquiv s), Fintype.card_equiv f, hP, hnP]

end OMA.S_oeis_a364281

namespace OMA.S_oeis_a364281
open Finset Equiv.Perm

abbrev mass {n} (s : Finset (Fin n)) := ∑ l ∈ s, (l.val + 1)
abbrev Shape (n : ℕ) := {s : Finset (Fin n) // mass s = n}

noncomputable def marks {n} (σ : Equiv.Perm (Fin n)) := univ.filter (fun x : Fin n => x.val + 1 ∈ cycLens σ)

theorem marks_eq {n} {σ : Equiv.Perm (Fin n)} {s : Finset (Fin n)} (h : cycLens σ = sizeSet s) :
    marks σ = s := by
  ext x
  simp only [marks, mem_filter, mem_univ, true_and, h, sizeSet_mem]

theorem marks_lens {n} (σ : Equiv.Perm (Fin n)) : cycLens σ = sizeSet (marks σ) := by
  ext k
  constructor
  · intro hk
    obtain ⟨x, _, hx⟩ := mem_image.mp hk
    change orbitSize σ x = k at hx
    have hpos : 0 < orbitSize σ x := card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, SameCycle.refl σ x⟩⟩
    have hle : orbitSize σ x ≤ n := by
      simpa using (card_filter_le (univ : Finset (Fin n)) (σ.SameCycle x))
    let z : Fin n := ⟨k-1, by omega⟩
    have hz : z.val + 1 = k := by dsimp [z]; omega
    exact mem_image.mpr ⟨z, mem_filter.mpr ⟨mem_univ _, hz ▸ hk⟩, hz⟩
  · intro hk
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hk
    exact (mem_filter.mp hz).2

theorem mass_eq {n} {s : Finset (Fin n)} (σ : Fiber s) : mass s = n := by
  have h := Fintype.card_congr (encode σ).val
  simp only [Slots, Fintype.card_sigma, Fintype.card_fin] at h
  exact (Finset.sum_attach s (fun l : Fin n => l.val + 1)).symm.trans h

noncomputable def byShape (n : ℕ) :
    {σ : Equiv.Perm (Fin n) // valid σ} ≃ Σ s : Shape n, Fiber s.val where
  toFun σ := by
    let f : Fiber (marks σ.val) := ⟨σ.val, σ.property, marks_lens σ.val⟩
    exact ⟨⟨marks σ.val, mass_eq f⟩, f⟩
  invFun v := ⟨v.2.val, v.2.property.1⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨s,hs⟩, ⟨σ,hv,he⟩⟩
    obtain rfl := (marks_eq he).symm
    rfl

theorem a_eq_sum (n : ℕ) :
    a n = ∑ s : Shape n, s.val.card.factorial * (n - s.val.card).factorial := by
  classical
  have hv : a n = Fintype.card {σ : Equiv.Perm (Fin n) // valid σ} := by
    simp [a, Fintype.card_subtype]
  rw [hv, Fintype.card_congr (byShape n), Fintype.card_sigma]
  exact sum_congr rfl fun s _ => (Nat.card_eq_fintype_card.symm.trans (card_fiber s.val s.property))

end OMA.S_oeis_a364281

namespace OMA.S_oeis_a364281
open Finset

abbrev Raw (n k : ℕ) := {v : Fin k → Fin n // ∑ i, ((v i).val + 1) = n}
abbrev Good (n k : ℕ) := {v : Raw n k // Function.Injective v.val}
abbrev Layer (n k : ℕ) := {s : Shape n // s.val.card = k}
noncomputable abbrev orderCount (n k : ℕ) := Nat.card (Good n k)

theorem raw_sum {n k} (v : Raw n k) : (∑ i, (v.val i).val) + k = n := by
  simpa [sum_add_distrib] using v.property

noncomputable def rawEquiv {n k : ℕ} (h : k ≤ n) :
    Raw (n+1) (k+1) ≃ {v : Fin (k+1) → ℕ // ∑ i, v i = n-k} where
  toFun v := ⟨fun i => (v.val i).val, by
    change (∑ i : Fin (k+1), (v.val i).val) = n-k
    have ht : (∑ i : Fin (k+1), (v.val i).val) + (k+1) = n+1 := raw_sum v
    omega⟩
  invFun v := ⟨fun i => ⟨v.val i, by
    have hv := single_le_sum (f := v.val) (fun _ _ => Nat.zero_le _) (mem_univ i)
    rw [v.property] at hv
    omega⟩, by simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, v.property, Nat.cast_id]; omega⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem card_raw (n k : ℕ) : Nat.card (Raw (n+1) (k+1)) = n.choose k := by
  classical
  by_cases h : k ≤ n
  · let e := (rawEquiv h).trans (Sym.equivNatSumOfFintype (Fin (k+1)) (n-k)).symm
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Sym.card_sym_eq_choose, Fintype.card_fin]
    rw [show k + 1 + (n-k) - 1 = n by omega, Nat.choose_symm h]
  · have : IsEmpty (Raw (n+1) (k+1)) := ⟨fun v => by have := raw_sum v; omega⟩
    rw [Nat.card_of_isEmpty, Nat.choose_eq_zero_of_lt (by omega)]

noncomputable def imageOrder {n k} (g : Good n k) :
    Fin k ≃ ↥(univ.image g.val.val) :=
  Equiv.ofBijective (fun i => ⟨g.val.val i, mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩) <| by
    constructor
    · intro i j he
      exact g.property (congrArg Subtype.val he)
    · rintro ⟨x,hx⟩
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact ⟨i,rfl⟩

noncomputable def asLayer {n k} (g : Good n k) : Layer n k := by
  let s := univ.image g.val.val
  have hm : mass s = n := by
    change ∑ z ∈ univ.image g.val.val, (z.val+1) = n
    rw [sum_image (fun _ _ _ _ he => g.property he)]
    exact g.val.property
  exact ⟨⟨s,hm⟩, by simpa only [Fintype.card_coe, Fintype.card_fin] using (Fintype.card_congr (imageOrder g)).symm⟩

noncomputable def fromOrder {n k} (s : Layer n k) (e : Fin k ≃ ↥s.val.val) : Good n k := by
  refine ⟨⟨fun i => (e i).val, ?_⟩, Subtype.val_injective.comp e.injective⟩
  have hh := e.sum_comp (fun x : ↥s.val.val => x.val.val + 1)
  exact hh.trans ((Finset.sum_attach s.val.val (fun x : Fin n => x.val+1)).trans s.val.property)

private theorem order_ext {n k} {s t : Layer n k} (e : Fin k ≃ ↥s.val.val)
    (f : Fin k ≃ ↥t.val.val) (hs : s = t) (hh : ∀ i, (e i).val = (f i).val) :
    (⟨s,e⟩ : Σ a : Layer n k, Fin k ≃ ↥a.val.val) = ⟨t,f⟩ := by
  subst t
  exact congrArg (Sigma.mk s) (Equiv.ext (fun i => Subtype.ext (hh i)))

noncomputable def orderEquiv (n k) : Good n k ≃ Σ s : Layer n k, Fin k ≃ ↥s.val.val where
  toFun g := ⟨asLayer g,imageOrder g⟩
  invFun v := fromOrder v.1 v.2
  left_inv _ := rfl
  right_inv := by
    rintro ⟨s,e⟩
    have hs : asLayer (fromOrder s e) = s := by
      apply Subtype.ext
      apply Subtype.ext
      ext x
      change x ∈ univ.image (fun i => (e i).val) ↔ x ∈ s.val.val
      constructor
      · rintro hx
        obtain ⟨i,_,rfl⟩ := mem_image.mp hx
        exact (e i).property
      · intro hx
        obtain ⟨i,hi⟩ := e.surjective ⟨x,hx⟩
        exact mem_image.mpr ⟨i,mem_univ _,congrArg Subtype.val hi⟩
    exact order_ext _ _ hs (fun _ => rfl)

theorem orderCount_eq (n k) : orderCount n k = Nat.card (Layer n k) * k.factorial := by
  classical
  rw [orderCount, Nat.card_congr (orderEquiv n k), Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hc (s : Layer n k) : Fintype.card (Fin k ≃ ↥s.val.val) = k.factorial := by
    let e : Fin k ≃ ↥s.val.val := Fintype.equivOfCardEq (by simp [s.property])
    simpa using Fintype.card_equiv e
  simp [hc, Nat.card_eq_fintype_card]

end OMA.S_oeis_a364281

namespace OMA.S_oeis_a364281
open Finset

theorem shape_pos {n} (s : Shape (n+1)) : 0 < s.val.card := by
  by_contra! h
  have hz : s.val = ∅ := card_eq_zero.mp (by omega)
  have hh := s.property
  simp [mass,hz] at hh

theorem grouped_count (n) :
    a (n+1) = ∑ k ∈ range (n+1), orderCount (n+1) (k+1) * (n-k).factorial := by
  classical
  let S := Shape (n+1)
  let ix := fun s : S => s.val.card - 1
  have hx (s : S) : ix s < n+1 := by
    have hh : s.val.card ≤ n+1 := by simpa using s.val.card_le_univ
    have := shape_pos s
    dsimp [ix]
    omega
  let w := fun s : S => s.val.card.factorial * (n+1-s.val.card).factorial
  rw [a_eq_sum]
  change ∑ s : S, w s = _
  rw [← sum_fiberwise_of_maps_to (fun s (_ : s ∈ (univ : Finset S)) => mem_range.mpr (hx s)) w]
  apply sum_congr rfl
  intro k hk
  have hik (s : S) : ix s = k ↔ s.val.card = k+1 := by
    have := shape_pos s
    dsimp [ix]
    omega
  let t := univ.filter (fun s : S => ix s = k)
  have hc : t.card = Nat.card (Layer (n+1) (k+1)) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    apply congrArg Finset.card
    ext x
    simp [t,hik]
  calc
    ∑ s ∈ t, w s = ∑ _s ∈ t, (k+1).factorial * (n-k).factorial := by
      apply sum_congr rfl
      intro s hs
      have he := (hik s).mp (mem_filter.mp hs).2
      simp only [w, he, Nat.add_sub_add_right]
    _ = _ := by rw [orderCount_eq]; simp only [sum_const, nsmul_eq_mul, hc, Nat.mul_assoc, Nat.cast_id]

end OMA.S_oeis_a364281

namespace OMA.S_oeis_a364281
open Finset

abbrev Bad (N r : ℕ) := {v : Raw N r // ¬Function.Injective v.val}

theorem collision_inj {N r} (a b : Fin r) (hne : a ≠ b) :
    Function.Injective (fun v : {v : Raw N r // v.val a = v.val b} =>
      fun i : {i : Fin r // i ∉ ({a,b} : Finset (Fin r))} => v.val.val i) := by
  intro v w he
  have hrest (i : Fin r) (hi : i ∉ ({a,b} : Finset (Fin r))) :
      v.val.val i = w.val.val i := congrFun he ⟨i,hi⟩
  have hc : ∑ i ∈ ({a,b} : Finset (Fin r))ᶜ, (v.val.val i).val =
      ∑ i ∈ ({a,b} : Finset (Fin r))ᶜ, (w.val.val i).val := by
    apply sum_congr rfl
    exact fun i hi => congrArg Fin.val (hrest i (mem_compl.mp hi))
  have hv := sum_add_sum_compl ({a,b} : Finset (Fin r)) (fun i => (v.val.val i).val)
  have hw := sum_add_sum_compl ({a,b} : Finset (Fin r)) (fun i => (w.val.val i).val)
  have hv' := raw_sum v.val
  have hw' := raw_sum w.val
  simp only [sum_pair hne, v.property, w.property] at hv hw
  have hb : (v.val.val b).val = (w.val.val b).val := by omega
  apply Subtype.ext
  apply Subtype.ext
  funext i
  by_cases ha : i = a
  · subst i
    exact v.property.trans ((Fin.ext hb).trans w.property.symm)
  by_cases hb' : i = b
  · subst i
    exact Fin.ext hb
  exact hrest i (by simp [ha,hb'])

theorem card_collision {N r} (a b : Fin r) (hne : a ≠ b) :
    Nat.card {v : Raw N r // v.val a = v.val b} ≤ N ^ (r - 2) := by
  classical
  have h := Fintype.card_le_of_injective _ (collision_inj (N := N) a b hne)
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_fin] at h
  have hc : Fintype.card {i : Fin r // i ∈ ({a,b} : Finset (Fin r))} = 2 :=
    (Fintype.card_coe _).trans (Finset.card_pair hne)
  simpa only [Nat.card_eq_fintype_card, hc] using h

theorem bad_witness {N r} (v : Bad N r) :
    ∃ p : Fin r × Fin r, p.1 ≠ p.2 ∧ v.val.val p.1 = v.val.val p.2 := by
  have h := v.property
  simp only [Function.Injective, not_forall] at h
  obtain ⟨i,j,he,hne⟩ := h
  exact ⟨(i,j),hne,he⟩

theorem card_bad (N r) : Nat.card (Bad N r) ≤ r^2 * N^(r-2) := by
  classical
  let pair := {p : Fin r × Fin r // p.1 ≠ p.2}
  let C := fun p : pair => {v : Raw N r // v.val p.val.1 = v.val p.val.2}
  let enc (v : Bad N r) : Σ p : pair, C p :=
    ⟨⟨(bad_witness v).choose, (bad_witness v).choose_spec.1⟩,
      ⟨v.val, (bad_witness v).choose_spec.2⟩⟩
  have hin : Function.Injective enc := fun v w he =>
    Subtype.ext (congrArg (fun z : Σ p : pair, C p => z.2.val) he)
  have h := Fintype.card_le_of_injective enc hin
  rw [Fintype.card_sigma] at h
  calc
    Nat.card (Bad N r) = Fintype.card (Bad N r) := Nat.card_eq_fintype_card
    _ ≤ ∑ p : pair, Fintype.card (C p) := h
    _ ≤ ∑ _p : pair, N^(r-2) := sum_le_sum fun p _ => by
      exact Nat.card_eq_fintype_card (α := C p) ▸ card_collision p.val.1 p.val.2 p.property
    _ = Fintype.card pair * N^(r-2) := by simp
    _ ≤ r^2 * N^(r-2) := Nat.mul_le_mul_right _ (by
      simpa [sq, pair] using Fintype.card_subtype_le (fun p : Fin r × Fin r => p.1 ≠ p.2))

theorem good_add_bad (N r) : orderCount N r + Nat.card (Bad N r) = Nat.card (Raw N r) := by
  classical
  simpa only [orderCount, Nat.card_eq_fintype_card, Fintype.card_sum] using
    Fintype.card_congr (Equiv.sumCompl (fun v : Raw N r => Function.Injective v.val))

end OMA.S_oeis_a364281

namespace OMA.S_oeis_a364281
open Finset Filter Topology Asymptotics

noncomputable def fraction (n k : ℕ) : ℝ := (orderCount (n+1) (k+1) : ℝ) / (n.choose k : ℝ)

theorem good_le (n k) : orderCount (n+1) (k+1) ≤ n.choose k := by
  have h := good_add_bad (n+1) (k+1)
  rw [card_raw] at h
  omega

theorem fraction_bounds (n k) : 0 ≤ fraction n k ∧ fraction n k ≤ 1 := by
  unfold fraction
  constructor
  · positivity
  · by_cases h : k ≤ n
    · apply (div_le_one (by exact_mod_cast Nat.choose_pos h)).mpr
      exact_mod_cast good_le n k
    · simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge h)]

theorem collision_scale (j : ℕ) :
    Tendsto (fun n : ℕ => (((n : ℝ)+1)^j) / (n.choose (j+1) : ℝ)) atTop (𝓝 0) := by
  let c := ((j+1).factorial : ℝ)
  have hcp : 0 < c := by dsimp [c]; positivity
  have hc : Tendsto (fun n : ℕ => (n.choose (j+1) : ℝ) / ((n : ℝ)^(j+1) / c)) atTop (𝓝 1) := by
    apply (isEquivalent_iff_tendsto_one ?_).mp (isEquivalent_choose (j+1))
    filter_upwards [eventually_ge_atTop 1] with n hn
    change (n : ℝ)^(j+1) / c ≠ 0
    positivity
  have hn := tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hx : Tendsto (fun n : ℕ => (1 + (n : ℝ)⁻¹)^j * (n : ℝ)⁻¹ * c /
      ((n.choose (j+1) : ℝ) / ((n : ℝ)^(j+1) / c))) atTop (𝓝 0) := by
    simpa [Pi.div_def] using (((((tendsto_const_nhds (x := (1:ℝ))).add hn).pow j).mul hn).mul_const c).div hc one_ne_zero
  apply hx.congr'
  filter_upwards [eventually_ge_atTop (j+1)] with n hn
  have hpos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hch : (0:ℝ) < n.choose (j+1) := by exact_mod_cast Nat.choose_pos hn
  rw [show 1 + (n:ℝ)⁻¹ = ((n:ℝ)+1)/n by field_simp, div_pow, pow_succ]
  field_simp

theorem fraction_lim (k) : Tendsto (fun n => fraction n k) atTop (𝓝 1) := by
  cases k with
  | zero =>
    apply tendsto_const_nhds.congr
    intro n
    have h := good_add_bad (n+1) 1
    have : IsEmpty (Bad (n+1) 1) :=
      ⟨fun v => v.property (fun i j _ => Subsingleton.elim i j)⟩
    rw [card_raw, Nat.card_of_isEmpty, add_zero, Nat.choose_zero_right] at h
    unfold fraction
    rw [h, Nat.choose_zero_right]
    norm_num
  | succ j =>
    let bad := fun n => (Nat.card (Bad (n+1) (j+2)) : ℝ)
    have hbad : Tendsto (fun n : ℕ => bad n / (n.choose (j+1):ℝ)) atTop (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun _ => (0:ℝ)) tendsto_const_nhds
        (h := fun n : ℕ => ((j+2:ℕ):ℝ)^2 * (((n:ℝ)+1)^j / (n.choose (j+1):ℝ)))
      · simpa using (collision_scale j).const_mul (((j+2:ℕ):ℝ)^2)
      · intro n; dsimp [bad]; positivity
      · intro n
        dsimp only
        rw [← mul_div_assoc]
        apply div_le_div_of_nonneg_right _ (by positivity)
        have h := card_bad (n+1) (j+2)
        simp only [Nat.add_sub_cancel] at h
        dsimp [bad]
        exact_mod_cast h
    have hf := (tendsto_const_nhds (x := (1:ℝ))).sub hbad
    apply (show Tendsto _ _ (𝓝 (1:ℝ)) from by simpa using hf).congr'
    filter_upwards [eventually_ge_atTop (j+1)] with n hn
    have hpos : (0:ℝ) < n.choose (j+1) := by exact_mod_cast Nat.choose_pos hn
    have h := good_add_bad (n+1) (j+2)
    rw [card_raw] at h
    change 1 - bad n / _ = fraction n (j+1)
    unfold fraction
    field_simp
    dsimp [bad]
    have hreal : (orderCount (n+1) (j+2) : ℝ) + (Nat.card (Bad (n+1) (j+2)) : ℝ) = (n.choose (j+1) : ℝ) := by exact_mod_cast h
    linarith

end OMA.S_oeis_a364281

namespace OMA.S_oeis_a364281
open Filter Topology Finset

noncomputable def summand (n k : ℕ) : ℝ := fraction n k / k.factorial

theorem normalized_count (n) : (a (n+1) : ℝ) / n.factorial = ∑' k, summand n k := by
  rw [tsum_eq_sum (s := range (n+1)) (fun k hk => by
    have hl : n < k := by have := mem_range.not.mp hk; omega
    simp only [summand, fraction, Nat.choose_eq_zero_of_lt hl, Nat.cast_zero, div_zero, zero_div])]
  rw [grouped_count, Nat.cast_sum, sum_div]
  apply sum_congr rfl
  intro k hk
  have hkn : k ≤ n := by have := mem_range.mp hk; omega
  have hmul := Nat.choose_mul_factorial_mul_factorial hkn
  have hchoose : (0:ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hkn
  have hfac : (0:ℝ) < k.factorial := by positivity
  simp only [summand, fraction, Nat.cast_mul]
  have he : (n.choose k : ℝ) * k.factorial * (n-k).factorial = n.factorial := by exact_mod_cast hmul
  rw [← he]
  field_simp

theorem normalized_lim : Tendsto (fun n : ℕ => (a (n+1) : ℝ) / n.factorial) atTop (𝓝 (Real.exp 1)) := by
  let b := fun k : ℕ => 1 / (k.factorial : ℝ)
  have hs : Summable b := by simpa [b] using Real.summable_pow_div_factorial 1
  have hv (k : ℕ) : Tendsto (fun n => summand n k) atTop (𝓝 (b k)) :=
    (fraction_lim k).div_const _
  have hb : ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, ‖summand n k‖ ≤ b k := Filter.Eventually.of_forall <|
    fun n k => by
      unfold summand
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (fraction_bounds n k).1 (by positivity))]
      exact div_le_div_of_nonneg_right (fraction_bounds n k).2 (by positivity)
  have hh := tendsto_tsum_of_dominated_convergence hs hv hb
  have he : (∑' k, b k) = Real.exp 1 := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    simp [b]
  rw [← he]
  simpa only [normalized_count] using hh

theorem ratio_lim :
    Tendsto (fun n : ℕ => (a n : ℝ) / (Real.exp 1 * ((n-1).factorial : ℝ))) atTop (𝓝 1) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have hh := normalized_lim.div_const (Real.exp 1)
  simpa only [Nat.add_sub_cancel, div_div, mul_comm (Nat.factorial _ : ℝ) (Real.exp 1),
    div_self (Real.exp_ne_zero 1)] using hh

end OMA.S_oeis_a364281

theorem OMA.solution : type_of% @OMA.S_oeis_a364281.main :=
  OMA.S_oeis_a364281.ratio_lim
