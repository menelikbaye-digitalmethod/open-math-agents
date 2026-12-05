import OMAStatements.S_mo_363137

/-!
Order the assignments of unmarked elements to the marked elements lexicographically.
At the first differing coordinate, changing just that coordinate gives an earlier
partition. The two affected parts can be merged in any common coarsening.
-/

namespace MO363137

open Finset OMA.S_mo_363137

noncomputable section

private abbrev Partition (n : ℕ) := Finpartition (univ : Finset (Fin n))

/-- Refinement is containment of the corresponding equivalence relations. -/
private theorem le_iff_part_eq {n : ℕ} {P Q : Partition n} :
    P ≤ Q ↔ ∀ x y, P.part x = P.part y → Q.part x = Q.part y := by
  constructor
  · intro h x y hxy
    obtain ⟨t, ht, hxt⟩ := h (P.part_mem.mpr (mem_univ x))
    have hx := Q.part_eq_of_mem ht (hxt (P.mem_part (mem_univ x)))
    have hyt : y ∈ t := hxt (hxy.symm ▸ P.mem_part (mem_univ y))
    exact hx.trans (Q.part_eq_of_mem ht hyt).symm
  · intro h p hp
    obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts hp
    refine ⟨Q.part x, Q.part_mem.mpr (mem_univ x), ?_⟩
    intro y hy
    apply (Q.mem_part_iff_part_eq_part (mem_univ y) (mem_univ x)).mpr
    exact h y x ((P.part_eq_of_mem hp hy).trans (P.part_eq_of_mem hp hx).symm)

private abbrev fiberDec {n : ℕ} (f : Fin n → Fin n) : DecidableRel (Setoid.ker f).r :=
  fun x y => inferInstanceAs (Decidable (f x = f y))

private def fibers {n : ℕ} (f : Fin n → Fin n) : Partition n := by
  letI : DecidableRel (Setoid.ker f).r := fiberDec f
  exact Finpartition.ofSetoid (Setoid.ker f)

private theorem mem_part_fibers {n : ℕ} (f : Fin n → Fin n) (x y : Fin n) :
    y ∈ (fibers f).part x ↔ f x = f y := by
  let : DecidableRel (Setoid.ker f).r := fiberDec f
  unfold fibers
  exact Finpartition.mem_part_ofSetoid_iff_rel (s := Setoid.ker f)

private theorem part_eq_fibers {n : ℕ} (f : Fin n → Fin n) (x y : Fin n) :
    (fibers f).part x = (fibers f).part y ↔ f x = f y :=
  ((fibers f).mem_part_iff_part_eq_part (mem_univ x) (mem_univ y)).symm.trans
    ((mem_part_fibers f y x).trans eq_comm)

private theorem fibers_le {n : ℕ} (f : Fin n → Fin n) (P : Partition n) :
    fibers f ≤ P ↔ ∀ x y, f x = f y → P.part x = P.part y := by
  simp only [le_iff_part_eq, part_eq_fibers]

private abbrev Outside {n : ℕ} (B : Finset (Fin n)) := {x : Fin n // x ∉ B}
private abbrev Anchor {n : ℕ} (B : Finset (Fin n)) := {x : Fin n // x ∈ B}
private abbrev Assign {n : ℕ} (B : Finset (Fin n)) := Outside B → Anchor B

private def full {n : ℕ} (B : Finset (Fin n)) (f : Assign B) (x : Fin n) : Fin n :=
  if h : x ∈ B then x else (f ⟨x, h⟩).val

private theorem full_anchor {n : ℕ} (B : Finset (Fin n)) (f : Assign B) (x : Anchor B) :
    full B f x = x := by
  simp [full, x.property]

private theorem full_outside {n : ℕ} (B : Finset (Fin n)) (f : Assign B) (x : Outside B) :
    full B f x = f x := by
  simp [full, x.property]

private theorem full_mem {n : ℕ} (B : Finset (Fin n)) (f : Assign B) (x : Fin n) :
    full B f x ∈ B := by
  by_cases h : x ∈ B
  · exact (full_anchor B f ⟨x, h⟩).symm ▸ h
  · rw [full_outside B f ⟨x, h⟩]
    exact (f ⟨x, h⟩).property

private def assigned {n : ℕ} (B : Finset (Fin n)) (f : Assign B) : Partition n :=
  fibers (full B f)

private theorem assigned_separates {n : ℕ} (B : Finset (Fin n)) (f : Assign B) :
    Separates B (assigned B f) := by
  intro p hp
  obtain ⟨x, hx⟩ := (assigned B f).nonempty_of_mem_parts hp
  rw [← (assigned B f).part_eq_of_mem hp hx]
  apply Finset.card_eq_one.mpr
  refine ⟨full B f x, ?_⟩
  ext y
  apply Iff.trans Finset.mem_inter
  rw [Finset.mem_singleton]
  change (y ∈ (fibers (full B f)).part x ∧ y ∈ B) ↔ _
  rw [mem_part_fibers]
  constructor
  · rintro ⟨hf, hy⟩
    rw [full_anchor B f ⟨y, hy⟩] at hf
    exact hf.symm
  · rintro rfl
    have hm := full_mem B f x
    exact ⟨(full_anchor B f ⟨full B f x, hm⟩).symm, hm⟩

private theorem assigned_injective {n : ℕ} (B : Finset (Fin n)) :
    Function.Injective (assigned B) := by
  intro f g h
  funext x
  apply Subtype.ext
  let y : Anchor B := f x
  have hy : y.val ∈ (assigned B f).part x.val :=
    (mem_part_fibers _ _ _).mpr ((full_outside B f x).trans (full_anchor B f y).symm)
  rw [h] at hy
  have hg := (mem_part_fibers (full B g) x.val y.val).mp hy
  rw [full_outside B g x, full_anchor B g y] at hg
  exact hg.symm

private theorem assigned_surjective {n : ℕ} (B : Finset (Fin n)) (P : Partition n)
    (hP : Separates B P) : ∃ f, assigned B f = P := by
  classical
  have hs (x : Fin n) : ∃ y, P.part x ∩ B = {y} :=
    Finset.card_eq_one.mp (hP _ (P.part_mem.mpr (mem_univ x)))
  choose b hb using hs
  have hbm (x : Fin n) : b x ∈ P.part x ∧ b x ∈ B := by
    apply Finset.mem_inter.mp
    rw [hb]
    exact Finset.mem_singleton_self _
  have hone (x y : Fin n) (hy : y ∈ P.part x) (hyB : y ∈ B) : y = b x := by
    have hm := Finset.mem_inter.mpr ⟨hy, hyB⟩
    rw [hb] at hm
    exact Finset.mem_singleton.mp hm
  have hrel (x y : Fin n) : P.part x = P.part y ↔ b x = b y := by
    constructor
    · intro h
      exact hone y (b x) (h ▸ (hbm x).1) (hbm x).2
    · intro h
      exact P.eq_of_mem_parts (P.part_mem.mpr (mem_univ x)) (P.part_mem.mpr (mem_univ y))
        (hbm x).1 (h.symm ▸ (hbm y).1)
  let f : Assign B := fun x => ⟨b x, (hbm x).2⟩
  have hf (x : Fin n) : full B f x = b x := by
    by_cases hx : x ∈ B
    · rw [full_anchor B f ⟨x, hx⟩]
      exact hone x x (P.mem_part (mem_univ x)) hx
    · exact full_outside B f ⟨x, hx⟩
  refine ⟨f, le_antisymm ?_ ?_⟩
  · apply (fibers_le _ _).mpr
    intro x y h
    rw [hf, hf] at h
    exact (hrel x y).mpr h
  · apply le_iff_part_eq.mpr
    intro x y h
    apply (part_eq_fibers (full B f) x y).mpr
    rw [hf, hf]
    exact (hrel x y).mp h

private def collapse {n : ℕ} (a b x : Fin n) : Fin n := if x = b then a else x

private theorem collapse_cases {n : ℕ} {a b c d : Fin n}
    (h : collapse a b c = collapse a b d) :
    c = d ∨ (c = a ∧ d = b) ∨ (c = b ∧ d = a) := by
  by_cases hc : c = b <;> by_cases hd : d = b <;> simp_all [collapse, eq_comm]

private theorem collapse_same {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    collapse a b a = collapse a b b := by
  simp [collapse, hab]

/-- The coarsenings of the merge are exactly those which put its two anchors together. -/
private theorem merge_le {n : ℕ} (f : Fin n → Fin n) {a b : Fin n}
    (ha : f a = a) (hb : f b = b) (hab : a ≠ b) (Q : Partition n) :
    fibers (collapse a b ∘ f) ≤ Q ↔ fibers f ≤ Q ∧ Q.part a = Q.part b := by
  simp only [fibers_le, Function.comp_apply]
  constructor
  · intro h
    refine ⟨fun x y hxy => h x y (congrArg (collapse a b) hxy), h a b ?_⟩
    rw [ha, hb]
    exact collapse_same hab
  · rintro ⟨h, hQ⟩ x y hxy
    rcases collapse_cases hxy with he | ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact h x y he
    · exact (h x a (hx.trans ha.symm)).trans (hQ.trans (h y b (hy.trans hb.symm)).symm)
    · exact (h x b (hx.trans hb.symm)).trans (hQ.symm.trans (h y a (hy.trans ha.symm)).symm)

private theorem merge_covBy {n : ℕ} (f : Fin n → Fin n) {a b : Fin n}
    (ha : f a = a) (hb : f b = b) (hab : a ≠ b) :
    fibers f ⋖ fibers (collapse a b ∘ f) := by
  have hle : fibers f ≤ fibers (collapse a b ∘ f) := by
    apply (fibers_le _ _).mpr
    intro x y h
    exact (part_eq_fibers _ _ _).mpr (congrArg (collapse a b) h)
  have hnot : ¬ fibers (collapse a b ∘ f) ≤ fibers f := by
    intro h
    have he := ((merge_le f ha hb hab _).mp h).2
    exact hab (ha.symm.trans (((part_eq_fibers f a b).mp he).trans hb))
  refine ⟨lt_of_le_not_ge hle hnot, ?_⟩
  intro Q hQ hT
  have hAnch : Q.part a = Q.part b := by
    by_contra hne
    apply hQ.not_ge
    apply le_iff_part_eq.mpr
    intro x y h
    have hc := (part_eq_fibers _ x y).mp (le_iff_part_eq.mp hT.le x y h)
    have hKeep := (fibers_le f Q).mp hQ.le
    apply (part_eq_fibers f x y).mpr
    rcases collapse_cases hc with he | ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact he
    · exact False.elim (hne ((hKeep x a (hx.trans ha.symm)).symm.trans
        (h.trans (hKeep y b (hy.trans hb.symm)))))
    · exact False.elim (hne ((hKeep y a (hy.trans ha.symm)).symm.trans
        (h.symm.trans (hKeep x b (hx.trans hb.symm)))))
  exact hT.not_ge ((merge_le f ha hb hab Q).mpr ⟨hQ.le, hAnch⟩)

private theorem collapse_update {n : ℕ} {B : Finset (Fin n)} (f : Assign B)
    (x : Outside B) (a : Anchor B) (hab : a.val ≠ (f x).val) :
    collapse a.val (f x).val ∘ full B (Function.update f x a) =
      collapse a.val (f x).val ∘ full B f := by
  funext y
  change collapse a.val (f x).val (full B (Function.update f x a) y) =
    collapse a.val (f x).val (full B f y)
  by_cases hy : y ∈ B
  · rw [full_anchor B (Function.update f x a) ⟨y, hy⟩, full_anchor B f ⟨y, hy⟩]
  · rw [full_outside B (Function.update f x a) ⟨y, hy⟩, full_outside B f ⟨y, hy⟩]
    by_cases hyx : (⟨y, hy⟩ : Outside B) = x
    · rw [hyx, Function.update_self]
      exact collapse_same hab
    · rw [Function.update_of_ne hyx]

theorem order_exists (n : ℕ) (B : Finset (Fin n)) :
    ∃ (t : ℕ) (σ : Fin t → Partition n),
      Function.Injective σ ∧ (∀ P, Separates B P ↔ ∃ i, σ i = P) ∧
      ∀ i k : Fin t, i < k → ∀ τ : Partition n,
        σ i < τ → σ k < τ → ∃ j < k, ∃ χ, σ j ⋖ χ ∧ σ k ⋖ χ ∧ χ ≤ τ := by
  classical
  let : Fintype (Lex (Assign B)) := Fintype.ofEquiv (Assign B) toLex
  let t := Fintype.card (Lex (Assign B))
  let e : Fin t ≃o Lex (Assign B) := Fintype.orderIsoFinOfCardEq _ rfl
  let σ (i : Fin t) := assigned B (ofLex (e i))
  refine ⟨t, σ, ?_, ?_, ?_⟩
  · intro i j hij
    exact e.injective (ofLex.injective (assigned_injective B hij))
  · intro P
    constructor
    · intro hP
      obtain ⟨f, hf⟩ := assigned_surjective B P hP
      exact ⟨e.symm (toLex f), by simpa [σ] using hf⟩
    · rintro ⟨i, rfl⟩
      exact assigned_separates B _
  · intro i k hik τ hiτ hkτ
    let f := ofLex (e i)
    let g := ofLex (e k)
    have hlex : e i < e k := e.strictMono hik
    obtain ⟨x, -, hx⟩ := hlex
    change f x < g x at hx
    let a := f x
    let b := g x
    have hab : a.val ≠ b.val := fun h => hx.ne (Subtype.ext h)
    let g' : Assign B := Function.update g x a
    let j := e.symm (toLex g')
    have hj : j < k := by
      apply e.lt_iff_lt.mp
      change e (e.symm (toLex g')) < e k
      rw [e.apply_symm_apply]
      exact Pi.toLex_update_lt_self_iff.mpr hx
    have hjg : σ j = assigned B g' := by
      simp [σ, j]
    let χ := fibers (collapse a.val b.val ∘ full B g)
    have hχ : χ = fibers (collapse a.val b.val ∘ full B g') :=
      congrArg fibers (collapse_update g x a hab).symm
    refine ⟨j, hj, χ, ?_, ?_, ?_⟩
    · rw [hjg, hχ]
      exact merge_covBy (full B g') (full_anchor B g' a) (full_anchor B g' b) hab
    · exact merge_covBy (full B g) (full_anchor B g a) (full_anchor B g b) hab
    · apply (merge_le (full B g) (full_anchor B g a) (full_anchor B g b) hab τ).mpr
      refine ⟨hkτ.le, ?_⟩
      have hxA := ((fibers_le (full B f) τ).mp hiτ.le) x.val a.val
        ((full_outside B f x).trans (full_anchor B f a).symm)
      have hxB := ((fibers_le (full B g) τ).mp hkτ.le) x.val b.val
        ((full_outside B g x).trans (full_anchor B g b).symm)
      exact hxA.symm.trans hxB

end

end MO363137

theorem OMA.solution : type_of% @OMA.S_mo_363137.main := by
  intro n B _
  exact MO363137.order_exists n B
