import OMAStatements.S_mo_513565
import Mathlib

/-!
# Counterexample to Conjecture 0 on minimal upper bounds

The cube on three blocks of six bits is extended by a minimal element for
 each block. The cardinal bounds use a half-cube injection and two local
 covers of the matching graph.
-/

namespace PosetUpperBounds

open Finset

private abbrev Bit := Fin 3 × Fin 6
private abbrev Small := Finset (Fin 6)
private abbrev Cube := Finset Bit
private def P := Sum Cube (Fin 3)

private instance : Fintype P := inferInstanceAs (Fintype (Sum Cube (Fin 3)))
private instance : DecidableEq P := inferInstanceAs (DecidableEq (Sum Cube (Fin 3)))

private def slice (x : Cube) (i : Fin 3) : Small := univ.filter fun j => (i,j) ∈ x

@[simp] private theorem mem_slice (x : Cube) (i : Fin 3) (j : Fin 6) :
    j ∈ slice x i ↔ (i,j) ∈ x := by simp [slice]

private theorem slice_mono {x y : Cube} (h : x ⊆ y) (i : Fin 3) : slice x i ⊆ slice y i := by
  intro j hj
  simp only [mem_slice] at hj ⊢
  exact h hj

private def rel : P → P → Prop
  | .inl x, .inl y => x ⊆ y
  | .inr i, .inl y => 4 ≤ (slice y i).card
  | .inl _, .inr _ => False
  | .inr i, .inr j => i = j

private instance poset : PartialOrder P where
  le := rel
  lt a b := rel a b ∧ ¬ rel b a
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_refl := by intro a; cases a <;> simp [rel]
  le_trans := by
    intro a b c hab hbc
    cases a <;> cases b <;> cases c <;> simp only [rel] at hab hbc ⊢
    · exact hab.trans hbc
    · exact hab.trans (card_le_card (slice_mono hbc _))
    · simpa only [hab] using hbc
    · exact hab.trans hbc
  le_antisymm := by
    intro a b hab hba
    cases a <;> cases b <;> simp only [rel] at hab hba
    · exact congrArg Sum.inl (Subset.antisymm hab hba)
    · exact congrArg Sum.inr hab

private theorem greatest : ∃ t : P, ∀ p, p ≤ t := by
  refine ⟨Sum.inl univ, ?_⟩
  intro p
  cases p with
  | inl m => exact subset_univ m
  | inr i =>
      change 4 ≤ (slice univ i).card
      simp [slice]

private def localLeft (b : Small) : Finset Small := univ.filter fun x => 5 ≤ x.card ∧ b ⊆ x
private def localRight (b : Small) : Finset Small := univ.filter fun y => (b ∪ y).card = 4
private def localHigh : Finset Small := univ.filter fun x => 4 ≤ x.card

private theorem local_left_bound (b : Small) : (localLeft b).card ≤ 7 := by
  let high : Finset Small := univ.filter fun x => 5 ≤ x.card
  have hsub : localLeft b ⊆ high := fun _ hx =>
    mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.1⟩
  exact (card_le_card hsub).trans (show high.card ≤ 7 by decide)

private theorem local_right_bound (b : Small) : (localRight b).card ≤ 24 := by
  classical
  by_cases hb : b.card ≤ 4
  · let A := b.powerset
    let B := ((univ : Small) \ b).powersetCard (4 - b.card)
    let f (y : localRight b) : A × B := by
      have hy : (b ∪ y.val).card = 4 := (mem_filter.mp y.2).2
      refine ⟨⟨y.val ∩ b, mem_powerset.mpr inter_subset_right⟩,
        ⟨y.val \ b, mem_powersetCard.mpr ⟨?_, ?_⟩⟩⟩
      · intro a ha
        exact mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp ha).2⟩
      · have hc := card_sdiff_add_card y.val b
        rw [union_comm, hy] at hc
        omega
    have hf : Function.Injective f := by
      intro x y h
      apply Subtype.ext
      have h₁ : x.val ∩ b = y.val ∩ b := congrArg (fun p : A × B => p.1.val) h
      have h₂ : x.val \ b = y.val \ b := congrArg (fun p : A × B => p.2.val) h
      rw [← sdiff_union_inter x.val b, ← sdiff_union_inter y.val b, h₁, h₂]
    have hcard := Fintype.card_le_of_injective f hf
    have hc : ((univ : Small) \ b).card = 6 - b.card := by
      rw [card_sdiff_of_subset (subset_univ b), card_univ, Fintype.card_fin]
    have hn : (localRight b).card ≤ 2 ^ b.card * (6 - b.card).choose (4 - b.card) := by
      simpa only [Fintype.card_prod, Fintype.card_coe, A, B, card_powerset, card_powersetCard, hc] using hcard
    refine hn.trans ?_
    have htab : ∀ k : Fin 5, 2 ^ k.val * (6 - k.val).choose (4 - k.val) ≤ 24 := by decide
    exact htab ⟨b.card, Nat.lt_succ_of_le hb⟩
  · have he : localRight b = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      have hy' : (b ∪ y).card = 4 := (mem_filter.mp hy).2
      exact hb (hy' ▸ card_le_card (subset_union_left : b ⊆ b ∪ y))
    simp [he]

private theorem local_cover_bound (b : Small) :
    (localLeft b).card + (localRight b).card ≤ 31 := by
  exact Nat.add_le_add (local_left_bound b) (local_right_bound b)

private theorem high_count : localHigh.card = 22 := by decide

end PosetUpperBounds

namespace PosetUpperBounds

open Finset OMA.S_mo_513565
private abbrev L : Cube → P := Sum.inl
private abbrev E : Fin 3 → P := Sum.inr

private theorem upper_symm {a b u : P} (h : u ∈ U a b) : u ∈ U b a :=
  ⟨h.2.1, h.1, fun w hw₁ hw₂ hw => h.2.2 w hw₂ hw₁ hw⟩

private theorem upper_lattice {a b : Cube} {u : P} (h : u ∈ U (L a) (L b)) :
    u = L (a ∪ b) := by
  cases u with
  | inr i => exact (show False from h.1).elim
  | inl w =>
    have h₁ : a ⊆ w := h.1
    have h₂ : b ⊆ w := h.2.1
    exact (h.2.2 (L (a ∪ b)) subset_union_left subset_union_right (union_subset h₁ h₂)).symm

private theorem upper_has_cube {a : P} {b : Cube} {u : P} (h : u ∈ U a (L b)) :
    ∃ v : Cube, u = L v := by
  cases u with
  | inl v => exact ⟨v, rfl⟩
  | inr i => exact (show False from h.2.1).elim

private theorem upper_self_atom {i : Fin 3} {u : P} (h : u ∈ U (E i) (E i)) :
    u = E i := (h.2.2 _ le_rfl le_rfl h.1).symm

private theorem slice_erase_same (u : Cube) (i : Fin 3) (j : Fin 6) :
    slice (u.erase (i,j)) i = (slice u i).erase j := by
  ext k
  simp only [mem_slice, mem_erase]
  constructor
  · rintro ⟨hne, hm⟩
    exact ⟨fun he => hne (congrArg (Prod.mk i) he), hm⟩
  · rintro ⟨hne, hm⟩
    exact ⟨fun he => hne (congrArg Prod.snd he), hm⟩

private theorem slice_erase_other (u : Cube) (a : Bit) (i : Fin 3) (h : a.1 ≠ i) :
    slice (u.erase a) i = slice u i := by
  ext j
  have he : (i,j) ≠ a := by intro h'; exact h (congrArg Prod.fst h').symm
  simp only [mem_slice, mem_erase]
  exact ⟨And.right, fun hx => ⟨he,hx⟩⟩

private theorem erase_contradiction {a b : P} {u : Cube} {p : Bit} (h : L u ∈ U a b)
    (hp : p ∈ u) (ha : a ≤ L (u.erase p)) (hb : b ≤ L (u.erase p)) : False := by
  have he : u.erase p = u := Sum.inl.inj (h.2.2 _ ha hb (erase_subset _ _))
  exact notMem_erase p u (he.symm ▸ hp)

private theorem upper_preserves_outside {i : Fin 3} {x u : Cube} {p : Bit}
    (h : L u ∈ U (E i) (L x)) (hp : p ∈ u) (hpi : p.1 ≠ i) : p ∈ x := by
  by_contra hx
  have ha : E i ≤ L (u.erase p) := by
    change 4 ≤ (slice (u.erase p) i).card
    rw [slice_erase_other _ _ _ hpi]
    exact h.1
  have hb : L x ≤ L (u.erase p) := by
    intro a ha
    exact mem_erase.mpr ⟨fun he => hx (he ▸ ha), (show x ⊆ u from h.2.1) ha⟩
  exact erase_contradiction h hp ha hb

private theorem upper_fills {i : Fin 3} {x u : Cube} (h : L u ∈ U (E i) (L x)) :
    (slice u i).card = max 4 (slice x i).card := by
  have hsub : x ⊆ u := h.2.1
  have hl : max 4 (slice x i).card ≤ (slice u i).card := max_le h.1 (card_le_card (slice_mono hsub i))
  apply le_antisymm _ hl
  by_contra! hn
  have hlt : (slice x i).card < (slice u i).card := (le_max_right _ _).trans_lt hn
  obtain ⟨j, hj, hj'⟩ := exists_mem_notMem_of_card_lt_card hlt
  have hju : (i,j) ∈ u := (mem_slice _ _ _).mp hj
  have hjx : (i,j) ∉ x := fun hh => hj' ((mem_slice _ _ _).2 hh)
  apply erase_contradiction h hju
  · change 4 ≤ (slice (u.erase (i,j)) i).card
    rw [slice_erase_same, card_erase_of_mem hj]
    have h4 : 4 ≤ max 4 (slice x i).card := le_max_left _ _
    omega
  · intro p hp
    exact mem_erase.mpr ⟨fun he => hjx (he ▸ hp), hsub hp⟩

private theorem upper_already_filled {i : Fin 3} {x u : Cube} (h : L u ∈ U (E i) (L x))
    (hx : 4 ≤ (slice x i).card) : u = x := by
  exact (Sum.inl.inj (h.2.2 (L x) hx le_rfl h.2.1)).symm

end PosetUpperBounds

namespace PosetUpperBounds

open Finset

private theorem cover_count {α β : Type} [DecidableEq α] [DecidableEq β] {m : ℕ}
    (x : Fin m → α) (y : Fin m → β) (hx : Function.Injective x) (hy : Function.Injective y)
    (A : Finset α) (B : Finset β) (h : ∀ i, x i ∈ A ∨ y i ∈ B) : m ≤ A.card+B.card := by
  let f (i : Fin m) : A ⊕ B :=
    if hA : x i ∈ A then .inl ⟨x i,hA⟩ else .inr ⟨y i,(h i).resolve_left hA⟩
  have hinj : Function.Injective f := by
    intro i j h
    unfold f at h
    split_ifs at h with hi hj
    · exact hx (congrArg Subtype.val (Sum.inl.inj h))
    · exact hy (congrArg Subtype.val (Sum.inr.inj h))
  simpa only [Fintype.card_fin, Fintype.card_sum, Fintype.card_coe] using Fintype.card_le_of_injective f hinj

private def outsideType (i : Fin 3) := {p : Bit // p.1 ≠ i}
private instance (i : Fin 3) : Fintype (outsideType i) := inferInstanceAs (Fintype {p : Bit // p.1 ≠ i})
private instance (i : Fin 3) : DecidableEq (outsideType i) := inferInstanceAs (DecidableEq {p : Bit // p.1 ≠ i})

private theorem outside_size (i : Fin 3) : Fintype.card (outsideType i) = 12 := by
  fin_cases i <;> decide

private def outsideView (i : Fin 3) (x : Cube) : Finset (outsideType i) :=
  x.subtype (fun p : Bit => p.1 ≠ i)

private theorem slice_outside_injective {i : Fin 3} {x y : Cube}
    (hs : slice x i = slice y i) (ho : outsideView i x = outsideView i y) : x=y := by
  ext p
  by_cases hp : p.1=i
  · obtain ⟨a,b⟩ := p
    change a=i at hp
    subst a
    simpa only [mem_slice] using Finset.ext_iff.mp hs b
  · have hh := Finset.ext_iff.mp ho (⟨p,hp⟩ : outsideType i)
    exact Finset.mem_subtype.symm.trans (hh.trans Finset.mem_subtype)

private def cubeAt (i : Fin 3) (A : Finset Small) : Finset Cube :=
  univ.filter fun x => slice x i ∈ A

@[simp] private theorem mem_cubeAt (i : Fin 3) (A : Finset Small) (x : Cube) :
    x ∈ cubeAt i A ↔ slice x i ∈ A := by simp [cubeAt]

private theorem cubeAt_count (i : Fin 3) (A : Finset Small) : (cubeAt i A).card ≤ A.card*4096 := by
  let f (x : cubeAt i A) : A × Finset (outsideType i) :=
    (⟨slice x i,(mem_cubeAt i A x).mp x.2⟩, outsideView i x)
  have hi : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    apply slice_outside_injective
    · exact congrArg (fun p : A × Finset (outsideType i) => p.1.val) he
    · exact congrArg Prod.snd he
  have hc := Fintype.card_le_of_injective f hi
  simpa only [Fintype.card_prod, Fintype.card_coe, Fintype.card_finset, outside_size,
    show (2:ℕ)^12 = 4096 by decide] using hc

private def cubeSet (A : Finset Cube) : Finset P := A.map ⟨Sum.inl, Sum.inl_injective⟩
private def allAtoms : Finset P := (univ : Finset (Fin 3)).map ⟨Sum.inr, Sum.inr_injective⟩

private theorem cube_mem {A : Finset Cube} {u : Cube} (hu : u ∈ A) : Sum.inl u ∈ cubeSet A :=
  mem_map.mpr ⟨u,hu,rfl⟩

private theorem atom_mem (i : Fin 3) : Sum.inr i ∈ allAtoms :=
  mem_map.mpr ⟨i,mem_univ _,rfl⟩

private theorem withAtoms_count (i : Fin 3) (A : Finset Small) :
    (cubeSet (cubeAt i A) ∪ allAtoms).card ≤ A.card*4096+3 := by
  apply (card_union_le _ _).trans
  simp only [cubeSet, allAtoms, card_map, card_univ, Fintype.card_fin]
  exact Nat.add_le_add_right (cubeAt_count i A) _

private def bitType (v : Bit) := {p : Bit // p ≠ v}
private instance (v : Bit) : Fintype (bitType v) := inferInstanceAs (Fintype {p : Bit // p ≠ v})
private instance (v : Bit) : DecidableEq (bitType v) := inferInstanceAs (DecidableEq {p : Bit // p ≠ v})

private theorem bitType_size (v : Bit) : Fintype.card (bitType v) = 17 := by
  obtain ⟨i,j⟩ := v
  fin_cases i <;> fin_cases j <;> decide

private def bitView (v : Bit) (x : Cube) : Finset (bitType v) := x.subtype (fun p => p ≠ v)

private theorem bitView_eq {v : Bit} {x y : Cube} (hx : v ∈ x) (hy : v ∈ y)
    (h : bitView v x = bitView v y) : x=y := by
  ext p
  by_cases hp : p=v
  · subst p; exact iff_of_true hx hy
  · have he := Finset.ext_iff.mp h (⟨p,hp⟩ : bitType v)
    exact Finset.mem_subtype.symm.trans (he.trans Finset.mem_subtype)

private theorem bit_count {m : ℕ} {x : Fin m → P} (hx : Function.Injective x) (b : Cube) (v : Bit)
    (hb : v ∈ b) (avoid : ∀ k, x k ≠ Sum.inl b)
    (hl : ∀ k w, x k = Sum.inl w → v ∈ w) (hr : ∀ k i, x k = Sum.inr i → i = v.1) :
    m ≤ 131072 := by
  let f (k : Fin m) : Finset (bitType v) := match x k with
    | .inl w => bitView v w
    | .inr _ => bitView v b
  have hi : Function.Injective f := by
    intro s t h
    apply hx
    cases hs : x s with
    | inl u =>
      cases ht : x t with
      | inl w =>
        simp only [f,hs,ht] at h
        exact congrArg Sum.inl (bitView_eq (hl s u hs) (hl t w ht) h)
      | inr j =>
        simp only [f,hs,ht] at h
        exact (avoid s (hs.trans (congrArg Sum.inl (bitView_eq (hl s u hs) hb h)))).elim
    | inr i =>
      cases ht : x t with
      | inl w =>
        simp only [f,hs,ht] at h
        exact (avoid t (ht.trans (congrArg Sum.inl (bitView_eq (hl t w ht) hb h.symm)))).elim
      | inr j => exact congrArg Sum.inr ((hr s i hs).trans (hr t j ht).symm)
  simpa only [Fintype.card_fin, Fintype.card_finset, bitType_size,
    show (2:ℕ)^17 = 131072 by decide] using Fintype.card_le_of_injective f hi

end PosetUpperBounds

namespace PosetUpperBounds

open Finset OMA.S_mo_513565

private def Matches {m : ℕ} (a b : P) (x y : Fin m → P) : Prop :=
  ∀ k, x k ≠ b ∧ y k ≠ a ∧ (U a (x k) ∩ U b (y k)).Nonempty

private theorem matches_symm {m : ℕ} {a b : P} {x y : Fin m → P}
    (h : Matches a b x y) : Matches b a y x := by
  intro k
  obtain ⟨ha,hb,u,hu,hv⟩ := h k
  exact ⟨hb,ha,u,hv,hu⟩

private theorem lattice_bit_bound {m : ℕ} {a b : Cube} {x y : Fin m → P}
    (hx : Function.Injective x) (h : Matches (.inl a) (.inl b) x y)
    (v : Bit) (hb : v ∈ b) (ha : v ∉ a) : m ≤ 131072 := by
  apply bit_count hx b v hb (fun k => (h k).1)
  · intro k w hk
    obtain ⟨u,hu,hv⟩ := (h k).2.2
    rw [hk] at hu
    rw [upper_lattice hu] at hv
    exact (mem_union.mp ((show b ⊆ a ∪ w from hv.1) hb)).resolve_left ha
  · intro k i hk
    obtain ⟨u,hu,hv⟩ := (h k).2.2
    rw [hk] at hu
    obtain ⟨w,rfl⟩ := upper_has_cube (upper_symm hu)
    by_contra hne
    exact ha (upper_preserves_outside (upper_symm hu) ((show b ⊆ w from hv.1) hb) (fun he => hne he.symm))

private theorem slice_union (u v : Cube) (i : Fin 3) : slice (u∪v) i = slice u i ∪ slice v i := by
  ext x
  simp only [mem_slice, mem_union]

private theorem mixed_bound {m : ℕ} {i : Fin 3} {b : Cube} {x y : Fin m → P}
    (hx : Function.Injective x) (hy : Function.Injective y) (h : Matches (.inr i) (.inl b) x y) :
    m ≤ 131072 := by
  let A := localLeft (slice b i)
  let B := localRight (slice b i)
  let X := cubeSet (cubeAt i A) ∪ allAtoms
  let Y := cubeSet (cubeAt i B) ∪ allAtoms
  have hcover : ∀ k, x k ∈ X ∨ y k ∈ Y := by
    intro k
    obtain ⟨u,hu,hv⟩ := (h k).2.2
    cases hX : x k with
    | inr j => exact Or.inl (mem_union_right _ (atom_mem j))
    | inl w =>
      cases hY : y k with
      | inr j => exact Or.inr (mem_union_right _ (atom_mem j))
      | inl z =>
        rw [hX] at hu
        rw [hY] at hv
        rw [upper_lattice hv] at hu
        by_cases hw : 5 ≤ (slice w i).card
        · have eq := upper_already_filled hu (by omega)
          have hb : b ⊆ w := eq ▸ subset_union_left
          have hm : slice w i ∈ A := mem_filter.mpr ⟨mem_univ _,hw,slice_mono hb i⟩
          exact Or.inl (mem_union_left _ (cube_mem ((mem_cubeAt i A w).mpr hm)))
        · have h4 := upper_fills hu
          rw [max_eq_left (by omega), slice_union] at h4
          have hm : slice z i ∈ B := mem_filter.mpr ⟨mem_univ _,h4⟩
          exact Or.inr (mem_union_left _ (cube_mem ((mem_cubeAt i B z).mpr hm)))
  have hcard := cover_count x y hx hy X Y hcover
  have hX : X.card ≤ A.card*4096+3 := withAtoms_count i A
  have hY : Y.card ≤ B.card*4096+3 := withAtoms_count i B
  have hh : A.card+B.card ≤ 31 := local_cover_bound _
  omega

private theorem atom_bound {m : ℕ} {i j : Fin 3} {x y : Fin m → P} (hij : i ≠ j)
    (hx : Function.Injective x) (hy : Function.Injective y) (h : Matches (.inr i) (.inr j) x y) :
    m ≤ 131072 := by
  let X := cubeSet (cubeAt j localHigh) ∪ allAtoms
  have hcover : ∀ k, x k ∈ X ∨ y k ∈ (∅ : Finset P) := by
    intro k
    apply Or.inl
    cases hk : x k with
    | inr l => exact mem_union_right _ (atom_mem l)
    | inl w =>
      obtain ⟨u,hu,hv⟩ := (h k).2.2
      rw [hk] at hu
      obtain ⟨s,rfl⟩ := upper_has_cube hu
      have hsub : slice s j ⊆ slice w j := by
        intro p hp
        simp only [mem_slice] at hp ⊢
        exact upper_preserves_outside hu hp hij.symm
      have h₄ : 4 ≤ (slice w j).card := (show 4 ≤ (slice s j).card from hv.1).trans (card_le_card hsub)
      have hm : slice w j ∈ localHigh := mem_filter.mpr ⟨mem_univ _,h₄⟩
      exact mem_union_left _ (cube_mem ((mem_cubeAt j localHigh w).mpr hm))
  have hcard := cover_count x y hx hy X ∅ hcover
  have hX : X.card ≤ localHigh.card*4096+3 := withAtoms_count j localHigh
  rw [high_count] at hX
  simp only [card_empty, add_zero] at hcard
  omega

private theorem full_bound {m : ℕ} {a b : P} {x y : Fin m → P} (hne : a ≠ b)
    (hx : Function.Injective x) (hy : Function.Injective y) (h : Matches a b x y) :
    m ≤ 131072 := by
  cases a with
  | inl a =>
    cases b with
    | inr i => exact mixed_bound hy hx (matches_symm h)
    | inl b =>
      by_cases hab : b ⊆ a
      · have hn : ¬ a ⊆ b := fun h' => hne (congrArg Sum.inl (Subset.antisymm h' hab))
        obtain ⟨v,hv,hv'⟩ : ∃ v ∈ a, v ∉ b := by
          by_contra! h'; exact hn h'
        exact lattice_bit_bound hy (matches_symm h) v hv hv'
      · obtain ⟨v,hv,hv'⟩ : ∃ v ∈ b, v ∉ a := by
          by_contra! h'; exact hab h'
        exact lattice_bit_bound hx h v hv hv'
  | inr i =>
    cases b with
    | inl b => exact mixed_bound hx hy h
    | inr j => exact atom_bound (fun he => hne (congrArg Sum.inr he)) hx hy h

private theorem poset_size : Fintype.card P = 262147 := by
  have hbits : Fintype.card Bit = 18 := by
    calc
      Fintype.card Bit = Fintype.card (Fin 3) * Fintype.card (Fin 6) := Fintype.card_prod _ _
      _ = 18 := by norm_num only [Fintype.card_fin]
  have hcube : Fintype.card Cube = 2 ^ 18 :=
    (Fintype.card_finset (α := Bit)).trans (congrArg (fun n : ℕ => 2 ^ n) hbits)
  calc
    Fintype.card P = Fintype.card Cube + Fintype.card (Fin 3) :=
      Fintype.card_sum (α := Cube) (β := Fin 3)
    _ = 262147 := by norm_num only [hcube, Fintype.card_fin]

private theorem counterexample : ¬ (type_of% @OMA.S_mo_513565.main) := by
  intro conj
  have hcard : 2 ≤ Fintype.card P := poset_size.symm ▸ (show 2 ≤ (262147 : ℕ) by norm_num)
  obtain ⟨a,b,hne,m,hm,x,y,hx,hy,h⟩ := conj P hcard greatest
  have hlim := full_bound hne hx hy h
  rw [poset_size] at hm
  omega

end PosetUpperBounds

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_513565.main) := PosetUpperBounds.counterexample
