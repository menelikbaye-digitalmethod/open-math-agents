import OMAStatements.S_mo_513823
import Mathlib

/-!
# A finite counterexample to MathOverflow 513823

An element is a nonempty set of labels together with a quadratic polynomial
for each design window covering those labels. At a singleton label, each
polynomial must vanish at that label. The product unions the labels and
averages the polynomials on the surviving windows.

The 21 singleton blocks dominate the cardinality. A pair of rows with
different labels can match very few of their columns. For two distinct rows
with equal labels, one window distinguishes at least 11 of the 21 singleton
blocks, up to exceptional hyperplane sections.
-/

namespace MO513823.Counter
abbrev K := Fin 21

/-- The 21 cyclic translates of a 13-point difference covering. -/
def pattern (d : Fin 21) : Bool :=
  [1, 2, 3, 5, 6, 7, 8, 12, 14, 16, 17, 19, 20].contains d.val

def incident (h i : K) : Bool := pattern (i - h)

def window (h : K) : Finset K := Finset.univ.filter fun i => incident h i

def windowsAt (i : K) : Finset K := Finset.univ.filter fun h => incident h i

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem design_check :
    (∀ h, (window h).card = 13) ∧ (∀ i, (windowsAt i).card = 13) ∧
    (∀ i j : K, i ≠ j → ((windowsAt i) ∩ (windowsAt j)).card ≤ 8) := by
  decide

end MO513823.Counter

namespace MO513823.Hyperplane

abbrev V (F : Type*) := F × F × F

variable {F : Type*} [Field F]

def ev (t : F) (v : V F) : F :=
  v.1 + t * v.2.1 + t^2 * v.2.2

def plane (t : F) := {v : V F // ev t v = 0}

def planeEquiv (t : F) : plane t ≃ F × F where
  toFun v := v.val.2
  invFun w := ⟨⟨-(t*w.1 + t^2*w.2), w⟩, by simp [ev]⟩
  left_inv v := by
    apply Subtype.ext
    refine Prod.ext ?_ rfl
    change -(t*v.val.2.1 + t^2*v.val.2.2) = v.val.1
    have h := v.property
    dsimp [ev] at h
    linear_combination -h
  right_inv _ := rfl

noncomputable instance planeFintype [Fintype F] (t : F) : Fintype (plane t) :=
  Fintype.ofEquiv (F × F) (planeEquiv t).symm

@[simp] theorem card_plane [Fintype F] (t : F) :
    Fintype.card (plane t) = (Fintype.card F)^2 := by
  rw [Fintype.card_congr (planeEquiv t), Fintype.card_prod, pow_two]


end MO513823.Hyperplane

namespace MO513823.Hyperplane

variable {F : Type*} [Field F]

private theorem slope {x y : F} {a b : V F}
    (ne : x ≠ y) (hx : ev x a = ev x b) (hy : ev y a = ev y b) :
    a.2.1-b.2.1+(x+y)*(a.2.2-b.2.2) = 0 := by
  have h : (x-y) * (a.2.1-b.2.1+(x+y)*(a.2.2-b.2.2)) = 0 := by
    dsimp [ev] at hx hy
    linear_combination hx - hy
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr ne)

private theorem ext_of_two_and_top {x y : F} {a b : V F}
    (ne : x ≠ y) (hx : ev x a = ev x b) (hy : ev y a = ev y b)
    (h2 : a.2.2 = b.2.2) : a = b := by
  have hs := slope ne hx hy
  rw [h2, sub_self, mul_zero, add_zero, sub_eq_zero] at hs
  apply Prod.ext _ (Prod.ext hs h2)
  dsimp [ev] at hx
  rw [hs, h2] at hx
  exact add_right_cancel (add_right_cancel hx)

theorem card_equal_eval_le_two {K : Type*} (s : Finset K) (label : K → F)
    (inj : Function.Injective label) (a b : V F) (ne : a ≠ b) [DecidableEq F] :
    (s.filter (fun i => ev (label i) a = ev (label i) b)).card ≤ 2 := by
  by_contra! h
  obtain ⟨i,j,k,hi,hj,hk,hij,hik,hjk⟩ := Finset.two_lt_card_iff.mp h
  replace hi := (Finset.mem_filter.mp hi).2
  replace hj := (Finset.mem_filter.mp hj).2
  replace hk := (Finset.mem_filter.mp hk).2
  have h1 := slope (inj.ne hij) hi hj
  have h2 := slope (inj.ne hik) hi hk
  have h3 : (label j - label k) * (a.2.2 - b.2.2) = 0 := by
    linear_combination h1 - h2
  have htop := sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr (inj.ne hjk)))
  exact ne (ext_of_two_and_top (inj.ne hij) hi hj htop)

open scoped Classical in
theorem card_section_le {I : Type*} [Fintype I] [Fintype F]
    {i j : F} (ne : i ≠ j) (h : I) (c : F) :
    Fintype.card {x : I → plane i // ev j (x h).val = c} ≤
      (Fintype.card F) ^ (2 * (Fintype.card I - 1) + 1) := by
  classical
  let T := {x : I → plane i // ev j (x h).val = c}
  let fn (x : T) : F × ({h' : I // h' ≠ h} → plane i) :=
    ⟨(x.val h).val.2.2, fun z => x.val z.val⟩
  have hinj : Function.Injective fn := by
    intro x y hxy
    apply Subtype.ext
    funext z
    by_cases hz : z = h
    · subst z
      apply Subtype.ext
      exact ext_of_two_and_top ne ((x.val h).property.trans (y.val h).property.symm)
        (x.property.trans y.property.symm) (congrArg Prod.fst hxy)
    · exact congrFun (congrArg Prod.snd hxy) ⟨z, hz⟩
  have hb := Fintype.card_le_of_injective fn hinj
  have cc : Fintype.card {h' : I // h' ≠ h} = Fintype.card I - 1 := by
    simpa using Fintype.card_subtype_compl (fun z : I => z = h)
  rw [Fintype.card_prod, Fintype.card_fun, cc, card_plane, ← pow_mul, Nat.mul_comm] at hb
  simpa only [T, Nat.pow_succ] using hb

end MO513823.Hyperplane

namespace MO513823.Hyperplane

/-- Remove from every good singleton block all its small exceptional sections.
The remaining columns cannot be matched to any of the right singleton blocks. -/
theorem separated_columns {K S T : Type*} [DecidableEq S]
    (left right : S → T) (block : K → Finset S) (good H : Finset K)
    (bad : K → K → Finset S) (M q : ℕ)
    (disj : ∀ i j : K, i ≠ j → Disjoint (block i) (block j))
    (mass : ∀ i ∈ good, M ≤ (block i).card)
    (small : ∀ i ∈ good, ∀ j ∈ H, (bad i j).card ≤ q)
    (detect : ∀ i ∈ good, ∀ x ∈ block i, ∀ j, ∀ y ∈ block j,
      left x = right y → j ∈ H ∧ x ∈ bad i j) :
    ∃ G : Finset S, good.card * (M - H.card*q) ≤ G.card ∧
      ∀ x ∈ G, ∀ j, ∀ y ∈ block j, left x ≠ right y := by
  classical
  let clean (i : K) := block i \ H.biUnion (bad i)
  have hm (i : K) (hi : i ∈ good) : M-H.card*q ≤ (clean i).card := by
    have hbad := Finset.card_biUnion_le_card_mul H (bad i) q (small i hi)
    have hsum := Finset.card_sdiff_add_card (block i) (H.biUnion (bad i))
    have hle := Finset.card_le_card (Finset.subset_union_left (s₁ := block i)
      (s₂ := H.biUnion (bad i)))
    have hiM := mass i hi
    dsimp [clean]
    omega
  refine ⟨good.biUnion clean, ?_, ?_⟩
  · have hd : (good : Set K).PairwiseDisjoint clean := by
      intro i _ j _ hij
      exact (disj i j hij).mono Finset.sdiff_subset Finset.sdiff_subset
    rw [Finset.card_biUnion hd]
    simpa using Finset.sum_le_sum hm
  · intro x hx j y hy hxy
    obtain ⟨i, hi, hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨hxi, hclear⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨hj, hb⟩ := detect i hi x hxi j y hy hxy
    exact hclear (Finset.mem_biUnion.mpr ⟨j,hj,hb⟩)

end MO513823.Hyperplane

namespace MO513823.Counter
open MO513823.Hyperplane
noncomputable section
open scoped Classical

abbrev I := {s : Finset K // s.Nonempty}
def oneTag (i : K) : I := ⟨{i}, Finset.singleton_nonempty _⟩
abbrev Active (s : I) := {h : K // s.val ⊆ window h}

variable (p : ℕ) [Fact p.Prime]
abbrev F := ZMod p
def label (i : K) : F p := (i.val : ZMod p)
def Local (s : I) := {v : V (F p) // ∀ j : K, s.val = {j} → ev (label p j) v = 0}
abbrev Block (s : I) := Active s → Local p s
abbrev S := (s : I) × Block p s

instance (s : I) : Fintype (Active s) := by unfold Active; infer_instance
instance (s : I) : Fintype (Local p s) := by unfold Local; infer_instance

def tag (x : S p) : Finset K := x.1.val
def rd (x : S p) (h : K) : V (F p) :=
  if ht : tag p x ⊆ window h then (x.2 ⟨h, ht⟩).val else 0

theorem ext_values {x y : S p} (ht : tag p x = tag p y)
    (hv : ∀ h, tag p x ⊆ window h → rd p x h = rd p y h) : x = y := by
  rcases x with ⟨s,x⟩
  rcases y with ⟨t,y⟩
  have he : s = t := Subtype.ext ht
  subst t
  congr 1
  funext h
  rcases h with ⟨h,hh⟩
  exact Subtype.ext (by simpa [rd, tag, hh] using hv h hh)

def half (x y : V (F p)) : V (F p) :=
  ((x.1 + y.1) / 2, (x.2.1 + y.2.1) / 2, (x.2.2 + y.2.2) / 2)

theorem eval_half (t : F p) (x y : V (F p)) :
    ev t (half p x y) = (ev t x + ev t y) / 2 := by
  unfold ev half
  dsimp
  ring

theorem half_dist (hp : (2 : F p) ≠ 0) (x y z : V (F p)) :
    half p (half p x y) z = half p (half p x z) (half p y z) := by
  apply Prod.ext
  · dsimp [half]; field_simp; ring
  · apply Prod.ext <;> dsimp [half] <;> field_simp <;> ring

def unionTag (s t : I) : I := ⟨s.val ∪ t.val, s.property.mono Finset.subset_union_left⟩

def joinOp (x y : S p) : S p :=
  ⟨unionTag x.1 y.1, fun h => ⟨half p (rd p x h.val) (rd p y h.val), by
    intro j hj
    have hx : x.1.val = {j} :=
      Finset.eq_singleton_iff_nonempty_unique_mem.mpr
        ⟨x.1.property, fun a ha => Finset.mem_singleton.mp (hj ▸ Finset.mem_union_left _ ha)⟩
    have hy : y.1.val = {j} :=
      Finset.eq_singleton_iff_nonempty_unique_mem.mpr
        ⟨y.1.property, fun a ha => Finset.mem_singleton.mp (hj ▸ Finset.mem_union_right _ ha)⟩
    have hax : tag p x ⊆ window h.val := Finset.subset_union_left.trans h.property
    have hay : tag p y ⊆ window h.val := Finset.subset_union_right.trans h.property
    rw [eval_half]
    simp only [rd, dif_pos hax, dif_pos hay]
    rw [(x.2 _).property j hx, (y.2 _).property j hy]
    simp⟩⟩

@[simp] theorem tag_join (x y : S p) :
    tag p (joinOp p x y) = tag p x ∪ tag p y := rfl

theorem rd_join (x y : S p) (h : K) (hx : tag p x ⊆ window h)
    (hy : tag p y ⊆ window h) :
    rd p (joinOp p x y) h = half p (rd p x h) (rd p y h) := by
  rw [rd, dif_pos (show tag p (joinOp p x y) ⊆ window h from Finset.union_subset hx hy)]
  rfl

theorem comm_join (x y : S p) : joinOp p x y = joinOp p y x := by
  apply ext_values
  · simp [Finset.union_comm]
  intro h hh
  obtain ⟨hx,hy⟩ := Finset.union_subset_iff.mp hh
  rw [rd_join _ _ _ _ hx hy, rd_join _ _ _ _ hy hx]
  simp [half, add_comm]

theorem dist_join (hp : (2 : F p) ≠ 0) (x y z : S p) :
    joinOp p (joinOp p x y) z = joinOp p (joinOp p x z) (joinOp p y z) := by
  apply ext_values
  · simp only [tag_join]; ext i; simp; tauto
  intro h hh
  obtain ⟨hxy,hz⟩ := Finset.union_subset_iff.mp hh
  obtain ⟨hx,hy⟩ := Finset.union_subset_iff.mp hxy
  rw [rd_join _ _ _ _ hxy hz, rd_join _ _ _ _ hx hy,
      rd_join p (joinOp p x z) (joinOp p y z) h (Finset.union_subset hx hz) (Finset.union_subset hy hz),
      rd_join _ _ _ _ hx hz, rd_join _ _ _ _ hy hz]
  exact half_dist p hp _ _ _

theorem label_inj (hp : 21 ≤ p) : Function.Injective (label p) := by
  intro i j h
  apply Fin.ext
  have hi : i.val < p := lt_of_lt_of_le i.isLt hp
  have hj : j.val < p := lt_of_lt_of_le j.isLt hp
  simpa [label, ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hj] using congrArg ZMod.val h

end
end MO513823.Counter

namespace MO513823.Counter
open MO513823.Hyperplane
noncomputable section
open scoped Classical

variable (p : ℕ) [Fact p.Prime]
def singleEquiv (i : K) : Local p (oneTag i) ≃ plane (label p i) where
  toFun x := ⟨x.val, x.property i rfl⟩
  invFun x := ⟨x.val, by
    intro j h
    have he : i = j := Finset.singleton_inj.mp h
    subst j
    exact x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def singleFn (i : K) : Block p (oneTag i) ≃ (Active (oneTag i) → plane (label p i)) :=
  Equiv.arrowCongr (Equiv.refl _) (singleEquiv p i)

theorem active_single (i : K) : Fintype.card (Active (oneTag i)) = 13 := by
  have eqs : (Finset.univ.filter fun h : K => (oneTag i).val ⊆ window h) = windowsAt i := by
    ext h
    simp [oneTag, window, windowsAt]
  change Fintype.card {h : K // (oneTag i).val ⊆ window h} = 13
  rw [Fintype.card_subtype, eqs]
  exact design_check.2.1 i

theorem active_le {s : I} {i j : K} (hi : i ∈ s.val) (hj : j ∈ s.val) (hne : i ≠ j) :
    Fintype.card (Active s) ≤ 8 := by
  change Fintype.card {h : K // s.val ⊆ window h} ≤ 8
  rw [Fintype.card_subtype]
  apply le_trans (Finset.card_le_card (t := windowsAt i ∩ windowsAt j) ?_) (design_check.2.2 i j hne)
  intro h hh
  have hs := (Finset.mem_filter.mp hh).2
  simpa [windowsAt, window] using And.intro (hs hi) (hs hj)

theorem block_size (i : K) : Fintype.card (Block p (oneTag i)) = p^26 := by
  rw [Fintype.card_congr (singleFn p i), Fintype.card_fun, card_plane,
    ZMod.card, active_single, ← pow_mul]

theorem block_bound {s : I} (h : ∀ j, s ≠ oneTag j) :
    Fintype.card (Block p s) ≤ p^24 := by
  obtain ⟨i,hi⟩ := s.property
  obtain ⟨j,hj,hne⟩ : ∃ j ∈ s.val, j ≠ i := by
    by_contra! hc
    exact h i (Subtype.ext (Finset.eq_singleton_iff_unique_mem.mpr ⟨hi,hc⟩))
  have hc : Fintype.card (Local p s) ≤ p^3 := by
    calc
      _ ≤ Fintype.card (V (F p)) := Fintype.card_le_of_injective _ Subtype.val_injective
      _ = _ := by simp [V, pow_succ, Nat.mul_assoc]
  rw [Fintype.card_fun]
  calc
    _ ≤ (p^3)^(Fintype.card (Active s)) := Nat.pow_le_pow_left hc _
    _ ≤ (p^3)^8 := Nat.pow_le_pow_right (pow_pos (Fact.out : p.Prime).pos _) (active_le hi hj hne.symm)
    _ = _ := by rw [← pow_mul]

def cells (s : I) : Finset (S p) :=
  Finset.univ.map (Function.Embedding.sigmaMk s)

@[simp] theorem mem_cells (s : I) (x : S p) : x ∈ cells p s ↔ x.1 = s := by
  rcases x with ⟨t,x⟩
  simp only [cells, Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.sigmaMk_apply]
  constructor
  · rintro ⟨v,h⟩
    exact (congrArg Sigma.fst h).symm
  · intro h
    subst t
    exact ⟨x,rfl⟩

@[simp] theorem card_cells (s : I) : (cells p s).card = Fintype.card (Block p s) := by
  simp [cells]

def col (i : K) := cells p (oneTag i)
def singles : Finset (S p) := Finset.univ.biUnion (col p)
def rest : Finset (S p) := (singles p)ᶜ

theorem col_disj (i j : K) (h : i ≠ j) : Disjoint (col p i) (col p j) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  have he := (mem_cells _ _ _ |>.mp hx).symm.trans ((mem_cells _ _ _).mp hy)
  exact h (Finset.singleton_inj.mp (congrArg Subtype.val he))

@[simp] theorem card_col (i : K) : (col p i).card = p^26 := by
  exact (card_cells p _).trans (block_size p i)

theorem card_singles : (singles p).card = 21*p^26 := by
  rw [singles, Finset.card_biUnion (fun i _ j _ hij => col_disj p i j hij)]
  simp [K]

theorem card_rest : (rest p).card ≤ 2^21 * p^24 := by
  let T := (Finset.univ : Finset I).filter fun s => ∀ i, s ≠ oneTag i
  have hc : rest p ⊆ T.biUnion (cells p) := by
    intro x hx
    apply Finset.mem_biUnion.mpr
    refine ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, (mem_cells _ _ _).mpr rfl⟩
    intro i hi
    exact (Finset.mem_compl.mp hx) (Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_univ _, (mem_cells _ _ _).mpr hi⟩)
  have ht : T.card ≤ 2^21 := by
    calc
      T.card ≤ Fintype.card I := Finset.card_le_univ _
      _ ≤ Fintype.card (Finset K) := Fintype.card_le_of_injective _ Subtype.val_injective
      _ = _ := by simp [K]
  calc
    _ ≤ _ := Finset.card_le_card hc
    _ ≤ T.card * p^24 := Finset.card_biUnion_le_card_mul _ _ _ (by
      intro s hs
      exact (card_cells p s).le.trans (block_bound p (Finset.mem_filter.mp hs).2))
    _ ≤ _ := Nat.mul_le_mul_right _ ht

theorem card_total : Fintype.card (S p) = 21*p^26 + (rest p).card := by
  have hd := Finset.card_add_card_compl (singles p)
  simpa only [rest, card_singles] using hd.symm

end
end MO513823.Counter

namespace MO513823.Counter
noncomputable section
open scoped Classical

variable (p : ℕ) [Fact p.Prime]

theorem index_col_bound (i : K) : (Finset.univ.filter fun x : S p => i ∈ tag p x).card ≤
    p^26 + (rest p).card := by
  apply le_trans (Finset.card_le_card (t := col p i ∪ rest p) ?_)
  · exact (Finset.card_union_le _ _).trans (by rw [card_col])
  intro x hx
  by_cases hr : x ∈ rest p
  · exact Finset.mem_union_right _ hr
  have hs : x ∈ singles p := by simpa [rest] using hr
  obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hs
  have ht := (mem_cells p _ _).mp hj
  have hi : i = j := Finset.mem_singleton.mp (show i ∈ ({j} : Finset K) by
    have h := (Finset.mem_filter.mp hx).2
    simpa [tag, ht, oneTag] using h)
  subst j
  exact Finset.mem_union_left _ hj

private theorem column_inj_bound {k : ℕ} (i : K) (y : Fin k → S p)
    (hy : Function.Injective y) (h : ∀ l, i ∈ tag p (y l)) :
    k ≤ p^26 + (rest p).card := by
  let B := Finset.univ.filter fun x : S p => i ∈ tag p x
  let f (l : Fin k) : B := ⟨y l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h l⟩⟩
  have hf : Function.Injective f := fun _ _ e => hy (congrArg Subtype.val e)
  exact (by simpa using Fintype.card_le_of_injective f hf : k ≤ B.card).trans (index_col_bound p i)

theorem distinct_tags_bound {k : ℕ} (a b : S p) (ht : tag p a ≠ tag p b)
    (x y : Fin k → S p) (hx : Function.Injective x) (hy : Function.Injective y)
    (matchEq : ∀ l, joinOp p a (x l) = joinOp p b (y l)) :
    k ≤ p^26 + (rest p).card := by
  by_cases hsub : tag p a ⊆ tag p b
  · obtain ⟨i, hib, hia⟩ := Finset.not_subset.mp (show ¬ tag p b ⊆ tag p a from
      fun hh => ht (Finset.Subset.antisymm hsub hh))
    apply column_inj_bound p i x hx
    intro l
    have h : i ∈ tag p (joinOp p a (x l)) := matchEq l ▸ Finset.mem_union_left _ hib
    exact (Finset.mem_union.mp h).resolve_left hia
  · obtain ⟨i, hia, hib⟩ := Finset.not_subset.mp hsub
    apply column_inj_bound p i y hy
    intro l
    have h : i ∈ tag p (joinOp p b (y l)) := matchEq l ▸ (show i ∈ tag p (joinOp p a (x l)) from Finset.mem_union_left _ hia)
    exact (Finset.mem_union.mp h).resolve_left hib

/-- If left columns in G avoid all singleton right columns, each matched edge has
an endpoint either in the complement on the left or in the residual set on the right. -/
theorem sparse_match_bound {k : ℕ} (a b : S p) (G : Finset (S p))
    (avoid : ∀ z ∈ G, ∀ j, ∀ w ∈ col p j, joinOp p a z ≠ joinOp p b w)
    (x y : Fin k → S p) (hx : Function.Injective x) (hy : Function.Injective y)
    (matchEq : ∀ l, joinOp p a (x l) = joinOp p b (y l)) :
    k ≤ (Fintype.card (S p) - G.card) + (rest p).card := by
  have hrest (l : Fin k) (hl : x l ∈ G) : y l ∈ rest p := by
    apply Finset.mem_compl.mpr
    intro hs
    obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hs
    exact avoid _ hl j _ hj (matchEq l)
  let f (l : Fin k) : (Gᶜ : Finset (S p)) ⊕ (rest p) :=
    if h : x l ∈ G then Sum.inr ⟨y l, hrest l h⟩ else Sum.inl ⟨x l, Finset.mem_compl.mpr h⟩
  have hf : Function.Injective f := by
    intro i j e
    by_cases hi : x i ∈ G <;> by_cases hj : x j ∈ G <;> simp [f, hi, hj] at e
    · exact hy e
    · exact hx e
  simpa [Finset.card_compl] using Fintype.card_le_of_injective f hf

/-- The final cardinal estimates use a fixed prime to make every margin explicit. -/
theorem budget_single {N R k : ℕ} (hn : N = 21*8191^26 + R)
    (hr : R ≤ 2^21*8191^24) (hk : k = (N-1)/2) :
    ¬ k ≤ 8191^26 + R := by
  norm_num at *
  omega

theorem budget_same {N R k g : ℕ} (hn : N = 21*8191^26 + R)
    (hr : R ≤ 2^21*8191^24) (hk : k = (N-1)/2)
    (hg : 11*(8191^26 - 13*8191^25) ≤ g) (hg' : g ≤ N) :
    ¬ k ≤ (N-g)+R := by
  norm_num at *
  omega

end
end MO513823.Counter

namespace MO513823.Counter
open MO513823.Hyperplane
noncomputable section
open scoped Classical

variable (p : ℕ) [Fact p.Prime]

private def columnEmbedding (i : K) :
    (Active (oneTag i) → plane (label p i)) ↪ S p :=
  ((singleFn p i).symm.toEmbedding).trans (Function.Embedding.sigmaMk (oneTag i))

private theorem repr_col {i : K} {z : S p} (hz : z ∈ col p i) :
    ∃ w, columnEmbedding p i w = z := by
  obtain ⟨v,_,hv⟩ := Finset.mem_map.mp hz
  refine ⟨singleFn p i v, ?_⟩
  simpa [columnEmbedding] using hv

private theorem tag_of_col {j : K} {y : S p} (hy : y ∈ col p j) : tag p y = {j} :=
  congrArg Subtype.val ((mem_cells p _ y).mp hy)

private theorem eval_col_zero {j : K} {y : S p} (hy : y ∈ col p j) (h : K) :
    ev (label p j) (rd p y h) = 0 := by
  by_cases hz : tag p y ⊆ window h
  · rw [rd, dif_pos hz]
    exact (y.2 _).property j (tag_of_col p hy)
  · rw [rd, dif_neg hz]
    simp [ev]

private def indexAt {i h : K} (hi : i ∈ window h) : Active (oneTag i) :=
  ⟨h, Finset.singleton_subset_iff.mpr hi⟩

private theorem rd_embedding {i h : K} (hi : i ∈ window h)
    (w : Active (oneTag i) → plane (label p i)) :
    rd p (columnEmbedding p i w) h = (w (indexAt hi)).val := by
  have hsub : tag p (columnEmbedding p i w) ⊆ window h :=
    Finset.singleton_subset_iff.mpr hi
  rw [rd, dif_pos hsub]
  rfl

private def sectionCols (i j h : K) (c : F p) : Finset (S p) :=
  if hi : i ∈ window h then
    (Finset.univ.filter (fun w : Active (oneTag i) → plane (label p i) =>
      ev (label p j) (w (indexAt hi)).val = c)).map (columnEmbedding p i)
  else ∅

private theorem section_mem {i j h : K} (hi : i ∈ window h) (c : F p)
    (x : S p) (hx : x ∈ col p i) (he : ev (label p j) (rd p x h) = c) :
    x ∈ sectionCols p i j h c := by
  obtain ⟨w,rfl⟩ := repr_col p hx
  rw [sectionCols, dif_pos hi]
  exact Finset.mem_map.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    by simpa only [rd_embedding p hi] using he⟩,rfl⟩

private theorem section_card {i j h : K} (hi : i ∈ window h)
    (hne : label p i ≠ label p j) (c : F p) :
    (sectionCols p i j h c).card ≤ p^25 := by
  rw [sectionCols, dif_pos hi, Finset.card_map, ← Fintype.card_subtype]
  have hb := card_section_le hne (indexAt hi) c
  rw [ZMod.card, active_single] at hb
  have hc {T : Type} (f g : Fintype T) : @Fintype.card T f = @Fintype.card T g := by
    cases Subsingleton.elim f g
    rfl
  exact (hc _ _).le.trans hb

private theorem section_diag {i h : K} (hi : i ∈ window h) {c : F p} (hc : c ≠ 0) :
    sectionCols p i i h c = ∅ := by
  rw [sectionCols, dif_pos hi]
  simp [fun w : Active (oneTag i) → plane (label p i) => (w (indexAt hi)).property, hc.symm]

/-- For distinct rows in the same block, more than 10.5 singleton blocks' worth
of their left columns avoid every singleton column on the right at large p. -/
theorem same_rows (hp : 21 ≤ p) (h2 : (2 : F p) ≠ 0) (a b : S p)
    (ht : tag p a = tag p b) (hne : a ≠ b) :
    ∃ G : Finset (S p), 11*(p^26-13*p^25) ≤ G.card ∧
      ∀ x ∈ G, ∀ j, ∀ y ∈ col p j, joinOp p a x ≠ joinOp p b y := by
  obtain ⟨h,ha,hd⟩ : ∃ h, tag p a ⊆ window h ∧ rd p a h ≠ rd p b h := by
    by_contra! e
    exact hne (ext_values p ht e)
  have hb : tag p b ⊆ window h := ht ▸ ha
  let eqs := (window h).filter (fun i => ev (label p i) (rd p a h) = ev (label p i) (rd p b h))
  let good := window h \ eqs
  let c (j : K) := ev (label p j) (rd p b h) - ev (label p j) (rd p a h)
  have hg : 11 ≤ good.card := by
    have he := card_equal_eval_le_two (window h) (label p) (label_inj p hp) _ _ hd
    have hs : eqs ⊆ window h := Finset.filter_subset _ _
    rw [show good.card = (window h).card - eqs.card from Finset.card_sdiff_of_subset hs,
      design_check.1]
    change eqs.card ≤ 2 at he
    omega
  have h₁ (i : K) (hi : i ∈ good) : i ∈ window h := (Finset.mem_sdiff.mp hi).1
  have h₂ (i : K) (hi : i ∈ good) : c i ≠ 0 := by
    intro heq
    exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr
      ⟨h₁ i hi,(sub_eq_zero.mp heq).symm⟩)
  obtain ⟨G,hm,hG⟩ := separated_columns (joinOp p a) (joinOp p b) (col p) good (window h)
    (fun i j => sectionCols p i j h (c j)) (p^26) (p^25) (col_disj p)
    (fun i _ => (card_col p i).ge) (by
      intro i hi j _
      by_cases he : i = j
      · subst j
        rw [section_diag p (h₁ i hi) (h₂ i hi)]
        simp
      · exact section_card p (h₁ i hi) ((label_inj p hp).ne he) _)
    (by
      intro i hi x hx j y hy hxy
      have hxi : tag p x ⊆ window h := by
        rw [tag_of_col p hx]
        exact Finset.singleton_subset_iff.mpr (h₁ i hi)
      have hyj : tag p y ⊆ window h := by
        have hleft : tag p (joinOp p a x) ⊆ window h := Finset.union_subset ha hxi
        have hright : tag p (joinOp p b y) ⊆ window h := hxy ▸ hleft
        exact Finset.subset_union_right.trans hright
      have hj : j ∈ window h := by
        rw [tag_of_col p hy] at hyj
        exact Finset.singleton_subset_iff.mp hyj
      refine ⟨hj, section_mem p (h₁ i hi) _ x hx ?_⟩
      have he := congrArg (fun z => ev (label p j) (rd p z h)) hxy
      rw [rd_join p a x h ha hxi, rd_join p b y h hb hyj,
        eval_half, eval_half, eval_col_zero p hy, add_zero] at he
      exact eq_sub_of_add_eq' ((div_left_inj' h2).mp he))
  refine ⟨G, ?_, hG⟩
  rw [design_check.1] at hm
  exact (Nat.mul_le_mul_right _ hg).trans hm

end
end MO513823.Counter

open MO513823.Counter in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_513823.main) := by
  classical
  letI : Fact (Nat.Prime 8191) := ⟨by norm_num⟩
  have h2 : (2 : F 8191) ≠ 0 := by decide
  let n := Fintype.card (S 8191)
  have hn : n = 21*8191^26 + (rest 8191).card := card_total 8191
  have hr := card_rest 8191
  have hnpos : 0 < n := by omega
  let e : Fin n ≃ S 8191 := (Fintype.equivFin (S 8191)).symm
  let op (a b : Fin n) := e.symm (joinOp 8191 (e a) (e b))
  have comm (a b : Fin n) : op a b = op b a :=
    congrArg e.symm (comm_join 8191 _ _)
  have dist (a b c : Fin n) : op (op a b) c = op (op a c) (op b c) := by
    simp only [op, Equiv.apply_symm_apply]
    exact congrArg e.symm (dist_join 8191 h2 _ _ _)
  intro hall
  rcases hall n hnpos op comm dist with hz | ⟨a,b,hab,x,y,hx,hy,hm⟩
  · omega
  let X := e ∘ x
  let Y := e ∘ y
  have hX : Function.Injective X := e.injective.comp hx
  have hY : Function.Injective Y := e.injective.comp hy
  have hM (l) : joinOp 8191 (e a) (X l) = joinOp 8191 (e b) (Y l) :=
    e.symm.injective (hm l).2.2
  by_cases ht : tag 8191 (e a) = tag 8191 (e b)
  · obtain ⟨G,hg,avoid⟩ := same_rows 8191 (by decide) h2 (e a) (e b) ht (e.injective.ne hab)
    exact budget_same hn hr rfl hg (Finset.card_le_univ G)
      (sparse_match_bound _ _ _ G avoid X Y hX hY hM)
  · exact budget_single hn hr rfl (distinct_tags_bound _ _ _ ht X Y hX hY hM)
