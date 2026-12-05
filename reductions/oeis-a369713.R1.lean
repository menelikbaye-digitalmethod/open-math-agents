import OMAStatements.S_oeis_a369713


/-! Cardinality decreases strictly under proper coarsening of multiplicative partitions. -/

namespace A369713RefinementRank

private theorem cardBounds (blocks : Multiset (Multiset ℕ))
    (hpos : ∀ b ∈ blocks, 1 ≤ b.card) :
    blocks.card ≤ blocks.sum.card ∧
      (blocks.card = blocks.sum.card → blocks.sum = blocks.map Multiset.prod) := by
  induction blocks using Multiset.induction_on with
  | empty => simp
  | cons b bs ih =>
    have hb : 1 ≤ b.card := hpos _ (by simp)
    have hbs : ∀ a ∈ bs, 1 ≤ a.card := fun a ha => hpos a (by simp [ha])
    obtain ⟨hile, hieq⟩ := ih hbs
    simp only [Multiset.card_cons,Multiset.sum_cons,Multiset.card_add,Multiset.map_cons]
    constructor
    · omega
    · intro he
      have hc : b.card=1 := by omega
      have ht : bs.card=bs.sum.card := by omega
      obtain ⟨j,rfl⟩ := Multiset.card_eq_one.mp hc
      simp [hieq ht, Multiset.singleton_add]

theorem properCoarsening_card_lt {x y : Multiset ℕ}
    (hy : ∀ a ∈ y, 1 < a) (hne : x ≠ y)
    (h : ∃ blocks : Multiset (Multiset ℕ), blocks.sum = x ∧ blocks.map Multiset.prod = y) :
    y.card < x.card := by
  obtain ⟨blocks,rfl,rfl⟩ := h
  have hpos (b : Multiset ℕ) (hb : b ∈ blocks) : 1 ≤ b.card := by
    have hp := hy b.prod (Multiset.mem_map.mpr ⟨b,hb,rfl⟩)
    by_contra hn
    have hc : b.card=0 := by omega
    have hz : b=0 := Multiset.card_eq_zero.mp hc
    simp [hz] at hp
  obtain ⟨hle,heq⟩ := cardBounds blocks hpos
  rw [Multiset.card_map]
  exact lt_of_le_of_ne hle (fun h => hne (heq h))

end A369713RefinementRank


namespace A369713RecurrenceExists

open OMA.S_oeis_a369713
open Classical

theorem factor_gt_one {n a : ℕ} {y : Multiset ℕ}
    (hy : y ∈ factorizations n) (ha : a ∈ y) : 1 < a := by
  unfold factorizations at hy
  obtain ⟨k,_,hk⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hy).1
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hk
  exact (Finset.mem_Icc.mp (Finset.mem_sym_iff.mp hz a ha)).1

private theorem factors_card_le_prod (s : Multiset ℕ)
    (hs : ∀ a ∈ s, 1<a) : s.card ≤ s.prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha := hs a (by simp)
    have hs' : ∀ b ∈ s, 1<b := fun b hb => hs b (by simp [hb])
    have hc := ih hs'
    have hpos : 0 < s.prod := Multiset.prod_pos (fun b hb =>
      lt_trans Nat.zero_lt_one (hs' b hb))
    rw [Multiset.card_cons,Multiset.prod_cons]
    nlinarith

theorem mem_factorizations_iff {n : ℕ} {x : Multiset ℕ} (hn : 0<n) :
    x ∈ factorizations n ↔ x.prod=n ∧ ∀ a ∈ x, 1<a := by
  constructor
  · intro h
    exact ⟨(Finset.mem_filter.mp h).2,fun _ => factor_gt_one h⟩
  · rintro ⟨hprod,hs⟩
    have hlen := factors_card_le_prod x hs
    have hcard : x.card < n+1 := by omega
    let t : Sym ℕ x.card := ⟨x,rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ?_,hprod⟩
    refine ⟨x.card,Finset.mem_range.mpr hcard,Finset.mem_image.mpr ⟨t,?_,rfl⟩⟩
    apply Finset.mem_sym_iff.mpr
    intro a ha
    have hmem : a∈x := ha
    have hdiv : a ∣ n := hprod ▸ Multiset.dvd_prod hmem
    exact Finset.mem_Icc.mpr ⟨hs a hmem,Nat.le_of_dvd hn hdiv⟩

theorem refines_prod {x y : Multiset ℕ} (h : Refines x y) : x.prod=y.prod := by
  obtain ⟨blocks,rfl,rfl⟩ := h
  induction blocks using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [Multiset.prod_add,ih]

private def topFor (n : ℕ) : Multiset ℕ :=
  if n=1 then 0 else {n}

private noncomputable def properCoarsenings (n : ℕ) (x : Multiset ℕ) :
    Finset (Multiset ℕ) :=
  (factorizations n).filter fun y => x ≠ y ∧ Refines x y

private noncomputable def mobius (n : ℕ) (x : Multiset ℕ) : ℤ :=
  if x = topFor n then 1 else
    -(∑ y ∈ (properCoarsenings n x).attach, mobius n y.val)
termination_by x.card
decreasing_by
  rename_i y
  have hy := Finset.mem_filter.mp y.property
  exact A369713RefinementRank.properCoarsening_card_lt
    (fun a ha => factor_gt_one hy.1 ha) hy.2.1 hy.2.2

theorem follows (n : ℕ) : FollowsMoebius n (mobius n) := by
  change mobius n (topFor n)=1 ∧ ∀ x ∈ factorizations n, x ≠ topFor n →
    mobius n x= -(∑ y ∈ properCoarsenings n x, mobius n y)
  constructor
  · rw [mobius,if_pos rfl]
  · intro x _hxmem hx
    rw [mobius,if_neg hx,Finset.sum_attach (properCoarsenings n x) (mobius n)]

theorem unique_on_factorizations {n : ℕ} {f g : Multiset ℕ → ℤ}
    (hf : FollowsMoebius n f) (hg : FollowsMoebius n g)
    {x : Multiset ℕ} (hx : x ∈ factorizations n) : f x=g x := by
  change f (topFor n)=1 ∧ ∀ x ∈ factorizations n, x ≠ topFor n →
    f x= -(∑ y ∈ properCoarsenings n x, f y) at hf
  change g (topFor n)=1 ∧ ∀ x ∈ factorizations n, x ≠ topFor n →
    g x= -(∑ y ∈ properCoarsenings n x, g y) at hg
  suffices all : ∀ k : ℕ, ∀ x : Multiset ℕ, x.card=k →
      x ∈ factorizations n → f x=g x by
    exact all _ x rfl hx
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro x hk hx
    by_cases htop : x=topFor n
    · subst x
      exact hf.1.trans hg.1.symm
    rw [hf.2 x hx htop,hg.2 x hx htop]
    apply congrArg Neg.neg
    apply Finset.sum_congr rfl
    intro y hy
    have hy' := Finset.mem_filter.mp hy
    have hylt : y.card < x.card :=
      A369713RefinementRank.properCoarsening_card_lt
        (fun a ha => factor_gt_one hy'.1 ha) hy'.2.1 hy'.2.2
    exact ih y.card (by rwa [hk] at hylt) y rfl hy'.1

end A369713RecurrenceExists



/-! Stripping the marked factor commutes with the coarsening relation in A369713. -/

namespace A369713MarkedGrouping

open Multiset

/-- A grouping witness in the registered definition of refinement. -/
private def Refines (x y : Multiset ℕ) : Prop :=
  ∃ blocks : Multiset (Multiset ℕ), blocks.sum = x ∧ blocks.map Multiset.prod = y

private theorem exists_block {w : ℕ} {blocks : Multiset (Multiset ℕ)}
    (hw : w ∈ blocks.sum) : ∃ b ∈ blocks, w ∈ b := by
  induction blocks using Multiset.induction_on with
  | empty => simp at hw
  | cons b bs ih =>
    rw [Multiset.sum_cons, Multiset.mem_add] at hw
    rcases hw with h | h
    · exact ⟨b,by simp,h⟩
    · obtain ⟨a,ha,ham⟩ := ih h
      exact ⟨a,by simp [ha],ham⟩

private theorem eq_zero_of_prod_eq_one {s : Multiset ℕ}
    (hs : ∀ x ∈ s, 1 < x) (h : s.prod=1) : s=0 := by
  by_contra hn
  obtain ⟨a,ha⟩ := Multiset.exists_mem_of_ne_zero hn
  have hd := Multiset.dvd_prod ha
  rw [h] at hd
  have he := Nat.dvd_one.mp hd
  exact (ne_of_gt (hs a ha)) he

/-- A coarsening of the unmarked factors becomes a marked coarsening by
leaving the marker alone or by absorbing the block of product d. -/
theorem mark {w d : ℕ} {s t : Multiset ℕ}
    (h : Refines s (if d=1 then t else d ::ₘ t)) :
    Refines (w ::ₘ s) ((w*d) ::ₘ t) := by
  obtain ⟨blocks,hs,hprod⟩ := h
  by_cases hd : d=1
  · subst d
    refine ⟨{w} ::ₘ blocks,?_,?_⟩
    · simp [hs,Multiset.singleton_add]
    · simpa using hprod
  · rw [if_neg hd] at hprod
    have hdm : d ∈ blocks.map Multiset.prod := by rw [hprod]; simp
    obtain ⟨b,hb,hdp⟩ := Multiset.mem_map.mp hdm
    let rest := blocks.erase b
    have hsplit : b ::ₘ rest = blocks := Multiset.cons_erase hb
    have hsum : b + rest.sum=s := by
      simpa only [Multiset.sum_cons] using (congrArg Multiset.sum hsplit).trans hs
    have hrest : rest.map Multiset.prod=t := by
      have hmap := (congrArg (Multiset.map Multiset.prod) hsplit).trans hprod
      simpa only [Multiset.map_cons,hdp,Multiset.cons_inj_right] using hmap
    refine ⟨(w ::ₘ b) ::ₘ rest,?_,?_⟩
    · simp [Multiset.cons_add,hsum]
    · simp [hdp,hrest]

/-- The marked output has exactly the coarsening obtained by stripping the
mark from its input block. A marker may contain any positive power of q. -/
theorem strip {q w d : ℕ} {s t : Multiset ℕ} (hw : 0<w) (hq : q∣w)
    (hs : ∀ x ∈ s, 1<x) (ht : ∀ x ∈ t, ¬q∣x)
    (h : Refines (w ::ₘ s) ((w*d) ::ₘ t)) :
    Refines s (if d=1 then t else d ::ₘ t) := by
  obtain ⟨blocks,hsum,hprod⟩ := h
  have hwm : w∈blocks.sum := by rw [hsum]; simp
  obtain ⟨b,hb,hwb⟩ := exists_block hwm
  let rest := blocks.erase b
  let ordinary := b.erase w
  have hsplit : b ::ₘ rest=blocks := Multiset.cons_erase hb
  have hstrip : w ::ₘ ordinary=b := Multiset.cons_erase hwb
  have hbp : b.prod=w*d := by
    have hmem : b.prod ∈ (w*d) ::ₘ t := by
      rw [←hprod]
      exact Multiset.mem_map.mpr ⟨b,hb,rfl⟩
    rcases Multiset.mem_cons.mp hmem with h | h
    · exact h
    · exact (ht _ h (hq.trans (Multiset.dvd_prod hwb))).elim
  have htprod : rest.map Multiset.prod=t := by
    have hmap := (congrArg (Multiset.map Multiset.prod) hsplit).trans hprod
    simpa only [Multiset.map_cons,hbp,Multiset.cons_inj_right] using hmap
  have hsum' : ordinary+rest.sum=s := by
    have hh := (congrArg Multiset.sum hsplit).trans hsum
    rw [Multiset.sum_cons,←hstrip,Multiset.cons_add] at hh
    exact (Multiset.cons_inj_right w).mp hh
  have hordinary : ordinary.prod=d := by
    have he : w*ordinary.prod=w*d := (Multiset.prod_erase hwb).trans hbp
    exact (Nat.mul_left_cancel hw he)
  by_cases hd : d=1
  · rw [if_pos hd]
    have hzero : ordinary=0 := eq_zero_of_prod_eq_one (fun a ha =>
      hs a (hsum' ▸ Multiset.mem_add.mpr (Or.inl ha))) (hordinary.trans hd)
    exact ⟨rest,by simpa [hzero] using hsum',htprod⟩
  · rw [if_neg hd]
    exact ⟨ordinary ::ₘ rest,by simpa only [Multiset.sum_cons] using hsum',by simp [hordinary,htprod]⟩

theorem marked_iff {q w d : ℕ} {s t : Multiset ℕ} (hw : 0<w) (hq : q∣w)
    (hs : ∀ x ∈ s, 1<x) (ht : ∀ x ∈ t, ¬q∣x) :
    Refines (w ::ₘ s) ((w*d) ::ₘ t) ↔ Refines s (if d=1 then t else d ::ₘ t) :=
  ⟨strip hw hq hs ht,mark⟩

theorem prod_not_dvd {q : ℕ} (hq : q.Prime) {s : Multiset ℕ}
    (hs : ∀ a ∈ s, ¬q∣a) : ¬q∣s.prod := by
  induction s using Multiset.induction_on with
  | empty => simpa using hq.not_dvd_one
  | cons a s ih =>
    rw [Multiset.prod_cons]
    exact hq.not_dvd_mul (hs a (by simp)) (ih (fun b hb => hs b (by simp [hb])))

/-- Every coarsening retains exactly one factor carrying q, with the
original marked factor as a divisor. -/
theorem coarsen_marked {q w : ℕ} {s y : Multiset ℕ}
    (hq : q.Prime) (hqmark : q∣w) (hw : 0<w)
    (hs : ∀ a ∈ s, 1<a) (hsq : ∀ a ∈ s, ¬q∣a)
    (h : Refines (w ::ₘ s) y) :
    ∃ d : ℕ, ∃ t : Multiset ℕ, 0<d ∧ y=(w*d) ::ₘ t ∧
      (∀ a ∈ t, ¬q∣a) ∧ Refines s (if d=1 then t else d ::ₘ t) := by
  obtain ⟨blocks,hx,hy⟩ := h
  have hm : w∈blocks.sum := by rw [hx]; simp
  obtain ⟨b,hb,hwb⟩ := exists_block hm
  let rest := blocks.erase b
  let ordinary := b.erase w
  have hblocks : b ::ₘ rest=blocks := Multiset.cons_erase hb
  have hmarked : w ::ₘ ordinary=b := Multiset.cons_erase hwb
  have hsum : ordinary+rest.sum=s := by
    have hh := (congrArg Multiset.sum hblocks).trans hx
    rw [Multiset.sum_cons,←hmarked,Multiset.cons_add] at hh
    exact (Multiset.cons_inj_right w).mp hh
  have hpos : 0<ordinary.prod :=
    Multiset.prod_pos (fun a ha =>
      lt_trans Nat.zero_lt_one (hs a (hsum ▸ Multiset.mem_add.mpr (Or.inl ha))))
  have hfree : ∀ a ∈ rest.map Multiset.prod, ¬q∣a := by
    intro a ha
    obtain ⟨g,hg,rfl⟩ := Multiset.mem_map.mp ha
    refine prod_not_dvd hq (fun x hxm => hsq x ?_)
    have sm : x∈rest.sum := Multiset.mem_join.mpr ⟨g,hg,hxm⟩
    exact hsum ▸ Multiset.mem_add.mpr (Or.inr sm)
  have hout : y=(w*ordinary.prod) ::ₘ rest.map Multiset.prod := by
    rw [←hy,←hblocks,Multiset.map_cons,←hmarked,Multiset.prod_cons]
  refine ⟨ordinary.prod,rest.map Multiset.prod,hpos,hout,hfree,?_⟩
  apply strip hw hqmark hs hfree
  exact ⟨blocks,hx,hy.trans hout⟩

end A369713MarkedGrouping



/-! A sign-reversing bijection on ordered coarsenings with one marked factor. -/

namespace A369713PointedFibre

/-- Remove the fixed marked factor. An absorbed ordinary product appears first. -/
private def strip (p : ℕ × List ℕ) : List ℕ :=
  if p.1=1 then p.2 else p.1 :: p.2

/-- The two members of a fibre differ by absorption of its first factor. -/
private def options (x : ℕ) (xs : List ℕ) (i : Bool) : ℕ × List ℕ :=
  if i then (1,x::xs) else (x,xs)

theorem strip_options {x : ℕ} (hx : x≠1) (xs : List ℕ) (i : Bool) :
    strip (options x xs i)=x::xs := by
  cases i <;> simp [strip,options,hx]

theorem fibre_iff {p : ℕ × List ℕ} {x : ℕ} (hx : x≠1) (xs : List ℕ) :
    strip p=x::xs ↔ ∃ i : Bool, p=options x xs i := by
  constructor
  · rcases p with ⟨a,l⟩
    by_cases ha : a=1
    · subst a
      intro h
      exact ⟨true,by simpa [strip,options] using h⟩
    · intro h
      have h' : a::l=x::xs := by simpa [strip,ha] using h
      have he := List.cons.inj h'
      exact ⟨false,by simp [options,he.1,he.2]⟩
  · rintro ⟨i,rfl⟩
    exact strip_options hx xs i

theorem fibreSigns (x : ℕ) (xs : List ℕ) :
    (-1:ℤ)^(options x xs false).2.length + (-1:ℤ)^(options x xs true).2.length = 0 := by
  simp [options,pow_succ]

/-- Every nonempty stripped list contributes a cancelling pair. -/
theorem sum_cancel (marked : Finset (ℕ × List ℕ)) (stripped : Finset (List ℕ))
    (hmem : ∀ p : ℕ × List ℕ, p ∈ marked ↔ strip p ∈ stripped)
    (hnonempty : ∀ l ∈ stripped, ∃ x xs, x≠1 ∧ l=x::xs) :
    (∑ p ∈ marked, (-1:ℤ)^p.2.length)=0 := by
  have hsum (l : List ℕ) (hl : l ∈ stripped) :
      (∑ p ∈ marked.filter (fun p => strip p=l), (-1:ℤ)^p.2.length)=0 := by
    obtain ⟨x,xs,hx,rfl⟩ := hnonempty l hl
    have he :
        marked.filter (fun p => strip p=x::xs) =
          {options x xs false, options x xs true} := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hp
        obtain ⟨i,rfl⟩ := (fibre_iff hx xs).mp hp.2
        cases i
        · exact Or.inl rfl
        · exact Or.inr rfl
      · intro ho
        obtain ⟨i,rfl⟩ : ∃ i : Bool, p=options x xs i := by
          rcases ho with h | h
          · exact ⟨false,h⟩
          · exact ⟨true,h⟩
        have hh := strip_options hx xs i
        exact ⟨(hmem _).mpr (by rw [hh]; exact hl),hh⟩
    have hdistinct : options x xs false ≠ options x xs true := by
      intro h
      exact hx (by simpa [options] using congrArg Prod.fst h)
    rw [he, Finset.sum_pair hdistinct]
    exact fibreSigns x xs
  rw [← Finset.sum_fiberwise_of_maps_to (s:=marked) (t:=stripped)
    (g:=strip) (fun p hp => (hmem p).mp hp) (fun p => (-1:ℤ)^p.2.length)]
  exact Finset.sum_eq_zero hsum

/-- The distinct ordered presentations of a multiset. -/
private noncomputable def orderings (s : Multiset ℕ) : Finset (List ℕ) :=
  s.toList.permutations.toFinset

theorem mem_orderings {s : Multiset ℕ} {l : List ℕ} :
    l ∈ orderings s ↔ (l : Multiset ℕ)=s := by
  rw [orderings,List.mem_toFinset,List.mem_permutations,← Multiset.coe_eq_coe,Multiset.coe_toList]

end A369713PointedFibre


namespace A369713PointedDomain

open Multiset Classical
open OMA.S_oeis_a369713
open A369713RecurrenceExists
open A369713PointedFibre

/-- All ordered presentations of coarsenings of the unmarked input. -/
private noncomputable def orderedCoarsenings (s : Multiset ℕ) : Finset (List ℕ) :=
  ((factorizations s.prod).filter (Refines s)).biUnion orderings

theorem mem_orderedCoarsenings {s : Multiset ℕ} {l : List ℕ} :
    l ∈ orderedCoarsenings s ↔
      (l : Multiset ℕ) ∈ factorizations s.prod ∧ Refines s (l : Multiset ℕ) := by
  simp only [orderedCoarsenings,Finset.mem_biUnion,Finset.mem_filter,mem_orderings]
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact hz
  · intro h
    exact ⟨_,h,rfl⟩

/-- Restore the marked factor after possibly multiplying it by the
first factor in the stripped presentation. -/
private def restore (w : ℕ) (p : ℕ × List ℕ) : Multiset ℕ :=
  (w*p.1) ::ₘ (p.2 : Multiset ℕ)

private theorem stripped_coe (d : ℕ) (l : List ℕ) :
    (strip (d,l) : Multiset ℕ) = if d=1 then (l : Multiset ℕ) else d ::ₘ (l : Multiset ℕ) := by
  by_cases h : d=1 <;> simp [strip,h]

/-- Membership in the stripped domain is exactly membership in the
corresponding family of coarsenings with one distinguished factor. -/
theorem strip_domain_iff {q w : ℕ} {s : Multiset ℕ} (hq : q.Prime)
    (hw : 1<w) (hqw : q∣w) (hs : ∀ a ∈ s, 1<a)
    (hfree : ∀ a ∈ s, ¬q∣a) (p : ℕ × List ℕ) :
    strip p ∈ orderedCoarsenings s ↔
      0<p.1 ∧ (∀ a ∈ (p.2 : Multiset ℕ), ¬q∣a) ∧
      restore w p ∈ factorizations (w*s.prod) ∧
      Refines (w ::ₘ s) (restore w p) := by
  rcases p with ⟨d,l⟩
  have hspos : 0<s.prod := Multiset.prod_pos (fun a ha => lt_trans Nat.zero_lt_one (hs a ha))
  have hwpos := lt_trans Nat.zero_lt_one hw
  have hprodpos : 0<w*s.prod := Nat.mul_pos hwpos hspos
  have hl_sub : ∀ a ∈ (l : Multiset ℕ), a ∈ (strip (d,l) : Multiset ℕ) := by
    intro a ha
    rw [stripped_coe]
    by_cases hd : d=1
    · rw [if_pos hd]
      exact ha
    · rw [if_neg hd]
      exact Multiset.mem_cons_of_mem ha
  rw [mem_orderedCoarsenings]
  constructor
  · rintro ⟨hfactor,hcoarsen⟩
    have input := (mem_factorizations_iff hspos).mp hfactor
    have hdpos : 0<d := by
      by_cases hd : d=1
      · omega
      · have hmem : d ∈ (strip (d,l) : Multiset ℕ) := by
          rw [stripped_coe,if_neg hd]
          simp
        exact lt_trans Nat.zero_lt_one (input.2 _ hmem)
    have hl_gt (a : ℕ) (ha : a ∈ (l : Multiset ℕ)) : 1<a :=
      input.2 _ (hl_sub a ha)
    have hfree' (a : ℕ) (ha : a ∈ (l : Multiset ℕ)) : ¬q∣a := by
      intro hqa
      apply A369713MarkedGrouping.prod_not_dvd hq hfree
      rw [←input.1]
      exact hqa.trans (Multiset.dvd_prod (hl_sub a ha))
    have hcoarsen' : Refines (w ::ₘ s) (restore w (d,l)) := by
      apply A369713MarkedGrouping.mark
      rw [←stripped_coe]
      exact hcoarsen
    have hnewProd : (restore w (d,l)).prod=w*s.prod := by
      rw [← refines_prod hcoarsen',Multiset.prod_cons]
    refine ⟨hdpos,hfree', (mem_factorizations_iff hprodpos).mpr ⟨hnewProd,?_⟩,hcoarsen'⟩
    intro a ha
    change a ∈ (w*d) ::ₘ (l : Multiset ℕ) at ha
    rcases Multiset.mem_cons.mp ha with h|h
    · rw [h]
      nlinarith
    · exact hl_gt a h
  · rintro ⟨hdpos,hfree',hfactor,hcoarsen⟩
    have hcoarsen' : Refines s (strip (d,l) : Multiset ℕ) := by
      rw [stripped_coe]
      exact A369713MarkedGrouping.strip hwpos hqw hs hfree' hcoarsen
    have hl_gt (a : ℕ) (ha : a ∈ (l : Multiset ℕ)) : 1<a :=
      factor_gt_one hfactor (Multiset.mem_cons_of_mem ha)
    refine ⟨(mem_factorizations_iff hspos).mpr ⟨(refines_prod hcoarsen').symm,?_⟩,hcoarsen'⟩
    intro a ha
    rw [stripped_coe] at ha
    by_cases hd : d=1
    · rw [if_pos hd] at ha
      exact hl_gt _ ha
    · rw [if_neg hd] at ha
      rcases Multiset.mem_cons.mp ha with h|h
      · omega
      · exact hl_gt _ h

end A369713PointedDomain


namespace A369713PointedDomain

open Multiset Classical
open OMA.S_oeis_a369713
open A369713RecurrenceExists
open A369713PointedFibre

private theorem ordered_has_first {s : Multiset ℕ} (hs0 : s≠0) :
    ∀ l ∈ orderedCoarsenings s, ∃ a t, a≠1 ∧ l=a::t := by
  intro l hl
  obtain ⟨hm,hr⟩ := mem_orderedCoarsenings.mp hl
  cases l with
  | nil =>
    obtain ⟨b,hb,hout⟩ := hr
    have hzero : b=0 := Multiset.map_eq_zero.mp hout
    exact (hs0 (by simpa [hzero] using hb.symm)).elim
  | cons a t =>
    exact ⟨a,t,(ne_of_gt (factor_gt_one hm (by simp))),rfl⟩

private def lifts : List ℕ → Finset (ℕ × List ℕ)
  | [] => ∅
  | a::t => {options a t false,options a t true}

private noncomputable def arrangements (s : Multiset ℕ) : Finset (ℕ × List ℕ) :=
  (orderedCoarsenings s).biUnion lifts

theorem mem_arrangements {s : Multiset ℕ} (hs0 : s≠0) (p : ℕ × List ℕ) :
    p ∈ arrangements s ↔ strip p ∈ orderedCoarsenings s := by
  rw [arrangements,Finset.mem_biUnion]
  constructor
  · rintro ⟨l,hl,hp⟩
    obtain ⟨a,t,ha,rfl⟩ := ordered_has_first hs0 l hl
    have hs : p=options a t false ∨ p=options a t true := by simpa [lifts] using hp
    rcases hs with rfl|rfl <;> rwa [strip_options ha]
  · intro hl
    obtain ⟨a,t,ha,hstrip⟩ := ordered_has_first hs0 (strip p) hl
    obtain ⟨i,hi⟩ := (fibre_iff ha t).mp hstrip
    refine ⟨strip p,hl,?_⟩
    rw [hstrip,hi]
    cases i <;> simp [lifts]

private noncomputable def marker (q : ℕ) (y : Multiset ℕ) : ℕ :=
  (y.filter (fun a => q∣a)).toList.headD 1

theorem marker_cons {q a : ℕ} {t : Multiset ℕ} (ha : q∣a) (ht : ∀ z ∈ t, ¬q∣z) :
    marker q (a ::ₘ t)=a := by
  rw [marker,Multiset.filter_cons_of_pos _ ha,Multiset.filter_eq_nil.mpr ht]
  simp

private noncomputable def pointedWeight (q : ℕ) (y : Multiset ℕ) : ℤ :=
  let t := y.erase (marker q y)
  (-1:ℤ)^t.card * (orderings t).card

theorem pointedWeight_cons {q a : ℕ} {t : Multiset ℕ} (ha : q∣a) (ht : ∀ z ∈ t, ¬q∣z) :
    pointedWeight q (a ::ₘ t)=(-1:ℤ)^t.card*(orderings t).card := by
  simp [pointedWeight,marker_cons ha ht]

private noncomputable def coarsenings (w : ℕ) (s : Multiset ℕ) : Finset (Multiset ℕ) :=
  (factorizations (w*s.prod)).filter (Refines (w ::ₘ s))

/-- The signed count of all marked coarsenings vanishes when there is
an ordinary factor left to absorb into the marked block. -/
theorem weighted_sum_zero {q w : ℕ} {s : Multiset ℕ} (hq : q.Prime)
    (hw : 1<w) (hqw : q∣w) (hs : ∀ a ∈ s, 1<a)
    (hfree : ∀ a ∈ s, ¬q∣a) (hs0 : s≠0) :
    (∑ y ∈ coarsenings w s, pointedWeight q y)=0 := by
  have hwpos := lt_trans Nat.zero_lt_one hw
  have hsC (p : ℕ × List ℕ) :
      p∈arrangements s ↔
        0<p.1 ∧ (∀ a ∈ (p.2 : Multiset ℕ), ¬q∣a) ∧ restore w p ∈ coarsenings w s := by
    rw [mem_arrangements hs0,strip_domain_iff hq hw hqw hs hfree]
    simp only [coarsenings,Finset.mem_filter]
  have hfib (y : Multiset ℕ) (hy : y∈coarsenings w s) :
      (∑ p ∈ (arrangements s).filter (fun p => restore w p=y), (-1:ℤ)^p.2.length) =
        pointedWeight q y := by
    have hyr : Refines (w ::ₘ s) y := (Finset.mem_filter.mp hy).2
    obtain ⟨d,t,hd,hyrep,ht,_⟩ :=
      A369713MarkedGrouping.coarsen_marked hq hqw hwpos hs hfree hyr
    have hmarked : q∣w*d := hqw.trans (dvd_mul_right _ _)
    have hfilter :
        (arrangements s).filter (fun p => restore w p=y) =
          (orderings t).image (fun l => (d,l)) := by
      ext p
      rw [Finset.mem_filter,Finset.mem_image]
      constructor
      · rintro ⟨hp,hpy⟩
        have hm : w*p.1 ∈ (w*d) ::ₘ t := by
          rw [←hyrep,←hpy]
          simp [restore]
        have he : w*p.1=w*d := by
          rcases Multiset.mem_cons.mp hm with h | h
          · exact h
          · exact (ht _ h (hqw.trans (dvd_mul_right _ _))).elim
        have hd' : p.1=d := Nat.mul_left_cancel hwpos he
        have hl' : (p.2 : Multiset ℕ)=t := by
          rw [hyrep,restore,he] at hpy
          exact (Multiset.cons_inj_right _).mp hpy
        exact ⟨p.2,mem_orderings.mpr hl',Prod.ext hd'.symm rfl⟩
      · rintro ⟨l,hl,rfl⟩
        have he : restore w (d,l)=y := by
          rw [restore,mem_orderings.mp hl,hyrep]
        exact ⟨(hsC _).mpr ⟨hd,by rw [mem_orderings.mp hl]; exact ht,he ▸ hy⟩,he⟩
    rw [hfilter,Finset.sum_image (fun _ _ _ _ h => congrArg Prod.snd h),hyrep,pointedWeight_cons hmarked ht]
    calc
      _ = ∑ _ ∈ orderings t, (-1:ℤ)^t.card := by
        apply Finset.sum_congr rfl
        intro l hl
        have eq := congrArg Multiset.card (mem_orderings.mp hl)
        simpa using congrArg (fun k : ℕ => (-1:ℤ)^k) eq
      _ = _ := by simp [mul_comm]
  calc
    _ = ∑ y ∈ coarsenings w s, ∑ p ∈ (arrangements s).filter (fun p => restore w p=y),
        (-1:ℤ)^p.2.length := Finset.sum_congr rfl (fun y hy => (hfib y hy).symm)
    _ = ∑ p ∈ arrangements s, (-1:ℤ)^p.2.length :=
      Finset.sum_fiberwise_of_maps_to (fun p hp => ((hsC p).mp hp).2.2) _
    _ = 0 := sum_cancel _ _ (mem_arrangements hs0) (ordered_has_first hs0)

end A369713PointedDomain


namespace A369713PointedDomain

open Multiset Classical
open OMA.S_oeis_a369713
open A369713RecurrenceExists
open A369713PointedFibre

private theorem refines_self (x : Multiset ℕ) : Refines x x := by
  induction x using Multiset.induction_on with
  | empty => exact ⟨0,by simp,by simp⟩
  | cons a x ih =>
    obtain ⟨blocks,hs,hp⟩ := ih
    exact ⟨{a} ::ₘ blocks,by simp [hs,Multiset.singleton_add],by simp [hp]⟩

/-- The published pointed formula inside the registered factorization recurrence.
Only the localization of a prime in one input factor is required. -/
theorem pointed_formula {n q w : ℕ} {s : Multiset ℕ} {mu : Multiset ℕ → ℤ}
    (hn : 1<n) (hq : q.Prime) (hf : FollowsMoebius n mu)
    (hw : 1<w) (hqw : q∣w) (hs : ∀ a ∈ s, 1<a) (hfree : ∀ a ∈ s, ¬q∣a)
    (hprod : w*s.prod=n) :
    mu (w ::ₘ s)=pointedWeight q (w ::ₘ s) := by
  have hn' : n≠1 := by omega
  simp only [FollowsMoebius,if_neg hn'] at hf
  suffices all : ∀ k w : ℕ, ∀ s : Multiset ℕ, (w ::ₘ s).card=k →
      1<w → q∣w → (∀ a ∈ s, 1<a) → (∀ a ∈ s, ¬q∣a) →
      w*s.prod=n → mu (w ::ₘ s)=pointedWeight q (w ::ₘ s) by
    exact all _ w s rfl hw hqw hs hfree hprod
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro w s hcard hw hqw hs hfree hprod
    by_cases hs0 : s=0
    · subst s
      simp only [Multiset.prod_zero,mul_one] at hprod
      subst w
      rw [show n ::ₘ (0 : Multiset ℕ)={n} by rfl,hf.1]
      change 1=pointedWeight q (n ::ₘ 0)
      rw [pointedWeight_cons hqw (by simp)]
      simp [orderings]
    let x := w ::ₘ s
    have hx : x ∈ factorizations n := by
      apply (mem_factorizations_iff (by omega : 0<n)).mpr
      refine ⟨by simpa [x] using hprod,?_⟩
      intro a ha
      rcases Multiset.mem_cons.mp ha with h|h
      · simpa [h] using hw
      · exact hs _ h
    have hxTop : x≠{n} := by
      intro he
      have hc := congrArg Multiset.card he
      change (w ::ₘ s).card = ({n} : Multiset ℕ).card at hc
      simp only [Multiset.card_cons,Multiset.card_singleton] at hc
      exact hs0 (Multiset.card_eq_zero.mp (by omega))
    have hxc : x ∈ coarsenings w s := by
      apply Finset.mem_filter.mpr
      exact ⟨by simpa [hprod] using hx,refines_self x⟩
    have herase :
        (coarsenings w s).erase x =
          (factorizations n).filter (fun y => x≠y ∧ Refines x y) := by
      ext y
      simp [coarsenings,x,hprod,Finset.mem_erase,and_left_comm,ne_comm]
    have hyPointed (y : Multiset ℕ) (hy : y ∈ (coarsenings w s).erase x) :
        mu y=pointedWeight q y := by
      have hyc := Finset.mem_of_mem_erase hy
      have hyr : Refines x y := (Finset.mem_filter.mp hyc).2
      have hyf : y∈factorizations n := by
        simpa [hprod] using (Finset.mem_filter.mp hyc).1
      have hyne : x≠y := Ne.symm (Finset.ne_of_mem_erase hy)
      have hlt : y.card < k := hcard ▸
        A369713RefinementRank.properCoarsening_card_lt
          (fun a ha => factor_gt_one hyf ha) hyne hyr
      obtain ⟨d,t,hd,hyrep,htfree,_⟩ :=
        A369713MarkedGrouping.coarsen_marked hq hqw (by omega) hs hfree hyr
      have htd (a : ℕ) (ha : a∈t) : 1<a := by
        apply factor_gt_one hyf
        rw [hyrep]
        exact Multiset.mem_cons_of_mem ha
      have hprod' : (w*d)*t.prod=n := by
        have hp := ((mem_factorizations_iff (by omega : 0<n)).mp hyf).1
        simpa [hyrep,Multiset.prod_cons] using hp
      rw [hyrep]
      exact ih y.card hlt (w*d) t (by rw [hyrep])
        (by nlinarith) (hqw.trans (dvd_mul_right _ _)) htd htfree hprod'
    have hzero := weighted_sum_zero hq hw hqw hs hfree hs0
    have hsummed : (∑ y ∈ (coarsenings w s).erase x, pointedWeight q y)
        + pointedWeight q x=0 := by
      rw [Finset.sum_erase_add _ _ hxc]
      exact hzero
    change mu x=pointedWeight q x
    rw [hf.2 x hx hxTop,←herase]
    have hsum : (∑ y ∈ (coarsenings w s).erase x, mu y) =
        (∑ y ∈ (coarsenings w s).erase x, pointedWeight q y) :=
      Finset.sum_congr rfl hyPointed
    rw [hsum]
    omega

end A369713PointedDomain

namespace A369713OrderedFactors

private theorem reciprocal_sum (k : ℕ) :
    (∑ j ∈ Finset.range k, (1:ℚ) / ((j+2 : ℕ):ℚ)^2) ≤
      1 - 1/((k+1 : ℕ):ℚ) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
      rw [Finset.sum_range_succ]
      have hk : 0 < (k:ℚ)+1 := by positivity
      have hk' : 0 < (k:ℚ)+2 := by positivity
      have hterm : (1:ℚ)/((k:ℚ)+2)^2 ≤ 1/(((k:ℚ)+1)*((k:ℚ)+2)) := by
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        nlinarith
      have heq : (1:ℚ)/(((k:ℚ)+1)*((k:ℚ)+2)) =
          1/((k:ℚ)+1)-1/((k:ℚ)+2) := by
        field_simp
        ring
      push_cast at ih ⊢
      have hs : (k:ℚ)+1+1 = (k:ℚ)+2 := by ring
      rw [hs]
      linarith [hterm.trans_eq heq]

/-- Index j represents the possible first factor j + 2. -/
private def firstFactors (n : ℕ) : Finset ℕ :=
  (Finset.range (n-1)).filter fun j => (j+2) ∣ n

theorem count_le_sq (count : ℕ → ℕ) (hone : count 1=1)
    (hrec : ∀ n : ℕ, 1 < n →
      count n=∑ j ∈ firstFactors n, count (n/(j+2))) :
    ∀ n : ℕ, 0 < n → count n ≤ n^2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hn1 : n=1
    · simp [hn1,hone]
    have hn2 : 1 < n := by omega
    let s := firstFactors n
    have hsum : (∑ j ∈ s, (1:ℚ)/((j+2:ℕ):ℚ)^2) ≤ 1 := by
      have hsub : s ⊆ Finset.range (n-1) := Finset.filter_subset _ _
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans ?_
      have hp : (0:ℚ) ≤ 1/((n-1+1:ℕ):ℚ) := by positivity
      exact (reciprocal_sum (n-1)).trans (sub_le_self _ hp)
    rw [hrec n hn2]
    suffices h : (∑ j ∈ s, (count (n/(j+2)):ℚ)) ≤ (n:ℚ)^2 by
      exact_mod_cast h
    calc
      _ ≤ ∑ j ∈ s, ((n:ℚ)^2) * ((1:ℚ)/((j+2:ℕ):ℚ)^2) := by
        apply Finset.sum_le_sum
        intro j hj
        have hd : (j+2) ∣ n := (Finset.mem_filter.mp hj).2
        have hlt : n/(j+2) < n := Nat.div_lt_self hn (by omega)
        have hpos : 0 < n/(j+2) := Nat.div_pos (Nat.le_of_dvd hn hd) (by omega)
        have q : (((n/(j+2):ℕ):ℚ)) * ((j+2:ℕ):ℚ) = (n:ℚ) := by
          exact_mod_cast Nat.div_mul_cancel hd
        have hden : (0:ℚ) < ((j+2:ℕ):ℚ) := by positivity
        have hquot : ((n/(j+2):ℕ):ℚ) = (n:ℚ)/((j+2:ℕ):ℚ) := (eq_div_iff hden.ne').mpr q
        have hbound : (count (n/(j+2)):ℚ) ≤ ((n/(j+2):ℕ):ℚ)^2 := by
          exact_mod_cast ih _ hlt hpos
        refine hbound.trans_eq ?_
        rw [hquot]
        ring
      _ = (n:ℚ)^2 * (∑ j ∈ s, (1:ℚ)/((j+2:ℕ):ℚ)^2) := by rw [Finset.mul_sum]
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hsum (sq_nonneg (n:ℚ))]

/-- The divisor recurrence for ordered factorizations, with the empty
factorization counted once at one. -/
private def orderedCount (n : ℕ) : ℕ :=
  if h : 1 < n then
    ∑ j ∈ (firstFactors n).attach, orderedCount (n/(j.val+2))
  else if n=1 then 1 else 0
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by omega)

theorem orderedCount_one : orderedCount 1=1 := by
  rw [orderedCount]
  norm_num

theorem orderedCount_step (n : ℕ) (hn : 1 < n) :
    orderedCount n=∑ j ∈ firstFactors n, orderedCount (n/(j+2)) := by
  rw [orderedCount,dif_pos hn]
  exact Finset.sum_attach (firstFactors n) (fun j : ℕ => orderedCount (n/(j+2)))

theorem orderedCount_le_sq {n : ℕ} (hn : 0 < n) : orderedCount n ≤ n^2 :=
  count_le_sq orderedCount orderedCount_one orderedCount_step n hn

/-- The published simple-prime identity implies a quadratic bound, once
connected to the registered Möbius sum. -/
theorem simplePrimeBound {n p total : ℕ} (hn : 0 < n) (hp : p.Prime) (hd : p ∣ n)
    (formula : total=2*orderedCount (n/p)) : total ≤ n^2 := by
  have hm : 0 < n/p := Nat.div_pos (Nat.le_of_dvd hn hd) hp.pos
  rw [formula]
  calc
    _ ≤ 2*(n/p)^2 := Nat.mul_le_mul_left _ (orderedCount_le_sq hm)
    _ ≤ p^2*(n/p)^2 := Nat.mul_le_mul_right _ (by have := hp.two_le; nlinarith)
    _ = n^2 := by rw [← mul_pow,Nat.mul_comm p,Nat.div_mul_cancel hd]

end A369713OrderedFactors
namespace A369713OrderedFactors

open Multiset Classical
open OMA.S_oeis_a369713
open A369713RecurrenceExists
open A369713PointedFibre

/-- All ordered factorizations over the registered factorization finset. -/
private noncomputable def orderedFacts (n : ℕ) : Finset (List ℕ) :=
  (factorizations n).biUnion orderings

theorem mem_orderedFacts {n : ℕ} {l : List ℕ} :
    l ∈ orderedFacts n ↔ (l : Multiset ℕ) ∈ factorizations n := by
  simp only [orderedFacts,Finset.mem_biUnion,mem_orderings]
  constructor
  · rintro ⟨x,h,rfl⟩
    exact h
  · intro h
    exact ⟨_,h,rfl⟩

theorem orderedFacts_one : orderedFacts 1 = {[]} := by
  ext l
  rw [mem_orderedFacts,mem_factorizations_iff (by decide : 0<1),Finset.mem_singleton]
  cases l with
  | nil => simp
  | cons a l =>
    constructor
    · rintro ⟨hp,hs⟩
      have ha : a∈ ((a::l : List ℕ) : Multiset ℕ) := by simp
      have hd : a∣1 := hp ▸ Multiset.dvd_prod ha
      exact False.elim ((ne_of_gt (hs _ ha)) (Nat.dvd_one.mp hd))
    · simp

private noncomputable def factorizationsBeginningWith (n j : ℕ) : Finset (List ℕ) :=
  (orderedFacts (n/(j+2))).image (List.cons (j+2))

theorem orderedFacts_partition (n : ℕ) (hn : 1<n) :
    orderedFacts n = (firstFactors n).biUnion (factorizationsBeginningWith n) := by
  have hnpos : 0<n := by omega
  ext l
  constructor
  · intro hl
    obtain ⟨hp,hs⟩ := (mem_factorizations_iff hnpos).mp (mem_orderedFacts.mp hl)
    cases l with
    | nil =>
      simp at hp
      omega
    | cons a t =>
      have hta : a ∈ ((a::t : List ℕ) : Multiset ℕ) := by simp
      have ha : 1<a := hs _ hta
      have hd : a∣n := hp ▸ Multiset.dvd_prod hta
      have han : a≤n := Nat.le_of_dvd hnpos hd
      let j := a-2
      have hj : j+2=a := by dsimp [j]; omega
      have hfj : j ∈ firstFactors n := by
        apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_range.mpr (by dsimp [j]; omega),hj.symm ▸ hd⟩
      refine Finset.mem_biUnion.mpr ⟨j,hfj,Finset.mem_image.mpr ⟨t,?_,by rw [hj]⟩⟩
      rw [hj,mem_orderedFacts,mem_factorizations_iff (Nat.div_pos han (by omega))]
      constructor
      · apply Nat.mul_left_cancel (by omega : 0<a)
        calc
          a*(t : Multiset ℕ).prod = n := by simpa using hp
          _ = a*(n/a) := by rw [mul_comm a,Nat.div_mul_cancel hd]
      · exact fun b hb => hs _ (Multiset.mem_cons_of_mem hb)
  · intro hl
    obtain ⟨j,hj,hlj⟩ := Finset.mem_biUnion.mp hl
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hlj
    have hd : (j+2)∣n := (Finset.mem_filter.mp hj).2
    have hd' : 0<j+2 := by omega
    have hp : 0<n/(j+2) := Nat.div_pos (Nat.le_of_dvd hnpos hd) hd'
    obtain ⟨htp,htt⟩ := (mem_factorizations_iff hp).mp (mem_orderedFacts.mp ht)
    apply mem_orderedFacts.mpr ((mem_factorizations_iff hnpos).mpr ⟨?_,?_⟩)
    · change ((j+2) ::ₘ (t : Multiset ℕ)).prod = n
      rw [Multiset.prod_cons, htp, mul_comm (j+2), Nat.div_mul_cancel hd]
    · intro b hb
      change b ∈ (j+2) ::ₘ (t : Multiset ℕ) at hb
      rcases Multiset.mem_cons.mp hb with h|h
      · omega
      · exact htt _ h

theorem orderedFacts_card_step (n : ℕ) (hn : 1<n) :
    (orderedFacts n).card=∑ j ∈ firstFactors n, (orderedFacts (n/(j+2))).card := by
  rw [orderedFacts_partition n hn]
  have hd : (↑(firstFactors n) : Set ℕ).PairwiseDisjoint (factorizationsBeginningWith n) := by
    intro i hi j hj hij
    refine Finset.disjoint_left.mpr ?_
    intro l hli hlj
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hli
    obtain ⟨b,_,hb⟩ := Finset.mem_image.mp hlj
    exact hij (by have he := (List.cons.inj hb).1; omega)
  rw [Finset.card_biUnion hd]
  apply Finset.sum_congr rfl
  intro a ha
  exact Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2)

theorem orderedFacts_card_le_sq {n : ℕ} (hn : 0<n) : (orderedFacts n).card ≤ n^2 :=
  count_le_sq (fun n => (orderedFacts n).card)
    (by rw [orderedFacts_one,Finset.card_singleton]) orderedFacts_card_step n hn

end A369713OrderedFactors

namespace A369713LocalizedBound

open OMA.S_oeis_a369713 A369713RecurrenceExists A369713PointedFibre
open A369713PointedDomain A369713OrderedFactors
open scoped BigOperators

private noncomputable def localized (q n : ℕ) : Finset (Multiset ℕ) := by
  classical
  exact (factorizations n).filter fun y =>
    ∃ w s, y = w ::ₘ s ∧ q ∣ w ∧ ∀ a ∈ s, ¬ q ∣ a

private abbrev Presentation := Σ _ : Multiset ℕ, List ℕ

private noncomputable def presentations (q n : ℕ) : Finset Presentation :=
  (localized q n).sigma fun y => orderings (y.erase (marker q y))

private noncomputable def stripped (q : ℕ) (u : Presentation) : ℕ × List ℕ :=
  (marker q u.1 / q, u.2)

private noncomputable def code (q : ℕ) (u : Presentation) : List ℕ × Bool :=
  (A369713PointedFibre.strip (stripped q u), decide ((stripped q u).1 = 1))

private theorem presentation_spec {q n : ℕ} {u : Presentation}
    (hn : 0 < n) (hu : u ∈ presentations q n) :
    ∃ w s, u.1 = w ::ₘ s ∧ q ∣ w ∧ w * s.prod = n ∧
      (∀ a ∈ s, 1 < a) ∧ marker q u.1 = w ∧ (u.2 : Multiset ℕ) = s := by
  classical
  have hm := Finset.mem_sigma.mp hu
  have hf := Finset.mem_filter.mp hm.1
  obtain ⟨w,s,hy,hqw,hfree⟩ := hf.2
  have hw := hy ▸ marker_cons hqw hfree
  obtain ⟨hp,hs⟩ := (mem_factorizations_iff hn).mp hf.1
  have hl := mem_orderings.mp hm.2
  rw [hw, hy, Multiset.erase_cons_head] at hl
  rw [hy,Multiset.prod_cons] at hp
  exact ⟨w,s,hy,hqw,hp,fun a ha => hs a (hy ▸ Multiset.mem_cons_of_mem ha),hw,hl⟩

private theorem code_mem {q n : ℕ} (hq : 0 < q) (hn : 0 < n)
    {u : Presentation} (hu : u ∈ presentations q n) :
    code q u ∈ (orderedFacts (n/q)).product Finset.univ := by
  obtain ⟨w,s,hy,hqw,hp,hs,hw,hl⟩ := presentation_spec hn hu
  have hnq : q ∣ n := hp ▸ dvd_mul_of_dvd_left hqw _
  have hm : 0 < n/q := Nat.div_pos (Nat.le_of_dvd hn hnq) hq
  have hwpos : 0 < w := by
    by_contra! h
    have : w=0 := by omega
    simp [this] at hp
    omega
  have hd : 0 < w/q := Nat.div_pos (Nat.le_of_dvd hwpos hqw) hq
  have hdprod : w/q * s.prod = n/q := by
    apply Nat.mul_left_cancel hq
    rw [← Nat.mul_assoc, mul_comm q (w/q), Nat.div_mul_cancel hqw,
      hp, mul_comm q (n/q), Nat.div_mul_cancel hnq]
  refine Finset.mem_product.mpr ⟨?_,Finset.mem_univ _⟩
  apply mem_orderedFacts.mpr
  apply (mem_factorizations_iff hm).mpr
  change (((A369713PointedFibre.strip (stripped q u)) : List ℕ) : Multiset ℕ).prod = n/q ∧
    ∀ a ∈ ((A369713PointedFibre.strip (stripped q u) : List ℕ) : Multiset ℕ), 1 < a
  rw [show stripped q u = (w/q,u.2) by simp [stripped,hw]]
  by_cases he : w/q = 1
  · simp only [A369713PointedFibre.strip, he, if_true, hl]
    exact ⟨by simpa [he] using hdprod,hs⟩
  · change (((if w/q=1 then u.2 else (w/q)::u.2) : List ℕ) : Multiset ℕ).prod = n/q ∧ _
    simp only [A369713PointedFibre.strip, if_neg he]
    change ((w/q) ::ₘ (u.2 : Multiset ℕ)).prod = n/q ∧
      ∀ a ∈ (w/q) ::ₘ (u.2 : Multiset ℕ), 1 < a
    rw [hl, Multiset.prod_cons]
    exact ⟨hdprod,fun a ha => (Multiset.mem_cons.mp ha).elim (fun h => by omega) (hs a)⟩

private theorem strip_with_flag_injective :
    Function.Injective (fun p : ℕ × List ℕ =>
      (A369713PointedFibre.strip p, decide (p.1=1))) := by
  rintro ⟨a,s⟩ ⟨b,t⟩ he
  have hfirst := congrArg Prod.fst he
  have hsecond := congrArg Prod.snd he
  change decide (a=1) = decide (b=1) at hsecond
  by_cases ha : a=1 <;> by_cases hb : b=1
  · subst a
    subst b
    simp [A369713PointedFibre.strip] at hfirst
    simp [hfirst]
  · simp [ha,hb] at hsecond
  · simp [ha,hb] at hsecond
  · simpa [A369713PointedFibre.strip,ha,hb] using hfirst

private theorem code_injOn {q n : ℕ} (hn : 0 < n) :
    Set.InjOn (code q) (presentations q n : Set Presentation) := by
  intro u hu v hv he
  have he' := strip_with_flag_injective he
  obtain ⟨w,s,hy,hqw,_,_,hw,hl⟩ := presentation_spec hn hu
  obtain ⟨z,t,hz,hqz,_,_,hvz,hlt⟩ := presentation_spec hn hv
  have hd : w/q=z/q := by simpa [stripped,hw,hvz] using congrArg Prod.fst he'
  have htail : u.2=v.2 := congrArg Prod.snd he'
  have hwz : w=z := calc
    w = w/q*q := (Nat.div_mul_cancel hqw).symm
    _ = z/q*q := by rw [hd]
    _ = z := Nat.div_mul_cancel hqz
  have hst : s=t := by rw [← hl,← hlt,htail]
  cases u
  cases v
  simp_all

private theorem term_count {q n : ℕ} {mu : Multiset ℕ → ℤ}
    (hq : q.Prime) (hn : 1 < n) (hf : FollowsMoebius n mu)
    {y : Multiset ℕ} (hy : y ∈ localized q n) :
    (mu y).natAbs = (orderings (y.erase (marker q y))).card := by
  classical
  have hy' := Finset.mem_filter.mp hy
  obtain ⟨w,s,rfl,hqw,hfree⟩ := hy'.2
  obtain ⟨hp,hs⟩ := (mem_factorizations_iff (by omega : 0<n)).mp hy'.1
  have hw : 1 < w := hs w (Multiset.mem_cons_self _ _)
  rw [Multiset.prod_cons] at hp
  have hsf : ∀ a ∈ s, 1<a := fun a ha => hs a (Multiset.mem_cons_of_mem ha)
  rw [pointed_formula hn hq hf hw hqw hsf hfree hp, pointedWeight_cons hqw hfree,
    marker_cons hqw hfree, Multiset.erase_cons_head]
  simp [Int.natAbs_mul, Int.natAbs_pow]

theorem localized_sum_le {q n : ℕ} {mu : Multiset ℕ → ℤ}
    (hq : q.Prime) (hn : 1 < n) (hqn : q ∣ n) (hf : FollowsMoebius n mu) :
    (∑ y ∈ localized q n, (mu y).natAbs) ≤ 2 * (n/q)^2 := by
  have hn' : 0 < n := by omega
  have hm : 0 < n/q := Nat.div_pos (Nat.le_of_dvd hn' hqn) hq.pos
  have hc : (presentations q n).card ≤ ((orderedFacts (n/q)).product (Finset.univ : Finset Bool)).card :=
    Finset.card_le_card_of_injOn (code q) (fun _ hu => code_mem hq.pos hn' hu) (code_injOn hn')
  change (presentations q n).card ≤ ((orderedFacts (n/q)) ×ˢ (Finset.univ : Finset Bool)).card at hc
  rw [Finset.card_product, Finset.card_univ] at hc
  change (presentations q n).card ≤ (orderedFacts (n/q)).card * 2 at hc
  calc
    (∑ y ∈ localized q n, (mu y).natAbs) = (presentations q n).card := by
      rw [presentations,Finset.card_sigma]
      exact Finset.sum_congr rfl (fun _ hy => term_count hq hn hf hy)
    _ ≤ (orderedFacts (n/q)).card * 2 := hc
    _ ≤ 2 * (n/q)^2 := by
      rw [mul_comm _ 2]
      exact Nat.mul_le_mul_left _ (orderedFacts_card_le_sq hm)

end A369713LocalizedBound


namespace A369713LocalizedBound

open OMA.S_oeis_a369713 A369713RecurrenceExists A369713PointedFibre
open scoped BigOperators

private noncomputable def anyLocalized (n : ℕ) : Finset (Multiset ℕ) :=
  n.primeFactors.biUnion (fun q => localized q n)

theorem anyLocalized_subset (n : ℕ) : anyLocalized n ⊆ factorizations n := by
  classical
  intro y hy
  obtain ⟨q, _, hyq⟩ := Finset.mem_biUnion.mp hy
  exact (Finset.mem_filter.mp hyq).1

private theorem sum_biUnion_bound {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℕ) :
    (∑ x ∈ s.biUnion t, f x) ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    omega

theorem anyLocalized_sum_le {n : ℕ} {mu : Multiset ℕ → ℤ} (hn : 1 < n)
    (hf : FollowsMoebius n mu) :
    (∑ y ∈ anyLocalized n, (mu y).natAbs) ≤ n^4 := by
  have hcard : n.primeFactors.card ≤ n := by
    have hsub : n.primeFactors ⊆ Finset.Icc 1 n := by
      intro q hq
      have hqp := Nat.prime_of_mem_primeFactors hq
      exact Finset.mem_Icc.mpr ⟨hqp.pos, Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hq)⟩
    simpa using Finset.card_le_card hsub
  calc
    (∑ y ∈ anyLocalized n, (mu y).natAbs)
      ≤ ∑ q ∈ n.primeFactors, ∑ y ∈ localized q n, (mu y).natAbs :=
        sum_biUnion_bound _ _ _
    _ ≤ ∑ _q ∈ n.primeFactors, 2 * n^2 := by
      refine Finset.sum_le_sum fun q hq => ?_
      have hqp := Nat.prime_of_mem_primeFactors hq
      have hqd := Nat.dvd_of_mem_primeFactors hq
      exact (localized_sum_le hqp hn hqd hf).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.div_le_self n q) _))
    _ = n.primeFactors.card * (2 * n^2) := by simp
    _ ≤ n * (2 * n^2) := Nat.mul_le_mul_right _ hcard
    _ ≤ n^4 := by
      calc
        n * (2 * n^2) ≤ n * (n * n^2) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
        _ = n^4 := by ring

private noncomputable def sharedPrimes (n : ℕ) : Finset (Multiset ℕ) :=
  factorizations n \ anyLocalized n

theorem sum_split {n : ℕ} (mu : Multiset ℕ → ℤ) :
    (∑ y ∈ factorizations n, (mu y).natAbs) =
      (∑ y ∈ sharedPrimes n, (mu y).natAbs) + ∑ y ∈ anyLocalized n, (mu y).natAbs :=
  (Finset.sum_sdiff (anyLocalized_subset n)).symm

end A369713LocalizedBound


namespace A369713LocalizedBound

open OMA.S_oeis_a369713 A369713RecurrenceExists
open scoped BigOperators

private theorem factorizations_one : factorizations 1 = {0} := by
  ext y
  simp only [Finset.mem_singleton]
  rw [mem_factorizations_iff (by decide : 0 < (1 : ℕ))]
  constructor
  · rintro ⟨hp, hsmall⟩
    apply Multiset.eq_zero_iff_forall_notMem.mpr
    intro a ha
    have hd : a ∣ 1 := hp ▸ Multiset.dvd_prod ha
    have hle := Nat.le_of_dvd (by decide : 0 < (1 : ℕ)) hd
    have hlt := hsmall a ha
    omega
  · rintro rfl
    simp

theorem full_bound_of_shared (d : ℕ)
    (h : ∀ n : ℕ, 1 < n → (∑ y ∈ sharedPrimes n, ((mobius n) y).natAbs) ≤ n^d) :
    ∀ n : ℕ, 0 < n →
      ∃ mu : Multiset ℕ → ℤ, FollowsMoebius n mu ∧
        (∑ y ∈ factorizations n, (mu y).natAbs) ≤ n^(max d 4 + 1) := by
  intro n hn
  refine ⟨mobius n,follows n,?_⟩
  by_cases h1 : n = 1
  · subst n
    have hc := (follows 1).1
    change mobius 1 0 = 1 at hc
    simp [factorizations_one,hc]
  · have hn' : 1 < n := by omega
    have hd : n^d ≤ n^(max d 4) := Nat.pow_le_pow_right hn (Nat.le_max_left _ _)
    have h4 : n^4 ≤ n^(max d 4) := Nat.pow_le_pow_right hn (Nat.le_max_right _ _)
    rw [sum_split]
    calc
      _ ≤ n^d + n^4 := Nat.add_le_add (h n hn') (anyLocalized_sum_le hn' (follows n))
      _ ≤ n^(max d 4) + n^(max d 4) := Nat.add_le_add hd h4
      _ = n^(max d 4) * 2 := by omega
      _ ≤ n^(max d 4) * n := Nat.mul_le_mul_left _ (by omega)
      _ = n^(max d 4 + 1) := by rw [pow_succ]

end A369713LocalizedBound


namespace OMA.R_oeis_a369713_R1

open Classical OMA.S_oeis_a369713 A369713RecurrenceExists A369713LocalizedBound
open scoped BigOperators

private theorem sharedPrimes_eq (n : ℕ) :
    sharedPrimes n = (factorizations n).filter (fun y =>
      ¬∃ q ∈ n.primeFactors, ∃ w s, y = w ::ₘ s ∧ q ∣ w ∧ ∀ a ∈ s, ¬q∣a) := by
  classical
  ext y
  simp only [sharedPrimes, Finset.mem_sdiff, anyLocalized, Finset.mem_biUnion,
    localized, Finset.mem_filter]
  constructor
  · rintro ⟨hy, hno⟩
    exact ⟨hy, fun ⟨q,hq,h⟩ => hno ⟨q,hq,hy,h⟩⟩
  · rintro ⟨hy, hno⟩
    exact ⟨hy, fun ⟨q,hq,_,h⟩ => hno ⟨q,hq,h⟩⟩

/-- The contribution with no isolated prime, for prime powers. -/
def H1 : Prop := ∃ d : ℕ, ∀ n : ℕ, 1 < n → n.primeFactors.card ≤ 1 →
  ∀ mu : Multiset ℕ → ℤ, FollowsMoebius n mu →
  (∑ y ∈ (factorizations n).filter (fun y =>
    ¬∃ q ∈ n.primeFactors, ∃ w s, y = w ::ₘ s ∧ q ∣ w ∧ ∀ a ∈ s, ¬q∣a),
    (mu y).natAbs) ≤ n^d

/-- The contribution with no isolated prime, for integers with multiple prime divisors. -/
def H2 : Prop := ∃ d : ℕ, ∀ n : ℕ, 1 < n → 1 < n.primeFactors.card →
  ∀ mu : Multiset ℕ → ℤ, FollowsMoebius n mu →
  (∑ y ∈ (factorizations n).filter (fun y =>
    ¬∃ q ∈ n.primeFactors, ∃ w s, y = w ::ₘ s ∧ q ∣ w ∧ ∀ a ∈ s, ¬q∣a),
    (mu y).natAbs) ≤ n^d

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a369713.main := by
  rintro ⟨d₁,h₁⟩ ⟨d₂,h₂⟩
  let d := max d₁ d₂
  have hshared (n : ℕ) (hn : 1 < n) :
      (∑ y ∈ sharedPrimes n, (mobius n y).natAbs) ≤ n^d := by
    rw [sharedPrimes_eq]
    by_cases hc : n.primeFactors.card ≤ 1
    · exact (h₁ n hn hc (mobius n) (follows n)).trans
        (Nat.pow_le_pow_right (by omega) (Nat.le_max_left d₁ d₂))
    · exact (h₂ n hn (by omega) (mobius n) (follows n)).trans
        (Nat.pow_le_pow_right (by omega) (Nat.le_max_right d₁ d₂))
  refine ⟨((max d 4 + 1 : ℕ) : ℝ),fun n hn => ?_⟩
  obtain ⟨mu,hmu,hbound⟩ := full_bound_of_shared d hshared n hn
  refine ⟨mu,hmu,?_⟩
  calc
    _ ≤ (n : ℝ) ^ (max d 4 + 1 : ℕ) := by exact_mod_cast hbound
    _ = (n : ℝ).rpow ((max d 4 + 1 : ℕ) : ℝ) :=
      (Real.rpow_natCast (n : ℝ) (max d 4 + 1)).symm

end OMA.R_oeis_a369713_R1
