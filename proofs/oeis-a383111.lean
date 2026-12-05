import OMAStatements.S_oeis_a383111
import Mathlib

/-!
Proof of the identity a(n) = A239455(n) - A000005(n), n >= 1, for A383111 (Ferudun argument):
Look-and-Say partitions are those with a block family (label, length) with distinct lengths;
merging two blocks of an over-represented label reduces to the gap criterion, which gives an
arrangement with distinct adjacent labels; reversing it gives a second word unless the
partition is constant, and constant partitions of n correspond to divisors of n.
-/

namespace OMA.A383111P
open OMA.S_oeis_a383111

def word (L : List (ℕ × ℕ)) : List ℕ := L.flatMap (fun b => List.replicate b.2 b.1)

def Y (bs : Multiset (ℕ × ℕ)) : Multiset ℕ := (bs.map (fun b => Multiset.replicate b.2 b.1)).sum

theorem coe_word (L : List (ℕ × ℕ)) : ((word L : List ℕ) : Multiset ℕ) = Y (L : Multiset (ℕ × ℕ)) := by
  induction L with
  | nil => simp [word, Y]
  | cons b L ih =>
    simp only [word, List.flatMap_cons] at ih ⊢
    rw [← Multiset.coe_add, ih]; simp [Y, Multiset.coe_replicate]

theorem chainAux : ∀ (L : List (ℕ × ℕ)), (∀ b ∈ L, 0 < b.2) → L.IsChain (fun a b => a.1 ≠ b.1) →
    (L.map (fun b => List.replicate b.2 b.1)).IsChain
      (fun a b => ∃ ha hb, ((a.getLast ha) == (b.head hb)) = false)
  | [], _, _ => List.isChain_nil
  | [b], _, _ => List.isChain_singleton _
  | b :: c :: t, hp, hc => by
    rw [List.isChain_cons_cons] at hc
    rw [List.map_cons, List.map_cons, List.isChain_cons_cons]
    refine ⟨?_, ?_⟩
    · have hb := hp b (by simp)
      have hc' := hp c (by simp)
      refine ⟨by simp; omega, by simp; omega, ?_⟩
      simp [List.getLast_replicate, List.head_replicate, hc.1]
    · have := chainAux (c :: t) (fun x hx => hp x (List.mem_cons_of_mem _ hx)) hc.2
      simpa using this

theorem splitBy_word (L : List (ℕ × ℕ)) (hpos : ∀ b ∈ L, 0 < b.2)
    (hc : L.IsChain (fun a b => a.1 ≠ b.1)) :
    (word L).splitBy (· == ·) = L.map (fun b => List.replicate b.2 b.1) := by
  rw [List.splitBy_eq_iff]
  refine ⟨?_, ?_, ?_, chainAux L hpos hc⟩
  · simp [word, List.flatMap]
  · simp only [List.mem_map, not_exists, not_and]
    intro b hb h
    have := hpos b hb
    rw [List.replicate_eq_nil_iff] at h; omega
  · intro m hm
    simp only [List.mem_map] at hm
    obtain ⟨b, _, rfl⟩ := hm
    exact List.isChain_replicate_of_rel _ (by simp)

theorem runLengths_word (L : List (ℕ × ℕ)) (hpos : ∀ b ∈ L, 0 < b.2)
    (hc : L.IsChain (fun a b => a.1 ≠ b.1)) : runLengths (word L) = L.map Prod.snd := by
  rw [runLengths, splitBy_word L hpos hc]; simp [Function.comp_def]

end OMA.A383111P
namespace OMA.A383111P

theorem pair_le {s : Multiset ℕ} {y w : ℕ} (h : y ≠ w) :
    s.count y + s.count w ≤ Multiset.card s := by
  have hle : Multiset.replicate (s.count y) y + Multiset.replicate (s.count w) w ≤ s := by
    rw [Multiset.le_iff_count]; intro a
    rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
    by_cases ha : a = y
    · subst ha; simp [h.symm]
    · by_cases hb : a = w
      · subst hb; simp [Ne.symm ha]
      · simp [Ne.symm ha, Ne.symm hb]
  have := Multiset.card_le_card hle
  simpa using this

theorem arrange {α : Type*} [DecidableEq α] (f : α → ℕ) :
    ∀ (k : ℕ) (s : Multiset α) (z : ℕ), Multiset.card s = k →
    (∀ x, 2 * (s.map f).count x ≤ k + 1) → 2 * (s.map f).count z ≤ k →
    ∃ L : List α, (L : Multiset α) = s ∧ L.IsChain (fun a b => f a ≠ f b) ∧
      ∀ h ∈ L.head?, f h ≠ z := by
  intro k
  induction k with
  | zero =>
    intro s z hk _ _
    refine ⟨[], ?_, List.isChain_nil, by simp⟩
    rw [Multiset.card_eq_zero] at hk; simp [hk]
  | succ k ih =>
    intro s z hk h1 h2
    obtain ⟨a, ha, hfz, hrest⟩ : ∃ a ∈ s, f a ≠ z ∧
        ∀ x, x ≠ f a → 2 * (s.map f).count x ≤ k + 1 := by
      by_cases ht : ∃ y, 2 * (s.map f).count y = k + 2
      · obtain ⟨y, hy⟩ := ht
        have hy0 : y ∈ s.map f := by rw [← Multiset.count_pos]; omega
        obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hy0
        refine ⟨a, ha, ?_, ?_⟩
        · intro e; rw [e] at hy; omega
        · intro x hx
          have := pair_le (s := s.map f) hx
          rw [Multiset.card_map, hk] at this; omega
      · push Not at ht
        have : ∃ a ∈ s, f a ≠ z := by
          by_contra hc; push Not at hc
          have : (s.map f).count z = Multiset.card s := by
            rw [← Multiset.card_map f s, Multiset.count_eq_card]; intro x hx
            obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hx; exact (hc a ha).symm
          omega
        obtain ⟨a, ha, hfa⟩ := this
        refine ⟨a, ha, hfa, fun x _ => ?_⟩
        have := h1 x; have := ht x; omega
    have hcard : Multiset.card (s.erase a) = k := by
      rw [Multiset.card_erase_of_mem ha, hk]; simp
    have hmap : (s.erase a).map f = (s.map f).erase (f a) := Multiset.map_erase_of_mem _ _ ha
    obtain ⟨L, hL, hch, hhd⟩ := ih (s.erase a) (f a) hcard (by
        intro x; rw [hmap]
        by_cases hx : x = f a
        · subst hx; rw [Multiset.count_erase_self]; have := h1 (f a); omega
        · rw [Multiset.count_erase_of_ne hx]; exact hrest x hx) (by
        rw [hmap, Multiset.count_erase_self]; have := h1 (f a); omega)
    refine ⟨a :: L, ?_, ?_, ?_⟩
    · rw [← Multiset.cons_coe, hL, Multiset.cons_erase ha]
    · cases L with
      | nil => exact List.isChain_singleton _
      | cons b t => rw [List.isChain_cons_cons]; exact ⟨fun e => hhd b (by simp) e.symm, hch⟩
    · simpa using hfz

end OMA.A383111P
namespace OMA.A383111P

def Good (bs : Multiset (ℕ × ℕ)) : Prop :=
  (∀ b ∈ bs, 0 < b.1 ∧ 0 < b.2) ∧ (bs.map Prod.snd).Nodup

theorem Y_cons (b : ℕ × ℕ) (s : Multiset (ℕ × ℕ)) :
    Y (b ::ₘ s) = Multiset.replicate b.2 b.1 + Y s := by simp [Y]

theorem reduce : ∀ (k : ℕ) (bs : Multiset (ℕ × ℕ)), Multiset.card bs = k → Good bs →
    ∃ L : List (ℕ × ℕ), Good (L : Multiset (ℕ × ℕ)) ∧ L.IsChain (fun a b => a.1 ≠ b.1) ∧
      Y (L : Multiset (ℕ × ℕ)) = Y bs := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro bs hk hg
  by_cases hgap : ∀ x, 2 * (bs.map Prod.fst).count x ≤ k + 1
  · have h0 : (bs.map Prod.fst).count 0 = 0 := by
      rw [Multiset.count_eq_zero]; intro h
      obtain ⟨b, hb, e⟩ := Multiset.mem_map.1 h
      have := (hg.1 b hb).1; omega
    obtain ⟨L, hL, hch, -⟩ := arrange Prod.fst k bs 0 hk hgap (by rw [h0]; omega)
    exact ⟨L, hL ▸ hg, hch, by rw [hL]⟩
  push Not at hgap
  obtain ⟨m, hm⟩ := hgap
  set c := (bs.map Prod.fst).count m with hc
  have hQ : ((bs.map Prod.snd).toFinset).card = k := by
    rw [Multiset.toFinset_card_of_nodup hg.2, Multiset.card_map, hk]
  set T : Finset ℕ := ((bs.filter (fun b => m = b.1)).map Prod.snd).toFinset with hTdef
  have hTnd : ((bs.filter (fun b => m = b.1)).map Prod.snd).Nodup :=
    Multiset.nodup_of_le (Multiset.map_le_map (Multiset.filter_le _ _)) hg.2
  have hTc : T.card = c := by
    rw [hTdef, Multiset.toFinset_card_of_nodup hTnd, Multiset.card_map, hc, Multiset.count_map]
  have hTmem : ∀ r ∈ T, (m, r) ∈ bs := by
    intro r hr
    rw [hTdef, Multiset.mem_toFinset, Multiset.mem_map] at hr
    obtain ⟨b, hb, rfl⟩ := hr
    rw [Multiset.mem_filter] at hb
    obtain ⟨hb, e⟩ := hb
    rw [e]; exact hb
  have hTQ : T ⊆ (bs.map Prod.snd).toFinset := by
    intro r hr; rw [Multiset.mem_toFinset]; exact Multiset.mem_map_of_mem _ (hTmem r hr)
  have hTne : T.Nonempty := by rw [← Finset.card_pos, hTc]; omega
  set rk := T.max' hTne with hrk
  have hrkT : rk ∈ T := Finset.max'_mem _ _
  set S' := (T.erase rk).image (· + rk) with hS'
  have hS'c : S'.card = c - 1 := by
    rw [hS', Finset.card_image_of_injective _ (add_left_injective rk), Finset.card_erase_of_mem hrkT,
      hTc]
  have hdisj : Disjoint S' T := by
    rw [Finset.disjoint_left]
    intro x hx hxT
    rw [hS', Finset.mem_image] at hx
    obtain ⟨r, hr, rfl⟩ := hx
    have hrT := Finset.mem_of_mem_erase hr
    have hpos := (hg.1 _ (hTmem r hrT)).2
    have := Finset.le_max' T _ hxT
    rw [← hrk] at this
    simp at hpos; omega
  obtain ⟨s, hs, hsQ⟩ : ∃ s ∈ S', s ∉ (bs.map Prod.snd).toFinset := by
    by_contra hcon
    push Not at hcon
    have hsub : S' ∪ T ⊆ (bs.map Prod.snd).toFinset := Finset.union_subset hcon hTQ
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, hS'c, hTc, hQ] at h1
    omega
  rw [hS', Finset.mem_image] at hs
  obtain ⟨rj, hrj, rfl⟩ := hs
  have hrjne : rj ≠ rk := Finset.ne_of_mem_erase hrj
  have hrjT := Finset.mem_of_mem_erase hrj
  have hmj := hTmem rj hrjT
  have hmk := hTmem rk hrkT
  have hmk' : (m, rk) ∈ bs.erase (m, rj) := by
    rw [Multiset.mem_erase_of_ne (by simp [Ne.symm hrjne])]; exact hmk
  set rest := (bs.erase (m, rj)).erase (m, rk) with hrest
  have hbs : bs = (m, rj) ::ₘ (m, rk) ::ₘ rest := by
    rw [hrest, Multiset.cons_erase hmk', Multiset.cons_erase hmj]
  have hrestc : Multiset.card rest + 2 = k := by
    rw [← hk, hbs]; simp
  have hrestsub : ∀ b ∈ rest, b ∈ bs := by
    intro b hb; rw [hbs]; simp [hb]
  set bs' := (m, rj + rk) ::ₘ rest with hbs'
  have hg' : Good bs' := by
    refine ⟨?_, ?_⟩
    · intro b hb
      rw [hbs', Multiset.mem_cons] at hb
      rcases hb with rfl | hb
      · have := hg.1 _ hmj; simp at this ⊢; omega
      · exact hg.1 b (hrestsub b hb)
    · rw [hbs', Multiset.map_cons, Multiset.nodup_cons]
      have hnd : (rest.map Prod.snd).Nodup := by
        have := hg.2; rw [hbs] at this; simp only [Multiset.map_cons, Multiset.nodup_cons] at this
        exact this.2.2
      refine ⟨?_, hnd⟩
      intro hmem
      apply hsQ
      rw [Multiset.mem_toFinset]
      obtain ⟨b, hb, e⟩ := Multiset.mem_map.1 hmem
      exact Multiset.mem_map.2 ⟨b, hrestsub b hb, e⟩
  obtain ⟨L, hL, hch, hY⟩ := ih (Multiset.card bs') (by rw [hbs']; simp; omega) bs' rfl hg'
  refine ⟨L, hL, hch, ?_⟩
  rw [hY, hbs', hbs, Y_cons, Y_cons, Y_cons, Multiset.replicate_add, add_assoc]

end OMA.A383111P
namespace OMA.A383111P
open OMA.S_oeis_a383111

def F {n : ℕ} (y : Nat.Partition n) : Prop := ∃ bs, Good bs ∧ Y bs = y.parts

theorem LS_to_F {n : ℕ} (y : Nat.Partition n) (h : IsLookAndSay y) : F y := by
  obtain ⟨p, hp⟩ := h
  refine ⟨p.parts.toFinset.val.map (fun v => (p.parts.count v, v)), ⟨?_, ?_⟩, ?_⟩
  · intro b hb
    obtain ⟨v, hv, rfl⟩ := Multiset.mem_map.1 hb
    have hv' : v ∈ p.parts := Multiset.mem_toFinset.1 hv
    exact ⟨Multiset.count_pos.2 hv', p.parts_pos hv'⟩
  · rw [Multiset.map_map]
    have : (Prod.snd ∘ fun v => (p.parts.count v, v)) = id := rfl
    rw [this, Multiset.map_id]; exact p.parts.toFinset.nodup
  · rw [← hp, Y, LS, Finset.sum_eq_multiset_sum, Multiset.map_map]; rfl

theorem sum_sum (bs : Multiset (ℕ × ℕ)) (g : ℕ × ℕ → Multiset ℕ) :
    (bs.map g).sum.sum = (bs.map (fun b => (g b).sum)).sum := by
  induction bs using Multiset.induction_on with
  | empty => simp
  | cons b s ih => simp [ih]

theorem F_to_LS {n : ℕ} (y : Nat.Partition n) (h : F y) : IsLookAndSay y := by
  obtain ⟨bs, hg, hY⟩ := h
  set p := (bs.map (fun b => Multiset.replicate b.1 b.2)).sum with hp
  have hmem : ∀ v, v ∈ p ↔ ∃ b ∈ bs, v = b.2 := by
    intro v
    rw [hp]
    change v ∈ Multiset.join _ ↔ _
    rw [Multiset.mem_join]
    constructor
    · rintro ⟨x, hx, hvx⟩
      obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 hx
      exact ⟨b, hb, Multiset.eq_of_mem_replicate hvx⟩
    · rintro ⟨b, hb, rfl⟩
      refine ⟨_, Multiset.mem_map_of_mem _ hb, ?_⟩
      rw [Multiset.mem_replicate]; exact ⟨(hg.1 b hb).1.ne', rfl⟩
  have hcount : ∀ b ∈ bs, p.count b.2 = b.1 := by
    intro b hb
    have hbs : bs = b ::ₘ bs.erase b := (Multiset.cons_erase hb).symm
    have hnd := hg.2
    rw [hbs, Multiset.map_cons, Multiset.nodup_cons] at hnd
    rw [hp, hbs, Multiset.map_cons, Multiset.sum_cons, Multiset.count_add,
      Multiset.count_replicate_self, Multiset.count_eq_zero.2, add_zero]
    change b.2 ∉ Multiset.join _
    rw [Multiset.mem_join]
    rintro ⟨x, hx, hvx⟩
    obtain ⟨b', hb', rfl⟩ := Multiset.mem_map.1 hx
    apply hnd.1
    rw [Multiset.eq_of_mem_replicate hvx]
    exact Multiset.mem_map_of_mem _ hb'
  have hfin : p.toFinset = (bs.map Prod.snd).toFinset := by
    ext v; rw [Multiset.mem_toFinset, Multiset.mem_toFinset, hmem, Multiset.mem_map]
    constructor
    · rintro ⟨b, hb, rfl⟩; exact ⟨b, hb, rfl⟩
    · rintro ⟨b, hb, rfl⟩; exact ⟨b, hb, rfl⟩
  have hpos : ∀ v ∈ p, 0 < v := by
    intro v hv; obtain ⟨b, hb, rfl⟩ := (hmem v).1 hv; exact (hg.1 b hb).2
  have hsum : p.sum = n := by
    rw [← y.parts_sum, ← hY, hp, Y, sum_sum, sum_sum]
    congr 1; apply Multiset.map_congr rfl; intro b _
    simp [Multiset.sum_replicate, mul_comm]
  refine ⟨⟨p, fun hv => hpos _ hv, hsum⟩, ?_⟩
  show LS p = y.parts
  rw [LS, hfin, Finset.sum_eq_multiset_sum, Multiset.toFinset_val,
    Multiset.dedup_eq_self.2 hg.2, Multiset.map_map, ← hY, Y]
  apply congrArg
  apply Multiset.map_congr rfl
  intro b hb
  simp [hcount b hb]

theorem grp_eq {l g : List ℕ} (h : g ∈ l.splitBy (· == ·)) :
    g = List.replicate g.length (g.headD 0) := by
  have hc := List.isChain_of_mem_splitBy h
  have hc' : g.IsChain (· = ·) := hc.imp (fun _ _ h => by simpa using h)
  have hne := List.ne_nil_of_mem_splitBy h
  rw [List.isChain_eq_iff_eq_replicate] at hc'
  cases g with
  | nil => exact absurd rfl hne
  | cons a t => exact hc' a rfl

theorem valid_to_F {n : ℕ} (y : Nat.Partition n) (l : List ℕ) (hl : l ∈ validWords y) : F y := by
  obtain ⟨hl1, hl2⟩ := hl
  set L := (l.splitBy (· == ·)).map (fun g => (g.headD 0, g.length)) with hL
  have hw : word L = l := by
    rw [word, hL, List.flatMap_map]
    conv_rhs => rw [← List.flatten_splitBy (· == ·) l]
    rw [List.flatMap_def]
    congr 1
    conv_rhs => rw [← List.map_id (l.splitBy (· == ·))]
    apply List.map_congr_left
    intro g hg; exact (grp_eq hg).symm
  refine ⟨(L : Multiset (ℕ × ℕ)), ⟨?_, ?_⟩, ?_⟩
  · intro b hb
    rw [Multiset.mem_coe, hL, List.mem_map] at hb
    obtain ⟨g, hg, rfl⟩ := hb
    have hne := List.ne_nil_of_mem_splitBy hg
    refine ⟨?_, List.length_pos_iff.2 hne⟩
    cases g with
    | nil => exact absurd rfl hne
    | cons a t =>
      have ha : a ∈ l := by
        rw [← List.flatten_splitBy (· == ·) l, List.mem_flatten]; exact ⟨_, hg, by simp⟩
      have : a ∈ y.parts := by rw [← hl1]; exact Multiset.mem_coe.2 ha
      exact y.parts_pos this
  · rw [Multiset.map_coe, Multiset.coe_nodup, hL, List.map_map]; exact hl2
  · rw [← coe_word, hw, hl1]

end OMA.A383111P
namespace OMA.A383111P
open OMA.S_oeis_a383111

theorem arr_of_F {n : ℕ} (y : Nat.Partition n) (h : F y) :
    ∃ L : List (ℕ × ℕ), Good (L : Multiset (ℕ × ℕ)) ∧ L.IsChain (fun a b => a.1 ≠ b.1) ∧
      ((word L : List ℕ) : Multiset ℕ) = y.parts := by
  obtain ⟨bs, hg, hY⟩ := h
  obtain ⟨L, hL, hch, hY'⟩ := reduce _ bs rfl hg
  exact ⟨L, hL, hch, by rw [coe_word, hY', hY]⟩

theorem word_valid {n : ℕ} (y : Nat.Partition n) (L : List (ℕ × ℕ))
    (hg : Good (L : Multiset (ℕ × ℕ))) (hc : L.IsChain (fun a b => a.1 ≠ b.1))
    (hw : ((word L : List ℕ) : Multiset ℕ) = y.parts) : word L ∈ validWords y := by
  refine ⟨hw, ?_⟩
  rw [runLengths_word L (fun b hb => (hg.1 b (Multiset.mem_coe.2 hb)).2) hc]
  have := hg.2; rwa [Multiset.map_coe, Multiset.coe_nodup] at this

theorem LS_iff {n : ℕ} (y : Nat.Partition n) : IsLookAndSay y ↔ (validWords y).Nonempty := by
  constructor
  · intro h
    obtain ⟨L, hg, hc, hw⟩ := arr_of_F y (LS_to_F y h)
    exact ⟨_, word_valid y L hg hc hw⟩
  · rintro ⟨l, hl⟩
    exact F_to_LS y (valid_to_F y l hl)

def Const {n : ℕ} (y : Nat.Partition n) : Prop := ∀ a ∈ y.parts, ∀ b ∈ y.parts, a = b

theorem valid_finite {n : ℕ} (y : Nat.Partition n) : (validWords y).Finite := by
  apply Set.Finite.subset (Finset.finite_toSet (y.parts.toList.permutations.toFinset))
  intro l hl
  rw [Finset.mem_coe, List.mem_toFinset, List.mem_permutations, ← Multiset.coe_eq_coe,
    Multiset.coe_toList]
  exact hl.1

theorem const_le_one {n : ℕ} (y : Nat.Partition n) (h : Const y) : (validWords y).ncard ≤ 1 := by
  rw [Set.ncard_le_one (valid_finite y)]
  intro l1 h1 l2 h2
  have key : ∀ l ∈ validWords y, ∀ c ∈ y.parts, l = List.replicate (Multiset.card y.parts) c := by
    intro l hl c hc
    rw [List.eq_replicate_iff]
    refine ⟨by rw [← Multiset.coe_card, hl.1], fun b hb => h b ?_ c hc⟩
    rw [← hl.1]; exact Multiset.mem_coe.2 hb
  cases l1 with
  | nil =>
    have : (l2 : Multiset ℕ) = 0 := by rw [h2.1, ← h1.1]; rfl
    simp at this; exact this.symm
  | cons c t =>
    have hc : c ∈ y.parts := by rw [← h1.1]; simp
    rw [key _ h1 c hc, key _ h2 c hc]

theorem ne_reverse : ∀ (M : List ℕ), M.Nodup → 2 ≤ M.length → M ≠ M.reverse
  | [], _, h => by simp at h
  | [_], _, h => by simp at h
  | a :: b :: t, hnd, _ => by
    intro h
    have h' := congrArg List.head? h
    rw [List.head?_reverse] at h'
    rw [List.nodup_cons] at hnd
    apply hnd.1
    have e : (a :: b :: t).getLast? = some ((b :: t).getLast (by simp)) := by
      rw [List.getLast?_eq_some_getLast (by simp), List.getLast_cons (by simp)]
    rw [e] at h'
    simp only [List.head?_cons, Option.some.injEq] at h'
    rw [h']; exact List.getLast_mem _

theorem nonconst_two {n : ℕ} (y : Nat.Partition n) (hne : (validWords y).Nonempty)
    (hnc : ¬ Const y) : 1 < (validWords y).ncard := by
  obtain ⟨L, hg, hc, hw⟩ := arr_of_F y (LS_to_F y ((LS_iff y).2 hne))
  have hlen : 2 ≤ L.length := by
    by_contra hl
    apply hnc
    match L, hl with
    | [], _ => intro a ha; rw [← hw] at ha; simp [word] at ha
    | [b], _ =>
      intro a ha c hc'
      rw [← hw] at ha hc'
      simp [word] at ha hc'
      rw [ha.2, hc'.2]
    | _ :: _ :: _, hl => simp at hl
  have hg' : Good ((L.reverse : List (ℕ × ℕ)) : Multiset (ℕ × ℕ)) := by
    rw [Multiset.coe_reverse]; exact hg
  have hc' : L.reverse.IsChain (fun a b => a.1 ≠ b.1) :=
    List.isChain_reverse.2 (hc.imp (fun _ _ h => Ne.symm h))
  have hw' : ((word L.reverse : List ℕ) : Multiset ℕ) = y.parts := by
    rw [coe_word, Multiset.coe_reverse, ← coe_word, hw]
  have v1 := word_valid y L hg hc hw
  have v2 := word_valid y L.reverse hg' hc' hw'
  rw [Set.one_lt_ncard_iff (valid_finite y)]
  refine ⟨_, _, v1, v2, ?_⟩
  intro e
  have r1 := runLengths_word L (fun b hb => (hg.1 b (Multiset.mem_coe.2 hb)).2) hc
  have r2 := runLengths_word L.reverse (fun b hb => (hg'.1 b (Multiset.mem_coe.2 hb)).2) hc'
  rw [e, r2, List.map_reverse] at r1
  have hnd := hg.2; rw [Multiset.map_coe, Multiset.coe_nodup] at hnd
  exact ne_reverse (L.map Prod.snd) hnd (by simpa using hlen) r1.symm

theorem const_valid {n : ℕ} (hn : 1 ≤ n) (y : Nat.Partition n) (h : Const y) :
    (validWords y).Nonempty := by
  have hne : y.parts ≠ 0 := by
    intro h0; have := y.parts_sum; rw [h0] at this; simp at this; omega
  obtain ⟨c, hc⟩ := Multiset.exists_mem_of_ne_zero hne
  have hrep : y.parts = Multiset.replicate (Multiset.card y.parts) c :=
    Multiset.eq_replicate_of_mem (fun b hb => h b hb c hc)
  have hk : 0 < Multiset.card y.parts := Multiset.card_pos.2 hne
  refine ⟨_, word_valid y [(c, Multiset.card y.parts)] ⟨?_, ?_⟩ (List.isChain_singleton _) ?_⟩
  · intro b hb; simp at hb; rw [hb]; exact ⟨y.parts_pos hc, hk⟩
  · simp
  · simp [word]; rw [Multiset.coe_replicate]; exact hrep.symm

theorem const_count {n : ℕ} (hn : 1 ≤ n) :
    Set.ncard {y : Nat.Partition n | Const y} = n.divisors.card := by
  rw [← Set.ncard_coe_finset]
  symm
  refine Set.ncard_congr (fun d hd => (⟨Multiset.replicate (n / d) d, ?_, ?_⟩ : Nat.Partition n))
    ?_ ?_ ?_
  · intro i hi; rw [Multiset.eq_of_mem_replicate hi]
    exact Nat.pos_of_mem_divisors hd
  · rw [Multiset.sum_replicate, smul_eq_mul]
    exact Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)
  · intro d hd
    show ∀ a ∈ _, ∀ b ∈ _, a = b
    intro a ha b hb
    rw [Multiset.eq_of_mem_replicate ha, Multiset.eq_of_mem_replicate hb]
  · intro d d' hd hd' e
    have e' := congrArg Nat.Partition.parts e
    simp only at e'
    have hdpos := Nat.pos_of_mem_divisors hd
    have hdle := Nat.divisor_le hd
    have hm : d ∈ Multiset.replicate (n / d) d := by
      rw [Multiset.mem_replicate]; exact ⟨(Nat.div_pos hdle hdpos).ne', rfl⟩
    rw [e'] at hm; exact Multiset.eq_of_mem_replicate hm
  · intro y hy
    have hne : y.parts ≠ 0 := by
      intro h0; have := y.parts_sum; rw [h0] at this; simp at this; omega
    obtain ⟨c, hc⟩ := Multiset.exists_mem_of_ne_zero hne
    have hrep : y.parts = Multiset.replicate (Multiset.card y.parts) c :=
      Multiset.eq_replicate_of_mem (fun b hb => hy b hb c hc)
    have hsum : Multiset.card y.parts * c = n := by
      have := y.parts_sum; rw [hrep, Multiset.sum_replicate, smul_eq_mul] at this
      simpa using this
    have hcpos := y.parts_pos hc
    have hd : c ∈ n.divisors := Nat.mem_divisors.2 ⟨⟨_, by rw [← hsum, mul_comm]⟩, by omega⟩
    refine ⟨c, hd, ?_⟩
    apply Nat.Partition.ext
    simp only
    have hq : n / c = Multiset.card y.parts := by
      rw [Nat.div_eq_iff_eq_mul_left hcpos ⟨_, by rw [← hsum, mul_comm]⟩]; exact hsum.symm
    rw [hq]; exact hrep.symm

end OMA.A383111P

open OMA.S_oeis_a383111 OMA.A383111P in
theorem OMA.solution : type_of% @OMA.S_oeis_a383111.main := by
  intro n hn
  have hA : {y : Nat.Partition n | IsLookAndSay y} =
      {y : Nat.Partition n | Const y} ∪ {y : Nat.Partition n | 1 < (validWords y).ncard} := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · intro h
      by_cases hc : Const y
      · exact Or.inl hc
      · exact Or.inr (nonconst_two y ((LS_iff y).1 h) hc)
    · rintro (h | h)
      · exact (LS_iff y).2 (const_valid hn y h)
      · rw [LS_iff]
        apply Set.nonempty_of_ncard_ne_zero; omega
  have hdisj : Disjoint {y : Nat.Partition n | Const y}
      {y : Nat.Partition n | 1 < (validWords y).ncard} := by
    rw [Set.disjoint_left]
    intro y h1 h2
    have := const_le_one y h1
    simp only [Set.mem_ofPred_eq] at h2; omega
  have hcard := Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)
  rw [← hA, const_count hn] at hcard
  unfold a383111 a239455 a000005
  rw [hcard]; push_cast; ring
