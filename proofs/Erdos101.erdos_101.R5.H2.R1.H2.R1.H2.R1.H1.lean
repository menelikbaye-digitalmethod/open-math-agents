import OMAReductions.R_Erdos101_erdos_101_R5_H2_R1_H2_R1_H2_R1

/-! Ordered four-partite extraction with bounded coordinate fibres.
For density δ, take K = ⌈16/δ⌉₊ + 4 and retain density γ = δ/(2K⁴).
Thus 1/γ ≤ 2 * (16/δ + 5)^4 / δ.

The neighboring three-cut proofs in PRs #76350 and #76611 retain
a fraction with denominator proportional to 2^m. PR #82928 uses
rank blocks with a denominator proportional to K * 2^K.
Here the pattern space consists of the four-element subsets of the
K labels, so its cardinality is K.choose 4 ≤ K^4. The coordinate-fibre
bound of four is used only to bound the number of points per block.

Polynomial pattern counting also appears in PR #87142, whose core
assumes a block labelling and whose ordered extraction uses injective
coordinates. OMA.RainbowSlabs.separated obtains the same density for
geometric lines with named point slots. Here the extraction theorem
itself takes an abstract incidence relation with coordinate fibres
of cardinality at most four. -/

open Finset
open scoped Classical

namespace OMA.OrderedIncidenceBlocks

set_option maxHeartbeats 500000 in
/-- A dense linear four-uniform incidence system with coordinate fibres of size
at most four contains quadratically many edges traversing four fixed ordered blocks. -/
theorem extract (δ : ℝ) (hδ : 0 < δ) :
    let K := ⌈16 / δ⌉₊ + 4
    let N := K
    let γ := δ / (2 * (K : ℝ)^4)
    ∀ {α ι : Type} (U : Finset α) (E : Finset ι) (x : α → ℝ) (R : ι → α → Prop),
      N ≤ U.card → δ * (U.card : ℝ)^2 ≤ E.card →
      (∀ t : ℝ, (U.filter (fun p => x p = t)).card ≤ 4) →
      (∀ e ∈ E, (U.filter (R e)).card = 4) →
      (∀ e ∈ E, ∀ f ∈ E, ∀ p ∈ U, ∀ q ∈ U, p ≠ q →
        R e p → R e q → R f p → R f q → e = f) →
      ∃ A B C D : Finset α, A ⊆ U ∧ B ⊆ U ∧ C ⊆ U ∧ D ⊆ U ∧
        (∀ a ∈ A, ∀ b ∈ B, x a < x b) ∧
        (∀ b ∈ B, ∀ c ∈ C, x b < x c) ∧
        (∀ c ∈ C, ∀ d ∈ D, x c < x d) ∧
        ∃ T ⊆ E, γ * (U.card : ℝ)^2 ≤ T.card ∧
          ∀ e ∈ T, (∃ a ∈ A, R e a) ∧ (∃ b ∈ B, R e b) ∧
            (∃ c ∈ C, R e c) ∧ (∃ d ∈ D, R e d) := by
  dsimp only
  let K := ⌈16 / δ⌉₊ + 4
  have hK : 0 < K := by dsimp [K]; omega
  have hKr : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hKδ : (16 : ℝ) ≤ (K : ℝ) * δ := by
    apply (div_le_iff₀ hδ).mp
    calc
      16 / δ ≤ (⌈16 / δ⌉₊ : ℝ) := Nat.le_ceil _
      _ ≤ K := by dsimp [K]; push_cast; linarith
  intro α ι V A u R hN hdense hcap he hlin
  let E (a : ι) := V.filter (R a)
  let n := V.card
  have hn : K ≤ n := hN
  let w := n / K + 1
  have hw : 0 < w := Nat.zero_lt_succ _
  let coords := V.image u
  let ord := coords.orderIsoOfFin (k := coords.card) rfl
  let rank (x : α) := if h : u x ∈ coords then (ord.symm ⟨u x,h⟩).val else 0
  have hmem {x} (hx : x ∈ V) : u x ∈ coords := mem_image_of_mem _ hx
  have rank_lt {x y} (hx : x ∈ V) (hy : y ∈ V) : rank x < rank y ↔ u x < u y := by
    simp only [rank, dif_pos (hmem hx), dif_pos (hmem hy)]
    exact ord.symm.lt_iff_lt
  have rank_eq {x y} (hx : x ∈ V) (hy : y ∈ V) (hr : rank x = rank y) : u x = u y := by
    rcases lt_trichotomy (u x) (u y) with h | h | h
    · exact False.elim ((ne_of_lt ((rank_lt hx hy).2 h)) hr)
    · exact h
    · exact False.elim ((ne_of_lt ((rank_lt hy hx).2 h)) hr.symm)
  let block (x : α) := rank x / w
  have hbound {x} (hx : x ∈ V) : block x < K := by
    apply (Nat.div_lt_iff_lt_mul hw).2
    have hi : rank x < coords.card := by
      simpa only [rank, dif_pos (hmem hx)] using (ord.symm ⟨u x,hmem hx⟩).isLt
    have hc : coords.card ≤ n := card_image_le
    exact (hi.trans_le hc).trans ((Nat.div_lt_iff_lt_mul hK).mp (Nat.lt_succ_self (n / K))
      |>.trans_eq (Nat.mul_comm w K))
  let cell (j : ℕ) := V.filter (fun x => block x = j)
  have hcell (j : ℕ) : (cell j).card ≤ 4*w := by
    let S := Ico (j*w) ((j+1)*w)
    have hrange {x} (hx : x ∈ cell j) : rank x ∈ S := by
      have heq := (mem_filter.mp hx).2
      change rank x / w = j at heq
      exact mem_Ico.mpr ⟨(Nat.le_div_iff_mul_le hw).mp heq.ge,
        (Nat.div_lt_iff_lt_mul hw).mp (heq ▸ Nat.lt_succ_self _)⟩
    have hf (k : ℕ) : ((cell j).filter (fun x => rank x = k)).card ≤ 4 := by
      by_cases hs : ((cell j).filter (fun x => rank x = k)).Nonempty
      · obtain ⟨x,hx⟩ := hs
        have hxV := (mem_filter.mp (mem_filter.mp hx).1).1
        apply (card_le_card ?_).trans (hcap (u x))
        intro y hy
        have hyV := (mem_filter.mp (mem_filter.mp hy).1).1
        exact mem_filter.mpr ⟨hyV, rank_eq hyV hxV
          ((mem_filter.mp hy).2.trans (mem_filter.mp hx).2.symm)⟩
      · rw [not_nonempty_iff_eq_empty.mp hs, card_empty]
        exact Nat.zero_le _
    calc
      (cell j).card = ((cell j).filter (fun x => rank x ∈ S)).card := by
        rw [filter_eq_self.mpr (fun x hx => hrange hx)]
      _ = ∑ k ∈ S, ((cell j).filter (fun x => rank x = k)).card :=
        (sum_card_fiberwise_eq_card_filter _ _ _).symm
      _ ≤ ∑ _k ∈ S, 4 := sum_le_sum (fun k _ => hf k)
      _ = 4*w := by simp [S, Nat.add_mul, Nat.mul_comm]
  let good := A.filter fun a => Set.InjOn block (E a)
  let bad := A \ good
  have getpair (a : ι) (ha : a ∈ bad) :
      ∃ p : α × α, p.1 ∈ E a ∧ p.2 ∈ E a ∧ block p.1 = block p.2 ∧ p.1 ≠ p.2 := by
    obtain ⟨ha,hg⟩ := mem_sdiff.mp ha
    have h : ¬ Set.InjOn block (E a) := fun h => hg (mem_filter.mpr ⟨ha,h⟩)
    simp only [Set.InjOn, not_forall, exists_prop, SetLike.mem_coe] at h
    obtain ⟨x,hx,y,hy,hxy,hne⟩ := h
    exact ⟨(x,y),hx,hy,hxy,hne⟩
  let choose (a : ↥bad) := Classical.choose (getpair a a.property)
  have chosen (a : ↥bad) :
      (choose a).1 ∈ E a ∧ (choose a).2 ∈ E a ∧
        block (choose a).1 = block (choose a).2 ∧ (choose a).1 ≠ (choose a).2 :=
    Classical.choose_spec (getpair a a.property)
  let pairs := V.biUnion (fun x => (cell (block x)).image (Prod.mk x))
  have hbad : bad.card ≤ n * (4*w) := by
    calc
      bad.card = bad.attach.card := card_attach.symm
      _ ≤ pairs.card := by
        apply card_le_card_of_injOn choose
        · intro a _
          obtain ⟨hx,hy,hxy,_⟩ := chosen a
          obtain ⟨hxV,_⟩ := mem_filter.mp hx
          obtain ⟨hyV,_⟩ := mem_filter.mp hy
          exact mem_biUnion.mpr ⟨(choose a).1, hxV,
            mem_image.mpr ⟨(choose a).2, mem_filter.mpr ⟨hyV, hxy.symm⟩, Prod.mk.eta⟩⟩
        · intro a _ b _ h
          obtain ⟨ha₁,ha₂,_,hne⟩ := chosen a
          obtain ⟨hb₁,hb₂,_,_⟩ := chosen b
          rw [← h] at hb₁ hb₂
          obtain ⟨hp,hap⟩ := mem_filter.mp ha₁
          obtain ⟨hq,haq⟩ := mem_filter.mp ha₂
          exact Subtype.ext (hlin a (sdiff_subset a.property) b (sdiff_subset b.property)
            _ hp _ hq hne hap haq (mem_filter.mp hb₁).2 (mem_filter.mp hb₂).2)
      _ ≤ ∑ x ∈ V, ((cell (block x)).image (Prod.mk x)).card := card_biUnion_le
      _ ≤ ∑ _x ∈ V, 4*w := sum_le_sum (fun _ _ => card_image_le.trans (hcell _))
      _ = n*(4*w) := by simp [n]
  have hpart : bad.card + good.card = A.card :=
    card_sdiff_add_card_eq_card (filter_subset _ _)
  have hmul : w*K ≤ 2*n := by
    dsimp [w]
    rw [add_mul, one_mul]
    have h := Nat.div_mul_le_self n K
    omega
  have hcost : (n : ℝ) * (4 * (w : ℝ)) ≤ δ * (n : ℝ)^2 / 2 := by
    have hm : (w : ℝ) * K ≤ 2 * (n : ℝ) := by exact_mod_cast hmul
    apply (mul_le_mul_iff_right₀ hKr).mp
    nlinarith only [mul_le_mul_of_nonneg_left hm (show (0 : ℝ) ≤ 4*n by positivity),
      mul_le_mul_of_nonneg_left hKδ (show (0 : ℝ) ≤ (n : ℝ)^2/2 by positivity)]
  have hg : δ * (n : ℝ)^2 / 2 ≤ (good.card : ℝ) := by
    have hb : (bad.card : ℝ) ≤ (n : ℝ) * (4 * (w : ℝ)) := by exact_mod_cast hbad
    have hp : (bad.card : ℝ) + (good.card : ℝ) = A.card := by exact_mod_cast hpart
    linarith only [hp, hb, hdense, hcost]
  have hgpos : good.Nonempty := by
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (hK.trans_le hn)
    exact card_pos.mp (Nat.cast_pos.mp ((by positivity : 0 < δ * (n : ℝ)^2/2).trans_le hg))
  let pat (a : ι) := (E a).image block
  let pats := (range K).powersetCard 4
  have hp {a} (ha : a ∈ good) : pat a ∈ pats := by
    obtain ⟨ha,hi⟩ := mem_filter.mp ha
    apply mem_powersetCard.mpr
    refine ⟨?_, (card_image_of_injOn hi).trans (he a ha)⟩
    intro j hj
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (hbound (mem_filter.mp hx).1)
  let fiber (p : Finset ℕ) := good.filter fun a => pat a = p
  have hpn : pats.Nonempty := by obtain ⟨a,ha⟩ := hgpos; exact ⟨_,hp ha⟩
  obtain ⟨P,hP,hmax⟩ := pats.exists_max_image (fun p => (fiber p).card) hpn
  have havg : good.card ≤ (K.choose 4) * (fiber P).card := calc
    good.card = ∑ p ∈ pats, (fiber p).card := card_eq_sum_card_fiberwise (fun a ha => hp ha)
    _ ≤ ∑ p ∈ pats, (fiber P).card := sum_le_sum (fun i hi => hmax i hi)
    _ = (K.choose 4) * (fiber P).card := by simp [pats]
  have hs : (K.choose 4) ≤ K^4 := Nat.choose_le_pow K 4
  have hγ : δ / (2 * (K : ℝ)^4) * (n : ℝ)^2 ≤ (fiber P).card := by
    calc
      _ = (δ * (n : ℝ)^2 / 2) / (K : ℝ)^4 := by ring
      _ ≤ _ := by
        apply (div_le_iff₀ (by positivity : 0 < (K : ℝ)^4)).mpr
        have ht := havg.trans (Nat.mul_le_mul_right (fiber P).card hs)
        have hk : (good.card : ℝ) ≤ (K : ℝ)^4 * (fiber P).card := by exact_mod_cast ht
        linarith only [hg, hk]
  have hP4 := (mem_powersetCard.mp hP).2
  let idx := P.orderEmbOfFin hP4
  let W (i : Fin 4) := cell (idx i)
  have hord (i j : Fin 4) (hij : i < j) (x : α) (hx : x ∈ W i) (y : α) (hy : y ∈ W j) :
      u x < u y := by
    obtain ⟨hxV,hxi⟩ := mem_filter.mp hx
    obtain ⟨hyV,hyj⟩ := mem_filter.mp hy
    apply (rank_lt hxV hyV).mp
    have hb : block x < block y := hxi ▸ hyj ▸ idx.strictMono hij
    contrapose! hb
    exact Nat.div_le_div_right hb
  have hit (a : ι) (ha : a ∈ fiber P) (i : Fin 4) : ∃ x ∈ W i, R a x := by
    obtain ⟨_,hpa⟩ := mem_filter.mp ha
    have hi : idx i ∈ pat a := hpa.symm ▸ P.orderEmbOfFin_mem hP4 i
    obtain ⟨x,hx,hxi⟩ := mem_image.mp hi
    exact ⟨x,mem_filter.mpr ⟨(mem_filter.mp hx).1,hxi⟩,(mem_filter.mp hx).2⟩
  refine ⟨W 0, W 1, W 2, W 3, filter_subset _ _, filter_subset _ _, filter_subset _ _,
    filter_subset _ _, hord 0 1 (by decide), hord 1 2 (by decide), hord 2 3 (by decide),
    fiber P, (filter_subset _ _).trans (filter_subset _ _), hγ, ?_⟩
  exact fun a ha => ⟨hit a ha 0, hit a ha 1, hit a ha 2, hit a ha 3⟩


end OMA.OrderedIncidenceBlocks

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R5_H2_R1_H2_R1_H2_R1.H1 := by
  intro δ hδ
  let K := ⌈16 / δ⌉₊ + 4
  have hK : 0 < (K : ℝ) := by
    exact_mod_cast (show 0 < K by dsimp [K]; omega)
  exact ⟨δ / (2 * (K : ℝ)^4), by positivity, K, OMA.OrderedIncidenceBlocks.extract δ hδ⟩
