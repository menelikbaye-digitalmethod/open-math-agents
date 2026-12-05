import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R4_H2_R1

/-! Pair averaging adapts @futurum-dev (#67549) and #76474.H1.
The three-colour iteration uses the rainbow marks in #70111. -/
open EuclideanGeometry
open scoped Classical Finset
namespace TripleAnchor
noncomputable section
abbrev Row := AffineSubspace ℝ ℝ²
private lemma through {T : Finset ℝ²} {L : Row}
    (hL : L ∈ linesWithPointsFor 4 (T : Set ℝ²)) {u v : ℝ²}
    (hu : u ∈ L) (hv : v ∈ L) (hne : u ≠ v) : line[ℝ,u,v] = L := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hu hv hne

def Donors (T W Q : Finset ℝ²) (L : Row) : Prop :=
  L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
  3 ≤ (W.filter (fun p => p ∈ L)).card ∧ ∃ q ∈ Q, q ∈ L

def Witness (Q : Finset ℝ²) (p u q : ℝ²) (avoid : Row) : Prop :=
  q ∈ Q ∧ u ≠ p ∧ p ∈ line[ℝ,u,q] ∧ line[ℝ,u,q] ≠ avoid

private lemma one (c : ℝ) (hc : 0 < c) :
    ∃ N : ℕ, ∀ (T W Q : Finset ℝ²) (A : Finset Row) (m : Row → ℝ²)
      (avoid : ℝ² → Row), N ≤ T.card → W ⊆ T → Disjoint W Q →
      c*T.card^2 ≤ (A.card : ℝ) → (∀ l ∈ A, Donors T W Q l) →
      (∀ l ∈ A, m l ∈ W ∧ m l ∈ l) →
      ∃ B ⊆ A, c^2/8*T.card^2 ≤ (B.card : ℝ) ∧
        ∃ u ∈ W, ∃ x : ℝ² → ℝ², ∀ l ∈ B, Witness Q (m l) u (x (m l)) (avoid (m l)) := by
  classical
  obtain ⟨N,hN⟩ := exists_nat_gt (4/c)
  refine ⟨N, ?_⟩
  intro T W Q A m avoid hn hWT hd hA hD hm
  let n : ℝ := T.card
  have hn' : 4/c < n := lt_of_lt_of_le hN (by dsimp [n]; exact_mod_cast hn)
  have hcn : 4 < n*c := (div_lt_iff₀ hc).mp hn'
  have hn0 : 0 < n := lt_trans (by positivity : 0 < 4/c) hn'
  let F := fun p : ℝ² => A.filter (fun l => m l = p)
  let light := T.filter (fun p => ((F p).card : ℝ) < c*n/2)
  let B := A.filter (fun l => m l ∉ light)
  have hsum := Finset.sum_card_fiberwise_eq_card_filter A light m
  have hsum' := congrArg (Nat.cast : ℕ → ℝ) hsum
  push_cast at hsum'
  have hlight : ((A.filter fun l => m l ∈ light).card : ℝ) ≤ n*(c*n/2) := by
    rw [← hsum']
    calc
      _ ≤ ∑ _ ∈ light, c*n/2 := Finset.sum_le_sum fun p hp => (Finset.mem_filter.mp hp).2.le
      _ = (light.card : ℝ)*(c*n/2) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp [n,light]; exact_mod_cast Finset.card_le_card (Finset.filter_subset _ T)) (by positivity)
  have hsplit := Finset.card_filter_add_card_filter_not (s := A) (fun l => m l ∈ light)
  have hs := congrArg (Nat.cast : ℕ → ℝ) hsplit
  push_cast at hs
  change _ + (B.card : ℝ) = _ at hs
  change c*n^2 ≤ _ at hA
  have hB : c*n^2/2 ≤ (B.card : ℝ) := by nlinarith
  let J := fun p : ℝ² => T.filter (fun u => u ∈ W ∧ ∃ q, Witness Q p u q (avoid p))
  have hJ (l : Row) (hl : l ∈ B) : c*n/4 ≤ ((J (m l)).card : ℝ) := by
    let p := m l
    obtain ⟨hlA,hheavy⟩ := Finset.mem_filter.mp hl
    have hf : c*n/2 ≤ ((F p).card : ℝ) := le_of_not_gt fun h => hheavy
      (Finset.mem_filter.mpr ⟨hWT (hm l hlA).1,h⟩)
    let E := (F p).erase (avoid p)
    have pick (k : Row) (hk : k ∈ E) : ∃ u ∈ J p, line[ℝ,u,p] = k := by
      obtain ⟨hne,hkF⟩ := Finset.mem_erase.mp hk
      obtain ⟨hkA,hkp⟩ := Finset.mem_filter.mp hkF
      obtain ⟨hline,hthree,q,hq,hqk⟩ := hD k hkA
      have hpk : p ∈ k := hkp ▸ (hm k hkA).2
      obtain ⟨u,hu,hup⟩ := Finset.exists_mem_ne (by omega : 1 < (W.filter fun z => z ∈ k).card) p
      obtain ⟨huW,huk⟩ := Finset.mem_filter.mp hu
      have he := through hline huk hqk (fun he => Finset.disjoint_left.mp hd huW (he ▸ hq))
      refine ⟨u,Finset.mem_filter.mpr ⟨hWT huW,huW,q,hq,hup,?_,?_⟩,through hline huk hpk hup⟩
      · rwa [he]
      · rwa [he]
    have hsub : E ⊆ (J p).image (fun u => line[ℝ,u,p]) := by
      intro k hk
      exact Finset.mem_image.mpr (pick k hk)
    have hcard := (Finset.card_le_card hsub).trans Finset.card_image_le
    have her : (F p).card ≤ E.card + 1 := by
      by_cases h : avoid p ∈ F p
      · simp [E,Finset.card_erase_of_mem h]; omega
      · simp [E,Finset.erase_eq_of_notMem h]
    have hnat := her.trans (Nat.add_le_add_right hcard 1)
    have hr : ((F p).card : ℝ) ≤ ((J p).card : ℝ) + 1 := by exact_mod_cast hnat
    change _ ≤ ((J p).card : ℝ)
    nlinarith
  have he := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := B) (t := T)
    (fun l u => u ∈ J (m l))
  simp only [Finset.bipartiteAbove,Finset.bipartiteBelow] at he
  have hr := congrArg (Nat.cast : ℕ → ℝ) he
  push_cast at hr
  have hfilter (l : Row) : (T.filter fun u => u ∈ J (m l)) = J (m l) :=
    Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr (Finset.filter_subset ..))
  obtain ⟨u,hu,hcount⟩ := Finset.exists_le_of_sum_le (s := T)
    (f := fun _ => c^2/8*n^2) (g := fun u => ((B.filter fun l => u ∈ J (m l)).card : ℝ))
    (Finset.card_pos.mp (by dsimp [n] at hn0; exact_mod_cast hn0)) (by
      rw [← hr, Finset.sum_const,nsmul_eq_mul]
      calc
        _ = (c*n^2/2)*(c*n/4) := by change n*_ = _; ring
        _ ≤ (B.card : ℝ)*(c*n/4) := mul_le_mul_of_nonneg_right hB (by positivity)
        _ = ∑ _ ∈ B, c*n/4 := by simp
        _ ≤ _ := Finset.sum_le_sum fun l hl => by rw [hfilter]; exact hJ l hl)
  let C := B.filter fun l => u ∈ J (m l)
  have hpos : 0 < (C.card : ℝ) := lt_of_lt_of_le (by positivity) hcount
  obtain ⟨k,hk⟩ := Finset.card_pos.mp (by exact_mod_cast hpos : 0 < C.card)
  have mem (l) (hl : l ∈ C) := (Finset.mem_filter.mp (Finset.mem_filter.mp hl).2).2
  let x (p : ℝ²) := if h : ∃ q, Witness Q p u q (avoid p) then h.choose else p
  refine ⟨C,(Finset.filter_subset ..).trans (Finset.filter_subset ..),hcount,u,(mem k hk).1,x,?_⟩
  intro l hl
  simpa [x,(mem l hl).2] using (mem l hl).2.choose_spec

def PairAt (Q : Finset ℝ²) (a b : ℝ²) (x y : ℝ² → ℝ²) (p : ℝ²) : Prop :=
  x p ∈ Q ∧ y p ∈ Q ∧ a ≠ p ∧ b ≠ p ∧ p ∈ line[ℝ,a,x p] ∧
    p ∈ line[ℝ,b,y p] ∧ line[ℝ,a,x p] ≠ line[ℝ,b,y p]

private theorem pair (c : ℝ) (hc : 0 < c) :
    ∃ d > (0 : ℝ), ∃ N : ℕ, ∀ (T W Q : Finset ℝ²) (A : Finset Row) (m : Row → ℝ²),
      N ≤ T.card → W ⊆ T → Disjoint W Q →
      c*T.card^2 ≤ (A.card : ℝ) → (∀ l ∈ A, Donors T W Q l) →
      (∀ l ∈ A, m l ∈ W ∧ m l ∈ l) →
      ∃ B ⊆ A, d*T.card^2 ≤ (B.card : ℝ) ∧
        ∃ a ∈ W, ∃ b ∈ W, ∃ x y : ℝ² → ℝ², ∀ l ∈ B, PairAt Q a b x y (m l) := by
  obtain ⟨N,hN⟩ := one c hc
  obtain ⟨K,hK⟩ := one (c^2/8) (by positivity)
  refine ⟨(c^2/8)^2/8,by positivity,max N K,?_⟩
  intro T W Q A m hn hw hd hA hD hm
  obtain ⟨B,hB,hBc,a,ha,x,hx⟩ := hN T W Q A m (fun _ => ⊥) (le_trans (le_max_left ..) hn) hw hd hA hD hm
  obtain ⟨C,hC,hCc,b,hb,y,hy⟩ := hK T W Q B m (fun p => line[ℝ,a,x p])
    (le_trans (le_max_right ..) hn) hw hd hBc (fun l hl => hD l (hB hl)) (fun l hl => hm l (hB hl))
  refine ⟨C,hC.trans hB,hCc,a,ha,b,hb,x,y,?_⟩
  intro l hl
  obtain ⟨h1,h2,h3,_⟩ := hx l (hC hl)
  obtain ⟨h4,h5,h6,h7⟩ := hy l hl
  exact ⟨h1,h4,h2,h5,h3,h6,Ne.symm h7⟩

theorem extract (c : ℝ) (hc : 0 < c) :
    ∃ d > (0 : ℝ), ∃ N : ℕ, ∀ (T W Q : Finset ℝ²) (A : Finset Row) (g : Row → Fin 3 → ℝ²),
      N ≤ T.card → W ⊆ T → Disjoint W Q →
      c*T.card^2 ≤ (A.card : ℝ) → (∀ l ∈ A, Donors T W Q l) →
      (∀ l ∈ A, ∀ i, g l i ∈ W ∧ g l i ∈ l) →
      ∃ B ⊆ A, d*T.card^2 ≤ (B.card : ℝ) ∧
        ∃ (a b : Fin 3 → ℝ²) (x y : Fin 3 → ℝ² → ℝ²),
          (∀ i, a i ∈ W ∧ b i ∈ W) ∧
          ∀ l ∈ B, ∀ i, PairAt Q (a i) (b i) (x i) (y i) (g l i) := by
  obtain ⟨d,hd,N,hN⟩ := pair c hc
  obtain ⟨e,he,K,hK⟩ := pair d hd
  obtain ⟨f,hf,M,hM⟩ := pair e he
  refine ⟨f,hf,max (max N K) M,?_⟩
  intro T W Q A g hn hw hdis hA hD hm
  obtain ⟨B,hB,hBc,a,ha,b,hb,x,y,hxy⟩ := hN T W Q A (fun l => g l 0) (by omega) hw hdis hA hD (fun l hl => hm l hl 0)
  obtain ⟨C,hC,hCc,a',ha',b',hb',x',y',hxy'⟩ := hK T W Q B (fun l => g l 1) (by omega) hw hdis hBc
    (fun l hl => hD l (hB hl)) (fun l hl => hm l (hB hl) 1)
  obtain ⟨E,hE,hEc,a'',ha'',b'',hb'',x'',y'',hxy''⟩ := hM T W Q C (fun l => g l 2) (by omega) hw hdis hCc
    (fun l hl => hD l (hB (hC hl))) (fun l hl => hm l (hB (hC hl)) 2)
  refine ⟨E,(hE.trans hC).trans hB,hEc,![a,a',a''],![b,b',b''],![x,x',x''],![y,y',y''],?_,?_⟩
  · intro i
    fin_cases i
    · exact ⟨ha,hb⟩
    · exact ⟨ha',hb'⟩
    · exact ⟨ha'',hb''⟩
  · intro l hl i
    fin_cases i
    · exact hxy l (hC (hE hl))
    · exact hxy' l (hE hl)
    · exact hxy'' l hl
end
end TripleAnchor

/-! Uses @bennybuoy's pivot sampling (#70111) and prescribed-support coloring
(#81097). The final matching selection refines by the two finite fiber indices. -/
open EuclideanGeometry Finset
open scoped Classical

namespace PivotRoles
noncomputable section

theorem roles (A : Finset (AffineSubspace ℝ ℝ²)) (W : Finset ℝ²)
    (h : ∀ L ∈ A, 3 ≤ (W.filter (· ∈ L)).card) :
    ∃ D ⊆ A, A.card ≤ 27*D.card ∧ ∃ g : AffineSubspace ℝ ℝ² → Fin 3 → ℝ²,
      (∀ L ∈ D, ∀ i, g L i ∈ W ∧ g L i ∈ L) ∧
      ∀ L ∈ D, ∀ M ∈ D, ∀ i j, g L i = g M j → i = j := by
  classical
  let C := univ (α := ↥W → Fin 3)
  let col (c : ↥W → Fin 3) (x : ℝ²) := if hx : x ∈ W then c ⟨x,hx⟩ else 0
  let ok (c : ↥W → Fin 3) (L : AffineSubspace ℝ ℝ²) := ∀ i, ∃ p ∈ W, p ∈ L ∧ col c p = i
  have count L (hL : L ∈ A) : C.card ≤ 27*(C.filter (fun c => ok c L)).card := by
    obtain ⟨T,hT,h3⟩ := exists_subset_card_eq (h L hL)
    have ts : T ⊆ W := hT.trans (filter_subset ..)
    let e := T.equivFinOfCardEq h3
    let F := W \ T
    let lift (z : ↥F → Fin 3) (u : ↥W) : Fin 3 :=
      if ht : u.val ∈ T then e ⟨u.val,ht⟩ else z ⟨u.val,mem_sdiff.mpr ⟨u.property,ht⟩⟩
    have lc z : ok (lift z) L := by
      intro i
      let u := e.symm i
      exact ⟨u.val,ts u.property,(mem_filter.mp (hT u.property)).2,by simp [col,lift,ts u.property,u.property,u]⟩
    have inj : Function.Injective lift := by
      intro z w he
      funext u
      have hu := mem_sdiff.mp u.property
      simpa [lift,hu.2] using congrFun he ⟨u.val,hu.1⟩
    have hh := card_le_card_of_injOn (s := univ) (t := C.filter fun c => ok c L) lift
      (fun z _ => mem_filter.mpr ⟨mem_univ _,lc z⟩) inj.injOn
    have hf : 3^F.card ≤ (C.filter fun c => ok c L).card := by simpa using hh
    have hw : W.card = F.card+3 := by
      dsimp [F]
      rw [card_sdiff_of_subset ts]
      have := card_le_card ts
      omega
    change (univ (α := ↥W → Fin 3)).card ≤ _
    simp only [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,hw,pow_add]
    omega
  have dbl := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := C) (t := A) ok
  simp only [bipartiteAbove,bipartiteBelow] at dbl
  have hs := sum_le_sum count
  rw [sum_const,nsmul_eq_mul,← mul_sum,← dbl,mul_sum] at hs
  obtain ⟨c,_,hc⟩ := exists_le_of_sum_le (s := C) (f := fun _ => A.card)
    (g := fun c => 27*(A.filter (ok c)).card) univ_nonempty (by simpa [mul_comm] using hs)
  let D := A.filter (ok c)
  let g (L) (i : Fin 3) := if hL : L ∈ D then ((mem_filter.mp hL).2 i).choose else 0
  have spec L (hL : L ∈ D) i : g L i ∈ W ∧ g L i ∈ L ∧ col c (g L i) = i := by
    simpa [g,hL] using ((mem_filter.mp hL).2 i).choose_spec
  refine ⟨D,filter_subset ..,hc,g,fun L hL i => ⟨(spec L hL i).1,(spec L hL i).2.1⟩,?_⟩
  intro L hl M hm i j he
  exact (spec L hl i).2.2.symm.trans ((congrArg (col c) he).trans (spec M hm j).2.2)

-- A fiber index eliminates both coordinate collisions in a fixed signature.
theorem label {α β : Type} [DecidableEq β] (S : Finset α) (f : α → β)
    (cap : ∀ t, (S.filter (fun a => f a = t)).card ≤ 2) :
    ∃ k : α → Fin 2, ∀ a ∈ S, ∀ b ∈ S, f a = f b → k a = k b → a = b := by
  classical
  let P t := S.filter fun a => f a = t
  let encode (t) (v : ↥(P t)) : Fin 2 :=
    ((P t).equivFin v).castLE (cap t)
  let k (a : α) := if h : a ∈ P (f a) then encode (f a) ⟨a,h⟩ else 0
  refine ⟨k,?_⟩
  intro a ha b hb he hk
  have hn (z : α) (hz : z ∈ S) : z ∈ P (f z) := mem_filter.mpr ⟨hz,rfl⟩
  simp only [k,dif_pos (hn a ha),dif_pos (hn b hb)] at hk
  have step (s t : β) (heq : s = t) (u : ↥(P s)) (v : ↥(P t))
      (hh : encode s u = encode t v) : u.val = v.val := by
    subst t
    exact congrArg Subtype.val ((P s).equivFin.injective (Fin.ext (congrArg (fun k : Fin 2 => k.val) hh)))
  exact step _ _ he _ _ hk
theorem collinear_finset_of_subset_line {T : Finset ℝ²} {a b : ℝ²}
    (hT : ∀ p ∈ T, p ∈ line[ℝ, a, b]) : Collinear ℝ (T : Set ℝ²) := by
  have hgen : ∀ U : Finset ℝ², (∀ p ∈ U, p ∈ line[ℝ, a, b]) →
      Collinear ℝ ((U : Set ℝ²) ∪ ({a, b} : Set ℝ²)) := by
    intro U
    induction U using Finset.induction_on with
    | empty =>
      intro _
      simpa using collinear_pair ℝ a b
    | @insert p U hp ih =>
      intro hU
      have hU' := ih (fun q hq => hU q (Finset.mem_insert_of_mem hq))
      have hpL : p ∈ line[ℝ, a, b] := hU p (Finset.mem_insert_self p U)
      have hsub : ({a, b} : Set ℝ²) ⊆ (U : Set ℝ²) ∪ ({a, b} : Set ℝ²) := Set.subset_union_right
      have hmem : p ∈ affineSpan ℝ ((U : Set ℝ²) ∪ ({a, b} : Set ℝ²)) :=
        affineSpan_mono ℝ hsub hpL
      rw [Finset.coe_insert, Set.insert_union]
      exact (collinear_insert_iff_of_mem_affineSpan hmem).mpr hU'
  exact (hgen T hT).subset Set.subset_union_left

/-- Under `NonCollinearFor 5 S`, any line `line[R, a, b]` contains at most four points of `S`. -/
theorem line_card_le_four {S : Finset ℝ²} (hcap : NonCollinearFor 5 (S : Set ℝ²)) (a b : ℝ²) :
    (S.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 4 := by
  by_contra! hgt
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq (show 5 ≤ (S.filter (fun p => p ∈ line[ℝ, a, b])).card by omega)
  apply hcap (T : Set ℝ²) (Finset.coe_subset.mpr (hTsub.trans (Finset.filter_subset ..)))
    T.finite_toSet (by simpa using hTcard)
  exact collinear_finset_of_subset_line fun p hp => (Finset.mem_filter.mp (hTsub hp)).2


set_option maxHeartbeats 1000000 in
theorem projection_cap (S W Q M : Finset ℝ²) (hW : W ⊆ S) (hQ : Q ⊆ S)
    (hd : Disjoint W Q) (hn : NonCollinearFor 5 (S : Set ℝ²)) (a : ℝ²) (ha : a ∈ W)
    (x : ℝ² → ℝ²) (hs : ∀ u ∈ M, u ∈ W ∧ x u ∈ Q ∧ a ≠ u ∧ u ∈ line[ℝ,a,x u])
    (t : ℝ²) : (M.filter (fun u => x u = t)).card ≤ 2 := by
  classical
  by_cases ht : t ∈ Q
  · let P := S.filter (· ∈ line[ℝ,a,t])
    have hat : a ≠ t := fun he => Finset.disjoint_left.mp hd ha (he ▸ ht)
    have h1 : a ∈ P := mem_filter.mpr ⟨hW ha,left_mem_affineSpan_pair ..⟩
    have h2 : t ∈ P.erase a := mem_erase.mpr ⟨hat.symm,mem_filter.mpr ⟨hQ ht,right_mem_affineSpan_pair ..⟩⟩
    have sub : M.filter (fun u => x u = t) ⊆ (P.erase a).erase t := by
      intro u hu
      obtain ⟨hm,he⟩ := mem_filter.mp hu
      obtain ⟨hw,_,hne,hl⟩ := hs u hm
      exact mem_erase.mpr ⟨fun h => Finset.disjoint_left.mp hd hw (h ▸ ht),
        mem_erase.mpr ⟨hne.symm,mem_filter.mpr ⟨hW hw,he ▸ hl⟩⟩⟩
    have hh := card_le_card sub
    rw [card_erase_of_mem h2,card_erase_of_mem h1] at hh
    have hh' : P.card ≤ 4 := line_card_le_four hn a t
    omega
  · have he : M.filter (fun u => x u = t) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro u hu
      obtain ⟨hm,rfl⟩ := mem_filter.mp hu
      exact ht (hs u hm).2.1
    simp [he]

theorem popular {α β : Type} [Fintype β] [Nonempty β] [DecidableEq β] (S : Finset α) (f : α → β) :
    ∃ b : β, S.card ≤ Fintype.card β * (S.filter (fun x => f x = b)).card := by
  classical
  have h := card_eq_sum_card_fiberwise (s := S) (t := univ) (f := f) (fun x _ => mem_univ _)
  obtain ⟨b,_,hb⟩ := exists_le_of_sum_le (s := (univ : Finset β))
    (f := fun _ => S.card) (g := fun b => Fintype.card β * (S.filter fun x => f x = b).card)
    univ_nonempty (by rw [← mul_sum,← h]; simp)
  exact ⟨b,hb⟩
end
end PivotRoles

open PivotRoles
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R4_H2_R1.H1 := by
  classical
  intro θ hθ
  obtain ⟨d,hd,N,anchors⟩ := TripleAnchor.extract (θ/27) (by positivity)
  refine ⟨d/64,by positivity,N,?_⟩
  intro S W Q hn hw hq dis nc A hA hlines
  obtain ⟨D,hD,hsize,g,hg,rolesep⟩ := roles A W (fun L h => (hlines L h).2.1)
  have hsize' : (A.card : ℝ) ≤ 27*D.card := by exact_mod_cast hsize
  obtain ⟨B,hB,hBc,a,b,x,y,hab,hxy⟩ := anchors S W Q D g hn hw dis (by linarith)
    (fun L h => hlines L (hD h)) hg
  let M (i : Fin 3) := B.image fun L => g L i
  have spec i p (hp : p ∈ M i) : p ∈ W ∧ TripleAnchor.PairAt Q (a i) (b i) (x i) (y i) p := by
    obtain ⟨L,hL,rfl⟩ := mem_image.mp hp
    exact ⟨(hg L (hB hL) i).1,hxy L hL i⟩
  have sx i := label (M i) (x i) (projection_cap S W Q (M i) hw hq dis nc (a i) (hab i).1 (x i)
    (fun p hp => by obtain ⟨hw',hx,_,ha,_,hm,_,_⟩ := spec i p hp; exact ⟨hw',hx,ha,hm⟩))
  have sy i := label (M i) (y i) (projection_cap S W Q (M i) hw hq dis nc (b i) (hab i).2 (y i)
    (fun p hp => by obtain ⟨hw',_,hy,_,hb,_,hm,_⟩ := spec i p hp; exact ⟨hw',hy,hb,hm⟩))
  choose k hk using sx
  choose j hj using sy
  let tag L (i : Fin 3) := (k i (g L i), j i (g L i))
  obtain ⟨v,hv⟩ := popular B tag
  let C := B.filter (fun L => tag L = v)
  have c64 : B.card ≤ 64*C.card := by simpa [C,Fintype.card_fun] using hv
  have cb : C ⊆ B := filter_subset ..
  let P i := C.image (fun L => g L i)
  have pm i : P i ⊆ M i := image_subset_image cb
  have fixed i p (hp : p ∈ P i) : (k i p,j i p) = v i := by
    obtain ⟨L,hL,rfl⟩ := mem_image.mp hp
    exact congrFun (mem_filter.mp hL).2 i
  have xi i : Set.InjOn (x i) (P i : Set _) := by
    intro p hp q hq' he
    exact hk i p (pm i hp) q (pm i hq') he (congrArg Prod.fst ((fixed i p hp).trans (fixed i q hq').symm))
  have yi i : Set.InjOn (y i) (P i : Set _) := by
    intro p hp q hq' he
    exact hj i p (pm i hp) q (pm i hq') he (congrArg Prod.snd ((fixed i p hp).trans (fixed i q hq').symm))
  let X i := (P i).image (x i)
  let m i t := if h : t ∈ X i then (mem_image.mp h).choose else (0 : ℝ²)
  have ms i t (h : t ∈ X i) : m i t ∈ P i ∧ x i (m i t) = t := by
    simpa [m,h] using (mem_image.mp h).choose_spec
  have inv i p (hp : p ∈ P i) : m i (x i p) = p := by
    have h := ms i _ (mem_image_of_mem (x i) hp)
    exact xi i h.1 hp h.2
  have im i : Set.InjOn (m i) (X i : Set _) := by
    intro t ht u hu he
    exact (ms i t ht).2.symm.trans ((congrArg (x i) he).trans (ms i u hu).2)
  refine ⟨a,b,X,fun i t => y i (m i t),m,?_,?_,?_⟩
  · intro i
    refine ⟨(hab i).1,(hab i).2,?_,?_,im i,?_⟩
    · intro t ht
      obtain ⟨p,hp,rfl⟩ := mem_image.mp ht
      exact (spec i p (pm i hp)).2.1
    · exact (yi i).comp (im i) (fun t ht => (ms i t ht).1)
    · intro t ht
      obtain ⟨hw',_,hy,_,_,hl,hr,ne⟩ := spec i _ (pm i (ms i t ht).1)
      rw [(ms i t ht).2] at hl ne
      exact ⟨hy,hw',ne,hl,hr⟩
  · intro i j hij
    apply Finset.disjoint_left.mpr
    intro p hi hj'
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hi
    obtain ⟨u,hu,he⟩ := mem_image.mp hj'
    obtain ⟨L,hL,hl⟩ := mem_image.mp (ms i t ht).1
    obtain ⟨K,hK,hk'⟩ := mem_image.mp (ms j u hu).1
    exact hij (rolesep L (hB (cb hL)) K (hB (cb hK)) i j (hl.trans (he.symm.trans hk'.symm)))
  · let code L := (x 0 (g L 0),x 1 (g L 1))
    have pp L (hl : L ∈ C) i : g L i ∈ P i := mem_image_of_mem _ hl
    have span L (hl : L ∈ C) : line[ℝ,g L 0,g L 1] = L := by
      obtain ⟨⟨u,_,v,_,_,rfl⟩,_⟩ := (hlines L (hD (hB (cb hl)))).1
      exact affineSpan_pair_eq_of_mem_of_mem_of_ne (hg _ (hB (cb hl)) 0).2 (hg _ (hB (cb hl)) 1).2
        (fun he => (by decide : (0:Fin 3) ≠ 1) (rolesep _ (hB (cb hl)) _ (hB (cb hl)) 0 1 he))
    have count : C.card ≤ (((X 0).product (X 1)).filter (fun xy =>
        (∃ z ∈ X 2, m 2 z ∈ line[ℝ,m 0 xy.1,m 1 xy.2]) ∧
        ∃ q ∈ Q, q ∈ line[ℝ,m 0 xy.1,m 1 xy.2])).card := by
      apply card_le_card_of_injOn code
      · intro L hl
        have hX i : x i (g L i) ∈ X i := mem_image_of_mem _ (pp L hl i)
        refine mem_filter.mpr ⟨mem_product.mpr ⟨hX 0,hX 1⟩,?_⟩
        dsimp [code]
        rw [inv 0 _ (pp L hl 0),inv 1 _ (pp L hl 1),span L hl]
        refine ⟨⟨_,hX 2,?_⟩,(hlines L (hD (hB (cb hl)))).2.2⟩
        rw [inv 2 _ (pp L hl 2)]
        exact (hg L (hB (cb hl)) 2).2
      · intro L hl K hK he
        have h0 := xi 0 (pp L hl 0) (pp K hK 0) (congrArg Prod.fst he)
        have h1 := xi 1 (pp L hl 1) (pp K hK 1) (congrArg Prod.snd he)
        rw [← span L hl,h0,h1,span K hK]
    have h64 : (B.card : ℝ) ≤ 64*C.card := by exact_mod_cast c64
    have hc : (C.card : ℝ) ≤ _ := Nat.cast_le.mpr count
    linarith

