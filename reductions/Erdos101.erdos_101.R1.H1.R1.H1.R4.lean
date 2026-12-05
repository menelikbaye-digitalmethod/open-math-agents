import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1

/-!
# Hitting four-point lines and lifting the remaining trisecants

The first assertion forgets the marks and asks for a plane curve meeting
many of the specified lines at a configuration point. If few marks are on
it, many lines have three marks off the curve and their fourth point on it.

The second assertion concerns only this constrained geometry. It asks for
a polynomial relation on incidences, using the slope as a third coordinate.
The degree in the point coordinates is bounded independently of the size
of the configuration. The degree in the slope is allowed to grow linearly.
Outside the zero locus of a nonzero coefficient the univariate root bound
controls the entire pencil. Summing gives the required marked curve.

Credit: @futurum-dev. The pencil counting lemmas are due to @ubuwaits.
-/
namespace OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R4

open EuclideanGeometry MvPolynomial
open scoped Classical

def H1 : Prop := ∀ δ : ℝ, 0<δ → ∃ d : ℕ, ∃ η : ℝ, 0<η ∧ ∃ N : ℕ,
  ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
  ∀ A : Finset (AffineSubspace ℝ ℝ²), δ*(S.card:ℝ)^2 ≤ A.card →
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    ∃ G : MvPolynomial (Fin 2) ℝ, G ≠ 0 ∧ G.totalDegree ≤ d ∧
      η*(S.card:ℝ)^2 ≤ (A.filter (fun L => ∃ p ∈ S, p ∈ L ∧ eval (fun i => p i) G=0)).card

def H2 : Prop := ∀ d : ℕ, ∀ δ : ℝ, 0<δ → ∃ e : ℕ, ∃ κ : ℝ, 0<κ ∧ ∃ N : ℕ,
  ∀ S V : Finset ℝ², N ≤ S.card → V ⊆ S → NonCollinearFor 5 (S : Set ℝ²) →
  ∀ G : MvPolynomial (Fin 2) ℝ, G ≠ 0 → G.totalDegree ≤ d →
    (∀ p ∈ V, eval (fun i => p i) G ≠ 0) →
  ∀ A : Finset (AffineSubspace ℝ ℝ²), δ*(S.card:ℝ)^2 ≤ A.card →
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      3 ≤ (V.filter (fun p => p ∈ L)).card ∧ ∃ q ∈ S, q ∈ L ∧ eval (fun i => q i) G=0) →
    ∃ P : Polynomial (MvPolynomial (Fin 2) ℝ), P ≠ 0 ∧
      (∀ j, (P.coeff j).totalDegree ≤ e) ∧ (P.natDegree:ℝ) ≤ κ*S.card/2 ∧
      ∃ T : ℝ² → Finset ℝ, κ*(S.card:ℝ)^2 ≤ ∑ p ∈ V, ((T p).card:ℝ) ∧
        ∀ p ∈ V, ∀ t ∈ T p,
          (∃ q ∈ S, q 1 ≠ p 1 ∧ line[ℝ,p,q] ∈ A ∧ t=(q 0-p 0)/(q 1-p 1)) ∧
          (P.map (eval (fun i => p i))).eval t=0

theorem flag_bound {S V : Finset ℝ²} (hVS : V ⊆ S)
    (P : Polynomial (MvPolynomial (Fin 2) ℝ)) (T : ℝ² → Finset ℝ)
    (ht : ∀ p ∈ V, (T p).card ≤ S.card)
    (hz : ∀ p ∈ V, ∀ t ∈ T p, (P.map (eval (fun i => p i))).eval t=0)
    (j : ℕ) :
    (∑ p ∈ V, (T p).card) ≤ P.natDegree*S.card +
      (V.filter (fun p => eval (fun i => p i) (P.coeff j)=0)).card*S.card := by
  classical
  let Z := V.filter (fun p => eval (fun i => p i) (P.coeff j)=0)
  let O := V.filter (fun p => ¬eval (fun i => p i) (P.coeff j)=0)
  have hroot (p : ℝ²) (hp : p ∈ O) : (T p).card ≤ P.natDegree := by
    obtain ⟨hpV,hne⟩ := Finset.mem_filter.mp hp
    let g := P.map (eval (fun i => p i))
    have hgn : g ≠ 0 := by
      intro h0
      apply hne
      simpa only [g,Polynomial.coeff_map,Polynomial.coeff_zero] using congrArg (fun f : Polynomial ℝ => f.coeff j) h0
    have hsub : (T p).val ⊆ g.roots := by
      intro t ht
      exact (Polynomial.mem_roots hgn).mpr (hz p hpV t ht)
    exact (Polynomial.card_le_degree_of_subset_roots hsub).trans Polynomial.natDegree_map_le
  have ho : O.card ≤ S.card := Finset.card_le_card ((Finset.filter_subset ..).trans hVS)
  have hs := Finset.sum_filter_add_sum_filter_not V
    (fun p => eval (fun i => p i) (P.coeff j)=0) (fun p => (T p).card)
  change (∑ p ∈ Z, (T p).card)+(∑ p ∈ O, (T p).card)=_ at hs
  rw [← hs]
  have h1 : (∑ p ∈ Z, (T p).card) ≤ Z.card*S.card := by
    simpa using Finset.sum_le_sum (s:=Z) (fun p hp => ht p (Finset.mem_filter.mp hp).1)
  have h2 : (∑ p ∈ O, (T p).card) ≤ S.card*P.natDegree :=
    (by simpa using Finset.sum_le_sum (s:=O) hroot : (∑ p ∈ O, (T p).card) ≤ O.card*P.natDegree).trans
      (Nat.mul_le_mul_right _ ho)
  change _ ≤ P.natDegree*S.card + Z.card*S.card
  rw [Nat.mul_comm S.card] at h2
  omega

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R1.H1 := by
  classical
  intro h1 h2 δ hδ
  obtain ⟨d,η,hη,N,hN⟩ := h1 δ hδ
  obtain ⟨e,κ,hκ,M,hM⟩ := h2 d (η/2) (by positivity)
  refine ⟨max d e,min (η/2) (κ/2),lt_min (by positivity) (by positivity),max 1 (max N M),?_⟩
  intro S U hn hUS hcap A hA hRich
  let n : ℝ := S.card
  have hn0 : (0:ℝ)<n := by dsimp [n]; exact_mod_cast (show 0<S.card by omega)
  obtain ⟨G,hG,hd,hHit⟩ := hN S (by omega) hcap A hA (fun L hL => (hRich L hL).1)
  let H := A.filter (fun L => ∃ p ∈ S, p ∈ L ∧ eval (fun i => p i) G=0)
  let Z := U.filter (fun p => eval (fun i => p i) G=0)
  let B := H.filter (fun L => ∃ p ∈ Z, p ∈ L)
  have hB := OMA.R_Erdos101_erdos_101_R1_H1_R1.lines_meeting_points
    (S:=S) (V:=Z) (A:=B) ((Finset.filter_subset ..).trans hUS)
    (fun L hL => (hRich L (Finset.mem_filter.mp (Finset.mem_filter.mp hL).1).1).1)
    (fun L hL => (Finset.mem_filter.mp hL).2)
  by_cases hmany : η/2*n^2 ≤ (B.card:ℝ)
  · refine ⟨G,hG,hd.trans (le_max_left ..),?_⟩
    have hh : (B.card:ℝ) ≤ (Z.card:ℝ)*n := by dsimp [n]; exact_mod_cast hB
    have hZ : η/2*n ≤ Z.card := by
      apply (le_of_mul_le_mul_right (a:=n) _ hn0)
      nlinarith [hmany.trans hh]
    exact (mul_le_mul_of_nonneg_right (min_le_left ..) hn0.le).trans hZ
  let C := H \ B
  let V := U.filter (fun p => eval (fun i => p i) G ≠ 0)
  have hVH : V ⊆ U := Finset.filter_subset ..
  have hCount : (η/2)*n^2 ≤ (C.card:ℝ) := by
    have hsub : H ⊆ B ∪ C := fun L hl => by
      by_cases h : L ∈ B
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hl,h⟩)
    have HH : (H.card:ℝ) ≤ (B.card:ℝ)+C.card := by exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le ..)
    change η*n^2 ≤ (H.card:ℝ) at hHit
    linarith
  have hC (L) (hL : L ∈ C) :
      L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧ 3 ≤ (V.filter (fun p => p ∈ L)).card ∧
      ∃ q ∈ S, q ∈ L ∧ eval (fun i => q i) G=0 := by
    obtain ⟨hH,hnB⟩ := Finset.mem_sdiff.mp hL
    obtain ⟨hLA,hPt⟩ := Finset.mem_filter.mp hH
    obtain ⟨hr,hm⟩ := hRich L hLA
    refine ⟨hr,hm.trans (Finset.card_le_card ?_),hPt⟩
    intro p hp
    obtain ⟨hpU,hpL⟩ := Finset.mem_filter.mp hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hpU,?_⟩,hpL⟩
    intro hz
    exact hnB (Finset.mem_filter.mpr ⟨hH,p,Finset.mem_filter.mpr ⟨hpU,hz⟩,hpL⟩)
  obtain ⟨P,hP,hPd,hR,T,hT,hRel⟩ := hM S V (by omega) (hVH.trans hUS) hcap G hG hd
    (fun p hp => (Finset.mem_filter.mp hp).2) C hCount hC
  let j := P.natDegree
  have hcoeff : P.coeff j ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
  have hsmall (p : ℝ²) (hp : p ∈ V) : (T p).card ≤ S.card := by
    apply le_trans (Finset.card_le_card (t:=S.image (fun q : ℝ² => (q 0-p 0)/(q 1-p 1))) ?_) Finset.card_image_le
    intro t ht
    obtain ⟨q,hq,_,_,he⟩ := (hRel p hp t ht).1
    exact Finset.mem_image.mpr ⟨q,hq,he.symm⟩
  have hbound := flag_bound (hVH.trans hUS) P T hsmall (fun p hp t ht => (hRel p hp t ht).2) j
  let W := V.filter (fun p => eval (fun i => p i) (P.coeff j)=0)
  have hReal : (∑ p ∈ V, ((T p).card:ℝ)) ≤ (P.natDegree:ℝ)*n + (W.card:ℝ)*n := by dsimp [n,W]; exact_mod_cast hbound
  have hcard : κ/2*n ≤ W.card := by
    apply (le_of_mul_le_mul_right (a:=n) _ hn0)
    change κ*n^2 ≤ _ at hT
    change (P.natDegree:ℝ) ≤ κ*n/2 at hR
    nlinarith [hT.trans hReal,mul_le_mul_of_nonneg_right hR hn0.le]
  refine ⟨P.coeff j,hcoeff,(hPd j).trans (le_max_right ..),?_⟩
  exact ((mul_le_mul_of_nonneg_right (min_le_right ..) hn0.le).trans hcard).trans
    (by exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hVH))
-- Low-incidence marks account for at most half the prescribed lines.
theorem dense_pencils {S U : Finset ℝ²} (hUS : U ⊆ S) {δ : ℝ}
    (hδ : 0<δ) (A : Finset (AffineSubspace ℝ ℝ²)) (hA : δ*(S.card:ℝ)^2 ≤ A.card)
    (hr : ∀ L ∈ A, 3 ≤ (U.filter (fun p => p ∈ L)).card) :
    ∃ V ⊆ U, ∃ C ⊆ A, (δ/2)*(S.card:ℝ)^2 ≤ C.card ∧
      (∀ L ∈ C, 3 ≤ (V.filter (fun p => p ∈ L)).card) ∧
      ∀ p ∈ V, (δ/2)*S.card ≤ (A.filter (fun L => p ∈ L)).card := by
  classical
  let m (p : ℝ²) := A.filter (fun L => p ∈ L)
  let θ := δ/2*(S.card:ℝ)
  let V := U.filter (fun p => θ ≤ ((m p).card:ℝ))
  let W := U \ V
  let B := W.biUnion m
  let C := A \ B
  have hW : W.card ≤ S.card := Finset.card_le_card ((Finset.sdiff_subset).trans hUS)
  have hb : (B.card:ℝ) ≤ (δ/2)*(S.card:ℝ)^2 := calc
    (B.card:ℝ) ≤ ∑ p ∈ W, ((m p).card:ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ W, θ := Finset.sum_le_sum fun p hp => by
      obtain ⟨hpU,hnot⟩ := Finset.mem_sdiff.mp hp
      exact le_of_not_ge (fun h => hnot (Finset.mem_filter.mpr ⟨hpU,h⟩))
    _ = (W.card:ℝ)*θ := by simp
    _ ≤ (S.card:ℝ)*θ := mul_le_mul_of_nonneg_right (by exact_mod_cast hW) (by dsimp [θ]; positivity)
    _ = _ := by dsimp [θ]; ring
  have hsub : A ⊆ C ∪ B := by
    intro L hL
    by_cases h : L ∈ B
    · exact Finset.mem_union_right _ h
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hL,h⟩)
  have hh : (A.card:ℝ) ≤ (C.card:ℝ)+B.card := by exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le ..)
  refine ⟨V,Finset.filter_subset ..,C,Finset.sdiff_subset,by linarith,?_,fun p hp => (Finset.mem_filter.mp hp).2⟩
  intro L hL
  obtain ⟨hLA,hnot⟩ := Finset.mem_sdiff.mp hL
  refine (hr L hLA).trans (Finset.card_le_card ?_)
  intro p hp
  obtain ⟨hpU,hpL⟩ := Finset.mem_filter.mp hp
  refine Finset.mem_filter.mpr ⟨?_,hpL⟩
  by_contra hn
  exact hnot (Finset.mem_biUnion.mpr ⟨p,Finset.mem_sdiff.mpr ⟨hpU,hn⟩,Finset.mem_filter.mpr ⟨hLA,hpL⟩⟩)

theorem hitting_necessary (h : OMA.R_Erdos101_erdos_101_R1_H1_R1.H1) : H1 := by
  classical
  intro δ hδ
  obtain ⟨d,c,hc,N,hN⟩ := h (δ/2) (by positivity)
  refine ⟨d,c*δ/8,by positivity,N,?_⟩
  intro S hn hcap A hA hRich
  obtain ⟨V,hVS,C,hCA,hC,hMarks,hpencils⟩ := dense_pencils (U:=S) (Finset.Subset.refl S) hδ A hA
    (fun L hL => by rw [OMA.R_Erdos101_erdos_101_R1.four_points (hRich L hL)]; decide)
  obtain ⟨G,hG,hd,hMass⟩ := hN S V hn hVS hcap C hC (fun L hL => ⟨hRich L (hCA hL),hMarks L hL⟩)
  let Z := V.filter (fun p => eval (fun i => p i) G=0)
  let B := A.filter (fun L => ∃ p ∈ S, p ∈ L ∧ eval (fun i => p i) G=0)
  have hZ : Z ⊆ S := (Finset.filter_subset ..).trans hVS
  have he (p : ℝ²) (hp : p ∈ Z) :
      A.filter (fun L => p ∈ L) = B.filter (fun L => p ∈ L) := by
    ext L
    simp only [B,Finset.mem_filter]
    exact ⟨fun ⟨hL,hpL⟩ => ⟨⟨hL,p,hZ hp,hpL,(Finset.mem_filter.mp hp).2⟩,hpL⟩,
      fun ⟨⟨hL,_⟩,hpL⟩ => ⟨hL,hpL⟩⟩
  have hb := OMA.R_Erdos101_erdos_101_R1_H1_R1.marked_incidence_bound hZ (B:=B)
    (fun L hL => hRich L (Finset.mem_filter.mp hL).1)
  have hlow : (Z.card:ℝ)*(δ/2*S.card) ≤ 4*(B.card:ℝ) := calc
    _ = ∑ _p ∈ Z, δ/2*(S.card:ℝ) := by simp
    _ ≤ ∑ p ∈ Z, ((B.filter (fun L => p ∈ L)).card:ℝ) := Finset.sum_le_sum fun p hp => by
      rw [← he p hp]; exact hpencils p (Finset.mem_filter.mp hp).1
    _ ≤ _ := by exact_mod_cast hb
  change c*S.card ≤ (Z.card:ℝ) at hMass
  refine ⟨G,hG,hd,?_⟩
  change c*δ/8*(S.card:ℝ)^2 ≤ (B.card:ℝ)
  nlinarith [mul_le_mul_of_nonneg_right hMass (by positivity : 0 ≤ δ/2*(S.card:ℝ))]

-- Through each point there is at most one horizontal line; all other
-- incident lines are distinguished by slopes witnessed by points of S.
theorem pencil_slopes {S : Finset ℝ²} (A : Finset (AffineSubspace ℝ ℝ²))
    (hr : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) (p : ℝ²) :
    ∃ T : Finset ℝ, (A.filter (fun L => p ∈ L)).card ≤ T.card+1 ∧
      ∀ t ∈ T, ∃ q ∈ S, q 1 ≠ p 1 ∧ line[ℝ,p,q] ∈ A ∧ t=(q 0-p 0)/(q 1-p 1) := by
  classical
  let K := A.filter (fun L => p ∈ L)
  let pred (o : Option ℝ) (x : ℝ²) : Prop := match o with
    | none => x 1=p 1
    | some m => x 0=p 0 + m*(x 1-p 1)
  let prop (L : AffineSubspace ℝ ℝ²) (o : Option ℝ) := ∀ x : ℝ², x ∈ L ↔ pred o x
  have hchart (L) (hl : L ∈ K) : ∃ o, prop L o := by
    obtain ⟨hA,hp⟩ := Finset.mem_filter.mp hl
    rcases OMA.R_Erdos101_erdos_101_R1.charts (hr L hA) with ⟨b,hb⟩|⟨m,b,hm⟩
    · exact ⟨none,fun x => by change (x ∈ L ↔ x 1=p 1); rw [(hb p).mp hp]; exact hb x⟩
    · refine ⟨some m,fun x => ?_⟩
      change (x ∈ L ↔ x 0=p 0+m*(x 1-p 1))
      rw [hm x,(hm p).mp hp]
      ring_nf
  let f (L : AffineSubspace ℝ ℝ²) := if h : L ∈ K then (hchart L h).choose else none
  have hf (L) (hL : L ∈ K) : prop L (f L) := by
    simpa only [f,dif_pos hL] using (hchart L hL).choose_spec
  let T := (K.image f).eraseNone
  refine ⟨T,?_,?_⟩
  · have hi : Set.InjOn f (K : Set (AffineSubspace ℝ ℝ²)) := by
      intro L hL M hM he
      ext x
      exact ((hf L hL x).trans (he ▸ (hf M hM x).symm))
    have hcode : K.image f ⊆ insert none (T.image some) := by
      intro o ho
      cases o with
      | none => simp
      | some t =>
        apply Finset.mem_insert_of_mem
        exact Finset.mem_image.mpr ⟨t,by simpa only [T,Finset.mem_eraseNone] using ho,rfl⟩
    change K.card ≤ T.card+1
    calc
      K.card = (K.image f).card := (Finset.card_image_of_injOn hi).symm
      _ ≤ (insert none (T.image some)).card := Finset.card_le_card hcode
      _ ≤ (T.image some).card+1 := Finset.card_insert_le ..
      _ ≤ T.card+1 := Nat.add_le_add_right Finset.card_image_le 1
  · intro t ht
    have hsome : some t ∈ K.image f := by simpa only [T,Finset.mem_eraseNone] using ht
    obtain ⟨L,hL,hcode⟩ := Finset.mem_image.mp hsome
    have hg := hf L hL
    rw [hcode] at hg
    have hfL := hr L (Finset.mem_filter.mp hL).1
    have hCard := OMA.R_Erdos101_erdos_101_R1.four_points hfL
    obtain ⟨q,hq,hne⟩ := Finset.exists_mem_ne (by omega : 1<(S.filter (fun q => q ∈ L)).card) p
    obtain ⟨hqS,hqL⟩ := Finset.mem_filter.mp hq
    have hline := OMA.R_Erdos101_erdos_101_R1.line_through hfL (Finset.mem_filter.mp hL).2 hqL hne.symm
    have hq' : q 0=p 0 + t*(q 1-p 1) := (hg q).mp hqL
    have hy : q 1 ≠ p 1 := by
      intro he
      exact hne (OMA.R_Erdos101_erdos_101_R1.coordinates_eq (by simpa [he] using hq') he)
    refine ⟨q,hqS,hy,hline ▸ (Finset.mem_filter.mp hL).1,?_⟩
    apply (eq_div_iff (sub_ne_zero.mpr hy)).mpr
    linarith

-- Conversely, discard low-degree marked points before invoking marked
-- capture. The resulting coefficient curve gives a constant-in-slope
-- polynomial and a quadratic number of distinct marked incidences.
theorem flag_necessary (h : OMA.R_Erdos101_erdos_101_R1_H1_R1.H1) : H2 := by
  classical
  intro d δ hδ
  obtain ⟨e,c,hc,N,hN⟩ := h (δ/2) (by positivity)
  obtain ⟨M,hM⟩ := exists_nat_gt (4/δ)
  refine ⟨e,c*δ/4,by positivity,max N M,?_⟩
  intro S V hn hVS hcap G _ _ _ A hA hrich
  obtain ⟨W,hWV,C,hCA,hC,hMarks,hpencil⟩ := dense_pencils hVS hδ A hA (fun L hL => (hrich L hL).2.1)
  obtain ⟨F,hF,hdeg,hcnt⟩ := hN S W (by omega) (hWV.trans hVS) hcap C hC
    (fun L hL => ⟨(hrich L (hCA hL)).1,hMarks L hL⟩)
  let Z := W.filter (fun p => eval (fun i => p i) F=0)
  have hZV : Z ⊆ V := (Finset.filter_subset ..).trans hWV
  choose T hT hcode using pencil_slopes A (fun L hL => (hrich L hL).1)
  let T' (p : ℝ²) : Finset ℝ := if p ∈ Z then T p else ∅
  have hthreshold : 4 ≤ δ*(S.card:ℝ) := by
    have h1 := (div_lt_iff₀ hδ).mp hM
    have h2 : (M:ℝ) ≤ S.card := by exact_mod_cast (show M ≤ S.card by omega)
    nlinarith [mul_le_mul_of_nonneg_left h2 hδ.le]
  have hsize (p : ℝ²) (hp : p ∈ Z) : δ/4*(S.card:ℝ) ≤ (T' p).card := by
    have hhit := hpencil p (Finset.mem_filter.mp hp).1
    have hcard : ((A.filter (fun L => p ∈ L)).card:ℝ) ≤ ((T p).card:ℝ)+1 := by exact_mod_cast hT p
    simp only [T',if_pos hp]
    linarith
  refine ⟨Polynomial.C F,by simpa using hF,?_,by simp; positivity,T',?_,?_⟩
  · intro j
    by_cases hj : j=0
    · simpa [hj] using hdeg
    · simp [Polynomial.coeff_C,hj]
  · change c*S.card ≤ (Z.card:ℝ) at hcnt
    calc
      c*δ/4*(S.card:ℝ)^2 = (c*S.card)*(δ/4*S.card) := by ring
      _ ≤ (Z.card:ℝ)*(δ/4*S.card) := mul_le_mul_of_nonneg_right hcnt (by positivity)
      _ = ∑ _p ∈ Z, δ/4*(S.card:ℝ) := by simp
      _ ≤ ∑ p ∈ Z, ((T' p).card:ℝ) := Finset.sum_le_sum hsize
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hZV fun _ _ _ => Nat.cast_nonneg _
  · intro p _ t ht
    by_cases hp : p ∈ Z
    · rw [show T' p=T p by simp [T',hp]] at ht
      exact ⟨hcode p t ht,by simpa using (Finset.mem_filter.mp hp).2⟩
    · simp [T',hp] at ht

theorem equivalence : OMA.R_Erdos101_erdos_101_R1_H1_R1.H1 ↔ H1 ∧ H2 :=
  ⟨fun h => ⟨hitting_necessary h,flag_necessary h⟩, fun ⟨h1,h2⟩ => main h1 h2⟩

end OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R4
