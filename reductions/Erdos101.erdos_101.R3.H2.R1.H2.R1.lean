import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1

/-!
# Separating the sixteen anchor witnesses in a four-line

Credit: @zarnab222-dev. The line-through-pair lemma is from the parent
reduction. The desk team independently observed the overlapping-witness count
in notes 215749 and 215909 (@loud-whisper); the proof here removes overlaps among all possible witnesses.

An anchor lies on at most |B|-1 anchor secants, each containing at most two
generated points. Pairs from the same star determine at most
|B| (2(|B|-1))² exceptional lines in total. After deleting them, any choice of
the four anchors of each of the four points uses sixteen distinct anchors.
Finite color coding (H1) separates them into sixteen fixed pools at constant
density cost. H2 concerns four point clouds, each generated only from its own
four pools. It no longer requires a minimum point degree.
-/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R1
open EuclideanGeometry
open scoped Classical
open OMA.R_Erdos101_erdos_101_R3_H2_R1


theorem star_card {V B : Finset ℝ²} {b : ℝ²} (hb : b ∈ B)
    (cap : ∀ a ∈ B, ∀ c ∈ B, a ≠ c → (V.filter (fun p => p ∈ line[ℝ,a,c])).card ≤ 2) :
    ((B.erase b).biUnion fun c => V.filter fun p => p ∈ line[ℝ,b,c]).card ≤ 2*(B.card-1) := by
  calc
    _ ≤ ∑ c ∈ B.erase b, (V.filter (fun p => p ∈ line[ℝ,b,c])).card := Finset.card_biUnion_le
    _ ≤ ∑ _c ∈ B.erase b, 2 := by
      apply Finset.sum_le_sum
      intro c hc
      exact cap b hb c (Finset.mem_of_mem_erase hc) (Finset.ne_of_mem_erase hc).symm
    _ = _ := by simp [Finset.card_erase_of_mem hb, Nat.mul_comm]

theorem crowded_card {V B : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (rich : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (V : Set ℝ²))
    (T : ℝ² → Finset ℝ²) (size : ∀ b ∈ B, (T b).card ≤ 2*(B.card-1)) :
    ((A.filter fun L => ∃ b ∈ B, ∃ p ∈ T b, ∃ q ∈ T b,
    p ≠ q ∧ p ∈ L ∧ q ∈ L)).card ≤ B.card * (2*(B.card-1))^2 := by
  let pairs (b : ℝ²) := (T b) ×ˢ (T b)
  let join : ℝ² × ℝ² → AffineSubspace ℝ ℝ² := fun pq => line[ℝ,pq.1,pq.2]
  have cover : (A.filter fun L => ∃ b ∈ B, ∃ p ∈ T b, ∃ q ∈ T b,
    p ≠ q ∧ p ∈ L ∧ q ∈ L) ⊆ B.biUnion fun b => (pairs b).image join := by
    intro L hL
    obtain ⟨hA,b,hb,p,hp,q,hq,hne,hpL,hqL⟩ := Finset.mem_filter.mp hL
    exact Finset.mem_biUnion.mpr ⟨b,hb,Finset.mem_image.mpr
      ⟨(p,q),Finset.mem_product.mpr ⟨hp,hq⟩,line_through (rich L hA) hpL hqL hne⟩⟩
  calc
    _ ≤ _ := Finset.card_le_card cover
    _ ≤ ∑ b ∈ B, ((pairs b).image join).card := Finset.card_biUnion_le
    _ ≤ ∑ _b ∈ B, (2*(B.card-1))^2 := by
      apply Finset.sum_le_sum
      intro b hb
      refine Finset.card_image_le.trans ?_
      rw [show (pairs b).card = (T b).card ^ 2 by simp [pairs,pow_two]]
      exact Nat.pow_le_pow_left (size b hb) _
    _ = _ := by simp

theorem collision_density {b n K : ℕ} {η : ℝ} (hη : 0 < η)
    (hn : 0 < n) (hk : b^2 ≤ K*n) (large : 64*(K:ℝ)^3 < η^2*n) :
    (b * (2*(b-1))^2 : ℕ) < η*(n:ℝ)^2/2 := by
  have hb : (b:ℝ)^2 ≤ K*n := by exact_mod_cast hk
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hKn : 0 ≤ (K:ℝ)*n := by positivity
  have hb6 : ((b:ℝ)^2)^3 ≤ ((K:ℝ)*n)^3 := pow_le_pow_left₀ (by positivity) hb _
  have hbig := mul_lt_mul_of_pos_right large (show 0 < (n:ℝ)^3 by positivity)
  have hs : (8*(b:ℝ)^3)^2 < (η*(n:ℝ)^2)^2 := by nlinarith only [hb6,hbig]
  have hless : 8*(b:ℝ)^3 < η*(n:ℝ)^2 := by nlinarith [sq_nonneg (8*(b:ℝ)^3-η*(n:ℝ)^2), show 0 ≤ 8*(b:ℝ)^3 by positivity, show 0 ≤ η*(n:ℝ)^2 by positivity]
  have hsub : (((b-1:ℕ):ℝ)) ≤ b := by exact_mod_cast Nat.sub_le b 1
  push_cast
  have hmul := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (show (0:ℝ) ≤ 2*((b-1:ℕ):ℝ) by positivity) (show 2*((b-1:ℕ):ℝ) ≤ 2*(b:ℝ) by linarith) 2) (show 0 ≤ (b:ℝ) by positivity)
  linarith only [hmul,hless]

/-- Finite color coding for sixteen labeled anchors. The same coloring is used
for every member of the subfamily. -/
def H1 : Prop := ∀ (A : Finset (AffineSubspace ℝ ℝ²))
    (f : AffineSubspace ℝ ℝ² → Fin 4 × Fin 4 → ℝ²),
    (∀ L ∈ A, Function.Injective (f L)) →
    ∃ χ : ℝ² → Fin 4 × Fin 4, ∃ G ⊆ A, A.card ≤ 16^16 * G.card ∧
      ∀ L ∈ G, ∀ s, χ (f L s) = s

/-- The geometric problem with sixteen disjoint anchor pools. Each of the four
point sets is generated from its own four pools. -/
def H2 : Prop := ∀ K : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ,
    ∀ V B : Finset ℝ², N ≤ V.card → Disjoint V B →
    NonCollinearFor 5 ((V ∪ B : Finset ℝ²) : Set ℝ²) → B.card^2 ≤ K*V.card →
    ∀ (χ : ℝ² → Fin 4 × Fin 4) (U : Fin 4 → Finset ℝ²),
    (∀ i, U i ⊆ V) → (∀ i j, i ≠ j → Disjoint (U i) (U j)) →
    (∀ i, ∀ p ∈ U i, ∃ w : Fin 4 → ℝ²,
      (∀ j, w j ∈ B ∧ χ (w j) = (i,j)) ∧
      line[ℝ,w 0,w 1] ≠ line[ℝ,w 2,w 3] ∧ p ∈ line[ℝ,w 0,w 1] ∧ p ∈ line[ℝ,w 2,w 3]) →
    ∀ G : Finset (AffineSubspace ℝ ℝ²),
    (∀ L ∈ G, L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧ ∀ i, ∃ p ∈ U i, p ∈ L) →
    (G.card : ℝ) < ε * (V.card : ℝ)^2

set_option maxHeartbeats 1500000 in
theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R1.H2 := by
  classical
  intro colors sparse K η hη
  let D : ℕ := 16^16
  let ε := η / (2*(D:ℝ))
  have hD : (0:ℝ) < D := by norm_num [D]
  have hε : 0 < ε := div_pos hη (by positivity)
  obtain ⟨N,hN⟩ := sparse K ε hε
  obtain ⟨M,hM⟩ := exists_nat_gt (64*(K:ℝ)^3/η^2)
  refine ⟨max N (M+1),?_⟩
  intro V B hn disj nc hK cap gen V0 V1 V2 V3 subs ds A hA _
  let U : Fin 4 → Finset ℝ² := ![V0,V1,V2,V3]
  obtain ⟨h0,h1,h2,h3⟩ := subs
  obtain ⟨d01,d02,d03,d12,d13,d23⟩ := ds
  have sub (i : Fin 4) : U i ⊆ V := by fin_cases i <;> assumption
  have dij (i j : Fin 4) (hij : i ≠ j) : Disjoint (U i) (U j) := by
    fin_cases i <;> fin_cases j <;> first | exact False.elim (hij rfl) | assumption | apply Disjoint.symm; assumption
  have rich : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (V : Set ℝ²) := fun L h => (hA L h).1
  have pick (L) (hL : L ∈ A) (i : Fin 4) : ∃ p ∈ U i, p ∈ L := by
    obtain ⟨_,a,b,c,d⟩ := hA L hL
    have hx : ((U i).filter fun p => p ∈ L).card = 1 := by fin_cases i <;> assumption
    obtain ⟨p,hp⟩ := Finset.card_pos.mp (by omega : 0 < ((U i).filter fun p => p ∈ L).card)
    exact ⟨p,Finset.mem_filter.mp hp⟩
  let t (L : AffineSubspace ℝ ℝ²) (i : Fin 4) := if h : L ∈ A then (pick L h i).choose else 0
  have ht {L} (hL : L ∈ A) (i : Fin 4) : t L i ∈ U i ∧ t L i ∈ L := by
    simpa [t,hL] using (pick L hL i).choose_spec
  let star (V B : Finset ℝ²) (b : ℝ²) : Finset ℝ² :=
    (B.erase b).biUnion fun c => V.filter fun p => p ∈ line[ℝ,b,c]
  let crowded (V B : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)) : Finset (AffineSubspace ℝ ℝ²) :=
    A.filter fun L => ∃ b ∈ B, ∃ p ∈ star V B b, ∃ q ∈ star V B b,
      p ≠ q ∧ p ∈ L ∧ q ∈ L
  have witnesses (p) (hp : p ∈ V) : ∃ w : Fin 4 → ℝ², Function.Injective w ∧
      (∀ j, w j ∈ B ∧ p ∈ star V B (w j)) ∧
      line[ℝ,w 0,w 1] ≠ line[ℝ,w 2,w 3] ∧ p ∈ line[ℝ,w 0,w 1] ∧ p ∈ line[ℝ,w 2,w 3] := by
    obtain ⟨a,ha,b,hb,c,hc,d,hd,hab,hac,had,hbc,hbd,hcd,hneq,hp1,hp2⟩ := gen p hp
    refine ⟨![a,b,c,d],?_,?_,hneq,hp1,hp2⟩
    · intro i j he
      fin_cases i <;> fin_cases j <;> first | rfl | exact (hab he).elim | exact (hac he).elim | exact (had he).elim | exact (hbc he).elim | exact (hbd he).elim | exact (hcd he).elim | exact (hab he.symm).elim | exact (hac he.symm).elim | exact (had he.symm).elim | exact (hbc he.symm).elim | exact (hbd he.symm).elim | exact (hcd he.symm).elim
    · have hit {x y : ℝ²} (hy : y ∈ B) (hne : y ≠ x) (h : p ∈ line[ℝ,x,y]) :
          p ∈ star V B x := Finset.mem_biUnion.mpr
            ⟨y,Finset.mem_erase.mpr ⟨hne,hy⟩,Finset.mem_filter.mpr ⟨hp,h⟩⟩
      intro j
      fin_cases j
      · exact ⟨ha,hit hb hab.symm hp1⟩
      · exact ⟨hb,hit ha hab (by change p ∈ line[ℝ,b,a]; rw [AffineSubspace.affineSpan_pair_comm]; exact hp1)⟩
      · exact ⟨hc,hit hd hcd.symm hp2⟩
      · exact ⟨hd,hit hc hcd (by change p ∈ line[ℝ,d,c]; rw [AffineSubspace.affineSpan_pair_comm]; exact hp2)⟩
  let w (p : ℝ²) := if h : p ∈ V then (witnesses p h).choose else fun _ => 0
  have hw {p} (hp : p ∈ V) := (witnesses p hp).choose_spec
  let F : Finset (AffineSubspace ℝ ℝ²) := A \ crowded V B A
  let f (L : AffineSubspace ℝ ℝ²) (s : Fin 4 × Fin 4) := w (t L s.1) s.2
  have inj (L) (hL : L ∈ F) : Function.Injective (f L) := by
    obtain ⟨hLA,hclean⟩ := Finset.mem_sdiff.mp hL
    rintro ⟨i,a⟩ ⟨j,b⟩ eq
    have hi := ht hLA i
    have hj := ht hLA j
    have hvi := sub i hi.1
    have hvj := sub j hj.1
    have eq' : (witnesses _ hvi).choose a = (witnesses _ hvj).choose b := by simpa [f,w,hvi,hvj] using eq
    by_cases hij : i=j
    · subst j
      exact Prod.ext rfl ((hw hvi).1 eq')
    · exfalso
      have hne : t L i ≠ t L j := fun h => Finset.disjoint_left.mp (dij i j hij) hi.1 (h.symm ▸ hj.1)
      exact hclean (Finset.mem_filter.mpr ⟨hLA,_,((hw hvi).2.1 a).1,_,((hw hvi).2.1 a).2,
        _,eq' ▸ ((hw hvj).2.1 b).2,hne,hi.2,hj.2⟩)
  obtain ⟨χ,G,hGF,hcount,hcolor⟩ := colors F f inj
  let W (i : Fin 4) := (U i).filter fun p => ∀ j, χ (w p j) = (i,j)
  have wsub (i) : W i ⊆ U i := Finset.filter_subset _ _
  have small := hN V B (by omega) disj nc hK χ W (fun i => (wsub i).trans (sub i))
    (fun i j hn => (dij i j hn).mono (wsub i) (wsub j)) (by
      intro i p hp
      have hv := sub i (wsub i hp)
      refine ⟨(witnesses p hv).choose,?_,(hw hv).2.2⟩
      intro j
      exact ⟨((hw hv).2.1 j).1,by simpa [w,hv] using (Finset.mem_filter.mp hp).2 j⟩) G (by
      intro L hL
      have ha := (Finset.mem_sdiff.mp (hGF hL)).1
      refine ⟨rich L ha,fun i => ⟨t L i, Finset.mem_filter.mpr ⟨(ht ha i).1,?_⟩,(ht ha i).2⟩⟩
      exact fun j => hcolor L hL (i,j))
  have scale : 64*(K:ℝ)^3 < η^2*(V.card:ℝ) := by
    have hMN : (M:ℝ) ≤ V.card := by exact_mod_cast (show M ≤ V.card by omega)
    have hh := (div_lt_iff₀ (sq_pos_of_pos hη)).mp hM
    nlinarith [mul_le_mul_of_nonneg_left hMN (sq_nonneg η)]
  have bad := collision_density hη (by omega : 0 < V.card) hK scale
  have bad' : ((crowded V B A).card : ℝ) < η*(V.card:ℝ)^2/2 :=
    lt_of_le_of_lt (by exact_mod_cast crowded_card rich (star V B) (fun b hb => star_card hb cap)) bad
  have hca : (A.card : ℝ) = (F.card : ℝ) + ((crowded V B A).card : ℝ) := by
    exact_mod_cast (Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _ : crowded V B A ⊆ A)).symm
  have c : (F.card : ℝ) ≤ (D:ℝ)*G.card := by exact_mod_cast hcount
  have eps : (D:ℝ)*ε = η/2 := by dsimp [ε]; field_simp
  have good : (F.card : ℝ) < (η/2)*(V.card:ℝ)^2 := by
    calc
      _ ≤ _ := c
      _ < (D:ℝ)*(ε*(V.card:ℝ)^2) := mul_lt_mul_of_pos_left small hD
      _ = _ := by rw [← mul_assoc,eps]
  linarith only [hca,good,bad']

end OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R1
