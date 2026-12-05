import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H3_R3

import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Opposite intersections in the 65-point octagon problem

The two-fold four-colour proposal of ThVerg (Erdős 107, note 759954)
motivates the cover on each punctured configuration. A counterexample with
the parent's 33-point heptagon property forces all four blocks to have
32 points and every point to lie in exactly two blocks. The three
intersections with one fixed block cover it. One therefore has at least
eleven points and its complementary pair has the same size.

For every point of either intersection, and for the puncture, append that
point to the opposite two blocks. The resulting heptagons both contain
the appended point. Apart from it, they avoid the whole starting
intersection and meet one another only inside the opposite intersection.
The second hypothesis asks for the obstruction to these simultaneous
families at every puncture, retaining the original hull conditions.
-/

open Finset
open scoped Classical

-- Reduction Erdos107.erdos_107.R1.H1.R1.H3.R3.H3.R1 of step Erdos107.erdos_107.R1.H1.R1.H3.R3.H3
-- Credit: @animeinc

namespace OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3_H3_R1

/-- Cover the 64-point configuration by four heptagon-free sets with multiplicity at least two. -/
def H1 : Prop :=
  let P := ℚ × ℚ
  let det (p q r : P) := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let poly (S : Finset P) := ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
    0 ≤ det a b c * det a b d * det a c d * det b c d
  ∀ S : Finset P, S.card = 64 →
    (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c → det a b c ≠ 0) →
    (∀ W ⊆ S, W.card = 33 → ∃ V ⊆ W, V.card = 7 ∧ poly V) →
    (¬ ∃ W ⊆ S, W.card = 8 ∧ poly W) →
    ∃ B : Fin 4 → Finset P, (∀ i, B i ⊆ S ∧ ¬ ∃ W ⊆ B i, W.card = 7 ∧ poly W) ∧
      ∀ x ∈ S, 2 ≤ (univ.filter fun i => x ∈ B i).card

/-- Exclude the linked families of rooted heptagons on opposite sets of at least eleven points. -/
def H2 : Prop :=
  let P := ℚ × ℚ
  let det (p q r : P) := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let poly (S : Finset P) := ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
    0 ≤ det a b c * det a b d * det a c d * det b c d
  let seven (T : Finset P) (z : P) (U : Finset P) := U ⊆ T ∧ z ∈ U ∧ U.card = 7 ∧ poly U
  let fan (T X Y : Finset P) (p : P) := ∀ z ∈ insert p Y, ∃ U V : Finset P,
    seven T z U ∧ seven T z V ∧ (U ∪ V) ∩ insert p Y = {z} ∧ U ∩ V ⊆ insert z X
  let edge (T : Finset P) (a b : P) := a ∈ T ∧ b ∈ T ∧ a ≠ b ∧
    ∀ z ∈ T, z ≠ a → z ≠ b → 0 < det a b z
  let radial (T : Finset P) (r : P) := ∃ U V : Finset P, seven T r U ∧ seven T r V ∧
    ∀ x ∈ U, x ≠ r → ∀ y ∈ V, y ≠ r → 0 ≤ det r x y
  let coords (p : P) : ℝ × ℝ := (p.1,p.2)
  let hull (T : Finset P) := T.filter fun r => coords r ∉ convexHull ℝ (coords '' ((T.erase r) : Set P))
  ∀ T : Finset P, T.card = 65 →
    (∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, a ≠ b → a ≠ c → b ≠ c → det a b c ≠ 0) →
    (∀ W ⊆ T, W.card = 33 → ∃ V ⊆ W, V.card = 7 ∧ poly V) →
    (∃ A ⊆ hull T, A.card = min 5 (hull T).card ∧ (∀ r ∈ A, radial T r) ∧
      ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, a ≠ c ∧ edge T a b ∧ edge T b c) →
    (∀ p ∈ T, ∃ X ⊆ T.erase p, ∃ Y ⊆ T.erase p, Disjoint X Y ∧
      11 ≤ X.card ∧ X.card = Y.card ∧ fan T X Y p ∧ fan T Y X p) →
    ∃ W ⊆ T, W.card = 8 ∧ poly W



lemma count_cover {α : Type*} [DecidableEq α] (S : Finset α) (B : Fin 4 → Finset α) :
    ∑ i, (B i ∩ S).card = ∑ x ∈ S, (univ.filter fun i => x ∈ B i).card := by
  have e := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := (univ : Finset (Fin 4))) (t := S) (fun (i : Fin 4) (x : α) => x ∈ B i)
  simpa only [bipartiteAbove, bipartiteBelow, filter_mem_eq_inter, Finset.inter_comm] using e


lemma cover_rigid {α : Type*} [DecidableEq α] (S : Finset α) (B : Fin 4 → Finset α)
    (m : ℕ) (hsize : S.card = 2*m) (hsub : ∀ i, B i ⊆ S)
    (hcover : ∀ x ∈ S, 2 ≤ (univ.filter fun i => x ∈ B i).card)
    (hbound : ∀ i, (B i).card ≤ m) :
    (∀ i, (B i).card = m) ∧ ∀ x ∈ S, (univ.filter fun i => x ∈ B i).card = 2 := by
  have e := count_cover S B
  simp only [inter_eq_left.mpr (hsub _)] at e
  have lower := sum_le_sum hcover
  have upper := sum_le_sum (s := (univ : Finset (Fin 4))) (fun i _ => hbound i)
  have hl : ∑ x ∈ S, 2 = 4*m := by simp [hsize]; omega
  have hu : ∑ _i : Fin 4, m = 4*m := by simp
  have h₁ : ∑ i, (B i).card = ∑ _i : Fin 4, m := by omega
  have h₂ : ∑ x ∈ S, 2 = ∑ x ∈ S, (univ.filter fun i => x ∈ B i).card := by omega
  exact ⟨fun i => (sum_eq_sum_iff_of_le (fun j _ => hbound j)).mp h₁ i (mem_univ _),
    fun x hx => ((sum_eq_sum_iff_of_le hcover).mp h₂ x hx).symm⟩

lemma opposite_cores {α : Type*} [DecidableEq α] (S : Finset α) (B : Fin 4 → Finset α)
    (ok : Finset α → Prop) (hsize : S.card = 64) (hsub : ∀ i, B i ⊆ S)
    (hok : ∀ i, ok (B i)) (hcard : ∀ i, (B i).card = 32)
    (hdeg : ∀ x ∈ S, (univ.filter fun i => x ∈ B i).card = 2) :
    ∃ A C D E : Finset α,
      (∀ F ∈ [A,C,D,E], F ⊆ S ∧ F.card = 32 ∧ ok F) ∧
      11 ≤ (A ∩ C).card ∧ (A ∩ C).card = (D ∩ E).card ∧
      D ∩ E = S \ (A ∪ C) ∧ A ∩ C = S \ (D ∪ E) := by
  have degree (x) (hx : x ∈ S) := hdeg x hx
  simp only [card_filter, Fin.sum_univ_four] at degree
  have covered : B 0 ⊆ ((B 0 ∩ B 1) ∪ (B 0 ∩ B 2)) ∪ (B 0 ∩ B 3) := by
    intro x hx
    have h := degree x (hsub 0 hx)
    simp only [mem_union, mem_inter, hx, true_and]
    by_contra! bad
    simp_all
  have count := card_le_card covered
  have first := card_union_le (B 0 ∩ B 1) (B 0 ∩ B 2)
  have second := card_union_le ((B 0 ∩ B 1) ∪ (B 0 ∩ B 2)) (B 0 ∩ B 3)
  have big : 11 ≤ (B 0 ∩ B 1).card ∨ 11 ≤ (B 0 ∩ B 2).card ∨ 11 ≤ (B 0 ∩ B 3).card := by
    rw [hcard] at count
    omega
  have assemble (i j k : Fin 4)
      (wide : 11 ≤ (B 0 ∩ B i).card)
      (balance : ∀ x ∈ S,
        (if x ∈ B 0 then 1 else 0) + (if x ∈ B i then 1 else 0) +
        (if x ∈ B j then 1 else 0) + (if x ∈ B k then 1 else 0) = 2) :
      ∃ A C D E : Finset α,
        (∀ F ∈ [A,C,D,E], F ⊆ S ∧ F.card = 32 ∧ ok F) ∧
        11 ≤ (A ∩ C).card ∧ (A ∩ C).card = (D ∩ E).card ∧
        D ∩ E = S \ (A ∪ C) ∧ A ∩ C = S \ (D ∪ E) := by
    have compl (u v w z : Fin 4)
        (h : ∀ x ∈ S, (if x ∈ B u then 1 else 0) + (if x ∈ B v then 1 else 0) +
          (if x ∈ B w then 1 else 0) + (if x ∈ B z then 1 else 0) = 2) :
        B w ∩ B z = S \ (B u ∪ B v) := by
      ext x
      simp only [mem_sdiff, mem_union, mem_inter]
      by_cases hx : x ∈ S
      · have e := h x hx
        by_cases hu : x ∈ B u <;> by_cases hv : x ∈ B v <;>
          by_cases hw : x ∈ B w <;> by_cases hz : x ∈ B z <;> simp_all
      · exact ⟨fun a => False.elim (hx (hsub w a.1)), fun a => False.elim (hx a.1)⟩
    have Y := compl 0 i j k balance
    have X := compl j k 0 i (fun x hx => by have := balance x hx; omega)
    have usub := union_subset (hsub 0) (hsub i)
    have cards := card_union_add_card_inter (B 0) (B i)
    refine ⟨B 0, B i, B j, B k, ?_, wide, ?_, Y, X⟩
    · intro F hF
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
      rcases hF with rfl | rfl | rfl | rfl <;> exact ⟨hsub _, hcard _, hok _⟩
    · rw [Y, card_sdiff_of_subset usub, hsize]
      simp only [hcard] at cards
      omega
  rcases big with hi | hi | hi
  · exact assemble 1 2 3 hi degree
  · exact assemble 2 1 3 hi (fun x hx => by have := degree x hx; omega)
  · exact assemble 3 1 2 hi (fun x hx => by have := degree x hx; omega)

lemma opposite_fan {α : Type*} [DecidableEq α] (poly : Finset α → Prop)
    (T A C X Y : Finset α) (p : α) (hp : p ∈ T)
    (h33 : ∀ W ⊆ T, W.card = 33 → ∃ V ⊆ W, V.card = 7 ∧ poly V)
    (ha : A ⊆ T.erase p ∧ A.card = 32 ∧ ¬ ∃ W ⊆ A, W.card = 7 ∧ poly W)
    (hc : C ⊆ T.erase p ∧ C.card = 32 ∧ ¬ ∃ W ⊆ C, W.card = 7 ∧ poly W)
    (hx : X = A ∩ C) (hy : Y = T.erase p \ (A ∪ C)) :
    ∀ z ∈ insert p Y, ∃ U V : Finset α,
      (U ⊆ T ∧ z ∈ U ∧ U.card = 7 ∧ poly U) ∧
      (V ⊆ T ∧ z ∈ V ∧ V.card = 7 ∧ poly V) ∧
      (U ∪ V) ∩ insert p Y = {z} ∧ U ∩ V ⊆ insert z X := by
  intro z hz
  have outside {w : α} (hw : w ∈ insert p Y) : w ∈ T ∧ w ∉ A ∪ C := by
    rcases mem_insert.mp hw with rfl | h
    · exact ⟨hp, fun h => notMem_erase _ _ (union_subset ha.1 hc.1 h)⟩
    · rw [hy] at h
      exact ⟨mem_of_mem_erase (mem_sdiff.mp h).1, (mem_sdiff.mp h).2⟩
  have grow (F : Finset α) (hF : F ⊆ T.erase p ∧ F.card = 32 ∧ ¬ ∃ W ⊆ F, W.card = 7 ∧ poly W)
      (hzF : z ∉ F) : ∃ U ⊆ insert z F, U ⊆ T ∧ z ∈ U ∧ U.card = 7 ∧ poly U := by
    have sub : insert z F ⊆ T := insert_subset (outside hz).1 (hF.1.trans (erase_subset _ _))
    have size : (insert z F).card = 33 := by rw [card_insert_of_notMem hzF, hF.2.1]
    obtain ⟨U, hU, h7, hpoly⟩ := h33 _ sub size
    refine ⟨U, hU, hU.trans sub, ?_, h7, hpoly⟩
    by_contra h
    exact hF.2.2 ⟨U, fun w hw => (mem_insert.mp (hU hw)).resolve_left (fun e => h (e ▸ hw)), h7, hpoly⟩
  have hzAC := (outside hz).2
  obtain ⟨U, hu, hU⟩ := grow A ha (fun h => hzAC (mem_union_left C h))
  obtain ⟨V, hv, hV⟩ := grow C hc (fun h => hzAC (mem_union_right A h))
  refine ⟨U, V, hU, hV, ?_, ?_⟩
  · ext w
    simp only [mem_inter, mem_union, mem_singleton]
    constructor
    · rintro ⟨hw,hY⟩
      rcases hw with h | h
      · exact (mem_insert.mp (hu h)).resolve_right (fun a => (outside hY).2 (mem_union_left C a))
      · exact (mem_insert.mp (hv h)).resolve_right (fun c => (outside hY).2 (mem_union_right A c))
    · rintro rfl
      exact ⟨Or.inl hU.2.1, hz⟩
  · intro w hw
    rcases mem_inter.mp hw with ⟨h1,h2⟩
    rw [hx, mem_insert, mem_inter]
    by_cases e : w = z
    · exact Or.inl e
    · exact Or.inr ⟨(mem_insert.mp (hu h1)).resolve_left e, (mem_insert.mp (hv h2)).resolve_left e⟩


theorem main : H1 → H2 → OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3.H3 := by
  intro cover force T gp size earlier hull
  classical
  let P := ℚ × ℚ
  let det (p q r : P) := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let poly (S : Finset P) := ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
    0 ≤ det a b c * det a b d * det a c d * det b c d
  change ∃ W ⊆ T, W.card = 8 ∧ poly W
  by_contra noEight
  have h33 (W : Finset P) (hW : W ⊆ T) (hn : W.card = 33) :
      ∃ V ⊆ W, V.card = 7 ∧ poly V := earlier 7 (by decide) (by decide) W hW hn
  apply noEight
  apply force T size gp h33
  · obtain ⟨A,ha,count,radial,edges⟩ := hull
    refine ⟨A,ha,count,?_,edges⟩
    intro r hr
    obtain ⟨U,V,⟨us,uc,ur,up⟩,⟨vs,vc,vr,vp⟩,order⟩ := radial r hr
    exact ⟨U,V,⟨us,ur,by omega,up⟩,⟨vs,vr,by omega,vp⟩,order⟩
  · intro p hp
    let S := T.erase p
    have hS : S ⊆ T := erase_subset _ _
    have s64 : S.card = 64 := by simp [S, card_erase_of_mem hp, size]
    obtain ⟨B,blocks,covers⟩ := cover S s64
      (fun a ha b hb c hc => gp a (hS ha) b (hS hb) c (hS hc))
      (fun W hW => h33 W (hW.trans hS))
      (fun ⟨W,sub,n,hw⟩ => noEight ⟨W,sub.trans hS,n,hw⟩)
    let ok (F : Finset P) := ¬ ∃ W ⊆ F, W.card = 7 ∧ poly W
    have small (i : Fin 4) : (B i).card ≤ 32 := by
      by_contra! large
      obtain ⟨W,sub,sz⟩ := exists_subset_card_eq (show 33 ≤ (B i).card by omega)
      obtain ⟨V,hV,vc,vp⟩ := h33 W (sub.trans ((blocks i).1.trans hS)) sz
      exact (blocks i).2 ⟨V,hV.trans sub,vc,vp⟩
    obtain ⟨caps,deg⟩ := cover_rigid S B 32 s64 (fun i => (blocks i).1) covers small
    obtain ⟨A,C,D,E,good,large,equal,y,x⟩ :=
      opposite_cores S B ok s64 (fun i => (blocks i).1) (fun i => (blocks i).2) caps deg
    have a := good A (by simp)
    have c := good C (by simp)
    have d := good D (by simp)
    have e := good E (by simp)
    refine ⟨A ∩ C, inter_subset_left.trans a.1, D ∩ E, inter_subset_left.trans d.1,
      ?_,large,equal,opposite_fan poly T A C _ _ p hp h33 a c rfl y,
      opposite_fan poly T D E _ _ p hp h33 d e rfl x⟩
    rw [y]
    exact disjoint_left.mpr fun w hw hy => (mem_sdiff.mp hy).2 (mem_union_left C (mem_inter.mp hw).1)

end OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3_H3_R1
