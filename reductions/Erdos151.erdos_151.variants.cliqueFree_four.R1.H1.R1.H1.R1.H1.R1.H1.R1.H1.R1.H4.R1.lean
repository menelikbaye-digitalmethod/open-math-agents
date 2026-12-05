import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-! Residual triangle-edge reduction for the exact n = 53 cost-26 equality case
(R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H4): for any admissible cost-26 four-anchor deletion
(Anch, D, I) leaving a 27-vertex residual J = univ \ D, if either Delta(J) >= 8 or J
contains at least 19 edges lying in triangles of J, then Bikov's k <= 7 lemma (H1) and
e(3,8;27) >= 85 (H2) force a 12-vertex clique-free set (tau(G) <= 41). Thus every
admissible cost-26 residual must satisfy Delta(J) <= 7 and |E(J) \ L_J| <= 18 (H3). -/

open Finset SimpleGraph
open scoped Classical

namespace OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1

/-- Bikov's 7-vertex triangle-free link-extension lemma. -/
def H1 : Prop :=
  ∀ (k : ℕ) (L : SimpleGraph (Fin k)), k ≤ 7 → L.CliqueFree 3 →
    ∀ c : Fin k → Fin k → Bool, (∀ x y, c x y = c y x) →
      ∃ d : Fin k → Bool, ∀ x y, L.Adj x y → ¬ (d x = c x y ∧ d y = c x y)

/-- Minimum edge count e(3,8;27) >= 85: every triangle-free 27-vertex graph with
degree sum < 170 (< 85 edges) has an independent set of size 8. -/
def H2 : Prop :=
  ∀ Q : SimpleGraph (Fin 27), Q.CliqueFree 3 →
    (∑ x : Fin 27, (univ.filter (Q.Adj x)).card) < 170 →
    ∃ s, Q.IsNIndepSet 8 s

/-- Sharpened n = 53 anchor-choice target: every admissible cost-26 four-anchor
deletion (Anch, D, I) leaves a 27-vertex residual J = univ \ D with Delta(J) <= 7
and at most 18 edges lying in triangles of J (triangle-edge degree sum <= 36). -/
def H3 : Prop :=
  ∀ (G : SimpleGraph (Fin 53)), G.CliqueFree 4 →
    Erdos151.H 53 = 12 →
    (∀ v, (univ.filter (G.Adj v)).card ≤ 11) →
    (∃ (F : SimpleGraph (Fin 53)), F ≤ G ∧
      (∃ u v, F.Adj u v) ∧
      (∀ v, (∃ u, F.Adj v u) → 8 ≤ (univ.filter (F.Adj v)).card) ∧
      (∀ b x, F.Adj b x → 2 ≤ (univ.filter (fun z => F.Adj b z ∧ F.Adj x z)).card) ∧
      3 * (∑ v : Fin 53, (univ.filter (F.Adj v)).card) ≤
        ∑ v : Fin 53, ∑ u ∈ univ.filter (F.Adj v),
          (univ.filter (fun z => F.Adj v z ∧ F.Adj u z)).card) →
    (¬ ∃ (Anch D : Finset (Fin 53)) (I : Fin 53 → Finset (Fin 53)),
      Anch.card = 4 ∧ D.card ≤ 25 ∧ Anch ⊆ D ∧
      (∀ w ∈ Anch, ∀ x, G.Adj w x → x ∉ I w → x ∈ D) ∧
      (∀ w ∈ Anch, ∀ x ∈ I w, G.Adj w x ∧ ∃ z, G.Adj w z ∧ G.Adj x z) ∧
      (∀ w ∈ Anch, ∀ x ∈ I w, ∀ y ∈ I w, ¬ G.Adj x y) ∧
      (∀ w ∈ Anch, ∀ x ∈ Anch, G.Adj w x → x ∈ I w)) →
    (∃ (Anch D : Finset (Fin 53)) (I : Fin 53 → Finset (Fin 53)),
      Anch.card = 4 ∧ D.card = 26 ∧ Anch ⊆ D ∧
      (∀ w ∈ Anch, ∀ x, G.Adj w x → x ∉ I w → x ∈ D) ∧
      (∀ w ∈ Anch, ∀ x ∈ I w, G.Adj w x ∧ ∃ z, G.Adj w z ∧ G.Adj x z) ∧
      (∀ w ∈ Anch, ∀ x ∈ I w, ∀ y ∈ I w, ¬ G.Adj x y) ∧
      (∀ w ∈ Anch, ∀ x ∈ Anch, G.Adj w x → x ∈ I w)) →
    (∀ (Anch D : Finset (Fin 53)) (I : Fin 53 → Finset (Fin 53)),
      Anch.card = 4 → D.card = 26 → Anch ⊆ D →
      (∀ w ∈ Anch, ∀ x, G.Adj w x → x ∉ I w → x ∈ D) →
      (∀ w ∈ Anch, ∀ x ∈ I w, G.Adj w x ∧ ∃ z, G.Adj w z ∧ G.Adj x z) →
      (∀ w ∈ Anch, ∀ x ∈ I w, ∀ y ∈ I w, ¬ G.Adj x y) →
      (∀ w ∈ Anch, ∀ x ∈ Anch, G.Adj w x → x ∈ I w) →
      (∀ v ∈ univ \ D, ((univ \ D).filter (G.Adj v)).card ≤ 7) ∧
      (∑ x ∈ univ \ D, ((univ \ D).filter (fun y =>
        G.Adj x y ∧ ∃ z ∈ univ \ D, G.Adj x z ∧ G.Adj y z)).card) ≤ 36) →
    cliqueTransversalNumber G ≤ 53 - 12

section Proof

private lemma transversal_le_of_free (G : SimpleGraph (Fin 53))
    (B : Finset (Fin 53)) (hB : 12 ≤ B.card)
    (hfree : ∀ K : Finset (Fin 53), G.IsBigMaximalClique K → ¬ (K ⊆ B)) :
    G.cliqueTransversalNumber ≤ 53 - 12 := by
  classical
  have hT : G.IsCliqueTransversal (Finset.univ \ B) := by
    intro K hK
    by_contra h
    apply hfree K hK
    intro x hx
    by_contra hxB
    exact h ⟨x, hx, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxB⟩⟩
  have hm : (Finset.univ \ B).card ∈
      {j : ℕ | ∃ T : Finset (Fin 53), G.IsCliqueTransversal T ∧ T.card = j} :=
    ⟨_, hT, rfl⟩
  have hs := Nat.sInf_le hm
  change G.cliqueTransversalNumber ≤ (Finset.univ \ B).card at hs
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ B)] at hs
  simp only [Finset.card_univ, Fintype.card_fin] at hs
  omega

private lemma close_from_residual_8 (G : SimpleGraph (Fin 53))
    (Anch D S : Finset (Fin 53)) (I : Fin 53 → Finset (Fin 53))
    (hAc : Anch.card = 4) (hAD : Anch ⊆ D)
    (hcov : ∀ w ∈ Anch, ∀ x, G.Adj w x → x ∉ I w → x ∈ D)
    (hP : ∀ w ∈ Anch, ∀ x ∈ I w, G.Adj w x ∧ ∃ z, G.Adj w z ∧ G.Adj x z)
    (hind : ∀ w ∈ Anch, ∀ x ∈ I w, ∀ y ∈ I w, ¬ G.Adj x y)
    (hself : ∀ w ∈ Anch, ∀ x ∈ Anch, G.Adj w x → x ∈ I w)
    (hSD : S ⊆ univ \ D) (hSc : S.card = 8)
    (hStf : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ¬ (G.Adj x y ∧ G.Adj x z ∧ G.Adj y z))
    (hStri : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z) :
    cliqueTransversalNumber G ≤ 53 - 12 := by
  classical
  have hdisj : Disjoint Anch S := by
    rw [Finset.disjoint_left]
    intro x hxA hxS
    exact (Finset.mem_sdiff.mp (hSD hxS)).2 (hAD hxA)
  refine transversal_le_of_free G (Anch ∪ S) ?_ ?_
  · rw [Finset.card_union_of_disjoint hdisj, hAc, hSc]
  · intro K hK hKsub
    have hnot3 : K.card < 3 := by
      by_contra hge3
      push Not at hge3
      obtain ⟨t, htK, htc⟩ := Finset.exists_subset_card_eq hge3
      have hcl : G.IsNClique 3 t := ⟨fun _ hx _ hy hxy => hK.1.1 (htK hx) (htK hy) hxy, htc⟩
      obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := SimpleGraph.is3Clique_iff.mp hcl
      have hx : x ∈ Anch ∪ S := hKsub (htK (by simp))
      have hy : y ∈ Anch ∪ S := hKsub (htK (by simp))
      have hz : z ∈ Anch ∪ S := hKsub (htK (by simp))
      have mem_I : ∀ w ∈ Anch, ∀ u ∈ Anch ∪ S, G.Adj w u → u ∈ I w := by
        intro w hw u hu hwu
        rcases Finset.mem_union.mp hu with huA | huS
        · exact hself w hw u huA hwu
        · by_contra huI
          exact (Finset.mem_sdiff.mp (hSD huS)).2 (hcov w hw u hwu huI)
      rcases Finset.mem_union.mp hx with hxA | hxS
      · exact hind x hxA y (mem_I x hxA y hy hxy) z (mem_I x hxA z hz hxz) hyz
      · rcases Finset.mem_union.mp hy with hyA | hyS
        · exact hind y hyA x (mem_I y hyA x hx hxy.symm) z (mem_I y hyA z hz hyz) hxz
        · rcases Finset.mem_union.mp hz with hzA | hzS
          · exact hind z hzA x (mem_I z hzA x hx hxz.symm) y (mem_I z hzA y hy hyz.symm) hxy
          · exact hStf x hxS y hyS z hzS ⟨hxy, hxz, hyz⟩
    have hcard2 : K.card = 2 := by have := hK.2; omega
    obtain ⟨x, y, hxy_ne, hKeq⟩ := Finset.card_eq_two.mp hcard2
    have hxK : x ∈ K := by simp [hKeq]
    have hyK : y ∈ K := by simp [hKeq]
    have hxy : G.Adj x y := hK.1.1 hxK hyK hxy_ne
    have htri : ∃ z, G.Adj x z ∧ G.Adj y z := by
      have hx := hKsub hxK
      have hy := hKsub hyK
      have mem_I : ∀ w ∈ Anch, ∀ u ∈ Anch ∪ S, G.Adj w u → u ∈ I w := by
        intro w hw u hu hwu
        rcases Finset.mem_union.mp hu with huA | huS
        · exact hself w hw u huA hwu
        · by_contra huI
          exact (Finset.mem_sdiff.mp (hSD huS)).2 (hcov w hw u hwu huI)
      rcases Finset.mem_union.mp hx with hxA | hxS
      · exact (hP x hxA y (mem_I x hxA y hy hxy)).2
      · rcases Finset.mem_union.mp hy with hyA | hyS
        · obtain ⟨z, hzy, hzx⟩ := (hP y hyA x (mem_I y hyA x hx hxy.symm)).2
          exact ⟨z, hzx, hzy⟩
        · exact hStri x hxS y hyS hxy
    obtain ⟨z, hxz, hyz⟩ := htri
    have hzK : z ∉ K := by
      intro hz
      simp only [hKeq, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact G.irrefl hxz
      · exact G.irrefl hyz
    have hcl' : G.IsClique (↑(insert z K) : Set (Fin 53)) := by
      intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_insert, hKeq, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact (hab rfl).elim
      · exact hxz.symm
      · exact hyz.symm
      · exact hxz
      · exact (hab rfl).elim
      · exact hxy
      · exact hyz
      · exact hxy.symm
      · exact (hab rfl).elim
    have hsub : K ⊆ insert z K := Finset.subset_insert z K
    have heq := hK.1.2 hcl' hsub
    exact hzK (heq (Finset.mem_insert_self z K))

private lemma sum_deg_even_27 (Q : SimpleGraph (Fin 27)) :
    Even (∑ x : Fin 27, (univ.filter (Q.Adj x)).card) := by
  classical
  let E := univ.filter (fun p : Fin 27 × Fin 27 => p.1 < p.2 ∧ Q.Adj p.1 p.2)
  let D := univ.filter (fun p : Fin 27 × Fin 27 => Q.Adj p.1 p.2)
  have hD1 : D.card = ∑ x : Fin 27, (univ.filter (Q.Adj x)).card := by
    simp only [D, Finset.card_filter, Fintype.sum_prod_type]
  have hD2 : D = E ∪ E.image Prod.swap := by
    ext ⟨u, v⟩
    simp only [D, E, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
    constructor
    · intro huv
      rcases lt_trichotomy u v with h | rfl | h
      · exact Or.inl ⟨h, huv⟩
      · exact (Q.irrefl huv).elim
      · exact Or.inr ⟨v, u, ⟨h, huv.symm⟩, rfl, rfl⟩
    · rintro (⟨_, huv⟩ | ⟨a, b, ⟨_, hab⟩, rfl, rfl⟩)
      · exact huv
      · exact hab.symm
  have hdisj : Disjoint E (E.image Prod.swap) := by
    rw [Finset.disjoint_left]
    intro ⟨u, v⟩ h1 h2
    have hlt1 := (Finset.mem_filter.mp h1).2.1
    rcases Finset.mem_image.mp h2 with ⟨⟨a, b⟩, hab, heq⟩
    have hlt2 := (Finset.mem_filter.mp hab).2.1
    simp only [Prod.swap_prod_mk, Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    exact lt_asymm hlt1 hlt2
  refine ⟨E.card, ?_⟩
  rw [← hD1, hD2, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective E Prod.swap_injective]

private lemma bikov_2color_of_deg_le7 (hbik : H1) (Q : SimpleGraph (Fin 27))
    (hQ4 : Q.CliqueFree 4) (hdeg : ∀ v : Fin 27, (univ.filter (Q.Adj v)).card ≤ 7) :
    ∃ c : Fin 27 → Fin 27 → Bool, (∀ x y, c x y = c y x) ∧
      ∀ x y z, Q.Adj x y → Q.Adj x z → Q.Adj y z → ¬ (c x y = c x z ∧ c x y = c y z) := by
  classical
  -- Strong induction on the number of directed edges of F ≤ Q
  suffices ∀ (m : ℕ) (F : SimpleGraph (Fin 27)), F ≤ Q →
      (univ.filter (fun p : Fin 27 × Fin 27 => F.Adj p.1 p.2)).card = m →
      ∃ c : Fin 27 → Fin 27 → Bool, (∀ x y, c x y = c y x) ∧
        ∀ x y z, F.Adj x y → F.Adj x z → F.Adj y z → ¬ (c x y = c x z ∧ c x y = c y z) by
    exact this _ Q le_rfl rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro F hFQ hm
    by_cases hempty : ¬ ∃ u v, F.Adj u v
    · refine ⟨fun _ _ => false, fun _ _ => rfl, ?_⟩
      intro x y _ hxy _ _
      exact (hempty ⟨x, y, hxy⟩).elim
    · push Not at hempty
      obtain ⟨v, u0, hvu0⟩ := hempty
      let F' : SimpleGraph (Fin 27) := {
        Adj := fun x y => F.Adj x y ∧ x ≠ v ∧ y ≠ v
        symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
        loopless := ⟨fun _ h => F.irrefl h.1⟩
      }
      have hF'Q : F' ≤ Q := fun x y h => hFQ h.1
      have hlt : (univ.filter (fun p : Fin 27 × Fin 27 => F'.Adj p.1 p.2)).card < m := by
        rw [← hm]
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
        · intro p hp
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.1⟩
        · intro heq
          have hmem : (v, u0) ∈ univ.filter (fun p : Fin 27 × Fin 27 => F.Adj p.1 p.2) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvu0⟩
          rw [← heq] at hmem
          exact (Finset.mem_filter.mp hmem).2.2.1 rfl
      obtain ⟨c, hcsym, hc⟩ := ih _ hlt F' hF'Q (by congr)
      let N := univ.filter (F.Adj v)
      have hNle : N.card ≤ 7 := le_trans (Finset.card_le_card (fun x hx =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hFQ (Finset.mem_filter.mp hx).2⟩)) (hdeg v)
      let k := N.card
      let e : Fin k ≃ N := (Fintype.equivFinOfCardEq (by simp [k])).symm
      let L : SimpleGraph (Fin k) := {
        Adj := fun i j => F.Adj (e i).val (e j).val
        symm := ⟨fun _ _ h => h.symm⟩
        loopless := ⟨fun _ h => F.irrefl h⟩
      }
      have hLtf : L.CliqueFree 3 := by
        intro t ht
        obtain ⟨a, b, c0, hab, hac, hbc, -⟩ := SimpleGraph.is3Clique_iff.mp ht
        have hva : Q.Adj v (e a).val := hFQ (Finset.mem_filter.mp (e a).property).2
        have hvb : Q.Adj v (e b).val := hFQ (Finset.mem_filter.mp (e b).property).2
        have hvc : Q.Adj v (e c0).val := hFQ (Finset.mem_filter.mp (e c0).property).2
        have habQ : Q.Adj (e a).val (e b).val := hFQ hab
        have hacQ : Q.Adj (e a).val (e c0).val := hFQ hac
        have hbcQ : Q.Adj (e b).val (e c0).val := hFQ hbc
        have hcl : Q.IsNClique 4 ({v, (e a).val, (e b).val, (e c0).val} : Finset (Fin 27)) := by
          have h1 := Q.ne_of_adj hva; have h2 := Q.ne_of_adj hvb; have h3 := Q.ne_of_adj hvc
          have h4 := Q.ne_of_adj habQ; have h5 := Q.ne_of_adj hacQ; have h6 := Q.ne_of_adj hbcQ
          refine ⟨?_, by simp [h1, h2, h3, h4, h5, h6]⟩
          intro x hx y hy hxy
          simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
          rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
          · exact (hxy rfl).elim
          · exact hva
          · exact hvb
          · exact hvc
          · exact hva.symm
          · exact (hxy rfl).elim
          · exact habQ
          · exact hacQ
          · exact hvb.symm
          · exact habQ.symm
          · exact (hxy rfl).elim
          · exact hbcQ
          · exact hvc.symm
          · exact hacQ.symm
          · exact hbcQ.symm
          · exact (hxy rfl).elim
        exact hQ4 _ hcl
      obtain ⟨d, hd⟩ := hbik k L hNle hLtf (fun i j => c (e i).val (e j).val)
        (fun i j => hcsym (e i).val (e j).val)
      let c' : Fin 27 → Fin 27 → Bool := fun x y =>
        if x = v then (if hy : y ∈ N then d (e.symm ⟨y, hy⟩) else false)
        else if y = v then (if hx : x ∈ N then d (e.symm ⟨x, hx⟩) else false)
        else c x y
      have hc'sym : ∀ x y, c' x y = c' y x := by
        intro x y
        by_cases hxv : x = v <;> by_cases hyv : y = v
        · subst hxv; subst hyv; rfl
        · simp [c', hxv, hyv]
        · simp [c', hxv, hyv]
        · simp [c', hxv, hyv, hcsym x y]
      refine ⟨c', hc'sym, ?_⟩
      intro x y z hxy hxz hyz hmono
      have hne_xy : x ≠ y := F.ne_of_adj hxy
      have hne_xz : x ≠ z := F.ne_of_adj hxz
      have hne_yz : y ≠ z := F.ne_of_adj hyz
      by_cases hxv : x = v
      · subst hxv
        have hyN : y ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩
        have hzN : z ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxz⟩
        have hiyz : L.Adj (e.symm ⟨y, hyN⟩) (e.symm ⟨z, hzN⟩) := by simpa [L] using hyz
        have h1 : c' x y = d (e.symm ⟨y, hyN⟩) := by simp [c', hyN]
        have h2 : c' x z = d (e.symm ⟨z, hzN⟩) := by simp [c', hzN]
        have h3 : c' y z = c y z := by simp [c', hne_xy.symm, hne_xz.symm]
        have hbad := hd (e.symm ⟨y, hyN⟩) (e.symm ⟨z, hzN⟩) hiyz
        simp only [Equiv.apply_symm_apply] at hbad
        exact hbad ⟨h1.symm.trans (hmono.2.trans h3), h2.symm.trans ((hmono.1.symm.trans hmono.2).trans h3)⟩
      · by_cases hyv : y = v
        · subst hyv
          have hxN : x ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy.symm⟩
          have hzN : z ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyz⟩
          have hixz : L.Adj (e.symm ⟨x, hxN⟩) (e.symm ⟨z, hzN⟩) := by simpa [L] using hxz
          have h1 : c' x y = d (e.symm ⟨x, hxN⟩) := by simp [c', hxv, hxN]
          have h2 : c' y z = d (e.symm ⟨z, hzN⟩) := by simp [c', hzN]
          have h3 : c' x z = c x z := by simp [c', hxv, hne_yz.symm]
          have hbad := hd (e.symm ⟨x, hxN⟩) (e.symm ⟨z, hzN⟩) hixz
          simp only [Equiv.apply_symm_apply] at hbad
          exact hbad ⟨h1.symm.trans (hmono.1.trans h3), h2.symm.trans ((hmono.2.symm.trans hmono.1).trans h3)⟩
        · by_cases hzv : z = v
          · subst hzv
            have hxN : x ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxz.symm⟩
            have hyN : y ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyz.symm⟩
            have hixy : L.Adj (e.symm ⟨x, hxN⟩) (e.symm ⟨y, hyN⟩) := by simpa [L] using hxy
            have h1 : c' x z = d (e.symm ⟨x, hxN⟩) := by simp [c', hxv, hxN]
            have h2 : c' y z = d (e.symm ⟨y, hyN⟩) := by simp [c', hyv, hyN]
            have h3 : c' x y = c x y := by simp [c', hxv, hyv]
            have hbad := hd (e.symm ⟨x, hxN⟩) (e.symm ⟨y, hyN⟩) hixy
            simp only [Equiv.apply_symm_apply] at hbad
            exact hbad ⟨h1.symm.trans (hmono.1.symm.trans h3), h2.symm.trans (hmono.2.symm.trans h3)⟩
          · have h1 : c' x y = c x y := by simp [c', hxv, hyv]
            have h2 : c' x z = c x z := by simp [c', hxv, hzv]
            have h3 : c' y z = c y z := by simp [c', hyv, hzv]
            rw [h1, h2, h3] at hmono
            exact hc x y z ⟨hxy, hxv, hyv⟩ ⟨hxz, hxv, hzv⟩ ⟨hyz, hyv, hzv⟩ hmono

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
  classical
  intro h1 h2 h3 G hG4 hH53 hdeg hF hno25 hex26
  by_cases hall :
      ∀ (Anch D : Finset (Fin 53)) (I : Fin 53 → Finset (Fin 53)),
        Anch.card = 4 → D.card = 26 → Anch ⊆ D →
        (∀ w ∈ Anch, ∀ x, G.Adj w x → x ∉ I w → x ∈ D) →
        (∀ w ∈ Anch, ∀ x ∈ I w, G.Adj w x ∧ ∃ z, G.Adj w z ∧ G.Adj x z) →
        (∀ w ∈ Anch, ∀ x ∈ I w, ∀ y ∈ I w, ¬ G.Adj x y) →
        (∀ w ∈ Anch, ∀ x ∈ Anch, G.Adj w x → x ∈ I w) →
        (∀ v ∈ univ \ D, ((univ \ D).filter (G.Adj v)).card ≤ 7) ∧
        (∑ x ∈ univ \ D, ((univ \ D).filter (fun y =>
          G.Adj x y ∧ ∃ z ∈ univ \ D, G.Adj x z ∧ G.Adj y z)).card) ≤ 36
  · exact h3 G hG4 hH53 hdeg hF hno25 hex26 hall
  · push Not at hall
    obtain ⟨Anch, D, I, hAc, hDc, hAD, hcov, hP, hind, hself, hfail⟩ := hall
    let J := univ \ D
    have hJc : J.card = 27 := by
      dsimp [J]
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ D)]
      simp only [Finset.card_univ, Fintype.card_fin, hDc]
    by_cases hdeg8 : ∃ v ∈ J, 8 ≤ (J.filter (G.Adj v)).card
    · obtain ⟨v, hvJ, hv8⟩ := hdeg8
      obtain ⟨S, hSsub, hSc⟩ := Finset.exists_subset_card_eq hv8
      refine close_from_residual_8 G Anch D S I hAc hAD hcov hP hind hself
        (fun x hx => (Finset.mem_filter.mp (hSsub hx)).1) hSc ?_ ?_
      · intro x hx y hy z hz ⟨hxy, hxz, hyz⟩
        have hvx : G.Adj v x := (Finset.mem_filter.mp (hSsub hx)).2
        have hvy : G.Adj v y := (Finset.mem_filter.mp (hSsub hy)).2
        have hvz : G.Adj v z := (Finset.mem_filter.mp (hSsub hz)).2
        have hcl : G.IsNClique 4 ({v, x, y, z} : Finset (Fin 53)) := by
          have h1 := G.ne_of_adj hvx; have h2 := G.ne_of_adj hvy; have h3 := G.ne_of_adj hvz
          have h4 := G.ne_of_adj hxy; have h5 := G.ne_of_adj hxz; have h6 := G.ne_of_adj hyz
          refine ⟨?_, by simp [h1, h2, h3, h4, h5, h6]⟩
          intro a ha b hb hab
          simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
          · exact (hab rfl).elim
          · exact hvx
          · exact hvy
          · exact hvz
          · exact hvx.symm
          · exact (hab rfl).elim
          · exact hxy
          · exact hxz
          · exact hvy.symm
          · exact hxy.symm
          · exact (hab rfl).elim
          · exact hyz
          · exact hvz.symm
          · exact hxz.symm
          · exact hyz.symm
          · exact (hab rfl).elim
        exact hG4 _ hcl
      · intro x hx y hy _
        exact ⟨v, (Finset.mem_filter.mp (hSsub hx)).2.symm, (Finset.mem_filter.mp (hSsub hy)).2.symm⟩
    · push Not at hdeg8
      have hdeg7 : ∀ v ∈ J, (J.filter (G.Adj v)).card ≤ 7 := fun v hv => by
        have := hdeg8 v hv; omega
      have htri37 : 37 ≤ ∑ x ∈ J, (J.filter (fun y =>
          G.Adj x y ∧ ∃ z ∈ J, G.Adj x z ∧ G.Adj y z)).card := by
        have hgt := hfail hdeg7
        dsimp only [J] at hgt ⊢
        omega
      -- Transport G|_J to Q : SimpleGraph (Fin 27)
      have hJeq : Fintype.card J = 27 := by simpa [Fintype.card_coe] using hJc
      let e : Fin 27 ≃ J := (Fintype.equivFinOfCardEq hJeq).symm
      let Q : SimpleGraph (Fin 27) := {
        Adj := fun i j => G.Adj (e i).val (e j).val
        symm := ⟨fun _ _ h => h.symm⟩
        loopless := ⟨fun _ h => G.irrefl h⟩
      }
      have hQ4 : Q.CliqueFree 4 := by
        intro t ht
        have hcl : G.IsNClique 4 (t.image (fun i => (e i).val)) := by
          refine ⟨?_, ?_⟩
          · intro a ha b hb hab
            rcases Finset.mem_image.mp ha with ⟨i, hi, rfl⟩
            rcases Finset.mem_image.mp hb with ⟨j, hj, rfl⟩
            exact ht.1 hi hj (fun hij => hab (by rw [hij]))
          · rw [Finset.card_image_of_injective t (fun i j hij => e.injective (Subtype.ext hij))]
            exact ht.2
        exact hG4 _ hcl
      have hQdeg : ∀ i : Fin 27, (univ.filter (Q.Adj i)).card ≤ 7 := by
        intro i
        have hcard_eq : (univ.filter (Q.Adj i)).card = (J.filter (G.Adj (e i).val)).card := by
          refine Finset.card_bij (fun j _ => (e j).val) ?_ ?_ ?_
          · intro j hj
            exact Finset.mem_filter.mpr ⟨(e j).property, (Finset.mem_filter.mp hj).2⟩
          · intro j₁ _ j₂ _ heq
            exact e.injective (Subtype.ext heq)
          · intro y hy
            obtain ⟨hyJ, hadj⟩ := Finset.mem_filter.mp hy
            refine ⟨e.symm ⟨y, hyJ⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
            simpa [Q] using hadj
        rw [hcard_eq]
        exact hdeg7 (e i).val (e i).property
      obtain ⟨c, hcsym, hc⟩ := bikov_2color_of_deg_le7 h1 Q hQ4 hQdeg
      let inTri (i j : Fin 27) : Prop := Q.Adj i j ∧ ∃ k : Fin 27, Q.Adj i k ∧ Q.Adj j k
      let Q1 : SimpleGraph (Fin 27) := {
        Adj := fun i j => Q.Adj i j ∧ (c i j = true ∨ ¬ ∃ k : Fin 27, Q.Adj i k ∧ Q.Adj j k)
        symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.elim (fun hc1 => Or.inl ((hcsym _ _).trans hc1))
          (fun hnt => Or.inr (fun ⟨k, hk1, hk2⟩ => hnt ⟨k, hk2, hk1⟩))⟩⟩
        loopless := ⟨fun _ h => Q.irrefl h.1⟩
      }
      let Q2 : SimpleGraph (Fin 27) := {
        Adj := fun i j => Q.Adj i j ∧ (c i j = false ∨ ¬ ∃ k : Fin 27, Q.Adj i k ∧ Q.Adj j k)
        symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.elim (fun hc1 => Or.inl ((hcsym _ _).trans hc1))
          (fun hnt => Or.inr (fun ⟨k, hk1, hk2⟩ => hnt ⟨k, hk2, hk1⟩))⟩⟩
        loopless := ⟨fun _ h => Q.irrefl h.1⟩
      }
      have hQ1tf : Q1.CliqueFree 3 := by
        intro t ht
        obtain ⟨a, b, c0, hab, hac, hbc, -⟩ := SimpleGraph.is3Clique_iff.mp ht
        have h1t : c a b = true := hab.2.resolve_right (fun h => h ⟨c0, hac.1, hbc.1⟩)
        have h2t : c a c0 = true := hac.2.resolve_right (fun h => h ⟨b, hab.1, hbc.1.symm⟩)
        have h3t : c b c0 = true := hbc.2.resolve_right (fun h => h ⟨a, hab.1.symm, hac.1.symm⟩)
        exact hc a b c0 hab.1 hac.1 hbc.1 ⟨h1t.trans h2t.symm, h1t.trans h3t.symm⟩
      have hQ2tf : Q2.CliqueFree 3 := by
        intro t ht
        obtain ⟨a, b, c0, hab, hac, hbc, -⟩ := SimpleGraph.is3Clique_iff.mp ht
        have h1f : c a b = false := hab.2.resolve_right (fun h => h ⟨c0, hac.1, hbc.1⟩)
        have h2f : c a c0 = false := hac.2.resolve_right (fun h => h ⟨b, hab.1, hbc.1.symm⟩)
        have h3f : c b c0 = false := hbc.2.resolve_right (fun h => h ⟨a, hab.1.symm, hac.1.symm⟩)
        exact hc a b c0 hab.1 hac.1 hbc.1 ⟨h1f.trans h2f.symm, h1f.trans h3f.symm⟩
      -- Vertex-by-vertex identity: deg(Q1, i) + deg(Q2, i) + deg(inTri, i) = 2 * deg(Q, i)
      have hpt : ∀ i : Fin 27,
          (univ.filter (Q1.Adj i)).card + (univ.filter (Q2.Adj i)).card +
            (univ.filter (inTri i)).card = 2 * (univ.filter (Q.Adj i)).card := by
        intro i
        simp only [Finset.card_filter, Finset.mul_sum]
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hij : Q.Adj i j
        · by_cases htr : ∃ k : Fin 27, Q.Adj i k ∧ Q.Adj j k
          · dsimp only [Q1, Q2, inTri]
            cases c i j <;> simp [hij, htr]
          · simp [Q1, Q2, inTri, hij, htr]
        · simp [Q1, Q2, inTri, hij]
      have hsum_id :
          (∑ i : Fin 27, (univ.filter (Q1.Adj i)).card) +
          (∑ i : Fin 27, (univ.filter (Q2.Adj i)).card) +
          (∑ i : Fin 27, (univ.filter (inTri i)).card) =
          2 * (∑ i : Fin 27, (univ.filter (Q.Adj i)).card) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun i _ => hpt i)
      have hQ_sum_le : (∑ i : Fin 27, (univ.filter (Q.Adj i)).card) ≤ 188 := by
        have hle189 : (∑ i : Fin 27, (univ.filter (Q.Adj i)).card) ≤ 189 := by
          calc (∑ i : Fin 27, (univ.filter (Q.Adj i)).card)
              ≤ ∑ _i : Fin 27, 7 := Finset.sum_le_sum (fun i _ => hQdeg i)
            _ = 189 := by simp
        obtain ⟨m, hm⟩ := sum_deg_even_27 Q
        omega
      have htri_eq : (∑ i : Fin 27, (univ.filter (inTri i)).card) =
          ∑ x ∈ J, (J.filter (fun y => G.Adj x y ∧ ∃ z ∈ J, G.Adj x z ∧ G.Adj y z)).card := by
        have h1i : ∀ i : Fin 27, (univ.filter (inTri i)).card =
            (J.filter (fun y => G.Adj (e i).val y ∧ ∃ z ∈ J, G.Adj (e i).val z ∧ G.Adj y z)).card := by
          intro i
          refine Finset.card_bij (fun j _ => (e j).val) ?_ ?_ ?_
          · intro j hj
            obtain ⟨hij, k, hik, hjk⟩ := (Finset.mem_filter.mp hj).2
            exact Finset.mem_filter.mpr ⟨(e j).property, hij, (e k).val, (e k).property, hik, hjk⟩
          · intro j₁ _ j₂ _ heq
            exact e.injective (Subtype.ext heq)
          · intro y hy
            obtain ⟨hyJ, hadj, z, hzJ, hxz, hyz⟩ := Finset.mem_filter.mp hy
            refine ⟨e.symm ⟨y, hyJ⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
            exact ⟨by simpa [Q] using hadj, e.symm ⟨z, hzJ⟩, by simpa [Q] using hxz, by simpa [Q] using hyz⟩
        let f : Fin 53 → ℕ := fun x =>
          (J.filter (fun y => G.Adj x y ∧ ∃ z ∈ J, G.Adj x z ∧ G.Adj y z)).card
        calc (∑ i : Fin 27, (univ.filter (inTri i)).card)
            = ∑ i : Fin 27, f (e i).val := Finset.sum_congr rfl (fun i _ => h1i i)
          _ = ∑ x : J, f x.val := Equiv.sum_comp e (fun x : J => f x.val)
          _ = ∑ x ∈ J, f x := Finset.sum_coe_sort J f
      have htri37' : 37 ≤ ∑ i : Fin 27, (univ.filter (inTri i)).card := htri_eq.symm ▸ htri37
      have hlt170 : (∑ i : Fin 27, (univ.filter (Q1.Adj i)).card) < 170 ∨
          (∑ i : Fin 27, (univ.filter (Q2.Adj i)).card) < 170 := by
        by_contra hge
        push Not at hge
        linarith [hsum_id, hQ_sum_le, htri37', hge.1, hge.2]
      -- Either Q1 or Q2 gives an independent 8-set s0, which lifts to a valid 8-set S ⊆ J
      have lift_indep : ∀ (b : Bool) (Qb : SimpleGraph (Fin 27)),
          (∀ i j, Qb.Adj i j ↔ Q.Adj i j ∧ (c i j = b ∨ ¬ ∃ k : Fin 27, Q.Adj i k ∧ Q.Adj j k)) →
          (∃ s0, Qb.IsNIndepSet 8 s0) → cliqueTransversalNumber G ≤ 53 - 12 := by
        intro b Qb hQb ⟨s0, hs0⟩
        let S := s0.image (fun i => (e i).val)
        have hSc : S.card = 8 := by
          rw [Finset.card_image_of_injective s0 (fun i j hij => e.injective (Subtype.ext hij))]
          exact hs0.card_eq
        refine close_from_residual_8 G Anch D S I hAc hAD hcov hP hind hself
          (fun x hx => by rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact (e i).property)
          hSc ?_ ?_
        · intro x hx y hy z hz ⟨hxy, hxz, hyz⟩
          rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
          rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
          rcases Finset.mem_image.mp hz with ⟨k, hk, rfl⟩
          have hno_b : ∀ u ∈ s0, ∀ v ∈ s0, Q.Adj u v → c u v = !b := by
            intro u hu v hv huv
            have hnotQb : ¬ Qb.Adj u v := hs0.isIndepSet hu hv (Q.ne_of_adj huv)
            rw [hQb] at hnotQb
            cases hcb : c u v <;> cases b
            · exact (hnotQb ⟨huv, Or.inl hcb⟩).elim
            · rfl
            · rfl
            · exact (hnotQb ⟨huv, Or.inl hcb⟩).elim
          have h1 := hno_b i hi j hj hxy
          have h2 := hno_b i hi k hk hxz
          have h3 := hno_b j hj k hk hyz
          exact hc i j k hxy hxz hyz ⟨h1.trans h2.symm, h1.trans h3.symm⟩
        · intro x hx y hy hxy
          rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
          rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
          have hnotQb : ¬ Qb.Adj i j := hs0.isIndepSet hi hj (Q.ne_of_adj hxy)
          rw [hQb] at hnotQb
          have htr : ∃ k : Fin 27, Q.Adj i k ∧ Q.Adj j k := by
            by_contra hnt
            exact hnotQb ⟨hxy, Or.inr hnt⟩
          obtain ⟨k, hik, hjk⟩ := htr
          exact ⟨(e k).val, hik, hjk⟩
      rcases hlt170 with h1lt | h2lt
      · exact lift_indep true Q1 (fun _ _ => Iff.rfl) (h2 Q1 hQ1tf (by convert h1lt))
      · exact lift_indep false Q2 (fun _ _ => Iff.rfl) (h2 Q2 hQ2tf (by convert h2lt))

end Proof

end OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
