import OMAReductions.R_Erdos101_erdos_101_R19_H2_R1_H3_R1
import Mathlib

/-!
# Support Separation for a Linear Family of Four-Element Blocks (`Erdos101.R19.H2.R1.H3.R1.H1`)

Discards at most `16 * P.card * W.card` blocks containing a support-conflicting pair of vertices,
and averages over uniform 4-colorings of `W` to separate the pairwise-disjoint supports of the
remaining blocks with factor `4 ^ 16`.
-/

namespace OMA.E101R19H2R1H3R1H1

open Finset
open scoped BigOperators Classical

lemma exists_ordered_four {α : Type*} [DecidableEq α] {s m : Finset α}
    (hs : s.card = 4) (hm : 2 ≤ (s ∩ m).card) :
    ∃ e : Fin 4 → α, Function.Injective e ∧ (∀ i : Fin 4, e i ∈ s) ∧
      (∀ i : Fin 4, i.val < 2 → e i ∈ m) := by
  obtain ⟨x0, hx0, x1, hx1, h01⟩ := Finset.one_lt_card.mp (by omega : 1 < (s ∩ m).card)
  obtain ⟨hx0s, hx0m⟩ := Finset.mem_inter.mp hx0
  obtain ⟨hx1s, hx1m⟩ := Finset.mem_inter.mp hx1
  set t := (s.erase x0).erase x1
  have hx1_er : x1 ∈ s.erase x0 := Finset.mem_erase.mpr ⟨h01.symm, hx1s⟩
  have ht_card : t.card = 2 := by
    have h1 := Finset.card_erase_add_one hx0s
    have h2 := Finset.card_erase_add_one hx1_er
    change t.card + 1 = (s.erase x0).card at h2
    omega
  obtain ⟨x2, hx2, x3, hx3, h23⟩ := Finset.one_lt_card.mp (by omega : 1 < t.card)
  obtain ⟨h21, hx2'⟩ := Finset.mem_erase.mp hx2
  obtain ⟨h20, hx2s⟩ := Finset.mem_erase.mp hx2'
  obtain ⟨h31, hx3'⟩ := Finset.mem_erase.mp hx3
  obtain ⟨h30, hx3s⟩ := Finset.mem_erase.mp hx3'
  let e : Fin 4 → α := ![x0, x1, x2, x3]
  refine ⟨e, ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp [e] at hij ⊢
    all_goals first | exact absurd hij h01 | exact absurd hij h01.symm |
      exact absurd hij h20 | exact absurd hij h20.symm |
      exact absurd hij h30 | exact absurd hij h30.symm |
      exact absurd hij h21 | exact absurd hij h21.symm |
      exact absurd hij h31 | exact absurd hij h31.symm |
      exact absurd hij h23 | exact absurd hij h23.symm
  · intro i
    fin_cases i <;> simp [e, hx0s, hx1s, hx2s, hx3s]
  · intro i hi
    fin_cases i <;> simp [e, hx0m, hx1m] at hi ⊢

lemma card_colorings_agree {α : Type*} [DecidableEq α] (W T : Finset α) (hTW : T ⊆ W)
    (target : α → Fin 4) :
    4 ^ T.card *
      (Finset.univ.filter fun ω : ↥W → Fin 4 => ∀ a : ↥W, a.1 ∈ T → ω a = target a.1).card =
      Fintype.card (↥W → Fin 4) := by
  set R : Finset (↥W → Fin 4) :=
    Finset.univ.filter fun ω : ↥W → Fin 4 => ∀ a : ↥W, a.1 ∈ T → ω a = target a.1
  have hbij : R.card = (Finset.univ : Finset (↥(W \ T) → Fin 4)).card := by
    refine Finset.card_bij'
      (fun ω _ x => ω ⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩)
      (fun η _ a => if ha : a.1 ∈ T then target a.1 else η ⟨a.1, Finset.mem_sdiff.mpr ⟨a.2, ha⟩⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun η _ => by
        simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
        intro a ha
        simp [ha])
      (fun ω hω => by
        have hspec := (Finset.mem_filter.mp hω).2
        funext a
        by_cases ha : a.1 ∈ T
        · simp [ha, hspec a ha]
        · simp [ha])
      (fun η _ => by
        funext x
        have hx : x.1 ∉ T := (Finset.mem_sdiff.mp x.2).2
        simp [hx])
  have hR_card : R.card = 4 ^ (W \ T).card := by
    rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  have hW_card : Fintype.card (↥W → Fin 4) = 4 ^ W.card := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  rw [hR_card, hW_card, ← pow_add, add_comm, Finset.card_sdiff_add_card_eq_card hTW]

end OMA.E101R19H2R1H3R1H1

open Finset OMA.E101R19H2R1H3R1H1
open scoped BigOperators Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R19_H2_R1_H3_R1.H1 := by
  intro α β _ P W M G B S hB hlin hS hdeg
  set U := G.biUnion B
  have hUP : U ⊆ P := Finset.biUnion_subset.mpr fun f hf => (hB f hf).1
  set G_bad := G.filter fun f => ∃ p ∈ B f, ∃ q ∈ B f, p ≠ q ∧ ¬ Disjoint (S p) (S q)
  set G_good := G.filter fun f => ¬ (∃ p ∈ B f, ∃ q ∈ B f, p ≠ q ∧ ¬ Disjoint (S p) (S q))
  have hG_split : G.card = G_bad.card + G_good.card := by
    have := Finset.sum_filter_add_sum_filter_not G
      (fun f => ∃ p ∈ B f, ∃ q ∈ B f, p ≠ q ∧ ¬ Disjoint (S p) (S q)) (fun _ => (1 : ℕ))
    simpa [G_bad, G_good] using this.symm
  -- Part 1: Bound conflicting blocks `G_bad.card ≤ 16 * P.card * W.card`
  have hbad_le : G_bad.card ≤ 16 * P.card * W.card := by
    set Conf := (U ×ˢ U).filter fun pq => ∃ a ∈ S pq.1, a ∈ S pq.2
    have hspec_bad : ∀ f ∈ G_bad, ∃ pq : α × α,
        pq.1 ∈ B f ∧ pq.2 ∈ B f ∧ pq.1 ≠ pq.2 ∧ ∃ a ∈ S pq.1, a ∈ S pq.2 := by
      intro f hf
      obtain ⟨p, hp, q, hq, hpq, hnd⟩ := (Finset.mem_filter.mp hf).2
      obtain ⟨a, hap, haq⟩ := Finset.not_disjoint_iff.mp hnd
      exact ⟨(p, q), hp, hq, hpq, a, hap, haq⟩
    have hbad_le_conf : G_bad.card ≤ Conf.card := by
      by_cases hne : G_bad.Nonempty
      · obtain ⟨f0, hf0⟩ := hne
        let d0 : α × α := (hspec_bad f0 hf0).choose
        let φ : β → α × α := fun f => if hf : f ∈ G_bad then (hspec_bad f hf).choose else d0
        refine Finset.card_le_card_of_injOn φ ?_ ?_
        · intro f hf
          have hfG : f ∈ G := (Finset.mem_filter.mp hf).1
          have hch := (hspec_bad f hf).choose_spec
          have hφ : φ f = (hspec_bad f hf).choose := dif_pos hf
          rw [hφ]
          refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, hch.2.2.2⟩
          · exact Finset.mem_biUnion.mpr ⟨f, hfG, hch.1⟩
          · exact Finset.mem_biUnion.mpr ⟨f, hfG, hch.2.1⟩
        · intro f hf g hg hfg
          have hfG : f ∈ G := (Finset.mem_filter.mp hf).1
          have hgG : g ∈ G := (Finset.mem_filter.mp hg).1
          have hcf := (hspec_bad f (Finset.mem_coe.mp hf)).choose_spec
          have hcg := (hspec_bad g (Finset.mem_coe.mp hg)).choose_spec
          dsimp only [φ] at hfg
          rw [dif_pos (Finset.mem_coe.mp hf), dif_pos (Finset.mem_coe.mp hg)] at hfg
          by_contra hne_fg
          have h1 : (hspec_bad f hf).choose.1 ∈ B g := hfg ▸ hcg.1
          have h2 : (hspec_bad f hf).choose.2 ∈ B g := hfg ▸ hcg.2.1
          exact hcf.2.2.1 (hlin f hfG g hgG hne_fg _ hcf.1 _ hcf.2.1 h1 h2)
      · have h0 : G_bad.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)
        omega
    have hconf_le : Conf.card ≤ 16 * P.card * W.card := by
      have hsum_conf : Conf.card = ∑ p ∈ U, (U.filter fun q => ∃ a ∈ S p, a ∈ S q).card := by
        rw [Finset.card_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun p _ => (Finset.card_filter _ _).symm
      rw [hsum_conf]
      have hterm : ∀ p ∈ U, (U.filter fun q => ∃ a ∈ S p, a ∈ S q).card ≤ 16 * W.card := by
        intro p hp
        have hsub : (U.filter fun q => ∃ a ∈ S p, a ∈ S q) ⊆
            (S p).biUnion fun a => U.filter fun q => a ∈ S q := by
          intro q hq
          obtain ⟨hqU, a, hap, haq⟩ := Finset.mem_filter.mp hq
          exact Finset.mem_biUnion.mpr ⟨a, hap, Finset.mem_filter.mpr ⟨hqU, haq⟩⟩
        obtain ⟨_, hSpW, hSp4⟩ := hS p hp
        calc (U.filter fun q => ∃ a ∈ S p, a ∈ S q).card
            ≤ ((S p).biUnion fun a => U.filter fun q => a ∈ S q).card := Finset.card_le_card hsub
          _ ≤ ∑ a ∈ S p, (U.filter fun q => a ∈ S q).card := Finset.card_biUnion_le
          _ ≤ ∑ _a ∈ S p, (4 * W.card) :=
              Finset.sum_le_sum fun a ha => hdeg a (hSpW ha)
          _ = (S p).card * (4 * W.card) := by simp
          _ ≤ 4 * (4 * W.card) := Nat.mul_le_mul_right _ hSp4
          _ = 16 * W.card := by ring
      calc ∑ p ∈ U, (U.filter fun q => ∃ a ∈ S p, a ∈ S q).card
          ≤ ∑ _p ∈ U, (16 * W.card) := Finset.sum_le_sum hterm
        _ = U.card * (16 * W.card) := by simp
        _ ≤ P.card * (16 * W.card) := Nat.mul_le_mul_right _ (Finset.card_le_card hUP)
        _ = 16 * P.card * W.card := by ring
    exact hbad_le_conf.trans hconf_le
  -- Part 2: Uniform 4-coloring on `W` separates `G_good`
  have hgood_exists : ∃ (c d : α → Fin 4) (F : Finset β), F ⊆ G_good ∧
      G_good.card ≤ 4 ^ 16 * F.card ∧
      ∀ f ∈ F, ∀ i : Fin 4, ∃ p ∈ B f, d p = i ∧
        (i.val < 2 → p ∈ M) ∧ ∀ a ∈ S p, c a = i := by
    by_cases hne_good : G_good.Nonempty
    · obtain ⟨f0, hf0⟩ := hne_good
      have hord_all : ∀ f ∈ G_good, ∃ e : Fin 4 → α,
          Function.Injective e ∧ (∀ i : Fin 4, e i ∈ B f) ∧ (∀ i : Fin 4, i.val < 2 → e i ∈ M) :=
        fun f hf => exists_ordered_four (hB f (Finset.mem_filter.mp hf).1).2.1
          (hB f (Finset.mem_filter.mp hf).1).2.2
      let e0 : Fin 4 → α := (hord_all f0 hf0).choose
      let e : β → Fin 4 → α := fun f => if hf : f ∈ G_good then (hord_all f hf).choose else e0
      let c_of : (↥W → Fin 4) → α → Fin 4 := fun ω a => if ha : a ∈ W then ω ⟨a, ha⟩ else 0
      let F_of : (↥W → Fin 4) → Finset β := fun ω =>
        G_good.filter fun f => ∀ i : Fin 4, ∀ a ∈ S (e f i), c_of ω a = i
      have hper_f : ∀ f ∈ G_good,
          Fintype.card (↥W → Fin 4) ≤ 4 ^ 16 * (Finset.univ.filter fun ω => f ∈ F_of ω).card := by
        intro f hf
        have hfG : f ∈ G := (Finset.mem_filter.mp hf).1
        have hdisj : ∀ p ∈ B f, ∀ q ∈ B f, p ≠ q → Disjoint (S p) (S q) := by
          have hnot := (Finset.mem_filter.mp hf).2
          intro p hp q hq hpq
          by_contra hnd
          exact hnot ⟨p, hp, q, hq, hpq, hnd⟩
        have he_spec := (hord_all f hf).choose_spec
        have he_eq : e f = (hord_all f hf).choose := dif_pos hf
        have he_inj : Function.Injective (e f) := he_eq ▸ he_spec.1
        have he_mem : ∀ i : Fin 4, e f i ∈ B f := he_eq ▸ he_spec.2.1
        set T := (Finset.univ : Finset (Fin 4)).biUnion fun i => S (e f i)
        have hTW : T ⊆ W := by
          refine Finset.biUnion_subset.mpr fun i _ => ?_
          exact (hS (e f i) (Finset.mem_biUnion.mpr ⟨f, hfG, he_mem i⟩)).2.1
        have hT16 : T.card ≤ 16 := by
          calc T.card ≤ ∑ i : Fin 4, (S (e f i)).card := Finset.card_biUnion_le
            _ ≤ ∑ _i : Fin 4, 4 := Finset.sum_le_sum fun i _ =>
                (hS (e f i) (Finset.mem_biUnion.mpr ⟨f, hfG, he_mem i⟩)).2.2
            _ = 16 := by decide
        let target : α → Fin 4 := fun a =>
          if h : ∃ i : Fin 4, a ∈ S (e f i) then h.choose else 0
        have htarget_eq : ∀ i : Fin 4, ∀ a ∈ S (e f i), target a = i := by
          intro i a ha
          have hex : ∃ j : Fin 4, a ∈ S (e f j) := ⟨i, ha⟩
          dsimp only [target]
          rw [dif_pos hex]
          have hch : a ∈ S (e f hex.choose) := hex.choose_spec
          by_contra hne_ij
          have hne_pt : e f hex.choose ≠ e f i := fun h => hne_ij (he_inj h)
          exact Finset.disjoint_left.mp (hdisj _ (he_mem hex.choose) _ (he_mem i) hne_pt) hch ha
        have hfilt_eq : (Finset.univ.filter fun ω : ↥W → Fin 4 => f ∈ F_of ω) =
            Finset.univ.filter fun ω : ↥W → Fin 4 => ∀ a : ↥W, a.1 ∈ T → ω a = target a.1 := by
          ext ω
          simp only [F_of, Finset.mem_filter, Finset.mem_univ, true_and, hf]
          constructor
          · intro h a haT
            obtain ⟨i, _, hai⟩ := Finset.mem_biUnion.mp haT
            rw [htarget_eq i a.1 hai]
            have := h i a.1 hai
            simpa [c_of, a.2] using this
          · intro h i a hai
            have haW : a ∈ W := (hS (e f i) (Finset.mem_biUnion.mpr ⟨f, hfG, he_mem i⟩)).2.1 hai
            have haT : a ∈ T := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hai⟩
            have h1 := h ⟨a, haW⟩ haT
            rw [htarget_eq i a hai] at h1
            simpa [c_of, haW] using h1
        rw [hfilt_eq]
        have hagree := card_colorings_agree W T hTW target
        have hpow_le : 4 ^ T.card ≤ 4 ^ 16 := Nat.pow_le_pow_right (by norm_num) hT16
        calc Fintype.card (↥W → Fin 4)
            = 4 ^ T.card * (Finset.univ.filter fun ω : ↥W → Fin 4 =>
                ∀ a : ↥W, a.1 ∈ T → ω a = target a.1).card := hagree.symm
          _ ≤ 4 ^ 16 * (Finset.univ.filter fun ω : ↥W → Fin 4 =>
                ∀ a : ↥W, a.1 ∈ T → ω a = target a.1).card := Nat.mul_le_mul_right _ hpow_le
      have hdouble : G_good.card * Fintype.card (↥W → Fin 4) ≤
          4 ^ 16 * ∑ ω : ↥W → Fin 4, (F_of ω).card := by
        have hswap : ∑ f ∈ G_good, (Finset.univ.filter fun ω : ↥W → Fin 4 => f ∈ F_of ω).card =
            ∑ ω : ↥W → Fin 4, (F_of ω).card := by
          calc ∑ f ∈ G_good, (Finset.univ.filter fun ω : ↥W → Fin 4 => f ∈ F_of ω).card
              = ∑ f ∈ G_good, ∑ ω : ↥W → Fin 4, if f ∈ F_of ω then 1 else 0 :=
                Finset.sum_congr rfl fun _ _ => Finset.card_filter _ _
            _ = ∑ ω : ↥W → Fin 4, ∑ f ∈ G_good, if f ∈ F_of ω then 1 else 0 := Finset.sum_comm
            _ = ∑ ω : ↥W → Fin 4, (F_of ω).card := by
                refine Finset.sum_congr rfl fun ω _ => ?_
                have hsub : F_of ω ⊆ G_good := Finset.filter_subset _ _
                rw [← Finset.card_filter]
                congr 1
                ext f
                simp only [Finset.mem_filter]
                exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩
        calc G_good.card * Fintype.card (↥W → Fin 4)
            = ∑ _f ∈ G_good, Fintype.card (↥W → Fin 4) := by simp
          _ ≤ ∑ f ∈ G_good, 4 ^ 16 * (Finset.univ.filter fun ω : ↥W → Fin 4 => f ∈ F_of ω).card :=
              Finset.sum_le_sum hper_f
          _ = 4 ^ 16 * ∑ f ∈ G_good, (Finset.univ.filter fun ω : ↥W → Fin 4 => f ∈ F_of ω).card :=
              (Finset.mul_sum _ _ _).symm
          _ = 4 ^ 16 * ∑ ω : ↥W → Fin 4, (F_of ω).card := by rw [hswap]
      have hΩ_ne : (Finset.univ : Finset (↥W → Fin 4)).Nonempty := ⟨fun _ => 0, Finset.mem_univ _⟩
      obtain ⟨ω0, _, hω0_max⟩ :=
        Finset.exists_max_image (Finset.univ : Finset (↥W → Fin 4)) (fun ω => (F_of ω).card) hΩ_ne
      have hsum_le : ∑ ω : ↥W → Fin 4, (F_of ω).card ≤
          Fintype.card (↥W → Fin 4) * (F_of ω0).card := by
        calc ∑ ω : ↥W → Fin 4, (F_of ω).card
            ≤ ∑ _ω : ↥W → Fin 4, (F_of ω0).card :=
              Finset.sum_le_sum fun ω _ => hω0_max ω (Finset.mem_univ ω)
          _ = Fintype.card (↥W → Fin 4) * (F_of ω0).card := by simp
      have hcard_pos : 0 < Fintype.card (↥W → Fin 4) := by
        rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]; positivity
      have hbound : G_good.card ≤ 4 ^ 16 * (F_of ω0).card := by
        have h1 : G_good.card * Fintype.card (↥W → Fin 4) ≤
            (4 ^ 16 * (F_of ω0).card) * Fintype.card (↥W → Fin 4) := by
          calc G_good.card * Fintype.card (↥W → Fin 4)
              ≤ 4 ^ 16 * ∑ ω : ↥W → Fin 4, (F_of ω).card := hdouble
            _ ≤ 4 ^ 16 * (Fintype.card (↥W → Fin 4) * (F_of ω0).card) :=
                Nat.mul_le_mul_left _ hsum_le
            _ = (4 ^ 16 * (F_of ω0).card) * Fintype.card (↥W → Fin 4) := by ring
        exact Nat.le_of_mul_le_mul_right h1 hcard_pos
      let c := c_of ω0
      let d : α → Fin 4 := fun p => if hp : (S p).Nonempty then c hp.choose else 0
      refine ⟨c, d, F_of ω0, Finset.filter_subset _ _, hbound, ?_⟩
      intro f hf i
      have hf_good : f ∈ G_good := (Finset.mem_filter.mp hf).1
      have hfG : f ∈ G := (Finset.mem_filter.mp hf_good).1
      have hcol := (Finset.mem_filter.mp hf).2
      have he_spec := (hord_all f hf_good).choose_spec
      have he_eq : e f = (hord_all f hf_good).choose := dif_pos hf_good
      have hpB : e f i ∈ B f := (he_eq ▸ he_spec.2.1) i
      have hpM : i.val < 2 → e f i ∈ M := (he_eq ▸ he_spec.2.2) i
      have hpU : e f i ∈ U := Finset.mem_biUnion.mpr ⟨f, hfG, hpB⟩
      have hpS_ne : (S (e f i)).Nonempty := (hS (e f i) hpU).1
      have hdp : d (e f i) = i := by
        dsimp only [d]
        rw [dif_pos hpS_ne]
        exact hcol i hpS_ne.choose hpS_ne.choose_spec
      exact ⟨e f i, hpB, hdp, hpM, hcol i⟩
    · have h0 : G_good.card = 0 :=
        Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne_good)
      exact ⟨fun _ => 0, fun _ => 0, ∅, Finset.empty_subset _, by omega, fun f hf => by simp at hf⟩
  obtain ⟨c, d, F, hFG_good, hgood_le, hF_spec⟩ := hgood_exists
  exact ⟨c, d, F, hFG_good.trans (Finset.filter_subset _ _), by omega, hF_spec⟩
