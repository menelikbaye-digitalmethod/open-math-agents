import FormalConjectures.Wikipedia.LinearArboricityConjecture
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Operations

open Finset SimpleGraph LinearArboricityConjecture
open scoped Classical

theorem OMA.solution : type_of% @LinearArboricityConjecture.linear_arboricity_conjecture.variants.cubic := by
  intro V _ _ G instAdj hreg0
  let deg (H : SimpleGraph V) (v : V) : ℕ := (H.neighborSet v).ncard
  have hreg (v : V) : deg G v = 3 := by
    rw [← hreg0 v, ← G.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset, G.coe_neighborFinset]
  clear instAdj hreg0
  have hcn (H : SimpleGraph V) (v : V) [Fintype (H.neighborSet v)] : (H.neighborFinset v).card = deg H v := by
    rw [← Set.ncard_coe_finset, H.coe_neighborFinset]
  have hsub {A B : SimpleGraph V} (h : A ≤ B) (v : V) : A.neighborFinset v ⊆ B.neighborFinset v :=
    fun _ hw => (B.mem_neighborFinset _ _).mpr (h ((A.mem_neighborFinset _ _).mp hw))
  have hdle {A B : SimpleGraph V} (h : A ≤ B) (v : V) : deg A v ≤ deg B v := by
    simpa only [hcn] using card_le_card (hsub h v)
  have hdsup (A B : SimpleGraph V) (v : V) : deg (A ⊔ B) v ≤ deg A v + deg B v := by
    rw [← hcn, neighborFinset_sup]; simpa only [hcn] using card_union_le (A.neighborFinset v) (B.neighborFinset v)
  have hdsdiff (A B : SimpleGraph V) (h : B ≤ A) (v : V) : deg (A \ B) v = deg A v - deg B v := by
    rw [← hcn, neighborFinset_sdiff, card_sdiff_of_subset (hsub h v)]; simp only [hcn]
  have hdp (H : SimpleGraph V) {v w : V} (h : H.Adj v w) : 0 < deg H v :=
    hcn H v ▸ card_pos.mpr ⟨w, (H.mem_neighborFinset _ _).mpr h⟩
  have hae (H : SimpleGraph V) (a b v : V) : deg (H ⊔ edge a b) v ≤ deg H v + 1 := by
    refine (hdsup H (edge a b) v).trans (Nat.add_le_add_left ?_ _)
    rw [← hcn, card_le_one]
    intro x hx y hy
    have hx' := (mem_neighborFinset _ v x).mp hx; have hy' := (mem_neighborFinset _ v y).mp hy
    rw [edge_adj] at hx' hy'
    rcases hx'.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hy'.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all
  have haeu (H : SimpleGraph V) (a b v : V) (ha : v ≠ a) (hb : v ≠ b) : deg (H ⊔ edge a b) v = deg H v := by
    have he : (edge a b).neighborFinset v = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx => by
      have h := (mem_neighborFinset _ v x).mp hx; rw [edge_adj] at h
      exact h.1.elim (fun h => ha h.1) (fun h => hb h.1)
    rw [← hcn, neighborFinset_sup, he, union_empty, hcn]
  have hd2 (H : SimpleGraph V) {v x y : V} (hx : H.Adj v x) (hy : H.Adj v y) (hne : x ≠ y) : 2 ≤ deg H v := by
    have hc := card_le_card (show ({x, y} : Finset V) ⊆ H.neighborFinset v by
      simp only [insert_subset_iff, singleton_subset_iff, mem_neighborFinset, hx, hy, and_self])
    rw [card_insert_of_notMem (by simpa using hne), card_singleton, hcn] at hc; exact hc
  have hneq (H : SimpleGraph V) {v x y : V} (h : deg H v ≤ 1) (hx : H.Adj v x) (hy : H.Adj v y) : x = y :=
    not_not.mp fun hne => by have := hd2 H hx hy hne; omega
  have hcyc (H : SimpleGraph V) {v : V} {p : H.Walk v v} (hc : p.IsCycle) : 2 ≤ deg H v :=
    hd2 H (p.adj_snd hc.not_nil) (p.adj_penultimate hc.not_nil).symm hc.snd_ne_penultimate
  have hmax (P : SimpleGraph V → Prop) (hP : ∃ B ≤ G, P B) :
      ∃ B ≤ G, P B ∧ ∀ C ≤ G, P C → C.edgeSet.ncard ≤ B.edgeSet.ncard := by
    let S : Set ℕ := {m | ∃ B ≤ G, P B ∧ B.edgeSet.ncard = m}
    have hb : BddAbove S := ⟨G.edgeSet.ncard, by rintro _ ⟨_, hB, _, rfl⟩; exact Set.ncard_le_ncard (edgeSet_mono hB)⟩
    obtain ⟨B, hB, hBP, hBc⟩ := Nat.sSup_mem (by obtain ⟨B, hB, hP⟩ := hP; exact ⟨_, B, hB, hP, rfl⟩) hb
    exact ⟨B, hB, hBP, fun C hC hCP => hBc ▸ le_csSup hb ⟨C, hC, hCP, rfl⟩⟩
  have hinit : ∃ B ≤ G, B.IsAcyclic ∧ (∀ v, deg B v ≤ 2) ∧ (∀ v, deg (G \ B) v ≤ 2) := by
    obtain ⟨M, hMG, hM, hMm⟩ := hmax (fun M => ∀ v, deg M v ≤ 1) ⟨⊥, bot_le, fun _ => by simp [deg]⟩
    let U : Set V := {v | deg M v = 0}
    have hind {a b : V} (ha : a ∈ U) (hb : b ∈ U) : ¬G.Adj a b := fun hab => by
      let M' := M ⊔ edge a b
      have hd (v : V) : deg M' v ≤ 1 := by
        by_cases h1 : v = a; · subst v; exact (hae M a b a).trans (by change deg M a + 1 ≤ 1; rw [show deg M a = 0 from ha])
        by_cases h2 : v = b; · subst v; exact (hae M a b b).trans (by change deg M b + 1 ≤ 1; rw [show deg M b = 0 from hb])
        exact (haeu M a b v h1 h2).le.trans (hM v)
      exact (hMm M' (sup_le hMG ((edge_le_iff (G := G)).mpr (Or.inr hab))) hd).not_gt <|
        Set.ncard_lt_ncard (edgeSet_strict_mono (lt_sup_edge M (s := a) (t := b) hab.ne fun h => (hdp M h).ne' ha))
    let t (u : U) := G.neighborFinset (u : V)
    have hHall (S : Finset U) : S.card ≤ (S.biUnion t).card := by
      let W := S.biUnion t
      have hsum : ∑ u ∈ S, (t u).card = ∑ w ∈ W, (S.filter fun u => w ∈ t u).card := by
        calc _ = ∑ u ∈ S, ∑ w ∈ W, if w ∈ t u then 1 else 0 := sum_congr rfl fun u hu => by
              rw [← card_filter, show W.filter (· ∈ t u) = t u by ext w; exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_biUnion.mpr ⟨u, hu, h⟩, h⟩⟩]
          _ = _ := by rw [sum_comm]; simp only [card_filter]
      have hdeg (w : V) : (S.filter fun u => w ∈ t u).card ≤ 3 := by
        have h := card_le_card (show (S.filter fun u => w ∈ t u).image Subtype.val ⊆ G.neighborFinset w from
          fun _ hy => by obtain ⟨u, hu, rfl⟩ := mem_image.mp hy; exact (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp (mem_filter.mp hu).2).symm)
        rwa [card_image_of_injective _ Subtype.val_injective, hcn, hreg] at h
      have hup : ∑ w ∈ W, (S.filter fun u => w ∈ t u).card ≤ W.card * 3 := by
        simpa [sum_const] using sum_le_sum fun w (_ : w ∈ W) => hdeg w
      have h3 (u : U) : (t u).card = 3 := by simp only [t, hcn, hreg]
      simp only [h3, sum_const, Nat.nsmul_eq_mul] at hsum; change S.card ≤ W.card; omega
    obtain ⟨f, hf, htf⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp hHall
    have hfa (u : U) : G.Adj u.1 (f u) := (G.mem_neighborFinset _ _).mp (htf u)
    have hout (u : U) : f u ∉ U := fun h => hind u.2 h (hfa u)
    let F := fromRel fun x y : V => ∃ hx : x ∈ U, f ⟨x, hx⟩ = y
    have hFG : F ≤ G := fun x y h => by
      rw [fromRel_adj] at h
      rcases h.2 with ⟨hx, e⟩ | ⟨hy, e⟩
      · exact e ▸ hfa ⟨x, hx⟩
      · exact (e ▸ hfa ⟨y, hy⟩).symm
    have hFD (x : V) : deg F x ≤ 1 := by
      rw [← hcn, card_le_one]; intro y hy z hz
      have hy' := (F.mem_neighborFinset x y).mp hy; have hz' := (F.mem_neighborFinset x z).mp hz
      rw [fromRel_adj] at hy' hz'
      rcases hy'.2 with ⟨hx, hxy⟩ | ⟨hy, hyx⟩ <;> rcases hz'.2 with ⟨hx', hxz⟩ | ⟨hz, hzx⟩
      · exact hxy.symm.trans hxz
      · exact (hout ⟨z, hz⟩ (hzx.symm ▸ hx)).elim
      · exact (hout ⟨y, hy⟩ (hyx.symm ▸ hx')).elim
      · exact congrArg Subtype.val (hf (hyx.trans hzx.symm))
    let B := M ⊔ F
    have hBG : B ≤ G := sup_le hMG hFG
    have hB2 (x : V) : deg B x ≤ 2 := by have := hdsup M F x; have := hM x; have := hFD x; change deg B x ≤ _ at *; omega
    have hB1 (x : V) : 1 ≤ deg B x := by
      by_cases hx : x ∈ U
      · exact (hdp F ((fromRel_adj _ _ _).mpr ⟨(hfa ⟨x, hx⟩).ne, Or.inl ⟨hx, rfl⟩⟩)).trans_le (hdle le_sup_right x)
      · exact (Nat.pos_of_ne_zero hx).trans_le (hdle le_sup_left x)
    have hacyc : B.IsAcyclic := fun v p hp => by
      have hu (x : V) (hx : x ∈ p.support) : x ∉ U := fun hxu => by
        have := hcyc B ((Walk.isCycle_rotate hx).mpr hp); have := hdsup M F x; have := hFD x
        have : deg M x = 0 := hxu; change deg B x ≤ _ at *; omega
      have hMa {a b : V} (ha : a ∉ U) (hb : b ∉ U) (hab : B.Adj a b) : M.Adj a b :=
        hab.elim id fun hF => by
          rw [fromRel_adj] at hF
          rcases hF.2 with h | h
          · exact (ha h.1).elim
          · exact (hb h.1).elim
      exact hp.snd_ne_penultimate <| hneq M (hM v)
        (hMa (hu v p.start_mem_support) (hu _ (p.getVert_mem_support 1)) (p.adj_snd hp.not_nil))
        (hMa (hu v p.start_mem_support) (hu _ (p.getVert_mem_support (p.length - 1))) (p.adj_penultimate hp.not_nil).symm)
    exact ⟨B, hBG, hacyc, hB2, fun x => by rw [hdsdiff G B hBG, hreg]; have := hB1 x; omega⟩
  obtain ⟨B, hBG, ⟨hBacyc, hB2, hR2⟩, hBm⟩ := hmax (fun H => H.IsAcyclic ∧ (∀ v, deg H v ≤ 2) ∧ ∀ v, deg (G \ H) v ≤ 2) hinit
  have hRacyc : (G \ B).IsAcyclic := by
    let R := G \ B
    by_contra hn
    obtain ⟨u, p, hp⟩ : ∃ (u : V) (p : R.Walk u u), p.IsCycle := by simpa only [IsAcyclic, not_forall, not_not] using hn
    have hcv (x : V) (hx : x ∈ p.support) : deg B x ≤ 1 := by
      have := hcyc R ((Walk.isCycle_rotate hx).mpr hp); change 2 ≤ deg (G \ B) x at this
      rw [hdsdiff G B hBG, hreg] at this; omega
    have hu := hcv u p.start_mem_support
    have hv := hcv _ (p.getVert_mem_support 1)
    have hw := hcv _ (p.getVert_mem_support (p.length - 1))
    have huv : R.Adj u p.snd := p.adj_snd hp.not_nil
    have huw : R.Adj u p.penultimate := (p.adj_penultimate hp.not_nil).symm
    have huniq {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (ha : deg B a ≤ 1) (hb : deg B b ≤ 1) (hc : deg B c ≤ 1)
        (hr1 : B.Reachable a b) (hr2 : B.Reachable a c) : b = c := by
      obtain ⟨q, hq⟩ := hr1.exists_isPath
      have hcl {x y : V} (hx : x ∈ q.support) (hxy : B.Adj x y) : y ∈ q.support := by
        obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hx
        have hqn : ¬q.Nil := Walk.not_nil_of_ne hab
        rcases i with _ | i
        · simp only [Walk.getVert_zero] at hxy; rw [hneq B ha hxy (q.adj_snd hqn)]; exact q.getVert_mem_support 1
        by_cases hend : i + 1 = q.length
        · rw [show q.getVert (i + 1) = b by rw [hend, Walk.getVert_length]] at hxy
          rw [hneq B hb hxy (q.adj_penultimate hqn).symm]; exact q.getVert_mem_support (q.length - 1)
        have hi1 : i < q.length := by omega
        have hi2 : i + 1 < q.length := by omega
        have hne : q.getVert i ≠ q.getVert (i + 1 + 1) := fun he => by
          have := hq.getVert_injOn (show i ∈ {j | j ≤ q.length} from hi1.le)
            (show i + 1 + 1 ∈ {j | j ≤ q.length} from Nat.succ_le_of_lt hi2) he; omega
        have h2 : y = q.getVert i ∨ y = q.getVert (i + 1 + 1) := by
          by_contra! hn
          have hs := card_le_card (show ({y, q.getVert i, q.getVert (i + 1 + 1)} : Finset V) ⊆ B.neighborFinset (q.getVert (i + 1)) by
            simp only [insert_subset_iff, singleton_subset_iff, mem_neighborFinset, hxy, (q.adj_getVert_succ hi1).symm, q.adj_getVert_succ hi2, and_self])
          rw [card_insert_of_notMem (by simp [hn.1, hn.2]), card_insert_of_notMem (by simpa using hne),
            card_singleton, hcn] at hs
          have := hB2 (q.getVert (i + 1)); omega
        rcases h2 with rfl | rfl
        · exact q.getVert_mem_support i
        · exact q.getVert_mem_support (i + 1 + 1)
      obtain ⟨w⟩ := hr2
      have hmem {x y : V} (w : B.Walk x y) (hx : x ∈ q.support) : y ∈ q.support := by
        induction w with | nil => exact hx | cons h _ ih => exact ih (hcl hx h)
      obtain ⟨i, hci, hi⟩ := Walk.mem_support_iff_exists_getVert.mp (hmem w q.start_mem_support)
      by_cases hi0 : i = 0; · exact (hac (by simpa only [hi0, Walk.getVert_zero] using hci)).elim
      by_cases hie : i = q.length; · simpa only [hie, Walk.getVert_length] using hci
      have hi1 : i - 1 < q.length := by omega
      have hi2 : i < q.length := lt_of_le_of_ne hi hie
      have hp1 := (q.adj_getVert_succ hi1).symm; rw [show i - 1 + 1 = i by omega, hci] at hp1
      have hp2 := q.adj_getVert_succ hi2; rw [hci] at hp2
      have hne : q.getVert (i - 1) ≠ q.getVert (i + 1) := fun he => by
        have := hq.getVert_injOn (show i - 1 ∈ {j | j ≤ q.length} from hi1.le)
          (show i + 1 ∈ {j | j ≤ q.length} from Nat.succ_le_of_lt hi2) he; omega
      have := hd2 B hp1 hp2 hne; omega
    obtain ⟨v, huv, hv, hr⟩ : ∃ v, R.Adj u v ∧ deg B v ≤ 1 ∧ ¬B.Reachable u v := by
      by_cases hr : B.Reachable u p.snd
      · exact ⟨p.penultimate, huw, hw, fun hr' => hp.snd_ne_penultimate (huniq huv.ne huw.ne hu hv hw hr hr')⟩
      · exact ⟨p.snd, huv, hv, hr⟩
    let B' := B ⊔ edge u v
    have hB'2 (x : V) : deg B' x ≤ 2 := by
      by_cases h1 : x = u; · subst x; exact (hae B u v u).trans (by omega)
      by_cases h2 : x = v; · subst x; exact (hae B u v v).trans (by omega)
      exact (haeu B u v x h1 h2).le.trans (hB2 x)
    exact (hBm B' (sup_le hBG ((edge_le_iff (G := G)).mpr (Or.inr huv.1)))
      ⟨hBacyc.sup_edge_of_not_reachable hr, hB'2, fun x => (hdle (show G \ B' ≤ G \ B from fun _ _ e => ⟨e.1, fun hb => e.2 (Or.inl hb)⟩) x).trans (hR2 x)⟩).not_gt <|
      Set.ncard_lt_ncard (edgeSet_strict_mono (lt_sup_edge B (s := u) (t := v) huv.1.ne huv.2))
  have h2 : HasLinearForestDecomposition G 2 := by
    let D (i : Fin 2) : SimpleGraph V := if i = 0 then B else G \ B
    have hsub (i : Fin 2) : D i ≤ G := by
      dsimp only [D]; split_ifs
      · exact hBG
      · exact fun _ _ e => e.1
    refine ⟨D, fun i => ⟨by dsimp only [D]; split_ifs; exact ⟨hBacyc, hB2⟩; exact ⟨hRacyc, hR2⟩, hsub i⟩, fun u v => ⟨fun hu => ?_, fun ⟨i, hi, _⟩ => hsub i hi⟩⟩
    by_cases h : B.Adj u v
    · exact ⟨0, by simpa only [D, if_pos rfl] using h, fun j hj => not_not.mp fun hn => (by simpa only [D, if_neg hn] using hj : (G \ B).Adj u v).2 h⟩
    · have hR : (G \ B).Adj u v := ⟨hu, h⟩
      refine ⟨1, by simpa only [D, if_neg (by decide : (1 : Fin 2) ≠ 0)] using hR, fun j hj => ?_⟩
      rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) j with rfl | rfl
      · exact (h (by simpa only [D, if_pos rfl] using hj)).elim
      · rfl
  refine le_antisymm (Nat.sInf_le h2) ?_
  have hmem : HasLinearForestDecomposition G (linearArboricity G) :=
    Nat.sInf_mem (s := {k : ℕ | HasLinearForestDecomposition G k}) ⟨2, h2⟩
  let v : V := Classical.choice ‹Nonempty V›
  by_contra hlt
  rcases (by omega : linearArboricity G = 0 ∨ linearArboricity G = 1) with he0 | he1
  · rw [he0] at hmem; obtain ⟨D, _, hD⟩ := hmem
    obtain ⟨w, hw⟩ := card_pos.mp (by rw [hcn, hreg]; decide : 0 < (G.neighborFinset v).card)
    obtain ⟨i, _⟩ := (hD v w).mp ((G.mem_neighborFinset _ _).mp hw); exact Fin.elim0 i
  · rw [he1] at hmem; obtain ⟨D, hDf, hD⟩ := hmem
    have he : G = D 0 := by
      ext x y; refine ⟨fun h => let ⟨i, hi, _⟩ := (hD x y).mp h; Subsingleton.elim i 0 ▸ hi, fun h => (hDf 0).2 h⟩
    have := (hDf 0).1.2 v; rw [← he] at this; change deg G v ≤ 2 at this; rw [hreg] at this; omega
