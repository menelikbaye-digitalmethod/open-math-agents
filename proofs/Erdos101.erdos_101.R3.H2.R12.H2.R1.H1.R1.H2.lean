import OMAReductions.R_Erdos101_erdos_101_R3_H2_R12_H2_R1_H1_R1

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Positivity

namespace Erdos101EightCenters

open scoped BigOperators Classical

/-- Select one neighbor from each eligible row, then remove previously used
centers. A pair of points lies in at most one row. -/
theorem exists_many_available_centers {α β : Type} [DecidableEq α]
    (P Q old : Finset α) (A : Finset β) (v : β → Finset α) (p : α) (skip : β) (d : ℕ)
    (hrows : ∀ e ∈ A, v e ⊆ Q ∧ (v e).card = 4)
    (hlinear : ∀ e ∈ A, ∀ f ∈ A, e ≠ f → (v e ∩ v f).card ≤ 1)
    (hold : old.card ≤ 8) (hN : 144 * d ≤ P.card)
    (hdegree : P.card ≤ 8 * d * (A.filter (fun e => p ∈ v e)).card) :
    ∃ W ⊆ Q, P.card ≤ 16 * d * W.card ∧
      ∀ c ∈ W, c ≠ p ∧ c ∉ old ∧ ∃ f ∈ A, f ≠ skip ∧ p ∈ v f ∧ c ∈ v f := by
  classical
  let D := A.filter (fun e => p ∈ v e)
  let R := D.erase skip
  have hRow (e : R) : (e : β) ∈ A ∧ (e : β) ≠ skip ∧ p ∈ v e := by
    obtain ⟨hskip, hD⟩ := Finset.mem_erase.mp e.property
    obtain ⟨heA, hp⟩ := Finset.mem_filter.mp hD
    exact ⟨heA, hskip, hp⟩
  have hOther (e : R) : ∃ c ∈ v (e : β), c ≠ p := by
    by_contra h
    have hOne : v (e : β) ⊆ {p} := by
      intro a ha
      apply Finset.mem_singleton.mpr
      by_contra hne
      exact h ⟨a, ha, hne⟩
    have hc := Finset.card_le_card hOne
    rw [(hrows _ (hRow e).1).2, Finset.card_singleton] at hc
    omega
  choose center hCenter hNe using hOther
  have center_injective : Function.Injective center := by
    intro e f heq
    apply Subtype.ext
    by_contra hne
    have hp : p ∈ v (e : β) ∩ v (f : β) := Finset.mem_inter.mpr ⟨(hRow e).2.2, (hRow f).2.2⟩
    have hc : center e ∈ v (e : β) ∩ v (f : β) := Finset.mem_inter.mpr
      ⟨hCenter e, heq.symm ▸ hCenter f⟩
    have htwo : 2 ≤ (v (e : β) ∩ v (f : β)).card := by
      rw [← Finset.card_pair (hNe e)]
      exact Finset.card_le_card (Finset.insert_subset hc (Finset.singleton_subset_iff.mpr hp))
    have hone := hlinear _ (hRow e).1 _ (hRow f).1 hne
    omega
  let X := R.attach.image center
  let W := X \ old
  have hX : X.card = R.card := by
    rw [Finset.card_image_of_injective _ center_injective, Finset.card_attach]
  have hDX : D.card ≤ X.card + 1 := by
    have hsub : D ⊆ insert skip R := by
      intro e he
      apply Finset.mem_insert.mpr
      by_cases h : e = skip
      · exact Or.inl h
      · exact Or.inr (Finset.mem_erase.mpr ⟨h, he⟩)
    rw [hX]
    exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  have hXW : X.card ≤ W.card + old.card := Finset.card_le_card_sdiff_add_card
  have hDW : D.card ≤ W.card + 9 := by omega
  have hLower : P.card ≤ 16 * d * W.card := by
    have h := hdegree.trans (Nat.mul_le_mul_left (8 * d) hDW)
    have aux : 8 * d * (W.card + 9) = 8 * d * W.card + 72 * d := by ring
    rw [aux] at h
    rw [show 16 * d * W.card = 2 * (8 * d * W.card) by ring]
    omega
  have hW (c : α) (hc : c ∈ W) : ∃ e : R, c = center e ∧ c ∉ old := by
    obtain ⟨hx, hn⟩ := Finset.mem_sdiff.mp hc
    obtain ⟨e, _, he⟩ := Finset.mem_image.mp hx
    exact ⟨e, he.symm, hn⟩
  refine ⟨W, ?_, hLower, ?_⟩
  · intro c hc
    obtain ⟨e, rfl, _⟩ := hW c hc
    exact (hrows _ (hRow e).1).1 (hCenter e)
  · intro c hc
    obtain ⟨e, rfl, hn⟩ := hW c hc
    exact ⟨hNe e, hn, e, (hRow e).1, (hRow e).2.1, (hRow e).2.2, hCenter e⟩

/-- A center that is allowed by at least a `1/k` fraction of the rows exists
by counting incidences in both orders. -/
theorem exists_common_allowed_center {α β : Type} [DecidableEq α]
    (P Q : Finset α) (hQP : Q ⊆ P) (F : Finset β) (hF : F.Nonempty)
    (allowed : β → Finset α) (k : ℕ) (hP : 0 < P.card)
    (hAQ : ∀ e ∈ F, allowed e ⊆ Q) (hsize : ∀ e ∈ F, P.card ≤ k * (allowed e).card) :
    ∃ c ∈ Q, F.card ≤ k * (F.filter (fun e => c ∈ allowed e)).card := by
  classical
  have hQ : Q.Nonempty := by
    obtain ⟨e, he⟩ := hF
    have hpos : 0 < (allowed e).card := by
      by_contra! hn
      have hh := hsize e he
      rw [Nat.eq_zero_of_le_zero hn, Nat.mul_zero] at hh
      omega
    exact (Finset.card_pos.mp hpos).mono (hAQ e he)
  let count (c : α) := (F.filter (fun e => c ∈ allowed e)).card
  obtain ⟨c, hc, hmax⟩ := Finset.exists_max_image Q count hQ
  have hcount : ∑ e ∈ F, (allowed e).card = ∑ c ∈ Q, count c := by
    calc
      ∑ e ∈ F, (allowed e).card = ∑ e ∈ F, (Q.filter (fun c => c ∈ allowed e)).card := by
        apply Finset.sum_congr rfl
        intro e he
        rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (hAQ e he)]
      _ = ∑ c ∈ Q, count c :=
        Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun e c => c ∈ allowed e)
  refine ⟨c, hc, Nat.le_of_mul_le_mul_left ?_ hP⟩
  calc
    P.card * F.card = ∑ _e ∈ F, P.card := by simp [Nat.mul_comm]
    _ ≤ ∑ e ∈ F, k * (allowed e).card := Finset.sum_le_sum hsize
    _ = k * ∑ e ∈ F, (allowed e).card := (Finset.mul_sum _ _ _).symm
    _ = k * ∑ c ∈ Q, count c := by rw [hcount]
    _ ≤ k * ∑ _b ∈ Q, count c := Nat.mul_le_mul_left _ (Finset.sum_le_sum hmax)
    _ = Q.card * (k * count c) := by simp [Nat.mul_left_comm]
    _ ≤ P.card * (k * count c) := Nat.mul_le_mul_right _ (Finset.card_le_card hQP)

end Erdos101EightCenters

open Erdos101EightCenters in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R12_H2_R1_H1_R1.H2 := by
  classical
  intro d k hd hk
  let scale := 16 * d
  refine ⟨k * scale ^ 8, by dsimp [scale]; positivity, 144 * d + 1, ?_⟩
  intro α β _ P Q A F v V hN hQP hFA hRows hLinear hDense hDegree hV _ hParts
  have hn : 0 < P.card := by omega
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hn
  have hF : F.Nonempty := by
    apply Finset.card_pos.mp
    by_contra! hzero
    rw [Nat.eq_zero_of_le_zero hzero, mul_zero] at hDense
    exact (pow_pos hn 2).not_ge hDense
  obtain ⟨e₀, he₀⟩ := hF
  let : Nonempty α := ⟨a⟩
  let : Nonempty β := ⟨e₀⟩
  choose! p hp using hParts
  let Slot := Fin 4 × Bool
  let partner (t : Slot) : Slot := (t.1, !t.2)
  let supports (e : β) (t : Slot) (c : α) (f : β) : Prop :=
    f ∈ A ∧ c ≠ p e t.1 ∧ c ∈ v f ∧ p e t.1 ∈ v f
  have hSlot : Fintype.card Slot = 8 := by decide
  have build (J : Finset Slot) :
      ∃ u : Slot → α, Set.InjOn u (J : Set Slot) ∧ (∀ t ∈ J, u t ∈ Q) ∧
        ∃ L ⊆ F, P.card ^ 2 ≤ (k * scale ^ J.card) * L.card ∧
          ∀ e ∈ L, ∃ m : Slot → β,
            (∀ t ∈ J, supports e t (u t) (m t)) ∧
            ∀ i : Fin 4, (i, false) ∈ J → (i, true) ∈ J → m (i, false) ≠ m (i, true) := by
    induction J using Finset.induction_on with
    | empty =>
      refine ⟨fun _ => a, by simp [Set.InjOn], by simp, F, Finset.Subset.refl _, ?_, ?_⟩
      · simpa using hDense
      · exact fun e _ => ⟨fun _ => e, by simp, by simp⟩
    | @insert t J htJ ih =>
      obtain ⟨u, huInj, huQ, L, hLF, hLDense, hSupport⟩ := ih
      choose! oldSupport hOldSupport using hSupport
      let old := J.image u
      have hOld : old.card ≤ 8 := Finset.card_image_le.trans ((Finset.card_le_univ J).trans_eq hSlot)
      have hL : L.Nonempty := by
        apply Finset.card_pos.mp
        by_contra! hzero
        rw [Nat.eq_zero_of_le_zero hzero, mul_zero] at hLDense
        exact (pow_pos hn 2).not_ge hLDense
      have hAvail : ∀ e ∈ L, ∃ W ⊆ Q, P.card ≤ scale * W.card ∧
          ∀ c ∈ W, c ≠ p e t.1 ∧ c ∉ old ∧
            ∃ f ∈ A, f ≠ oldSupport e (partner t) ∧ p e t.1 ∈ v f ∧ c ∈ v f := by
        intro e he
        exact exists_many_available_centers P Q old A v (p e t.1) (oldSupport e (partner t)) d
          hRows hLinear hOld (by omega) (hDegree e (hLF he) _ (hp e (hLF he) t.1).2)
      choose! allowed hAllowed using hAvail
      obtain ⟨c, hcQ, hcCard⟩ := exists_common_allowed_center P Q hQP L hL allowed scale hn
        (fun e he => (hAllowed e he).1) (fun e he => (hAllowed e he).2.1)
      let L' := L.filter (fun e => c ∈ allowed e)
      have hL' : L'.Nonempty := by
        apply Finset.card_pos.mp
        by_contra! hzero
        change L.card ≤ scale * L'.card at hcCard
        rw [Nat.eq_zero_of_le_zero hzero, mul_zero] at hcCard
        exact (Finset.card_pos.mpr hL).not_ge hcCard
      obtain ⟨r, hr⟩ := hL'
      obtain ⟨hrL, hrc⟩ := Finset.mem_filter.mp hr
      have hcOld : c ∉ old := ((hAllowed r hrL).2.2 c hrc).2.1
      let u' := Function.update u t c
      have hDifferent {a : Slot} (ha : a ∈ J) : a ≠ t := fun h => htJ (h ▸ ha)
      have hu'Inj : Set.InjOn u' ((insert t J : Finset Slot) : Set Slot) := by
        intro x hx y hy hEq
        rcases Finset.mem_insert.mp hx with hxt | hxJ
        · rcases Finset.mem_insert.mp hy with hyt | hyJ
          · exact hxt.trans hyt.symm
          · subst x
            have hcy : c = u y := by simpa [u', hDifferent hyJ] using hEq
            exact (hcOld (Finset.mem_image.mpr ⟨y, hyJ, hcy.symm⟩)).elim
        · rcases Finset.mem_insert.mp hy with hyt | hyJ
          · subst y
            have hxc : u x = c := by simpa [u', hDifferent hxJ] using hEq
            exact (hcOld (Finset.mem_image.mpr ⟨x, hxJ, hxc⟩)).elim
          · exact huInj hxJ hyJ (by simpa [u', hDifferent hxJ, hDifferent hyJ] using hEq)
      have hu'Q : ∀ s ∈ insert t J, u' s ∈ Q := by
        intro s hs
        rcases Finset.mem_insert.mp hs with rfl | hsJ
        · simpa [u'] using hcQ
        · simpa [u', hDifferent hsJ] using huQ s hsJ
      refine ⟨u', hu'Inj, hu'Q, L', (Finset.filter_subset _ _).trans hLF, ?_, ?_⟩
      · calc
          P.card ^ 2 ≤ (k * scale ^ J.card) * L.card := hLDense
          _ ≤ (k * scale ^ J.card) * (scale * L'.card) := Nat.mul_le_mul_left _ hcCard
          _ = (k * scale ^ (insert t J).card) * L'.card := by
            rw [Finset.card_insert_of_notMem htJ, pow_succ]
            ac_rfl
      · intro e he
        obtain ⟨heL, hc⟩ := Finset.mem_filter.mp he
        obtain ⟨hcNe, _, f, hfA, hfSkip, hpf, hcf⟩ := (hAllowed e heL).2.2 c hc
        let m := Function.update (oldSupport e) t f
        refine ⟨m, ?_, ?_⟩
        · intro s hs
          rcases Finset.mem_insert.mp hs with hst | hsJ
          · subst s
            simpa [m, u'] using (show supports e t c f from ⟨hfA, hcNe, hcf, hpf⟩)
          · simpa [m, u', hDifferent hsJ] using (hOldSupport e heL).1 s hsJ
        · intro i h0 h1
          by_cases h0t : ((i, false) : Slot) = t
          · subst t
            have hOther : ((i, true) : Slot) ≠ (i, false) := by simp
            simpa [m, partner, hOther] using hfSkip
          · by_cases h1t : ((i, true) : Slot) = t
            · subst t
              have hOther : ((i, false) : Slot) ≠ (i, true) := by simp
              simpa [m, partner, hOther] using hfSkip.symm
            · have h0J : ((i, false) : Slot) ∈ J := (Finset.mem_insert.mp h0).resolve_left h0t
              have h1J : ((i, true) : Slot) ∈ J := (Finset.mem_insert.mp h1).resolve_left h1t
              simpa [m, h0t, h1t] using (hOldSupport e heL).2 i h0J h1J
  obtain ⟨u, huInj, huQ, L, hLF, hLDense, hSupp⟩ := build (Finset.univ : Finset Slot)
  let emb : (Fin 4 × Bool) ↪ α := ⟨u, fun x y h => huInj (Finset.mem_univ x) (Finset.mem_univ y) h⟩
  let U (i : Fin 4) : Finset α := L.image (fun e => p e i)
  refine ⟨emb, U, fun t => huQ t (Finset.mem_univ t), ?_, ?_, L, hLF, ?_, ?_⟩
  · intro i x hx
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
    exact (hp e (hLF he) i).1
  · intro i x hx
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨m, hm, hPair⟩ := hSupp e he
    exact ⟨(fun b => m (i, b)), hPair i (Finset.mem_univ _) (Finset.mem_univ _),
      (fun j => hm (i, j) (Finset.mem_univ _))⟩
  · simpa only [Finset.card_univ, hSlot] using hLDense
  · intro e he i
    exact ⟨p e i, Finset.mem_image_of_mem _ he, (hp e (hLF he) i).2⟩

