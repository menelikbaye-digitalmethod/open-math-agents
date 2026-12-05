import OMAReductions.R_opg_strong_colorability_R1
import Mathlib

/-!
Aharoni–Alon–Haxell strong `2Δ`-colorability for disconnected graphs: bounded active core and `Δ = 2` vs `Δ ≥ 3`.

-- Credit: @LAPRAI

Proves `OMA.R_opg_strong_colorability_R1.H2` unconditionally for all disconnected graphs whose non-isolated
vertex set `S := {v | 0 < G.degree v}` has `|S| ≤ 2 * G.maxDegree` (with arbitrarily many isolated vertices),
splitting remaining disconnected graphs with `2 * G.maxDegree < |S|` into `G.maxDegree = 2` (`H1`,
Fleischner–Stiebitz / Fellows) and `3 ≤ G.maxDegree` (`H2`).
-/

namespace OMA.R_opg_strong_colorability_R1_H2_R1

open OMA.S_opg_strong_colorability SimpleGraph

private lemma exists_fiber_completion {V : Type} [Fintype V] [DecidableEq V] {r : ℕ}
    (hr : 0 < r) (S : Finset V) (cS : ↥S → Fin r) (part : V → V)
    (hpart : ∀ x : V, (Finset.univ.filter (fun v : V => part v = x)).card ≤ r) (x : V) :
    ∃ φ : V → Fin r,
      (∀ (v : V) (u : ↥S), part v = x → v ∉ S → part u.1 = x → φ v ≠ cS u) ∧
      (∀ u v : V, part u = x → u ∉ S → part v = x → v ∉ S → u ≠ v → φ u ≠ φ v) := by
  let Bx : Finset V := Finset.univ.filter (fun v : V => part v = x)
  let BS : Finset V := Bx ∩ S
  let BI : Finset V := Bx \ S
  let FS : Finset ↥S := Finset.univ.filter (fun u : ↥S => part u.1 = x)
  let Ux : Finset (Fin r) := FS.image cS
  let Rem : Finset (Fin r) := Finset.univ \ Ux
  have hBS_BI_disj : Disjoint BS BI := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    exact (Finset.mem_sdiff.mp hv2).2 (Finset.mem_inter.mp hv1).2
  have hBS_BI_union : BS ∪ BI = Bx := by
    ext v
    simp only [BS, BI, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    by_cases hvS : v ∈ S <;> tauto
  have hBx_card : BS.card + BI.card = Bx.card := by
    rw [← Finset.card_union_of_disjoint hBS_BI_disj, hBS_BI_union]
  have hval_inj : Function.Injective (fun u : ↥S => u.1) := fun _ _ h => Subtype.ext h
  have hFS_sub : FS.image (fun u : ↥S => u.1) ⊆ BS := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩
    exact Finset.mem_inter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩, u.2⟩
  have hFS_le_BS : FS.card ≤ BS.card := by
    rw [← Finset.card_image_of_injective FS hval_inj]
    exact Finset.card_le_card hFS_sub
  have hUx_le_FS : Ux.card ≤ FS.card := Finset.card_image_le
  have hUx_Rem_disj : Disjoint Ux Rem := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    exact (Finset.mem_sdiff.mp hk2).2 hk1
  have hUx_Rem_union : Ux ∪ Rem = Finset.univ := by
    ext k
    simp only [Rem, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]
    by_cases hk : k ∈ Ux <;> tauto
  have hUx_Rem_card : Ux.card + Rem.card = r := by
    have h := Finset.card_union_of_disjoint hUx_Rem_disj
    rw [hUx_Rem_union, Finset.card_univ, Fintype.card_fin] at h
    exact h.symm
  have hBx_le : Bx.card ≤ r := hpart x
  have hBI_le_Rem : BI.card ≤ Rem.card := by omega
  let eBI : ↥BI ≃ Fin (Fintype.card ↥BI) := Fintype.equivFin ↥BI
  let eRem : Fin (Fintype.card ↥Rem) ≃ ↥Rem := (Fintype.equivFin ↥Rem).symm
  have hcard_le : Fintype.card ↥BI ≤ Fintype.card ↥Rem := by
    rw [Fintype.card_coe, Fintype.card_coe]
    exact hBI_le_Rem
  let emb : ↥BI → ↥Rem := fun w =>
    eRem ⟨(eBI w).1, lt_of_lt_of_le (eBI w).2 hcard_le⟩
  have hemb_inj : Function.Injective emb := by
    intro w1 w2 hw
    have hw' : (⟨(eBI w1).1, lt_of_lt_of_le (eBI w1).2 hcard_le⟩ : Fin (Fintype.card ↥Rem)) =
        ⟨(eBI w2).1, lt_of_lt_of_le (eBI w2).2 hcard_le⟩ := eRem.injective hw
    have hval : (eBI w1).1 = (eBI w2).1 :=
      congrArg (fun z : Fin (Fintype.card ↥Rem) => z.1) hw'
    exact eBI.injective (Fin.ext hval)
  refine ⟨fun v : V => if hv : v ∈ BI then (emb ⟨v, hv⟩).1 else ⟨0, hr⟩, ?_, ?_⟩
  · intro v u hpv hvS hpu
    have hvBI : v ∈ BI :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpv⟩, hvS⟩
    have huUx : cS u ∈ Ux :=
      Finset.mem_image_of_mem cS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpu⟩)
    have hvNotUx : (emb ⟨v, hvBI⟩).1 ∉ Ux :=
      (Finset.mem_sdiff.mp (emb ⟨v, hvBI⟩).2).2
    simp only [dif_pos hvBI]
    intro heq
    rw [heq] at hvNotUx
    exact hvNotUx huUx
  · intro u v hpu huS hpv hvS hne
    have huBI : u ∈ BI :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpu⟩, huS⟩
    have hvBI : v ∈ BI :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpv⟩, hvS⟩
    simp only [dif_pos huBI, dif_pos hvBI]
    intro heq
    have hsub : emb ⟨u, huBI⟩ = emb ⟨v, hvBI⟩ := Subtype.ext heq
    have huv : (⟨u, huBI⟩ : ↥BI) = ⟨v, hvBI⟩ := hemb_inj hsub
    exact hne (congrArg Subtype.val huv)

private lemma bounded_support_strongly_colorable {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : 1 ≤ G.maxDegree)
    (hS : (Finset.univ.filter fun v : V => 0 < G.degree v).card ≤ 2 * G.maxDegree) :
    IsStronglyColorable G (2 * G.maxDegree) := by
  intro part hpart
  let r : ℕ := 2 * G.maxDegree
  have hr : 0 < r := by omega
  let S : Finset V := Finset.univ.filter fun v : V => 0 < G.degree v
  let eS : ↥S ≃ Fin (Fintype.card ↥S) := Fintype.equivFin ↥S
  have hcardS : Fintype.card ↥S ≤ r := by
    rw [Fintype.card_coe]
    exact hS
  let cS : ↥S → Fin r := fun u => ⟨(eS u).1, lt_of_lt_of_le (eS u).2 hcardS⟩
  have hcS_inj : Function.Injective cS := by
    intro u1 u2 h
    have hval : (eS u1).1 = (eS u2).1 := congrArg (fun z : Fin r => z.1) h
    exact eS.injective (Fin.ext hval)
  let φ : V → V → Fin r := fun x =>
    Classical.choose (exists_fiber_completion hr S cS part hpart x)
  have hφ1 : ∀ (x v : V) (u : ↥S), part v = x → v ∉ S → part u.1 = x → φ x v ≠ cS u :=
    fun x => (Classical.choose_spec (exists_fiber_completion hr S cS part hpart x)).1
  have hφ2 : ∀ x u v : V, part u = x → u ∉ S → part v = x → v ∉ S → u ≠ v → φ x u ≠ φ x v :=
    fun x => (Classical.choose_spec (exists_fiber_completion hr S cS part hpart x)).2
  refine ⟨fun v : V => if hv : v ∈ S then cS ⟨v, hv⟩ else φ (part v) v, ?_, ?_⟩
  · intro u v huv
    have huS : u ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [← G.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨v, by simpa using huv⟩
    have hvS : v ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [← G.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨u, by simpa using huv.symm⟩
    simp only [dif_pos huS, dif_pos hvS]
    intro hc
    exact G.ne_of_adj huv (congrArg Subtype.val (hcS_inj hc))
  · intro u v hp hne
    by_cases huS : u ∈ S <;> by_cases hvS : v ∈ S
    · simp only [dif_pos huS, dif_pos hvS]
      intro hc
      exact hne (congrArg Subtype.val (hcS_inj hc))
    · simp only [dif_pos huS, dif_neg hvS]
      intro hc
      exact hφ1 (part v) v ⟨u, huS⟩ rfl hvS hp hc.symm
    · simp only [dif_neg huS, dif_pos hvS]
      exact hφ1 (part u) u ⟨v, hvS⟩ rfl huS hp.symm
    · simp only [dif_neg huS, dif_neg hvS]
      rw [hp]
      exact hφ2 (part v) u v hp huS rfl hvS hne

/-- Strong `4`-colorability of disconnected graphs of maximum degree `2` with more than `4` non-isolated vertices. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.maxDegree = 2 → 2 * G.maxDegree < Fintype.card V →
    2 * G.maxDegree < (Finset.univ.filter fun v : V => 0 < G.degree v).card →
    ¬ G.Connected →
    IsStronglyColorable G (2 * G.maxDegree)

/-- Strong `2Δ`-colorability of disconnected graphs of maximum degree `Δ ≥ 3` with more than `2Δ` non-isolated vertices. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    3 ≤ G.maxDegree → 2 * G.maxDegree < Fintype.card V →
    2 * G.maxDegree < (Finset.univ.filter fun v : V => 0 < G.degree v).card →
    ¬ G.Connected →
    IsStronglyColorable G (2 * G.maxDegree)

theorem main : H1 → H2 → OMA.R_opg_strong_colorability_R1.H2 := by
  intro h1 h2 V _ _ G _ hdeg hcard hconn
  by_cases hS : (Finset.univ.filter fun v : V => 0 < G.degree v).card ≤ 2 * G.maxDegree
  · exact bounded_support_strongly_colorable G (by omega) hS
  · have hS_gt : 2 * G.maxDegree < (Finset.univ.filter fun v : V => 0 < G.degree v).card := by omega
    by_cases hdeg2 : G.maxDegree = 2
    · exact h1 V G hdeg2 hcard hS_gt hconn
    · exact h2 V G (by omega) hcard hS_gt hconn

end OMA.R_opg_strong_colorability_R1_H2_R1
