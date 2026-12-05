import OMAReductions.R_opg_turans_problem_for_hypergraphs_R1
import Mathlib

/-!
Turán's `K_5^(3)` hypergraph bound on `2n` vertices: exact proof for `n ≤ 3` and Katona–Nemetz–Simonovits bound.

Proves `OMA.R_opg_turans_problem_for_hypergraphs_R1.H2` unconditionally for all `n ≤ 3` (`0, 2, 4, 6`
vertices, including Turán's exact `6`-vertex bound `ex(6, K_5^(3)) = 18`), establishes the general
`5`-subset double-counting bound `(2 * n - 3).choose 2 * F.card ≤ 9 * (2 * n).choose 5`, and splits
`4 ≤ n` into Sidorenko's `8`-vertex theorem (`H1`, `n = 4`) and the open `5 ≤ n` regime (`H2`).
-/

namespace OMA.R_opg_turans_problem_for_hypergraphs_R1_H2_R1

/-- Sidorenko's 8-vertex theorem (`n = 4`): `ex(8, K_5^(3)) ≤ 48`. -/
def H1 : Prop :=
  ∀ F : Finset (Finset (Fin 8)),
    (∀ e ∈ F, e.card = 3) →
    (∀ K : Finset (Fin 8), K.card = 5 → ¬ K.powersetCard 3 ⊆ F) →
    F.card ≤ 48

/-- Turán's `K_5^(3)` conjecture on `2n` vertices for `5 ≤ n` (open). -/
def H2 : Prop :=
  ∀ (n : ℕ) (F : Finset (Finset (Fin (2 * n)))),
    5 ≤ n →
    (∀ e ∈ F, e.card = 3) →
    (∀ K : Finset (Fin (2 * n)), K.card = 5 → ¬ K.powersetCard 3 ⊆ F) →
    F.card ≤ n ^ 2 * (n - 1)

-- Credit: @Dugongue
lemma turan_le_three (n : ℕ) (hn : n ≤ 3) (F : Finset (Finset (Fin (2 * n))))
    (h3 : ∀ e ∈ F, e.card = 3)
    (hfree : ∀ K : Finset (Fin (2 * n)), K.card = 5 → ¬ K.powersetCard 3 ⊆ F) :
    F.card ≤ n ^ 2 * (n - 1) := by
  have hsub_all : F ⊆ (Finset.univ : Finset (Fin (2 * n))).powersetCard 3 :=
    fun e he => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ e, h3 e he⟩
  have hcard_choose : F.card ≤ (2 * n).choose 3 := by
    simpa only [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] using
      Finset.card_le_card hsub_all
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 by omega) with rfl | rfl | rfl | rfl
  · have hc0 : (2 * 0).choose 3 = 0 := by decide
    omega
  · have hc1 : (2 * 1).choose 3 = 0 := by decide
    omega
  · have hc2 : (2 * 2).choose 3 = 4 := by decide
    omega
  · by_contra hgt
    have h19 : 19 ≤ F.card := by omega
    let U3 : Finset (Finset (Fin (2 * 3))) :=
      (Finset.univ : Finset (Fin (2 * 3))).powersetCard 3
    have hU3_card : U3.card = 20 := by
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      decide
    let G : Finset (Finset (Fin (2 * 3))) := U3 \ F
    have hdisj_GF : Disjoint G F :=
      Finset.disjoint_left.mpr fun _ hxG hxF => (Finset.mem_sdiff.mp hxG).2 hxF
    have hGF_card : G.card + F.card = 20 := by
      rw [← Finset.card_union_of_disjoint hdisj_GF,
        Finset.sdiff_union_of_subset hsub_all, hU3_card]
    rcases (show G.card = 0 ∨ G.card = 1 by omega) with hG0 | hG1
    · let v₀ : Fin (2 * 3) := ⟨0, by decide⟩
      let K : Finset (Fin (2 * 3)) := Finset.univ.erase v₀
      have hK5 : K.card = 5 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ, Fintype.card_fin]
      refine hfree K hK5 (fun e he => ?_)
      have heU3 : e ∈ U3 :=
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ e, (Finset.mem_powersetCard.mp he).2⟩
      by_contra heF
      have heG : e ∈ G := Finset.mem_sdiff.mpr ⟨heU3, heF⟩
      have hpos : 0 < G.card := Finset.card_pos.mpr ⟨e, heG⟩
      omega
    · obtain ⟨g₀, hg₀_eq⟩ := Finset.card_eq_one.mp hG1
      have hg₀G : g₀ ∈ G := hg₀_eq ▸ Finset.mem_singleton_self g₀
      have hg₀_card : g₀.card = 3 :=
        (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp hg₀G).1).2
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < g₀.card)
      let K : Finset (Fin (2 * 3)) := Finset.univ.erase v
      have hK5 : K.card = 5 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
      refine hfree K hK5 (fun e he => ?_)
      obtain ⟨heK, he3⟩ := Finset.mem_powersetCard.mp he
      have heU3 : e ∈ U3 := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ e, he3⟩
      by_contra heF
      have heG : e ∈ G := Finset.mem_sdiff.mpr ⟨heU3, heF⟩
      have heg : e = g₀ := Finset.mem_singleton.mp (hg₀_eq ▸ heG)
      have hvK : v ∈ K := heK (heg ▸ hv)
      exact (Finset.mem_erase.mp hvK).1 rfl

lemma kns_bound (n : ℕ) (hn : 3 ≤ n) (F : Finset (Finset (Fin (2 * n))))
    (h3 : ∀ e ∈ F, e.card = 3)
    (hfree : ∀ K : Finset (Fin (2 * n)), K.card = 5 → ¬ K.powersetCard 3 ⊆ F) :
    (2 * n - 3).choose 2 * F.card ≤ 9 * (2 * n).choose 5 := by
  classical
  let U5 : Finset (Finset (Fin (2 * n))) :=
    (Finset.univ : Finset (Fin (2 * n))).powersetCard 5
  have hU5_card : U5.card = (2 * n).choose 5 := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hrow : ∀ e ∈ F,
      (2 * n - 3).choose 2 ≤ (U5.filter (fun K => e ⊆ K)).card := by
    intro e he
    have he3 : e.card = 3 := h3 e he
    let C : Finset (Fin (2 * n)) := Finset.univ \ e
    have hdisj_Ce : Disjoint C e :=
      Finset.disjoint_left.mpr fun _ hxC hxe => (Finset.mem_sdiff.mp hxC).2 hxe
    have hC_card : C.card = 2 * n - 3 := by
      have hunion : C.card + e.card = 2 * n := by
        rw [← Finset.card_union_of_disjoint hdisj_Ce,
          Finset.sdiff_union_of_subset (Finset.subset_univ e),
          Finset.card_univ, Fintype.card_fin]
      omega
    let C2 : Finset (Finset (Fin (2 * n))) := C.powersetCard 2
    have hC2_card : C2.card = (2 * n - 3).choose 2 := by
      rw [Finset.card_powersetCard, hC_card]
    have hsub_im : C2.image (fun S => e ∪ S) ⊆ U5.filter (fun K => e ⊆ K) := by
      intro K hK
      obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hK
      obtain ⟨hSC, hS2⟩ := Finset.mem_powersetCard.mp hS
      have hdisj_eS : Disjoint e S :=
        Finset.disjoint_left.mpr fun _ hxe hxS => (Finset.mem_sdiff.mp (hSC hxS)).2 hxe
      have hcard5 : (e ∪ S).card = 5 := by
        rw [Finset.card_union_of_disjoint hdisj_eS, he3, hS2]
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard5⟩, Finset.subset_union_left⟩
    have hinj : Set.InjOn (fun S : Finset (Fin (2 * n)) => e ∪ S) C2 := by
      intro S₁ hS₁ S₂ hS₂ heq
      dsimp only at heq
      have hSC₁ := (Finset.mem_powersetCard.mp hS₁).1
      have hSC₂ := (Finset.mem_powersetCard.mp hS₂).1
      ext x
      constructor
      · intro hx1
        have hx_not_e : x ∉ e := (Finset.mem_sdiff.mp (hSC₁ hx1)).2
        have hx_union : x ∈ e ∪ S₂ := heq ▸ Finset.mem_union_right e hx1
        rcases Finset.mem_union.mp hx_union with hxe | hx2
        · exact absurd hxe hx_not_e
        · exact hx2
      · intro hx2
        have hx_not_e : x ∉ e := (Finset.mem_sdiff.mp (hSC₂ hx2)).2
        have hx_union : x ∈ e ∪ S₁ := heq.symm ▸ Finset.mem_union_right e hx2
        rcases Finset.mem_union.mp hx_union with hxe | hx1
        · exact absurd hxe hx_not_e
        · exact hx1
    calc
      (2 * n - 3).choose 2 = C2.card := hC2_card.symm
      _ = (C2.image (fun S => e ∪ S)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (U5.filter (fun K => e ⊆ K)).card := Finset.card_le_card hsub_im
  have hcol : ∀ K ∈ U5, (F.filter (fun e => e ⊆ K)).card ≤ 9 := by
    intro K hK
    have hK5 : K.card = 5 := (Finset.mem_powersetCard.mp hK).2
    have hsub_FK : F.filter (fun e => e ⊆ K) ⊆ K.powersetCard 3 :=
      fun e he => Finset.mem_powersetCard.mpr
        ⟨(Finset.mem_filter.mp he).2, h3 e (Finset.mem_filter.mp he).1⟩
    have hKP_card : (K.powersetCard 3).card = 10 := by
      rw [Finset.card_powersetCard, hK5]
      decide
    have hle10 : (F.filter (fun e => e ⊆ K)).card ≤ 10 :=
      hKP_card ▸ Finset.card_le_card hsub_FK
    by_contra hgt9
    have hge10 : (K.powersetCard 3).card ≤ (F.filter (fun e => e ⊆ K)).card := by omega
    have heq := Finset.eq_of_subset_of_card_le hsub_FK hge10
    exact hfree K hK5 (heq ▸ Finset.filter_subset _ F)
  have hdouble :
      (∑ e ∈ F, (U5.filter (fun K => e ⊆ K)).card) =
        ∑ K ∈ U5, (F.filter (fun e => e ⊆ K)).card := by
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  calc
    (2 * n - 3).choose 2 * F.card
      = ∑ _e ∈ F, (2 * n - 3).choose 2 := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ e ∈ F, (U5.filter (fun K => e ⊆ K)).card := Finset.sum_le_sum hrow
    _ = ∑ K ∈ U5, (F.filter (fun e => e ⊆ K)).card := hdouble
    _ ≤ ∑ _K ∈ U5, 9 := Finset.sum_le_sum hcol
    _ = 9 * (2 * n).choose 5 := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm, hU5_card]

theorem main : H1 → H2 → OMA.R_opg_turans_problem_for_hypergraphs_R1.H2 := by
  intro h1 h2 n F h3 hfree
  rcases (show n ≤ 3 ∨ n = 4 ∨ 5 ≤ n by omega) with hn3 | rfl | hn5
  · exact turan_le_three n hn3 F h3 hfree
  · exact h1 F h3 hfree
  · exact h2 n F hn5 h3 hfree

end OMA.R_opg_turans_problem_for_hypergraphs_R1_H2_R1
