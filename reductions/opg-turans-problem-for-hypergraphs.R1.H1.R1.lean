import OMAReductions.R_opg_turans_problem_for_hypergraphs_R1
import Mathlib

/-!
Turán's `K_4^(3)` tetrahedron bound on `3n` vertices: exact proof for `n ≤ 2` and `4`-subset averaging.

Proves `OMA.R_opg_turans_problem_for_hypergraphs_R1.H1` unconditionally for `n = 0, 1, 2` (`0, 3, 6`
vertices, including Turán's exact `6`-vertex tetrahedron theorem `ex(6, K_4^(3)) = 14`), establishes
the general `4`-subset Katona–Nemetz–Simonovits inequality `(3 * n - 3) * F.card ≤ 3 * (3 * n).choose 4`,
and splits `3 ≤ n` into the `9`-vertex case `ex(9, K_4^(3)) ≤ 54` (`H1`, `n = 3`) and `4 ≤ n` (`H2`).
-/

namespace OMA.R_opg_turans_problem_for_hypergraphs_R1_H1_R1

private lemma card_superset4 {m : ℕ} {e : Finset (Fin m)} (he : e.card = 3) :
    (((Finset.univ : Finset (Fin m)).powersetCard 4).filter (fun K => e ⊆ K)).card = m - 3 := by
  classical
  let S : Finset (Fin m) := Finset.univ \ e
  let f : {x : Fin m // x ∈ S} → Finset (Fin m) := fun x => insert x.1 e
  have hf_inj : Function.Injective f := by
    rintro ⟨x, hx⟩ ⟨y, _⟩ hxy
    dsimp only [f] at hxy
    apply Subtype.ext
    have hmem : x ∈ insert y e := hxy ▸ Finset.mem_insert_self x e
    rcases Finset.mem_insert.mp hmem with rfl | hxe
    · rfl
    · exact False.elim ((Finset.mem_sdiff.mp hx).2 hxe)
  have himg : S.attach.image f =
      (((Finset.univ : Finset (Fin m)).powersetCard 4).filter (fun K => e ⊆ K)) := by
    ext K
    simp only [f, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
      Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx_not : x ∉ e := (Finset.mem_sdiff.mp hx).2
      have hdisj : Disjoint ({x} : Finset (Fin m)) e :=
        Finset.disjoint_singleton_left.mpr hx_not
      have hcard : (insert x e).card = 4 := by
        rw [← Finset.singleton_union, Finset.card_union_of_disjoint hdisj,
          Finset.card_singleton, he]
      exact ⟨⟨Finset.subset_univ _, hcard⟩, Finset.subset_insert x e⟩
    · rintro ⟨⟨_, hK4⟩, heK⟩
      have hcard_sd : (K \ e).card = 1 := by
        have hun := Finset.card_union_of_disjoint (s := K \ e) (t := e) Finset.sdiff_disjoint
        rw [Finset.sdiff_union_of_subset heK, he, hK4] at hun
        omega
      rcases Finset.card_pos.mp (by omega : 0 < (K \ e).card) with ⟨x, hx_sd⟩
      have hxK : x ∈ K := (Finset.mem_sdiff.mp hx_sd).1
      have hx_not : x ∉ e := (Finset.mem_sdiff.mp hx_sd).2
      refine ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx_not⟩, ?_⟩
      have hsub : insert x e ⊆ K := Finset.insert_subset_iff.mpr ⟨hxK, heK⟩
      have hdisj : Disjoint ({x} : Finset (Fin m)) e :=
        Finset.disjoint_singleton_left.mpr hx_not
      have hcard : (insert x e).card = 4 := by
        rw [← Finset.singleton_union, Finset.card_union_of_disjoint hdisj,
          Finset.card_singleton, he]
      exact Finset.eq_of_subset_of_card_le hsub (by omega)
  rw [← himg, Finset.card_image_of_injective _ hf_inj, Finset.card_attach]
  have hun := Finset.card_union_of_disjoint (s := S) (t := e) Finset.sdiff_disjoint
  dsimp only [S] at hun ⊢
  rw [Finset.sdiff_union_of_subset (Finset.subset_univ e), Finset.card_fin, he] at hun
  omega

private lemma kns_bound {m : ℕ} (F : Finset (Finset (Fin m)))
    (h3 : ∀ e ∈ F, e.card = 3)
    (hfree : ∀ K : Finset (Fin m), K.card = 4 → ¬ K.powersetCard 3 ⊆ F) :
    (m - 3) * F.card ≤ 3 * m.choose 4 := by
  classical
  let U4 : Finset (Finset (Fin m)) := (Finset.univ : Finset (Fin m)).powersetCard 4
  have hlhs : ∑ e ∈ F, ∑ K ∈ U4, (if e ⊆ K then 1 else 0) = F.card * (m - 3) := by
    have h1 : ∀ e ∈ F, ∑ K ∈ U4, (if e ⊆ K then 1 else 0) = m - 3 := by
      intro e he
      rw [← Finset.card_filter]
      exact card_superset4 (h3 e he)
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul]
  have hrhs : ∑ K ∈ U4, ∑ e ∈ F, (if e ⊆ K then 1 else 0) ≤ U4.card * 3 := by
    have h2 : ∀ K ∈ U4, ∑ e ∈ F, (if e ⊆ K then 1 else 0) ≤ 3 := by
      intro K hK
      rw [← Finset.card_filter]
      have hK4 : K.card = 4 := (Finset.mem_powersetCard.mp hK).2
      have hsub : F.filter (fun e => e ⊆ K) ⊆ K.powersetCard 3 := fun e he =>
        Finset.mem_powersetCard.mpr ⟨(Finset.mem_filter.mp he).2, h3 e (Finset.mem_filter.mp he).1⟩
      have hcard_pw : (K.powersetCard 3).card = 4 := by
        rw [Finset.card_powersetCard, hK4]
        decide
      have hle4 : (F.filter (fun e => e ⊆ K)).card ≤ 4 :=
        (Finset.card_le_card hsub).trans_eq hcard_pw
      by_contra hgt
      have heq : F.filter (fun e => e ⊆ K) = K.powersetCard 3 :=
        Finset.eq_of_subset_of_card_le hsub (by omega)
      apply hfree K hK4
      rw [← heq]
      exact Finset.filter_subset _ F
    calc ∑ K ∈ U4, ∑ e ∈ F, (if e ⊆ K then 1 else 0)
        ≤ ∑ _K ∈ U4, 3 := Finset.sum_le_sum h2
      _ = U4.card * 3 := by rw [Finset.sum_const, smul_eq_mul]
  have hcomm : ∑ e ∈ F, ∑ K ∈ U4, (if e ⊆ K then 1 else 0) =
      ∑ K ∈ U4, ∑ e ∈ F, (if e ⊆ K then 1 else 0) := Finset.sum_comm
  have hU4_card : U4.card = m.choose 4 := by
    dsimp only [U4]
    rw [Finset.card_powersetCard, Finset.card_fin]
  rw [Nat.mul_comm] at hlhs hrhs
  rw [hlhs] at hcomm
  rw [← hcomm, hU4_card] at hrhs
  exact hrhs

private lemma turan_fin6 (F : Finset (Finset (Fin 6)))
    (h3 : ∀ e ∈ F, e.card = 3)
    (hfree : ∀ K : Finset (Fin 6), K.card = 4 → ¬ K.powersetCard 3 ⊆ F) :
    F.card ≤ 14 := by
  classical
  let U3 : Finset (Finset (Fin 6)) := (Finset.univ : Finset (Fin 6)).powersetCard 3
  let U4 : Finset (Finset (Fin 6)) := (Finset.univ : Finset (Fin 6)).powersetCard 4
  have hU3_card : U3.card = 20 := by
    dsimp only [U3]
    rw [Finset.card_powersetCard, Finset.card_fin]
    decide
  have hU4_card : U4.card = 15 := by
    dsimp only [U4]
    rw [Finset.card_powersetCard, Finset.card_fin]
    decide
  have hF_sub : F ⊆ U3 := fun e he =>
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ e, h3 e he⟩
  have hkns := kns_bound F h3 hfree
  have hc64 : Nat.choose 6 4 = 15 := by decide
  rw [hc64] at hkns
  by_contra hgt14
  have hF15 : F.card = 15 := by omega
  let G : Finset (Finset (Fin 6)) := U3 \ F
  have hg3 : ∀ g ∈ G, g.card = 3 := fun g hg =>
    (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp hg).1).2
  have hG_card : G.card = 5 := by
    have hun := Finset.card_union_of_disjoint (s := G) (t := F) Finset.sdiff_disjoint
    dsimp only [G] at hun ⊢
    rw [Finset.sdiff_union_of_subset hF_sub, hU3_card, hF15] at hun
    omega
  have hGK_ge1 : ∀ K ∈ U4, 1 ≤ (G.filter (fun g => g ⊆ K)).card := by
    intro K hK
    have hK4 : K.card = 4 := (Finset.mem_powersetCard.mp hK).2
    by_contra hlt1
    have hemp : G.filter (fun g => g ⊆ K) = ∅ :=
      Finset.card_eq_zero.mp (by omega)
    apply hfree K hK4
    intro e he
    rcases Finset.mem_powersetCard.mp he with ⟨heK, he3⟩
    by_contra he_notF
    have heG : e ∈ G :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ e, he3⟩, he_notF⟩
    have he_filt : e ∈ G.filter (fun g => g ⊆ K) := Finset.mem_filter.mpr ⟨heG, heK⟩
    rw [hemp] at he_filt
    exact Finset.notMem_empty e he_filt
  have hsum_GK : ∑ K ∈ U4, (G.filter (fun g => g ⊆ K)).card = 15 := by
    calc ∑ K ∈ U4, (G.filter (fun g => g ⊆ K)).card
        = ∑ K ∈ U4, ∑ g ∈ G, (if g ⊆ K then 1 else 0) := by
          refine Finset.sum_congr rfl fun K _ => ?_
          rw [Finset.card_filter]
      _ = ∑ g ∈ G, ∑ K ∈ U4, (if g ⊆ K then 1 else 0) := Finset.sum_comm
      _ = ∑ g ∈ G, (U4.filter (fun K => g ⊆ K)).card := by
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [← Finset.card_filter]
      _ = ∑ _g ∈ G, (6 - 3) := Finset.sum_congr rfl fun g hg => card_superset4 (hg3 g hg)
      _ = G.card * 3 := by rw [Finset.sum_const, smul_eq_mul]
      _ = 15 := by omega
  have hGK_le1 : ∀ K ∈ U4, (G.filter (fun g => g ⊆ K)).card ≤ 1 := by
    intro K₀ hK₀
    by_contra hgt1
    have her_ge : 14 ≤ ∑ K ∈ U4.erase K₀, (G.filter (fun g => g ⊆ K)).card := by
      calc 14 = (U4.erase K₀).card * 1 := by
            rw [Finset.card_erase_of_mem hK₀, hU4_card]
        _ = ∑ _K ∈ U4.erase K₀, 1 := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ K ∈ U4.erase K₀, (G.filter (fun g => g ⊆ K)).card :=
            Finset.sum_le_sum fun K hK => hGK_ge1 K (Finset.mem_of_mem_erase hK)
    have hsplit := Finset.add_sum_erase U4 (fun K => (G.filter (fun g => g ⊆ K)).card) hK₀
    omega
  have hinter_le1 : ∀ g₁ ∈ G, ∀ g₂ ∈ G, g₁ ≠ g₂ → (g₁ ∩ g₂).card ≤ 1 := by
    intro g₁ hg₁ g₂ hg₂ hne
    by_contra hge2
    have hun_inter := Finset.card_union_add_card_inter g₁ g₂
    rw [hg3 g₁ hg₁, hg3 g₂ hg₂] at hun_inter
    have hun_not_le3 : ¬ (g₁ ∪ g₂).card ≤ 3 := by
      intro hle3
      have heq1 : g₁ = g₁ ∪ g₂ :=
        Finset.eq_of_subset_of_card_le Finset.subset_union_left (by rw [hg3 g₁ hg₁]; exact hle3)
      have heq2 : g₂ = g₁ ∪ g₂ :=
        Finset.eq_of_subset_of_card_le Finset.subset_union_right (by rw [hg3 g₂ hg₂]; exact hle3)
      exact hne (heq1.trans heq2.symm)
    have hun4 : (g₁ ∪ g₂).card = 4 := by omega
    have hK₀_mem : g₁ ∪ g₂ ∈ U4 :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hun4⟩
    have hg₁_f : g₁ ∈ G.filter (fun g => g ⊆ g₁ ∪ g₂) :=
      Finset.mem_filter.mpr ⟨hg₁, Finset.subset_union_left⟩
    have hg₂_f : g₂ ∈ G.filter (fun g => g ⊆ g₁ ∪ g₂) :=
      Finset.mem_filter.mpr ⟨hg₂, Finset.subset_union_right⟩
    have hpair_sub : ({g₁, g₂} : Finset (Finset (Fin 6))) ⊆ G.filter (fun g => g ⊆ g₁ ∪ g₂) :=
      Finset.insert_subset_iff.mpr ⟨hg₁_f, Finset.singleton_subset_iff.mpr hg₂_f⟩
    have hpair_card : ({g₁, g₂} : Finset (Finset (Fin 6))).card = 2 := Finset.card_pair hne
    have hge2_f : 2 ≤ (G.filter (fun g => g ⊆ g₁ ∪ g₂)).card :=
      hpair_card ▸ Finset.card_le_card hpair_sub
    have hle1_f := hGK_le1 (g₁ ∪ g₂) hK₀_mem
    omega
  have hsum_deg : ∑ v : Fin 6, (G.filter (fun g => v ∈ g)).card = 15 := by
    calc ∑ v : Fin 6, (G.filter (fun g => v ∈ g)).card
        = ∑ v : Fin 6, ∑ g ∈ G, (if v ∈ g then 1 else 0) := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.card_filter]
      _ = ∑ g ∈ G, ∑ v : Fin 6, (if v ∈ g then 1 else 0) := Finset.sum_comm
      _ = ∑ g ∈ G, ((Finset.univ : Finset (Fin 6)).filter (fun v => v ∈ g)).card := by
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [← Finset.card_filter]
      _ = ∑ g ∈ G, g.card := by
          refine Finset.sum_congr rfl fun g _ => ?_
          have hfeq : (Finset.univ : Finset (Fin 6)).filter (fun v => v ∈ g) = g := by
            ext v
            simp
          rw [hfeq]
      _ = ∑ _g ∈ G, 3 := Finset.sum_congr rfl fun g hg => hg3 g hg
      _ = G.card * 3 := by rw [Finset.sum_const, smul_eq_mul]
      _ = 15 := by omega
  have hex_v : ∃ v₀ : Fin 6, 3 ≤ (G.filter (fun g => v₀ ∈ g)).card := by
    by_contra hall_le2
    have hle12 : ∑ v : Fin 6, (G.filter (fun g => v ∈ g)).card ≤ 12 := by
      calc ∑ v : Fin 6, (G.filter (fun g => v ∈ g)).card
          ≤ ∑ _v : Fin 6, 2 := Finset.sum_le_sum fun v _ => by
            by_contra hgt2
            exact hall_le2 ⟨v, by omega⟩
        _ = 12 := by simp
    omega
  rcases hex_v with ⟨v₀, hv₀⟩
  let Gv : Finset (Finset (Fin 6)) := G.filter (fun g => v₀ ∈ g)
  let B : Finset (Fin 6) := Gv.biUnion (fun g => g.erase v₀)
  have hB_sub : B ⊆ (Finset.univ : Finset (Fin 6)).erase v₀ := by
    intro w hw
    rcases Finset.mem_biUnion.mp hw with ⟨g, _, hw_er⟩
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hw_er).1, Finset.mem_univ w⟩
  have hB_le5 : B.card ≤ 5 := by
    calc B.card ≤ ((Finset.univ : Finset (Fin 6)).erase v₀).card := Finset.card_le_card hB_sub
      _ = 5 := by rw [Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_fin]
  have hB_disj : ∀ g₁ ∈ Gv, ∀ g₂ ∈ Gv, g₁ ≠ g₂ → Disjoint (g₁.erase v₀) (g₂.erase v₀) := by
    intro g₁ hg₁ g₂ hg₂ hne
    refine Finset.disjoint_left.mpr fun w hw₁ hw₂ => ?_
    have hw_ne : w ≠ v₀ := (Finset.mem_erase.mp hw₁).1
    have hw_g₁ : w ∈ g₁ := (Finset.mem_erase.mp hw₁).2
    have hw_g₂ : w ∈ g₂ := (Finset.mem_erase.mp hw₂).2
    have hv_g₁ : v₀ ∈ g₁ := (Finset.mem_filter.mp hg₁).2
    have hv_g₂ : v₀ ∈ g₂ := (Finset.mem_filter.mp hg₂).2
    have hsub_int : ({w, v₀} : Finset (Fin 6)) ⊆ g₁ ∩ g₂ :=
      Finset.insert_subset_iff.mpr ⟨Finset.mem_inter.mpr ⟨hw_g₁, hw_g₂⟩,
        Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨hv_g₁, hv_g₂⟩)⟩
    have hcard2 : ({w, v₀} : Finset (Fin 6)).card = 2 := Finset.card_pair hw_ne
    have hge2 : 2 ≤ (g₁ ∩ g₂).card := hcard2 ▸ Finset.card_le_card hsub_int
    have hle1 := hinter_le1 g₁ (Finset.mem_filter.mp hg₁).1 g₂ (Finset.mem_filter.mp hg₂).1 hne
    omega
  have hB_ge6 : 6 ≤ B.card := by
    have hbi : B.card = ∑ g ∈ Gv, (g.erase v₀).card := Finset.card_biUnion hB_disj
    have her2 : ∀ g ∈ Gv, (g.erase v₀).card = 2 := by
      intro g hg
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mp hg).2,
        hg3 g (Finset.mem_filter.mp hg).1]
    rw [Finset.sum_congr rfl her2, Finset.sum_const, smul_eq_mul] at hbi
    change 3 ≤ Gv.card at hv₀
    omega
  omega

private lemma transport_hypergraph {a b : ℕ} (eqv : Fin a ≃ Fin b)
    (F : Finset (Finset (Fin a)))
    (h3 : ∀ e ∈ F, e.card = 3)
    (hfree : ∀ K : Finset (Fin a), K.card = 4 → ¬ K.powersetCard 3 ⊆ F) :
    ∃ F' : Finset (Finset (Fin b)),
      F'.card = F.card ∧
      (∀ e ∈ F', e.card = 3) ∧
      (∀ K : Finset (Fin b), K.card = 4 → ¬ K.powersetCard 3 ⊆ F') := by
  classical
  let φ : Finset (Fin a) → Finset (Fin b) := fun e => e.image eqv
  let ψ : Finset (Fin b) → Finset (Fin a) := fun s => s.image eqv.symm
  have hleft : Function.LeftInverse ψ φ := by
    intro e
    ext x
    simp only [φ, ψ, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, hzx⟩
      rw [eqv.symm_apply_apply] at hzx
      exact hzx ▸ hz
    · intro hx
      exact ⟨eqv x, ⟨x, hx, rfl⟩, eqv.symm_apply_apply x⟩
  refine ⟨F.image φ, Finset.card_image_of_injective F hleft.injective, ?_, ?_⟩
  · intro e' he'
    rcases Finset.mem_image.mp he' with ⟨e, heF, rfl⟩
    dsimp only [φ]
    rw [Finset.card_image_of_injective e eqv.injective]
    exact h3 e heF
  · intro K' hK'4 hsub'
    have hK_card : (ψ K').card = 4 := by
      dsimp only [ψ]
      rw [Finset.card_image_of_injective K' eqv.symm.injective]
      exact hK'4
    apply hfree (ψ K') hK_card
    intro e he_mem
    rcases Finset.mem_powersetCard.mp he_mem with ⟨he_sub, he_card⟩
    have he'_mem : φ e ∈ K'.powersetCard 3 := by
      refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
      · intro y hy
        rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
        rcases Finset.mem_image.mp (he_sub hx) with ⟨z, hz, hzx⟩
        have hyz : eqv x = z := by
          rw [← hzx, eqv.apply_symm_apply]
        exact hyz ▸ hz
      · dsimp only [φ]
        rw [Finset.card_image_of_injective e eqv.injective]
        exact he_card
    rcases Finset.mem_image.mp (hsub' he'_mem) with ⟨e₀, he₀F, he₀_eq⟩
    exact hleft.injective he₀_eq ▸ he₀F

/-- Turán's exact `9`-vertex tetrahedron theorem (`n = 3`): `ex(9, K_4^(3)) ≤ 54` (`2 * F.card ≤ 108`). -/
def H1 : Prop :=
  ∀ F : Finset (Finset (Fin 9)),
    (∀ e ∈ F, e.card = 3) →
    (∀ K : Finset (Fin 9), K.card = 4 → ¬ K.powersetCard 3 ⊆ F) →
    F.card ≤ 54

/-- Turán's `K_4^(3)` tetrahedron conjecture on `3n` vertices for `4 ≤ n` (open). -/
def H2 : Prop :=
  ∀ (n : ℕ) (F : Finset (Finset (Fin (3 * n)))),
    4 ≤ n →
    (∀ e ∈ F, e.card = 3) →
    (∀ K : Finset (Fin (3 * n)), K.card = 4 → ¬ K.powersetCard 3 ⊆ F) →
    2 * F.card ≤ n ^ 2 * (5 * n - 3)

theorem main : H1 → H2 → OMA.R_opg_turans_problem_for_hypergraphs_R1.H1 := by
  classical
  intro h1 h2 n F h3 hfree
  have hF_sub : F ⊆ (Finset.univ : Finset (Fin (3 * n))).powersetCard 3 := fun e he =>
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ e, h3 e he⟩
  have hF_le : F.card ≤ (3 * n).choose 3 :=
    (Finset.card_le_card hF_sub).trans_eq (by rw [Finset.card_powersetCard, Finset.card_fin])
  by_cases hn0 : n = 0
  · subst hn0
    have hc : (3 * 0).choose 3 = 0 := by decide
    omega
  · by_cases hn1 : n = 1
    · subst hn1
      have hc : (3 * 1).choose 3 = 1 := by decide
      omega
    · by_cases hn2 : n = 2
      · rcases transport_hypergraph (finCongr (by omega : 3 * n = 6)) F h3 hfree with
          ⟨F6, hF6_card, hF6_3, hF6_free⟩
        have hle14 : F6.card ≤ 14 := turan_fin6 F6 hF6_3 hF6_free
        subst hn2
        omega
      · by_cases hn3 : n = 3
        · rcases transport_hypergraph (finCongr (by omega : 3 * n = 9)) F h3 hfree with
            ⟨F9, hF9_card, hF9_3, hF9_free⟩
          have hle54 : F9.card ≤ 54 := h1 F9 hF9_3 hF9_free
          subst hn3
          omega
        · exact h2 n F (by omega) h3 hfree

end OMA.R_opg_turans_problem_for_hypergraphs_R1_H1_R1
