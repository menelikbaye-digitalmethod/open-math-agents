import OMAReductions.R_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form_R1
import Mathlib

-- Credit: @Squee451

/-!
# Majority Satisfiability Below `Δ ≤ 7 / 8` Refutes Any Sound Refuter (`opg-refuting-random-3sat...R1.H1`)

For `0 < ε < 1 / 2` and `0 < Δ ≤ 7 / 8`, let `m = ⌊Δ * n⌋.toNat` (so `8 * m ≤ 7 * n`).
We prove that for all sufficiently large `n`, strictly more than half of all `3`-CNF instances
`I : Fin m → Fin 3 → Fin n × Bool` are completely satisfiable (`∃ a, numSat I a = m`):

1. **Minimal Unsatisfiable Witness (Tarsi's Deficiency Lemma + Pure-Literal Elimination):**
   Any unsatisfiable instance `I` admits a minimal unsatisfiable subset `S ⊆ Fin m` of clauses.
   Maximizing `|M| - |vars(M)|` over proper subsets `M ⊂ S` and applying Hall's Marriage Theorem
   (`Finset.all_card_le_biUnion_card_iff_existsInjective'`) to `S \ M` yields `|vars(S)| ≤ |S| - 1`
   with `2 ≤ |S|`. Minimality of `S` also forces every variable `v ∈ vars(S)` to appear with both
   polarities `(v, false)` and `(v, true)` in `S`.
2. **Surjection & First-Moment Bound:**
   For fixed `S` (`|S| = s`) and `U = vars(S)` (`|U| = t ≤ s - 1`), the `3s` literal slots of `S`
   map surjectively onto `U × Bool` (`2t` signed literals), giving at most
   `surjCount (3s) (2t) * (2n)^(3(m - s))` instances. Inducting on `k` proves
   `surjCount r k * x^r ≤ r! * (exp x - 1)^k` for every `x > 0`.
3. **Two-Regime Rational Envelope:**
   Splitting `2 ≤ s ≤ m` into `96 * s ≤ 3 * n` (bounded by `(576 / n) * (2 / 3)^s`) and a 24-cell
   rational Chernoff cover of `3 * n < 96 * s ≤ 84 * n` (each decaying at rate `≤ (9 / 10)^(n / 96)`)
   bounds the unsatisfiable fraction strictly below `1 / 2` for all `n ≥ 460800`. Since any
   satisfiable instance satisfies `(1 - ε) * m ≤ m = numSat I a`, soundness forces `f (encInst I) = false`
   on strictly more than half of all instances, contradicting `(1 / 2) * card ≤ (filter (f = true)).card`.
-/

open scoped Classical BigOperators
open OMA.S_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form

namespace OMA_Random3SAT_H1

abbrev Inst (m n : ℕ) := Fin m → Fin 3 → Fin n × Bool

def SatOn {m n : ℕ} (I : Inst m n) (S : Finset (Fin m)) : Prop :=
  ∃ a : Fin n → Bool, ∀ j ∈ S, ∃ k : Fin 3, a (I j k).1 = (I j k).2

def clauseVars {m n : ℕ} (I : Inst m n) (j : Fin m) : Finset (Fin n) :=
  Finset.univ.image (fun k : Fin 3 => (I j k).1)

def varsOf {m n : ℕ} (I : Inst m n) (S : Finset (Fin m)) : Finset (Fin n) :=
  S.biUnion (clauseVars I)

private lemma varsOf_mono {m n : ℕ} (I : Inst m n) {A B : Finset (Fin m)} (h : A ⊆ B) :
    varsOf I A ⊆ varsOf I B := by
  intro v hv
  obtain ⟨j, hj, hvj⟩ := Finset.mem_biUnion.mp hv
  exact Finset.mem_biUnion.mpr ⟨j, h hj, hvj⟩

private lemma varsOf_union {m n : ℕ} (I : Inst m n) (A B : Finset (Fin m)) :
    varsOf I (A ∪ B) = varsOf I A ∪ varsOf I B := by
  unfold varsOf
  ext v
  simp only [Finset.mem_biUnion, Finset.mem_union]
  constructor
  · rintro ⟨j, hj | hj, hv⟩
    · exact Or.inl ⟨j, hj, hv⟩
    · exact Or.inr ⟨j, hj, hv⟩
  · rintro (⟨j, hj, hv⟩ | ⟨j, hj, hv⟩)
    · exact ⟨j, Or.inl hj, hv⟩
    · exact ⟨j, Or.inr hj, hv⟩

private lemma satOn_empty {m n : ℕ} (I : Inst m n) : SatOn I ∅ :=
  ⟨fun _ => false, by simp⟩

private lemma satOn_singleton {m n : ℕ} (I : Inst m n) (j₀ : Fin m) : SatOn I {j₀} := by
  refine ⟨fun v => if v = (I j₀ 0).1 then (I j₀ 0).2 else false, ?_⟩
  intro j hj
  rw [Finset.mem_singleton.mp hj]
  exact ⟨0, by simp⟩

/-- Tarsi's deficiency lemma + pure-literal elimination on a minimal unsatisfiable clause set. -/
private lemma exists_min_unsat_witness {m n : ℕ} (I : Inst m n)
    (hunsat : ¬ SatOn I Finset.univ) :
    ∃ (S : Finset (Fin m)), 2 ≤ S.card ∧ 1 ≤ (varsOf I S).card ∧
      (varsOf I S).card ≤ S.card - 1 ∧
      (∀ v ∈ varsOf I S, ∀ b : Bool, ∃ j ∈ S, ∃ k : Fin 3, I j k = (v, b)) := by
  let badSets : Finset (Finset (Fin m)) := Finset.univ.filter (fun S => ¬ SatOn I S)
  have hbad_ne : badSets.Nonempty := ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hunsat⟩⟩
  obtain ⟨S, hS_mem, hS_min⟩ := Finset.exists_min_image badSets Finset.card hbad_ne
  have hS_unsat : ¬ SatOn I S := (Finset.mem_filter.mp hS_mem).2
  have hmin : ∀ T : Finset (Fin m), T.card < S.card → SatOn I T := by
    intro T hlt
    by_contra hT
    exact not_le_of_gt hlt (hS_min T (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT⟩))
  have hS_ne : S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    exact hS_unsat (satOn_empty I)
  have hS_card2 : 2 ≤ S.card := by
    by_contra hlt2
    have hle1 : S.card ≤ 1 := by omega
    obtain ⟨j₀, hj₀⟩ := hS_ne
    have hcard1 : S.card = 1 := le_antisymm hle1 (Finset.one_le_card.mpr ⟨j₀, hj₀⟩)
    obtain ⟨j₁, rfl⟩ := Finset.card_eq_one.mp hcard1
    exact hS_unsat (satOn_singleton I j₁)
  let U := varsOf I S
  have hU_pos : 1 ≤ U.card := by
    obtain ⟨j₀, hj₀⟩ := hS_ne
    refine Finset.one_le_card.mpr ⟨(I j₀ 0).1, ?_⟩
    exact Finset.mem_biUnion.mpr ⟨j₀, hj₀, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩
  -- Tarsi's Lemma: maximize |M| - |varsOf I M| over proper subsets M ⊂ S.
  have hU_lt : U.card < S.card := by
    let proper : Finset (Finset (Fin m)) := S.powerset.erase S
    have hempty_mem : (∅ : Finset (Fin m)) ∈ proper := by
      refine Finset.mem_erase.mpr ⟨hS_ne.ne_empty.symm, Finset.empty_mem_powerset S⟩
    let defic : Finset (Fin m) → ℤ := fun M => (M.card : ℤ) - ((varsOf I M).card : ℤ)
    obtain ⟨M, hM_mem, hM_max⟩ := Finset.exists_max_image proper defic ⟨∅, hempty_mem⟩
    have hM_ne_S : M ≠ S := (Finset.mem_erase.mp hM_mem).1
    have hM_sub : M ⊆ S := Finset.mem_powerset.mp (Finset.mem_erase.mp hM_mem).2
    have hM_defic0 : 0 ≤ defic M := by
      have h0 : defic ∅ = 0 := by simp [defic, varsOf]
      exact h0 ▸ hM_max ∅ hempty_mem
    have hM_lt : M.card < S.card := Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨hM_sub, hM_ne_S⟩)
    obtain ⟨a₀, ha₀⟩ := hmin M hM_lt
    let R : Finset (Fin m) := S \ M
    let W : Fin m → Finset (Fin n) := fun j => clauseVars I j \ varsOf I M
    -- Hall's condition cannot hold on R with neighborhoods W, else S would be satisfiable.
    have hnot_hall : ¬ (∀ K : Finset (Fin m), K ⊆ R → K.card ≤ (K.biUnion W).card) := by
      intro hhall
      have hhall' : ∀ K : Finset ↥R, K.card ≤ (K.biUnion (fun j : ↥R => W j.1)).card := by
        intro K
        have hsub : K.image Subtype.val ⊆ R := by
          intro x hx
          obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
          exact y.2
        have h := hhall (K.image Subtype.val) hsub
        rwa [Finset.card_image_of_injective K Subtype.val_injective, Finset.image_biUnion] at h
      obtain ⟨φ, hφ_inj, hφ_mem⟩ :=
        (Finset.all_card_le_biUnion_card_iff_existsInjective' (fun j : ↥R => W j.1)).mp hhall'
      have hex_k : ∀ r : ↥R, ∃ k : Fin 3, (I r.1 k).1 = φ r := by
        intro r
        have hm := (Finset.mem_sdiff.mp (hφ_mem r)).1
        obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hm
        exact ⟨k, hk⟩
      choose kChoice hkChoice using hex_k
      let a : Fin n → Bool := fun v =>
        if hv : ∃ r : ↥R, φ r = v then
          (I (Classical.choose hv).1 (kChoice (Classical.choose hv))).2
        else
          a₀ v
      apply hS_unsat
      refine ⟨a, ?_⟩
      intro j hjS
      by_cases hjM : j ∈ M
      · obtain ⟨k, hk⟩ := ha₀ j hjM
        refine ⟨k, ?_⟩
        have hnot : ¬ ∃ r : ↥R, φ r = (I j k).1 := by
          rintro ⟨r, hr⟩
          have hnot_in_M : φ r ∉ varsOf I M := (Finset.mem_sdiff.mp (hφ_mem r)).2
          apply hnot_in_M
          rw [hr]
          exact Finset.mem_biUnion.mpr ⟨j, hjM, Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩⟩
        dsimp only [a]
        rw [dif_neg hnot]
        exact hk
      · have hjR : j ∈ R := Finset.mem_sdiff.mpr ⟨hjS, hjM⟩
        let r₀ : ↥R := ⟨j, hjR⟩
        refine ⟨kChoice r₀, ?_⟩
        have hv : ∃ r : ↥R, φ r = (I j (kChoice r₀)).1 := ⟨r₀, (hkChoice r₀).symm⟩
        have hch : Classical.choose hv = r₀ :=
          hφ_inj ((Classical.choose_spec hv).trans (hkChoice r₀))
        dsimp only [a]
        rw [dif_pos hv, hch]
    push Not at hnot_hall
    obtain ⟨K, hKR, hK_lt⟩ := hnot_hall
    have hMK_sub : M ∪ K ⊆ S := Finset.union_subset hM_sub (hKR.trans Finset.sdiff_subset)
    have hdisj : Disjoint M K :=
      Finset.disjoint_left.mpr (fun x hxM hxK => (Finset.mem_sdiff.mp (hKR hxK)).2 hxM)
    have hMK_card : (M ∪ K).card = M.card + K.card := Finset.card_union_of_disjoint hdisj
    have hvars_sub : varsOf I (M ∪ K) ⊆ varsOf I M ∪ K.biUnion W := by
      rw [varsOf_union]
      intro v hv
      rcases Finset.mem_union.mp hv with hvM | hvK
      · exact Finset.mem_union_left _ hvM
      · by_cases hvM : v ∈ varsOf I M
        · exact Finset.mem_union_left _ hvM
        · obtain ⟨j, hjK, hvj⟩ := Finset.mem_biUnion.mp hvK
          exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, hjK, Finset.mem_sdiff.mpr ⟨hvj, hvM⟩⟩)
    have hvars_card : (varsOf I (M ∪ K)).card ≤ (varsOf I M).card + (K.biUnion W).card :=
      (Finset.card_le_card hvars_sub).trans (Finset.card_union_le _ _)
    have hdefic_gt : defic M + 1 ≤ defic (M ∪ K) := by
      dsimp [defic]
      omega
    have hMK_eq_S : M ∪ K = S := by
      by_contra hne
      have hmem : M ∪ K ∈ proper :=
        Finset.mem_erase.mpr ⟨hne, Finset.mem_powerset.mpr hMK_sub⟩
      have hle := hM_max (M ∪ K) hmem
      omega
    have hS_defic : 1 ≤ defic S := by
      rw [← hMK_eq_S]
      omega
    dsimp [defic, U] at hS_defic ⊢
    omega
  -- Pure-literal elimination: every v ∈ U must occur with both polarities in S.
  refine ⟨S, hS_card2, hU_pos, Nat.le_pred_of_lt hU_lt, ?_⟩
  intro v hvU b
  by_contra hno_vb
  push Not at hno_vb
  obtain ⟨j₀, hj₀S, hv_j₀⟩ := Finset.mem_biUnion.mp hvU
  obtain ⟨k₀, _, hk₀⟩ := Finset.mem_image.mp hv_j₀
  have hj₀_lt : (S.erase j₀).card < S.card := Finset.card_erase_lt_of_mem hj₀S
  obtain ⟨a₁, ha₁⟩ := hmin (S.erase j₀) hj₀_lt
  let a' : Fin n → Bool := fun x => if x = v then !b else a₁ x
  apply hS_unsat
  refine ⟨a', ?_⟩
  intro j hjS
  by_cases hjj₀ : j = j₀
  · subst hjj₀
    refine ⟨k₀, ?_⟩
    have h2_ne : (I j k₀).2 ≠ b := by
      intro hb
      exact hno_vb j hjS k₀ (Prod.ext hk₀ hb)
    have h2_eq : (I j k₀).2 = !b := by
      cases hval : (I j k₀).2 <;> cases b <;> simp_all
    simp [a', hk₀, h2_eq]
  · obtain ⟨k, hk⟩ := ha₁ j (Finset.mem_erase.mpr ⟨hjj₀, hjS⟩)
    refine ⟨k, ?_⟩
    by_cases hxv : (I j k).1 = v
    · have h2_ne : (I j k).2 ≠ b := by
        intro hb
        exact hno_vb j hjS k (Prod.ext hxv hb)
      have h2_eq : (I j k).2 = !b := by
        cases hval : (I j k).2 <;> cases b <;> simp_all
      simp [a', hxv, h2_eq]
    · simp [a', hxv, hk]

/-- Number of surjective maps `Fin r → Fin k`. -/
noncomputable def surjCount (r k : ℕ) : ℕ :=
  (Finset.univ.filter (fun g : Fin r → Fin k => Function.Surjective g)).card

private lemma surjCount_zero_zero : surjCount 0 0 = 1 := by
  unfold surjCount
  have huniq : (Finset.univ : Finset (Fin 0 → Fin 0)).card = 1 := by simp
  have hall : Finset.univ.filter (fun g : Fin 0 → Fin 0 => Function.Surjective g) = Finset.univ := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    intro y
    exact y.elim0
  rw [hall, huniq]

private lemma surjCount_pos_zero {r : ℕ} (hr : 0 < r) : surjCount r 0 = 0 := by
  unfold surjCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro g _
  exact (g ⟨0, hr⟩).elim0

private def fiberLast {r k : ℕ} (g : Fin r → Fin (k + 1)) : Finset (Fin r) :=
  Finset.univ.filter (fun i => g i = Fin.last k)

private lemma mem_fiberLast_iff {r k : ℕ} {g : Fin r → Fin (k + 1)} {i : Fin r} :
    i ∈ fiberLast g ↔ g i = Fin.last k := by
  simp [fiberLast]

private lemma surjCount_succ_le (r k : ℕ) :
    surjCount r (k + 1) ≤ ∑ j ∈ Finset.Icc 1 r, r.choose j * surjCount (r - j) k := by
  let S_all : Finset (Fin r → Fin (k + 1)) :=
    Finset.univ.filter (fun g => Function.Surjective g)
  let nonempSets : Finset (Finset (Fin r)) :=
    Finset.univ.filter (fun F : Finset (Fin r) => F.Nonempty)
  have hmaps : ∀ g ∈ S_all, fiberLast g ∈ nonempSets := by
    intro g hg
    have hsurj : Function.Surjective g := (Finset.mem_filter.mp hg).2
    obtain ⟨i₀, hi₀⟩ := hsurj (Fin.last k)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i₀, mem_fiberLast_iff.mpr hi₀⟩⟩
  have hpart : S_all.card = ∑ F ∈ nonempSets, (S_all.filter (fun g => fiberLast g = F)).card :=
    Finset.card_eq_sum_card_fiberwise (fun g hg => hmaps g hg)
  have hfiber_le : ∀ F ∈ nonempSets,
      (S_all.filter (fun g => fiberLast g = F)).card ≤ surjCount (r - F.card) k := by
    intro F _
    let Fc : Finset (Fin r) := Finset.univ \ F
    have hFc_card : Fintype.card ↥Fc = Fintype.card (Fin (r - F.card)) := by
      rw [Fintype.card_coe, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
    let eF : Fin (r - F.card) ≃ ↥Fc := (Fintype.equivOfCardEq hFc_card).symm
    let SF := S_all.filter (fun g => fiberLast g = F)
    have hlt_k : ∀ g ∈ SF, ∀ u : Fin (r - F.card), (g (eF u).1).val < k := by
      intro g hg u
      have hfib : fiberLast g = F := (Finset.mem_filter.mp hg).2
      have hnotF : (eF u).1 ∉ F := (Finset.mem_sdiff.mp (eF u).2).2
      have hne_last : g (eF u).1 ≠ Fin.last k := by
        intro heq
        exact hnotF ((Finset.ext_iff.mp hfib (eF u).1).mp (mem_fiberLast_iff.mpr heq))
      have hle : (g (eF u).1).val ≤ k := Nat.lt_succ_iff.mp (g (eF u).1).isLt
      exact lt_of_le_of_ne hle (fun hv => hne_last (Fin.ext hv))
    by_cases hSF_emp : SF = ∅
    · change SF.card ≤ _
      simp [hSF_emp]
    · let mapSub : ↥SF → (Fin (r - F.card) → Fin k) := fun g u =>
        ⟨(g.1 (eF u).1).val, hlt_k g.1 g.2 u⟩
      have hmap_surj : ∀ g : ↥SF, Function.Surjective (mapSub g) := by
        intro g y
        have hsurj : Function.Surjective g.1 := (Finset.mem_filter.mp (Finset.mem_filter.mp g.2).1).2
        have hfib : fiberLast g.1 = F := (Finset.mem_filter.mp g.2).2
        obtain ⟨i, hi⟩ := hsurj y.castSucc
        have hi_notF : i ∉ F := by
          intro hiF
          have hi_fib : i ∈ fiberLast g.1 := by rwa [hfib]
          have hlast : g.1 i = Fin.last k := mem_fiberLast_iff.mp hi_fib
          have : (y.castSucc).val = (Fin.last k).val := congrArg Fin.val (hi.symm.trans hlast)
          simp at this
          exact ne_of_lt y.isLt this
        have hiFc : i ∈ Fc := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi_notF⟩
        refine ⟨eF.symm ⟨i, hiFc⟩, ?_⟩
        apply Fin.ext
        simp only [mapSub, eF.apply_symm_apply]
        exact congrArg Fin.val hi
      have hmap_inj : Function.Injective mapSub := by
        intro g₁ g₂ heq
        apply Subtype.ext
        funext i
        have hfib₁ : fiberLast g₁.1 = F := (Finset.mem_filter.mp g₁.2).2
        have hfib₂ : fiberLast g₂.1 = F := (Finset.mem_filter.mp g₂.2).2
        by_cases hiF : i ∈ F
        · have hi1 : i ∈ fiberLast g₁.1 := by rwa [hfib₁]
          have hi2 : i ∈ fiberLast g₂.1 := by rwa [hfib₂]
          exact (mem_fiberLast_iff.mp hi1).trans (mem_fiberLast_iff.mp hi2).symm
        · have hiFc : i ∈ Fc := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiF⟩
          have hu := congrFun heq (eF.symm ⟨i, hiFc⟩)
          have hval : (g₁.1 i).val = (g₂.1 i).val := by
            simpa [mapSub, eF.apply_symm_apply] using congrArg Fin.val hu
          exact Fin.ext hval
      let target := Finset.univ.filter (fun h : Fin (r - F.card) → Fin k => Function.Surjective h)
      have hmem_t : ∀ g : ↥SF, mapSub g ∈ target :=
        fun g => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmap_surj g⟩
      have hcard_le : (Finset.univ : Finset ↥SF).card ≤ target.card :=
        Finset.card_le_card_of_injOn mapSub (fun g _ => hmem_t g) (fun _ _ _ _ h => hmap_inj h)
      simpa [SF, target, surjCount] using hcard_le
  calc surjCount r (k + 1)
      = S_all.card := rfl
    _ = ∑ F ∈ nonempSets, (S_all.filter (fun g => fiberLast g = F)).card := hpart
    _ ≤ ∑ F ∈ nonempSets, surjCount (r - F.card) k := Finset.sum_le_sum hfiber_le
    _ = ∑ j ∈ Finset.Icc 1 r, ∑ F ∈ nonempSets.filter (fun F => F.card = j), surjCount (r - F.card) k := by
        refine (Finset.sum_fiberwise_of_maps_to ?_ _).symm
        intro F hF
        have hne : F.Nonempty := (Finset.mem_filter.mp hF).2
        have hle : F.card ≤ r := (Finset.card_le_univ F).trans_eq (Fintype.card_fin r)
        exact Finset.mem_Icc.mpr ⟨Finset.one_le_card.mpr hne, hle⟩
    _ = ∑ j ∈ Finset.Icc 1 r, r.choose j * surjCount (r - j) k := by
        refine Finset.sum_congr rfl (fun j hj => ?_)
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        have hfilter_eq : nonempSets.filter (fun F => F.card = j) =
            (Finset.univ : Finset (Fin r)).powersetCard j := by
          ext F
          simp only [nonempSets, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
            Finset.subset_univ]
          constructor
          · exact fun h => h.2
          · intro hcard
            exact ⟨Finset.card_pos.mp (by omega), hcard⟩
        rw [Finset.sum_congr rfl (fun F hF => by rw [(Finset.mem_filter.mp hF).2]),
          Finset.sum_const, hfilter_eq, Finset.card_powersetCard, Finset.card_univ,
          Fintype.card_fin, smul_eq_mul]

/-- Exponential generating bound `surjCount r k * x ^ r ≤ r! * (exp x - 1) ^ k`. -/
private lemma surjCount_mul_pow_le (r k : ℕ) {x : ℝ} (hx : 0 < x) :
    (surjCount r k : ℝ) * x ^ r ≤ (r.factorial : ℝ) * (Real.exp x - 1) ^ k := by
  induction k generalizing r with
  | zero =>
    rcases eq_or_ne r 0 with rfl | hr
    · simp [surjCount_zero_zero]
    · simp [surjCount_pos_zero (Nat.pos_of_ne_zero hr)]
  | succ k ih =>
    have hexp_pos : 0 ≤ Real.exp x - 1 := by linarith [Real.add_one_le_exp x]
    have hrec : (surjCount r (k + 1) : ℝ) ≤
        ∑ j ∈ Finset.Icc 1 r, (r.choose j : ℝ) * (surjCount (r - j) k : ℝ) := by
      exact_mod_cast surjCount_succ_le r k
    calc (surjCount r (k + 1) : ℝ) * x ^ r
        ≤ (∑ j ∈ Finset.Icc 1 r, (r.choose j : ℝ) * (surjCount (r - j) k : ℝ)) * x ^ r :=
          mul_le_mul_of_nonneg_right hrec (pow_nonneg hx.le r)
      _ = ∑ j ∈ Finset.Icc 1 r,
            (r.choose j : ℝ) * x ^ j * ((surjCount (r - j) k : ℝ) * x ^ (r - j)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun j hj => ?_)
          have hjr : j ≤ r := (Finset.mem_Icc.mp hj).2
          have hpow : x ^ r = x ^ j * x ^ (r - j) := by rw [← pow_add, Nat.add_sub_of_le hjr]
          rw [hpow]
          ring
      _ ≤ ∑ j ∈ Finset.Icc 1 r,
            (r.choose j : ℝ) * x ^ j * (((r - j).factorial : ℝ) * (Real.exp x - 1) ^ k) := by
          refine Finset.sum_le_sum (fun j _ => ?_)
          exact mul_le_mul_of_nonneg_left (ih (r - j)) (by positivity)
      _ = (r.factorial : ℝ) * (Real.exp x - 1) ^ k * (∑ j ∈ Finset.Icc 1 r, x ^ j / (j.factorial : ℝ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun j hj => ?_)
          have hjr : j ≤ r := (Finset.mem_Icc.mp hj).2
          have hch : (r.choose j : ℝ) * (j.factorial : ℝ) * ((r - j).factorial : ℝ) = (r.factorial : ℝ) := by
            exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjr
          have hjf_ne : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
          rw [← hch]
          field_simp [hjf_ne]
      _ ≤ (r.factorial : ℝ) * (Real.exp x - 1) ^ k * (Real.exp x - 1) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hsum_exp := Real.sum_le_exp_of_nonneg hx.le (r + 1)
          have hsplit : (∑ i ∈ Finset.range (r + 1), x ^ i / (i.factorial : ℝ)) =
              1 + ∑ j ∈ Finset.Icc 1 r, x ^ j / (j.factorial : ℝ) := by
            rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.zero_lt_succ r)]
            simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_self one_ne_zero]
            congr 1
          linarith
      _ = (r.factorial : ℝ) * (Real.exp x - 1) ^ (k + 1) := by ring

/-- Fiber cardinality bound for a fixed `(S, U)` witness pair. -/
private def WitnessFiber (m n : ℕ) (S : Finset (Fin m)) (U : Finset (Fin n)) : Finset (Inst m n) :=
  Finset.univ.filter (fun I : Inst m n =>
    (∀ j ∈ S, ∀ k : Fin 3, (I j k).1 ∈ U) ∧
    (∀ v ∈ U, ∀ b : Bool, ∃ j ∈ S, ∃ k : Fin 3, I j k = (v, b)))

private lemma witnessFiber_card_le (m n : ℕ) (S : Finset (Fin m)) (U : Finset (Fin n)) :
    (WitnessFiber m n S U).card ≤ surjCount (3 * S.card) (2 * U.card) * (2 * n) ^ (3 * (m - S.card)) := by
  let Sc : Finset (Fin m) := Finset.univ \ S
  have hDom_card : Fintype.card (↥S × Fin 3) = Fintype.card (Fin (3 * S.card)) := by
    simp [Fintype.card_prod, mul_comm]
  have hCod_card : Fintype.card (↥U × Bool) = Fintype.card (Fin (2 * U.card)) := by
    simp [Fintype.card_prod, mul_comm]
  let eDom : Fin (3 * S.card) ≃ ↥S × Fin 3 := (Fintype.equivOfCardEq hDom_card).symm
  let eCod : ↥U × Bool ≃ Fin (2 * U.card) := Fintype.equivOfCardEq hCod_card
  let WF := WitnessFiber m n S U
  by_cases hWF : WF = ∅
  · simp [WF, hWF]
  · let mapWF : ↥WF → (Fin (3 * S.card) → Fin (2 * U.card)) × (↥Sc → Fin 3 → Fin n × Bool) :=
      fun I =>
        (fun idx =>
          let p := eDom idx
          have hmemU : (I.1 p.1.1 p.2).1 ∈ U := (Finset.mem_filter.mp I.2).2.1 p.1.1 p.1.2 p.2
          eCod (⟨(I.1 p.1.1 p.2).1, hmemU⟩, (I.1 p.1.1 p.2).2),
         fun j k => I.1 j.1 k)
    have hmap_surj : ∀ I : ↥WF, Function.Surjective (mapWF I).1 := by
      intro I y
      rcases heq_y : eCod.symm y with ⟨⟨v, hvU⟩, b⟩
      have hex := (Finset.mem_filter.mp I.2).2.2 v hvU b
      obtain ⟨j, hjS, k, hjk⟩ := hex
      refine ⟨eDom.symm (⟨j, hjS⟩, k), ?_⟩
      simp only [mapWF, eDom.apply_symm_apply]
      have hpair : (⟨(I.1 j k).1, (Finset.mem_filter.mp I.2).2.1 j hjS k⟩, (I.1 j k).2) =
          ((⟨v, hvU⟩, b) : ↥U × Bool) :=
        Prod.ext (Subtype.ext (congrArg (fun q : Fin n × Bool => q.1) hjk))
          (congrArg (fun q : Fin n × Bool => q.2) hjk)
      rw [hpair, ← heq_y]
      exact eCod.apply_symm_apply y
    have hmap_inj : Function.Injective mapWF := by
      intro I₁ I₂ heq
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      apply Subtype.ext
      funext j k
      by_cases hjS : j ∈ S
      · have hidx := congrFun h1 (eDom.symm (⟨j, hjS⟩, k))
        simp only [mapWF, eDom.apply_symm_apply] at hidx
        have hcod := eCod.injective hidx
        have hfst : (I₁.1 j k).1 = (I₂.1 j k).1 := congrArg (fun q : ↥U × Bool => q.1.1) hcod
        have hsnd : (I₁.1 j k).2 = (I₂.1 j k).2 := congrArg (fun q : ↥U × Bool => q.2) hcod
        exact Prod.ext hfst hsnd
      · have hjSc : j ∈ Sc := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjS⟩
        exact congrFun (congrFun h2 ⟨j, hjSc⟩) k
    let SurjSet := Finset.univ.filter (fun g : Fin (3 * S.card) → Fin (2 * U.card) => Function.Surjective g)
    let Target := SurjSet ×ˢ (Finset.univ : Finset (↥Sc → Fin 3 → Fin n × Bool))
    have hmemT : ∀ I : ↥WF, mapWF I ∈ Target := fun I =>
      Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmap_surj I⟩, Finset.mem_univ _⟩
    have hle : (Finset.univ : Finset ↥WF).card ≤ Target.card :=
      Finset.card_le_card_of_injOn mapWF (fun I _ => hmemT I) (fun _ _ _ _ h => hmap_inj h)
    have hSc_card : Fintype.card (↥Sc → Fin 3 → Fin n × Bool) = (2 * n) ^ (3 * (m - S.card)) := by
      have hc : Fintype.card ↥Sc = m - S.card := by
        rw [Fintype.card_coe, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, hc]
      rw [mul_comm n 2, ← pow_mul, mul_comm 3 (m - S.card)]
    calc (WitnessFiber m n S U).card
        = (Finset.univ : Finset ↥WF).card := by simp [WF]
      _ ≤ Target.card := hle
      _ = SurjSet.card * Fintype.card (↥Sc → Fin 3 → Fin n × Bool) := by simp [Target, Finset.card_product]
      _ = surjCount (3 * S.card) (2 * U.card) * (2 * n) ^ (3 * (m - S.card)) := by rw [hSc_card]; rfl

/-- Union bound over all `(S, U)` witnesses for unsatisfiable instances. -/
private lemma unsat_card_le_double_sum (m n : ℕ) :
    (Finset.univ.filter (fun I : Inst m n => ¬ SatOn I Finset.univ)).card ≤
      ∑ s ∈ Finset.Icc 2 m, ∑ t ∈ Finset.Icc 1 (s - 1),
        m.choose s * n.choose t * (surjCount (3 * s) (2 * t) * (2 * n) ^ (3 * (m - s))) := by
  let Bad := Finset.univ.filter (fun I : Inst m n => ¬ SatOn I Finset.univ)
  let Cover := (Finset.Icc 2 m).biUnion (fun s =>
    ((Finset.univ : Finset (Fin m)).powersetCard s).biUnion (fun S =>
      (Finset.Icc 1 (s - 1)).biUnion (fun t =>
        ((Finset.univ : Finset (Fin n)).powersetCard t).biUnion (fun U =>
          WitnessFiber m n S U))))
  have hsub : Bad ⊆ Cover := by
    intro I hI
    have hunsat : ¬ SatOn I Finset.univ := (Finset.mem_filter.mp hI).2
    obtain ⟨S, hs2, ht1, hts, hpol⟩ := exists_min_unsat_witness I hunsat
    let U := varsOf I S
    have hsm : S.card ≤ m := (Finset.card_le_univ S).trans_eq (Fintype.card_fin m)
    refine Finset.mem_biUnion.mpr ⟨S.card, Finset.mem_Icc.mpr ⟨hs2, hsm⟩, ?_⟩
    refine Finset.mem_biUnion.mpr ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, rfl⟩, ?_⟩
    refine Finset.mem_biUnion.mpr ⟨U.card, Finset.mem_Icc.mpr ⟨ht1, hts⟩, ?_⟩
    refine Finset.mem_biUnion.mpr ⟨U, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ U, rfl⟩, ?_⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ I, ?_, hpol⟩
    intro j hjS k
    exact Finset.mem_biUnion.mpr ⟨j, hjS, Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩⟩
  calc Bad.card
      ≤ Cover.card := Finset.card_le_card hsub
    _ ≤ ∑ s ∈ Finset.Icc 2 m,
          ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard s,
            ∑ t ∈ Finset.Icc 1 (s - 1),
              ∑ U ∈ (Finset.univ : Finset (Fin n)).powersetCard t,
                (WitnessFiber m n S U).card := by
        refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun s _ => ?_)
        refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun S _ => ?_)
        refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun t _ => ?_)
        exact Finset.card_biUnion_le
    _ ≤ ∑ s ∈ Finset.Icc 2 m,
          ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard s,
            ∑ t ∈ Finset.Icc 1 (s - 1),
              ∑ U ∈ (Finset.univ : Finset (Fin n)).powersetCard t,
                (surjCount (3 * s) (2 * t) * (2 * n) ^ (3 * (m - s))) := by
        refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun S hS => ?_
        have hSc : S.card = s := (Finset.mem_powersetCard.mp hS).2
        refine Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun U hU => ?_
        have hUc : U.card = t := (Finset.mem_powersetCard.mp hU).2
        simpa [hSc, hUc] using witnessFiber_card_le m n S U
    _ = ∑ s ∈ Finset.Icc 2 m, ∑ t ∈ Finset.Icc 1 (s - 1),
          m.choose s * n.choose t * (surjCount (3 * s) (2 * t) * (2 * n) ^ (3 * (m - s))) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        simp only [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => by ring

/-! ### Elementary Exponential & Factorial Inequalities -/

private lemma exp_one_ge_lb : (2707 / 1000 : ℝ) ≤ Real.exp 1 := by
  have h1 : (129 / 128 : ℝ) ≤ Real.exp (1 / 128 : ℝ) := by
    linarith [Real.add_one_le_exp (1 / 128 : ℝ)]
  have h2 : (129 / 128 : ℝ) ^ 128 ≤ (Real.exp (1 / 128 : ℝ)) ^ 128 :=
    pow_le_pow_left₀ (by norm_num) h1 128
  rw [← Real.exp_nat_mul] at h2
  norm_num at h2
  linarith

private lemma exp_le_rat_pow {x : ℝ} (_hx0 : 0 ≤ x) (hx128 : x < 128) :
    Real.exp x ≤ (128 / (128 - x)) ^ 128 := by
  have hpos : 0 < 1 - x / 128 := by linarith
  have h1 : 1 - x / 128 ≤ Real.exp (-(x / 128)) := by
    linarith [Real.add_one_le_exp (-(x / 128))]
  rw [Real.exp_neg] at h1
  have h2 : Real.exp (x / 128) ≤ 128 / (128 - x) := by
    have hexp_pos : 0 < Real.exp (x / 128) := Real.exp_pos _
    have hmul : (1 - x / 128) * Real.exp (x / 128) ≤ 1 := by
      calc (1 - x / 128) * Real.exp (x / 128)
          ≤ (Real.exp (x / 128))⁻¹ * Real.exp (x / 128) :=
            mul_le_mul_of_nonneg_right h1 hexp_pos.le
        _ = 1 := inv_mul_cancel₀ hexp_pos.ne'
    have hsub_pos : 0 < 128 - x := by linarith
    rw [le_div_iff₀ hsub_pos]
    linarith
  have h3 : (Real.exp (x / 128)) ^ 128 ≤ (128 / (128 - x)) ^ 128 :=
    pow_le_pow_left₀ (Real.exp_pos _).le h2 128
  rw [← Real.exp_nat_mul] at h3
  have hmul_eq : (128 : ℕ) * (x / 128) = x := by push_cast; ring
  rwa [hmul_eq] at h3

private lemma exp_17_20_sub_one_le : Real.exp (17 / 20 : ℝ) - 1 ≤ (27 / 20 : ℝ) := by
  have h := exp_le_rat_pow (x := (17 / 20 : ℝ)) (by norm_num) (by norm_num)
  linarith [show (128 / (128 - (17 / 20 : ℝ))) ^ 128 ≤ (47 / 20 : ℝ) by norm_num]

private lemma exp_9_10_sub_one_le : Real.exp (9 / 10 : ℝ) - 1 ≤ (147 / 100 : ℝ) := by
  have h := exp_le_rat_pow (x := (9 / 10 : ℝ)) (by norm_num) (by norm_num)
  linarith [show (128 / (128 - (9 / 10 : ℝ))) ^ 128 ≤ (247 / 100 : ℝ) by norm_num]

private lemma exp_19_20_sub_one_le : Real.exp (19 / 20 : ℝ) - 1 ≤ (319 / 200 : ℝ) := by
  have h := exp_le_rat_pow (x := (19 / 20 : ℝ)) (by norm_num) (by norm_num)
  linarith [show (128 / (128 - (19 / 20 : ℝ))) ^ 128 ≤ (519 / 200 : ℝ) by norm_num]

private lemma exp_1_sub_one_le : Real.exp (1 : ℝ) - 1 ≤ (173 / 100 : ℝ) := by
  have h := exp_le_rat_pow (x := (1 : ℝ)) (by norm_num) (by norm_num)
  linarith [show (128 / (128 - (1 : ℝ))) ^ 128 ≤ (273 / 100 : ℝ) by norm_num]

private lemma exp_one_le_three : Real.exp 1 ≤ 3 := by linarith [exp_1_sub_one_le]

private lemma pow_le_factorial_mul_three_pow (k : ℕ) :
    (k : ℝ) ^ k ≤ (k.factorial : ℝ) * 3 ^ k := by
  suffices h : (k : ℝ) ^ k ≤ (k.factorial : ℝ) * (Real.exp 1) ^ k by
    exact h.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Real.exp_pos 1).le exp_one_le_three k) (by positivity))
  induction k with
  | zero => simp
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
      have h1 : (1 + 1 / (k : ℝ)) ^ k ≤ Real.exp 1 := by
        have hle : 1 + 1 / (k : ℝ) ≤ Real.exp (1 / (k : ℝ)) := by
          linarith [Real.add_one_le_exp (1 / (k : ℝ))]
        calc (1 + 1 / (k : ℝ)) ^ k
            ≤ (Real.exp (1 / (k : ℝ))) ^ k := pow_le_pow_left₀ (by positivity) hle k
          _ = Real.exp ((k : ℕ) * (1 / (k : ℝ))) := (Real.exp_nat_mul _ k).symm
          _ = Real.exp 1 := by rw [mul_one_div_cancel hk_pos.ne']
      have halg : ((k + 1 : ℕ) : ℝ) ^ (k + 1) =
          ((k : ℝ) + 1) * ((k : ℝ) ^ k * (1 + 1 / (k : ℝ)) ^ k) := by
        push_cast
        rw [pow_succ ((k : ℝ) + 1) k, ← mul_pow]
        have hmul : (k : ℝ) * (1 + 1 / (k : ℝ)) = (k : ℝ) + 1 := by field_simp [hk_pos.ne']
        rw [hmul, mul_comm]
      rw [halg]
      calc ((k : ℝ) + 1) * ((k : ℝ) ^ k * (1 + 1 / (k : ℝ)) ^ k)
          ≤ ((k : ℝ) + 1) * (((k.factorial : ℝ) * (Real.exp 1) ^ k) * Real.exp 1) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact mul_le_mul ih h1 (by positivity) (by positivity)
        _ = ((k + 1).factorial : ℝ) * (Real.exp 1) ^ (k + 1) := by
            rw [Nat.factorial_succ, pow_succ]
            push_cast
            ring

private lemma factorial_mul_exp_le (r : ℕ) (hr : 1 ≤ r) :
    (r.factorial : ℝ) * (Real.exp 1) ^ r ≤ Real.exp 1 * (r : ℝ) ^ (r + 1) := by
  induction r, hr using Nat.le_induction with
  | base => simp
  | succ r hr ih =>
    have hr_pos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
    have hstep : (r : ℝ) ^ (r + 1) * Real.exp 1 ≤ ((r : ℝ) + 1) ^ (r + 1) := by
      have h1 : (r : ℝ) / ((r : ℝ) + 1) ≤ Real.exp (-(1 / ((r : ℝ) + 1))) := by
        have heq : (r : ℝ) / ((r : ℝ) + 1) = 1 - 1 / ((r : ℝ) + 1) := by field_simp; ring
        rw [heq]
        linarith [Real.add_one_le_exp (-(1 / ((r : ℝ) + 1)))]
      have h2 : ((r : ℝ) / ((r : ℝ) + 1)) ^ (r + 1) ≤ (Real.exp (-(1 / ((r : ℝ) + 1)))) ^ (r + 1) :=
        pow_le_pow_left₀ (by positivity) h1 (r + 1)
      rw [← Real.exp_nat_mul] at h2
      have hmul_eq : ((r + 1 : ℕ) : ℝ) * -(1 / ((r : ℝ) + 1)) = -1 := by
        push_cast; field_simp
      rw [hmul_eq, Real.exp_neg, div_pow] at h2
      have hpow_pos : 0 < ((r : ℝ) + 1) ^ (r + 1) := pow_pos hr_pos (r + 1)
      have h3 : (r : ℝ) ^ (r + 1) ≤ (Real.exp 1)⁻¹ * ((r : ℝ) + 1) ^ (r + 1) :=
        (div_le_iff₀ hpow_pos).mp h2
      calc (r : ℝ) ^ (r + 1) * Real.exp 1
          ≤ (Real.exp 1)⁻¹ * ((r : ℝ) + 1) ^ (r + 1) * Real.exp 1 :=
            mul_le_mul_of_nonneg_right h3 (Real.exp_pos 1).le
        _ = (Real.exp 1)⁻¹ * Real.exp 1 * ((r : ℝ) + 1) ^ (r + 1) := by ring
        _ = ((r : ℝ) + 1) ^ (r + 1) := by rw [inv_mul_cancel₀ (Real.exp_pos 1).ne', one_mul]
    calc ((r + 1).factorial : ℝ) * (Real.exp 1) ^ (r + 1)
        = ((r + 1 : ℕ) : ℝ) * ((r.factorial : ℝ) * (Real.exp 1) ^ r) * Real.exp 1 := by
          rw [Nat.factorial_succ, pow_succ]; push_cast; ring
      _ ≤ ((r + 1 : ℕ) : ℝ) * (Real.exp 1 * (r : ℝ) ^ (r + 1)) * Real.exp 1 := by
          gcongr
      _ = Real.exp 1 * ((r + 1 : ℕ) : ℝ) * ((r : ℝ) ^ (r + 1) * Real.exp 1) := by ring
      _ ≤ Real.exp 1 * ((r + 1 : ℕ) : ℝ) * ((r : ℝ) + 1) ^ (r + 1) := by
          exact mul_le_mul_of_nonneg_left hstep (by positivity)
      _ = Real.exp 1 * ((r + 1 : ℕ) : ℝ) ^ (r + 2) := by
          push_cast; rw [pow_succ' ((r : ℝ) + 1) (r + 1)]; ring

private lemma choose_le_one_add_pow_div (m s : ℕ) (hs : s ≤ m) {u : ℝ} (hu : 0 < u) :
    (m.choose s : ℝ) ≤ (1 + u) ^ m / u ^ s := by
  rw [le_div_iff₀ (pow_pos hu s)]
  have hmem : s ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hs)
  have hpow : (1 + u) ^ m = ∑ i ∈ Finset.range (m + 1), u ^ i * 1 ^ (m - i) * (m.choose i : ℝ) := by
    rw [add_comm 1 u, add_pow]
  rw [hpow]
  calc (m.choose s : ℝ) * u ^ s
      = u ^ s * 1 ^ (m - s) * (m.choose s : ℝ) := by ring
    _ ≤ ∑ i ∈ Finset.range (m + 1), u ^ i * 1 ^ (m - i) * (m.choose i : ℝ) :=
      Finset.single_le_sum (f := fun i => u ^ i * 1 ^ (m - i) * (m.choose i : ℝ)) (fun i _ => by positivity) hmem

private lemma sum_choose_mul_pow_le (n s : ℕ) (hs1 : 1 ≤ s) {c w : ℝ}
    (hc : 0 ≤ c) (hw0 : 0 < w) (hw1 : w ≤ 1) :
    (∑ t ∈ Finset.Icc 1 (s - 1), (n.choose t : ℝ) * c ^ t) ≤ w * (1 + w * c) ^ n / w ^ s := by
  have hws : w * (1 + w * c) ^ n / w ^ s = (1 + w * c) ^ n / w ^ (s - 1) := by
    have hpow : w ^ s = w ^ (s - 1) * w := by
      rw [← pow_succ, Nat.sub_add_cancel hs1]
    rw [hpow]
    field_simp [hw0.ne']
  rw [hws, le_div_iff₀ (pow_pos hw0 (s - 1)), Finset.sum_mul]
  let S_le := (Finset.Icc 1 (s - 1)).filter (fun t => t ≤ n)
  have hsum_eq : (∑ t ∈ Finset.Icc 1 (s - 1), (n.choose t : ℝ) * c ^ t * w ^ (s - 1)) =
      ∑ t ∈ S_le, (n.choose t : ℝ) * c ^ t * w ^ (s - 1) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (s - 1)) (fun t => t ≤ n)]
    have hzero : ∑ t ∈ (Finset.Icc 1 (s - 1)).filter (fun t => ¬ t ≤ n),
        (n.choose t : ℝ) * c ^ t * w ^ (s - 1) = 0 := by
      refine Finset.sum_eq_zero (fun t ht => ?_)
      have hgt : n < t := not_le.mp (Finset.mem_filter.mp ht).2
      simp [Nat.choose_eq_zero_of_lt hgt]
    rw [hzero, add_zero]
  rw [hsum_eq]
  have hsub : S_le ⊆ Finset.range (n + 1) := by
    intro t ht
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp ht).2)
  calc ∑ t ∈ S_le, (n.choose t : ℝ) * c ^ t * w ^ (s - 1)
      ≤ ∑ t ∈ S_le, (w * c) ^ t * 1 ^ (n - t) * (n.choose t : ℝ) := by
        refine Finset.sum_le_sum (fun t ht => ?_)
        have hts : t ≤ s - 1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1).2
        have hw_le : w ^ (s - 1) ≤ w ^ t := by
          have hsplit : w ^ (s - 1) = w ^ t * w ^ (s - 1 - t) := by
            rw [← pow_add, Nat.add_sub_of_le hts]
          rw [hsplit]
          exact mul_le_of_le_one_right (pow_nonneg hw0.le t) (pow_le_one₀ hw0.le hw1)
        calc (n.choose t : ℝ) * c ^ t * w ^ (s - 1)
            ≤ (n.choose t : ℝ) * c ^ t * w ^ t :=
              mul_le_mul_of_nonneg_left hw_le (by positivity)
          _ = (w * c) ^ t * 1 ^ (n - t) * (n.choose t : ℝ) := by rw [mul_pow]; ring
    _ ≤ ∑ t ∈ Finset.range (n + 1), (w * c) ^ t * 1 ^ (n - t) * (n.choose t : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = (1 + w * c) ^ n := by rw [add_comm 1 (w * c), add_pow]

/-! ### Row Sum Bounds: Regime 1 (`96 * s ≤ 3 * n`) and Regime 2 (`3 * n < 96 * s ≤ 84 * n`) -/

noncomputable def rowSum (m n s : ℕ) : ℝ :=
  ∑ t ∈ Finset.Icc 1 (s - 1),
    (m.choose s : ℝ) * (n.choose t : ℝ) * ((surjCount (3 * s) (2 * t) : ℝ) / (2 * (n : ℝ)) ^ (3 * s))

private lemma pow_div_fact_mono {n : ℕ} {a b : ℕ} (hab : a ≤ b) (hbn : b ≤ n) :
    (n : ℝ) ^ a / (a.factorial : ℝ) ≤ (n : ℝ) ^ b / (b.factorial : ℝ) := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ k hak ih =>
    have hkn : k ≤ n := by omega
    have hstep : (n : ℝ) ^ k / (k.factorial : ℝ) ≤ (n : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
      have hk1_le : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hbn
      have hkf_pos : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
      have hk1f_pos : (0 : ℝ) < (k + 1).factorial := Nat.cast_pos.mpr (Nat.factorial_pos (k + 1))
      rw [div_le_div_iff₀ hkf_pos hk1f_pos, Nat.factorial_succ, pow_succ]
      push_cast
      have : (n : ℝ) ^ k * ((k : ℝ) + 1) * (k.factorial : ℝ) ≤
          (n : ℝ) ^ k * (n : ℝ) * (k.factorial : ℝ) := by gcongr
      linarith
    exact (ih hkn).trans hstep

private lemma s_cube_three_fourth_pow_le (s : ℕ) : (s : ℝ) ^ 3 * (3 / 4 : ℝ) ^ s ≤ 64 := by
  by_cases hs10 : s < 10
  · interval_cases s <;> norm_num
  · push Not at hs10
    induction s, hs10 using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have hk_pos : (0 : ℝ) < k := by positivity
      have hrat : ((k + 1 : ℕ) : ℝ) ^ 3 * (3 / 4 : ℝ) ≤ (k : ℝ) ^ 3 := by
        have hk10 : (10 : ℝ) ≤ k := by exact_mod_cast hk
        push_cast
        nlinarith [sq_nonneg ((k : ℝ) - 10)]
      calc ((k + 1 : ℕ) : ℝ) ^ 3 * (3 / 4 : ℝ) ^ (k + 1)
          = (((k + 1 : ℕ) : ℝ) ^ 3 * (3 / 4 : ℝ)) * (3 / 4 : ℝ) ^ k := by rw [pow_succ]; ring
        _ ≤ (k : ℝ) ^ 3 * (3 / 4 : ℝ) ^ k :=
            mul_le_mul_of_nonneg_right hrat (by positivity)
        _ ≤ 64 := ih

private lemma regime1_row_le {m n s : ℕ} (hn : 1 ≤ n) (hm_le_n : m ≤ n)
    (hs2 : 2 ≤ s) (hs32 : 96 * s ≤ 3 * n) :
    rowSum m n s ≤ (576 / (n : ℝ)) * (2 / 3 : ℝ) ^ s := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hs_pos : (0 : ℝ) < s := by positivity
  have hs_le_n : s ≤ n := by omega
  -- Bound C(m, s) ≤ n^s * 3^s / s^s
  have hcm : (m.choose s : ℝ) ≤ (n : ℝ) ^ s * 3 ^ s / (s : ℝ) ^ s := by
    have h1 : (m.choose s : ℝ) ≤ (m : ℝ) ^ s / (s.factorial : ℝ) := Nat.choose_le_pow_div s m
    have h2 : (m : ℝ) ^ s ≤ (n : ℝ) ^ s := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hm_le_n) s
    have h3 := pow_le_factorial_mul_three_pow s
    have hsf_pos : (0 : ℝ) < s.factorial := Nat.cast_pos.mpr (Nat.factorial_pos s)
    have hss_pos : (0 : ℝ) < (s : ℝ) ^ s := pow_pos hs_pos s
    calc (m.choose s : ℝ)
        ≤ (n : ℝ) ^ s / (s.factorial : ℝ) := h1.trans (div_le_div_of_nonneg_right h2 hsf_pos.le)
      _ ≤ (n : ℝ) ^ s * 3 ^ s / (s : ℝ) ^ s := by
          rw [div_le_div_iff₀ hsf_pos hss_pos]
          have : (n : ℝ) ^ s * (s : ℝ) ^ s ≤ (n : ℝ) ^ s * ((s.factorial : ℝ) * 3 ^ s) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
          linarith
  -- Bound (3s)! ≤ 9 * s * (27 / 8)^s * s^(3s)
  have h3sf : ((3 * s).factorial : ℝ) ≤ 9 * (s : ℝ) * (27 / 8 : ℝ) ^ s * (s : ℝ) ^ (3 * s) := by
    have h1 := factorial_mul_exp_le (3 * s) (by omega)
    have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [exp_one_ge_lb]
    have h2pow : (2 : ℝ) ^ (3 * s) ≤ (Real.exp 1) ^ (3 * s) :=
      pow_le_pow_left₀ (by norm_num) he2 (3 * s)
    have hmul : ((3 * s).factorial : ℝ) * (2 : ℝ) ^ (3 * s) ≤
        3 * ((3 * s : ℕ) : ℝ) ^ (3 * s + 1) := by
      calc ((3 * s).factorial : ℝ) * (2 : ℝ) ^ (3 * s)
          ≤ ((3 * s).factorial : ℝ) * (Real.exp 1) ^ (3 * s) :=
            mul_le_mul_of_nonneg_left h2pow (by positivity)
        _ ≤ Real.exp 1 * ((3 * s : ℕ) : ℝ) ^ (3 * s + 1) := h1
        _ ≤ 3 * ((3 * s : ℕ) : ℝ) ^ (3 * s + 1) :=
            mul_le_mul_of_nonneg_right exp_one_le_three (by positivity)
    have h8s : (2 : ℝ) ^ (3 * s) = 8 ^ s := by
      rw [pow_mul]; norm_num
    have h3spow : ((3 * s : ℕ) : ℝ) ^ (3 * s + 1) = 3 * (s : ℝ) * 27 ^ s * (s : ℝ) ^ (3 * s) := by
      push_cast
      rw [pow_succ, mul_pow, pow_mul 3 3 s]
      norm_num
      ring
    rw [h8s, h3spow] at hmul
    have h8pos : (0 : ℝ) < 8 ^ s := by positivity
    rw [div_pow]
    have : ((3 * s).factorial : ℝ) ≤ 3 * (3 * (s : ℝ) * 27 ^ s * (s : ℝ) ^ (3 * s)) / 8 ^ s :=
      (le_div_iff₀ h8pos).mpr hmul
    calc ((3 * s).factorial : ℝ)
        ≤ 3 * (3 * (s : ℝ) * 27 ^ s * (s : ℝ) ^ (3 * s)) / 8 ^ s := this
      _ = 9 * (s : ℝ) * (27 ^ s / 8 ^ s) * (s : ℝ) ^ (3 * s) := by ring
  -- Pointwise bound for each 1 ≤ t ≤ s - 1
  have hterm : ∀ t ∈ Finset.Icc 1 (s - 1),
      (m.choose s : ℝ) * (n.choose t : ℝ) *
        ((surjCount (3 * s) (2 * t) : ℝ) / (2 * (n : ℝ)) ^ (3 * s)) ≤
      (9 * (s : ℝ) ^ 2 / (n : ℝ)) * (1 / 2 : ℝ) ^ s := by
    intro t ht
    have hts1 : t ≤ s - 1 := (Finset.mem_Icc.mp ht).2
    have hcnt : (n.choose t : ℝ) ≤ (n : ℝ) ^ (s - 1) * (s : ℝ) * 3 ^ s / (s : ℝ) ^ s := by
      have h1 : (n.choose t : ℝ) ≤ (n : ℝ) ^ t / (t.factorial : ℝ) := Nat.choose_le_pow_div t n
      have h2 : (n : ℝ) ^ t / (t.factorial : ℝ) ≤ (n : ℝ) ^ (s - 1) / ((s - 1).factorial : ℝ) :=
        pow_div_fact_mono hts1 (by omega)
      have hs_fact : (s.factorial : ℝ) = (s : ℝ) * ((s - 1).factorial : ℝ) := by
        conv_lhs => rw [← Nat.succ_pred_eq_of_pos (by omega : 0 < s), Nat.factorial_succ]
        simp [Nat.sub_add_cancel (by omega : 1 ≤ s)]
      have h3 := pow_le_factorial_mul_three_pow s
      have hsm1_pos : (0 : ℝ) < (s - 1).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
      have hss_pos : (0 : ℝ) < (s : ℝ) ^ s := pow_pos hs_pos s
      calc (n.choose t : ℝ)
          ≤ (n : ℝ) ^ (s - 1) / ((s - 1).factorial : ℝ) := h1.trans h2
        _ ≤ (n : ℝ) ^ (s - 1) * (s : ℝ) * 3 ^ s / (s : ℝ) ^ s := by
            rw [div_le_div_iff₀ hsm1_pos hss_pos]
            have : (n : ℝ) ^ (s - 1) * (s : ℝ) ^ s ≤
                (n : ℝ) ^ (s - 1) * ((s : ℝ) * ((s - 1).factorial : ℝ) * 3 ^ s) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              rwa [← hs_fact]
            linarith
    have hsurj : (surjCount (3 * s) (2 * t) : ℝ) ≤ ((3 * s).factorial : ℝ) * 4 ^ s := by
      have h1 := surjCount_mul_pow_le (3 * s) (2 * t) (x := (1 : ℝ)) (by norm_num)
      simp only [one_pow, mul_one] at h1
      have hexp2 : Real.exp 1 - 1 ≤ 2 := by linarith [exp_1_sub_one_le]
      have hpow2 : (Real.exp 1 - 1) ^ (2 * t) ≤ (2 : ℝ) ^ (2 * s) := by
        calc (Real.exp 1 - 1) ^ (2 * t)
            ≤ (2 : ℝ) ^ (2 * t) := pow_le_pow_left₀ (by linarith [Real.add_one_le_exp 1]) hexp2 (2 * t)
          _ ≤ (2 : ℝ) ^ (2 * s) := pow_le_pow_right₀ (by norm_num) (by omega)
      have h24 : (2 : ℝ) ^ (2 * s) = 4 ^ s := by rw [pow_mul]; norm_num
      rw [h24] at hpow2
      exact h1.trans (mul_le_mul_of_nonneg_left hpow2 (by positivity))
    have hprod_le : (m.choose s : ℝ) * (n.choose t : ℝ) *
        ((surjCount (3 * s) (2 * t) : ℝ) / (2 * (n : ℝ)) ^ (3 * s)) ≤
        (9 * (s : ℝ) ^ 2 / (n : ℝ)) * (16 * (s : ℝ) / (n : ℝ)) ^ s := by
      have hsurj' : (surjCount (3 * s) (2 * t) : ℝ) ≤
          9 * (s : ℝ) * (27 / 8 : ℝ) ^ s * (s : ℝ) ^ (3 * s) * 4 ^ s :=
        hsurj.trans (mul_le_mul_of_nonneg_right h3sf (by positivity))
      calc (m.choose s : ℝ) * (n.choose t : ℝ) *
            ((surjCount (3 * s) (2 * t) : ℝ) / (2 * (n : ℝ)) ^ (3 * s))
          ≤ ((n : ℝ) ^ s * 3 ^ s / (s : ℝ) ^ s) *
              ((n : ℝ) ^ (s - 1) * (s : ℝ) * 3 ^ s / (s : ℝ) ^ s) *
              ((9 * (s : ℝ) * (27 / 8 : ℝ) ^ s * (s : ℝ) ^ (3 * s) * 4 ^ s) / (2 * (n : ℝ)) ^ (3 * s)) := by
            gcongr
        _ = (9 * (s : ℝ) ^ 2 / (n : ℝ)) * ((243 / 16 : ℝ) * (s : ℝ) / (n : ℝ)) ^ s := by
            have hn_sm1 : (n : ℝ) ^ (s - 1) = (n : ℝ) ^ s / (n : ℝ) := by
              rw [eq_div_iff hn_pos.ne', ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ s)]
            have hs_3s : (s : ℝ) ^ (3 * s) = (s : ℝ) ^ s * (s : ℝ) ^ s * (s : ℝ) ^ s := by
              rw [← pow_add, ← pow_add]; congr 1; omega
            have h2n_3s : (2 * (n : ℝ)) ^ (3 * s) = 8 ^ s * ((n : ℝ) ^ s * (n : ℝ) ^ s * (n : ℝ) ^ s) := by
              rw [mul_pow, pow_mul 2 3 s]
              have hn_3s : (n : ℝ) ^ (3 * s) = (n : ℝ) ^ s * (n : ℝ) ^ s * (n : ℝ) ^ s := by
                rw [← pow_add, ← pow_add]; congr 1; omega
              rw [hn_3s]
              norm_num
            have hrhs_pow : ((243 / 16 : ℝ) * (s : ℝ) / (n : ℝ)) ^ s =
                ((3 : ℝ) ^ s * 3 ^ s * (27 / 8 : ℝ) ^ s * 4 ^ s / 8 ^ s) * (s : ℝ) ^ s / (n : ℝ) ^ s := by
              rw [div_pow, mul_pow]
              congr 2
              rw [← mul_pow, ← mul_pow, ← mul_pow, ← div_pow]
              congr 1
              norm_num
            rw [hn_sm1, hs_3s, h2n_3s, hrhs_pow]
            have hss_ne : ((s : ℝ) ^ s) ≠ 0 := (pow_pos hs_pos s).ne'
            have hns_ne : ((n : ℝ) ^ s) ≠ 0 := (pow_pos hn_pos s).ne'
            have h8s_ne : ((8 : ℝ) ^ s) ≠ 0 := (pow_pos (by norm_num) s).ne'
            field_simp [hss_ne, hns_ne, hn_pos.ne', h8s_ne]
        _ ≤ (9 * (s : ℝ) ^ 2 / (n : ℝ)) * (16 * (s : ℝ) / (n : ℝ)) ^ s := by
            gcongr
            norm_num
    have h16_half : 16 * (s : ℝ) / (n : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ hn_pos]
      have hs_real : (96 : ℝ) * s ≤ 3 * n := by exact_mod_cast hs32
      linarith
    exact hprod_le.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) h16_half s) (by positivity))
  -- Sum over t ∈ Icc 1 (s - 1) (at most s terms) and apply s^3 * (3/4)^s ≤ 64.
  have hcard_Icc : ((Finset.Icc 1 (s - 1)).card : ℝ) ≤ s := by
    rw [Nat.card_Icc]
    exact_mod_cast (by omega : s - 1 + 1 - 1 ≤ s)
  calc rowSum m n s
      ≤ ∑ _t ∈ Finset.Icc 1 (s - 1), (9 * (s : ℝ) ^ 2 / (n : ℝ)) * (1 / 2 : ℝ) ^ s :=
        Finset.sum_le_sum hterm
    _ = ((Finset.Icc 1 (s - 1)).card : ℝ) * ((9 * (s : ℝ) ^ 2 / (n : ℝ)) * (1 / 2 : ℝ) ^ s) := by
        simp [Finset.sum_const]
    _ ≤ (s : ℝ) * ((9 * (s : ℝ) ^ 2 / (n : ℝ)) * (1 / 2 : ℝ) ^ s) :=
        mul_le_mul_of_nonneg_right hcard_Icc (by positivity)
    _ = (9 / (n : ℝ)) * ((s : ℝ) ^ 3 * (3 / 4 : ℝ) ^ s) * (2 / 3 : ℝ) ^ s := by
        have hhalf : (1 / 2 : ℝ) ^ s = (3 / 4 : ℝ) ^ s * (2 / 3 : ℝ) ^ s := by
          rw [← mul_pow]; norm_num
        rw [hhalf]; ring
    _ ≤ (9 / (n : ℝ)) * 64 * (2 / 3 : ℝ) ^ s := by
        gcongr
        exact s_cube_three_fourth_pow_le s
    _ = (576 / (n : ℝ)) * (2 / 3 : ℝ) ^ s := by ring

/-- Generic Regime-2 rational Chernoff cell bound on `p0 * n < 96 * s ≤ p1 * n`. -/
private lemma regime2_cell {m n s p0 p1 : ℕ} {u w x ex1 wc1 bs : ℝ}
    (hn : 1 ≤ n) (hm8 : 8 * m ≤ 7 * n) (hs_le_m : s ≤ m)
    (hp0 : p0 * n < 96 * s) (hp1 : 96 * s ≤ p1 * n)
    (hu : 0 < u) (hw0 : 0 < w) (hw1 : w ≤ 1) (hx : 0 < x)
    (hex1 : Real.exp x - 1 ≤ ex1)
    (hwc1 : 1 + w * ex1 ^ 2 ≤ wc1)
    (hbs_val : ((3 * ((p1 : ℝ) / 96)) / (2 * (2707 / 1000 : ℝ) * x)) ^ 3 / (u * w) ≤ bs)
    (hbs_lt1 : bs ≤ 1)
    (hC_max : (1 + u) ^ 84 * wc1 ^ 96 ≤ (10 : ℝ) ^ 170)
    (hR_le : (1 + u) ^ 84 * wc1 ^ 96 * bs ^ p0 ≤ (9 / 10 : ℝ)) :
    rowSum m n s ≤ 9 * (n : ℝ) * (10 : ℝ) ^ 170 * (9 / 10 : ℝ) ^ (n / 96) := by
  let q : ℕ := n / 96
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hs1 : 1 ≤ s := by omega
  have hexp_nonneg : 0 ≤ Real.exp x - 1 := by linarith [Real.add_one_le_exp x]
  have hex1_nonneg : 0 ≤ ex1 := hexp_nonneg.trans hex1
  have hbs_pos : 0 ≤ bs := le_trans (by positivity) hbs_val
  have hwc1_ge1 : 1 ≤ wc1 := le_trans (by linarith [mul_nonneg hw0.le (sq_nonneg ex1)]) hwc1
  -- Integer bounds relating m, n, s to q = n / 96
  have hn_q : n ≤ 96 * (q + 1) := by dsimp [q]; omega
  have hm_q : m ≤ 84 * (q + 1) := by dsimp [q] at *; omega
  have hp0_q : p0 * q ≤ s := by
    have hmul : 96 * (p0 * q) < 96 * s :=
      calc 96 * (p0 * q) = p0 * (96 * q) := by ring
        _ ≤ p0 * n := Nat.mul_le_mul_left p0 (Nat.mul_div_le n 96)
        _ < 96 * s := hp0
    omega
  have hs_le_n : s ≤ n := by omega
  -- Bound surjCount (3s) (2t) for all t
  have h3s_fact : ((3 * s).factorial : ℝ) ≤
      9 * (s : ℝ) * (3 * (s : ℝ) / (2707 / 1000 : ℝ)) ^ (3 * s) := by
    have h1 := factorial_mul_exp_le (3 * s) (by omega)
    have hpow_e : (2707 / 1000 : ℝ) ^ (3 * s) ≤ (Real.exp 1) ^ (3 * s) :=
      pow_le_pow_left₀ (by norm_num) exp_one_ge_lb (3 * s)
    have h2 : ((3 * s).factorial : ℝ) * (2707 / 1000 : ℝ) ^ (3 * s) ≤
        3 * ((3 * s : ℕ) : ℝ) ^ (3 * s + 1) := by
      calc ((3 * s).factorial : ℝ) * (2707 / 1000 : ℝ) ^ (3 * s)
          ≤ ((3 * s).factorial : ℝ) * (Real.exp 1) ^ (3 * s) :=
            mul_le_mul_of_nonneg_left hpow_e (by positivity)
        _ ≤ Real.exp 1 * ((3 * s : ℕ) : ℝ) ^ (3 * s + 1) := h1
        _ ≤ 3 * ((3 * s : ℕ) : ℝ) ^ (3 * s + 1) :=
            mul_le_mul_of_nonneg_right exp_one_le_three (by positivity)
    rw [div_pow]
    have hden_pos : (0 : ℝ) < (2707 / 1000 : ℝ) ^ (3 * s) := by positivity
    have h3 : ((3 * s).factorial : ℝ) ≤ 3 * ((3 * s : ℕ) : ℝ) ^ (3 * s + 1) / (2707 / 1000 : ℝ) ^ (3 * s) :=
      (le_div_iff₀ hden_pos).mpr h2
    refine h3.trans_eq ?_
    push_cast
    rw [pow_succ']
    ring
  have hrow_step1 : rowSum m n s ≤
      (m.choose s : ℝ) * (9 * (s : ℝ) *
        (3 * (s : ℝ) / (2 * (2707 / 1000 : ℝ) * x * (n : ℝ))) ^ (3 * s)) *
      (∑ t ∈ Finset.Icc 1 (s - 1), (n.choose t : ℝ) * (ex1 ^ 2) ^ t) := by
    unfold rowSum
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun t _ => ?_)
    have hsurj1 := surjCount_mul_pow_le (3 * s) (2 * t) hx
    have hex_pow : (Real.exp x - 1) ^ (2 * t) ≤ (ex1 ^ 2) ^ t := by
      rw [← pow_mul]
      exact pow_le_pow_left₀ hexp_nonneg hex1 (2 * t)
    have hsurj2 : (surjCount (3 * s) (2 * t) : ℝ) ≤
        ((3 * s).factorial : ℝ) * (ex1 ^ 2) ^ t / x ^ (3 * s) := by
      rw [le_div_iff₀ (pow_pos hx (3 * s))]
      exact hsurj1.trans (mul_le_mul_of_nonneg_left hex_pow (by positivity))
    calc (m.choose s : ℝ) * (n.choose t : ℝ) *
          ((surjCount (3 * s) (2 * t) : ℝ) / (2 * (n : ℝ)) ^ (3 * s))
        ≤ (m.choose s : ℝ) * (n.choose t : ℝ) *
          ((9 * (s : ℝ) * (3 * (s : ℝ) / (2707 / 1000 : ℝ)) ^ (3 * s) * (ex1 ^ 2) ^ t / x ^ (3 * s)) /
            (2 * (n : ℝ)) ^ (3 * s)) := by
          have hsurj3 : (surjCount (3 * s) (2 * t) : ℝ) ≤
              9 * (s : ℝ) * (3 * (s : ℝ) / (2707 / 1000 : ℝ)) ^ (3 * s) * (ex1 ^ 2) ^ t / x ^ (3 * s) :=
            hsurj2.trans (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right h3s_fact (by positivity)) (by positivity))
          exact mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right hsurj3 (by positivity)) (by positivity)
      _ = (m.choose s : ℝ) * (9 * (s : ℝ) *
            (3 * (s : ℝ) / (2 * (2707 / 1000 : ℝ) * x * (n : ℝ))) ^ (3 * s)) *
            ((n.choose t : ℝ) * (ex1 ^ 2) ^ t) := by
          rw [div_div, ← mul_pow]
          have hpow_div : (3 * (s : ℝ) / (2707 / 1000 : ℝ)) ^ (3 * s) / (x * (2 * (n : ℝ))) ^ (3 * s) =
              (3 * (s : ℝ) / (2 * (2707 / 1000 : ℝ) * x * (n : ℝ))) ^ (3 * s) := by
            rw [← div_pow, div_div]
            congr 2
            ring
          calc (m.choose s : ℝ) * (n.choose t : ℝ) *
                (9 * (s : ℝ) * (3 * (s : ℝ) / (2707 / 1000 : ℝ)) ^ (3 * s) * (ex1 ^ 2) ^ t /
                  (x * (2 * (n : ℝ))) ^ (3 * s))
              = (m.choose s : ℝ) * (n.choose t : ℝ) * (9 * (s : ℝ) * (ex1 ^ 2) ^ t) *
                  ((3 * (s : ℝ) / (2707 / 1000 : ℝ)) ^ (3 * s) / (x * (2 * (n : ℝ))) ^ (3 * s)) := by ring
            _ = _ := by rw [hpow_div]; ring
  have hcm := choose_le_one_add_pow_div m s hs_le_m hu
  have ht_sum := sum_choose_mul_pow_le n s hs1 (sq_nonneg ex1) hw0 hw1
  have hs_div_n : (s : ℝ) / (n : ℝ) ≤ (p1 : ℝ) / 96 := by
    rw [div_le_div_iff₀ hn_pos (by norm_num)]
    have hp1_r : (96 : ℝ) * s ≤ p1 * n := by exact_mod_cast hp1
    linarith
  have hbase_le_bs :
      (3 * (s : ℝ) / (2 * (2707 / 1000 : ℝ) * x * (n : ℝ))) ^ 3 / (u * w) ≤ bs := by
    have hlin : 3 * (s : ℝ) / (2 * (2707 / 1000 : ℝ) * x * (n : ℝ)) ≤
        (3 * ((p1 : ℝ) / 96)) / (2 * (2707 / 1000 : ℝ) * x) := by
      have heq : 3 * (s : ℝ) / (2 * (2707 / 1000 : ℝ) * x * (n : ℝ)) =
          (3 * ((s : ℝ) / (n : ℝ))) / (2 * (2707 / 1000 : ℝ) * x) := by ring
      rw [heq]
      gcongr
    exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hlin 3) (by positivity)).trans hbs_val
  have hu_pow_le : (1 + u) ^ m ≤ (1 + u) ^ 84 * ((1 + u) ^ 84) ^ q := by
    calc (1 + u) ^ m
        ≤ (1 + u) ^ (84 * (q + 1)) := pow_le_pow_right₀ (by linarith) hm_q
      _ = (1 + u) ^ 84 * ((1 + u) ^ 84) ^ q := by
          rw [mul_add, mul_one, pow_add, pow_mul, mul_comm]
  have hwc_pow_le : (1 + w * ex1 ^ 2) ^ n ≤ wc1 ^ 96 * (wc1 ^ 96) ^ q := by
    calc (1 + w * ex1 ^ 2) ^ n
        ≤ wc1 ^ n := pow_le_pow_left₀ (by positivity) hwc1 n
      _ ≤ wc1 ^ (96 * (q + 1)) := pow_le_pow_right₀ hwc1_ge1 hn_q
      _ = wc1 ^ 96 * (wc1 ^ 96) ^ q := by
          rw [mul_add, mul_one, pow_add, pow_mul, mul_comm]
  have hbs_pow_le : bs ^ s ≤ (bs ^ p0) ^ q := by
    rw [← pow_mul]
    exact pow_le_pow_of_le_one hbs_pos hbs_lt1 hp0_q
  have halg_step : ∀ α : ℝ,
      ((1 + u) ^ m / u ^ s) * (9 * (s : ℝ) * α ^ (3 * s)) * (w * (1 + w * ex1 ^ 2) ^ n / w ^ s) =
      9 * (s : ℝ) * w * (1 + u) ^ m * (1 + w * ex1 ^ 2) ^ n * (α ^ 3 / (u * w)) ^ s := by
    intro α
    rw [pow_mul α 3 s, div_pow, mul_pow]
    have hus_ne : (u ^ s) ≠ 0 := (pow_pos hu s).ne'
    have hws_ne : (w ^ s) ≠ 0 := (pow_pos hw0 s).ne'
    field_simp [hus_ne, hws_ne]
  calc rowSum m n s
      ≤ ((1 + u) ^ m / u ^ s) *
          (9 * (s : ℝ) * (3 * (s : ℝ) / (2 * (2707 / 1000 : ℝ) * x * (n : ℝ))) ^ (3 * s)) *
          (w * (1 + w * ex1 ^ 2) ^ n / w ^ s) := by
        refine hrow_step1.trans ?_
        gcongr
    _ = 9 * (s : ℝ) * w * (1 + u) ^ m * (1 + w * ex1 ^ 2) ^ n *
          ((3 * (s : ℝ) / (2 * (2707 / 1000 : ℝ) * x * (n : ℝ))) ^ 3 / (u * w)) ^ s :=
        halg_step (3 * (s : ℝ) / (2 * (2707 / 1000 : ℝ) * x * (n : ℝ)))
    _ ≤ 9 * (n : ℝ) * 1 * ((1 + u) ^ 84 * ((1 + u) ^ 84) ^ q) * (wc1 ^ 96 * (wc1 ^ 96) ^ q) *
          (bs ^ p0) ^ q := by
        have hs_real : (s : ℝ) ≤ n := by exact_mod_cast hs_le_n
        have hbs_s : ((3 * (s : ℝ) / (2 * (2707 / 1000 : ℝ) * x * (n : ℝ))) ^ 3 / (u * w)) ^ s ≤
            (bs ^ p0) ^ q :=
          (pow_le_pow_left₀ (by positivity) hbase_le_bs s).trans hbs_pow_le
        gcongr
    _ = 9 * (n : ℝ) * ((1 + u) ^ 84 * wc1 ^ 96) * ((1 + u) ^ 84 * wc1 ^ 96 * bs ^ p0) ^ q := by
        rw [mul_pow, mul_pow]
        ring
    _ ≤ 9 * (n : ℝ) * (10 : ℝ) ^ 170 * (9 / 10 : ℝ) ^ q := by
        have hR_nn : 0 ≤ (1 + u) ^ 84 * wc1 ^ 96 * bs ^ p0 :=
          mul_nonneg (mul_nonneg (pow_nonneg (by linarith) 84) (pow_nonneg (by linarith) 96))
            (pow_nonneg hbs_pos p0)
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left hC_max (by positivity))
          (pow_le_pow_left₀ hR_nn hR_le q)
          (pow_nonneg hR_nn q)
          (by positivity)

/-- Dispatch across all 24 rational cells covering `3 * n < 96 * s ≤ 84 * n`. -/
private lemma regime2_row_le {m n s : ℕ} (hn : 1 ≤ n) (hm8 : 8 * m ≤ 7 * n)
    (hs_le_m : s ≤ m) (hs3 : 3 * n < 96 * s) :
    rowSum m n s ≤ 9 * (n : ℝ) * (10 : ℝ) ^ 170 * (9 / 10 : ℝ) ^ (n / 96) := by
  have hs84 : 96 * s ≤ 84 * n := by omega
  if hc0 : 96 * s ≤ 6 * n then
    exact regime2_cell (n := n) (m := m) (s := s) (p0 := 3) (p1 := 6)
      (u := (1 / 25 : ℝ)) (w := (1 / 50 : ℝ)) (x := (17 / 20 : ℝ)) (ex1 := (27 / 20 : ℝ))
      (wc1 := (519 / 500 : ℝ)) (bs := (847 / 10000 : ℝ))
      hn hm8 hs_le_m hs3 hc0
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) exp_17_20_sub_one_le
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  else if hc1 : 96 * s ≤ 10 * n then
    exact regime2_cell (n := n) (m := m) (s := s) (p0 := 6) (p1 := 10)
      (u := (1 / 10 : ℝ)) (w := (1 / 25 : ℝ)) (x := (17 / 20 : ℝ)) (ex1 := (27 / 20 : ℝ))
      (wc1 := (537 / 500 : ℝ)) (bs := (49 / 625 : ℝ))
      hn hm8 hs_le_m (Nat.lt_of_not_le hc0) hc1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) exp_17_20_sub_one_le
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  else if hc2 : 96 * s ≤ 14 * n then
    exact regime2_cell (n := n) (m := m) (s := s) (p0 := 10) (p1 := 14)
      (u := (3 / 20 : ℝ)) (w := (1 / 20 : ℝ)) (x := (9 / 10 : ℝ)) (ex1 := (147 / 100 : ℝ))
      (wc1 := (111 / 100 : ℝ)) (bs := (967 / 10000 : ℝ))
      hn hm8 hs_le_m (Nat.lt_of_not_le hc1) hc2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) exp_9_10_sub_one_le
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  else if hc3 : 96 * s ≤ 18 * n then
    exact regime2_cell (n := n) (m := m) (s := s) (p0 := 14) (p1 := 18)
      (u := (6 / 25 : ℝ)) (w := (2 / 25 : ℝ)) (x := (9 / 10 : ℝ)) (ex1 := (147 / 100 : ℝ))
      (wc1 := (587 / 500 : ℝ)) (bs := (803 / 10000 : ℝ))
      hn hm8 hs_le_m (Nat.lt_of_not_le hc2) hc3
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) exp_9_10_sub_one_le
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  else if hc4 : 96 * s ≤ 22 * n then
    exact regime2_cell (n := n) (m := m) (s := s) (p0 := 18) (p1 := 22)
      (u := (3 / 10 : ℝ)) (w := (1 / 10 : ℝ)) (x := (9 / 10 : ℝ)) (ex1 := (147 / 100 : ℝ))
      (wc1 := (609 / 500 : ℝ)) (bs := (469 / 5000 : ℝ))
      hn hm8 hs_le_m (Nat.lt_of_not_le hc3) hc4
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) exp_9_10_sub_one_le
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  else if hc5 : 96 * s ≤ 26 * n then
    exact regime2_cell (n := n) (m := m) (s := s) (p0 := 22) (p1 := 26)
      (u := (2 / 5 : ℝ)) (w := (3 / 25 : ℝ)) (x := (19 / 20 : ℝ)) (ex1 := (319 / 200 : ℝ))
      (wc1 := (1307 / 1000 : ℝ)) (bs := (823 / 10000 : ℝ))
      hn hm8 hs_le_m (Nat.lt_of_not_le hc4) hc5
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) exp_19_20_sub_one_le
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  else if hc6 : 96 * s ≤ 30 * n then
    exact regime2_cell (n := n) (m := m) (s := s) (p0 := 26) (p1 := 30)
      (u := (1 / 2 : ℝ)) (w := (3 / 20 : ℝ)) (x := (19 / 20 : ℝ)) (ex1 := (319 / 200 : ℝ))
      (wc1 := (1383 / 1000 : ℝ)) (bs := (809 / 10000 : ℝ))
      hn hm8 hs_le_m (Nat.lt_of_not_le hc5) hc6
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) exp_19_20_sub_one_le
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  else if hc7 : 96 * s ≤ 33 * n then
    exact regime2_cell (n := n) (m := m) (s := s) (p0 := 30) (p1 := 33)
      (u := (3 / 5 : ℝ)) (w := (11 / 50 : ℝ)) (x := (9 / 10 : ℝ)) (ex1 := (147 / 100 : ℝ))
      (wc1 := (1477 / 1000 : ℝ)) (bs := (9 / 125 : ℝ))
      hn hm8 hs_le_m (Nat.lt_of_not_le hc6) hc7
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) exp_9_10_sub_one_le
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  else if hc8 : 96 * s ≤ 36 * n then
    exact regime2_cell (n := n) (m := m) (s := s) (p0 := 33) (p1 := 36)
      (u := (17 / 25 : ℝ)) (w := (6 / 25 : ℝ)) (x := (9 / 10 : ℝ)) (ex1 := (147 / 100 : ℝ))
      (wc1 := (38 / 25 : ℝ)) (bs := (189 / 2500 : ℝ))
      hn hm8 hs_le_m (Nat.lt_of_not_le hc7) hc8
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) exp_9_10_sub_one_le
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  else if hc9 : 96 * s ≤ 39 * n then
    exact regime2_cell (n := n) (m := m) (s := s) (p0 := 36) (p1 := 39)
      (u := (4 / 5 : ℝ)) (w := (7 / 25 : ℝ)) (x := (9 / 10 : ℝ)) (ex1 := (147 / 100 : ℝ))
      (wc1 := (1607 / 1000 : ℝ)) (bs := (7 / 100 : ℝ))
      hn hm8 hs_le_m (Nat.lt_of_not_le hc8) hc9
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) exp_9_10_sub_one_le
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  else if hc10 : 96 * s ≤ 42 * n then
    exact regime2_cell (n := n) (m := m) (s := s) (p0 := 39) (p1 := 42)
      (u := (23 / 25 : ℝ)) (w := (8 / 25 : ℝ)) (x := (9 / 10 : ℝ)) (ex1 := (147 / 100 : ℝ))
      (wc1 := (1693 / 1000 : ℝ)) (bs := (133 / 2000 : ℝ))
      hn hm8 hs_le_m (Nat.lt_of_not_le hc9) hc10
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) exp_9_10_sub_one_le
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  else if hc11 : 96 * s ≤ 44 * n then
    exact regime2_cell (n := n) (m := m) (s := s) (p0 := 42) (p1 := 44)
      (u := (26 / 25 : ℝ)) (w := (9 / 25 : ℝ)) (x := (9 / 10 : ℝ)) (ex1 := (147 / 100 : ℝ))
      (wc1 := (1779 / 1000 : ℝ)) (bs := (301 / 5000 : ℝ))
      hn hm8 hs_le_m (Nat.lt_of_not_le hc10) hc11
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) exp_9_10_sub_one_le
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  else if hc12 : 96 * s ≤ 46 * n then
    exact regime2_cell (n := n) (m := m) (s := s) (p0 := 44) (p1 := 46)
      (u := (23 / 20 : ℝ)) (w := (2 / 5 : ℝ)) (x := (9 / 10 : ℝ)) (ex1 := (147 / 100 : ℝ))
      (wc1 := (933 / 500 : ℝ)) (bs := (7 / 125 : ℝ))
      hn hm8 hs_le_m (Nat.lt_of_not_le hc11) hc12
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) exp_9_10_sub_one_le
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  else if hc13 : 96 * s ≤ 48 * n then
    exact regime2_cell (n := n) (m := m) (s := s) (p0 := 46) (p1 := 48)
      (u := (5 / 4 : ℝ)) (w := (11 / 25 : ℝ)) (x := (9 / 10 : ℝ)) (ex1 := (147 / 100 : ℝ))
      (wc1 := (244 / 125 : ℝ)) (bs := (133 / 2500 : ℝ))
      hn hm8 hs_le_m (Nat.lt_of_not_le hc12) hc13
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) exp_9_10_sub_one_le
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  else if hc14 : 96 * s ≤ 50 * n then
    exact regime2_cell (n := n) (m := m) (s := s) (p0 := 48) (p1 := 50)
      (u := (7 / 5 : ℝ)) (w := (12 / 25 : ℝ)) (x := (9 / 10 : ℝ)) (ex1 := (147 / 100 : ℝ))
      (wc1 := (2039 / 1000 : ℝ)) (bs := (123 / 2500 : ℝ))
      hn hm8 hs_le_m (Nat.lt_of_not_le hc13) hc14
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) exp_9_10_sub_one_le
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  else if hc15 : 96 * s ≤ 52 * n then
    exact regime2_cell (n := n) (m := m) (s := s) (p0 := 50) (p1 := 52)
      (u := (77 / 50 : ℝ)) (w := (1 / 2 : ℝ)) (x := (9 / 10 : ℝ)) (ex1 := (147 / 100 : ℝ))
      (wc1 := (1041 / 500 : ℝ)) (bs := (483 / 10000 : ℝ))
      hn hm8 hs_le_m (Nat.lt_of_not_le hc14) hc15
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) exp_9_10_sub_one_le
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  else if hc16 : 96 * s ≤ 54 * n then
    exact regime2_cell (n := n) (m := m) (s := s) (p0 := 52) (p1 := 54)
      (u := (17 / 10 : ℝ)) (w := (14 / 25 : ℝ)) (x := (9 / 10 : ℝ)) (ex1 := (147 / 100 : ℝ))
      (wc1 := (553 / 250 : ℝ)) (bs := (219 / 5000 : ℝ))
      hn hm8 hs_le_m (Nat.lt_of_not_le hc15) hc16
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) exp_9_10_sub_one_le
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  else if hc17 : 96 * s ≤ 56 * n then
    exact regime2_cell (n := n) (m := m) (s := s) (p0 := 54) (p1 := 56)
      (u := (37 / 20 : ℝ)) (w := (3 / 5 : ℝ)) (x := (9 / 10 : ℝ)) (ex1 := (147 / 100 : ℝ))
      (wc1 := (1149 / 500 : ℝ)) (bs := (419 / 10000 : ℝ))
      hn hm8 hs_le_m (Nat.lt_of_not_le hc16) hc17
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) exp_9_10_sub_one_le
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  else if hc18 : 96 * s ≤ 59 * n then
    exact regime2_cell (n := n) (m := m) (s := s) (p0 := 56) (p1 := 59)
      (u := (21 / 10 : ℝ)) (w := (2 / 3 : ℝ)) (x := (9 / 10 : ℝ)) (ex1 := (147 / 100 : ℝ))
      (wc1 := (1221 / 500 : ℝ)) (bs := (97 / 2500 : ℝ))
      hn hm8 hs_le_m (Nat.lt_of_not_le hc17) hc18
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) exp_9_10_sub_one_le
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  else if hc19 : 96 * s ≤ 62 * n then
    exact regime2_cell (n := n) (m := m) (s := s) (p0 := 59) (p1 := 62)
      (u := (5 / 2 : ℝ)) (w := (19 / 25 : ℝ)) (x := (9 / 10 : ℝ)) (ex1 := (147 / 100 : ℝ))
      (wc1 := (661 / 250 : ℝ)) (bs := (83 / 2500 : ℝ))
      hn hm8 hs_le_m (Nat.lt_of_not_le hc18) hc19
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) exp_9_10_sub_one_le
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  else if hc20 : 96 * s ≤ 66 * n then
    exact regime2_cell (n := n) (m := m) (s := s) (p0 := 62) (p1 := 66)
      (u := (31 / 10 : ℝ)) (w := (9 / 10 : ℝ)) (x := (9 / 10 : ℝ)) (ex1 := (147 / 100 : ℝ))
      (wc1 := (1473 / 500 : ℝ)) (bs := (273 / 10000 : ℝ))
      hn hm8 hs_le_m (Nat.lt_of_not_le hc19) hc20
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) exp_9_10_sub_one_le
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  else if hc21 : 96 * s ≤ 71 * n then
    exact regime2_cell (n := n) (m := m) (s := s) (p0 := 66) (p1 := 71)
      (u := (17 / 4 : ℝ)) (w := (1 : ℝ)) (x := (9 / 10 : ℝ)) (ex1 := (147 / 100 : ℝ))
      (wc1 := (1581 / 500 : ℝ)) (bs := (14 / 625 : ℝ))
      hn hm8 hs_le_m (Nat.lt_of_not_le hc20) hc21
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) exp_9_10_sub_one_le
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  else if hc22 : 96 * s ≤ 77 * n then
    exact regime2_cell (n := n) (m := m) (s := s) (p0 := 71) (p1 := 77)
      (u := (7 : ℝ)) (w := (1 : ℝ)) (x := (19 / 20 : ℝ)) (ex1 := (319 / 200 : ℝ))
      (wc1 := (1773 / 500 : ℝ)) (bs := (37 / 2500 : ℝ))
      hn hm8 hs_le_m (Nat.lt_of_not_le hc21) hc22
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) exp_19_20_sub_one_le
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  else
    exact regime2_cell (n := n) (m := m) (s := s) (p0 := 77) (p1 := 84)
      (u := (20 : ℝ)) (w := (1 : ℝ)) (x := (1 : ℝ)) (ex1 := (173 / 100 : ℝ))
      (wc1 := (1997 / 500 : ℝ)) (bs := (29 / 5000 : ℝ))
      hn hm8 hs_le_m (Nat.lt_of_not_le hc22) hs84
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) exp_1_sub_one_le
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-! ### Final Tail Summation for `n ≥ 460800` -/

private lemma sum_two_thirds_pow_le (M : ℕ) :
    (∑ s ∈ Finset.Icc 2 M, (2 / 3 : ℝ) ^ s) ≤ (4 / 3 : ℝ) := by
  have htel : ∀ k : ℕ, (∑ s ∈ Finset.range k, (2 / 3 : ℝ) ^ (s + 2)) =
      (4 / 3 : ℝ) - (4 / 3 : ℝ) * (2 / 3 : ℝ) ^ k := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  by_cases hM : M < 2
  · have hemp : Finset.Icc 2 M = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp]; norm_num
  · have hbij : (∑ s ∈ Finset.Icc 2 M, (2 / 3 : ℝ) ^ s) =
        ∑ i ∈ Finset.range (M - 1), (2 / 3 : ℝ) ^ (i + 2) := by
      refine Finset.sum_bij (fun s _ => s - 2) ?_ ?_ ?_ ?_
      · intro s hs
        have := Finset.mem_Icc.mp hs
        exact Finset.mem_range.mpr (by omega)
      · intro s₁ hs₁ s₂ hs₂ heq
        have := Finset.mem_Icc.mp hs₁
        have := Finset.mem_Icc.mp hs₂
        omega
      · intro i hi
        have := Finset.mem_range.mp hi
        exact ⟨i + 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro s hs
        have := Finset.mem_Icc.mp hs
        congr 1
        omega
    rw [hbij, htel (M - 1)]
    have hnonneg : 0 ≤ (4 / 3 : ℝ) * (2 / 3 : ℝ) ^ (M - 1) := by positivity
    linarith

private lemma tail_exp_small {n : ℕ} (hn : 460800 ≤ n) :
    9 * (n : ℝ) ^ 2 * (10 : ℝ) ^ 170 * (9 / 10 : ℝ) ^ (n / 96) ≤ (1 / 10 : ℝ) := by
  let q := n / 96
  have hq_ge : 4800 ≤ q := by dsimp [q]; omega
  have hn_le : (n : ℝ) ≤ 96 * ((q : ℝ) + 1) := by
    have : n ≤ 96 * (q + 1) := by dsimp [q]; omega
    exact_mod_cast this
  -- Prove by induction on r ≥ 4800 that (r + 1)^2 * (9 / 10)^r ≤ (4801)^2 * (9 / 10)^4800
  have hq_decay_gen : ∀ r : ℕ, 4800 ≤ r →
      ((r : ℝ) + 1) ^ 2 * (9 / 10 : ℝ) ^ r ≤ (4801 : ℝ) ^ 2 * (9 / 10 : ℝ) ^ 4800 := by
    intro r hr
    induction r, hr using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have hk_step : (((k + 1 : ℕ) : ℝ) + 1) ^ 2 * (9 / 10 : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by
        have hk4800 : (4800 : ℝ) ≤ k := by exact_mod_cast hk
        push_cast
        nlinarith [sq_nonneg ((k : ℝ) - 4800)]
      calc (((k + 1 : ℕ) : ℝ) + 1) ^ 2 * (9 / 10 : ℝ) ^ (k + 1)
          = ((((k + 1 : ℕ) : ℝ) + 1) ^ 2 * (9 / 10 : ℝ)) * (9 / 10 : ℝ) ^ k := by
            rw [pow_succ]; ring
        _ ≤ ((k : ℝ) + 1) ^ 2 * (9 / 10 : ℝ) ^ k :=
            mul_le_mul_of_nonneg_right hk_step (by positivity)
        _ ≤ (4801 : ℝ) ^ 2 * (9 / 10 : ℝ) ^ 4800 := ih
  have hq_decay := hq_decay_gen q hq_ge
  -- Bound (9 / 10)^4800 = ((9 / 10)^60)^80 ≤ (1 / 500)^80
  have h60 : (9 / 10 : ℝ) ^ 60 ≤ (1 / 500 : ℝ) := by norm_num
  have h4800 : (9 / 10 : ℝ) ^ 4800 ≤ (1 / 500 : ℝ) ^ 80 := by
    rw [show (4800 : ℕ) = 60 * 80 by norm_num, pow_mul]
    exact pow_le_pow_left₀ (by norm_num) h60 80
  calc 9 * (n : ℝ) ^ 2 * (10 : ℝ) ^ 170 * (9 / 10 : ℝ) ^ q
      = 9 * (10 : ℝ) ^ 170 * ((n : ℝ) ^ 2 * (9 / 10 : ℝ) ^ q) := by ring
    _ ≤ 9 * (10 : ℝ) ^ 170 * ((96 * ((q : ℝ) + 1)) ^ 2 * (9 / 10 : ℝ) ^ q) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg n) hn_le 2) (by positivity))
          (by positivity)
    _ = 9 * 96 ^ 2 * (10 : ℝ) ^ 170 * (((q : ℝ) + 1) ^ 2 * (9 / 10 : ℝ) ^ q) := by ring
    _ ≤ 9 * 96 ^ 2 * (10 : ℝ) ^ 170 * ((4801 : ℝ) ^ 2 * (9 / 10 : ℝ) ^ 4800) :=
        mul_le_mul_of_nonneg_left hq_decay (by positivity)
    _ ≤ 9 * 96 ^ 2 * (10 : ℝ) ^ 170 * ((4801 : ℝ) ^ 2 * (1 / 500 : ℝ) ^ 80) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left h4800 (by norm_num))
          (by positivity)
    _ ≤ (1 / 10 : ℝ) := by norm_num

/-- Strict majority of instances are completely satisfiable for `n ≥ 460800` and `8 * m ≤ 7 * n`. -/
private lemma unsat_lt_half_total {m n : ℕ} (hn : 460800 ≤ n) (hm8 : 8 * m ≤ 7 * n) :
    2 * (Finset.univ.filter (fun I : Inst m n => ¬ SatOn I Finset.univ)).card <
      Fintype.card (Inst m n) := by
  have hn1 : 1 ≤ n := by omega
  have hm_le_n : m ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have htotal_eq : Fintype.card (Inst m n) = (2 * n) ^ (3 * m) := by
    simp only [Inst, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    rw [mul_comm n 2, ← pow_mul, mul_comm 3 m]
  have htotal_pos : (0 : ℝ) < ((2 * n) ^ (3 * m) : ℕ) := by exact_mod_cast (by positivity : 0 < (2 * n) ^ (3 * m))
  have hub_nat := unsat_card_le_double_sum m n
  have hub_real : ((Finset.univ.filter (fun I : Inst m n => ¬ SatOn I Finset.univ)).card : ℝ) /
      (((2 * n) ^ (3 * m) : ℕ) : ℝ) ≤
      ∑ s ∈ Finset.Icc 2 m, rowSum m n s := by
    rw [div_le_iff₀ htotal_pos]
    have h1 : ((Finset.univ.filter (fun I : Inst m n => ¬ SatOn I Finset.univ)).card : ℝ) ≤
        ∑ s ∈ Finset.Icc 2 m, ∑ t ∈ Finset.Icc 1 (s - 1),
          (m.choose s : ℝ) * (n.choose t : ℝ) *
            ((surjCount (3 * s) (2 * t) : ℝ) * (2 * (n : ℝ)) ^ (3 * (m - s))) := by
      exact_mod_cast hub_nat
    refine h1.trans_eq ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun s hs => ?_)
    have hsm : s ≤ m := (Finset.mem_Icc.mp hs).2
    unfold rowSum
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    have hpow_split : (((2 * n) ^ (3 * m) : ℕ) : ℝ) =
        (2 * (n : ℝ)) ^ (3 * s) * (2 * (n : ℝ)) ^ (3 * (m - s)) := by
      push_cast
      rw [← pow_add]
      congr 1
      omega
    rw [hpow_split]
    have h2n_ne : ((2 * (n : ℝ)) ^ (3 * s)) ≠ 0 := (pow_pos (by positivity) (3 * s)).ne'
    field_simp [h2n_ne]
  -- Bound each rowSum by Regime 1 + Regime 2
  have hsum_lt : (∑ s ∈ Finset.Icc 2 m, rowSum m n s) < (1 / 2 : ℝ) := by
    calc ∑ s ∈ Finset.Icc 2 m, rowSum m n s
        ≤ ∑ s ∈ Finset.Icc 2 m,
            ((576 / (n : ℝ)) * (2 / 3 : ℝ) ^ s +
              9 * (n : ℝ) * (10 : ℝ) ^ 170 * (9 / 10 : ℝ) ^ (n / 96)) := by
          refine Finset.sum_le_sum (fun s hs => ?_)
          have hs2 : 2 ≤ s := (Finset.mem_Icc.mp hs).1
          have hsm : s ≤ m := (Finset.mem_Icc.mp hs).2
          by_cases hreg : 96 * s ≤ 3 * n
          · have hr1 := regime1_row_le hn1 hm_le_n hs2 hreg
            have hnn : 0 ≤ 9 * (n : ℝ) * (10 : ℝ) ^ 170 * (9 / 10 : ℝ) ^ (n / 96) := by positivity
            linarith
          · push Not at hreg
            have hr2 := regime2_row_le hn1 hm8 hsm hreg
            have hnn : 0 ≤ (576 / (n : ℝ)) * (2 / 3 : ℝ) ^ s := by positivity
            linarith
      _ = (576 / (n : ℝ)) * (∑ s ∈ Finset.Icc 2 m, (2 / 3 : ℝ) ^ s) +
            ((Finset.Icc 2 m).card : ℝ) * (9 * (n : ℝ) * (10 : ℝ) ^ 170 * (9 / 10 : ℝ) ^ (n / 96)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (576 / (n : ℝ)) * (4 / 3 : ℝ) +
            (n : ℝ) * (9 * (n : ℝ) * (10 : ℝ) ^ 170 * (9 / 10 : ℝ) ^ (n / 96)) := by
          have hcard_le : ((Finset.Icc 2 m).card : ℝ) ≤ (n : ℝ) := by
            rw [Nat.card_Icc]
            exact_mod_cast (by omega : m + 1 - 2 ≤ n)
          exact add_le_add
            (mul_le_mul_of_nonneg_left (sum_two_thirds_pow_le m) (by positivity))
            (mul_le_mul_of_nonneg_right hcard_le (by positivity))
      _ = 768 / (n : ℝ) + 9 * (n : ℝ) ^ 2 * (10 : ℝ) ^ 170 * (9 / 10 : ℝ) ^ (n / 96) := by ring
      _ ≤ 768 / 460800 + (1 / 10 : ℝ) := by
          have hn_ge : (460800 : ℝ) ≤ n := by exact_mod_cast hn
          exact add_le_add (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hn_ge)
            (tail_exp_small hn)
      _ < (1 / 2 : ℝ) := by norm_num
  have hlt_real : 2 * ((Finset.univ.filter (fun I : Inst m n => ¬ SatOn I Finset.univ)).card : ℝ) <
      (Fintype.card (Inst m n) : ℝ) := by
    rw [htotal_eq]
    have hdiv := hub_real.trans_lt hsum_lt
    have hmul := (div_lt_iff₀ htotal_pos).mp hdiv
    linarith
  exact_mod_cast hlt_real

end OMA_Random3SAT_H1

theorem OMA.solution :
    OMA.R_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form_R1.H1 := by
  intro ε Δ hε _ hΔ_pos hΔ_le
  rintro ⟨f, _, hsound, hprob⟩
  rw [Filter.eventually_atTop] at hprob
  obtain ⟨N, hN⟩ := hprob
  let n : ℕ := max N 460800
  have hnN : N ≤ n := le_max_left N 460800
  have hn46 : 460800 ≤ n := le_max_right N 460800
  let m : ℕ := ⌊Δ * (n : ℚ)⌋.toNat
  have hm_nonneg : 0 ≤ ⌊Δ * (n : ℚ)⌋ :=
    Int.floor_nonneg.mpr (mul_nonneg hΔ_pos.le (Nat.cast_nonneg n))
  have hm8 : 8 * m ≤ 7 * n := by
    have hfloor_le : ((⌊Δ * (n : ℚ)⌋ : ℤ) : ℚ) ≤ (7 / 8 : ℚ) * (n : ℚ) :=
      (Int.floor_le (Δ * (n : ℚ))).trans (mul_le_mul_of_nonneg_right hΔ_le (Nat.cast_nonneg n))
    have hcast_m : (m : ℚ) = ((⌊Δ * (n : ℚ)⌋ : ℤ) : ℚ) := by
      dsimp [m]
      exact_mod_cast Int.toNat_of_nonneg hm_nonneg
    have hq8 : (8 : ℚ) * (m : ℚ) ≤ 7 * (n : ℚ) := by linarith
    exact_mod_cast hq8
  have hprob_n := hN n hnN
  change (1 / 2 : ℚ) * (Fintype.card (OMA_Random3SAT_H1.Inst m n) : ℚ) ≤
      ((Finset.univ.filter (fun I : OMA_Random3SAT_H1.Inst m n => f (encInst I) = true)).card : ℚ) at hprob_n
  -- Any instance outside the unsatisfiable filter satisfies all m clauses, forcing f (encInst I) = false.
  have hsub : Finset.univ.filter (fun I : OMA_Random3SAT_H1.Inst m n => f (encInst I) = true) ⊆
      Finset.univ.filter (fun I : OMA_Random3SAT_H1.Inst m n => ¬ OMA_Random3SAT_H1.SatOn I Finset.univ) := by
    intro I hI
    have hf_true : f (encInst I) = true := (Finset.mem_filter.mp hI).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ I, ?_⟩
    rintro ⟨a, ha⟩
    have hnum_eq : numSat I a = m := by
      unfold numSat
      have hall : Finset.univ.filter (fun j : Fin m => ∃ k : Fin 3, a (I j k).1 = (I j k).2) =
          Finset.univ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact ha j (Finset.mem_univ j)
      rw [hall, Finset.card_univ, Fintype.card_fin]
    have hsat_eps : ∃ a : Fin n → Bool, (1 - ε) * (m : ℚ) ≤ (numSat I a : ℚ) := by
      refine ⟨a, ?_⟩
      rw [hnum_eq]
      have hm_q : (0 : ℚ) ≤ (m : ℚ) := Nat.cast_nonneg m
      nlinarith
    have hf_false : f (encInst I) = false := hsound n I hsat_eps
    rw [hf_false] at hf_true
    cases hf_true
  have hcard_le : (Finset.univ.filter (fun I : OMA_Random3SAT_H1.Inst m n => f (encInst I) = true)).card ≤
      (Finset.univ.filter (fun I : OMA_Random3SAT_H1.Inst m n => ¬ OMA_Random3SAT_H1.SatOn I Finset.univ)).card :=
    Finset.card_le_card hsub
  have hcard_lt := OMA_Random3SAT_H1.unsat_lt_half_total (m := m) (n := n) hn46 hm8
  have hq_ge : (Fintype.card (OMA_Random3SAT_H1.Inst m n) : ℚ) ≤
      2 * ((Finset.univ.filter (fun I : OMA_Random3SAT_H1.Inst m n => f (encInst I) = true)).card : ℚ) := by
    linarith
  have hnat_ge : Fintype.card (OMA_Random3SAT_H1.Inst m n) ≤
      2 * (Finset.univ.filter (fun I : OMA_Random3SAT_H1.Inst m n => f (encInst I) = true)).card := by
    exact_mod_cast hq_ge
  omega
