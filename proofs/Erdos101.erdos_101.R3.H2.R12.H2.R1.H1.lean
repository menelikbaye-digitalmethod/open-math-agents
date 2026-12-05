import OMAReductions.R_Erdos101_erdos_101_R3_H2_R12_H2_R1
import Mathlib

/-! Four-color extraction with eight common incident centers in a linear hypergraph. -/

-- The rainbow and minimum-degree core lemmas follow @futurum-dev's #67494 transfer.
namespace OMA101Rb

open scoped Classical

lemma rainbow {α ι : Type*} (S : Finset α) (U : Finset ι) (pts : ι → Finset α)
    (hpts : ∀ u ∈ U, pts u ⊆ S ∧ (pts u).card = 4) :
    ∃ χ : α → Fin 4, U.card ≤ 256 * (U.filter (fun u => Set.InjOn χ (pts u : Set α))).card := by
  let ext : ({x // x ∈ S} → Fin 4) → α → Fin 4 := fun χ x => if h : x ∈ S then χ ⟨x, h⟩ else 0
  have key : ∀ u ∈ U, Fintype.card ({x // x ∈ S} → Fin 4) ≤
      256 * ((Finset.univ : Finset ({x // x ∈ S} → Fin 4)).filter
        (fun χ => Set.InjOn (ext χ) (pts u : Set α))).card := by
    intro u hu
    obtain ⟨hsub, hcard⟩ := hpts u hu
    let eqv := Finset.equivFinOfCardEq hcard
    let b : α → Fin 4 := fun x => if h : x ∈ pts u then eqv ⟨x, h⟩ else 0
    have hb : Set.InjOn b (pts u : Set α) := by
      intro x hx y hy hxy
      have hx' : x ∈ pts u := hx
      have hy' : y ∈ pts u := hy
      simp only [b, dif_pos hx', dif_pos hy'] at hxy
      exact congrArg Subtype.val (eqv.injective hxy)
    let Ψ : ({x // x ∈ S} → Fin 4) → ({x // x ∈ S} → Fin 4) × ({x // x ∈ pts u} → Fin 4) :=
      fun χ => (fun x => if x.1 ∈ pts u then b x.1 else χ x, fun y => χ ⟨y.1, hsub y.2⟩)
    have hΨ : Function.Injective Ψ := by
      intro χ1 χ2 h
      funext x
      by_cases hx : x.1 ∈ pts u
      · exact congrFun (congrArg Prod.snd h) ⟨x.1, hx⟩
      · have h1 := congrFun (congrArg Prod.fst h) x
        simp only [Ψ, if_neg hx] at h1
        exact h1
    have hmaps : ∀ χ ∈ (Finset.univ : Finset ({x // x ∈ S} → Fin 4)), Ψ χ ∈
        ((Finset.univ : Finset ({x // x ∈ S} → Fin 4)).filter
          (fun χ => Set.InjOn (ext χ) (pts u : Set α))) ×ˢ
        (Finset.univ : Finset ({x // x ∈ pts u} → Fin 4)) := by
      intro χ _
      refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        Finset.mem_univ _⟩
      intro x hx y hy hxy
      have hx' : x ∈ pts u := hx
      have hy' : y ∈ pts u := hy
      simp only [ext, Ψ, dif_pos (hsub hx'), dif_pos (hsub hy'), if_pos hx',
        if_pos hy'] at hxy
      exact hb hx hy hxy
    have hc := Finset.card_le_card_of_injOn Ψ hmaps hΨ.injOn
    have h256 : Fintype.card ({x // x ∈ pts u} → Fin 4) = 256 := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, hcard]
      norm_num
    rw [Finset.card_product, Finset.card_univ, Finset.card_univ, h256] at hc
    omega
  have hdc : ∑ χ : {x // x ∈ S} → Fin 4,
        (U.filter (fun u => Set.InjOn (ext χ) (pts u : Set α))).card
      = ∑ u ∈ U, ((Finset.univ : Finset ({x // x ∈ S} → Fin 4)).filter
        (fun χ => Set.InjOn (ext χ) (pts u : Set α))).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hsum : ∑ _χ : {x // x ∈ S} → Fin 4, U.card ≤ ∑ χ : {x // x ∈ S} → Fin 4,
      256 * (U.filter (fun u => Set.InjOn (ext χ) (pts u : Set α))).card := by
    rw [← Finset.mul_sum, hdc, Finset.mul_sum, Finset.sum_const, smul_eq_mul, Finset.card_univ]
    calc Fintype.card ({x // x ∈ S} → Fin 4) * U.card
        = ∑ _u ∈ U, Fintype.card ({x // x ∈ S} → Fin 4) := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ _ := Finset.sum_le_sum key
  obtain ⟨χ, -, hχ⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hsum
  exact ⟨ext χ, hχ⟩

lemma coreG {α β : Type*} (T : Finset α) (G : Finset β) (inc : α → β → Prop)
    [∀ p, DecidablePred (inc p)] (θ : ℝ) (hθ : 0 ≤ θ) :
    ∃ A' ⊆ G, (G.card : ℝ) ≤ (A'.card : ℝ) + θ * (T.card : ℝ) ∧
      ∀ p ∈ T, (∃ F ∈ A', inc p F) → θ ≤ ((A'.filter (fun F => inc p F)).card : ℝ) := by
  let V : Finset β → Finset α :=
    fun L' => T.filter (fun p => ∃ F ∈ L', inc p F)
  let f : Finset β → ℝ :=
    fun L' => (L'.card : ℝ) - θ * ((V L').card : ℝ)
  obtain ⟨Ls, hLs, hmax⟩ := Finset.exists_max_image G.powerset f
    ⟨G, Finset.mem_powerset.mpr (Finset.Subset.refl _)⟩
  rw [Finset.mem_powerset] at hLs
  refine ⟨Ls, hLs, ?_, ?_⟩
  · have h1 : (G.card : ℝ) - θ * ((V G).card : ℝ)
        ≤ (Ls.card : ℝ) - θ * ((V Ls).card : ℝ) :=
      hmax G (Finset.mem_powerset.mpr (Finset.Subset.refl _))
    have hV' : ((V G).card : ℝ) ≤ (T.card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    have a : θ * ((V G).card : ℝ) ≤ θ * (T.card : ℝ) := mul_le_mul_of_nonneg_left hV' hθ
    have b : (0 : ℝ) ≤ θ * ((V Ls).card : ℝ) := mul_nonneg hθ (Nat.cast_nonneg _)
    linarith
  · intro p hpT hex
    have hpV : p ∈ V Ls := Finset.mem_filter.mpr ⟨hpT, hex⟩
    have h2 : ((Ls.filter (fun F => ¬ inc p F)).card : ℝ)
        - θ * ((V (Ls.filter (fun F => ¬ inc p F))).card : ℝ)
        ≤ (Ls.card : ℝ) - θ * ((V Ls).card : ℝ) :=
      hmax _ (Finset.mem_powerset.mpr ((Finset.filter_subset _ _).trans hLs))
    have hVsub : V (Ls.filter (fun F => ¬ inc p F)) ⊆ (V Ls).erase p := by
      intro q hq
      obtain ⟨hqT, F, hF, hqF⟩ := Finset.mem_filter.mp hq
      obtain ⟨hLs', hpF⟩ := Finset.mem_filter.mp hF
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨hqT, F, hLs', hqF⟩⟩
      rintro rfl
      exact hpF hqF
    have hVc : (V (Ls.filter (fun F => ¬ inc p F))).card + 1 ≤ (V Ls).card := by
      have h3 := Finset.card_le_card hVsub
      rw [Finset.card_erase_of_mem hpV] at h3
      have h4 : 0 < (V Ls).card := Finset.card_pos.mpr ⟨p, hpV⟩
      omega
    have hsplit : (Ls.filter (fun F => inc p F)).card + (Ls.filter (fun F => ¬ inc p F)).card
        = Ls.card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr (fun x _ h1 h2 => h2 h1))]
      congr 1
      ext F
      simp only [Finset.mem_union, Finset.mem_filter]
      tauto
    have hVc' : ((V (Ls.filter (fun F => ¬ inc p F))).card : ℝ) + 1 ≤ ((V Ls).card : ℝ) := by
      exact_mod_cast hVc
    have hsplit' : ((Ls.filter (fun F => inc p F)).card : ℝ)
        + ((Ls.filter (fun F => ¬ inc p F)).card : ℝ) = (Ls.card : ℝ) := by
      exact_mod_cast hsplit
    have hT : θ * (((V (Ls.filter (fun F => ¬ inc p F))).card : ℝ) + 1)
        ≤ θ * ((V Ls).card : ℝ) := mul_le_mul_of_nonneg_left hVc' hθ
    linarith

end OMA101Rb

namespace OMA.CenterExtraction

open Finset
open scoped Classical

private theorem pickCenter {α β : Type*} (W : Finset α) (hW : W.Nonempty)
    (F : Finset β) (C : β → Finset α) (b : ℝ) (hb : 0 < b)
    (hC : ∀ e ∈ F, C e ⊆ W ∧ (W.card : ℝ) / b ≤ (C e).card) :
    ∃ q ∈ W, (F.card : ℝ) ≤ b * ((F.filter (fun e => q ∈ C e)).card : ℝ) := by
  have count :
      (∑ e ∈ F, ((C e).card : ℝ)) =
        ∑ q ∈ W, ((F.filter (fun e => q ∈ C e)).card : ℝ) := by
    calc
      _ = ∑ e ∈ F, ((W.filter (fun q => q ∈ C e)).card : ℝ) := by
        apply sum_congr rfl
        intro e he
        have same : W.filter (fun q => q ∈ C e) = C e := by
          ext q
          simp only [mem_filter]
          exact ⟨And.right, fun h => ⟨(hC e he).1 h, h⟩⟩
        rw [same]
      _ = _ := by simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
                  exact sum_comm
  have lower : (∑ _e ∈ F, (W.card : ℝ) / b) ≤ ∑ e ∈ F, ((C e).card : ℝ) :=
    sum_le_sum fun e he => (hC e he).2
  rw [sum_const, nsmul_eq_mul, count] at lower
  apply exists_le_of_sum_le hW
  rw [sum_const, nsmul_eq_mul, ← mul_sum]
  have h := (div_le_iff₀ hb).mp
    (show (F.card : ℝ) * W.card / b ≤ ∑ q ∈ W, ((F.filter (fun e => q ∈ C e)).card : ℝ) by
      simpa only [mul_div_assoc] using lower)
  simpa only [mul_comm] using h

private theorem selectCenters {α β ι : Type*} (W : Finset α) (hW : W.Nonempty)
    (F : Finset β) (hF : F.Nonempty) (C : β → ι → Finset α) (b : ℝ) (hb : 0 < b) (J : Finset ι)
    (hC : ∀ e ∈ F, ∀ t ∈ J, C e t ⊆ W ∧ (W.card : ℝ) / b + J.card ≤ (C e t).card) :
    ∃ u : ι → α, ∃ G ⊆ F, (∀ t ∈ J, u t ∈ W) ∧ (J : Set ι).InjOn u ∧
      (∀ e ∈ G, ∀ t ∈ J, u t ∈ C e t) ∧ (F.card : ℝ) ≤ b ^ J.card * G.card := by
  induction J using Finset.induction_on with
  | empty =>
    obtain ⟨q, _⟩ := hW
    exact ⟨fun _ => q, F, Subset.rfl, by simp, by simp, by simp, by simp⟩
  | @insert t J ht ih =>
    obtain ⟨u, G, hGF, hu, hinj, hG, hsize⟩ := ih (by
      intro e he j hj
      have h := hC e he j (mem_insert_of_mem hj)
      have hJ : (J.card : ℝ) ≤ (insert t J).card := by
        exact_mod_cast card_le_card (subset_insert t J)
      exact ⟨h.1, by linarith [h.2]⟩)
    let used := J.image u
    let allowable (e : β) := C e t \ used
    obtain ⟨q, hq, hcnt⟩ := pickCenter W hW G allowable b hb (by
      intro e he
      have h := hC e (hGF he) t (mem_insert_self ..)
      have hM : (used.card : ℝ) ≤ (insert t J).card := by
        exact_mod_cast ((card_image_le (s := J) (f := u)).trans (card_le_card (subset_insert t J)))
      have split := card_sdiff_add_card_inter (C e t) used
      have splitR : ((C e t \ used).card : ℝ) + (((C e t) ∩ used).card : ℝ) = (C e t).card := by
        exact_mod_cast split
      have hbnd : (((C e t) ∩ used).card : ℝ) ≤ used.card := by
        exact_mod_cast card_le_card (inter_subset_right (s₁ := C e t) (s₂ := used))
      exact ⟨(sdiff_subset : allowable e ⊆ C e t).trans h.1, by
        change (W.card : ℝ) / b ≤ ((C e t \ used).card : ℝ)
        linarith [h.2]⟩)
    let G' := G.filter (fun e => q ∈ allowable e)
    have hGpos : 0 < (G.card : ℝ) := by
      have hp : 0 < (F.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hF)
      by_contra! h
      exact (hp.trans_le hsize).not_ge (mul_nonpos_of_nonneg_of_nonpos (by positivity) h)
    have hG'pos : 0 < (G'.card : ℝ) := by
      by_contra! h
      exact (hGpos.trans_le hcnt).not_ge (mul_nonpos_of_nonneg_of_nonpos hb.le h)
    obtain ⟨e₀, he₀⟩ := card_pos.mp (Nat.cast_pos.mp hG'pos)
    have hfresh : q ∉ used := (mem_sdiff.mp (mem_filter.mp he₀).2).2
    let u' (i : ι) := if i = t then q else u i
    refine ⟨u', G', (filter_subset _ _).trans hGF, ?_, ?_, ?_, ?_⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · simpa [u'] using hq
      · simpa [u', ne_of_mem_of_not_mem hi ht] using hu i hi
    · intro i hi j hj heq
      change i ∈ insert t J at hi
      change j ∈ insert t J at hj
      rcases mem_insert.mp hi with hi | hi
      · subst i
        rcases mem_insert.mp hj with hj | hj
        · exact hj.symm
        · have hjt : j ≠ t := ne_of_mem_of_not_mem hj ht
          have he : u j = q := by simpa [u', hjt] using heq.symm
          exact (hfresh (mem_image.mpr ⟨j, hj, he⟩)).elim
      · rcases mem_insert.mp hj with hj | hj
        · subst j
          have hit : i ≠ t := ne_of_mem_of_not_mem hi ht
          have he : u i = q := by simpa [u', hit] using heq
          exact (hfresh (mem_image.mpr ⟨i, hi, he⟩)).elim
        · exact hinj hi hj (by simpa [u', ne_of_mem_of_not_mem hi ht,
            ne_of_mem_of_not_mem hj ht] using heq)
    · intro e he i hi
      obtain ⟨heG, heq⟩ := mem_filter.mp he
      rcases mem_insert.mp hi with rfl | hi
      · simpa [u'] using (mem_sdiff.mp heq).1
      · simpa [u', ne_of_mem_of_not_mem hi ht] using hG e heG i hi
    · calc
        _ ≤ b ^ J.card * G.card := hsize
        _ ≤ b ^ J.card * (b * G'.card) :=
          mul_le_mul_of_nonneg_left hcnt (by positivity)
        _ = _ := by rw [card_insert_of_notMem ht, pow_succ, mul_assoc]

private theorem linearCenters {α β : Type*} [DecidableEq α] (P : Finset α) (E : Finset β) (v : β → Finset α)
    (hpts : ∀ e ∈ E, v e ⊆ P ∧ (v e).card = 4)
    (hlin : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → (v e ∩ v f).card ≤ 1) :
    ∃ a : α → β → α, (∀ p e, e ∈ E → p ∈ v e → a p e ∈ v e ∧ a p e ≠ p) ∧
      ∀ p, ((E.filter (fun e => p ∈ v e)) : Set β).InjOn (a p) := by
  have hex : ∀ p e, e ∈ E → ∃ q ∈ v e, q ≠ p := by
    intro p e he
    by_contra! h
    have hcard : (v e).card ≤ 1 := card_le_one.mpr (fun q hq r hr => (h q hq).trans (h r hr).symm)
    rw [(hpts e he).2] at hcard
    omega
  let a (p : α) (e : β) := if he : e ∈ E then (hex p e he).choose else p
  have ha : ∀ p e, e ∈ E → a p e ∈ v e ∧ a p e ≠ p := by
    intro p e he
    simpa only [a, dif_pos he] using (hex p e he).choose_spec
  refine ⟨a, fun p e he _ => ha p e he, ?_⟩
  intro p e he f hf h
  obtain ⟨heE, hep⟩ := mem_filter.mp he
  obtain ⟨hfE, hfp⟩ := mem_filter.mp hf
  by_contra hne
  exact (ha p e heE).2 (card_le_one.mp (hlin e heE f hfE hne)
    (a p e) (mem_inter.mpr ⟨(ha p e heE).1, h.symm ▸ (ha p f hfE).1⟩)
    p (mem_inter.mpr ⟨hep, hfp⟩))

end OMA.CenterExtraction

open OMA.CenterExtraction OMA101Rb Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R12_H2_R1.H1 := by
  intro d C hd
  let K : ℕ := 2048 * d
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K ^ 9, by positivity, (2*d)^2*C + 8*K + 1, ?_⟩
  intro α β _ P B E v hN _ hB hpts hlin hdense
  let n : ℝ := P.card
  have hn : 0 < n := by
    exact Nat.cast_pos.mpr (show 0 < P.card by omega)
  have hKpos : 0 < (K : ℝ) := Nat.cast_pos.mpr hK
  have hdpos : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hKval : (K : ℝ) = 2048 * d := by simp [K]
  have hn8 : 8 * (K : ℝ) ≤ n := by
    dsimp only [n]
    exact_mod_cast (show 8*K ≤ P.card by omega)
  have hBsmall : 2 * (d : ℝ) * B.card ≤ n := by
    have h₁ : ((2 : ℝ)*d)^2 * C ≤ n := by
      dsimp only [n]
      exact_mod_cast (show (2*d)^2*C ≤ P.card by omega)
    have h₂ : (B.card : ℝ)^2 ≤ (C : ℝ) * n := by dsimp only [n]; exact_mod_cast hB
    apply (sq_le_sq₀ (by positivity) hn.le).mp
    calc
      _ = ((2 : ℝ)*d)^2 * (B.card : ℝ)^2 := by ring
      _ ≤ ((2 : ℝ)*d)^2 * ((C : ℝ) * n) := mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)
      _ = (((2 : ℝ)*d)^2 * C) * n := by ring
      _ ≤ n^2 := by simpa only [sq] using mul_le_mul_of_nonneg_right h₁ hn.le
  let W := P \ B
  let E₀ := E.filter (fun e => Disjoint (v e) B)
  have hE₀ : E₀ ⊆ E := filter_subset _ _
  obtain ⟨a, ha, haInjective⟩ := linearCenters P E v hpts hlin
  let star (F : Finset β) (p : α) := F.filter (fun e => p ∈ v e)
  have aInj (F : Finset β) (hFE : F ⊆ E) (p : α) :
      ((star F p) : Set β).InjOn (a p) := by
    apply (haInjective p).mono
    intro e he
    exact mem_filter.mpr ⟨hFE (mem_filter.mp he).1, (mem_filter.mp he).2⟩
  have hstar (p : α) : (star E p).card ≤ P.card := by
    apply card_le_card_of_injOn (a p) ?_ (aInj E Subset.rfl p)
    intro e he
    obtain ⟨heE, hep⟩ := mem_filter.mp he
    exact (hpts e heE).1 (ha p e heE hep).1
  have hdel : (E \ E₀).card ≤ B.card * P.card := by
    have hsub : E \ E₀ ⊆ B.biUnion (star E) := by
      intro e he
      obtain ⟨heE, he₀⟩ := mem_sdiff.mp he
      have notDisjoint : ¬ Disjoint (v e) B := fun ge => he₀ (mem_filter.mpr ⟨heE, ge⟩)
      rw [not_disjoint_iff_nonempty_inter] at notDisjoint
      obtain ⟨p, hp⟩ := notDisjoint
      obtain ⟨hpv, hpB⟩ := mem_inter.mp hp
      exact mem_biUnion.mpr ⟨p, hpB, mem_filter.mpr ⟨heE, hpv⟩⟩
    calc
      _ ≤ (B.biUnion (star E)).card := card_le_card hsub
      _ ≤ ∑ p ∈ B, (star E p).card := card_biUnion_le
      _ ≤ ∑ _p ∈ B, P.card := sum_le_sum fun p _ => hstar p
      _ = _ := by simp
  have hEcount : ((E \ E₀).card : ℝ) + E₀.card = E.card := by
    exact_mod_cast card_sdiff_add_card_eq_card hE₀
  have hE₀density : n^2 ≤ (2 * (d : ℝ)) * E₀.card := by
    have hh : n^2 ≤ (d : ℝ) * E.card := by dsimp only [n]; exact_mod_cast hdense
    have hdelR : ((E \ E₀).card : ℝ) ≤ (B.card : ℝ) * n := by dsimp only [n]; exact_mod_cast hdel
    nlinarith only [hh, hEcount,
      mul_le_mul_of_nonneg_left hdelR (show 0 ≤ 2 * (d : ℝ) by positivity),
      mul_le_mul_of_nonneg_right hBsmall hn.le]
  have hWpoints : ∀ e ∈ E₀, v e ⊆ W ∧ (v e).card = 4 := by
    intro e he
    obtain ⟨heE, hdis⟩ := mem_filter.mp he
    refine ⟨fun p hp => mem_sdiff.mpr ⟨(hpts e heE).1 hp, fun hpB =>
      disjoint_left.mp hdis hp hpB⟩, (hpts e heE).2⟩
  obtain ⟨color, hcolor⟩ := rainbow W E₀ v hWpoints
  let R := E₀.filter (fun e => Set.InjOn color (v e : Set α))
  have hRE₀ : R ⊆ E₀ := filter_subset _ _
  let θ := 2 * n / (K : ℝ)
  have hθ : 0 ≤ θ := by dsimp [θ]; positivity
  obtain ⟨F, hFR, hcore, hdegree⟩ := coreG P R (fun p e => p ∈ v e) θ hθ
  have hFE₀ := hFR.trans hRE₀
  have hFE := hFE₀.trans hE₀
  have hdF : n ^ 2 ≤ (K : ℝ) * F.card := by
    have hcolorR : (E₀.card : ℝ) ≤ 256 * R.card := by exact_mod_cast hcolor
    have h₁ : n^2 ≤ (K : ℝ) / 4 * R.card := by
      rw [hKval]
      nlinarith only [hE₀density, mul_le_mul_of_nonneg_left hcolorR
        (show 0 ≤ 2 * (d : ℝ) by positivity)]
    have h₂ : (K : ℝ) * θ = 2*n := by dsimp [θ]; field_simp
    have h₃ := mul_le_mul_of_nonneg_left hcore hKpos.le
    nlinarith only [h₁, h₂, h₃, show (P.card : ℝ) = n by rfl,
      show 0 ≤ (K : ℝ) * F.card by positivity,
      congrArg (fun z : ℝ => z*n) h₂]
  have hFpos : 0 < (F.card : ℝ) := by
    by_contra! h
    exact ((pow_pos hn 2).trans_le hdF).not_ge (mul_nonpos_of_nonneg_of_nonpos hKpos.le h)
  have hFne := card_pos.mp (Nat.cast_pos.mp hFpos)
  have hWne : W.Nonempty := by
    obtain ⟨e, he⟩ := hFne
    have hx := hWpoints e (hFE₀ he)
    obtain ⟨p, hp⟩ := card_pos.mp (by rw [hx.2]; decide)
    exact ⟨p, hx.1 hp⟩
  let p₀ := hWne.choose
  have hx : ∀ e ∈ F, ∀ i : Fin 4, ∃ p ∈ v e, color p = i := by
    intro e he i
    have hinj := (mem_filter.mp (hFR he)).2
    have hfull : (v e).image color = univ := by
      apply eq_univ_of_card
      rw [card_image_of_injOn hinj, (hpts e (hFE he)).2, Fintype.card_fin]
    exact mem_image.mp (hfull ▸ mem_univ i)
  let x (e : β) (i : Fin 4) := if he : e ∈ F then (hx e he i).choose else p₀
  have hxok (e : β) (he : e ∈ F) (i : Fin 4) : x e i ∈ v e ∧ color (x e i) = i := by
    simpa only [x, dif_pos he] using (hx e he i).choose_spec
  let Q (p : α) := (star F p).image (a p)
  have hQW (p : α) : Q p ⊆ W := by
    intro q hq
    obtain ⟨e, he, rfl⟩ := mem_image.mp hq
    obtain ⟨heF, hpe⟩ := mem_filter.mp he
    exact (hWpoints e (hFE₀ heF)).1 (ha p e (hFE heF) hpe).1
  have hQcard (e : β) (he : e ∈ F) (i : Fin 4) :
      θ ≤ ((Q (x e i)).card : ℝ) := by
    rw [card_image_of_injOn (aInj F hFE _)]
    have hp := (hxok e he i).1
    exact hdegree _ ((hpts e (hFE he)).1 hp) ⟨e, he, hp⟩
  let I := Fin 4 × Bool
  obtain ⟨u, G, hGF, hu, huinj, hGU, hGsize⟩ :=
    selectCenters W hWne F hFne (fun e (t : I) => Q (x e t.1)) (K : ℝ) hKpos univ (by
      intro e he t _
      refine ⟨hQW _, le_trans ?_ (hQcard e he t.1)⟩
      have hWn : (W.card : ℝ) ≤ n := by dsimp only [n]; exact_mod_cast card_le_card (sdiff_subset : W ⊆ P)
      have hfrac : (W.card : ℝ) / (K : ℝ) ≤ n / (K : ℝ) :=
        div_le_div_of_nonneg_right hWn hKpos.le
      have h₈ : 8 ≤ n / (K : ℝ) := (le_div_iff₀ hKpos).mpr hn8
      have huniv : (univ : Finset I).card = 8 := by simp [I]
      rw [huniv]
      dsimp [θ]
      linarith only [hfrac, h₈, show 2*n/(K : ℝ) = 2*(n/(K : ℝ)) by ring])
  have hu' : Function.Injective u := fun s t h => huinj (mem_univ s) (mem_univ t) h
  let U (i : Fin 4) := G.image (fun e => x e i)
  refine ⟨⟨u, hu'⟩, U, fun t => hu t (mem_univ t), ?_, ?_, ?_, G, hGF.trans hFE, ?_, ?_⟩
  · intro i p hp
    obtain ⟨e, he, rfl⟩ := mem_image.mp hp
    exact (hWpoints e (hFE₀ (hGF he))).1 (hxok e (hGF he) i).1
  · intro i j hij
    apply disjoint_left.mpr
    intro p hp hq
    obtain ⟨e, he, rfl⟩ := mem_image.mp hp
    obtain ⟨f, hf, hxe⟩ := mem_image.mp hq
    exact hij ((hxok e (hGF he) i).2.symm.trans ((congrArg color hxe).symm.trans (hxok f (hGF hf) j).2))
  · intro i p hp
    obtain ⟨e, he, rfl⟩ := mem_image.mp hp
    have seed (j : Bool) : ∃ f ∈ star F (x e i), a (x e i) f = u (i,j) :=
      mem_image.mp (hGU e he (i,j) (mem_univ _))
    choose m hm hma using seed
    refine ⟨m, ?_, ?_⟩
    · intro h
      have heq : u (i,false) = u (i,true) := by rw [← hma false, ← hma true, h]
      exact Bool.false_ne_true (congrArg Prod.snd (hu' heq))
    · intro j
      obtain ⟨hmF, hpx⟩ := mem_filter.mp (hm j)
      have hmE := hFE hmF
      have hav := ha (x e i) (m j) hmE hpx
      refine ⟨hmE, (mem_filter.mp (hFE₀ hmF)).2, ?_, ?_, hpx⟩
      · change u (i,j) ≠ x e i
        rw [← hma j]
        exact hav.2
      · change u (i,j) ∈ v (m j)
        rw [← hma j]
        exact hav.1
  · have hcardI : (univ : Finset I).card = 8 := by simp [I]
    have h := calc
      n^2 ≤ (K : ℝ) * F.card := hdF
      _ ≤ (K : ℝ) * ((K : ℝ)^8 * G.card) := mul_le_mul_of_nonneg_left
        (by simpa only [hcardI] using hGsize) hKpos.le
      _ = (K : ℝ)^9 * G.card := by ring
    dsimp only [n] at h
    exact_mod_cast h
  · intro e he i
    exact ⟨x e i, mem_image.mpr ⟨e, he, rfl⟩, (hxok e (hGF he) i).1⟩
