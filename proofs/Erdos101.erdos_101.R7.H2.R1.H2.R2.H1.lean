import OMAReductions.R_Erdos101_erdos_101_R7_H2_R1_H2_R2
import Mathlib

/-! Proof of `OMA.R_Erdos101_erdos_101_R7_H2_R1_H2_R2.H1`. -/

open Finset
open scoped Classical

private lemma quantile_blocks {α : Type} (W : Finset α) (g : α → ℝ) (K : ℕ) (hK : 0 < K)
    (hmult : ∀ c : ℝ, (W.filter (fun p => g p = c)).card ≤ 4) :
    ∃ b : α → Fin K,
      (∀ p ∈ W, ∀ q ∈ W, b p < b q → g p < g q) ∧
      ∀ t : Fin K, (W.filter (fun p => b p = t)).card ≤ W.card / K + 4 := by
  let m := W.card / K + 1
  have hm : 0 < m := Nat.succ_pos _
  let rk : α → ℕ := fun p => (W.filter (fun x => g x < g p)).card
  have hrk_lt : ∀ p ∈ W, rk p < K * m := by
    intro p hp
    have hsub : W.filter (fun x => g x < g p) ⊆ W.erase p := by
      intro x hx
      obtain ⟨hxW, hlt⟩ := mem_filter.mp hx
      refine mem_erase.mpr ⟨?_, hxW⟩
      rintro rfl
      exact lt_irrefl _ hlt
    have hle : rk p ≤ (W.erase p).card := card_le_card hsub
    have her : (W.erase p).card + 1 = W.card := card_erase_add_one hp
    have hdiv : W.card < K * m := by
      have h1 := Nat.div_add_mod W.card K
      have h2 := Nat.mod_lt W.card hK
      dsimp only [m]; rw [Nat.mul_add, mul_one]; omega
    omega
  let b : α → Fin K := fun p => ⟨min (rk p / m) (K - 1), by omega⟩
  have hb_eq : ∀ p ∈ W, (b p).val = rk p / m := by
    intro p hp
    have hq : rk p / m < K := (Nat.div_lt_iff_lt_mul hm).mpr (hrk_lt p hp)
    dsimp only [b]; omega
  refine ⟨b, ?_, ?_⟩
  · intro p hp q hq hlt
    by_contra hge
    have hqp : g q ≤ g p := not_lt.mp hge
    have hsub : W.filter (fun x => g x < g q) ⊆ W.filter (fun x => g x < g p) := by
      intro x hx
      obtain ⟨hxW, hxq⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hxW, lt_of_lt_of_le hxq hqp⟩
    have hrle : rk q ≤ rk p := card_le_card hsub
    have hqle : rk q / m ≤ rk p / m := Nat.div_le_div_right hrle
    have hble : (b q).val ≤ (b p).val := by rw [hb_eq p hp, hb_eq q hq]; exact hqle
    exact not_le.mpr hlt hble
  · intro t
    let B := W.filter (fun p => b p = t)
    change B.card ≤ W.card / K + 4
    by_cases hne : B.Nonempty
    · obtain ⟨pmin, hpminB, hmin⟩ := exists_min_image B g hne
      obtain ⟨pmax, hpmaxB, hmax⟩ := exists_max_image B g hne
      obtain ⟨hpminW, hbmin⟩ := mem_filter.mp hpminB
      obtain ⟨hpmaxW, hbmax⟩ := mem_filter.mp hpmaxB
      have hcov : B ⊆ (W.filter (fun x => g x < g pmax) \ W.filter (fun x => g x < g pmin)) ∪
          W.filter (fun x => g x = g pmax) := by
        intro x hx
        have hxW : x ∈ W := (mem_filter.mp hx).1
        have hle1 : g pmin ≤ g x := hmin x hx
        have hle2 : g x ≤ g pmax := hmax x hx
        rcases lt_or_eq_of_le hle2 with hlt | heq
        · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hxW, hlt⟩,
            fun h => not_lt.mpr hle1 (mem_filter.mp h).2⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨hxW, heq⟩)
      have hsub_rk : W.filter (fun x => g x < g pmin) ⊆ W.filter (fun x => g x < g pmax) := by
        intro x hx
        obtain ⟨hxW, hlt⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨hxW, lt_of_lt_of_le hlt (hmin pmax hpmaxB)⟩
      have hqmin : rk pmin / m = t.val := by rw [← hb_eq pmin hpminW, hbmin]
      have hqmax : rk pmax / m = t.val := by rw [← hb_eq pmax hpmaxW, hbmax]
      have hdiff : rk pmax - rk pmin ≤ m - 1 := by
        have h1 := Nat.div_add_mod (rk pmin) m
        have h2 := Nat.div_add_mod (rk pmax) m
        have h3 := Nat.mod_lt (rk pmax) hm
        rw [hqmin] at h1; rw [hqmax] at h2
        omega
      have hc1 : (W.filter (fun x => g x < g pmax) \ W.filter (fun x => g x < g pmin)).card +
          rk pmin = rk pmax := by
        have h1 := card_union_of_disjoint (s := W.filter (fun x => g x < g pmax) \ W.filter (fun x => g x < g pmin))
          (t := W.filter (fun x => g x < g pmin)) disjoint_sdiff_self_left
        rw [sdiff_union_of_subset hsub_rk] at h1
        exact h1.symm
      have hc2 : (W.filter (fun x => g x = g pmax)).card ≤ 4 := hmult (g pmax)
      have hB : B.card ≤ (W.filter (fun x => g x < g pmax) \ W.filter (fun x => g x < g pmin)).card +
          (W.filter (fun x => g x = g pmax)).card :=
        (card_le_card hcov).trans (card_union_le _ _)
      dsimp only [m] at hdiff
      omega
    · rw [not_nonempty_iff_eq_empty.mp hne, card_empty]
      exact Nat.zero_le _

private lemma greedy_color_13 {α : Type} (W : Finset α) (f : Fin 4 → α → ℝ)
    (hmult : ∀ i c, (W.filter (fun p => f i p = c)).card ≤ 4) :
    ∃ c : α → Fin 13, ∀ p ∈ W, ∀ q ∈ W, p ≠ q → (∃ i : Fin 4, f i p = f i q) → c p ≠ c q := by
  let bad : α → α → Prop := fun p q => p ≠ q ∧ ∃ i : Fin 4, f i p = f i q
  have hdeg : ∀ p ∈ W, (W.filter (bad p)).card ≤ 12 := by
    intro p hp
    have hsub : W.filter (bad p) ⊆
        (univ : Finset (Fin 4)).biUnion (fun i => (W.filter (fun q => f i q = f i p)).erase p) := by
      intro q hq
      obtain ⟨hqW, hne, i, hi⟩ := mem_filter.mp hq
      exact mem_biUnion.mpr ⟨i, mem_univ i, mem_erase.mpr ⟨hne.symm, mem_filter.mpr ⟨hqW, hi.symm⟩⟩⟩
    have hle : (W.filter (bad p)).card ≤
        ∑ i : Fin 4, ((W.filter (fun q => f i q = f i p)).erase p).card :=
      (card_le_card hsub).trans card_biUnion_le
    have hterm : ∀ i : Fin 4, ((W.filter (fun q => f i q = f i p)).erase p).card ≤ 3 := by
      intro i
      have hmem : p ∈ W.filter (fun q => f i q = f i p) := mem_filter.mpr ⟨hp, rfl⟩
      have her := card_erase_add_one hmem
      have hm := hmult i (f i p)
      omega
    have hsum : ∑ i : Fin 4, ((W.filter (fun q => f i q = f i p)).erase p).card ≤
        ∑ _i : Fin 4, 3 := sum_le_sum fun i _ => hterm i
    simp at hsum
    omega
  suffices ∀ U : Finset α, U ⊆ W →
      ∃ c : α → Fin 13, ∀ p ∈ U, ∀ q ∈ U, p ≠ q → (∃ i : Fin 4, f i p = f i q) → c p ≠ c q from
    this W le_rfl
  intro U
  induction U using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨fun _ => 0, fun _ h => (notMem_empty _ h).elim⟩
  | @insert a U ha ih =>
    intro hsub
    have haW : a ∈ W := hsub (mem_insert_self a U)
    have hUW : U ⊆ W := (subset_insert a U).trans hsub
    obtain ⟨c, hc⟩ := ih hUW
    let used := (U.filter (bad a)).image c
    have hused_le : used.card ≤ 12 := by
      have h1 : used.card ≤ (U.filter (bad a)).card := card_image_le
      have h2 : (U.filter (bad a)).card ≤ (W.filter (bad a)).card :=
        card_le_card (filter_subset_filter _ hUW)
      exact h1.trans (h2.trans (hdeg a haW))
    have hex : ∃ col : Fin 13, col ∉ used := by
      by_contra hall
      push Not at hall
      have hcov : (univ : Finset (Fin 13)) ⊆ used := fun x _ => hall x
      have h13 := card_le_card hcov
      simp at h13
      omega
    obtain ⟨col, hcol⟩ := hex
    refine ⟨fun x => if x = a then col else c x, ?_⟩
    intro p hp q hq hpq hi
    rcases mem_insert.mp hp with rfl | hpU
    · rcases mem_insert.mp hq with rfl | hqU
      · exact (hpq rfl).elim
      · simp only [↓reduceIte, hpq.symm]
        intro heq
        exact hcol (mem_image.mpr ⟨q, mem_filter.mpr ⟨hqU, hpq, hi⟩, heq.symm⟩)
    · rcases mem_insert.mp hq with rfl | hqU
      · simp only [↓reduceIte, hpq]
        intro heq
        obtain ⟨i, hfi⟩ := hi
        exact hcol (mem_image.mpr ⟨p, mem_filter.mpr ⟨hpU, hpq.symm, i, hfi.symm⟩, heq⟩)
      · have hpa : p ≠ a := fun e => ha (e ▸ hpU)
        have hqa : q ≠ a := fun e => ha (e ▸ hqU)
        simp only [hpa, hqa, ↓reduceIte]
        exact hc p hpU q hqU hpq hi

private lemma perm_sort_fin4 {K : ℕ} (B : Fin 4 → Fin K) (hinj : Function.Injective B) :
    ∃ π : Equiv.Perm (Fin 4), ∀ j k : Fin 4, j < k → B (π j) < B (π k) := by
  let s := (univ : Finset (Fin 4)).image B
  have hs : s.card = 4 := by
    rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
  let emb : Fin 4 ↪o Fin K := s.orderEmbOfFin hs
  have hmem : ∀ j : Fin 4, ∃ a : Fin 4, B a = emb j := by
    intro j
    have h1 : emb j ∈ s := orderEmbOfFin_mem s hs j
    obtain ⟨a, _, ha⟩ := mem_image.mp h1
    exact ⟨a, ha⟩
  choose g hg using hmem
  have hginj : Function.Injective g := by
    intro j k hjk
    apply emb.injective
    rw [← hg j, ← hg k, hjk]
  refine ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj), ?_⟩
  intro j k hjk
  change B (g j) < B (g k)
  rw [hg j, hg k]
  exact emb.strictMono hjk

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R7_H2_R1_H2_R2.H1 := by
  intro η hη
  let K : ℕ := Nat.ceil (32 / η) + 1
  have hKpos : 0 < K := Nat.succ_pos _
  have hK32 : 32 ≤ η * (K : ℝ) := by
    have h1 : 32 / η ≤ (K : ℝ) := by
      have hceil : 32 / η ≤ (Nat.ceil (32 / η) : ℝ) := Nat.le_ceil _
      have hKcast : (K : ℝ) = (Nat.ceil (32 / η) : ℝ) + 1 := by simp [K]
      linarith
    have := mul_le_mul_of_nonneg_left h1 hη.le
    rwa [mul_div_cancel₀ _ hη.ne'] at this
  let Sig := (Fin 4 → Fin 4 → Fin K) × (Fin 4 → Fin 13)
  have hSigpos : 0 < Fintype.card Sig := by
    have : Nonempty (Fin K) := ⟨⟨0, hKpos⟩⟩
    exact Fintype.card_pos
  let δ : ℝ := η / (2 * (Fintype.card Sig : ℝ))
  have hδ : 0 < δ := by
    have hSigR : (0 : ℝ) < (Fintype.card Sig : ℝ) := by exact_mod_cast hSigpos
    exact div_pos hη (by positivity)
  refine ⟨δ, hδ, 4 * K, ?_⟩
  intro α ι W E v f hWN hmult hv hlin hEdense
  have hblocks : ∀ i : Fin 4, ∃ b : α → Fin K,
      (∀ p ∈ W, ∀ q ∈ W, b p < b q → f i p < f i q) ∧
      ∀ t : Fin K, (W.filter (fun p => b p = t)).card ≤ W.card / K + 4 :=
    fun i => quantile_blocks W (f i) K hKpos (hmult i)
  choose b hb_mono hb_card using hblocks
  obtain ⟨c, hc⟩ := greedy_color_13 W f hmult
  let E_good := E.filter fun e => ∀ i : Fin 4, ∀ p ∈ v e, ∀ q ∈ v e, p ≠ q → b i p ≠ b i q
  let E_it : Fin 4 → Fin K → Finset ι := fun i t =>
    E.filter fun e => ∃ p ∈ v e, ∃ q ∈ v e, p ≠ q ∧ b i p = t ∧ b i q = t
  let E_bad := (univ : Finset (Fin 4)).biUnion fun i => (univ : Finset (Fin K)).biUnion (E_it i)
  have hEcov : E ⊆ E_good ∪ E_bad := by
    intro e he
    by_cases hg : ∀ i : Fin 4, ∀ p ∈ v e, ∀ q ∈ v e, p ≠ q → b i p ≠ b i q
    · exact mem_union_left _ (mem_filter.mpr ⟨he, hg⟩)
    · push Not at hg
      obtain ⟨i, p, hp, q, hq, hpq, hbpq⟩ := hg
      refine mem_union_right _ (mem_biUnion.mpr ⟨i, mem_univ i,
        mem_biUnion.mpr ⟨b i p, mem_univ _, mem_filter.mpr ⟨he, p, hp, q, hq, hpq, rfl, hbpq.symm⟩⟩⟩)
  have hEit_le : ∀ i : Fin 4, ∀ t : Fin K, (E_it i t).card ≤ (W.card / K + 4) ^ 2 := by
    intro i t
    let B := W.filter (fun p => b i p = t)
    have hchoose : ∀ e : ↥(E_it i t), ∃ pq : α × α,
        pq.1 ∈ v e.1 ∧ pq.2 ∈ v e.1 ∧ pq.1 ≠ pq.2 ∧ pq.1 ∈ B ∧ pq.2 ∈ B := by
      intro e
      obtain ⟨heE, p, hp, q, hq, hpq, hbp, hbq⟩ := mem_filter.mp e.2
      exact ⟨(p, q), hp, hq, hpq, mem_filter.mpr ⟨(hv e.1 heE).1 hp, hbp⟩,
        mem_filter.mpr ⟨(hv e.1 heE).1 hq, hbq⟩⟩
    choose φ hφ using hchoose
    have hinj : Set.InjOn φ ((E_it i t).attach : Set ↥(E_it i t)) := by
      intro e1 _ e2 _ heq
      apply Subtype.ext
      have h1 := hφ e1
      have h2 := hφ e2
      have h1E : e1.1 ∈ E := (mem_filter.mp e1.2).1
      have h2E : e2.1 ∈ E := (mem_filter.mp e2.2).1
      have hp2 : (φ e1).1 ∈ v e2.1 := heq ▸ h2.1
      have hq2 : (φ e1).2 ∈ v e2.1 := heq ▸ h2.2.1
      exact hlin e1.1 h1E e2.1 h2E (φ e1).1 h1.1 (φ e1).2 h1.2.1 hp2 hq2 h1.2.2.1
    have himg : (E_it i t).attach.image φ ⊆ B ×ˢ B := by
      intro pq hpq
      obtain ⟨e, _, rfl⟩ := mem_image.mp hpq
      exact mem_product.mpr ⟨(hφ e).2.2.2.1, (hφ e).2.2.2.2⟩
    calc
      (E_it i t).card = (E_it i t).attach.card := (card_attach).symm
      _ = ((E_it i t).attach.image φ).card := (card_image_of_injOn hinj).symm
      _ ≤ (B ×ˢ B).card := card_le_card himg
      _ = B.card ^ 2 := by rw [card_product, sq]
      _ ≤ (W.card / K + 4) ^ 2 := Nat.pow_le_pow_left (hb_card i t) 2
  have hEbad_le : E_bad.card ≤ 4 * K * (W.card / K + 4) ^ 2 := by
    calc
      E_bad.card ≤ ∑ i : Fin 4, ((univ : Finset (Fin K)).biUnion (E_it i)).card := card_biUnion_le
      _ ≤ ∑ i : Fin 4, ∑ t : Fin K, (E_it i t).card := sum_le_sum fun i _ => card_biUnion_le
      _ ≤ ∑ _i : Fin 4, ∑ _t : Fin K, (W.card / K + 4) ^ 2 :=
        sum_le_sum fun i _ => sum_le_sum fun t _ => hEit_le i t
      _ = 4 * K * (W.card / K + 4) ^ 2 := by simp; ring
  have hEbad_R : (E_bad.card : ℝ) ≤ (η / 2) * (W.card : ℝ) ^ 2 := by
    have h4le : 4 ≤ W.card / K := (Nat.le_div_iff_mul_le hKpos).mpr hWN
    have hnat : W.card / K + 4 ≤ 2 * (W.card / K) := by omega
    have hdiv_le : ((W.card / K : ℕ) : ℝ) ≤ (W.card : ℝ) / (K : ℝ) := by
      have hK_R : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hKpos
      rw [le_div_iff₀ hK_R]
      exact_mod_cast Nat.div_mul_le_self W.card K
    have hstep : ((W.card / K + 4 : ℕ) : ℝ) ≤ 2 * (W.card : ℝ) / (K : ℝ) := by
      have h1 : ((W.card / K + 4 : ℕ) : ℝ) ≤ 2 * ((W.card / K : ℕ) : ℝ) := by exact_mod_cast hnat
      rw [mul_div_assoc]
      linarith
    have hsq : ((W.card / K + 4 : ℕ) : ℝ) ^ 2 ≤ (2 * (W.card : ℝ) / (K : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hstep 2
    have hK_R : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hKpos
    have h16 : (4 * (K : ℝ)) * (2 * (W.card : ℝ) / (K : ℝ)) ^ 2 = 16 / (K : ℝ) * (W.card : ℝ) ^ 2 := by
      field_simp [hK_R.ne']; ring
    have h16_le : 16 / (K : ℝ) ≤ η / 2 := by
      rw [div_le_iff₀ hK_R]; linarith
    calc
      (E_bad.card : ℝ) ≤ ((4 * K * (W.card / K + 4) ^ 2 : ℕ) : ℝ) := by exact_mod_cast hEbad_le
      _ = (4 * (K : ℝ)) * ((W.card / K + 4 : ℕ) : ℝ) ^ 2 := by push_cast; ring
      _ ≤ (4 * (K : ℝ)) * (2 * (W.card : ℝ) / (K : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = 16 / (K : ℝ) * (W.card : ℝ) ^ 2 := h16
      _ ≤ (η / 2) * (W.card : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right h16_le (by positivity)
  have hEgood_R : (η / 2) * (W.card : ℝ) ^ 2 ≤ (E_good.card : ℝ) := by
    have hle : E.card ≤ E_good.card + E_bad.card := (card_le_card hEcov).trans (card_union_le _ _)
    have hleR : (E.card : ℝ) ≤ (E_good.card : ℝ) + (E_bad.card : ℝ) := by exact_mod_cast hle
    linarith
  have hu_ex : ∀ e : ↥E_good, ∃ u : Fin 4 → α,
      (∀ j : Fin 4, u j ∈ v e.1) ∧ ∀ j k : Fin 4, j < k → b 0 (u j) < b 0 (u k) := by
    intro e
    obtain ⟨heE, hbg⟩ := mem_filter.mp e.2
    have hinj0 : Set.InjOn (b 0) (v e.1 : Set α) := by
      intro p hp q hq heq
      by_contra hne
      exact hbg 0 p hp q hq hne heq
    let s0 := (v e.1).image (b 0)
    have hs0 : s0.card = 4 := by
      rw [card_image_of_injOn hinj0, (hv e.1 heE).2]
    let emb0 : Fin 4 ↪o Fin K := s0.orderEmbOfFin hs0
    have hpick : ∀ j : Fin 4, ∃ p ∈ v e.1, b 0 p = emb0 j := by
      intro j
      obtain ⟨p, hp, hbp⟩ := mem_image.mp (orderEmbOfFin_mem s0 hs0 j)
      exact ⟨p, hp, hbp⟩
    choose u hu_mem hu_eq using hpick
    refine ⟨u, hu_mem, fun j k hjk => ?_⟩
    rw [hu_eq j, hu_eq k]
    exact emb0.strictMono hjk
  choose u hu_mem hu_mono using hu_ex
  let sig : ↥E_good → Sig := fun e => (fun i j => b i (u e j), fun j => c (u e j))
  have hpig : ∃ s0 : Sig,
      (E_good.card : ℝ) ≤ (Fintype.card Sig : ℝ) *
        ((E_good.attach.filter (fun e => sig e = s0)).card : ℝ) := by
    by_contra hall
    push Not at hall
    have hsum_nat : E_good.card =
        ∑ s0 : Sig, (E_good.attach.filter (fun e => sig e = s0)).card := by
      rw [← card_attach]
      exact card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
    have hsum_R : (E_good.card : ℝ) =
        ∑ s0 : Sig, ((E_good.attach.filter (fun e => sig e = s0)).card : ℝ) := by
      exact_mod_cast hsum_nat
    have hlt_sum : ∑ s0 : Sig, (Fintype.card Sig : ℝ) *
          ((E_good.attach.filter (fun e => sig e = s0)).card : ℝ) <
        ∑ _s0 : Sig, (E_good.card : ℝ) :=
      sum_lt_sum_of_nonempty (univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp hSigpos))
        (fun s0 _ => hall s0)
    rw [← mul_sum, ← hsum_R, sum_const, card_univ, nsmul_eq_mul] at hlt_sum
    linarith
  obtain ⟨⟨B, col⟩, hDcard_bound⟩ := hpig
  let D_att := E_good.attach.filter (fun e => sig e = (B, col))
  let D := D_att.image Subtype.val
  have hDcard : D.card = D_att.card := card_image_of_injective _ Subtype.val_injective
  have hD_R : δ * (W.card : ℝ) ^ 2 ≤ (D.card : ℝ) := by
    rw [hDcard]
    have hSigR : (0 : ℝ) < (Fintype.card Sig : ℝ) := by exact_mod_cast hSigpos
    dsimp only [δ]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (Fintype.card Sig : ℝ))]
    linarith
  have hDne : D_att.Nonempty := by
    by_contra hempty
    rw [not_nonempty_iff_eq_empty.mp hempty, card_empty] at hDcard
    have hpos : (0 : ℝ) < δ * (W.card : ℝ) ^ 2 := by
      have hWpos : (0 : ℝ) < (W.card : ℝ) := by exact_mod_cast (by omega : 0 < W.card)
      positivity
    rw [hDcard] at hD_R
    simp at hD_R
    linarith
  obtain ⟨e0, he0⟩ := hDne
  have hsig0 : sig e0 = (B, col) := (mem_filter.mp he0).2
  have hB0_eq : ∀ i j, B i j = b i (u e0 j) := by
    intro i j
    obtain ⟨h1, _⟩ := Prod.mk.inj hsig0
    exact (congrFun (congrFun h1 i) j).symm
  have hB_inj : ∀ i : Fin 4, Function.Injective (B i) := by
    intro i j k hjk
    rw [hB0_eq i j, hB0_eq i k] at hjk
    have he0_good := (mem_filter.mp e0.2).2
    have hu_eq : u e0 j = u e0 k := by
      by_contra hne
      exact he0_good i (u e0 j) (hu_mem e0 j) (u e0 k) (hu_mem e0 k) hne hjk
    rcases lt_trichotomy j k with hlt | rfl | hgt
    · exact ((ne_of_lt (hu_mono e0 j k hlt)) (congrArg (b 0) hu_eq)).elim
    · rfl
    · exact ((ne_of_gt (hu_mono e0 k j hgt)) (congrArg (b 0) hu_eq)).elim
  have hσ_ex : ∀ i : Fin 4, ∃ π : Equiv.Perm (Fin 4), ∀ j k : Fin 4, j < k → B i (π j) < B i (π k) :=
    fun i => perm_sort_fin4 (B i) (hB_inj i)
  choose σ_raw hσ_raw using hσ_ex
  let σ : Fin 4 → Equiv.Perm (Fin 4) := fun i => if i = 0 then Equiv.refl (Fin 4) else σ_raw i
  have hσ_mono : ∀ i j k : Fin 4, j < k → B i (σ i j) < B i (σ i k) := by
    intro i j k hjk
    by_cases hi : i = 0
    · subst hi
      simp only [σ, ↓reduceIte, Equiv.refl_apply]
      rw [hB0_eq 0 j, hB0_eq 0 k]
      exact hu_mono e0 j k hjk
    · simp only [σ, hi, ↓reduceIte]
      exact hσ_raw i j k hjk
  let A : Fin 4 → Finset α := fun j =>
    W.filter (fun p => (∀ i : Fin 4, b i p = B i j) ∧ c p = col j)
  refine ⟨A, D, σ, ?_, ?_, ?_, ?_, ?_, hD_R, ?_⟩
  · intro j
    exact filter_subset _ W
  · intro i j p hp q hq hfpq
    obtain ⟨hpW, _, hcp⟩ := mem_filter.mp hp
    obtain ⟨hqW, _, hcq⟩ := mem_filter.mp hq
    by_contra hne
    exact hc p hpW q hqW hne ⟨i, hfpq⟩ (hcp.trans hcq.symm)
  · simp [σ]
  · intro i j k hjk p hp q hq
    obtain ⟨hpW, hbp, _⟩ := mem_filter.mp hp
    obtain ⟨hqW, hbq, _⟩ := mem_filter.mp hq
    have hlt : b i p < b i q := by
      rw [hbp i, hbq i]
      exact hσ_mono i j k hjk
    exact hb_mono i p hpW q hqW hlt
  · intro e he
    obtain ⟨e', he', rfl⟩ := mem_image.mp he
    exact (mem_filter.mp e'.2).1
  · intro e he j
    obtain ⟨e', he', rfl⟩ := mem_image.mp he
    have hsig' : sig e' = (B, col) := (mem_filter.mp he').2
    obtain ⟨hB1, hc1⟩ := Prod.mk.inj hsig'
    have hB' : ∀ i, b i (u e' j) = B i j := fun i => congrFun (congrFun hB1 i) j
    have hc' : c (u e' j) = col j := congrFun hc1 j
    have he'E : e'.1 ∈ E := (mem_filter.mp e'.2).1
    exact ⟨u e' j, mem_filter.mpr ⟨(hv e'.1 he'E).1 (hu_mem e' j), hB', hc'⟩, hu_mem e' j⟩
