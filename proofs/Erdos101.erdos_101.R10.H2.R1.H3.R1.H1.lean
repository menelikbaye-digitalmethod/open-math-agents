import OMAReductions.R_Erdos101_erdos_101_R10_H2_R1_H3_R1
import Mathlib

/-!
# Two-Pivot Localization via Triangle Removal (`Erdos101.R10.H2.R1.H3.R1.H1`)

Proves `OMA.R_Erdos101_erdos_101_R10_H2_R1_H3_R1.H1`:
1. In the block-adjacency graph `G` on `U`, each 4-block supplies a triangle; linearity makes these
   triangles pairwise edge-disjoint, so `SimpleGraph.farFromTriangleFree_of_disjoint_triangles` and
   `SimpleGraph.FarFromTriangleFree.le_card_cliqueFinset` yield `≥ τ * |U|^3` triangles.
2. Injecting `G.cliqueFinset 3` into ordered triangles `(x, y, z)` and applying Cauchy-Schwarz
   (`sq_sum_le_card_mul_sum_sq`) over ordered edges `e = (x, y)` produces `≥ τ^2 * |U|^4 - |U|^3`
   pairs of distinct common neighbors `(p, q)` across edges `e`.
3. Double-counting and averaging over `(p, q) ∈ U.offDiag` yields pivots `p ≠ q ∈ U` whose common
   neighborhood contains `≥ τ^2 * |U|^2 - |U|` ordered edges; each block contributes `12` ordered
   edges, and at most `4 * |U|` blocks can meet any 4-element set `T`.
-/

namespace R10H2R1H3R1H1

open Finset
open scoped Classical BigOperators

private lemma card_blocks_through_point {α β : Type*} [DecidableEq α] [DecidableEq β]
    {U : Finset α} {C : Finset β} {B : β → Finset α}
    (hB : ∀ n ∈ C, B n ⊆ U ∧ (B n).card = 4)
    (hlin : ∀ n ∈ C, ∀ m ∈ C, ∀ x ∈ B n, ∀ y ∈ B n,
      x ≠ y → x ∈ B m → y ∈ B m → n = m)
    (t : α) :
    (C.filter (fun n => t ∈ B n)).card ≤ U.card := by
  have hex : ∀ n ∈ C.filter (fun n => t ∈ B n), ∃ y ∈ U, y ∈ B n ∧ y ≠ t := by
    intro n hn
    obtain ⟨hnC, htBn⟩ := Finset.mem_filter.mp hn
    have hcard : ((B n).erase t).card = 3 := by
      rw [Finset.card_erase_of_mem htBn, (hB n hnC).2]
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < ((B n).erase t).card)
    obtain ⟨hyne, hyBn⟩ := Finset.mem_erase.mp hy
    exact ⟨y, (hB n hnC).1 hyBn, hyBn, hyne⟩
  let f : β → α := fun n =>
    if h : n ∈ C.filter (fun n => t ∈ B n) then (hex n h).choose else t
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro n hn
    have hn' : n ∈ C.filter (fun n => t ∈ B n) := Finset.mem_coe.mp hn
    simp only [f, dif_pos hn']
    exact Finset.mem_coe.mpr (hex n hn').choose_spec.1
  · intro n₁ hn₁ n₂ hn₂ heq
    have hn₁' : n₁ ∈ C.filter (fun n => t ∈ B n) := Finset.mem_coe.mp hn₁
    have hn₂' : n₂ ∈ C.filter (fun n => t ∈ B n) := Finset.mem_coe.mp hn₂
    simp only [f, dif_pos hn₁', dif_pos hn₂'] at heq
    set y := (hex n₁ hn₁').choose
    have hy1 := (hex n₁ hn₁').choose_spec
    have hy2 := (hex n₂ hn₂').choose_spec
    obtain ⟨hn₁C, ht₁⟩ := Finset.mem_filter.mp hn₁'
    obtain ⟨hn₂C, ht₂⟩ := Finset.mem_filter.mp hn₂'
    have hyBn₂ : y ∈ B n₂ := heq ▸ hy2.2.1
    exact hlin n₁ hn₁C n₂ hn₂C t ht₁ y hy1.2.1 hy1.2.2.symm ht₂ hyBn₂

end R10H2R1H3R1H1

open Finset R10H2R1H3R1H1
open scoped Classical BigOperators

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R10_H2_R1_H3_R1.H1 := by
  intro ε hε
  let τ : ℝ := SimpleGraph.triangleRemovalBound ε
  have hτ : 0 < τ := SimpleGraph.triangleRemovalBound_pos hε
  refine ⟨τ ^ 2 / 24, by positivity, max 2 (Nat.ceil (120 / τ ^ 2) + 1), ?_⟩
  intro α β _ _ U C B hn hC hB hlin
  set n : ℕ := U.card
  have hn2 : 2 ≤ n := (le_max_left _ _).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_big : 120 / τ ^ 2 < (n : ℝ) := by
    have h1 : Nat.ceil (120 / τ ^ 2) + 1 ≤ n := (le_max_right _ _).trans hn
    have h2 : (Nat.ceil (120 / τ ^ 2) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h1
    linarith [Nat.le_ceil (120 / τ ^ 2)]
  let adj : α → α → Prop := fun x y => x ≠ y ∧ ∃ c ∈ C, x ∈ B c ∧ y ∈ B c
  have hadj_symm : ∀ {x y : α}, adj x y → adj y x := fun ⟨hne, c, hc, hx, hy⟩ =>
    ⟨hne.symm, c, hc, hy, hx⟩
  -- Step 1: Build the adjacency SimpleGraph on the subtype V = {x // x ∈ U}
  let G : SimpleGraph {x : α // x ∈ U} :=
    { Adj := fun x y => adj x.1 y.1
      symm := ⟨fun _ _ h => hadj_symm h⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  have hcardV : Fintype.card {x : α // x ∈ U} = n := Fintype.card_coe U
  -- Pick one 3-subset inside each block B c to obtain |C| edge-disjoint triangles in G
  have htri_ex : ∀ c ∈ C, ∃ S : Finset α, S ⊆ B c ∧ S.card = 3 := fun c hc =>
    Finset.exists_subset_card_eq (by rw [(hB c hc).2]; omega)
  let triOf : β → Finset {x : α // x ∈ U} := fun c =>
    if h : c ∈ C then
      Finset.univ.filter (fun x : {x : α // x ∈ U} => x.1 ∈ (htri_ex c h).choose)
    else ∅
  have htri_sub : ∀ c ∈ C, ∀ x ∈ triOf c, x.1 ∈ B c := by
    intro c hc x hx
    simp only [triOf, dif_pos hc, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact (htri_ex c hc).choose_spec.1 hx
  have htri_card : ∀ c ∈ C, (triOf c).card = 3 := by
    intro c hc
    have hsub : (htri_ex c hc).choose ⊆ U :=
      (htri_ex c hc).choose_spec.1.trans (hB c hc).1
    have hbij : (triOf c).card = (htri_ex c hc).choose.card := by
      simp only [triOf, dif_pos hc]
      refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
      · intro x hx
        exact (Finset.mem_filter.mp hx).2
      · intro x₁ _ x₂ _ heq
        exact Subtype.ext heq
      · intro y hy
        exact ⟨⟨y, hsub hy⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩, rfl⟩
    rw [hbij, (htri_ex c hc).choose_spec.2]
  have htri_clique : ∀ c ∈ C, triOf c ∈ G.cliqueFinset 3 := by
    intro c hc
    rw [SimpleGraph.mem_cliqueFinset_iff]
    refine ⟨?_, htri_card c hc⟩
    intro x hx y hy hne
    exact ⟨fun h => hne (Subtype.ext h), c, hc, htri_sub c hc x hx, htri_sub c hc y hy⟩
  have htri_inj : Set.InjOn triOf (C : Set β) := by
    intro c₁ hc₁ c₂ hc₂ heq
    have hc₁' : c₁ ∈ C := Finset.mem_coe.mp hc₁
    have hc₂' : c₂ ∈ C := Finset.mem_coe.mp hc₂
    have h2 : 1 < (triOf c₁).card := by rw [htri_card c₁ hc₁']; omega
    obtain ⟨x, hx, y, hy, hne⟩ := Finset.one_lt_card.mp h2
    have hxy : x.1 ≠ y.1 := fun h => hne (Subtype.ext h)
    have hx₂ : x ∈ triOf c₂ := heq ▸ hx
    have hy₂ : y ∈ triOf c₂ := heq ▸ hy
    exact hlin c₁ hc₁' c₂ hc₂' x.1 (htri_sub c₁ hc₁' x hx) y.1 (htri_sub c₁ hc₁' y hy) hxy
      (htri_sub c₂ hc₂' x hx₂) (htri_sub c₂ hc₂' y hy₂)
  let tris : Finset (Finset {x : α // x ∈ U}) := C.image triOf
  have htris_sub : tris ⊆ G.cliqueFinset 3 := by
    intro t ht
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp ht
    exact htri_clique c hc
  have htris_pd :
      (tris : Set (Finset {x : α // x ∈ U})).Pairwise
        fun s t => (s ∩ t : Set {x : α // x ∈ U}).Subsingleton := by
    intro s hs t ht hst
    obtain ⟨c₁, hc₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hs)
    obtain ⟨c₂, hc₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ht)
    have hcne : c₁ ≠ c₂ := fun h => hst (congrArg triOf h)
    intro x hx y hy
    by_contra hne
    have hxy : x.1 ≠ y.1 := fun h => hne (Subtype.ext h)
    exact hcne (hlin c₁ hc₁ c₂ hc₂ x.1 (htri_sub c₁ hc₁ x (Finset.mem_coe.mp hx.1))
      y.1 (htri_sub c₁ hc₁ y (Finset.mem_coe.mp hy.1)) hxy
      (htri_sub c₂ hc₂ x (Finset.mem_coe.mp hx.2))
      (htri_sub c₂ hc₂ y (Finset.mem_coe.mp hy.2)))
  have htris_big : ε * ((Fintype.card {x : α // x ∈ U} ^ 2 : ℕ) : ℝ) ≤ (tris.card : ℝ) := by
    rw [Finset.card_image_of_injOn htri_inj, hcardV]
    simpa [Nat.cast_pow] using hC
  have hfar : G.FarFromTriangleFree ε :=
    SimpleGraph.farFromTriangleFree_of_disjoint_triangles tris htris_sub htris_pd htris_big
  have hcliques : τ * (n : ℝ) ^ 3 ≤ ((G.cliqueFinset 3).card : ℝ) := by
    have h := hfar.le_card_cliqueFinset
    rwa [hcardV] at h
  -- Step 2: Inject G.cliqueFinset 3 into ordered triangles (e, z) with e ∈ E_ord
  let E_ord : Finset (α × α) := (U ×ˢ U).filter (fun e => adj e.1 e.2)
  let d : α × α → ℕ := fun e => (U.filter (fun z => adj e.1 z ∧ adj e.2 z)).card
  let Tri : Finset ((α × α) × α) :=
    E_ord.biUnion (fun e => (U.filter (fun z => adj e.1 z ∧ adj e.2 z)).image (fun z => (e, z)))
  have hTri_card : Tri.card = ∑ e ∈ E_ord, d e := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun e _ => ?_
      exact Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
    · intro e₁ _ e₂ _ hne
      refine Finset.disjoint_left.mpr fun p hp₁ hp₂ => ?_
      obtain ⟨z₁, _, rfl⟩ := Finset.mem_image.mp hp₁
      obtain ⟨z₂, _, heq⟩ := Finset.mem_image.mp hp₂
      exact hne (Prod.mk.inj heq).1.symm
  have htri_le_sum : (G.cliqueFinset 3).card ≤ ∑ e ∈ E_ord, d e := by
    rw [← hTri_card]
    have hpick : ∀ t ∈ G.cliqueFinset 3,
        ∃ x y z : {u : α // u ∈ U}, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧ t = {x, y, z} := by
      intro t ht
      exact SimpleGraph.is3Clique_iff.mp (SimpleGraph.mem_cliqueFinset_iff.mp ht)
    obtain ⟨x₀, _⟩ := Finset.card_pos.mp (by omega : 0 < U.card)
    let toTri : Finset {u : α // u ∈ U} → (α × α) × α := fun t =>
      if h : t ∈ G.cliqueFinset 3 then
        let x := (hpick t h).choose
        let y := (hpick t h).choose_spec.choose
        let z := (hpick t h).choose_spec.choose_spec.choose
        ((x.1, y.1), z.1)
      else ((x₀, x₀), x₀)
    refine Finset.card_le_card_of_injOn toTri ?_ ?_
    · intro t ht
      have ht' : t ∈ G.cliqueFinset 3 := Finset.mem_coe.mp ht
      simp only [toTri, dif_pos ht']
      set x := (hpick t ht').choose
      set y := (hpick t ht').choose_spec.choose
      set z := (hpick t ht').choose_spec.choose_spec.choose
      have hspec := (hpick t ht').choose_spec.choose_spec.choose_spec
      refine Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨(x.1, y.1), ?_, ?_⟩)
      · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨x.2, y.2⟩, hspec.1⟩
      · exact Finset.mem_image.mpr ⟨z.1, Finset.mem_filter.mpr ⟨z.2, hspec.2.1, hspec.2.2.1⟩, rfl⟩
    · intro t₁ ht₁ t₂ ht₂ heq
      have ht₁' : t₁ ∈ G.cliqueFinset 3 := Finset.mem_coe.mp ht₁
      have ht₂' : t₂ ∈ G.cliqueFinset 3 := Finset.mem_coe.mp ht₂
      simp only [toTri, dif_pos ht₁', dif_pos ht₂'] at heq
      have h1 := (hpick t₁ ht₁').choose_spec.choose_spec.choose_spec.2.2.2
      have h2 := (hpick t₂ ht₂').choose_spec.choose_spec.choose_spec.2.2.2
      have hx := Subtype.ext (Prod.mk.inj (Prod.mk.inj heq).1).1
      have hy := Subtype.ext (Prod.mk.inj (Prod.mk.inj heq).1).2
      have hz := Subtype.ext (Prod.mk.inj heq).2
      rw [h1, h2]
      have htriple : ∀ a₁ b₁ c₁ a₂ b₂ c₂ : {u : α // u ∈ U},
          a₁ = a₂ → b₁ = b₂ → c₁ = c₂ → ({a₁, b₁, c₁} : Finset _) = {a₂, b₂, c₂} := by
        rintro _ _ _ _ _ _ rfl rfl rfl; rfl
      exact htriple _ _ _ _ _ _ hx hy hz
  have hsum_d : τ * (n : ℝ) ^ 3 ≤ ∑ e ∈ E_ord, (d e : ℝ) := by
    have hcast : ((G.cliqueFinset 3).card : ℝ) ≤ ∑ e ∈ E_ord, (d e : ℝ) := by
      exact_mod_cast htri_le_sum
    exact hcliques.trans hcast
  -- Step 3: Cauchy-Schwarz on common neighbors d(e) and double-counting over U.offDiag
  have hE_card : (E_ord.card : ℝ) ≤ (n : ℝ) ^ 2 := by
    have h1 : E_ord.card ≤ (U ×ˢ U).card := Finset.card_le_card (Finset.filter_subset _ _)
    rw [Finset.card_product] at h1
    have h2 : (E_ord.card : ℝ) ≤ (n : ℝ) * (n : ℝ) := by exact_mod_cast h1
    nlinarith
  have hsum_sq : τ ^ 2 * (n : ℝ) ^ 4 ≤ ∑ e ∈ E_ord, (d e : ℝ) ^ 2 := by
    have hcs : (∑ e ∈ E_ord, (d e : ℝ)) ^ 2 ≤ (E_ord.card : ℝ) * ∑ e ∈ E_ord, (d e : ℝ) ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    have hsq : (τ * (n : ℝ) ^ 3) ^ 2 ≤ (∑ e ∈ E_ord, (d e : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hsum_d 2
    have hle : (τ * (n : ℝ) ^ 3) ^ 2 ≤ (n : ℝ) ^ 2 * ∑ e ∈ E_ord, (d e : ℝ) ^ 2 :=
      (hsq.trans hcs).trans
        (mul_le_mul_of_nonneg_right hE_card (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    have hrew : (n : ℝ) ^ 2 * (τ ^ 2 * (n : ℝ) ^ 4) ≤ (n : ℝ) ^ 2 * ∑ e ∈ E_ord, (d e : ℝ) ^ 2 := by
      linarith [show (τ * (n : ℝ) ^ 3) ^ 2 = (n : ℝ) ^ 2 * (τ ^ 2 * (n : ℝ) ^ 4) by ring]
    exact le_of_mul_le_mul_left hrew (by positivity)
  have hsum_d_ub : ∑ e ∈ E_ord, (d e : ℝ) ≤ (n : ℝ) ^ 3 := by
    calc
      ∑ e ∈ E_ord, (d e : ℝ) ≤ ∑ _e ∈ E_ord, (n : ℝ) := by
        refine Finset.sum_le_sum fun e _ => ?_
        exact_mod_cast Finset.card_le_card (Finset.filter_subset _ U)
      _ = (E_ord.card : ℝ) * (n : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) ^ 2 * (n : ℝ) := mul_le_mul_of_nonneg_right hE_card hn_pos.le
      _ = (n : ℝ) ^ 3 := by ring
  let E_pq : α × α → Finset (α × α) := fun pq =>
    E_ord.filter (fun e => adj pq.1 e.1 ∧ adj pq.2 e.1 ∧ adj pq.1 e.2 ∧ adj pq.2 e.2)
  have hdouble :
      ∑ pq ∈ U.offDiag, (E_pq pq).card =
        ∑ e ∈ E_ord, (U.filter (fun z => adj e.1 z ∧ adj e.2 z)).offDiag.card := by
    have hL :
        ∑ pq ∈ U.offDiag, (E_pq pq).card =
          ∑ pq ∈ U.offDiag,
            ∑ e ∈ E_ord, if adj pq.1 e.1 ∧ adj pq.2 e.1 ∧ adj pq.1 e.2 ∧ adj pq.2 e.2 then 1 else 0 := by
      refine Finset.sum_congr rfl fun pq _ => ?_
      exact Finset.card_filter _ _
    have hR :
        ∑ e ∈ E_ord, (U.filter (fun z => adj e.1 z ∧ adj e.2 z)).offDiag.card =
          ∑ e ∈ E_ord,
            ∑ pq ∈ U.offDiag, if adj pq.1 e.1 ∧ adj pq.2 e.1 ∧ adj pq.1 e.2 ∧ adj pq.2 e.2 then 1 else 0 := by
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [← Finset.card_filter]
      congr 1
      ext ⟨p, q⟩
      simp only [Finset.mem_offDiag, Finset.mem_filter]
      constructor
      · rintro ⟨⟨hpU, h1, h2⟩, ⟨hqU, h3, h4⟩, hne⟩
        exact ⟨⟨hpU, hqU, hne⟩, hadj_symm h1, hadj_symm h3, hadj_symm h2, hadj_symm h4⟩
      · rintro ⟨⟨hpU, hqU, hne⟩, h1, h3, h2, h4⟩
        exact ⟨⟨hpU, hadj_symm h1, hadj_symm h2⟩, ⟨hqU, hadj_symm h3, hadj_symm h4⟩, hne⟩
    rw [hL, hR, Finset.sum_comm]
  have hsum_pq : τ ^ 2 * (n : ℝ) ^ 4 - (n : ℝ) ^ 3 ≤ ∑ pq ∈ U.offDiag, ((E_pq pq).card : ℝ) := by
    have hcast :
        ∑ pq ∈ U.offDiag, ((E_pq pq).card : ℝ) =
          ∑ e ∈ E_ord, ((d e : ℝ) ^ 2 - (d e : ℝ)) := by
      have h1 : ∑ pq ∈ U.offDiag, ((E_pq pq).card : ℝ) =
          ∑ e ∈ E_ord, (((U.filter (fun z => adj e.1 z ∧ adj e.2 z)).offDiag.card : ℕ) : ℝ) := by
        exact_mod_cast hdouble
      rw [h1]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.offDiag_card]
      have hle : d e ≤ d e * d e := Nat.le_mul_self (d e)
      rw [Nat.cast_sub hle, Nat.cast_mul, sq]
    rw [hcast, Finset.sum_sub_distrib]
    linarith
  -- Average over U.offDiag to pick pivots p ≠ q in U
  have hoff_ne : U.offDiag.Nonempty := by
    obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp (by omega : 1 < U.card)
    exact ⟨(p, q), Finset.mem_offDiag.mpr ⟨hp, hq, hpq⟩⟩
  have hoff_card : (U.offDiag.card : ℝ) ≤ (n : ℝ) ^ 2 := by
    have h1 : U.offDiag.card ≤ n * n := by
      rw [Finset.offDiag_card]
      exact Nat.sub_le _ _
    have h2 : (U.offDiag.card : ℝ) ≤ (n : ℝ) * (n : ℝ) := by exact_mod_cast h1
    nlinarith
  have hpivot : ∃ pq ∈ U.offDiag, τ ^ 2 * (n : ℝ) ^ 2 - (n : ℝ) ≤ ((E_pq pq).card : ℝ) := by
    by_contra hall
    push Not at hall
    have hlt : ∑ pq ∈ U.offDiag, ((E_pq pq).card : ℝ) <
        ∑ _pq ∈ U.offDiag, (τ ^ 2 * (n : ℝ) ^ 2 - (n : ℝ)) :=
      Finset.sum_lt_sum_of_nonempty hoff_ne hall
    have hrhs_pos : 0 ≤ τ ^ 2 * (n : ℝ) ^ 2 - (n : ℝ) := by
      have h1 : 120 < (n : ℝ) * τ ^ 2 := (div_lt_iff₀ (by positivity)).mp hn_big
      nlinarith
    have hub : ∑ _pq ∈ U.offDiag, (τ ^ 2 * (n : ℝ) ^ 2 - (n : ℝ)) ≤
        (n : ℝ) ^ 2 * (τ ^ 2 * (n : ℝ) ^ 2 - (n : ℝ)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hoff_card hrhs_pos
    have hrew : (n : ℝ) ^ 2 * (τ ^ 2 * (n : ℝ) ^ 2 - (n : ℝ)) = τ ^ 2 * (n : ℝ) ^ 4 - (n : ℝ) ^ 3 := by
      ring
    linarith
  obtain ⟨⟨p, q⟩, hpq_mem, hpq_big⟩ := hpivot
  obtain ⟨hpU, hqU, hpq⟩ := Finset.mem_offDiag.mp hpq_mem
  refine ⟨p, hpU, q, hqU, hpq, ?_⟩
  -- Step 4 & 5: Convert ordered edges to good blocks, then remove blocks meeting T
  let C_good : Finset β :=
    C.filter (fun c => 2 ≤ ((B c).filter (fun x => adj p x ∧ adj q x)).card)
  have hE_le_good : (E_pq (p, q)).card ≤ 12 * C_good.card := by
    have hsub : E_pq (p, q) ⊆ C_good.biUnion (fun c => (B c).offDiag) := by
      intro ⟨x, y⟩ hxy
      obtain ⟨hE, hpx, hqx, hpy, hqy⟩ := Finset.mem_filter.mp hxy
      obtain ⟨_, hne, c, hc, hxBc, hyBc⟩ := Finset.mem_filter.mp hE
      refine Finset.mem_biUnion.mpr ⟨c, ?_, Finset.mem_offDiag.mpr ⟨hxBc, hyBc, hne⟩⟩
      refine Finset.mem_filter.mpr ⟨hc, ?_⟩
      have hpair : ({x, y} : Finset α) ⊆ (B c).filter (fun z => adj p z ∧ adj q z) := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact Finset.mem_filter.mpr ⟨hxBc, hpx, hqx⟩
        · rw [Finset.mem_singleton.mp hz']
          exact Finset.mem_filter.mpr ⟨hyBc, hpy, hqy⟩
      have hcard2 : ({x, y} : Finset α).card = 2 := Finset.card_pair hne
      exact hcard2 ▸ Finset.card_le_card hpair
    calc
      (E_pq (p, q)).card ≤ (C_good.biUnion (fun c => (B c).offDiag)).card :=
        Finset.card_le_card hsub
      _ ≤ ∑ c ∈ C_good, (B c).offDiag.card := Finset.card_biUnion_le
      _ = ∑ _c ∈ C_good, 12 := by
        refine Finset.sum_congr rfl fun c hc => ?_
        rw [Finset.offDiag_card, (hB c (Finset.mem_filter.mp hc).1).2]
      _ = 12 * C_good.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  intro T hT
  let C_hit : Finset β := C.filter (fun c => ¬ Disjoint (B c) T)
  have hhit_le : C_hit.card ≤ 4 * n := by
    have hsub : C_hit ⊆ T.biUnion (fun t => C.filter (fun c => t ∈ B c)) := by
      intro c hc
      obtain ⟨hcC, hnd⟩ := Finset.mem_filter.mp hc
      obtain ⟨t, htBc, htT⟩ := Finset.not_disjoint_iff.mp hnd
      exact Finset.mem_biUnion.mpr ⟨t, htT, Finset.mem_filter.mpr ⟨hcC, htBc⟩⟩
    calc
      C_hit.card ≤ (T.biUnion (fun t => C.filter (fun c => t ∈ B c))).card :=
        Finset.card_le_card hsub
      _ ≤ ∑ t ∈ T, (C.filter (fun c => t ∈ B c)).card := Finset.card_biUnion_le
      _ ≤ ∑ _t ∈ T, n := Finset.sum_le_sum fun t _ => card_blocks_through_point hB hlin t
      _ = T.card * n := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 4 * n := Nat.mul_le_mul_right n hT
  have hcover :
      C_good.card ≤
        (C.filter (fun c => Disjoint (B c) T ∧
          2 ≤ ((B c).filter (fun x => adj p x ∧ adj q x)).card)).card + C_hit.card := by
    have hsub :
        C_good ⊆
          C.filter (fun c => Disjoint (B c) T ∧
            2 ≤ ((B c).filter (fun x => adj p x ∧ adj q x)).card) ∪ C_hit := by
      intro c hc
      obtain ⟨hcC, h2⟩ := Finset.mem_filter.mp hc
      by_cases hd : Disjoint (B c) T
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hcC, hd, h2⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hcC, hd⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hE_cast : ((E_pq (p, q)).card : ℝ) ≤ 12 * (C_good.card : ℝ) := by exact_mod_cast hE_le_good
  have hhit_cast : (C_hit.card : ℝ) ≤ 4 * (n : ℝ) := by exact_mod_cast hhit_le
  have hcov_cast :
      (C_good.card : ℝ) ≤
        ((C.filter (fun c => Disjoint (B c) T ∧
          2 ≤ ((B c).filter (fun x => adj p x ∧ adj q x)).card)).card : ℝ) +
          (C_hit.card : ℝ) := by
    exact_mod_cast hcover
  have htau_n : 120 < (n : ℝ) * τ ^ 2 := (div_lt_iff₀ (by positivity)).mp hn_big
  nlinarith
