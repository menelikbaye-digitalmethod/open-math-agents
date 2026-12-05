import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1_H2_R2_H2_R1
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R2.H2.R1.H2.R2.H2.R1.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R2.H2.R1.H2.R2.H2.R1
-- Credit: @cristian-frunze
--
-- Write f s for the number of 3-term progressions of step s in B (zero unless m divides s). In a
-- 4-AP-free set these progressions are pairwise disjoint, so f s <= card B / 3 and a sum of f over
-- any set of steps is the sum over levels j < card B / 3 of the number of steps with f s > j.
-- Deleting at most r steps from a triadic band lowers each level count by at most r, which is the
-- lower bound. Deleting a set of min r (band size) steps with the largest f lowers each level count
-- by exactly r (truncated at zero), which gives the optimal selectors; unused selector slots are
-- padded with 3 ^ i, which then already lies in the deleted set or outside [1, N].

namespace E142BandSelect

open Finset

/-- A 4-AP-free set has no four points in progression. Adapted from no_ap3_of_free of the pending
reduction file Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R2.H2.R1.H2.R3 (by pmcao), with
3 replaced by 4. -/
lemma no_ap4_of_free {D : Finset ℕ} (hD : (D : Set ℕ).IsAPOfLengthFree 4)
    {u t : ℕ} (ht : 0 < t) (h0 : u ∈ D) (h1 : u + t ∈ D) (h2 : u + 2 * t ∈ D)
    (h3 : u + 3 * t ∈ D) : False := by
  let f : ℕ → ℕ := fun i => u + i * t
  let T : Finset ℕ := (Finset.range 4).image f
  have hf : Function.Injective f := fun i j hij =>
    Nat.eq_of_mul_eq_mul_right ht (Nat.add_left_cancel hij)
  have hT : ((T : Finset ℕ) : Set ℕ) = {u + n • t | (n : ℕ) (_ : (n : ℕ∞) < (4 : ℕ∞))} := by
    ext x
    simp [T, f]
  have hcard : T.card = 4 := by simp [T, Finset.card_image_of_injective _ hf]
  have hsub : (T : Set ℕ) ⊆ (D : Set ℕ) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have hi4 : i < 4 := Finset.mem_range.mp hi
    interval_cases i
    · simpa [f] using h0
    · simpa [f] using h1
    · simpa [f] using h2
    · simpa [f] using h3
  have hk : (1 : ℕ∞) < (4 : ℕ∞) := by norm_num
  exact hk.not_ge (hD _ hsub ⟨u, t, by simp [hcard], hT⟩)

/-- In a 4-AP-free set the 3-term progressions of one step are pairwise disjoint. -/
lemma three_mul_starts_le {B : Finset ℕ} (hB : (B : Set ℕ).IsAPOfLengthFree 4) {s : ℕ}
    (hs : 0 < s) : 3 * (B.filter fun x => x + s ∈ B ∧ x + 2 * s ∈ B).card ≤ B.card := by
  obtain ⟨St, hSt⟩ : ∃ St, St = B.filter fun x => x + s ∈ B ∧ x + 2 * s ∈ B := ⟨_, rfl⟩
  rw [← hSt]
  have hm : ∀ x, x ∈ St ↔ x ∈ B ∧ x + s ∈ B ∧ x + 2 * s ∈ B := by
    intro x
    rw [hSt, Finset.mem_filter]
  have key : ∀ x ∈ St, ∀ y ∈ St, x ≠ y + s := by
    intro x hx y hy h
    obtain ⟨-, -, hx2⟩ := (hm x).mp hx
    obtain ⟨hy0, hy1, hy2⟩ := (hm y).mp hy
    refine no_ap4_of_free hB hs hy0 hy1 hy2 ?_
    have e : y + 3 * s = x + 2 * s := by omega
    rw [e]
    exact hx2
  have key2 : ∀ x ∈ St, ∀ y ∈ St, x ≠ y + 2 * s := by
    intro x hx y hy h
    obtain ⟨-, hx1, -⟩ := (hm x).mp hx
    obtain ⟨hy0, hy1, hy2⟩ := (hm y).mp hy
    refine no_ap4_of_free hB hs hy0 hy1 hy2 ?_
    have e : y + 3 * s = x + s := by omega
    rw [e]
    exact hx1
  have d1 : Disjoint St (St.image (fun x => x + s)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hx'
    exact key x hx y hy hyx.symm
  have d2 : Disjoint (St ∪ St.image (fun x => x + s)) (St.image (fun x => x + 2 * s)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hx'
    have hyx' : y + 2 * s = x := hyx
    rcases Finset.mem_union.mp hx with h | h
    · exact key2 x h y hy hyx'.symm
    · obtain ⟨z, hz, hzx⟩ := Finset.mem_image.mp h
      have hzx' : z + s = x := hzx
      exact key z hz y hy (by omega)
  have c1 : (St.image (fun x => x + s)).card = St.card :=
    Finset.card_image_of_injective _ (fun a b h => Nat.add_right_cancel h)
  have c2 : (St.image (fun x => x + 2 * s)).card = St.card :=
    Finset.card_image_of_injective _ (fun a b h => Nat.add_right_cancel h)
  have hsub : (St ∪ St.image (fun x => x + s)) ∪ St.image (fun x => x + 2 * s) ⊆ B := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · rcases Finset.mem_union.mp h with h | h
      · exact ((hm x).mp h).1
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
        exact ((hm y).mp hy).2.1
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
      exact ((hm y).mp hy).2.2
  have hle := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint d2, Finset.card_union_of_disjoint d1, c1, c2] at hle
  omega

/-- A set of `k` points of `S` on which `f` is at least as large as outside. -/
lemma exists_top (S : Finset ℕ) (f : ℕ → ℕ) : ∀ k : ℕ, k ≤ S.card →
    ∃ D : Finset ℕ, D ⊆ S ∧ D.card = k ∧ ∀ a ∈ D, ∀ b ∈ S, b ∉ D → f b ≤ f a := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨∅, Finset.empty_subset _, Finset.card_empty,
      fun a ha => absurd ha (Finset.notMem_empty a)⟩
  | succ k ih =>
    intro hk
    obtain ⟨D, hDS, hDc, hDtop⟩ := ih (by omega)
    have hne : (S \ D).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset hDS]
      omega
    obtain ⟨b, hb, hbmax⟩ := Finset.exists_max_image (S \ D) f hne
    have hbS := (Finset.mem_sdiff.mp hb).1
    have hbD := (Finset.mem_sdiff.mp hb).2
    refine ⟨insert b D, ?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | h
      · exact hbS
      · exact hDS h
    · rw [Finset.card_insert_of_notMem hbD, hDc]
    · intro a ha c hc hcn
      have hcD : c ∉ D := fun h => hcn (Finset.mem_insert_of_mem h)
      rcases Finset.mem_insert.mp ha with rfl | h
      · exact hbmax c (Finset.mem_sdiff.mpr ⟨hc, hcD⟩)
      · exact hDtop a h c hc hcD

/-- Removing at most `r` points lowers a level count by at most `r`. -/
lemma level_ge (S D : Finset ℕ) (f : ℕ → ℕ) (r j : ℕ) (hD : D.card ≤ r) :
    (S.filter fun s => j < f s).card - r ≤ ((S \ D).filter fun s => j < f s).card := by
  have hsub : (S.filter fun s => j < f s) ⊆ ((S \ D).filter fun s => j < f s) ∪ D := by
    intro x hx
    obtain ⟨hxS, hxf⟩ := Finset.mem_filter.mp hx
    by_cases hxD : x ∈ D
    · exact Finset.mem_union_right _ hxD
    · exact Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hxS, hxD⟩, hxf⟩)
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le ((S \ D).filter fun s => j < f s) D
  omega

/-- Removing a top set of `min r (card S)` points lowers every level count by exactly `r`,
truncated at zero. -/
lemma level_eq (S D : Finset ℕ) (f : ℕ → ℕ) (r j : ℕ) (hDS : D ⊆ S)
    (hcard : D.card = min r S.card)
    (htop : ∀ a ∈ D, ∀ b ∈ S, b ∉ D → f b ≤ f a) :
    ((S \ D).filter fun s => j < f s).card = (S.filter fun s => j < f s).card - r := by
  by_cases hA : ∃ a ∈ D, f a ≤ j
  · obtain ⟨a, haD, haj⟩ := hA
    have hX : ((S \ D).filter fun s => j < f s) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro b hb
      obtain ⟨hbS, hbD⟩ := Finset.mem_sdiff.mp hb
      have h := htop a haD b hbS hbD
      omega
    have hL : (S.filter fun s => j < f s) ⊆ D := by
      intro b hb
      obtain ⟨hbS, hbf⟩ := Finset.mem_filter.mp hb
      by_contra hbD
      have h := htop a haD b hbS hbD
      omega
    have h1 := Finset.card_le_card hL
    have h2 : D.card ≤ r := by
      rw [hcard]
      exact Nat.min_le_left _ _
    rw [hX, Finset.card_empty]
    omega
  · have hA' : ∀ a ∈ D, j < f a := by
      intro a ha
      by_contra hlt
      exact hA ⟨a, ha, by omega⟩
    by_cases hr : r ≤ S.card
    · have hDr : D.card = r := by
        rw [hcard]
        exact Nat.min_eq_left hr
      have hDL : D ⊆ S.filter fun s => j < f s := by
        intro a ha
        exact Finset.mem_filter.mpr ⟨hDS ha, hA' a ha⟩
      have hX : ((S \ D).filter fun s => j < f s) = (S.filter fun s => j < f s) \ D := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_sdiff]
        tauto
      rw [hX, Finset.card_sdiff_of_subset hDL, hDr]
    · have hDS' : D.card = S.card := by
        rw [hcard]
        exact Nat.min_eq_right (by omega)
      have hDeq : D = S := Finset.eq_of_subset_of_card_le hDS (by omega)
      have h1 : (S.filter fun s => j < f s).card ≤ S.card := Finset.card_filter_le _ _
      rw [hDeq, Finset.sdiff_self, Finset.filter_empty, Finset.card_empty]
      omega

/-- A sum of values bounded by `K` is the sum of its level counts. -/
lemma sum_eq_levels (T : Finset ℕ) (f : ℕ → ℕ) (K : ℕ) (hK : ∀ s ∈ T, f s ≤ K) :
    ∑ s ∈ T, f s = ∑ j ∈ range K, (T.filter fun s => j < f s).card := by
  have h1 : ∀ j ∈ range K,
      (T.filter fun s => j < f s).card = ∑ s ∈ T, if j < f s then 1 else 0 :=
    fun j _ => Finset.card_filter _ _
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun s hs => ?_)
  rw [← Finset.card_filter]
  have hr : (range K).filter (fun j => j < f s) = range (f s) := by
    ext j
    have hle := hK s hs
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hr, Finset.card_range]

/-- The mass left after deleting `D i` from band `i`, written band by band and level by level. -/
lemma band_identity (V : Finset ℕ) (f band : ℕ → ℕ) (I : Finset ℕ) (K : ℕ)
    (hI : ∀ s ∈ V, band s ∈ I) (hK : ∀ s ∈ V, f s ≤ K) (D : ℕ → Finset ℕ) :
    ∑ s ∈ V.filter (fun s => s ∉ D (band s)), f s =
      ∑ i ∈ I, ∑ j ∈ range K,
        (((V.filter fun s => band s = i) \ D i).filter fun s => j < f s).card := by
  have hmaps : ∀ s ∈ V.filter (fun s => s ∉ D (band s)), band s ∈ I :=
    fun s hs => hI s (Finset.mem_filter.mp hs).1
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hset : (V.filter (fun s => s ∉ D (band s))).filter (fun s => band s = i) =
      (V.filter fun s => band s = i) \ D i := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · rintro ⟨⟨hx, hxD⟩, hb⟩
      exact ⟨⟨hx, hb⟩, by rw [← hb]; exact hxD⟩
    · rintro ⟨⟨hx, hb⟩, hxD⟩
      exact ⟨⟨hx, by rw [hb]; exact hxD⟩, hb⟩
  rw [hset]
  apply sum_eq_levels
  intro s hs
  exact hK s (Finset.mem_filter.mp (Finset.mem_sdiff.mp hs).1).1

/-- Band-by-band optimal deletion: the truncated level sums are attained by top sets and are a
lower bound for every deletion of at most `r` points per band. -/
theorem band_main (V : Finset ℕ) (f band : ℕ → ℕ) (I : Finset ℕ) (K r : ℕ)
    (hI : ∀ s ∈ V, band s ∈ I) (hK : ∀ s ∈ V, f s ≤ K) :
    (∃ D : ℕ → Finset ℕ, (∀ i, D i ⊆ V.filter (fun s => band s = i)) ∧
        (∀ i, (D i).card = min r (V.filter (fun s => band s = i)).card) ∧
        ∑ s ∈ V.filter (fun s => s ∉ D (band s)), f s =
          ∑ i ∈ I, ∑ j ∈ range K, ((V.filter fun s => band s = i ∧ j < f s).card - r)) ∧
    (∀ D : ℕ → Finset ℕ, (∀ i, (D i).card ≤ r) →
        ∑ i ∈ I, ∑ j ∈ range K, ((V.filter fun s => band s = i ∧ j < f s).card - r) ≤
        ∑ s ∈ V.filter (fun s => s ∉ D (band s)), f s) := by
  have hff : ∀ i j, (V.filter fun s => band s = i ∧ j < f s) =
      (V.filter fun s => band s = i).filter fun s => j < f s := by
    intro i j
    rw [Finset.filter_filter]
  constructor
  · have hex : ∀ i, ∃ D : Finset ℕ, D ⊆ V.filter (fun s => band s = i) ∧
        D.card = min r (V.filter (fun s => band s = i)).card ∧
        ∀ a ∈ D, ∀ b ∈ V.filter (fun s => band s = i), b ∉ D → f b ≤ f a :=
      fun i => exists_top _ f _ (Nat.min_le_right _ _)
    choose D hD1 hD2 hD3 using hex
    refine ⟨D, hD1, hD2, ?_⟩
    rw [band_identity V f band I K hI hK D]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    rw [hff, level_eq _ (D i) f r j (hD1 i) (hD2 i) (hD3 i)]
  · intro D hD
    rw [band_identity V f band I K hI hK D]
    refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => ?_))
    rw [hff]
    exact level_ge _ (D i) f r j (hD i)

/-- The residual triple count as a sum of multiplicities over the surviving differences. -/
lemma residual_eq (B V : Finset ℕ) (m : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((B ×ˢ V).filter
      (fun p : ℕ × ℕ => p.1 + p.2 ∈ B ∧ p.1 + 2 * p.2 ∈ B ∧ m ∣ p.2 ∧ P p.2)).card =
      ∑ s ∈ V.filter P,
        (if m ∣ s then (B.filter fun x => x + s ∈ B ∧ x + 2 * s ∈ B).card else 0) := by
  rw [Finset.card_filter, Finset.sum_product, Finset.sum_comm, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  by_cases hP : P s
  · by_cases hm : m ∣ s
    · rw [if_pos hP, if_pos hm, Finset.card_filter]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      exact if_congr ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, hm, hP⟩⟩ rfl rfl
    · rw [if_pos hP, if_neg hm]
      apply Finset.sum_eq_zero
      intro x _
      exact if_neg (fun h => hm h.2.2.1)
  · rw [if_neg hP]
    apply Finset.sum_eq_zero
    intro x _
    exact if_neg (fun h => hP h.2.2.2)

/-- A set of at most `r` numbers is listed by `Fin r`, padding with a default value. -/
lemma exists_enum (D : Finset ℕ) (r c : ℕ) (hD : D.card ≤ r) :
    ∃ g : Fin r → ℕ, (∀ u, g u ∈ D ∨ (g u = c ∧ D.card < r)) ∧ ∀ a ∈ D, ∃ u, g u = a := by
  refine ⟨fun u => D.toList.getD u.val c, ?_, ?_⟩
  · intro u
    by_cases hu : u.val < D.toList.length
    · left
      show D.toList.getD u.val c ∈ D
      rw [List.getD_eq_getElem _ _ hu, ← Finset.mem_toList]
      exact List.getElem_mem hu
    · right
      have hu2 := hu
      rw [Finset.length_toList] at hu2
      have hlt := u.isLt
      exact ⟨List.getD_eq_default _ _ (by omega), by omega⟩
  · intro a ha
    obtain ⟨n, hn, hna⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr ha)
    have hn2 := hn
    rw [Finset.length_toList] at hn2
    refine ⟨⟨n, by omega⟩, ?_⟩
    show D.toList.getD n c = a
    rw [List.getD_eq_getElem _ _ hn]
    exact hna

/-- The statement of the step with its abbreviations unfolded. -/
theorem band_select (N m r : ℕ) (B : Finset ℕ) (hfree : (B : Set ℕ).IsAPOfLengthFree 4) :
    (∃ d : Fin r → ℕ → ℕ, (∀ u i, 3 ^ i ≤ d u i ∧ d u i < 3 ^ (i + 1)) ∧
      ((B ×ˢ Icc 1 N).filter (fun p : ℕ × ℕ => p.1 + p.2 ∈ B ∧ p.1 + 2 * p.2 ∈ B ∧ m ∣ p.2 ∧
        ∀ u, p.2 ≠ d u (Nat.log 3 p.2))).card =
      ∑ i ∈ range (N + 1), ∑ j ∈ range (B.card / 3),
        (((Icc 1 N).filter fun s => Nat.log 3 s = i ∧
          j < (if m ∣ s then (B.filter fun x => x + s ∈ B ∧ x + 2 * s ∈ B).card else 0)).card
            - r)) ∧
    ∀ e : Fin r → ℕ → ℕ, (∀ u i, 3 ^ i ≤ e u i ∧ e u i < 3 ^ (i + 1)) →
      ∑ i ∈ range (N + 1), ∑ j ∈ range (B.card / 3),
        (((Icc 1 N).filter fun s => Nat.log 3 s = i ∧
          j < (if m ∣ s then (B.filter fun x => x + s ∈ B ∧ x + 2 * s ∈ B).card else 0)).card
            - r) ≤
      ((B ×ˢ Icc 1 N).filter (fun p : ℕ × ℕ => p.1 + p.2 ∈ B ∧ p.1 + 2 * p.2 ∈ B ∧ m ∣ p.2 ∧
        ∀ u, p.2 ≠ e u (Nat.log 3 p.2))).card := by
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℕ, ∀ s, f s =
      (if m ∣ s then (B.filter fun x => x + s ∈ B ∧ x + 2 * s ∈ B).card else 0) :=
    ⟨_, fun _ => rfl⟩
  have hI : ∀ s ∈ Icc 1 N, Nat.log 3 s ∈ range (N + 1) := by
    intro s hs
    have h1 := Finset.mem_Icc.mp hs
    have h2 : Nat.log 3 s ≤ s := Nat.log_le_self 3 s
    rw [Finset.mem_range]
    omega
  have hK : ∀ s ∈ Icc 1 N, f s ≤ B.card / 3 := by
    intro s hs
    have h1 := (Finset.mem_Icc.mp hs).1
    rw [hf]
    by_cases hm : m ∣ s
    · rw [if_pos hm, Nat.le_div_iff_mul_le (by norm_num)]
      have h3 := three_mul_starts_le hfree (s := s) (by omega)
      omega
    · rw [if_neg hm]
      exact Nat.zero_le _
  obtain ⟨hA, hBd⟩ := band_main (Icc 1 N) f (Nat.log 3) (range (N + 1)) (B.card / 3) r hI hK
  constructor
  · obtain ⟨D, hD1, hD2, hDsum⟩ := hA
    have hDle : ∀ i, (D i).card ≤ r := fun i => by
      rw [hD2 i]
      exact Nat.min_le_left _ _
    have hen : ∀ i, ∃ g : Fin r → ℕ,
        (∀ u, g u ∈ D i ∨ (g u = 3 ^ i ∧ (D i).card < r)) ∧ ∀ a ∈ D i, ∃ u, g u = a :=
      fun i => exists_enum (D i) r (3 ^ i) (hDle i)
    choose g hg1 hg2 using hen
    refine ⟨fun u i => g i u, ?_, ?_⟩
    · intro u i
      show 3 ^ i ≤ g i u ∧ g i u < 3 ^ (i + 1)
      rcases hg1 i u with h | ⟨h, -⟩
      · have hmem := Finset.mem_filter.mp (hD1 i h)
        have hpos := (Finset.mem_Icc.mp hmem.1).1
        have hlog : Nat.log 3 (g i u) = i := hmem.2
        have h1 := Nat.pow_log_le_self 3 (x := g i u) (by omega)
        have h2 := Nat.lt_pow_succ_log_self (b := 3) (by norm_num) (g i u)
        rw [hlog] at h1 h2
        exact ⟨h1, h2⟩
      · rw [h]
        exact ⟨le_refl _, Nat.pow_lt_pow_right (by norm_num) (by omega)⟩
    · show ((B ×ˢ Icc 1 N).filter (fun p : ℕ × ℕ => p.1 + p.2 ∈ B ∧ p.1 + 2 * p.2 ∈ B ∧ m ∣ p.2 ∧
        ∀ u, p.2 ≠ g (Nat.log 3 p.2) u)).card = _
      rw [residual_eq B (Icc 1 N) m (fun s => ∀ u, s ≠ g (Nat.log 3 s) u)]
      simp only [← hf]
      rw [← hDsum]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      apply Finset.filter_congr
      intro s hs
      constructor
      · intro hall hsD
        obtain ⟨u, hu⟩ := hg2 _ s hsD
        exact hall u hu.symm
      · intro hsD u hsu
        rcases hg1 (Nat.log 3 s) u with h | ⟨-, hlt⟩
        · have e : g (Nat.log 3 s) u = s := hsu.symm
          rw [e] at h
          exact hsD h
        · have hc := hD2 (Nat.log 3 s)
          have hDeq : D (Nat.log 3 s) = (Icc 1 N).filter (fun t => Nat.log 3 t = Nat.log 3 s) := by
            apply Finset.eq_of_subset_of_card_le (hD1 _)
            rcases Nat.le_total r ((Icc 1 N).filter (fun t => Nat.log 3 t = Nat.log 3 s)).card
              with hr | hr
            · rw [Nat.min_eq_left hr] at hc
              omega
            · rw [Nat.min_eq_right hr] at hc
              omega
          apply hsD
          rw [hDeq]
          exact Finset.mem_filter.mpr ⟨hs, rfl⟩
  · intro e _
    rw [residual_eq B (Icc 1 N) m (fun s => ∀ u, s ≠ e u (Nat.log 3 s))]
    simp only [← hf]
    have hDe : ∀ i, ((Finset.univ.image (fun u : Fin r => e u i)) : Finset ℕ).card ≤ r := by
      intro i
      refine le_trans Finset.card_image_le ?_
      rw [Finset.card_univ, Fintype.card_fin]
    have h := hBd (fun i => Finset.univ.image (fun u : Fin r => e u i)) hDe
    refine le_trans h (le_of_eq ?_)
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    apply Finset.filter_congr
    intro s _
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    constructor
    · intro h1 u hu
      exact h1 u hu.symm
    · intro h1 u hu
      exact h1 u hu.symm

end E142BandSelect

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1_H2_R2_H2_R1.H1 := by
  intro N m r B hfree
  exact E142BandSelect.band_select N m r B hfree
