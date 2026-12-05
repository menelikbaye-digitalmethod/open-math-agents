import OMAReductions.R_Erdos101_erdos_101_R3_H2_R5_H2_R2
import Mathlib

/-!
# Box Supersaturation for 2-to-1 Labelled Bipartite Graphs (`Erdos101.R3.H2.R5.H2.R2.H1`)

Proves `OMA.R_Erdos101_erdos_101_R3_H2_R5_H2_R2.H1`:
1. Split `S = S₀ ∪ S₁` and `T = T₀ ∪ T₁` so `f` is injective on each `Sᵢ` and `g` is injective on
   each `Tⱼ`, then pick a dense pair `(S', T')` with `|(D ∩ (S' ×ˢ T'))| ≥ (η / 4) n²`.
2. Project `D' := D ∩ (S' ×ˢ T')` injectively to `E ⊆ B⁴` with `|E| ≥ (η / 4) n²`.
3. Apply four rounds of the polymorphic Cauchy-Schwarz doubling lemma `exists_double` to obtain
   `≥ (|E| / |B|⁴)¹⁶ |B|⁸` labelled boxes `z : Fin 4 → Fin 2 → ℝ²` all of whose 16 edges lie in `E`.
4. At most `56 |B|⁷` boxes have a repeated label among their 8 coordinates; subtracting them leaves
   `≥ δ n⁴` injective boxes, whose lifts `(s i j, t k l)` lie in `D` by injectivity of `f, g` on `S', T'`.
-/

namespace R3H2R5H2R2H1

open Finset
open scoped Classical BigOperators

private lemma split_two_fibres {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (f : α → β) (hf : ∀ e, (S.filter (fun x => f x = e)).card ≤ 2) :
    ∃ S₀ S₁ : Finset α, S₀ ⊆ S ∧ S₁ ⊆ S ∧ S = S₀ ∪ S₁ ∧
      Set.InjOn f (S₀ : Set α) ∧ Set.InjOn f (S₁ : Set α) := by
  have hex : ∀ e ∈ S.image f, ∃ x ∈ S, f x = e := fun e he => Finset.mem_image.mp he
  let S₀ : Finset α := (S.image f).attach.image (fun e => (hex e.1 e.2).choose)
  let S₁ : Finset α := S \ S₀
  have hS₀S : S₀ ⊆ S := by
    intro x hx
    obtain ⟨⟨e, he⟩, _, rfl⟩ := Finset.mem_image.mp hx
    exact (hex e he).choose_spec.1
  have hS₁S : S₁ ⊆ S := Finset.sdiff_subset
  have hunion : S = S₀ ∪ S₁ := (Finset.union_sdiff_of_subset hS₀S).symm
  have hinj0 : Set.InjOn f (S₀ : Set α) := by
    intro x₁ hx₁ x₂ hx₂ hfeq
    obtain ⟨⟨e₁, he₁⟩, _, rfl⟩ := Finset.mem_image.mp hx₁
    obtain ⟨⟨e₂, he₂⟩, _, rfl⟩ := Finset.mem_image.mp hx₂
    have heq1 : f (hex e₁ he₁).choose = e₁ := (hex e₁ he₁).choose_spec.2
    have heq2 : f (hex e₂ he₂).choose = e₂ := (hex e₂ he₂).choose_spec.2
    have he : e₁ = e₂ := by rw [← heq1, ← heq2, hfeq]
    subst he
    rfl
  have hinj1 : Set.InjOn f (S₁ : Set α) := by
    intro x₁ hx₁ x₂ hx₂ hfeq
    by_contra hne
    obtain ⟨hx₁S, hx₁not⟩ := Finset.mem_sdiff.mp hx₁
    obtain ⟨hx₂S, hx₂not⟩ := Finset.mem_sdiff.mp hx₂
    set e := f x₁
    have he : e ∈ S.image f := Finset.mem_image_of_mem f hx₁S
    set x₀ := (hex e he).choose
    have hx₀S : x₀ ∈ S := (hex e he).choose_spec.1
    have hx₀f : f x₀ = e := (hex e he).choose_spec.2
    have hx₀mem : x₀ ∈ S₀ := Finset.mem_image.mpr ⟨⟨e, he⟩, Finset.mem_attach _ _, rfl⟩
    have h01 : x₀ ≠ x₁ := fun h => hx₁not (h ▸ hx₀mem)
    have h02 : x₀ ≠ x₂ := fun h => hx₂not (h ▸ hx₀mem)
    have hsub : ({x₀, x₁, x₂} : Finset α) ⊆ S.filter (fun x => f x = e) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hx₀S, hx₀f⟩
      · exact Finset.mem_filter.mpr ⟨hx₁S, rfl⟩
      · exact Finset.mem_filter.mpr ⟨hx₂S, hfeq.symm⟩
    have hcard3 : ({x₀, x₁, x₂} : Finset α).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hne]
      · simp [h01, h02]
    have hle := hf e
    have h3le := hcard3 ▸ Finset.card_le_card hsub
    omega
  exact ⟨S₀, S₁, hS₀S, hS₁S, hunion, hinj0, hinj1⟩

private lemma exists_double {α β : Type*} [DecidableEq α] [DecidableEq β]
    {U : Finset α} {V : Finset β} {E : Finset (α × β)} (hE : E ⊆ U ×ˢ V) :
    ∃ E' : Finset ((α × α) × β),
      E' ⊆ (U ×ˢ U) ×ˢ V ∧
      (E.card : ℝ) ^ 2 ≤ (V.card : ℝ) * (E'.card : ℝ) ∧
      ∀ p ∈ E', (p.1.1, p.2) ∈ E ∧ (p.1.2, p.2) ∈ E := by
  let E' : Finset ((α × α) × β) :=
    ((U ×ˢ U) ×ˢ V).filter (fun p => (p.1.1, p.2) ∈ E ∧ (p.1.2, p.2) ∈ E)
  refine ⟨E', Finset.filter_subset _ _, ?_, fun p hp => (Finset.mem_filter.mp hp).2⟩
  let deg : β → ℕ := fun v => (U.filter (fun u => (u, v) ∈ E)).card
  have hsum1 : E.card = ∑ v ∈ V, deg v := by
    have hEeq : E = V.biUnion (fun v => (U.filter (fun u => (u, v) ∈ E)).image (fun u => (u, v))) := by
      ext ⟨u, v⟩
      simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Prod.mk.injEq]
      constructor
      · intro h
        have hv := (Finset.mem_product.mp (hE h)).2
        have hu := (Finset.mem_product.mp (hE h)).1
        exact ⟨v, hv, u, ⟨hu, h⟩, rfl, rfl⟩
      · rintro ⟨v', _, u', ⟨_, h⟩, rfl, rfl⟩
        exact h
    rw [hEeq, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun v _ => ?_
      exact Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)
    · intro v₁ _ v₂ _ hne
      refine Finset.disjoint_left.mpr fun p hp₁ hp₂ => ?_
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp₁
      obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hp₂
      exact hne (Prod.mk.inj heq).2.symm
  have hsum2 : E'.card = ∑ v ∈ V, deg v ^ 2 := by
    let slice : β → Finset ((α × α) × β) := fun v =>
      ((U.filter (fun u => (u, v) ∈ E)) ×ˢ (U.filter (fun u => (u, v) ∈ E))).image (fun uu => (uu, v))
    have hEq : E' = V.biUnion slice := by
      ext ⟨⟨u₁, u₂⟩, v⟩
      simp only [E', Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_image,
        slice, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨hu₁, hu₂⟩, hv⟩, h1, h2⟩
        exact ⟨v, hv, (u₁, u₂), ⟨⟨hu₁, h1⟩, ⟨hu₂, h2⟩⟩, rfl, rfl⟩
      · rintro ⟨v', hv', ⟨u₁', u₂'⟩, ⟨⟨hu₁, h1⟩, ⟨hu₂, h2⟩⟩, heq1, rfl⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq1
        exact ⟨⟨⟨hu₁, hu₂⟩, hv'⟩, h1, h2⟩
    rw [hEq, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
        Finset.card_product, sq]
    · intro v₁ _ v₂ _ hne
      refine Finset.disjoint_left.mpr fun p hp₁ hp₂ => ?_
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp₁
      obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hp₂
      exact hne (Prod.mk.inj heq).2.symm
  rw [hsum1, hsum2, Nat.cast_sum, Nat.cast_sum]
  simpa only [Nat.cast_pow] using (sq_sum_le_card_mul_sum_sq (s := V) (f := fun v => (deg v : ℝ)))

private def toBox {α : Type*} (q : (α × α) × (α × α) × (α × α) × (α × α)) :
    Fin 4 → Fin 2 → α := fun i j =>
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ => q.1.1
  | ⟨0, _⟩, ⟨1, _⟩ => q.1.2
  | ⟨1, _⟩, ⟨0, _⟩ => q.2.1.1
  | ⟨1, _⟩, ⟨1, _⟩ => q.2.1.2
  | ⟨2, _⟩, ⟨0, _⟩ => q.2.2.1.1
  | ⟨2, _⟩, ⟨1, _⟩ => q.2.2.1.2
  | ⟨3, _⟩, ⟨0, _⟩ => q.2.2.2.1
  | ⟨3, _⟩, ⟨1, _⟩ => q.2.2.2.2

private lemma toBox_0 {α : Type*} (q : (α × α) × (α × α) × (α × α) × (α × α)) (i : Fin 2) :
    toBox q 0 i = if i = 0 then q.1.1 else q.1.2 := by fin_cases i <;> rfl

private lemma toBox_1 {α : Type*} (q : (α × α) × (α × α) × (α × α) × (α × α)) (i : Fin 2) :
    toBox q 1 i = if i = 0 then q.2.1.1 else q.2.1.2 := by fin_cases i <;> rfl

private lemma toBox_2 {α : Type*} (q : (α × α) × (α × α) × (α × α) × (α × α)) (i : Fin 2) :
    toBox q 2 i = if i = 0 then q.2.2.1.1 else q.2.2.1.2 := by fin_cases i <;> rfl

private lemma toBox_3 {α : Type*} (q : (α × α) × (α × α) × (α × α) × (α × α)) (i : Fin 2) :
    toBox q 3 i = if i = 0 then q.2.2.2.1 else q.2.2.2.2 := by fin_cases i <;> rfl

private lemma toBox_injective {α : Type*} : Function.Injective (@toBox α) := by
  rintro ⟨⟨a0, a1⟩, ⟨b0, b1⟩, ⟨c0, c1⟩, ⟨d0, d1⟩⟩ ⟨⟨a0', a1'⟩, ⟨b0', b1'⟩, ⟨c0', c1'⟩, ⟨d0', d1'⟩⟩ h
  have ha0 : a0 = a0' := congrFun (congrFun h 0) 0
  have ha1 : a1 = a1' := congrFun (congrFun h 0) 1
  have hb0 : b0 = b0' := congrFun (congrFun h 1) 0
  have hb1 : b1 = b1' := congrFun (congrFun h 1) 1
  have hc0 : c0 = c0' := congrFun (congrFun h 2) 0
  have hc1 : c1 = c1' := congrFun (congrFun h 2) 1
  have hd0 : d0 = d0' := congrFun (congrFun h 3) 0
  have hd1 : d1 = d1' := congrFun (congrFun h 3) 1
  rw [ha0, ha1, hb0, hb1, hc0, hc1, hd0, hd1]

private lemma box_supersat {α : Type*} [DecidableEq α]
    {B : Finset α} {E : Finset (α × α × α × α)}
    (hE_sub : E ⊆ B ×ˢ (B ×ˢ (B ×ˢ B))) (hm_pos : 0 < B.card) :
    ∃ Q_all : Finset (Fin 4 → Fin 2 → α),
      ((E.card : ℝ) / (B.card : ℝ) ^ 4) ^ 16 * (B.card : ℝ) ^ 8 ≤ (Q_all.card : ℝ) ∧
      ∀ z ∈ Q_all, (∀ i j, z i j ∈ B) ∧ ∀ i j k l, (z 0 i, z 1 j, z 2 k, z 3 l) ∈ E := by
  set m : ℕ := B.card
  have hm_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  obtain ⟨E₁, hE₁_sub, hCS1_raw, hE₁_mem⟩ := exists_double hE_sub
  have hCS1 : (E.card : ℝ) ^ 2 ≤ (m : ℝ) ^ 3 * (E₁.card : ℝ) := by
    have hc : ((B ×ˢ (B ×ˢ B)).card : ℝ) = (m : ℝ) ^ 3 := by
      simp only [Finset.card_product, Nat.cast_mul, m]; ring
    rwa [hc] at hCS1_raw
  let E₁' : Finset (α × ((α × α) × (α × α))) :=
    E₁.image (fun p => (p.2.1, (p.1, p.2.2)))
  have hE₁'_card : E₁'.card = E₁.card :=
    Finset.card_image_of_injective _ (by
      rintro ⟨x₁, y₁, z₁, w₁⟩ ⟨x₂, y₂, z₂, w₂⟩ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h; rfl)
  have hE₁'_sub : E₁' ⊆ B ×ˢ ((B ×ˢ B) ×ˢ (B ×ˢ B)) := by
    intro q hq
    obtain ⟨⟨⟨a0, a1⟩, b, c, d⟩, hp, rfl⟩ := Finset.mem_image.mp hq
    have hmem := hE₁_sub hp
    simp only [Finset.mem_product] at hmem ⊢
    tauto
  obtain ⟨E₂, hE₂_sub, hCS2_raw, hE₂_mem⟩ := exists_double hE₁'_sub
  have hCS2 : (E₁.card : ℝ) ^ 2 ≤ (m : ℝ) ^ 4 * (E₂.card : ℝ) := by
    have hc : (((B ×ˢ B) ×ˢ (B ×ˢ B)).card : ℝ) = (m : ℝ) ^ 4 := by
      simp only [Finset.card_product, Nat.cast_mul, m]; ring
    rw [hE₁'_card, hc] at hCS2_raw
    exact hCS2_raw
  let E₂' : Finset (α × ((α × α) × (α × α) × α)) :=
    E₂.image (fun p => (p.2.2.1, (p.2.1, p.1, p.2.2.2)))
  have hE₂'_card : E₂'.card = E₂.card :=
    Finset.card_image_of_injective _ (by
      rintro ⟨y₁, x₁, z₁, w₁⟩ ⟨y₂, x₂, z₂, w₂⟩ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h; rfl)
  have hE₂'_sub : E₂' ⊆ B ×ˢ ((B ×ˢ B) ×ˢ ((B ×ˢ B) ×ˢ B)) := by
    intro q hq
    obtain ⟨⟨y, x, z, w⟩, hp, rfl⟩ := Finset.mem_image.mp hq
    have hmem := hE₂_sub hp
    simp only [Finset.mem_product] at hmem ⊢
    tauto
  obtain ⟨E₃, hE₃_sub, hCS3_raw, hE₃_mem⟩ := exists_double hE₂'_sub
  have hCS3 : (E₂.card : ℝ) ^ 2 ≤ (m : ℝ) ^ 5 * (E₃.card : ℝ) := by
    have hc : (((B ×ˢ B) ×ˢ ((B ×ˢ B) ×ˢ B)).card : ℝ) = (m : ℝ) ^ 5 := by
      simp only [Finset.card_product, Nat.cast_mul, m]; ring
    rw [hE₂'_card, hc] at hCS3_raw
    exact hCS3_raw
  let E₃' : Finset (α × ((α × α) × (α × α) × (α × α))) :=
    E₃.image (fun p => (p.2.2.2, (p.2.1, p.2.2.1, p.1)))
  have hE₃'_card : E₃'.card = E₃.card :=
    Finset.card_image_of_injective _ (by
      rintro ⟨z₁, x₁, y₁, w₁⟩ ⟨z₂, x₂, y₂, w₂⟩ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h; rfl)
  have hE₃'_sub : E₃' ⊆ B ×ˢ ((B ×ˢ B) ×ˢ ((B ×ˢ B) ×ˢ (B ×ˢ B))) := by
    intro q hq
    obtain ⟨⟨z, x, y, w⟩, hp, rfl⟩ := Finset.mem_image.mp hq
    have hmem := hE₃_sub hp
    simp only [Finset.mem_product] at hmem ⊢
    tauto
  obtain ⟨E₄, hE₄_sub, hCS4_raw, hE₄_mem⟩ := exists_double hE₃'_sub
  have hCS4 : (E₃.card : ℝ) ^ 2 ≤ (m : ℝ) ^ 6 * (E₄.card : ℝ) := by
    have hc : (((B ×ˢ B) ×ˢ ((B ×ˢ B) ×ˢ (B ×ˢ B))).card : ℝ) = (m : ℝ) ^ 6 := by
      simp only [Finset.card_product, Nat.cast_mul, m]; ring
    rw [hE₃'_card, hc] at hCS4_raw
    exact hCS4_raw
  have hE₄_lb : ((E.card : ℝ) / (m : ℝ) ^ 4) ^ 16 * (m : ℝ) ^ 8 ≤ (E₄.card : ℝ) := by
    have hr1 : ((E.card : ℝ) / (m : ℝ) ^ 4) ^ 2 ≤ (E₁.card : ℝ) / (m : ℝ) ^ 5 := by
      rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      calc
        (E.card : ℝ) ^ 2 * (m : ℝ) ^ 5 ≤ ((m : ℝ) ^ 3 * (E₁.card : ℝ)) * (m : ℝ) ^ 5 :=
          mul_le_mul_of_nonneg_right hCS1 (by positivity)
        _ = (E₁.card : ℝ) * ((m : ℝ) ^ 4) ^ 2 := by ring
    have hr2 : ((E₁.card : ℝ) / (m : ℝ) ^ 5) ^ 2 ≤ (E₂.card : ℝ) / (m : ℝ) ^ 6 := by
      rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      calc
        (E₁.card : ℝ) ^ 2 * (m : ℝ) ^ 6 ≤ ((m : ℝ) ^ 4 * (E₂.card : ℝ)) * (m : ℝ) ^ 6 :=
          mul_le_mul_of_nonneg_right hCS2 (by positivity)
        _ = (E₂.card : ℝ) * ((m : ℝ) ^ 5) ^ 2 := by ring
    have hr3 : ((E₂.card : ℝ) / (m : ℝ) ^ 6) ^ 2 ≤ (E₃.card : ℝ) / (m : ℝ) ^ 7 := by
      rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      calc
        (E₂.card : ℝ) ^ 2 * (m : ℝ) ^ 7 ≤ ((m : ℝ) ^ 5 * (E₃.card : ℝ)) * (m : ℝ) ^ 7 :=
          mul_le_mul_of_nonneg_right hCS3 (by positivity)
        _ = (E₃.card : ℝ) * ((m : ℝ) ^ 6) ^ 2 := by ring
    have hr4 : ((E₃.card : ℝ) / (m : ℝ) ^ 7) ^ 2 ≤ (E₄.card : ℝ) / (m : ℝ) ^ 8 := by
      rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      calc
        (E₃.card : ℝ) ^ 2 * (m : ℝ) ^ 8 ≤ ((m : ℝ) ^ 6 * (E₄.card : ℝ)) * (m : ℝ) ^ 8 :=
          mul_le_mul_of_nonneg_right hCS4 (by positivity)
        _ = (E₄.card : ℝ) * ((m : ℝ) ^ 7) ^ 2 := by ring
    have hpow16 : ((E.card : ℝ) / (m : ℝ) ^ 4) ^ 16 ≤ (E₄.card : ℝ) / (m : ℝ) ^ 8 := by
      have h4 : ((E.card : ℝ) / (m : ℝ) ^ 4) ^ 4 ≤ (E₂.card : ℝ) / (m : ℝ) ^ 6 := by
        calc
          ((E.card : ℝ) / (m : ℝ) ^ 4) ^ 4 = (((E.card : ℝ) / (m : ℝ) ^ 4) ^ 2) ^ 2 := by ring
          _ ≤ ((E₁.card : ℝ) / (m : ℝ) ^ 5) ^ 2 := pow_le_pow_left₀ (by positivity) hr1 2
          _ ≤ (E₂.card : ℝ) / (m : ℝ) ^ 6 := hr2
      have h8 : ((E.card : ℝ) / (m : ℝ) ^ 4) ^ 8 ≤ (E₃.card : ℝ) / (m : ℝ) ^ 7 := by
        calc
          ((E.card : ℝ) / (m : ℝ) ^ 4) ^ 8 = (((E.card : ℝ) / (m : ℝ) ^ 4) ^ 4) ^ 2 := by ring
          _ ≤ ((E₂.card : ℝ) / (m : ℝ) ^ 6) ^ 2 := pow_le_pow_left₀ (by positivity) h4 2
          _ ≤ (E₃.card : ℝ) / (m : ℝ) ^ 7 := hr3
      calc
        ((E.card : ℝ) / (m : ℝ) ^ 4) ^ 16 = (((E.card : ℝ) / (m : ℝ) ^ 4) ^ 8) ^ 2 := by ring
        _ ≤ ((E₃.card : ℝ) / (m : ℝ) ^ 7) ^ 2 := pow_le_pow_left₀ (by positivity) h8 2
        _ ≤ (E₄.card : ℝ) / (m : ℝ) ^ 8 := hr4
    exact (le_div_iff₀ (by positivity)).mp hpow16
  let reorder : ((α × α) × ((α × α) × (α × α) × (α × α))) →
      (α × α) × (α × α) × (α × α) × (α × α) := fun ⟨w, x, y, z⟩ => (x, y, z, w)
  have hreorder_inj : Function.Injective reorder := by
    rintro ⟨w₁, x₁, y₁, z₁⟩ ⟨w₂, x₂, y₂, z₂⟩ h
    simp only [reorder, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h; rfl
  refine ⟨E₄.image (toBox ∘ reorder), ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ (toBox_injective.comp hreorder_inj)]
    exact hE₄_lb
  · intro box hbox
    obtain ⟨⟨⟨w0, w1⟩, ⟨x0, x1⟩, ⟨y0, y1⟩, ⟨z0, z1⟩⟩, hp, rfl⟩ := Finset.mem_image.mp hbox
    have hmem4 := hE₄_sub hp
    obtain ⟨h3a, h3b⟩ := hE₄_mem _ hp
    simp only [Finset.mem_product] at hmem4
    obtain ⟨⟨hw0B, hw1B⟩, ⟨hx0B, hx1B⟩, ⟨hy0B, hy1B⟩, ⟨hz0B, hz1B⟩⟩ := hmem4
    refine ⟨?_, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> dsimp [toBox, reorder] <;> assumption
    · have unpack3 : ∀ w : α, (w, ((x0, x1), (y0, y1), (z0, z1))) ∈ E₃' →
          ∀ i j k : Fin 2,
            ((if i = 0 then x0 else x1), (if j = 0 then y0 else y1),
             (if k = 0 then z0 else z1), w) ∈ E := by
        intro w hw
        obtain ⟨⟨z', x', y', w'⟩, hp3, heq3⟩ := Finset.mem_image.mp hw
        simp only [Prod.mk.injEq] at heq3
        obtain ⟨hw', hx', hy', hz'⟩ := heq3
        rw [hw', hx', hy', hz'] at hp3
        obtain ⟨h2a, h2b⟩ := hE₃_mem _ hp3
        have unpack2 : ∀ z' : α, (z', ((x0, x1), (y0, y1), w)) ∈ E₂' →
            ∀ i j : Fin 2, ((if i = 0 then x0 else x1), (if j = 0 then y0 else y1), z', w) ∈ E := by
          intro z' hz'
          obtain ⟨⟨y', x', z'', w''⟩, hp2, heq2⟩ := Finset.mem_image.mp hz'
          simp only [Prod.mk.injEq] at heq2
          obtain ⟨hz'', hx'', hy'', hw''⟩ := heq2
          rw [hz'', hx'', hy'', hw''] at hp2
          obtain ⟨h1a, h1b⟩ := hE₂_mem _ hp2
          have unpack1 : ∀ y' : α, (y', ((x0, x1), z', w)) ∈ E₁' →
              ∀ i : Fin 2, ((if i = 0 then x0 else x1), y', z', w) ∈ E := by
            intro y' hy'
            obtain ⟨⟨x', y'', z''', w'''⟩, hp1, heq1⟩ := Finset.mem_image.mp hy'
            simp only [Prod.mk.injEq] at heq1
            obtain ⟨hy''', hx''', hz''', hw'''⟩ := heq1
            rw [hy''', hx''', hz''', hw'''] at hp1
            obtain ⟨hea, heb⟩ := hE₁_mem _ hp1
            intro i
            fin_cases i
            · simpa using hea
            · simpa using heb
          intro i j
          fin_cases j
          · simpa using unpack1 y0 h1a i
          · simpa using unpack1 y1 h1b i
        intro i j k
        fin_cases k
        · simpa using unpack2 z0 h2a i j
        · simpa using unpack2 z1 h2b i j
      intro i j k l
      simp only [Function.comp_apply, toBox_0, toBox_1, toBox_2, toBox_3, reorder]
      fin_cases l
      · simpa using unpack3 w0 h3a i j k
      · simpa using unpack3 w1 h3b i j k

end R3H2R5H2R2H1

open EuclideanGeometry Finset R3H2R5H2R2H1
open scoped Classical BigOperators

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R5_H2_R2.H1 := by
  intro K η hη
  let K₁ : ℕ := max 1 K
  have hK₁ : (0 : ℝ) < (K₁ : ℝ) := by positivity
  let c₀ : ℝ := (η / (4 * (K₁ : ℝ) ^ 2)) ^ 16
  have hc₀ : 0 < c₀ := by positivity
  let δ : ℝ := c₀ * η ^ 2 / 32
  have hδ : 0 < δ := by positivity
  let M : ℝ := max 1 (4 / η)
  let N : ℕ := max 1 (Nat.ceil ((112 / c₀) ^ 2 * M) + 1)
  refine ⟨δ, hδ, N, ?_⟩
  intro n hn B S T hBsq f g hfB hgB hf2 hg2 D hD hDcard
  have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  -- Step 1: Split S and T into 2 injective classes each and pick a dense pair (S', T')
  obtain ⟨S₀, S₁, hS₀S, hS₁S, hSunion, hf0, hf1⟩ :=
    split_two_fibres S f (fun e => by convert hf2 e)
  obtain ⟨T₀, T₁, hT₀T, hT₁T, hTunion, hg0, hg1⟩ :=
    split_two_fibres T g (fun e => by convert hg2 e)
  have hcover :
      D ⊆ (D ∩ (S₀ ×ˢ T₀)) ∪ (D ∩ (S₀ ×ˢ T₁)) ∪ (D ∩ (S₁ ×ˢ T₀)) ∪ (D ∩ (S₁ ×ˢ T₁)) := by
    intro ⟨x, y⟩ hxy
    obtain ⟨hxS, hyT⟩ := Finset.mem_product.mp (hD hxy)
    rw [hSunion] at hxS
    rw [hTunion] at hyT
    rcases Finset.mem_union.mp hxS with hx | hx <;> rcases Finset.mem_union.mp hyT with hy | hy
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_inter.mpr ⟨hxy, Finset.mem_product.mpr ⟨hx, hy⟩⟩)))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_inter.mpr ⟨hxy, Finset.mem_product.mpr ⟨hx, hy⟩⟩)))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_inter.mpr ⟨hxy, Finset.mem_product.mpr ⟨hx, hy⟩⟩))
    · exact Finset.mem_union_right _
        (Finset.mem_inter.mpr ⟨hxy, Finset.mem_product.mpr ⟨hx, hy⟩⟩)
  have hsum4 :
      D.card ≤
        (D ∩ (S₀ ×ˢ T₀)).card + (D ∩ (S₀ ×ˢ T₁)).card +
        (D ∩ (S₁ ×ˢ T₀)).card + (D ∩ (S₁ ×ˢ T₁)).card := by
    have h1 := Finset.card_le_card hcover
    have h2 := Finset.card_union_le
      ((D ∩ (S₀ ×ˢ T₀)) ∪ (D ∩ (S₀ ×ˢ T₁)) ∪ (D ∩ (S₁ ×ˢ T₀))) (D ∩ (S₁ ×ˢ T₁))
    have h3 := Finset.card_union_le
      ((D ∩ (S₀ ×ˢ T₀)) ∪ (D ∩ (S₀ ×ˢ T₁))) (D ∩ (S₁ ×ˢ T₀))
    have h4 := Finset.card_union_le (D ∩ (S₀ ×ˢ T₀)) (D ∩ (S₀ ×ˢ T₁))
    omega
  have hpick_pair :
      ∃ S' T' : Finset ℝ², S' ⊆ S ∧ T' ⊆ T ∧
        Set.InjOn f (S' : Set ℝ²) ∧ Set.InjOn g (T' : Set ℝ²) ∧
        D.card ≤ 4 * (D ∩ (S' ×ˢ T')).card := by
    by_cases h00 : D.card ≤ 4 * (D ∩ (S₀ ×ˢ T₀)).card
    · exact ⟨S₀, T₀, hS₀S, hT₀T, hf0, hg0, h00⟩
    by_cases h01 : D.card ≤ 4 * (D ∩ (S₀ ×ˢ T₁)).card
    · exact ⟨S₀, T₁, hS₀S, hT₁T, hf0, hg1, h01⟩
    by_cases h10 : D.card ≤ 4 * (D ∩ (S₁ ×ˢ T₀)).card
    · exact ⟨S₁, T₀, hS₁S, hT₀T, hf1, hg0, h10⟩
    exact ⟨S₁, T₁, hS₁S, hT₁T, hf1, hg1, by omega⟩
  obtain ⟨S', T', hS'S, hT'T, hf', hg', hD'4⟩ := hpick_pair
  let D' : Finset (ℝ² × ℝ²) := D ∩ (S' ×ˢ T')
  -- Step 2: Project D' injectively to E ⊆ B ×ˢ B ×ˢ B ×ˢ B
  let enc : ℝ² × ℝ² → ℝ² × ℝ² × ℝ² × ℝ² := fun xy =>
    ((f xy.1).1, (f xy.1).2, (g xy.2).1, (g xy.2).2)
  have henc_inj : Set.InjOn enc (D' : Set (ℝ² × ℝ²)) := by
    rintro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ heq
    obtain ⟨hx₁, hy₁⟩ := Finset.mem_product.mp (Finset.mem_inter.mp h₁).2
    obtain ⟨hx₂, hy₂⟩ := Finset.mem_product.mp (Finset.mem_inter.mp h₂).2
    simp only [enc, Prod.mk.injEq] at heq
    have hfx : f x₁ = f x₂ := Prod.ext heq.1 heq.2.1
    have hgy : g y₁ = g y₂ := Prod.ext heq.2.2.1 heq.2.2.2
    exact Prod.ext (hf' hx₁ hx₂ hfx) (hg' hy₁ hy₂ hgy)
  let E : Finset (ℝ² × ℝ² × ℝ² × ℝ²) := D'.image enc
  have hE_card : E.card = D'.card := Finset.card_image_of_injOn henc_inj
  have hE_sub : E ⊆ B ×ˢ (B ×ˢ (B ×ˢ B)) := by
    intro q hq
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp (Finset.mem_inter.mp hxy).2
    obtain ⟨hf1', hf2'⟩ := Finset.mem_product.mp (hfB x (hS'S hx))
    obtain ⟨hg1', hg2'⟩ := Finset.mem_product.mp (hgB y (hT'T hy))
    exact Finset.mem_product.mpr ⟨hf1', Finset.mem_product.mpr ⟨hf2', Finset.mem_product.mpr ⟨hg1', hg2'⟩⟩⟩
  set m : ℕ := B.card
  have hE_lb : (η / 4) * (n : ℝ) ^ 2 ≤ (E.card : ℝ) := by
    have h1 : (D.card : ℝ) ≤ 4 * (E.card : ℝ) := by rw [hE_card]; exact_mod_cast hD'4
    linarith
  have hE_le_m4 : (E.card : ℝ) ≤ (m : ℝ) ^ 4 := by
    have h1 : E.card ≤ (B ×ˢ (B ×ˢ (B ×ˢ B))).card := Finset.card_le_card hE_sub
    simp only [Finset.card_product] at h1
    have h2 : (E.card : ℝ) ≤ (m : ℝ) * ((m : ℝ) * ((m : ℝ) * (m : ℝ))) := by exact_mod_cast h1
    linarith [show (m : ℝ) * ((m : ℝ) * ((m : ℝ) * (m : ℝ))) = (m : ℝ) ^ 4 by ring]
  have hm_pos_nat : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    have hpos : (0 : ℝ) < (η / 4) * (n : ℝ) ^ 2 := by positivity
    rw [hm0] at hE_le_m4
    have hE0 : (E.card : ℝ) ≤ 0 := by linarith [show ((0 : ℕ) : ℝ) ^ 4 = 0 by norm_num]
    linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos_nat
  have hm2_le : (m : ℝ) ^ 2 ≤ (K₁ : ℝ) * (n : ℝ) := by
    have h1 : m ^ 2 ≤ K₁ * n := hBsq.trans (Nat.mul_le_mul_right n (le_max_right 1 K))
    exact_mod_cast h1
  -- Step 3: Apply polymorphic box_supersat
  obtain ⟨Q_all, hQall_raw, hQall_props⟩ := box_supersat hE_sub hm_pos_nat
  have hα : η / (4 * (K₁ : ℝ) ^ 2) ≤ (E.card : ℝ) / (m : ℝ) ^ 4 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hm4_le : (m : ℝ) ^ 4 ≤ (K₁ : ℝ) ^ 2 * (n : ℝ) ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) hm2_le 2
      linarith [show ((m : ℝ) ^ 2) ^ 2 = (m : ℝ) ^ 4 by ring,
        show ((K₁ : ℝ) * (n : ℝ)) ^ 2 = (K₁ : ℝ) ^ 2 * (n : ℝ) ^ 2 by ring]
    nlinarith
  have hQall_lb : c₀ * (m : ℝ) ^ 8 ≤ (Q_all.card : ℝ) := by
    have hc₀_le : c₀ ≤ ((E.card : ℝ) / (m : ℝ) ^ 4) ^ 16 :=
      pow_le_pow_left₀ (by positivity) hα 16
    exact (mul_le_mul_of_nonneg_right hc₀_le (by positivity)).trans hQall_raw
  -- Step 4: Filter to injective boxes and subtract at most 56 * m^7 degenerate boxes
  let Q : Finset (Fin 4 → Fin 2 → ℝ²) :=
    Q_all.filter (fun z => Function.Injective (fun ij : Fin 4 × Fin 2 => z ij.1 ij.2))
  let Q_bad : Finset (Fin 4 → Fin 2 → ℝ²) := Q_all \ Q
  have hQbad_le : Q_bad.card ≤ 56 * m ^ 7 := by
    let idxAll : Finset (Fin 4 × Fin 2) := Finset.univ
    let badPair : (Fin 4 × Fin 2) × (Fin 4 × Fin 2) → Finset (Fin 4 → Fin 2 → ℝ²) := fun ⟨p, q⟩ =>
      Q_all.filter (fun z => z p.1 p.2 = z q.1 q.2)
    have hsub : Q_bad ⊆ idxAll.offDiag.biUnion badPair := by
      intro z hz
      obtain ⟨hzAll, hzNot⟩ := Finset.mem_sdiff.mp hz
      have hzNot' : ¬ Function.Injective (fun ij : Fin 4 × Fin 2 => z ij.1 ij.2) :=
        fun h => hzNot (Finset.mem_filter.mpr ⟨hzAll, h⟩)
      simp only [Function.Injective] at hzNot'
      push Not at hzNot'
      obtain ⟨p, q, heq, hpq⟩ := hzNot'
      exact Finset.mem_biUnion.mpr ⟨(p, q),
        Finset.mem_offDiag.mpr ⟨Finset.mem_univ p, Finset.mem_univ q, hpq⟩,
        Finset.mem_filter.mpr ⟨hzAll, heq⟩⟩
    have hpair_le : ∀ pq ∈ idxAll.offDiag, (badPair pq).card ≤ m ^ 7 := by
      rintro ⟨p, q⟩ hpq
      have hne : p ≠ q := (Finset.mem_offDiag.mp hpq).2.2
      let rest : Finset (Fin 4 × Fin 2) := idxAll.erase q
      let target : Finset ({r : Fin 4 × Fin 2 // r ∈ rest} → ℝ²) :=
        Fintype.piFinset (fun _ => B)
      have hcard_rest : rest.card = 7 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ q)]
        simp
      have hcard_target : target.card = m ^ 7 := by
        simp only [target, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
          Fintype.card_coe, hcard_rest, m]
      rw [← hcard_target]
      refine Finset.card_le_card_of_injOn (fun z r => z r.1.1 r.1.2) ?_ ?_
      · intro z hz
        exact Finset.mem_coe.mpr (Fintype.mem_piFinset.mpr fun r =>
          (hQall_props z (Finset.mem_filter.mp hz).1).1 r.1.1 r.1.2)
      · intro z₁ hz₁ z₂ hz₂ heq
        have hp_rest : p ∈ rest := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ p⟩
        have hz₁eq : z₁ p.1 p.2 = z₁ q.1 q.2 := (Finset.mem_filter.mp hz₁).2
        have hz₂eq : z₂ p.1 p.2 = z₂ q.1 q.2 := (Finset.mem_filter.mp hz₂).2
        funext i j
        by_cases hij : (i, j) = q
        · have hi : i = q.1 := congrArg Prod.fst hij
          have hj : j = q.2 := congrArg Prod.snd hij
          subst hi; subst hj
          rw [← hz₁eq, ← hz₂eq]
          exact congrFun heq ⟨p, hp_rest⟩
        · exact congrFun heq ⟨(i, j), Finset.mem_erase.mpr ⟨hij, Finset.mem_univ (i, j)⟩⟩
    calc
      Q_bad.card ≤ (idxAll.offDiag.biUnion badPair).card := Finset.card_le_card hsub
      _ ≤ ∑ pq ∈ idxAll.offDiag, (badPair pq).card := Finset.card_biUnion_le
      _ ≤ ∑ _pq ∈ idxAll.offDiag, m ^ 7 := Finset.sum_le_sum hpair_le
      _ = idxAll.offDiag.card * m ^ 7 := by rw [Finset.sum_const, smul_eq_mul]
      _ = 56 * m ^ 7 := by
            have hoff : idxAll.offDiag.card = 56 := by decide
            rw [hoff]
  have hm_big : 112 / c₀ ≤ (m : ℝ) := by
    have hn_big : (112 / c₀) ^ 2 * M ≤ (n : ℝ) := by
      have h1 : Nat.ceil ((112 / c₀) ^ 2 * M) + 1 ≤ n := (le_max_right _ _).trans hn
      have h2 : (Nat.ceil ((112 / c₀) ^ 2 * M) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h1
      linarith [Nat.le_ceil ((112 / c₀) ^ 2 * M)]
    have hM1 : 1 ≤ M := le_max_left _ _
    have hMη : 4 / η ≤ M := le_max_right _ _
    have hM2 : 4 / η ≤ M ^ 2 := by nlinarith
    have hn2 : (112 / c₀) ^ 4 * (4 / η) ≤ (n : ℝ) ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) hn_big 2
      have h1 : ((112 / c₀) ^ 2 * M) ^ 2 = (112 / c₀) ^ 4 * M ^ 2 := by ring
      nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 112 / c₀) 4]
    have hm4 : (112 / c₀) ^ 4 ≤ (m : ℝ) ^ 4 := by
      have h1 : (112 / c₀) ^ 4 ≤ (η / 4) * (n : ℝ) ^ 2 := by
        have := mul_le_mul_of_nonneg_left hn2 (by positivity : (0 : ℝ) ≤ η / 4)
        have hL : (η / 4) * ((112 / c₀) ^ 4 * (4 / η)) = (112 / c₀) ^ 4 := by field_simp
        linarith
      linarith
    by_contra hlt
    push Not at hlt
    have hpow := pow_lt_pow_left₀ hlt hm_pos.le (by norm_num : 4 ≠ 0)
    linarith
  refine ⟨Q, ?_, ?_⟩
  · have hQ_ge : (Q_all.card : ℝ) - (Q_bad.card : ℝ) ≤ (Q.card : ℝ) := by
      have hsub : Q ⊆ Q_all := Finset.filter_subset _ _
      have h1 : Q_bad.card = Q_all.card - Q.card := Finset.card_sdiff_of_subset hsub
      have h2 : Q.card ≤ Q_all.card := Finset.card_le_card hsub
      have h3 : (Q_bad.card : ℝ) = (Q_all.card : ℝ) - (Q.card : ℝ) := by
        rw [h1, Nat.cast_sub h2]
      linarith
    have hbad_le : (Q_bad.card : ℝ) ≤ (c₀ / 2) * (m : ℝ) ^ 8 := by
      have hcast : (Q_bad.card : ℝ) ≤ 56 * (m : ℝ) ^ 7 := by exact_mod_cast hQbad_le
      have h56 : 56 ≤ (c₀ / 2) * (m : ℝ) := by
        have h1 : 112 ≤ (m : ℝ) * c₀ := (div_le_iff₀ hc₀).mp hm_big
        linarith
      have h7 := mul_le_mul_of_nonneg_right h56 (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 7)
      linarith [show (c₀ / 2) * (m : ℝ) * (m : ℝ) ^ 7 = (c₀ / 2) * (m : ℝ) ^ 8 by ring]
    have hm8_lb : (η ^ 2 / 16) * (n : ℝ) ^ 4 ≤ (m : ℝ) ^ 8 := by
      have h4 : (η / 4) * (n : ℝ) ^ 2 ≤ (m : ℝ) ^ 4 := by linarith
      have hsq := pow_le_pow_left₀ (by positivity) h4 2
      linarith [show ((η / 4) * (n : ℝ) ^ 2) ^ 2 = (η ^ 2 / 16) * (n : ℝ) ^ 4 by ring,
        show ((m : ℝ) ^ 4) ^ 2 = (m : ℝ) ^ 8 by ring]
    have hfinal : δ * (n : ℝ) ^ 4 ≤ (c₀ / 2) * (m : ℝ) ^ 8 := by
      have h1 := mul_le_mul_of_nonneg_left hm8_lb (by positivity : (0 : ℝ) ≤ c₀ / 2)
      linarith [show (c₀ / 2) * ((η ^ 2 / 16) * (n : ℝ) ^ 4) = δ * (n : ℝ) ^ 4 by dsimp only [δ]; ring]
    linarith
  · intro z hz
    obtain ⟨hzAll, hzinj⟩ := Finset.mem_filter.mp hz
    have hedges := (hQall_props z hzAll).2
    refine ⟨hzinj, ?_⟩
    have hs_ex : ∀ i j : Fin 2, ∃ x ∈ S', f x = (z 0 i, z 1 j) := by
      intro i j
      obtain ⟨⟨x, y⟩, hxy, heq⟩ := Finset.mem_image.mp (hedges i j 0 0)
      obtain ⟨hx, _⟩ := Finset.mem_product.mp (Finset.mem_inter.mp hxy).2
      simp only [enc, Prod.mk.injEq] at heq
      exact ⟨x, hx, Prod.ext heq.1 heq.2.1⟩
    have ht_ex : ∀ k l : Fin 2, ∃ y ∈ T', g y = (z 2 k, z 3 l) := by
      intro k l
      obtain ⟨⟨x, y⟩, hxy, heq⟩ := Finset.mem_image.mp (hedges 0 0 k l)
      obtain ⟨_, hy⟩ := Finset.mem_product.mp (Finset.mem_inter.mp hxy).2
      simp only [enc, Prod.mk.injEq] at heq
      exact ⟨y, hy, Prod.ext heq.2.2.1 heq.2.2.2⟩
    let s : Fin 2 → Fin 2 → ℝ² := fun i j => (hs_ex i j).choose
    let t : Fin 2 → Fin 2 → ℝ² := fun k l => (ht_ex k l).choose
    refine ⟨s, t, fun i j => ⟨(hs_ex i j).choose_spec.2, (ht_ex i j).choose_spec.2⟩, ?_⟩
    intro i j k l
    obtain ⟨⟨x, y⟩, hxy, heq⟩ := Finset.mem_image.mp (hedges i j k l)
    obtain ⟨hxyD, hxyST⟩ := Finset.mem_inter.mp hxy
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxyST
    simp only [enc, Prod.mk.injEq] at heq
    have hx_eq : x = s i j :=
      hf' hx (hs_ex i j).choose_spec.1 (by rw [(hs_ex i j).choose_spec.2]; exact Prod.ext heq.1 heq.2.1)
    have hy_eq : y = t k l :=
      hg' hy (ht_ex k l).choose_spec.1 (by rw [(ht_ex k l).choose_spec.2]; exact Prod.ext heq.2.2.1 heq.2.2.2)
    rwa [← hx_eq, ← hy_eq]
