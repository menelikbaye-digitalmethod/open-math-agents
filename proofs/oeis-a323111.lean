import OMAStatements.S_oeis_a323111
import Mathlib

namespace OMA.A323111Proof

open OMA.S_oeis_a323111 Filter Asymptotics

lemma pos_sum_len (l : List ℕ) (h : ∀ x ∈ l, 0 < x) : l.length ≤ l.sum := by
  induction l with
  | nil => simp
  | cons x t ih =>
    simp only [List.length_cons, List.sum_cons]
    have hx := h x (by simp)
    have := ih (fun y hy => h y (by simp [hy]))
    omega

lemma mem_compsAux (k : ℕ) : ∀ m l, l ∈ compsAux k m ↔
    ((∀ x ∈ l, 0 < x) ∧ l.sum = m ∧ l.length ≤ k) := by
  induction k with
  | zero =>
    intro m l
    simp only [compsAux]
    split_ifs with hm
    · subst hm
      simp only [List.mem_singleton, Nat.le_zero, List.length_eq_zero_iff]
      constructor
      · rintro rfl; simp
      · rintro ⟨_, _, h⟩; exact h
    · simp only [Nat.le_zero, List.length_eq_zero_iff]
      constructor
      · intro h; simp at h
      · rintro ⟨_, hs, hl⟩; subst hl; simp at hs; omega
  | succ k ih =>
    intro m l
    simp only [compsAux]
    split_ifs with hm
    · subst hm
      simp only [List.mem_singleton]
      constructor
      · rintro rfl; simp
      · rintro ⟨hp, hs, _⟩
        have := pos_sum_len l hp
        rw [hs] at this
        exact List.length_eq_zero_iff.mp (by omega)
    · simp only [List.mem_flatMap, List.mem_range, List.mem_map, ih]
      constructor
      · rintro ⟨i, hi, t, ⟨htp, hts, htl⟩, rfl⟩
        refine ⟨?_, ?_, ?_⟩
        · intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · omega
          · exact htp x hx
        · simp only [List.sum_cons]; omega
        · simp only [List.length_cons]; omega
      · rintro ⟨hp, hs, hl⟩
        cases l with
        | nil => simp at hs; omega
        | cons x t =>
          have hx := hp x (by simp)
          simp only [List.sum_cons, List.length_cons] at hs hl
          refine ⟨x - 1, by omega, t, ⟨fun y hy => hp y (by simp [hy]), by omega, by omega⟩, ?_⟩
          congr 1; omega

lemma nodup_compsAux (k : ℕ) : ∀ m, (compsAux k m).Nodup := by
  induction k with
  | zero => intro m; simp only [compsAux]; split_ifs <;> simp
  | succ k ih =>
    intro m
    simp only [compsAux]
    split_ifs
    · simp
    · rw [List.nodup_flatMap]
      refine ⟨fun i _ => List.Nodup.map List.cons_injective (ih _), ?_⟩
      have hr : (List.range m).Nodup := List.nodup_range
      refine hr.pairwise_of_forall_ne ?_
      intro i _ j _ hij
      rw [Function.onFun, List.disjoint_left]
      intro l h1 h2
      simp only [List.mem_map] at h1 h2
      obtain ⟨t1, _, rfl⟩ := h1
      obtain ⟨t2, _, h⟩ := h2
      simp at h; omega

def CL (m : ℕ) : Finset (List ℕ) :=
  (Finset.univ : Finset (Composition m)).image Composition.blocks

lemma mem_CL {m : ℕ} {l : List ℕ} : l ∈ CL m ↔ (∀ x ∈ l, 0 < x) ∧ l.sum = m := by
  simp only [CL, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨c, rfl⟩; exact ⟨fun x hx => c.blocks_pos hx, c.blocks_sum⟩
  · rintro ⟨hp, hs⟩; exact ⟨⟨l, fun hx => hp _ hx, hs⟩, rfl⟩

lemma card_CL (m : ℕ) : (CL m).card = 2 ^ (m - 1) := by
  rw [CL, Finset.card_image_of_injective _ (fun c d h => Composition.ext h), Finset.card_univ,
    composition_card]

lemma a_eq (n : ℕ) : a n = ((CL (2 * n)).filter (fun l => spreadIs l n)).card := by
  unfold a compositions
  rw [← List.toFinset_card_of_nodup ((nodup_compsAux _ _).filter _)]
  congr 1
  ext l
  simp only [List.mem_toFinset, List.mem_filter, Finset.mem_filter, mem_CL,
    mem_compsAux, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hp, hs, _⟩, h⟩; exact ⟨⟨hp, hs⟩, h⟩
  · rintro ⟨⟨hp, hs⟩, h⟩
    have := pos_sum_len l hp
    exact ⟨⟨hp, hs, by omega⟩, h⟩

def Pset (m : ℕ) : Finset (List ℕ × List ℕ) :=
  (Finset.range (m + 1)).biUnion (fun j => CL j ×ˢ CL (m - j))

lemma mem_Pset {m : ℕ} {ps : List ℕ × List ℕ} : ps ∈ Pset m ↔
    (∀ x ∈ ps.1, 0 < x) ∧ (∀ x ∈ ps.2, 0 < x) ∧ ps.1.sum + ps.2.sum = m := by
  simp only [Pset, Finset.mem_biUnion, Finset.mem_range, Finset.mem_product, mem_CL]
  constructor
  · rintro ⟨j, hj, ⟨h1, h2⟩, h3, h4⟩; exact ⟨h1, h3, by omega⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨ps.1.sum, by omega, ⟨h1, rfl⟩, h2, by omega⟩

lemma card_Pset (m : ℕ) :
    (Pset m).card = ∑ j ∈ Finset.range (m + 1), 2 ^ (j - 1) * 2 ^ (m - j - 1) := by
  rw [Pset, Finset.card_biUnion]
  · simp only [Finset.card_product, card_CL]
  · intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro ps h1 h2
    simp only [Finset.mem_product, mem_CL] at h1 h2
    exact hij (h1.1.2.symm.trans h2.1.2)

lemma sum_eval (k : ℕ) :
    ∑ j ∈ Finset.range (k + 2 + 1), 2 ^ (j - 1) * 2 ^ (k + 2 - j - 1) = (k + 5) * 2 ^ k := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  have : ∀ i ∈ Finset.range (k + 1), 2 ^ (i + 1 - 1) * 2 ^ (k + 2 - (i + 1) - 1) = 2 ^ k := by
    intro i hi
    simp only [Finset.mem_range] at hi
    rw [← pow_add]; congr 1; omega
  rw [Finset.sum_congr rfl this]
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
  rw [show k + 2 - 0 - 1 = k + 1 by omega, show k + 2 - (k + 2) - 1 = 0 by omega,
    show k + 2 - 1 = k + 1 by omega]
  simp only [Nat.zero_sub, pow_zero, pow_succ]
  ring

def D (j : ℕ) : Finset (List ℕ) := (CL j).filter (fun l => ∀ x ∈ l, 2 ≤ x)

lemma mem_D {j : ℕ} {l : List ℕ} : l ∈ D j ↔ (∀ x ∈ l, 2 ≤ x) ∧ l.sum = j := by
  simp only [D, Finset.mem_filter, mem_CL]
  constructor
  · rintro ⟨⟨_, h⟩, h2⟩; exact ⟨h2, h⟩
  · rintro ⟨h2, h⟩; exact ⟨⟨fun x hx => by have := h2 x hx; omega, h⟩, h2⟩

lemma D_sub (j : ℕ) :
    D (j + 2) ⊆ (D j).image (List.cons 2) ∪ (D (j + 1)).image (List.modifyHead (· + 1)) := by
  intro l hl
  rw [mem_D] at hl
  obtain ⟨h2, hs⟩ := hl
  cases l with
  | nil => simp at hs
  | cons x t =>
    simp only [List.sum_cons] at hs
    have hx := h2 x (by simp)
    have ht : ∀ y ∈ t, 2 ≤ y := fun y hy => h2 y (by simp [hy])
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
    rcases Nat.lt_or_ge 2 x with h | h
    · right
      refine ⟨(x - 1) :: t, mem_D.mpr ⟨?_, ?_⟩, ?_⟩
      · intro y hy
        simp only [List.mem_cons] at hy
        rcases hy with rfl | hy
        · omega
        · exact ht y hy
      · simp only [List.sum_cons]; omega
      · simp only [List.modifyHead_cons]; congr 1; omega
    · left
      have : x = 2 := by omega
      subst this
      exact ⟨t, mem_D.mpr ⟨ht, by omega⟩, rfl⟩

lemma card_D_le (j : ℕ) :
    ((D j).card : ℝ) ≤ (7 / 4) ^ j ∧ ((D (j + 1)).card : ℝ) ≤ (7 / 4) ^ (j + 1) := by
  induction j with
  | zero =>
    have h0 : (D 0).card ≤ 1 := (Finset.card_filter_le _ _).trans (by simp [card_CL])
    have h1 : (D 1).card ≤ 1 := (Finset.card_filter_le _ _).trans (by simp [card_CL])
    have h0' : ((D 0).card : ℝ) ≤ 1 := by exact_mod_cast h0
    have h1' : ((D 1).card : ℝ) ≤ 1 := by exact_mod_cast h1
    constructor
    · simpa using h0'
    · norm_num; linarith
  | succ j ih =>
    refine ⟨ih.2, ?_⟩
    have hc := (Finset.card_le_card (D_sub j)).trans ((Finset.card_union_le _ _).trans
      (add_le_add Finset.card_image_le Finset.card_image_le))
    have hc' : ((D (j + 2)).card : ℝ) ≤ (D j).card + (D (j + 1)).card := by exact_mod_cast hc
    have hp : (0 : ℝ) ≤ (7 / 4) ^ j := by positivity
    calc ((D (j + 1 + 1)).card : ℝ) ≤ (D j).card + (D (j + 1)).card := hc'
      _ ≤ (7 / 4) ^ j + (7 / 4) ^ (j + 1) := add_le_add ih.1 ih.2
      _ ≤ (7 / 4) ^ (j + 1 + 1) := by
        have e1 : ((7 : ℝ) / 4) ^ (j + 1) = (7 / 4) ^ j * (7 / 4) := by ring
        have e2 : ((7 : ℝ) / 4) ^ (j + 1 + 1) = (7 / 4) ^ j * (49 / 16) := by ring
        rw [e1, e2]; nlinarith

def Qset (n : ℕ) : Finset (List ℕ × List ℕ) :=
  ((Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun jk => jk.1 + jk.2 ≤ n)).biUnion
    (fun jk => D jk.1 ×ˢ D jk.2)

lemma mem_Qset {n : ℕ} {ps : List ℕ × List ℕ} (h1 : ∀ x ∈ ps.1, 2 ≤ x) (h2 : ∀ x ∈ ps.2, 2 ≤ x)
    (hs : ps.1.sum + ps.2.sum ≤ n) : ps ∈ Qset n := by
  simp only [Qset, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  exact ⟨(ps.1.sum, ps.2.sum), ⟨⟨by omega, by omega⟩, hs⟩, mem_D.mpr ⟨h1, rfl⟩,
    mem_D.mpr ⟨h2, rfl⟩⟩

lemma card_Qset (n : ℕ) : ((Qset n).card : ℝ) ≤ ((n : ℝ) + 1) ^ 2 * (7 / 4) ^ n := by
  have h1 : (Qset n).card ≤ ∑ jk ∈ ((Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
      (fun jk => jk.1 + jk.2 ≤ n)), (D jk.1 ×ˢ D jk.2).card := Finset.card_biUnion_le
  have h2 : ((Qset n).card : ℝ) ≤ ∑ jk ∈ ((Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
      (fun jk => jk.1 + jk.2 ≤ n)), ((D jk.1).card : ℝ) * (D jk.2).card := by
    simp only [Finset.card_product] at h1; exact_mod_cast h1
  refine h2.trans ?_
  calc _ ≤ ∑ jk ∈ ((Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
          (fun jk => jk.1 + jk.2 ≤ n)), ((7 : ℝ) / 4) ^ n := by
        apply Finset.sum_le_sum
        intro jk hjk
        simp only [Finset.mem_filter] at hjk
        have a1 := (card_D_le jk.1).1
        have a2 := (card_D_le jk.2).1
        calc ((D jk.1).card : ℝ) * (D jk.2).card ≤ (7 / 4) ^ jk.1 * (7 / 4) ^ jk.2 :=
              mul_le_mul a1 a2 (by positivity) (by positivity)
          _ = (7 / 4) ^ (jk.1 + jk.2) := by rw [pow_add]
          _ ≤ (7 / 4) ^ n := pow_le_pow_right₀ (by norm_num) hjk.2
    _ ≤ ∑ jk ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)), ((7 : ℝ) / 4) ^ n :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => by positivity)
    _ = ((n : ℝ) + 1) ^ 2 * (7 / 4) ^ n := by
        simp [Finset.card_product]; ring

lemma upper (n : ℕ) : a n ≤ (Pset (n - 1)).card + (Qset n).card := by
  rw [a_eq]
  have hsub : (CL (2 * n)).filter (fun l => spreadIs l n) ⊆ (Pset (n - 1) ∪ Qset n).image
      (fun ps => ps.1 ++ (2 * n - (ps.1.sum + ps.2.sum)) :: ps.2) := by
    intro l hl
    rw [Finset.mem_filter, mem_CL] at hl
    obtain ⟨⟨hp, hs⟩, A, hA, B, hB, hAB, hall⟩ := hl
    obtain ⟨p, s, rfl⟩ := List.append_of_mem hA
    simp only [List.sum_append, List.sum_cons] at hs
    rw [Finset.mem_image]
    refine ⟨(p, s), ?_, ?_⟩
    · have hBpos := hp B hB
      have hpp : ∀ x ∈ p, B ≤ x := fun x hx => (hall x (by simp [hx])).1
      have hss : ∀ x ∈ s, B ≤ x := fun x hx => (hall x (by simp [hx])).1
      rw [Finset.mem_union]
      rcases Nat.lt_or_ge B 2 with hb | hb
      · left
        rw [mem_Pset]
        refine ⟨fun x hx => by have := hpp x hx; omega, fun x hx => by have := hss x hx; omega,
          ?_⟩
        show p.sum + s.sum = n - 1
        omega
      · right
        exact mem_Qset (fun x hx => by have := hpp x hx; omega)
          (fun x hx => by have := hss x hx; omega) (by show p.sum + s.sum ≤ n; omega)
    · show p ++ (2 * n - (p.sum + s.sum)) :: s = p ++ A :: s
      rw [show 2 * n - (p.sum + s.sum) = A by omega]
  calc _ ≤ ((Pset (n - 1) ∪ Qset n).image
        (fun ps => ps.1 ++ (2 * n - (ps.1.sum + ps.2.sum)) :: ps.2)).card :=
        Finset.card_le_card hsub
    _ ≤ (Pset (n - 1) ∪ Qset n).card := Finset.card_image_le
    _ ≤ _ := Finset.card_union_le _ _

lemma lower (n : ℕ) (hn : 2 ≤ n) : (Pset (n - 1)).card ≤ a n + (Qset n).card := by
  rw [a_eq]
  have hsplit := Finset.card_filter_add_card_filter_not (s := Pset (n - 1))
    (fun ps => 1 ∈ ps.1 ∨ 1 ∈ ps.2)
  have hneg : ((Pset (n - 1)).filter (fun ps => ¬ (1 ∈ ps.1 ∨ 1 ∈ ps.2))).card
      ≤ (Qset n).card := by
    apply Finset.card_le_card
    intro ps hps
    rw [Finset.mem_filter, mem_Pset] at hps
    obtain ⟨⟨h1, h2, h3⟩, hg⟩ := hps
    rw [not_or] at hg
    exact mem_Qset
      (fun x hx => by
        have := h1 x hx
        have : x ≠ 1 := fun e => hg.1 (e ▸ hx)
        omega)
      (fun x hx => by
        have := h2 x hx
        have : x ≠ 1 := fun e => hg.2 (e ▸ hx)
        omega) (by omega)
  have hpos : ((Pset (n - 1)).filter (fun ps => 1 ∈ ps.1 ∨ 1 ∈ ps.2)).card ≤
      ((CL (2 * n)).filter (fun l => spreadIs l n)).card := by
    apply Finset.card_le_card_of_injOn (fun ps => ps.1 ++ (n + 1) :: ps.2)
    · intro ps hps
      rw [Finset.mem_coe, Finset.mem_filter, mem_Pset] at hps
      rw [Finset.mem_coe, Finset.mem_filter]
      obtain ⟨⟨h1, h2, h3⟩, hg⟩ := hps
      have le1 : ∀ x ∈ ps.1, x ≤ n - 1 := fun x hx => (List.le_sum_of_mem hx).trans (by omega)
      have le2 : ∀ x ∈ ps.2, x ≤ n - 1 := fun x hx => (List.le_sum_of_mem hx).trans (by omega)
      refine ⟨mem_CL.mpr ⟨?_, ?_⟩, ?_⟩
      · intro x hx
        simp only [List.mem_append, List.mem_cons] at hx
        rcases hx with hx | rfl | hx
        · exact h1 x hx
        · omega
        · exact h2 x hx
      · simp only [List.sum_append, List.sum_cons]; omega
      · refine ⟨n + 1, by simp, 1, ?_, by omega, ?_⟩
        · simp only [List.mem_append, List.mem_cons]
          rcases hg with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
        · intro x hx
          simp only [List.mem_append, List.mem_cons] at hx
          rcases hx with hx | rfl | hx
          · exact ⟨h1 x hx, by have := le1 x hx; omega⟩
          · constructor <;> omega
          · exact ⟨h2 x hx, by have := le2 x hx; omega⟩
    · intro ps hps qs hqs heq
      rw [Finset.mem_coe, Finset.mem_filter, mem_Pset] at hps hqs
      obtain ⟨⟨h1, h2, h3⟩, hg⟩ := hps
      have le1 : ∀ x ∈ ps.1, x ≤ n - 1 := fun x hx => (List.le_sum_of_mem hx).trans (by omega)
      have le2 : ∀ x ∈ ps.2, x ≤ n - 1 := fun x hx => (List.le_sum_of_mem hx).trans (by omega)
      have heq' : ps.1 ++ (n + 1) :: ps.2 = qs.1 ++ (n + 1) :: qs.2 := heq
      rw [List.append_cons_inj_of_notMem (fun h => by have := le1 _ h; omega)
        (fun h => by have := le2 _ h; omega)] at heq'
      exact Prod.ext heq'.1 heq'.2.2
  omega

lemma bound (n : ℕ) (hn : 3 ≤ n) :
    |(a n : ℝ) - n * 2 ^ n / 8| ≤ (8 / (n : ℝ) + 32 * n * (7 / 8) ^ n) * (n * 2 ^ n / 8) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  have hU := upper (k + 3)
  have hL := lower (k + 3) (by omega)
  have hP : (Pset (k + 3 - 1)).card = (k + 5) * 2 ^ k := by
    rw [show k + 3 - 1 = k + 2 by omega, card_Pset, sum_eval]
  rw [hP] at hU hL
  have hQ := card_Qset (k + 3)
  have hU' : (a (k + 3) : ℝ) ≤ ((k : ℝ) + 5) * 2 ^ k + (Qset (k + 3)).card := by
    exact_mod_cast hU
  have hL' : ((k : ℝ) + 5) * 2 ^ k ≤ a (k + 3) + (Qset (k + 3)).card := by exact_mod_cast hL
  have e1 : ((7 : ℝ) / 8) ^ (k + 3) * 2 ^ (k + 3) = (7 / 4) ^ (k + 3) := by
    rw [← mul_pow]; norm_num
  have h2 : (2 : ℝ) ^ (k + 3) = 8 * 2 ^ k := by rw [pow_add]; norm_num; ring
  have hR : (8 / ((k + 3 : ℕ) : ℝ) + 32 * ((k + 3 : ℕ) : ℝ) * (7 / 8) ^ (k + 3)) *
      (((k + 3 : ℕ) : ℝ) * 2 ^ (k + 3) / 8) =
      2 ^ (k + 3) + 4 * ((k : ℝ) + 3) ^ 2 * (7 / 4) ^ (k + 3) := by
    push_cast
    rw [← e1]
    field_simp
    ring
  rw [hR, abs_le]
  push_cast at hQ ⊢
  have hsq : ((k : ℝ) + 3 + 1) ^ 2 ≤ 4 * ((k : ℝ) + 3) ^ 2 := by nlinarith
  have hp : (0 : ℝ) ≤ (7 / 4) ^ (k + 3) := by positivity
  have hq : ((k : ℝ) + 3 + 1) ^ 2 * (7 / 4) ^ (k + 3) ≤ 4 * ((k : ℝ) + 3) ^ 2 * (7 / 4) ^ (k + 3) :=
    mul_le_mul_of_nonneg_right hsq hp
  have h2k : (0 : ℝ) ≤ 2 ^ k := by positivity
  rw [h2]
  constructor <;> nlinarith

theorem main' :
    IsEquivalent atTop (fun n : ℕ => (a n : ℝ)) (fun n : ℕ => (n : ℝ) * 2 ^ n / 8) := by
  have hε : Tendsto (fun n : ℕ => 8 / (n : ℝ) + 32 * n * (7 / 8) ^ n) atTop (nhds 0) := by
    have h1 : Tendsto (fun n : ℕ => 8 / (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_div_atTop_nhds_zero_nat 8
    have h2 := (tendsto_pow_const_mul_const_pow_of_abs_lt_one 1 (r := 7 / 8)
      (by rw [abs_lt]; constructor <;> norm_num)).const_mul 32
    have := h1.add h2
    simp only [pow_one, mul_zero, add_zero] at this
    exact this.congr (fun n => by ring)
  unfold IsEquivalent
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [hε.eventually (gt_mem_nhds hc), eventually_ge_atTop 3] with n h1 h2
  simp only [Pi.sub_apply, Real.norm_eq_abs]
  have hv : (0 : ℝ) ≤ n * 2 ^ n / 8 := by positivity
  rw [abs_of_nonneg hv]
  exact (bound n h2).trans (mul_le_mul_of_nonneg_right h1.le hv)

end OMA.A323111Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a323111.main := OMA.A323111Proof.main'
