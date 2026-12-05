import OMAStatements.S_oeis_a039924
-- Credit: @LordMike. Shortened from the proof by @cole-dexter.
open Finset


namespace OMA.A039924Aux

open OMA.S_oeis_a039924
open scoped Classical

noncomputable def F (n k : ℕ) : Finset (Finset ℕ) :=
  ((Icc 1 n).powerset.filter (fun S => IsDiff2Partition n S)).filter (fun S => S.card = k)

lemma sub_of_part {n : ℕ} {S : Finset ℕ} (h : IsDiff2Partition n S) : S ⊆ Icc 1 n := by
  intro x hx
  rw [mem_Icc]
  refine ⟨h.1 x hx, ?_⟩
  rw [← h.2.1]
  exact single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hx

lemma mem_F {n k : ℕ} {S : Finset ℕ} : S ∈ F n k ↔ IsDiff2Partition n S ∧ S.card = k := by
  unfold F
  simp only [mem_filter, mem_powerset]
  constructor
  · rintro ⟨⟨_, h⟩, h2⟩; exact ⟨h, h2⟩
  · rintro ⟨h, h2⟩; exact ⟨⟨sub_of_part h, h⟩, h2⟩

lemma sum_img (T : Finset ℕ) (c : ℕ) : (T.image (· + c)).sum id = T.sum id + T.card * c := by
  rw [sum_image (fun a _ b _ h => by simpa using h)]
  simp [sum_add_distrib]

lemma card_img (T : Finset ℕ) (c : ℕ) : (T.image (· + c)).card = T.card :=
  card_image_of_injective _ (add_left_injective c)

lemma img_sub_add (S : Finset ℕ) (c : ℕ) (h : ∀ x ∈ S, c ≤ x) :
    (S.image (· - c)).image (· + c) = S := by
  rw [image_image]
  conv_rhs => rw [← image_id (s := S)]
  apply image_congr
  intro x hx
  simp only [Function.comp, id]
  have := h x hx
  omega

lemma img_add_sub (T : Finset ℕ) (c : ℕ) : (T.image (· + c)).image (· - c) = T := by
  rw [image_image]
  conv_rhs => rw [← image_id (s := T)]
  apply image_congr
  intro x _
  simp

lemma card_not1 (m k : ℕ) : ((F (m + k) k).filter (fun S => 1 ∉ S)).card = (F m k).card := by
  apply card_nbij' (fun S => S.image (· - 1)) (fun T => T.image (· + 1))
  · intro S hS
    simp only [coe_filter, Set.mem_setOf_eq, mem_F] at hS
    obtain ⟨⟨⟨h1, hsum, hgap⟩, hcard⟩, hn1⟩ := hS
    have hge : ∀ x ∈ S, 1 ≤ x := h1
    have hS' := img_sub_add S 1 hge
    simp only [mem_coe, mem_F]
    set T := S.image (· - 1)
    have hc : T.card = k := by rw [← hcard, ← hS', card_img]
    have hs : T.sum id + T.card * 1 = m + k := by rw [← sum_img, hS', hsum]
    refine ⟨⟨?_, ?_, ?_⟩, hc⟩
    · intro x hx
      obtain ⟨s, hs, rfl⟩ := mem_image.mp hx
      have := h1 s hs
      have : s ≠ 1 := fun h => hn1 (h ▸ hs)
      omega
    · omega
    · intro x hx y hy hxy
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
      have := h1 a ha
      have := h1 b hb
      have := hgap a ha b hb (by omega)
      omega
  · intro T hT
    simp only [mem_coe, mem_F] at hT
    obtain ⟨⟨h1, hsum, hgap⟩, hcard⟩ := hT
    simp only [coe_filter, Set.mem_setOf_eq, mem_F]
    refine ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
    · intro x hx
      obtain ⟨s, _, rfl⟩ := mem_image.mp hx
      omega
    · rw [sum_img, hsum, hcard]; ring
    · intro x hx y hy hxy
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
      have := hgap a ha b hb (by omega)
      omega
    · rw [card_img, hcard]
    · intro h
      obtain ⟨s, hs, hs1⟩ := mem_image.mp h
      have := h1 s hs
      omega
  · intro S hS
    simp only [coe_filter, Set.mem_setOf_eq, mem_F] at hS
    exact img_sub_add S 1 hS.1.1.1
  · intro T _
    exact img_add_sub T 1

lemma card_1 (m j : ℕ) :
    ((F (m + (2 * j + 1)) (j + 1)).filter (fun S => 1 ∈ S)).card = (F m j).card := by
  apply card_nbij' (fun S => (S.erase 1).image (· - 2)) (fun T => insert 1 (T.image (· + 2)))
  · intro S hS
    simp only [coe_filter, Set.mem_setOf_eq, mem_F] at hS
    obtain ⟨⟨⟨h1, hsum, hgap⟩, hcard⟩, hn1⟩ := hS
    have hge : ∀ x ∈ S.erase 1, 3 ≤ x := by
      intro x hx
      have hx1 := ne_of_mem_erase hx
      have hxS := mem_of_mem_erase hx
      have := h1 x hxS
      have := hgap 1 hn1 x hxS (by omega)
      omega
    have hS' := img_sub_add (S.erase 1) 2 (fun x hx => le_trans (by norm_num) (hge x hx))
    simp only [mem_coe, mem_F]
    set T := (S.erase 1).image (· - 2)
    have hc : T.card = j := by
      rw [← card_img T 2, hS', card_erase_of_mem hn1, hcard]; rfl
    have hs : T.sum id + T.card * 2 + 1 = m + (2 * j + 1) := by
      rw [← sum_img, hS', ← hsum, ← sum_erase_add S id hn1]; rfl
    refine ⟨⟨?_, ?_, ?_⟩, hc⟩
    · intro x hx
      obtain ⟨s, hs, rfl⟩ := mem_image.mp hx
      have := hge s hs
      omega
    · rw [hc] at hs; omega
    · intro x hx y hy hxy
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
      have := hge a ha
      have := hge b hb
      have := hgap a (mem_of_mem_erase ha) b (mem_of_mem_erase hb) (by omega)
      omega
  · intro T hT
    simp only [mem_coe, mem_F] at hT
    obtain ⟨⟨h1, hsum, hgap⟩, hcard⟩ := hT
    have hn : (1 : ℕ) ∉ T.image (· + 2) := by
      intro h
      obtain ⟨s, _, hs1⟩ := mem_image.mp h
      omega
    simp only [coe_filter, Set.mem_setOf_eq, mem_F]
    refine ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, mem_insert_self _ _⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact le_refl _
      obtain ⟨s, _, rfl⟩ := mem_image.mp hx
      omega
    · rw [sum_insert hn, sum_img, hsum, hcard]; simp; ring
    · intro x hx y hy hxy
      rcases mem_insert.mp hx with rfl | hx <;> rcases mem_insert.mp hy with rfl | hy
      · omega
      · obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
        have := h1 b hb
        omega
      · obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
        omega
      · obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
        obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
        have := hgap a ha b hb (by omega)
        omega
    · rw [card_insert_of_notMem hn, card_img, hcard]
  · intro S hS
    simp only [coe_filter, Set.mem_setOf_eq, mem_F] at hS
    obtain ⟨⟨⟨h1, hsum, hgap⟩, hcard⟩, hn1⟩ := hS
    have hge : ∀ x ∈ S.erase 1, 2 ≤ x := by
      intro x hx
      have hx1 := ne_of_mem_erase hx
      have := h1 x (mem_of_mem_erase hx)
      omega
    simp only
    rw [img_sub_add _ 2 hge, insert_erase hn1]
  · intro T _
    have hn : (1 : ℕ) ∉ T.image (· + 2) := by
      intro h
      obtain ⟨s, _, hs1⟩ := mem_image.mp h
      omega
    simp only
    rw [erase_insert hn, img_add_sub]

lemma bound_not1 {n k : ℕ} {S : Finset ℕ} (hS : S ∈ F n k) : k ≤ n := by
  rw [mem_F] at hS
  obtain ⟨⟨h1, hsum, _⟩, hcard⟩ := hS
  have := card_nsmul_le_sum S id 1 h1
  simp at this hsum
  omega

lemma bound_1 {n j : ℕ} {S : Finset ℕ} (hS : S ∈ F n (j + 1)) (h : 1 ∈ S) : 2 * j + 1 ≤ n := by
  rw [mem_F] at hS
  obtain ⟨⟨h1, hsum, _⟩, hcard⟩ := hS
  have hge : ∀ x ∈ S.erase 1, 2 ≤ x := by
    intro x hx
    have hx1 := ne_of_mem_erase hx
    have := h1 x (mem_of_mem_erase hx)
    omega
  have := card_nsmul_le_sum (S.erase 1) id 2 hge
  rw [card_erase_of_mem h, hcard] at this
  have h2 := sum_erase_add S id h
  simp at this h2 hsum
  omega

lemma recF (n j : ℕ) : ((F n (j + 1)).card : ℤ) =
    (if j + 1 ≤ n then ((F (n - (j + 1)) (j + 1)).card : ℤ) else 0) +
    (if 2 * j + 1 ≤ n then ((F (n - (2 * j + 1)) j).card : ℤ) else 0) := by
  rw [← card_filter_add_card_filter_not (s := F n (j + 1)) (fun S => 1 ∈ S)]
  push_cast
  rw [add_comm]
  congr 1
  · split_ifs with h
    · have := card_not1 (n - (j + 1)) (j + 1)
      rw [Nat.sub_add_cancel h] at this
      rw [this]
    · rw [card_eq_zero.mpr]
      · rfl
      rw [filter_eq_empty_iff]
      intro S hS
      exact absurd (bound_not1 hS) h
  · split_ifs with h
    · have := card_1 (n - (2 * j + 1)) j
      rw [Nat.sub_add_cancel h] at this
      rw [this]
    · rw [card_eq_zero.mpr]
      · rfl
      rw [filter_eq_empty_iff]
      intro S hS h1
      exact h (bound_1 hS h1)

lemma F_zero (n : ℕ) : ((F n 0).card : ℤ) = if n = 0 then 1 else 0 := by
  have : F n 0 = if n = 0 then {∅} else ∅ := by
    ext S
    rw [mem_F, card_eq_zero]
    split_ifs with h
    · subst h
      simp only [mem_singleton]
      constructor
      · rintro ⟨_, h⟩; exact h
      · rintro rfl; exact ⟨⟨by simp, by simp, by simp⟩, rfl⟩
    · simp only [notMem_empty, iff_false, not_and]
      rintro ⟨_, hs, _⟩ rfl
      simp at hs
      exact h hs.symm
  rw [this]
  split_ifs <;> simp

theorem key (G : ℕ → PowerSeries ℤ)
    (hG : ∀ k : ℕ, (∏ i ∈ Icc 1 k, (1 - PowerSeries.X ^ i)) * G k = 1) :
    ∀ n k : ℕ, ((F n k).card : ℤ) = PowerSeries.coeff n (PowerSeries.X ^ (k ^ 2) * G k) := by
  have hG0 : G 0 = 1 := by simpa using hG 0
  have hrec : ∀ j, G j = (1 - PowerSeries.X ^ (j + 1)) * G (j + 1) := by
    intro j
    have h1 := hG j
    have h2 := hG (j + 1)
    rw [prod_Icc_succ_top (by omega)] at h2
    linear_combination ((1 - PowerSeries.X ^ (j + 1)) * G (j + 1)) * h1 - G j * h2
  have hH : ∀ j, PowerSeries.X ^ ((j + 1) ^ 2) * G (j + 1) =
      PowerSeries.X ^ (2 * j + 1) * (PowerSeries.X ^ (j ^ 2) * G j) +
      PowerSeries.X ^ (j + 1) * (PowerSeries.X ^ ((j + 1) ^ 2) * G (j + 1)) := by
    intro j
    rw [hrec j]
    have : (j + 1) ^ 2 = 2 * j + 1 + j ^ 2 := by ring
    rw [this, pow_add]
    ring
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro k
    cases k with
    | zero =>
      rw [F_zero, hG0]
      simp [PowerSeries.coeff_one]
    | succ j =>
      rw [recF, hH j, map_add, PowerSeries.coeff_X_pow_mul' _ (2 * j + 1) n,
        PowerSeries.coeff_X_pow_mul' _ (j + 1) n, add_comm]
      congr 1
      · split_ifs with h
        · exact ih _ (by omega) _
        · rfl
      · split_ifs with h
        · exact ih _ (by omega) _
        · rfl

end OMA.A039924Aux

open OMA.S_oeis_a039924 in
theorem OMA.solution : type_of% @OMA.S_oeis_a039924.main := by
  classical
  intro G hG n
  have hk := OMA.A039924Aux.key G hG n
  simp_rw [← hk]
  set P := (Icc 1 n).powerset.filter (fun S => IsDiff2Partition n S) with hP
  have e1 : a286041 n = (P.filter (fun S => Even S.card)).card := by
    rw [a286041, hP, filter_filter]
  have e2 : a286316 n = (P.filter (fun S => ¬ Even S.card)).card := by
    rw [a286316, hP, filter_filter]
    congr 1
    apply filter_congr
    intro S _
    rw [Nat.not_even_iff_odd]
  have e3 : ∑ k ∈ range (n + 1), (-1 : ℤ) ^ k * ((OMA.A039924Aux.F n k).card : ℤ) =
      ∑ S ∈ P, (-1 : ℤ) ^ S.card := by
    rw [← sum_fiberwise_of_maps_to (g := card) (t := range (n + 1))]
    · apply sum_congr rfl
      intro k _
      rw [sum_congr rfl (g := fun _ => (-1 : ℤ) ^ k)]
      · rw [sum_const, nsmul_eq_mul, mul_comm]
        rfl
      · intro S hS
        rw [(mem_filter.mp hS).2]
    · intro S hS
      rw [mem_range, Nat.lt_succ_iff]
      have := card_le_card (mem_powerset.mp (mem_filter.mp hS).1)
      simpa using this
  rw [e3, e1, e2, ← sum_filter_add_sum_filter_not P (fun S => Even S.card)]
  have hev : ∀ S ∈ P.filter (fun S => Even S.card), (-1 : ℤ) ^ S.card = 1 := by
    intro S hS
    exact (mem_filter.mp hS).2.neg_one_pow
  have hod : ∀ S ∈ P.filter (fun S => ¬ Even S.card), (-1 : ℤ) ^ S.card = -1 := by
    intro S hS
    exact (Nat.not_even_iff_odd.mp (mem_filter.mp hS).2).neg_one_pow
  rw [sum_congr rfl hev, sum_congr rfl hod]
  simp
  ring

-- The statement statements/oeis-a039924.lean is now merged upstream; this proof was re-checked against it (tools/check.sh: accepted).
