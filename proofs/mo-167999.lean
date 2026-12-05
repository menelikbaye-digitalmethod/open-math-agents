import OMAStatements.S_mo_167999
import Mathlib

namespace OMA.P_mo_167999

open Finset

private def spanSum {F : Type*} [Field F] [DecidableEq F] (A : Finset F) {m : ℕ}
    (g : Fin m → F) : Finset F :=
  (Fintype.piFinset fun _ : Fin m => A).image fun a => ∑ i, a i * g i

private lemma mem_spanSum {F : Type*} [Field F] [DecidableEq F] {A : Finset F} {m : ℕ}
    {g : Fin m → F} {x : F} :
    x ∈ spanSum A g ↔ ∃ a : Fin m → F, (∀ i, a i ∈ A) ∧ ∑ i, a i * g i = x := by
  simp [spanSum, Fintype.mem_piFinset]

private lemma spanSum_cons {F : Type*} [Field F] [DecidableEq F] (A : Finset F) {m : ℕ}
    (g₀ : F) (g : Fin m → F) :
    spanSum A (Fin.cons g₀ g) = (spanSum A g ×ˢ A).image fun p => p.1 + p.2 * g₀ := by
  ext x
  simp only [mem_spanSum, mem_image, mem_product]
  constructor
  · rintro ⟨a, ha, rfl⟩
    refine ⟨(∑ i : Fin m, a i.succ * g i, a 0), ⟨⟨fun i => a i.succ, fun i => ha i.succ, rfl⟩, ha 0⟩, ?_⟩
    rw [Fin.sum_univ_succ, add_comm]
    simp
  · rintro ⟨⟨s, a₀⟩, ⟨⟨a, ha, rfl⟩, ha₀⟩, rfl⟩
    refine ⟨Fin.cons a₀ a, Fin.cases ha₀ ha, ?_⟩
    rw [Fin.sum_univ_succ, add_comm]
    simp

private lemma card_le_image_add_mul {F : Type*} [Field F] [DecidableEq F]
    {S A : Finset F} (hA : A.Nonempty) (g : F) :
    S.card ≤ ((S ×ˢ A).image fun p => p.1 + p.2 * g).card := by
  obtain ⟨a₀, ha₀⟩ := hA
  calc S.card = (S.image fun s => s + a₀ * g).card :=
        (card_image_of_injective S fun _ _ h => add_right_cancel h).symm
    _ ≤ ((S ×ˢ A).image fun p => p.1 + p.2 * g).card :=
        card_le_card fun x hx => by
          obtain ⟨s, hs, rfl⟩ := mem_image.mp hx
          exact mem_image.mpr ⟨(s, a₀), mem_product.mpr ⟨hs, ha₀⟩, rfl⟩

private lemma dilate_step {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (S A : Finset F) (hS : S.Nonempty) (hA : 2 ≤ A.card) :
    ∃ g : F,
      let T := (S ×ˢ A).image fun p => p.1 + p.2 * g
      Fintype.card F < 2 * T.card ∨ A.card * S.card ^ 2 ≤ T.card ^ 2 := by
  let q := Fintype.card F
  let T : F → Finset F := fun g => (S ×ˢ A).image fun p => p.1 + p.2 * g
  let r : F → F → ℕ := fun g z => ((S ×ˢ A).filter fun p => p.1 + p.2 * g = z).card
  let E : F → ℕ := fun g => ∑ z ∈ T g, (r g z) ^ 2
  have hE_eq : ∀ g, E g =
      ∑ p ∈ S ×ˢ A, ∑ p' ∈ S ×ˢ A, if p.1 + p.2 * g = p'.1 + p'.2 * g then 1 else 0 := by
    intro g
    have hE1 : E g = ∑ z : F, (r g z) ^ 2 := by
      refine sum_subset (subset_univ _) fun z _ hnz => ?_
      have : (S ×ˢ A).filter (fun p => p.1 + p.2 * g = z) = ∅ := by
        rw [filter_eq_empty_iff]
        intro p hp h
        exact hnz (mem_image.mpr ⟨p, hp, h⟩)
      simp [r, this]
    rw [hE1]
    have hsq : ∀ z : F, (r g z) ^ 2 =
        ∑ p ∈ S ×ˢ A, ∑ p' ∈ S ×ˢ A, if p.1 + p.2 * g = z ∧ p'.1 + p'.2 * g = z then 1 else 0 := by
      intro z
      simp only [r, sq, card_filter, sum_mul]
      refine sum_congr rfl fun p _ => ?_
      split_ifs with h <;> simp [h]
    simp_rw [hsq]
    rw [sum_comm]
    refine sum_congr rfl fun p _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun p' _ => ?_
    rw [sum_eq_single (p.1 + p.2 * g)]
    · simp [eq_comm]
    · intro z _ hz; simp [hz.symm]
    · simp
  have hsum : ∑ g : F, E g ≤ q * S.card * A.card + S.card ^ 2 * A.card * (A.card - 1) := by
    simp_rw [hE_eq]
    rw [sum_comm]
    have hswap : ∑ p ∈ S ×ˢ A, ∑ g : F, ∑ p' ∈ S ×ˢ A,
        (if p.1 + p.2 * g = p'.1 + p'.2 * g then 1 else 0) =
        ∑ p ∈ S ×ˢ A, ∑ p' ∈ S ×ˢ A,
          (univ.filter fun g : F => p.1 + p.2 * g = p'.1 + p'.2 * g).card := by
      refine sum_congr rfl fun p _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun p' _ => ?_
      rw [card_filter]
    rw [hswap]
    have hpt : ∀ p ∈ S ×ˢ A, ∀ p' ∈ S ×ˢ A,
        (univ.filter fun g : F => p.1 + p.2 * g = p'.1 + p'.2 * g).card ≤
          (if p = p' then q else 0) + (if p.2 ≠ p'.2 then 1 else 0) := by
      intro ⟨s1, a1⟩ _ ⟨s2, a2⟩ _
      by_cases ha : a1 = a2
      · subst ha
        by_cases hs : s1 = s2
        · subst hs; simp [q]
        · simp [hs]
      · have hsub : univ.filter (fun g : F => s1 + a1 * g = s2 + a2 * g) ⊆
            {(s2 - s1) / (a1 - a2)} := by
          intro g hg
          have h := (mem_filter.mp hg).2
          rw [mem_singleton, eq_div_iff (sub_ne_zero.mpr ha)]
          linear_combination h
        have hc : (univ.filter fun g : F => s1 + a1 * g = s2 + a2 * g).card ≤ 1 :=
          (card_le_card hsub).trans (by simp)
        simp [ha, hc]
    calc ∑ p ∈ S ×ˢ A, ∑ p' ∈ S ×ˢ A,
            (univ.filter fun g : F => p.1 + p.2 * g = p'.1 + p'.2 * g).card
        ≤ ∑ p ∈ S ×ˢ A, ∑ p' ∈ S ×ˢ A,
            ((if p = p' then q else 0) + (if p.2 ≠ p'.2 then 1 else 0)) :=
          sum_le_sum fun p hp => sum_le_sum fun p' hp' => hpt p hp p' hp'
      _ = (∑ p ∈ S ×ˢ A, ∑ p' ∈ S ×ˢ A, if p = p' then q else 0) +
            ∑ p ∈ S ×ˢ A, ∑ p' ∈ S ×ˢ A, if p.2 ≠ p'.2 then 1 else 0 := by
          simp_rw [sum_add_distrib]
      _ = q * S.card * A.card + S.card ^ 2 * A.card * (A.card - 1) := by
          congr 1
          · have h1 : ∀ p ∈ S ×ˢ A, ∑ p' ∈ S ×ˢ A, (if p = p' then q else 0) = q :=
              fun p hp => by simp [hp]
            rw [sum_congr rfl h1, sum_const, card_product, smul_eq_mul]; ring
          · simp only [sum_product]
            have ha : ∀ a1 ∈ A, ∑ a2 ∈ A, (if a1 ≠ a2 then 1 else 0) = A.card - 1 := by
              intro a1 ha1
              rw [← card_filter]
              have : A.filter (fun a2 => a1 ≠ a2) = A.erase a1 := by
                ext x; simp [ne_comm, and_comm]
              rw [this, card_erase_of_mem ha1]
            calc ∑ _s1 ∈ S, ∑ a1 ∈ A, ∑ _s2 ∈ S, ∑ a2 ∈ A, (if a1 ≠ a2 then 1 else 0)
                = ∑ _s1 ∈ S, ∑ _a1 ∈ A, ∑ _s2 ∈ S, (A.card - 1) :=
                  sum_congr rfl fun _ _ => sum_congr rfl fun a1 ha1 =>
                    sum_congr rfl fun _ _ => ha a1 ha1
              _ = S.card ^ 2 * A.card * (A.card - 1) := by
                  simp only [sum_const, smul_eq_mul]; ring
  have ⟨g, hg⟩ : ∃ g : F, q * E g ≤ ∑ g' : F, E g' := by
    by_contra! h
    have h1 : ∑ _ : F, ∑ g' : F, E g' < ∑ g : F, q * E g :=
      sum_lt_sum_of_nonempty univ_nonempty fun g _ => h g
    rw [sum_const, card_univ, smul_eq_mul, ← mul_sum] at h1
    exact lt_irrefl _ h1
  have hg' : q * E g ≤ q * S.card * A.card + S.card ^ 2 * A.card * (A.card - 1) := hg.trans hsum
  have hr1 : ∑ z ∈ T g, r g z = S.card * A.card := by
    rw [← card_product, card_eq_sum_card_fiberwise (f := fun p : F × F => p.1 + p.2 * g)
      fun p hp => mem_image_of_mem _ hp]
  have hcs : (S.card * A.card) ^ 2 ≤ (T g).card * E g := by
    have hZ : (∑ z ∈ T g, (r g z : ℤ)) ^ 2 ≤ ((T g).card : ℤ) * ∑ z ∈ T g, (r g z : ℤ) ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    have hN : (∑ z ∈ T g, r g z) ^ 2 ≤ (T g).card * E g := by exact_mod_cast hZ
    rwa [hr1] at hN
  have hmain : q * S.card * A.card ≤ (T g).card * (q + S.card * (A.card - 1)) := by
    have h1 : q * (S.card * A.card) ^ 2 ≤
        (T g).card * (q * S.card * A.card + S.card ^ 2 * A.card * (A.card - 1)) :=
      (Nat.mul_le_mul_left q hcs).trans
        (by rw [← mul_assoc, mul_comm q, mul_assoc]; exact Nat.mul_le_mul_left _ hg')
    have h2 : (q * S.card * A.card) * (S.card * A.card) ≤
        ((T g).card * (q + S.card * (A.card - 1))) * (S.card * A.card) := by
      calc (q * S.card * A.card) * (S.card * A.card)
          = q * (S.card * A.card) ^ 2 := by ring
        _ ≤ (T g).card * (q * S.card * A.card + S.card ^ 2 * A.card * (A.card - 1)) := h1
        _ = ((T g).card * (q + S.card * (A.card - 1))) * (S.card * A.card) := by ring
    exact Nat.le_of_mul_le_mul_right h2 (mul_pos hS.card_pos (by omega))
  refine ⟨g, ?_⟩
  by_cases hbig : q < 2 * (T g).card
  · exact Or.inl hbig
  · right
    have h2 : S.card * (A.card + 1) ≤ 2 * (T g).card := by
      have hT : 2 * (T g).card ≤ q := by omega
      have hsub : S.card * (A.card - 1) + S.card = S.card * A.card := by
        rw [← mul_add_one, Nat.sub_add_cancel (by omega)]
      have h1 : q * (S.card * (A.card + 1)) ≤ q * (2 * (T g).card) := by
        nlinarith [hmain, Nat.mul_le_mul_right (S.card * (A.card - 1)) hT]
      exact Nat.le_of_mul_le_mul_left h1 Fintype.card_pos
    have hsq : (S.card * (A.card + 1)) ^ 2 ≤ (2 * (T g).card) ^ 2 :=
      pow_le_pow_left₀ (Nat.zero_le _) h2 2
    have h4 : 4 * A.card ≤ (A.card + 1) ^ 2 := by
      zify; nlinarith [sq_nonneg ((A.card : ℤ) - 1)]
    nlinarith [mul_pow S.card (A.card + 1) 2, mul_pow 2 (T g).card 2,
      Nat.mul_le_mul_right (S.card ^ 2) h4]

private lemma exists_large_span {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (A : Finset F) (hA : 2 ≤ A.card) :
    ∀ m : ℕ, ∃ g : Fin m → F,
      Fintype.card F < 2 * (spanSum A g).card ∨ A.card ^ m ≤ (spanSum A g).card ^ 2 := by
  intro m
  induction m with
  | zero =>
    refine ⟨Fin.elim0, Or.inr ?_⟩
    have h0 : spanSum A (Fin.elim0 : Fin 0 → F) = {0} := by
      ext x; simp [mem_spanSum, eq_comm]
    simp [h0]
  | succ m ih =>
    obtain ⟨g, hg | hg⟩ := ih
    · refine ⟨Fin.cons 0 g, Or.inl ?_⟩
      rw [spanSum_cons]
      exact hg.trans_le (Nat.mul_le_mul_left 2 (card_le_image_add_mul (card_pos.mp (by omega)) 0))
    · have hSne : (spanSum A g).Nonempty := by
        obtain ⟨a₀, ha₀⟩ := card_pos.mp (show 0 < A.card by omega)
        exact ⟨∑ i, a₀ * g i, mem_spanSum.mpr ⟨fun _ => a₀, fun _ => ha₀, rfl⟩⟩
      obtain ⟨g₀, hstep⟩ := dilate_step (spanSum A g) A hSne hA
      refine ⟨Fin.cons g₀ g, ?_⟩
      rw [spanSum_cons]
      rcases hstep with hbig | hgrow
      · exact Or.inl hbig
      · refine Or.inr ?_
        calc A.card ^ (m + 1) = A.card * A.card ^ m := by rw [pow_succ']
          _ ≤ A.card * (spanSum A g).card ^ 2 := Nat.mul_le_mul_left _ hg
          _ ≤ _ := hgrow

end OMA.P_mo_167999

open Finset OMA.P_mo_167999 in
theorem OMA.solution : type_of% @OMA.S_mo_167999.main := by
  refine ⟨6, by norm_num, ?_⟩
  intro F _ _ A hA _
  classical
  have hAq : A.card ≤ Fintype.card F := card_le_univ A
  have hlogA : 0 < Real.log (A.card : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < A.card))
  have hlogq : Real.log (A.card : ℝ) ≤ Real.log (Fintype.card F : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast hAq)
  let L := Real.log (Fintype.card F : ℝ) / Real.log (A.card : ℝ)
  have hL : 1 ≤ L := (one_le_div hlogA).mpr hlogq
  let m := ⌊2 * L⌋₊ + 1
  obtain ⟨g, hg | hg⟩ := exists_large_span A hA m
  · refine ⟨m + m, Fin.append g g, ?_, ?_⟩
    · have hm : (m : ℝ) ≤ 2 * L + 1 := by
        dsimp [m]; push_cast
        linarith [Nat.floor_le (show 0 ≤ 2 * L by linarith)]
      push_cast
      rw [mul_div_assoc]
      change (m : ℝ) + m ≤ 6 * L
      linarith
    · intro x
      let S := spanSum A g
      let S' := S.image fun s => x - s
      have hS' : S'.card = S.card :=
        card_image_of_injective S fun _ _ h => sub_right_inj.mp h
      have hnd : ¬ Disjoint S S' := by
        intro hd
        have hle : (S ∪ S').card ≤ Fintype.card F := card_le_univ _
        rw [card_union_of_disjoint hd, hS'] at hle
        dsimp only [S] at hle
        omega
      rw [not_disjoint_iff] at hnd
      obtain ⟨s1, hs1, hs1'⟩ := hnd
      obtain ⟨s2, hs2, hsub⟩ := mem_image.mp hs1'
      obtain ⟨a1, ha1, rfl⟩ := mem_spanSum.mp hs1
      obtain ⟨a2, ha2, rfl⟩ := mem_spanSum.mp hs2
      refine ⟨Fin.append a1 a2, Fin.addCases (fun i => by rw [Fin.append_left]; exact ha1 i)
        (fun i => by rw [Fin.append_right]; exact ha2 i), ?_⟩
      rw [Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right]
      linear_combination -hsub
  · exfalso
    have hq2 : Fintype.card F ^ 2 < A.card ^ m := by
      have hlt : 2 * L < (m : ℝ) := by dsimp [m]; push_cast; exact Nat.lt_floor_add_one _
      have hlog : Real.log ((Fintype.card F : ℝ) ^ 2) < Real.log ((A.card : ℝ) ^ m) := by
        rw [Real.log_pow, Real.log_pow, Nat.cast_ofNat]
        exact (div_lt_iff₀ hlogA).mp (by simpa [L, mul_div_assoc] using hlt)
      have hR : (Fintype.card F : ℝ) ^ 2 < (A.card : ℝ) ^ m :=
        (Real.log_lt_log_iff (by positivity) (by positivity)).mp hlog
      exact_mod_cast hR
    have hle : (spanSum A g).card ^ 2 ≤ Fintype.card F ^ 2 :=
      pow_le_pow_left₀ (by omega) (card_le_univ _) 2
    omega
