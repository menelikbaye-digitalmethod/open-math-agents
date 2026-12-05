import OMAStatements.S_mo_448683
import Mathlib

namespace OMA.P_mo_448683

open Finset OMA.S_mo_448683

lemma G (U D I : Finset ℕ) (m : ℕ) (ψ : Finset ℕ → Finset ℕ) :
    ((U.powersetCard m).filter (fun A => A ∩ D = ψ (A ∩ I))).card ≤
      2 ^ I.card * (U \ D).card.choose ((U \ D).card / 2) := by
  classical
  set T : Finset (Finset ℕ × Finset ℕ) := I.powerset.biUnion
    (fun J => ((U \ D).powersetCard (m - (ψ J).card)).image (fun R => (J, R))) with hT
  have h1 : ((U.powersetCard m).filter (fun A => A ∩ D = ψ (A ∩ I))).card ≤ T.card := by
    apply Finset.card_le_card_of_injOn (fun A => (A ∩ I, A \ D))
    · intro A hA
      rw [Finset.mem_coe, mem_filter, mem_powersetCard] at hA
      obtain ⟨⟨hAU, hAc⟩, hAD⟩ := hA
      rw [Finset.mem_coe, hT, mem_biUnion]
      refine ⟨A ∩ I, mem_powerset.mpr inter_subset_right, ?_⟩
      rw [mem_image]
      refine ⟨A \ D, ?_, rfl⟩
      rw [mem_powersetCard]
      refine ⟨sdiff_subset_sdiff hAU (subset_refl _), ?_⟩
      have := Finset.card_sdiff_add_card_inter A D
      rw [← hAD]
      omega
    · intro A hA A' hA' hEq
      rw [Finset.mem_coe, mem_filter] at hA hA'
      simp only [Prod.mk.injEq] at hEq
      have e1 : A ∩ D = A' ∩ D := by rw [hA.2, hA'.2, hEq.1]
      rw [← Finset.sdiff_union_inter A D, ← Finset.sdiff_union_inter A' D, hEq.2, e1]
  refine h1.trans ?_
  rw [hT]
  refine Finset.card_biUnion_le.trans ?_
  calc ∑ J ∈ I.powerset, (((U \ D).powersetCard (m - (ψ J).card)).image (fun R => (J, R))).card
      ≤ ∑ _J ∈ I.powerset, (U \ D).card.choose ((U \ D).card / 2) := by
        apply Finset.sum_le_sum
        intro J _
        refine Finset.card_image_le.trans ?_
        rw [card_powersetCard]
        exact Nat.choose_le_middle _ _
    _ = 2 ^ I.card * (U \ D).card.choose ((U \ D).card / 2) := by
        rw [sum_const, card_powerset, smul_eq_mul]

lemma exc_cases (A B : Finset ℕ) (s : ℕ) (h : s ∈ exceptional A B) :
    (∀ x ∈ A, ∀ y ∈ B, x + y ≠ s) ∨
      ((∀ x ∈ A, ∀ y ∈ A, x + y ≠ s) ∧ (∀ x ∈ B, ∀ y ∈ B, x + y ≠ s)) := by
  simp only [exceptional, mem_union, mem_sdiff, mem_image₂, Nat.add_eq] at h
  rcases h with ⟨_, h2⟩ | ⟨_, h2⟩
  · left
    intro x hx y hy hxy
    exact h2 ⟨x, hx, y, hy, hxy⟩
  · right
    constructor
    · intro x hx y hy hxy
      exact h2 (Or.inl ⟨x, hx, y, hy, hxy⟩)
    · intro x hx y hy hxy
      exact h2 (Or.inr ⟨x, hx, y, hy, hxy⟩)

lemma exc_lt (m : ℕ) (A B : Finset ℕ) (hA : A ⊆ range (2 * m)) (hB : B ⊆ range (2 * m))
    (s : ℕ) (h : s ∈ exceptional A B) : s < 4 * m := by
  simp only [exceptional, mem_union, mem_sdiff, mem_image₂, Nat.add_eq] at h
  have key : ∀ X Y : Finset ℕ, X ⊆ range (2 * m) → Y ⊆ range (2 * m) →
      (∃ x ∈ X, ∃ y ∈ Y, x + y = s) → s < 4 * m := by
    rintro X Y hX hY ⟨x, hx, y, hy, hxy⟩
    have := mem_range.mp (hX hx)
    have := mem_range.mp (hY hy)
    omega
  rcases h with ⟨h1 | h1, _⟩ | ⟨h1, _⟩
  · exact key A A hA hA h1
  · exact key B B hB hB h1
  · exact key A B hA hB h1

lemma count (m a b k s : ℕ) (hab : a + b = s) (hk : a + 2 * k ≤ b + 1) (hb : b < 2 * m) :
    ((powersetCard m (range (2 * m))).filter
      (fun A => s ∈ exceptional A (range (2 * m) \ A))).card ≤
      2 * (2 ^ k * Nat.centralBinom (m - k)) := by
  classical
  set U := range (2 * m) with hU
  set I := Finset.Ico a (a + k) with hI
  set D := Finset.Ico a (a + k) ∪ Finset.Ico (b + 1 - k) (b + 1) with hD
  have hDU : D ⊆ U := by
    intro x hx
    rw [hD, mem_union, mem_Ico, mem_Ico] at hx
    rw [hU, mem_range]
    omega
  have hDc : D.card = 2 * k := by
    rw [hD, card_union_of_disjoint, Nat.card_Ico, Nat.card_Ico]
    · omega
    · rw [Finset.disjoint_left]
      intro x hx hx'
      rw [mem_Ico] at hx hx'
      omega
  have hUD : (U \ D).card = 2 * (m - k) := by
    have := Finset.card_sdiff_add_card_inter U D
    rw [Finset.inter_eq_right.mpr hDU, hDc, hU, card_range] at this
    rw [hU]
    omega
  have hIc : I.card = k := by rw [hI, Nat.card_Ico]; omega
  have hchoose : (U \ D).card.choose ((U \ D).card / 2) = Nat.centralBinom (m - k) := by
    rw [hUD, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2), Nat.centralBinom_eq_two_mul_choose]
  have hDfacts : ∀ x ∈ D, x < 2 * m ∧ s - x < 2 * m ∧ x + (s - x) = s ∧ (x ∈ I ∨ s - x ∈ I) := by
    intro x hx
    rw [hD, mem_union, mem_Ico, mem_Ico] at hx
    rw [hI, mem_Ico, mem_Ico]
    omega
  let ψ₁ : Finset ℕ → Finset ℕ := fun J => D.filter (fun x => x ∈ J ∨ (s - x) ∈ J)
  let ψ₂ : Finset ℕ → Finset ℕ := fun J => D.filter (fun x => x ∈ J ∨ (x ∉ I ∧ (s - x) ∉ J))
  have hsub : (powersetCard m U).filter (fun A => s ∈ exceptional A (U \ A)) ⊆
      (powersetCard m U).filter (fun A => A ∩ D = ψ₁ (A ∩ I)) ∪
      (powersetCard m U).filter (fun A => A ∩ D = ψ₂ (A ∩ I)) := by
    intro A hA
    rw [mem_filter] at hA
    obtain ⟨hAF, hex⟩ := hA
    rw [mem_union, mem_filter, mem_filter]
    rcases exc_cases _ _ _ hex with h | ⟨h1, h2⟩
    · left
      refine ⟨hAF, ?_⟩
      ext x
      simp only [ψ₁, mem_inter, mem_filter]
      by_cases hxD : x ∈ D
      · obtain ⟨f1, f2, f3, f4⟩ := hDfacts x hxD
        have e : x ∈ A ↔ (s - x) ∈ A := by
          constructor
          · intro hx
            by_contra hy
            exact h x hx (s - x) (mem_sdiff.mpr ⟨mem_range.mpr f2, hy⟩) f3
          · intro hy
            by_contra hx
            exact h (s - x) hy x (mem_sdiff.mpr ⟨mem_range.mpr f1, hx⟩) (by omega)
        tauto
      · tauto
    · right
      refine ⟨hAF, ?_⟩
      ext x
      simp only [ψ₂, mem_inter, mem_filter]
      by_cases hxD : x ∈ D
      · obtain ⟨f1, f2, f3, f4⟩ := hDfacts x hxD
        have e : x ∈ A ↔ (s - x) ∉ A := by
          constructor
          · intro hx hy
            exact h1 x hx (s - x) hy f3
          · intro hy
            by_contra hx
            exact h2 x (mem_sdiff.mpr ⟨mem_range.mpr f1, hx⟩) (s - x)
              (mem_sdiff.mpr ⟨mem_range.mpr f2, hy⟩) f3
        tauto
      · tauto
  refine (Finset.card_le_card hsub).trans ?_
  refine (Finset.card_union_le _ _).trans ?_
  have g1 := G U D I m ψ₁
  have g2 := G U D I m ψ₂
  rw [hchoose, hIc] at g1 g2
  omega

lemma cb3 (j : ℕ) (hj : 1 ≤ j) : 3 * Nat.centralBinom j ≤ Nat.centralBinom (j + 1) := by
  have h := Nat.succ_mul_centralBinom_succ j
  have h' : (j + 1) * (3 * Nat.centralBinom j) ≤ (j + 1) * Nat.centralBinom (j + 1) := by
    rw [h]
    nlinarith [Nat.mul_le_mul_right (Nat.centralBinom j) hj]
  exact Nat.le_of_mul_le_mul_left h' (by omega)

lemma cbpow (m k : ℕ) (hk : k < m) : 3 ^ k * Nat.centralBinom (m - k) ≤ Nat.centralBinom m := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := cb3 (m - (k + 1)) (by omega)
    have e : m - (k + 1) + 1 = m - k := by omega
    rw [e] at h1
    calc 3 ^ (k + 1) * Nat.centralBinom (m - (k + 1))
        = 3 ^ k * (3 * Nat.centralBinom (m - (k + 1))) := by ring
      _ ≤ 3 ^ k * Nat.centralBinom (m - k) := Nat.mul_le_mul_left _ h1
      _ ≤ Nat.centralBinom m := ih (by omega)

lemma cbpow' (m k : ℕ) (hk : k ≤ m) :
    2 * (3 ^ k * Nat.centralBinom (m - k)) ≤ 3 * Nat.centralBinom m := by
  rcases Nat.lt_or_ge k m with h | h
  · have := cbpow m k h
    omega
  · have hkm : k = m := le_antisymm hk h
    subst hkm
    cases k with
    | zero => simp
    | succ n =>
      have := cbpow (n + 1) n (by omega)
      have e : n + 1 - n = 1 := by omega
      have c1 : Nat.centralBinom 1 = 2 := by simp [Nat.centralBinom]
      rw [e, c1] at this
      rw [Nat.sub_self, Nat.centralBinom_zero, pow_succ]
      omega

lemma geo (n : ℕ) : ∑ j ∈ range (2 * n), ((2 : ℝ) / 3) ^ (j / 2) = 6 - 6 * (2 / 3) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : 2 * (n + 1) = 2 * n + 1 + 1 := by ring
    have e1 : (2 * n) / 2 = n := by omega
    have e2 : (2 * n + 1) / 2 = n := by omega
    rw [e, sum_range_succ, sum_range_succ, ih, e1, e2]
    ring

/-- the number of pairs used for the sum s -/
def kk (m s : ℕ) : ℕ := if s < 2 * m then (s + 1) / 2 else (4 * m - 1 - s) / 2

lemma count' (m s : ℕ) (hm : 1 ≤ m) (hs : s < 4 * m) :
    (((powersetCard m (range (2 * m))).filter
      (fun A => s ∈ exceptional A (range (2 * m) \ A))).card : ℝ) ≤
      3 * (Nat.centralBinom m : ℝ) * ((2 : ℝ) / 3) ^ (kk m s) := by
  have hc : ((powersetCard m (range (2 * m))).filter
      (fun A => s ∈ exceptional A (range (2 * m) \ A))).card ≤
      2 * (2 ^ (kk m s) * Nat.centralBinom (m - kk m s)) := by
    unfold kk
    split_ifs with h
    · exact count m 0 s ((s + 1) / 2) s (by omega) (by omega) h
    · exact count m (s - 2 * m + 1) (2 * m - 1) ((4 * m - 1 - s) / 2) s (by omega) (by omega)
        (by omega)
  have hkm : kk m s ≤ m := by
    unfold kk
    split_ifs <;> omega
  have h3 := cbpow' m (kk m s) hkm
  generalize kk m s = k at *
  have hc' : (((powersetCard m (range (2 * m))).filter
      (fun A => s ∈ exceptional A (range (2 * m) \ A))).card : ℝ) ≤
      2 * (2 ^ k * (Nat.centralBinom (m - k) : ℝ)) := by exact_mod_cast hc
  have h3' : 2 * ((3 : ℝ) ^ k * (Nat.centralBinom (m - k) : ℝ)) ≤ 3 * (Nat.centralBinom m : ℝ) := by
    exact_mod_cast h3
  refine hc'.trans ?_
  rw [div_pow]
  have e : 2 * ((2 : ℝ) ^ k * (Nat.centralBinom (m - k) : ℝ)) =
      (2 * ((3 : ℝ) ^ k * (Nat.centralBinom (m - k) : ℝ))) * (2 ^ k / 3 ^ k) := by
    field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_right h3' (by positivity)

lemma sumkk (m : ℕ) : ∑ s ∈ range (4 * m), ((2 : ℝ) / 3) ^ (kk m s) ≤ 12 := by
  have e4 : 4 * m = 2 * m + 2 * m := by ring
  rw [e4, sum_range_add]
  have hle : ∀ a b : ℕ, a ≤ b → ((2 : ℝ) / 3) ^ b ≤ (2 / 3) ^ a := fun a b hab =>
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hab
  have g := geo m
  have gp : (0 : ℝ) ≤ (2 / 3) ^ m := by positivity
  have s1 : ∑ s ∈ range (2 * m), ((2 : ℝ) / 3) ^ (kk m s) ≤ 6 := by
    calc ∑ s ∈ range (2 * m), ((2 : ℝ) / 3) ^ (kk m s)
        ≤ ∑ s ∈ range (2 * m), ((2 : ℝ) / 3) ^ (s / 2) := by
          apply sum_le_sum
          intro s hs
          rw [mem_range] at hs
          apply hle
          unfold kk
          rw [if_pos hs]
          omega
      _ ≤ 6 := by rw [g]; linarith
  have s2 : ∑ s ∈ range (2 * m), ((2 : ℝ) / 3) ^ (kk m (2 * m + s)) ≤ 6 := by
    calc ∑ s ∈ range (2 * m), ((2 : ℝ) / 3) ^ (kk m (2 * m + s))
        ≤ ∑ s ∈ range (2 * m), ((2 : ℝ) / 3) ^ ((2 * m - 1 - s) / 2) := by
          apply sum_le_sum
          intro s hs
          rw [mem_range] at hs
          apply hle
          unfold kk
          rw [if_neg (by omega)]
          omega
      _ = ∑ s ∈ range (2 * m), ((2 : ℝ) / 3) ^ (s / 2) :=
          Finset.sum_range_reflect (fun j => ((2 : ℝ) / 3) ^ (j / 2)) (2 * m)
      _ ≤ 6 := by rw [g]; linarith
  linarith

lemma bound (m : ℕ) (hm : 1 ≤ m) : expected m ≤ 36 := by
  classical
  have hF : ((range (2 * m)).powersetCard m).card = Nat.centralBinom m := by
    rw [card_powersetCard, card_range, Nat.centralBinom_eq_two_mul_choose]
  have hpos : (0 : ℝ) < (Nat.centralBinom m : ℝ) := by
    exact_mod_cast Nat.centralBinom_pos m
  show (∑ A ∈ (range (2 * m)).powersetCard m,
    ((exceptional A (range (2 * m) \ A)).card : ℝ)) / (((range (2 * m)).powersetCard m).card : ℝ) ≤ 36
  rw [hF, div_le_iff₀ hpos]
  have hcard : ∀ A ∈ (range (2 * m)).powersetCard m,
      ((exceptional A (range (2 * m) \ A)).card : ℝ) =
        ∑ s ∈ range (4 * m), if s ∈ exceptional A (range (2 * m) \ A) then (1 : ℝ) else 0 := by
    intro A hA
    rw [mem_powersetCard] at hA
    rw [Finset.sum_ite_mem, sum_const, nsmul_eq_mul, mul_one]
    congr 2
    symm
    apply Finset.inter_eq_right.mpr
    intro s hs
    rw [mem_range]
    exact exc_lt m A _ hA.1 sdiff_subset s hs
  rw [Finset.sum_congr rfl hcard, Finset.sum_comm]
  calc ∑ s ∈ range (4 * m), ∑ A ∈ (range (2 * m)).powersetCard m,
        (if s ∈ exceptional A (range (2 * m) \ A) then (1 : ℝ) else 0)
      ≤ ∑ s ∈ range (4 * m), 3 * (Nat.centralBinom m : ℝ) * ((2 : ℝ) / 3) ^ (kk m s) := by
        apply sum_le_sum
        intro s hs
        rw [mem_range] at hs
        have := count' m s hm hs
        rw [Finset.card_filter] at this
        push_cast at this
        exact this
    _ = 3 * (Nat.centralBinom m : ℝ) * ∑ s ∈ range (4 * m), ((2 : ℝ) / 3) ^ (kk m s) := by
        rw [Finset.mul_sum]
    _ ≤ 3 * (Nat.centralBinom m : ℝ) * 12 :=
        mul_le_mul_of_nonneg_left (sumkk m) (by positivity)
    _ = 36 * (Nat.centralBinom m : ℝ) := by ring

lemma nonneg (m : ℕ) : 0 ≤ expected m := by
  unfold expected
  positivity

end OMA.P_mo_448683

open OMA.P_mo_448683 in
theorem OMA.solution : type_of% @OMA.S_mo_448683.main := by
  apply Asymptotics.IsBigO.of_bound 36
  filter_upwards with n
  rw [Real.norm_of_nonneg (nonneg _), norm_one, mul_one]
  exact bound (n + 1) (by omega)
