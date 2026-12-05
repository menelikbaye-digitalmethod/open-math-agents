import OMAReductions.R_mo_506044_R2
import Mathlib

open Finset

noncomputable section

private def uniformFamily (v k : ℕ) : Finset (Finset (Fin v)) :=
  (univ : Finset (Fin v)).powersetCard k

private def edgeScore {v : ℕ} (x : Finset (Fin v) → ℝ) (t : Finset (Fin v)) : ℝ :=
  ∑ e ∈ t.powersetCard 2, x e

private def extensionCount (v k d : ℕ) : ℝ :=
  if d ≤ k then ((v - d).choose (k - d) : ℝ) else 0

private lemma card_extensions {v k : ℕ} (s : Finset (Fin v)) :
    (((uniformFamily v k).filter (s ⊆ ·)).card : ℝ) = extensionCount v k s.card := by
  by_cases hs : s.card ≤ k
  · simp [uniformFamily, extensionCount, hs,
      card_filter_powersetCard_subset s univ k (subset_univ s) hs]
  · have hempty : (uniformFamily v k).filter (s ⊆ ·) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro t ht
      obtain ⟨ht, hst⟩ := mem_filter.mp ht
      exact hs ((mem_powersetCard.mp ht).2 ▸ card_le_card hst)
    simp [extensionCount, hs, hempty]

private lemma extensionCount_nonneg (v k d : ℕ) : 0 ≤ extensionCount v k d := by
  unfold extensionCount
  split <;> positivity

private lemma extensionCount_four_le_three {v k : ℕ} (hv : k ≤ v) (hk : 3 ≤ k) :
    extensionCount v k 4 ≤ extensionCount v k 3 := by
  by_cases h : 4 ≤ k
  · simp only [extensionCount, if_pos h, if_pos hk]
    have hv' : v - 4 + 1 = v - 3 := by omega
    have hk' : k - 4 + 1 = k - 3 := by omega
    rw [← hv', ← hk', Nat.choose_succ_succ', Nat.cast_add]
    exact le_add_of_nonneg_right (by positivity)
  · simpa only [extensionCount, if_neg h] using extensionCount_nonneg v k 3

private lemma sparse_coefficient {v k : ℕ} (hv : k ≤ v) (hk : 3 ≤ k)
    (hs : 4096 * (k - 2) * (k.choose 2)^2 * (k.choose 2 + 1)^2 ≤ v - 2) :
    16 * ((k.choose 2 : ℝ) * extensionCount v k 3) ≤
      extensionCount v k 2 - 2 * extensionCount v k 3 := by
  have hm : 0 < k.choose 2 := Nat.choose_pos (by omega)
  have hsize : (16 * k.choose 2 + 2) * (k - 2) ≤ v - 2 := by
    calc
      (16 * k.choose 2 + 2) * (k - 2) ≤ (4096 * k.choose 2) * (k - 2) :=
        Nat.mul_le_mul_right _ (by omega)
      _ ≤ (4096 * (k.choose 2)^2 * (k.choose 2 + 1)^2) * (k - 2) := by
        apply Nat.mul_le_mul_right
        calc
          4096 * k.choose 2 ≤ 4096 * (k.choose 2)^2 := by
            rw [pow_two]
            exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hm)
          _ ≤ _ := Nat.le_mul_of_pos_right _ (by positivity)
      _ = 4096 * (k - 2) * (k.choose 2)^2 * (k.choose 2 + 1)^2 := by ring
      _ ≤ v - 2 := hs
  have hratio : ((v - 2 : ℕ) : ℝ) * extensionCount v k 3 =
      extensionCount v k 2 * ((k - 2 : ℕ) : ℝ) := by
    simp only [extensionCount, if_pos hk, if_pos (show 2 ≤ k by omega)]
    exact_mod_cast (show (v - 2) * (v - 3).choose (k - 3) = (v - 2).choose (k - 2) * (k - 2) by
      simpa only [show v - 3 + 1 = v - 2 by omega, show k - 3 + 1 = k - 2 by omega]
        using Nat.add_one_mul_choose_eq (v - 3) (k - 3))
  have hpos : (0 : ℝ) < ((k - 2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k - 2 by omega)
  have hmul : (16 * (k.choose 2 : ℝ) + 2) * extensionCount v k 3 ≤ extensionCount v k 2 := by
    apply (mul_le_mul_iff_right₀ hpos).mp
    calc
      _ = ((16 * (k.choose 2 : ℝ) + 2) * ((k - 2 : ℕ) : ℝ)) * extensionCount v k 3 := by ring
      _ ≤ ((v - 2 : ℕ) : ℝ) * extensionCount v k 3 :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hsize) (extensionCount_nonneg v k 3)
      _ = _ := hratio.trans (mul_comm _ _)
  linarith only [hmul]

private lemma filter_edges {v : ℕ} (t : Finset (Fin v)) :
    (uniformFamily v 2).filter (· ⊆ t) = t.powersetCard 2 := by
  ext e
  simp [uniformFamily, and_comm]

private lemma filter_extensions_union {α : Type*} [DecidableEq α]
    (B : Finset (Finset α)) (e f : Finset α) :
    (B.filter (e ⊆ ·)).filter (f ⊆ ·) = B.filter ((e ∪ f) ⊆ ·) := by
  ext t
  simp [union_subset_iff, and_assoc]

private lemma edge_inter_card_lt_two {α : Type*} [DecidableEq α] {e f : Finset α}
    (he : e.card = 2) (hf : f.card = 2) (hne : e ≠ f) : (e ∩ f).card < 2 := by
  have hle := card_le_card (inter_subset_left : e ∩ f ⊆ e)
  by_contra! hge
  have hInter : e ∩ f = e := eq_of_subset_of_card_le inter_subset_left (by omega)
  exact hne (eq_of_subset_of_card_le (inter_eq_left.mp hInter) (by omega))

private lemma sum_incidence {ι κ : Type*} (S : Finset ι) (T : Finset κ)
    (P : ι → κ → Prop) [∀ i j, Decidable (P i j)] (x : ι → ℝ) (y : κ → ℝ) :
    (∑ j ∈ T, (∑ i ∈ S.filter (P · j), x i) * y j) =
      ∑ i ∈ S, x i * ∑ j ∈ T.filter (P i), y j := by
  simp only [sum_filter]
  simp_rw [sum_mul, mul_sum, ite_mul, mul_ite, zero_mul, mul_zero]
  exact sum_comm

private lemma edgeScore_energy_lower {v k : ℕ} (hv : k ≤ v) (hk : 3 ≤ k)
    (x : Finset (Fin v) → ℝ) :
    (extensionCount v k 2 - 2 * extensionCount v k 3) *
        (∑ e ∈ uniformFamily v 2, x e ^ 2) ≤
      ∑ t ∈ uniformFamily v k, edgeScore x t ^ 2 := by
  classical
  let B := uniformFamily v k
  let E := uniformFamily v 2
  let c := extensionCount v k
  let a := c 2 - 2 * c 3 + c 4
  let b := c 3 - c 4
  let degree (i : Fin v) := ∑ e ∈ E.filter (i ∈ ·), x e
  let total := ∑ e ∈ E, x e
  have hscore (t : Finset (Fin v)) : edgeScore x t = ∑ e ∈ E.filter (· ⊆ t), x e := by
    rw [show E.filter (· ⊆ t) = t.powersetCard 2 from filter_edges t]
    rfl
  -- The number of common extensions depends only on the intersection of the two edges.
  have hcount {e f : Finset (Fin v)} (he : e ∈ E) (hf : f ∈ E) :
      ((B.filter ((e ∪ f) ⊆ ·)).card : ℝ) =
        (if f = e then a else 0) + b * ((e ∩ f).card : ℝ) + c 4 := by
    have he2 := (mem_powersetCard.mp he).2
    have hf2 := (mem_powersetCard.mp hf).2
    rw [card_extensions]
    by_cases h : f = e
    · subst f
      simp only [union_self, inter_self, he2, ite_true, Nat.cast_ofNat]
      change c 2 = a + b * 2 + c 4
      dsimp [a, b]
      ring
    · rw [if_neg h, zero_add]
      have hI := edge_inter_card_lt_two he2 hf2 (Ne.symm h)
      have hUI := card_union_add_card_inter e f
      have hcases : (e ∩ f).card = 0 ∨ (e ∩ f).card = 1 := by omega
      rcases hcases with h0 | h1
      · have hu : (e ∪ f).card = 4 := by omega
        simp [h0, hu, c]
      · have hu : (e ∪ f).card = 3 := by omega
        simp only [h1, hu, Nat.cast_one, mul_one]
        change c 3 = b + c 4
        dsimp [b]
        ring
  have hcolumn (e : Finset (Fin v)) (he : e ∈ E) :
      (∑ t ∈ B.filter (e ⊆ ·), edgeScore x t) =
        a * x e + b * (∑ i ∈ e, degree i) + c 4 * total := by
    have hswap := sum_incidence E (B.filter (e ⊆ ·)) (· ⊆ ·) x (fun _ => 1)
    simp only [← hscore, mul_one, sum_const, nsmul_eq_mul, filter_extensions_union] at hswap
    rw [hswap]
    have hdegree : (∑ f ∈ E, ((e ∩ f).card : ℝ) * x f) = ∑ i ∈ e, degree i := by
      simpa only [filter_mem_eq_inter, sum_const, nsmul_eq_mul, mul_one, one_mul, degree] using
        sum_incidence e E (· ∈ ·) (fun _ => 1) x
    calc
      _ = ∑ f ∈ E, ((if f = e then a * x f else 0) +
          b * (((e ∩ f).card : ℝ) * x f) + c 4 * x f) := by
        apply sum_congr rfl
        intro f hf
        rw [hcount he hf]
        split <;> ring
      _ = _ := by
        simp only [sum_add_distrib, ← mul_sum, sum_ite_eq_of_mem' _ _ _ he, hdegree, total]
  -- The edge, vertex and constant contributions to the energy are sums of squares.
  have hdegrees : (∑ e ∈ E, (∑ i ∈ e, degree i) * x e) = ∑ i : Fin v, degree i ^ 2 := by
    simpa only [filter_mem_eq_inter, univ_inter, degree, ← pow_two] using
      sum_incidence (univ : Finset (Fin v)) E (· ∈ ·) degree x
  have henergy : (∑ t ∈ B, edgeScore x t ^ 2) =
      a * (∑ e ∈ E, x e ^ 2) + b * (∑ i : Fin v, degree i ^ 2) + c 4 * total ^ 2 := by
    calc
      _ = ∑ e ∈ E, x e * ∑ t ∈ B.filter (e ⊆ ·), edgeScore x t := by
        simpa only [← hscore, ← pow_two] using sum_incidence E B (· ⊆ ·) x (edgeScore x)
      _ = ∑ e ∈ E, (a * x e ^ 2 + b * ((∑ i ∈ e, degree i) * x e) + c 4 * (x e * total)) := by
        apply sum_congr rfl
        intro e he
        rw [hcolumn e he]
        ring
      _ = _ := by
        simp only [sum_add_distrib, ← mul_sum, hdegrees, ← sum_mul]
        rw [pow_two total]
  change (c 2 - 2 * c 3) * (∑ e ∈ E, x e ^ 2) ≤ ∑ t ∈ B, edgeScore x t ^ 2
  rw [henergy]
  have hc : 0 ≤ c 4 := extensionCount_nonneg v k 4
  have hb : 0 ≤ b := sub_nonneg.mpr (extensionCount_four_le_three hv hk)
  have hx : 0 ≤ ∑ e ∈ E, x e ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  calc
    _ ≤ a * (∑ e ∈ E, x e ^ 2) := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hc) hx
    _ ≤ _ := le_add_of_nonneg_right (mul_nonneg hb (sum_nonneg fun _ _ => sq_nonneg _))
      |>.trans (le_add_of_nonneg_right (mul_nonneg hc (sq_nonneg _)))

private lemma edgeScore_energy_star {v k : ℕ} (hv : k ≤ v) (hk : 3 ≤ k)
    (A : Finset (Fin v)) (hA : A.card = 2) (x : Finset (Fin v) → ℝ)
    (hcenter : ∑ t ∈ (uniformFamily v k).filter (A ⊆ ·), edgeScore x t = 0) :
    (∑ t ∈ (uniformFamily v k).filter (A ⊆ ·), edgeScore x t ^ 2) ≤
      (k.choose 2 : ℝ) * extensionCount v k 3 * (∑ e ∈ uniformFamily v 2, x e ^ 2) := by
  classical
  let S := (uniformFamily v k).filter (A ⊆ ·)
  let E := uniformFamily v 2
  let y (e : Finset (Fin v)) := x e - (if e = A then x e else 0)
  have hremove (t : Finset (Fin v)) (ht : t ∈ S) : edgeScore y t = edgeScore x t - x A := by
    have hAt : A ∈ t.powersetCard 2 := mem_powersetCard.mpr ⟨(mem_filter.mp ht).2, hA⟩
    simp [edgeScore, y, sum_sub_distrib, hAt]
  -- The cross term vanishes because the scores sum to zero on the star.
  have hvariance : (∑ t ∈ S, edgeScore y t ^ 2) =
      (∑ t ∈ S, edgeScore x t ^ 2) + (S.card : ℝ) * x A ^ 2 := by
    calc
      _ = ∑ t ∈ S, (edgeScore x t ^ 2 - (2 * x A) * edgeScore x t + x A ^ 2) := by
        apply sum_congr rfl
        intro t ht
        rw [hremove t ht]
        ring
      _ = _ := by
        change ∑ t ∈ S, edgeScore x t = 0 at hcenter
        simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, hcenter, mul_zero, sub_zero,
          sum_const, nsmul_eq_mul]
  have hcount {e : Finset (Fin v)} (he : e ∈ E) (hne : e ≠ A) :
      ((S.filter (e ⊆ ·)).card : ℝ) ≤ extensionCount v k 3 := by
    have he2 := (mem_powersetCard.mp he).2
    have hi := edge_inter_card_lt_two hA he2 (Ne.symm hne)
    have hu := card_union_add_card_inter A e
    dsimp only [S]
    rw [filter_extensions_union, card_extensions]
    rcases (show (A ∪ e).card = 3 ∨ (A ∪ e).card = 4 by omega) with h3 | h4
    · rw [h3]
    · rw [h4]
      exact extensionCount_four_le_three hv hk
  have hmass : (∑ t ∈ S, ∑ e ∈ t.powersetCard 2, y e ^ 2) =
      ∑ e ∈ E, y e ^ 2 * ((S.filter (e ⊆ ·)).card : ℝ) := by
    simpa only [E, filter_edges, mul_one, sum_const, nsmul_eq_mul] using
      sum_incidence E S (· ⊆ ·) (fun e => y e ^ 2) (fun _ => 1)
  calc
    _ ≤ ∑ t ∈ S, edgeScore y t ^ 2 := by
      rw [hvariance]
      exact le_add_of_nonneg_right (by positivity)
    _ ≤ (k.choose 2 : ℝ) * (∑ t ∈ S, ∑ e ∈ t.powersetCard 2, y e ^ 2) := by
      rw [mul_sum]
      apply sum_le_sum
      intro t ht
      have htcard := (mem_powersetCard.mp (mem_filter.mp ht).1).2
      simpa only [edgeScore, card_powersetCard, htcard] using
        sq_sum_le_card_mul_sum_sq (s := t.powersetCard 2) (f := y)
    _ ≤ _ := by
      rw [hmass, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [mul_sum]
      apply sum_le_sum
      intro e he
      by_cases h : e = A
      · simp only [y, if_pos h, sub_self, zero_pow (by decide : 2 ≠ 0), zero_mul]
        exact mul_nonneg (extensionCount_nonneg v k 3) (sq_nonneg _)
      · simp only [y, if_neg h, sub_zero]
        rw [mul_comm (extensionCount v k 3)]
        exact mul_le_mul_of_nonneg_left (hcount he h) (sq_nonneg _)

theorem OMA.solution : OMA.R_mo_506044_R2.H3 := by
  intro v k hk hv hsparse A hA w r blocks h hcenter
  change (∑ t ∈ (uniformFamily v k).filter (A ⊆ ·), h t) = 0 at hcenter
  change 16 * (∑ t ∈ (uniformFamily v k).filter (A ⊆ ·), h t ^ 2) ≤
    ∑ t ∈ uniformFamily v k, h t ^ 2
  let x (e : Finset (Fin v)) : ℝ := r * w e - (if e = A then 1 else 0)
  have heq (t : Finset (Fin v)) : edgeScore x t = h t := by
    simp [edgeScore, x, h, sum_sub_distrib, ← mul_sum, hA]
  have hc : ∑ t ∈ (uniformFamily v k).filter (A ⊆ ·), edgeScore x t = 0 := by
    simpa only [heq] using hcenter
  have hu := edgeScore_energy_star hv hk A hA x hc
  have hl := edgeScore_energy_lower hv hk x
  calc
    _ ≤ 16 * ((k.choose 2 : ℝ) * extensionCount v k 3) *
        (∑ e ∈ uniformFamily v 2, x e ^ 2) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (by simpa only [heq] using hu) (by norm_num)
    _ ≤ (extensionCount v k 2 - 2 * extensionCount v k 3) *
        (∑ e ∈ uniformFamily v 2, x e ^ 2) :=
      mul_le_mul_of_nonneg_right (sparse_coefficient hv hk hsparse) (sum_nonneg fun _ _ => sq_nonneg _)
    _ ≤ _ := by simpa only [heq] using hl
