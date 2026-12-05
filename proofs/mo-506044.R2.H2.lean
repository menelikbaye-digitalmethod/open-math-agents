import OMAReductions.R_mo_506044_R2
import Mathlib

/-!
The second moment is bounded below using the pair incidence form, whose
vertex and constant contributions are nonnegative. In the fourth moment,
the terms involving two different edges are small because such edges
occur together in few blocks. The comparison forces one edge to carry
most of the squared weight.
-/

open scoped BigOperators

namespace McKayConcentration

open Finset
open OMA.S_mo_506044
open OMA.R_mo_506044_R2

private def blocks (v k : ℕ) := (univ : Finset (Fin v)).powersetCard k

private def edges {v : ℕ} (t : Finset (Fin v)) := t.powersetCard 2

private noncomputable def overlap {ι ι' : Type*} [DecidableEq ι'] (B : Finset ι)
    (I : ι → Finset ι') (e f : ι') : ℝ :=
  (B.filter fun t => e ∈ I t ∧ f ∈ I t).card

private lemma sum_overlap {ι ι' : Type*} [DecidableEq ι'] (B : Finset ι) (E : Finset ι')
    (I : ι → Finset ι') (hI : ∀ t ∈ B, I t ⊆ E) (g : ι' → ι' → ℝ) :
    (∑ t ∈ B, ∑ e ∈ I t, ∑ f ∈ I t, g e f) =
      ∑ e ∈ E, ∑ f ∈ E, overlap B I e f * g e f := by
  calc
    _ = ∑ t ∈ B, ∑ e ∈ E, ∑ f ∈ E, if e ∈ I t ∧ f ∈ I t then g e f else 0 := by
      apply sum_congr rfl
      intro t ht
      rw [← sum_subset (hI t ht) (f := fun e => ∑ f ∈ E,
        if e ∈ I t ∧ f ∈ I t then g e f else 0) (by intro e _ he; simp [he])]
      apply sum_congr rfl
      intro e he
      simp only [he, true_and]
      rw [← sum_filter]
      rw [filter_mem_eq_inter, inter_eq_right.mpr (hI t ht)]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro e _
      rw [sum_comm]
      apply sum_congr rfl
      intro f _
      rw [← sum_filter]
      simp [overlap]

private lemma union_star_card {v k : ℕ} (s : Finset (Fin v)) :
    ((blocks v k).filter (s ⊆ ·)).card =
      if s.card ≤ k then (v - s.card).choose (k - s.card) else 0 := by
  classical
  split_ifs with h
  · simpa [blocks] using card_filter_powersetCard_subset s univ k (subset_univ s) h
  · apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro t ht
    obtain ⟨ht, hs⟩ := mem_filter.mp ht
    exact h ((card_le_card hs).trans_eq (mem_powersetCard.mp ht).2)

private lemma overlap_union {v k : ℕ} {e f : Finset (Fin v)}
    (he : e.card = 2) (hf : f.card = 2) :
    overlap (blocks v k) edges e f = ((blocks v k).filter (e ∪ f ⊆ ·)).card := by
  classical
  unfold overlap
  have h : ((blocks v k).filter fun t => e ∈ edges t ∧ f ∈ edges t) =
      (blocks v k).filter (e ∪ f ⊆ ·) := by
    ext t
    simp [edges, mem_powersetCard, he, hf, union_subset_iff]
  rw [h]

private lemma inter_card_lt_two {α : Type*} [DecidableEq α] {e f : Finset α}
    (he : e.card = 2) (hf : f.card = 2) (hne : e ≠ f) : (e ∩ f).card < 2 := by
  by_contra! h
  exact hne ((eq_of_subset_of_card_le inter_subset_left (he ▸ h)).symm.trans
    (eq_of_subset_of_card_le inter_subset_right (hf ▸ h)))

private lemma overlap_eq {v k : ℕ} (hk : 3 ≤ k)
    {e f : Finset (Fin v)} (he : e.card = 2) (hf : f.card = 2) :
    let N : ℝ := (v-2).choose (k-2)
    let c₃ : ℝ := (v-3).choose (k-3)
    let c₄ : ℝ := if 4 ≤ k then ((v-4).choose (k-4) : ℝ) else 0
    overlap (blocks v k) edges e f =
      (N - 2 * c₃ + c₄) * (if e = f then 1 else 0) +
        (c₃ - c₄) * ((e ∩ f).card : ℝ) + c₄ := by
  classical
  dsimp only
  rw [overlap_union he hf, union_star_card]
  by_cases h : e = f
  · subst f
    simp [he, show 2 ≤ k by omega]
    ring
  have hint := inter_card_lt_two he hf h
  have hu := card_union_add_card_inter e f
  rw [he, hf] at hu
  rcases (show (e ∩ f).card = 0 ∨ (e ∩ f).card = 1 by omega) with hi | hi
  · have hcard : (e ∪ f).card = 4 := by omega
    rw [hcard, hi]
    simp [h]
  · have hcard : (e ∪ f).card = 3 := by omega
    simp [hcard, hi, h, hk]

private lemma overlap_bound {v k : ℕ} (hk : 3 ≤ k)
    {e f : Finset (Fin v)} (he : e.card = 2) (hf : f.card = 2) (hne : e ≠ f)
    (h₄ : (if 4 ≤ k then ((v-4).choose (k-4) : ℝ) else 0) ≤ ((v-3).choose (k-3) : ℝ)) :
    overlap (blocks v k) edges e f ≤ ((v-3).choose (k-3) : ℝ) := by
  have hi := inter_card_lt_two he hf hne
  rw [overlap_eq hk he hf, if_neg hne]
  rcases (show (e ∩ f).card = 0 ∨ (e ∩ f).card = 1 by omega) with hh | hh
  · simpa [hh] using h₄
  · simp [hh]

private lemma intersection_form {α : Type*} [Fintype α] [DecidableEq α]
    (E : Finset (Finset α)) (w : Finset α → ℝ) :
    (∑ e ∈ E, ∑ f ∈ E, ((e ∩ f).card : ℝ) * (w e * w f)) =
      ∑ x : α, (∑ e ∈ E, if x ∈ e then w e else 0)^2 := by
  symm
  simp only [pow_two, sum_mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  rw [sum_comm]
  apply sum_congr rfl
  intro f _
  calc
    _ = ∑ x : α, if x ∈ e ∩ f then w e * w f else 0 := by
      apply sum_congr rfl
      intro x _
      by_cases he : x ∈ e <;> by_cases hf : x ∈ f <;> simp [he, hf]
    _ = _ := by
      rw [← sum_filter, filter_mem_eq_inter, univ_inter]
      simp

private lemma sum_diagonal {α : Type*} [DecidableEq α] (E : Finset α)
    (g : α → α → ℝ) :
    (∑ e ∈ E, ∑ f ∈ E, if e = f then g e f else 0) = ∑ e ∈ E, g e e := by
  apply sum_congr rfl
  intro e he
  simp [he]

/-- The vertex and constant parts of the pair incidence form are nonnegative. -/
private lemma second_bound {v k : ℕ} (hk : 3 ≤ k) (w : Finset (Fin v) → ℝ) :
    let E := blocks v 2
    let N : ℝ := (v-2).choose (k-2)
    let c₃ : ℝ := (v-3).choose (k-3)
    let c₄ : ℝ := if 4 ≤ k then ((v-4).choose (k-4) : ℝ) else 0
    c₄ ≤ c₃ →
    (N - 2*c₃) * (∑ e ∈ E, w e ^ 2) ≤ moment k 2 w := by
  classical
  dsimp only
  intro h₄
  let E := blocks v 2
  let N : ℝ := (v-2).choose (k-2)
  let c₃ : ℝ := (v-3).choose (k-3)
  let c₄ : ℝ := if 4 ≤ k then ((v-4).choose (k-4) : ℝ) else 0
  have hI (t : Finset (Fin v)) (_ : t ∈ blocks v k) : edges t ⊆ E :=
    powersetCard_mono (subset_univ _)
  have hc (e : Finset (Fin v)) (he : e ∈ E) : e.card = 2 :=
    (mem_powersetCard.mp he).2
  change (N - 2*c₃) * (∑ e ∈ E, w e ^ 2) ≤ ∑ t ∈ blocks v k, (∑ e ∈ edges t, w e)^2
  simp only [pow_two, sum_mul_sum] at ⊢
  rw [sum_overlap _ E _ hI]
  have hform :
      (∑ e ∈ E, ∑ f ∈ E, overlap (blocks v k) edges e f * (w e * w f)) =
        (N - 2*c₃ + c₄) * (∑ e ∈ E, w e * w e) +
          (c₃-c₄) * (∑ x : Fin v, (∑ e ∈ E, if x ∈ e then w e else 0)^2) +
          c₄ * (∑ e ∈ E, w e)^2 := by
    calc
      _ = ∑ e ∈ E, ∑ f ∈ E,
          ((N - 2*c₃ + c₄) * (if e = f then 1 else 0) +
            (c₃-c₄) * ((e ∩ f).card : ℝ) + c₄) * (w e * w f) := by
        apply sum_congr rfl
        intro e he
        apply sum_congr rfl
        intro f hf
        rw [overlap_eq hk (hc e he) (hc f hf)]
      _ = _ := by
        simp only [add_mul, mul_assoc, sum_add_distrib, ← mul_sum]
        rw [intersection_form]
        simp only [ite_mul, one_mul, zero_mul, sum_diagonal, pow_two, sum_mul_sum]
        simp only [mul_sum]
  rw [hform]
  have hc₄ : 0 ≤ c₄ := by dsimp [c₄]; split <;> positivity
  have hS : 0 ≤ ∑ e ∈ E, w e * w e := sum_nonneg fun e _ => mul_self_nonneg (w e)
  have hV : 0 ≤ ∑ x : Fin v, (∑ e ∈ E, if x ∈ e then w e else 0)^2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  change c₄ ≤ c₃ at h₄
  nlinarith only [mul_nonneg hc₄ hS, mul_nonneg (sub_nonneg.mpr h₄) hV,
    mul_nonneg hc₄ (sq_nonneg (∑ e ∈ E, w e))]

private lemma split_diagonal {α : Type*} [DecidableEq α] (E : Finset α)
    (g : α → α → ℝ) :
    (∑ e ∈ E, ∑ f ∈ E, g e f) =
      (∑ e ∈ E, ∑ f ∈ E, if e = f then 0 else g e f) + ∑ e ∈ E, g e e := by
  rw [← sum_diagonal E g, ← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro f _
  by_cases h : e = f <;> simp [h]

/-- The square of a block score has a diagonal sum and a mixed sum. The latter is
controlled by Cauchy–Schwarz and the overlap bound for distinct edges. -/
private lemma fourth_bound {ι α : Type*} [DecidableEq α]
    (B : Finset ι) (E : Finset α) (I : ι → Finset α) (w : α → ℝ)
    (q N c η : ℝ)
    (hI : ∀ t ∈ B, I t ⊆ E) (hcard : ∀ t ∈ B, ((I t).card : ℝ) = q)
    (hdiag : ∀ e ∈ E, overlap B I e e = N)
    (hoff : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → overlap B I e f ≤ c)
    (hq : 1 ≤ q) (hN : 0 ≤ N) (hc : 0 ≤ c)
    (hη : 0 < η) (hηhalf : η ≤ 1/2) (hsparse : q^2*c ≤ η^2*N) :
    (∑ t ∈ B, (∑ e ∈ I t, w e)^4) ≤
      N * (∑ e ∈ E, w e^4) + 3*η*(N*(∑ e ∈ E, w e^2)^2) := by
  classical
  let S := ∑ e ∈ E, w e^2
  let T := ∑ e ∈ E, w e^4
  let D (t : ι) := ∑ e ∈ I t, w e ^ 2
  let C (t : ι) := ∑ e ∈ I t, ∑ f ∈ I t, if e = f then 0 else w e * w f
  let P (t : ι) := ∑ e ∈ I t, ∑ f ∈ I t, if e = f then 0 else w e^2 * w f^2
  change _ ≤ N*T + 3*η*(N*S^2)
  have hc' : c ≤ η^2*N := calc
    c ≤ q^2*c := by
      simpa using mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hq 2) hc
    _ ≤ _ := hsparse
  have hcN : c ≤ N := hc'.trans (by
    simpa using mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hη.le (show η ≤ 1 by linarith) 2) hN)
  have hP : (∑ t ∈ B, P t) ≤ c*S^2 := by
    dsimp only [P, S]
    rw [sum_overlap B E I hI, sq, sum_mul_sum, mul_sum]
    apply sum_le_sum
    intro e he
    rw [mul_sum]
    apply sum_le_sum
    intro f hf
    by_cases h : e = f
    · simp [h]
      positivity
    · simp only [if_neg h]
      exact mul_le_mul_of_nonneg_right (hoff e he f hf h) (by positivity)
  have hD : (∑ t ∈ B, D t ^ 2) ≤ N*S^2 := by
    dsimp only [D, S]
    simp only [sq, sum_mul_sum]
    rw [sum_overlap B E I hI, mul_sum]
    apply sum_le_sum
    intro e he
    rw [mul_sum]
    apply sum_le_sum
    intro f hf
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg (mul_self_nonneg (w e)) (mul_self_nonneg (w f)))
    by_cases h : e = f
    · subst f
      exact (hdiag e he).le
    · exact (hoff e he f hf h).trans hcN
  have hD' : (∑ t ∈ B, D t ^ 2) ≤ N*T + η^2*(N*S^2) := by
    have hsplit : (∑ t ∈ B, D t ^ 2) = (∑ t ∈ B, P t) + N*T := by
      calc
        _ = ∑ t ∈ B, (P t + (∑ e ∈ I t, ∑ f ∈ I t,
            if e = f then w e^2 * w f^2 else 0)) := by
          apply sum_congr rfl
          intro t _
          dsimp only [D, P]
          rw [sq, sum_mul_sum, split_diagonal, sum_diagonal]
        _ = _ := by
          rw [sum_add_distrib, add_right_inj, sum_overlap B E I hI]
          dsimp only [T]
          rw [mul_sum]
          apply sum_congr rfl
          intro e he
          simp only [mul_ite, mul_zero]
          simp [he, hdiag e he, ← pow_add]
    rw [hsplit]
    have := hP.trans (mul_le_mul_of_nonneg_right hc' (sq_nonneg S))
    linarith only [this]
  have hC : (∑ t ∈ B, C t ^ 2) ≤ η^2*(N*S^2) := by
    calc
      _ ≤ q^2*(∑ t ∈ B, P t) := by
        rw [mul_sum]
        apply sum_le_sum
        intro t ht
        let F := (I t) ×ˢ (I t)
        let g (p : α × α) : ℝ := if p.1 = p.2 then 0 else w p.1 * w p.2
        have hcs := sq_sum_le_card_mul_sum_sq (s := F) (f := g)
        have hF : (F.card : ℝ) = q^2 := by
          simp [F, card_product, hcard t ht, pow_two]
        have hprod : (∑ p ∈ F, g p ^ 2) = P t := by
          simp [F, P, g, sum_product, ite_pow, mul_pow]
        rw [hF, hprod] at hcs
        simpa [C, F, g, sum_product] using hcs
      _ ≤ q^2*(c*S^2) := mul_le_mul_of_nonneg_left hP (sq_nonneg q)
      _ ≤ _ := by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hsparse (sq_nonneg S)
  have hscore (t : ι) : (∑ e ∈ I t, w e)^2 = D t + C t := by
    rw [sq, sum_mul_sum, split_diagonal, add_comm]
    simp [D, C, pow_two]
  have hmix : η * (∑ t ∈ B, (∑ e ∈ I t, w e)^4) ≤
      η*(∑ t ∈ B, D t^2) + η^2*(∑ t ∈ B, D t^2) + (1+η)*(∑ t ∈ B, C t^2) := by
    simp only [mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro t _
    rw [show (4 : ℕ) = 2*2 by decide, pow_mul, hscore]
    nlinarith only [sq_nonneg (η*D t-C t)]
  apply (mul_le_mul_iff_right₀ hη).mp
  calc
    _ ≤ η*(∑ t ∈ B, D t^2) + η^2*(∑ t ∈ B, D t^2) + (1+η)*(∑ t ∈ B, C t^2) := hmix
    _ ≤ η*(N*T + η^2*(N*S^2)) + η^2*(N*S^2) + (1+η)*(η^2*(N*S^2)) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left hD' hη.le)
        (mul_le_mul_of_nonneg_left hD (sq_nonneg η)))
        (mul_le_mul_of_nonneg_left hC (by positivity))
    _ ≤ η*(N*T + 3*η*(N*S^2)) := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hηhalf)
        (mul_nonneg (sq_nonneg η) (mul_nonneg hN (sq_nonneg S)))]

/-- A small residual in squared edge weight gives uniform control after centering
at the mean score of the blocks containing the dominant edge. -/
private lemma center_on_edge {v k : ℕ} (hk : 3 ≤ k) (hv : k ≤ v)
    (w : Finset (Fin v) → ℝ) (A : Finset (Fin v)) (hA : A ∈ blocks v 2)
    (ha : w A ≠ 0)
    (hres : (k.choose 2 : ℝ) * ((∑ e ∈ blocks v 2, w e ^ 2) - w A ^ 2) ≤ w A ^ 2 / 9) :
    ∃ r : ℝ, r ≠ 0 ∧
      let h := fun t => r * (∑ e ∈ edges t, w e) - (if A ⊆ t then 1 else 0)
      (∑ t ∈ (blocks v k).filter (A ⊆ ·), h t) = 0 ∧
        ∀ t ∈ blocks v k, |h t| ≤ 1 := by
  classical
  let E := blocks v 2
  let B := blocks v k
  let F := B.filter (A ⊆ ·)
  let N : ℝ := (v-2).choose (k-2)
  let q : ℝ := k.choose 2
  let a := w A
  let u (t : Finset (Fin v)) := ∑ e ∈ (edges t).erase A, w e
  let μ := (∑ t ∈ F, u t) / N
  let m := a + μ
  have hAc : A.card = 2 := (mem_powersetCard.mp hA).2
  have hN : 0 < N := by
    dsimp [N]
    exact_mod_cast Nat.choose_pos (show k-2 ≤ v-2 by omega)
  have hNcard : (F.card : ℝ) = N := by
    rw [show F.card = (v-2).choose (k-2) from cardinal_star A hAc (by omega)]
  have hsum : (∑ e ∈ E.erase A, w e^2) = (∑ e ∈ E, w e^2) - a^2 :=
    eq_sub_of_add_eq (sum_erase_add E (fun e => w e^2) hA)
  have hu (t : Finset (Fin v)) (ht : t ∈ B) : |u t| ≤ |a| / 3 := by
    have hc : (((edges t).erase A).card : ℝ) ≤ q := by
      have htc := (mem_powersetCard.mp ht).2
      have h := card_le_card (erase_subset A (edges t))
      rw [show (edges t).card = k.choose 2 by simp [edges, htc]] at h
      change _ ≤ (k.choose 2 : ℝ)
      exact_mod_cast h
    have hsub : (edges t).erase A ⊆ E.erase A :=
      erase_subset_erase A (powersetCard_mono (subset_univ t))
    have hsq : u t ^ 2 ≤ a^2 / 9 := calc
      _ ≤ (((edges t).erase A).card : ℝ) * (∑ e ∈ (edges t).erase A, w e^2) :=
        sq_sum_le_card_mul_sum_sq
      _ ≤ q * (∑ e ∈ E.erase A, w e^2) :=
        mul_le_mul hc (sum_le_sum_of_subset_of_nonneg hsub (fun e _ _ => sq_nonneg (w e)))
          (sum_nonneg fun e _ => sq_nonneg (w e)) (by positivity)
      _ ≤ _ := by rw [hsum]; exact hres
    apply nonneg_le_nonneg_of_sq_le_sq (by positivity)
    calc
      |u t| * |u t| = u t^2 := by rw [← sq, sq_abs]
      _ ≤ a^2/9 := hsq
      _ = (|a|/3) * (|a|/3) := by rw [← sq, div_pow, sq_abs]; norm_num
  have hscore (t : Finset (Fin v)) :
      (∑ e ∈ edges t, w e) = u t + (if A ⊆ t then a else 0) := by
    by_cases h : A ⊆ t
    · rw [if_pos h]
      exact (sum_erase_add (edges t) w (mem_powersetCard.mpr ⟨h, hAc⟩)).symm
    · rw [if_neg h, add_zero]
      have hnot : A ∉ edges t := fun ht => h (mem_powersetCard.mp ht).1
      simp [u, hnot]
  have hμ : |μ| ≤ |a|/3 := by
    dsimp only [μ]
    rw [abs_div, abs_of_pos hN]
    apply (div_le_iff₀ hN).mpr
    calc
      _ ≤ ∑ t ∈ F, |u t| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _t ∈ F, |a|/3 := sum_le_sum fun t ht => hu t (mem_filter.mp ht).1
      _ = _ := by simp [hNcard, mul_comm]
  have hm : 2*|a|/3 ≤ |m| := by
    have habs : |a| ≤ |m| + |μ| := by
      simpa [m] using abs_sub_le (a+μ) 0 μ
    linarith only [habs, hμ]
  have hmne : m ≠ 0 :=
    abs_pos.mp (lt_of_lt_of_le (by have := abs_pos.mpr ha; positivity) hm)
  have hsumF : (∑ t ∈ F, ∑ e ∈ edges t, w e) = N*m := by
    calc
      _ = ∑ t ∈ F, (u t + a) := by
        apply sum_congr rfl
        intro t ht
        rw [hscore, if_pos (mem_filter.mp ht).2]
      _ = _ := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul, hNcard]
        dsimp only [m, μ]
        field_simp; ring
  refine ⟨m⁻¹, inv_ne_zero hmne, ?_, ?_⟩
  · change (∑ t ∈ F, (m⁻¹ * (∑ e ∈ edges t, w e) - (if A ⊆ t then 1 else 0))) = 0
    rw [sum_sub_distrib, ← mul_sum, hsumF]
    have hone : (∑ t ∈ F, (if A ⊆ t then (1:ℝ) else 0)) = N := by
      calc
        _ = ∑ _t ∈ F, (1:ℝ) := sum_congr rfl fun t ht => if_pos (mem_filter.mp ht).2
        _ = _ := by simp [hNcard]
    rw [hone]
    field_simp; ring
  · intro t ht
    let s := ∑ e ∈ edges t, w e
    change |m⁻¹ * s - (if A ⊆ t then 1 else 0)| ≤ 1
    have hdiff : |s - (if A ⊆ t then m else 0)| ≤ |m| := by
      change |(∑ e ∈ edges t, w e) - (if A ⊆ t then m else 0)| ≤ |m|
      rw [hscore]
      split_ifs with h
      · rw [show u t + a - m = u t + -μ by dsimp [m]; ring]
        apply (abs_add_le _ _).trans
        rw [abs_neg]
        linarith only [hu t ht, hμ, hm]
      · simp only [add_zero, sub_zero]
        linarith only [hu t ht, hm, abs_nonneg a]
    have hdiv : m⁻¹ * s - (if A ⊆ t then 1 else 0) =
        (s - (if A ⊆ t then m else 0)) / m := by
      by_cases h : A ⊆ t
      · rw [if_pos h, if_pos h, sub_div, div_self hmne, div_eq_mul_inv, mul_comm s]
      · simp [h, div_eq_mul_inv, mul_comm]
    rw [hdiv, abs_div]
    exact (div_le_one (abs_pos.mpr hmne)).mpr hdiff

private theorem concentrate : H2 := by
  classical
  intro v k hk hv hrange w hM4 hcomp
  let B := blocks v k
  let E := blocks v 2
  let N : ℝ := (v-2).choose (k-2)
  let c : ℝ := (v-3).choose (k-3)
  let c₄ : ℝ := if 4 ≤ k then ((v-4).choose (k-4) : ℝ) else 0
  let q : ℝ := k.choose 2
  let d : ℝ := 64*(q+1)
  let η := d⁻¹
  let S := ∑ e ∈ E, w e^2
  let T := ∑ e ∈ E, w e^4
  have hI (t : Finset (Fin v)) (_ : t ∈ B) : edges t ⊆ E :=
    powersetCard_mono (subset_univ t)
  have hc (e : Finset (Fin v)) (he : e ∈ E) : e.card = 2 := (mem_powersetCard.mp he).2
  have hN : 0 < N := by
    dsimp [N]
    exact_mod_cast Nat.choose_pos (show k-2 ≤ v-2 by omega)
  have hq : 1 ≤ q := by
    dsimp [q]
    exact_mod_cast Nat.choose_pos (show 2 ≤ k by omega)
  have hd : 0 < d := by dsimp [d]; positivity
  have hη : 0 < η := inv_pos.mpr hd
  have hηd : η*d = 1 := inv_mul_cancel₀ hd.ne'
  have hηtiny : η ≤ 1/64 := by
    have h := mul_nonneg hη.le (show 0 ≤ q by linarith)
    change η * (64*(q+1)) = 1 at hηd
    linarith only [hηd, h]
  have hηq : q*(4*η) ≤ 1/16 := by
    change η * (64*(q+1)) = 1 at hηd
    nlinarith only [hηd, hη.le]
  have h₄ : c₄ ≤ c := by
    dsimp only [c₄, c]
    split_ifs with h
    · exact_mod_cast (show (v-4).choose (k-4) ≤ (v-3).choose (k-3) by
        rw [show v-3 = (v-4)+1 by omega, show k-3 = (k-4)+1 by omega,
          Nat.choose_succ_succ']
        exact Nat.le_add_right _ _)
    · positivity
  have hsmall : q^2*c ≤ η^2*N := by
    have hV : 0 < ((v-2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < v-2 by omega)
    have hcount : ((v-2 : ℕ) : ℝ)*c = N*((k-2 : ℕ) : ℝ) := by
      have hn := Nat.add_one_mul_choose_eq (v-3) (k-3)
      rw [show v-3+1 = v-2 by omega, show k-3+1 = k-2 by omega] at hn
      dsimp only [c, N]
      exact_mod_cast hn
    have hlarge : d^2 * (q^2*c) ≤ N := by
      have hr : d^2*((k-2 : ℕ) : ℝ)*q^2 ≤ ((v-2 : ℕ) : ℝ) := by
        have hreal : (4096 : ℝ) * ((k-2 : ℕ) : ℝ) * q^2 * (q+1)^2 ≤ ((v-2 : ℕ) : ℝ) := by
          dsimp only [q]
          exact_mod_cast hrange
        dsimp only [d]
        nlinarith only [hreal]
      apply (mul_le_mul_iff_left₀ hV).mp
      calc
        _ = d^2*q^2*(((v-2 : ℕ) : ℝ)*c) := by ring
        _ = (d^2*((k-2 : ℕ) : ℝ)*q^2) * N := by rw [hcount]; ring
        _ ≤ ((v-2 : ℕ) : ℝ) * N := mul_le_mul_of_nonneg_right hr hN.le
        _ = _ := mul_comm _ _
    calc
      _ = η^2 * (d^2 * (q^2*c)) := by rw [← mul_assoc, ← mul_pow, hηd, one_pow, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left hlarge (sq_nonneg η)
  have hS : 0 < S := by
    by_contra! hnonpos
    have hzero (e : Finset (Fin v)) (he : e ∈ E) : w e = 0 := by
      have h := single_le_sum (f := fun f => w f ^ 2) (fun f _ => sq_nonneg (w f)) he
      change w e^2 ≤ S at h
      have hsquare := le_antisymm (h.trans hnonpos) (sq_nonneg (w e))
      exact mul_self_eq_zero.mp (by simpa [pow_two] using hsquare)
    have hz : moment k 4 w = 0 := by
      unfold moment
      apply sum_eq_zero
      intro t ht
      change (∑ e ∈ edges t, w e)^4 = 0
      rw [sum_eq_zero (fun e he => hzero e (hI t ht he))]
      norm_num
    linarith only [hM4, hz]
  have hsecond : (1-η/2)*(N*S) ≤ moment k 2 w := by
    have hc' : c ≤ η^2*N := calc
      _ ≤ q^2*c := by
        simpa using mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hq 2)
          (show 0 ≤ c by positivity)
      _ ≤ _ := hsmall
    have hη₄ : η ≤ 1/4 := by linarith only [hηtiny]
    have hdiff : 2*c ≤ (η/2)*N := by
      nlinarith only [hc', mul_nonneg (sub_nonneg.mpr hη₄) (mul_nonneg hη.le hN.le)]
    calc
      _ ≤ (N - 2*c)*S := by
        have := mul_le_mul_of_nonneg_right hdiff hS.le
        nlinarith only [this]
      _ ≤ _ := second_bound hk w h₄
  have hfourth_lower : (1-η)*(N*S^2) ≤ moment k 4 w := by
    apply (mul_le_mul_iff_right₀ hN).mp
    calc
      _ ≤ ((1-η/2)*(N*S))^2 := by nlinarith only [sq_nonneg (η*N*S)]
      _ ≤ (moment k 2 w)^2 :=
        pow_le_pow_left₀ (mul_nonneg (by linarith only [hηtiny]) (mul_nonneg hN.le hS.le)) hsecond 2
      _ ≤ _ := hcomp
  have hfourth_upper : moment k 4 w ≤ N*T + 3*η*(N*S^2) := by
    apply fourth_bound B E edges w q N c η hI
    · intro t ht
      simp [edges, (mem_powersetCard.mp ht).2, q]
    · intro e he
      rw [overlap_union (hc e he) (hc e he), union_idempotent]
      rw [show ((blocks v k).filter (e ⊆ ·)).card = (v-2).choose (k-2) from
        cardinal_star e (hc e he) (by omega)]
    · intro e he f hf hne
      exact overlap_bound hk (hc e he) (hc f hf) hne h₄
    · exact hq
    · exact hN.le
    · positivity
    · exact hη
    · linarith only [hηtiny]
    · exact hsmall
  have hT : (1-4*η)*S^2 ≤ T := by
    apply (mul_le_mul_iff_right₀ hN).mp
    nlinarith only [hfourth_lower, hfourth_upper]
  have hE : E.Nonempty := by
    by_contra hn
    simp [S, not_nonempty_iff_eq_empty.mp hn] at hS
  obtain ⟨A, hA, hmax⟩ := exists_max_image E (fun e => w e^2) hE
  have hbound : T ≤ w A^2*S := by
    dsimp only [T, S]
    rw [mul_sum]
    apply sum_le_sum
    intro e he
    rw [show w e^4 = w e^2 * w e^2 by ring]
    exact mul_le_mul_of_nonneg_right (hmax e he) (sq_nonneg (w e))
  have hmaxS : (1-4*η)*S ≤ w A^2 := by
    apply (mul_le_mul_iff_left₀ hS).mp
    simpa only [pow_two, mul_assoc] using hT.trans hbound
  have h15 : (15/16)*S ≤ w A^2 := by
    nlinarith only [hmaxS, mul_nonneg (sub_nonneg.mpr hηtiny) hS.le]
  have ha : w A ≠ 0 := by
    intro h
    rw [h] at h15
    norm_num at h15
    linarith only [hS, h15]
  have hres : q*(S-w A^2) ≤ w A^2/9 := calc
    _ ≤ q*(4*η*S) := mul_le_mul_of_nonneg_left (by linarith only [hmaxS]) (by positivity)
    _ ≤ S/16 := by
      have := mul_le_mul_of_nonneg_right hηq hS.le
      nlinarith only [this]
    _ ≤ _ := by linarith only [h15, hS]
  obtain ⟨r, hr, hcenter, huniform⟩ := center_on_edge hk hv w A hA ha hres
  exact ⟨A, r, hc A hA, hr, hcenter, huniform⟩

end McKayConcentration

theorem OMA.solution : OMA.R_mo_506044_R2.H2 :=
  McKayConcentration.concentrate
