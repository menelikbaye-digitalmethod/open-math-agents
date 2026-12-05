import OMAStatements.S_mo_506044
import Mathlib

/-!
Split McKay's global optimization problem into the remaining range and two
estimates for sparse subsets. The single-edge score is the indicator of the
sets containing that edge. In the sparse range an upper bound on the fourth
moment concentrates any contender near such an indicator (H2). A quadratic
estimate controls perturbations on its support (H3). Expanding the quartic
then proves global optimality. See the problem notes for the counting proofs.
-/
namespace OMA.R_mo_506044_R2

open OMA.S_mo_506044

def H1 : Prop := ∀ v k : ℕ, 2 ≤ k → k ≤ v →
    (k < 3 ∨ v - 2 < 4096 * (k - 2) * (k.choose 2)^2 * (k.choose 2 + 1)^2) →
    ∃ (A : Finset (Fin v)) (α β : ℝ), 0 < moment k 2 (twoClass A α β) ∧
      IsLeast (admissible v k) (moment k 4 (twoClass A α β) / moment k 2 (twoClass A α β)^2)

def H2 : Prop := ∀ v k : ℕ, 3 ≤ k → k ≤ v →
    4096 * (k - 2) * (k.choose 2)^2 * (k.choose 2 + 1)^2 ≤ v - 2 →
    ∀ w : Finset (Fin v) → ℝ, 0 < moment k 4 w →
    moment k 2 w ^ 2 ≤ ((v-2).choose (k-2) : ℝ) * moment k 4 w →
    ∃ (A : Finset (Fin v)) (r : ℝ), A.card = 2 ∧ r ≠ 0 ∧
      let blocks := (Finset.univ : Finset (Fin v)).powersetCard k
      let h := fun t : Finset (Fin v) => r * (∑ e ∈ t.powersetCard 2, w e) - (if A ⊆ t then 1 else 0)
      (∑ t ∈ blocks.filter (A ⊆ ·), h t) = 0 ∧ ∀ t ∈ blocks, |h t| ≤ 1

def H3 : Prop := ∀ v k : ℕ, 3 ≤ k → k ≤ v →
    4096 * (k - 2) * (k.choose 2)^2 * (k.choose 2 + 1)^2 ≤ v - 2 →
    ∀ (A : Finset (Fin v)), A.card = 2 → ∀ (w : Finset (Fin v) → ℝ) (r : ℝ),
      let blocks := (Finset.univ : Finset (Fin v)).powersetCard k
      let h := fun t : Finset (Fin v) => r * (∑ e ∈ t.powersetCard 2, w e) - (if A ⊆ t then 1 else 0)
      (∑ t ∈ blocks.filter (A ⊆ ·), h t) = 0 →
      16 * (∑ t ∈ blocks.filter (A ⊆ ·), h t ^ 2) ≤ ∑ t ∈ blocks, h t ^ 2

lemma cardinal_star {v k : ℕ} (A : Finset (Fin v)) (hc : A.card = 2) (hk : 2 ≤ k) :
    (((Finset.univ : Finset (Fin v)).powersetCard k).filter (A ⊆ ·)).card = (v-2).choose (k-2) := by
  rw [Finset.card_filter_powersetCard_subset _ _ _ (Finset.subset_univ _) (hc ▸ hk), hc]
  simp

lemma single_moment {v k : ℕ} (A : Finset (Fin v)) (hc : A.card = 2) (hk : 2 ≤ k)
    (j : ℕ) (hj : j ≠ 0) : moment k j (twoClass A 0 0) = ((v-2).choose (k-2) : ℝ) := by
  classical
  have hscore (t : Finset (Fin v)) : (∑ e ∈ t.powersetCard 2, twoClass A 0 0 e) =
      if A ⊆ t then 1 else 0 := by
    calc
      _ = ∑ e ∈ t.powersetCard 2, (if A = e then (1:ℝ) else 0) := by
        apply Finset.sum_congr rfl; intro e he
        have hec := (Finset.mem_powersetCard.mp he).2
        by_cases h : e ⊆ A
        · have eq := Finset.eq_of_subset_of_card_le h (by omega); simp [twoClass, eq]
        · have ne : A ≠ e := fun eq => h (eq ▸ Finset.Subset.rfl)
          simp [twoClass, h, ne]
      _ = _ := by simp [hc]
  simp only [moment, hscore, ite_pow, one_pow, zero_pow hj]
  rw [← cardinal_star A hc hk]; simp

lemma fourth_from_energy {ι : Type*} [DecidableEq ι] (B : Finset ι) (P : ι → Prop) [DecidablePred P]
    (h : ι → ℝ) (hc : ∑ t ∈ B.filter P, h t = 0) (small : ∀ t ∈ B, |h t| ≤ 1)
    (energy : 16 * (∑ t ∈ B.filter P, h t^2) ≤ ∑ t ∈ B, h t^2) :
    ((B.filter P).card : ℝ) * (∑ t ∈ B, ((if P t then 1 else 0) + h t)^4) ≤
      (∑ t ∈ B, ((if P t then 1 else 0) + h t)^2)^2 := by
  let N : ℝ := (B.filter P).card
  let E := ∑ t ∈ B, h t^2
  have sp (f : ι → ℝ) : (∑ t ∈ B, (if P t then 1 else 0) * f t) = ∑ t ∈ B.filter P, f t := by
    simp [Finset.sum_filter, ite_mul]
  have e2 (t : ι) : ((if P t then 1 else 0) + h t)^2 =
      (if P t then 1 else 0) * 1 + 2 * ((if P t then 1 else 0) * h t) + (h t)^2 := by split <;> ring
  have e4 (t : ι) : ((if P t then 1 else 0) + h t)^4 =
      (if P t then 1 else 0) * 1 + 4 * ((if P t then 1 else 0) * h t) +
      6 * ((if P t then 1 else 0) * (h t)^2) + 4 * ((if P t then 1 else 0) * (h t)^3) + (h t)^4 := by split <;> ring
  have hs2 : (∑ t ∈ B, ((if P t then 1 else 0) + h t)^2) = N + E := by
    simp only [e2, Finset.sum_add_distrib, ← Finset.mul_sum, sp, hc, mul_zero, add_zero]; simp [N,E]
  have hcube : (∑ t ∈ B.filter P, h t^3) ≤ ∑ t ∈ B.filter P, h t^2 := by
    apply Finset.sum_le_sum; intro t ht
    have ht' := (abs_le.mp (small t (Finset.mem_filter.mp ht).1)).2
    nlinarith [mul_nonneg (sq_nonneg (h t)) (sub_nonneg.mpr ht')]
  have hfour : (∑ t ∈ B, h t^4) ≤ E := by
    apply Finset.sum_le_sum; intro t ht
    obtain ⟨hl,hr⟩ := abs_le.mp (small t ht)
    have hx : 0 ≤ 1 - (h t)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hl)]
    nlinarith [mul_nonneg (sq_nonneg (h t)) hx]
  have hE : 0 ≤ E := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hh : (∑ t ∈ B, ((if P t then 1 else 0) + h t)^4) ≤ N + 2*E := by
    simp only [e4, Finset.sum_add_distrib, ← Finset.mul_sum, sp, hc, mul_zero, add_zero, mul_one, Finset.sum_boole]
    change _ ≤ ((B.filter P).card : ℝ) + 2*E
    change 16 * _ ≤ E at energy
    linarith
  have hN : 0 ≤ N := by positivity
  rw [hs2]; change N * _ ≤ _
  nlinarith [mul_nonneg hN (sub_nonneg.mpr hh), sq_nonneg E]

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_506044.main := by
  intro dense concentrate contract v k hk hv
  by_cases d : k < 3 ∨ v - 2 < 4096 * (k - 2) * (k.choose 2)^2 * (k.choose 2 + 1)^2
  · exact dense v k hk hv d
  have hk3 : 3 ≤ k := by omega
  have hrange : 4096 * (k - 2) * (k.choose 2)^2 * (k.choose 2 + 1)^2 ≤ v - 2 := by omega
  let B := (Finset.univ : Finset (Fin v)).powersetCard k
  let s : ℝ := (v-2).choose (k-2)
  have hs : 0 < s := by dsimp [s]; exact_mod_cast Nat.choose_pos (show k-2 ≤ v-2 by omega)
  obtain ⟨A, _, hA⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin v))) (n := 2) (by simpa using hk.trans hv)
  refine ⟨A, 0, 0, ?_⟩
  rw [single_moment A hA hk 2 (by decide), single_moment A hA hk 4 (by decide)]
  refine ⟨hs, ?_, ?_⟩
  · intro w
    change moment k 4 w ≤ s / s^2 * moment k 2 w ^ 2
    rw [show s / s^2 = 1/s by field_simp]
    by_contra! bad
    have hh : moment k 2 w ^ 2 < s * moment k 4 w := by
      have := mul_lt_mul_of_pos_left bad hs
      field_simp [ne_of_gt hs] at this
      linarith
    have hp : 0 < moment k 4 w := by
      by_contra! hn
      exact (not_lt_of_ge (le_trans (mul_nonpos_of_nonneg_of_nonpos hs.le hn) (sq_nonneg _))) hh
    obtain ⟨A', r, hA', hr, center, small⟩ := concentrate v k hk3 hv hrange w hp hh.le
    let h := fun t : Finset (Fin v) => r * (∑ e ∈ t.powersetCard 2, w e) - (if A' ⊆ t then 1 else 0)
    have hc := contract v k hk3 hv hrange A' hA' w r center
    have hz := fourth_from_energy B (A' ⊆ ·) h center small hc
    have hscore (t : Finset (Fin v)) : (if A' ⊆ t then 1 else 0) + h t = r * (∑ e ∈ t.powersetCard 2, w e) := by dsimp [h]; ring
    simp only [hscore, mul_pow, ← Finset.mul_sum] at hz
    change ((B.filter (A' ⊆ ·)).card : ℝ) * (r^4 * moment k 4 w) ≤ (r^2)^2 * (moment k 2 w)^2 at hz
    rw [show (B.filter (A' ⊆ ·)).card = (v-2).choose (k-2) from cardinal_star A' hA' hk] at hz
    change s * _ ≤ _ at hz
    have := mul_lt_mul_of_pos_left hh (show 0 < r^4 by positivity)
    nlinarith only [this, hz]
  · intro c hmem
    have hh := hmem (twoClass A 0 0)
    rw [single_moment A hA hk 2 (by decide), single_moment A hA hk 4 (by decide)] at hh
    exact (div_le_iff₀ (sq_pos_of_pos hs)).2 hh

end OMA.R_mo_506044_R2
