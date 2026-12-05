import OMAReductions.R_oeis_a085807_R1
import Mathlib.Order.Interval.Finset.Fin

namespace OMA.R_oeis_a085807_R1_H2_R1

open Finset OMA.S_oeis_a085807
open scoped BigOperators

private theorem card_active {n e : ℕ} (he : e < n) (hn : n ≤ 2 * e) :
    ((univ : Finset (Fin n)).filter (fun i => i.val + e < n ∨ e ≤ i.val)).card =
      2 * (n - e) := by
  let a : Fin n := ⟨n - e, by omega⟩
  let b : Fin n := ⟨e, he⟩
  have hab : Disjoint (Iio a) (Ici b) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    simp only [Finset.mem_Iio, Finset.mem_Ici, Fin.lt_def, Fin.le_def, a, b] at hi hj
    omega
  have hrows : (univ : Finset (Fin n)).filter (fun i => i.val + e < n ∨ e ≤ i.val) =
      Iio a ∪ Ici b := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_Iio, Finset.mem_Ici, Fin.lt_def, Fin.le_def, a, b]
    omega
  rw [hrows, Finset.card_union_of_disjoint hab, Fin.card_Iio, Fin.card_Ici]
  change (n - e) + (n - e) = 2 * (n - e)
  omega

private theorem expand_band {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (e : ℕ) (z : ℤ) :
    let B := (univ : Finset (Fin n)).filter (fun i => i.val + e < n ∨ e ≤ i.val)
    let M (S : Finset (Fin n)) := ∑ σ : Equiv.Perm (Fin n),
      if ∀ i ∈ S, Int.natAbs ((i.val : ℤ) - (σ i).val) = e then
        ∏ i ∈ Sᶜ, A i (σ i) else 0
    matrixPerm (fun i j => A i j + z * (if Int.natAbs ((i.val : ℤ) - j.val) = e then 1 else 0)) =
      ∑ k ∈ range (n + 1), z ^ k * ∑ S ∈ B.powersetCard k, M S := by
  classical
  let B := (univ : Finset (Fin n)).filter (fun i => i.val + e < n ∨ e ≤ i.val)
  let D (i j : Fin n) : ℤ := if Int.natAbs ((i.val : ℤ) - j.val) = e then 1 else 0
  let M (S : Finset (Fin n)) := ∑ σ : Equiv.Perm (Fin n),
    if ∀ i ∈ S, Int.natAbs ((i.val : ℤ) - (σ i).val) = e then
      ∏ i ∈ Sᶜ, A i (σ i) else 0
  change matrixPerm (fun i j => A i j + z * D i j) =
    ∑ k ∈ range (n + 1), z ^ k * ∑ S ∈ B.powersetCard k, M S
  have hterm (S : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) :
      (∏ i ∈ S, D i (σ i)) * ∏ i ∈ Sᶜ, A i (σ i) =
      if ∀ i ∈ S, Int.natAbs ((i.val : ℤ) - (σ i).val) = e then
        ∏ i ∈ Sᶜ, A i (σ i) else 0 := by
    by_cases h : ∀ i ∈ S, Int.natAbs ((i.val : ℤ) - (σ i).val) = e
    · rw [if_pos h, Finset.prod_eq_one (fun i hi => if_pos (h i hi)), one_mul]
    · rw [if_neg h]
      push Not at h
      obtain ⟨i, hi, hd⟩ := h
      rw [Finset.prod_eq_zero hi (show D i (σ i) = 0 from if_neg hd), zero_mul]
  calc
    _ = ∑ k ∈ range (n + 1), z ^ k * ∑ σ : Equiv.Perm (Fin n),
          ∑ S ∈ (univ : Finset (Fin n)).powersetCard k,
            (∏ i ∈ S, D i (σ i)) * ∏ i ∈ Sᶜ, A i (σ i) := by
      unfold matrixPerm
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [funext fun i : Fin n => add_comm (A i (σ i)) (z * D i (σ i)),
        Finset.prod_add, Finset.sum_powerset]
      simp only [Finset.card_univ, Fintype.card_fin, ← Finset.compl_eq_univ_sdiff]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun S hS => ?_
      rw [Finset.prod_mul_distrib, Finset.prod_const, (Finset.mem_powersetCard.mp hS).2, mul_assoc]
    _ = _ := by
      refine Finset.sum_congr rfl fun k _ => congrArg (z ^ k * ·) ?_
      rw [Finset.sum_comm]
      simp only [hterm]
      change ∑ S ∈ (univ : Finset (Fin n)).powersetCard k, M S = ∑ S ∈ B.powersetCard k, M S
      symm
      apply Finset.sum_subset
      · intro S hs
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_powersetCard.mp hs).2⟩
      · intro S hS hnot
        apply Finset.sum_eq_zero
        intro σ _
        apply if_neg
        intro hall
        apply hnot
        refine Finset.mem_powersetCard.mpr ⟨?_, (Finset.mem_powersetCard.mp hS).2⟩
        intro i hi
        apply Finset.mem_filter.mpr
        refine ⟨mem_univ _, ?_⟩
        have hd := hall i hi
        have hu := (σ i).isLt
        omega

/-- Compare the degree-one minor sums on consecutive band positions, using both directions. -/
def H1 : Prop :=
  ∀ (n r d : ℕ) (f : ℕ → ℕ), 6 < n → 1 ≤ d → d < r → r < n → n ≤ 2 * d →
    f 0 = 0 → Set.BijOn f (Set.Ico 1 n) (Set.Ico 1 n) →
    (∀ i, r < i → i < n → f i = i) → f d = r → f (d + 1) < r →
    let A := toeplitzMatrix n (fun x => if x = d then f (d + 1) else f x)
    let M (e : ℕ) (i : Fin n) := ∑ σ : Equiv.Perm (Fin n),
      if Int.natAbs ((i.val : ℤ) - (σ i).val) = e then ∏ j ∈ univ.erase i, A j (σ j) else 0
    let I (e l h : ℕ) := (univ : Finset (Fin n)).filter
      (fun i => (l ≤ i.val ∧ i.val ≤ h) ∨ (e + l ≤ i.val ∧ i.val ≤ e + h))
    ∀ l h, l ≤ h → h < n - (d + 1) →
      (∑ i ∈ I (d + 1) l h, M (d + 1) i) ≤ ∑ i ∈ I d l (h + 1), M d i

/-- Transport the higher-degree minors between nearby sets of marked band entries. -/
def H2 : Prop :=
  ∀ (n r d : ℕ) (f : ℕ → ℕ), 6 < n → 1 ≤ d → d < r → r < n → n ≤ 2 * d →
    f 0 = 0 → Set.BijOn f (Set.Ico 1 n) (Set.Ico 1 n) →
    (∀ i, r < i → i < n → f i = i) → f d = r → f (d + 1) < r →
    let A := toeplitzMatrix n (fun x => if x = d then f (d + 1) else f x)
    let B (e : ℕ) := (univ : Finset (Fin n)).filter (fun i => i.val + e < n ∨ e ≤ i.val)
    let c (e : ℕ) (i : Fin n) := if i.val + e < n then i.val + e else i.val - e
    let M (e : ℕ) (S : Finset (Fin n)) := ∑ σ : Equiv.Perm (Fin n),
      if ∀ i ∈ S, Int.natAbs ((i.val : ℤ) - (σ i).val) = e then
        ∏ i ∈ Sᶜ, A i (σ i) else 0
    ∀ k, 2 ≤ k → k ≤ 2 * (n - (d + 1)) →
      let X := (B (d + 1)).powersetCard k
      let Y := (B d).powersetCard k
      ∃ w : Finset (Fin n) → Finset (Fin n) → ℤ,
        (∀ S ∈ X, ∀ T ∈ Y, 0 ≤ w S T ∧ (w S T ≠ 0 →
          ∃ p : S ≃ T, ∀ i : S,
            Int.natAbs ((i.val.val : ℤ) - (p i).val.val) ≤ 1 ∧
            Int.natAbs ((c (d + 1) i.val : ℤ) - c d (p i).val) ≤ 1)) ∧
        (∀ S ∈ X, M (d + 1) S ≤ ∑ T ∈ Y, w S T) ∧
        (∀ T ∈ Y, (∑ S ∈ X, w S T) ≤ M d T)

theorem main : H1 → H2 → OMA.R_oeis_a085807_R1.H2 := by
  classical
  intro h1 h2 n r d f hn hd hdr hr hmatch hzero hbij hfixed hfd hnext
  let g (x : ℕ) := if x = d then f (d + 1) else f x
  let A := toeplitzMatrix n g
  let B (e : ℕ) := (univ : Finset (Fin n)).filter (fun i => i.val + e < n ∨ e ≤ i.val)
  let M (e : ℕ) (S : Finset (Fin n)) := ∑ σ : Equiv.Perm (Fin n),
    if ∀ i ∈ S, Int.natAbs ((i.val : ℤ) - (σ i).val) = e then
      ∏ i ∈ Sᶜ, A i (σ i) else 0
  let C (e k : ℕ) := ∑ S ∈ (B e).powersetCard k, M e S
  let z : ℤ := (f d : ℤ) - f (d + 1)
  have hz : 0 ≤ z := by
    apply sub_nonneg.mpr
    exact_mod_cast (show f (d + 1) ≤ f d by omega)
  let D (e : ℕ) (i j : Fin n) : ℤ := if Int.natAbs ((i.val : ℤ) - j.val) = e then 1 else 0
  have hnear : toeplitzMatrix n f = fun i j => A i j + z * D d i j := by
    funext i j
    let t := Int.natAbs ((i.val : ℤ) - j.val)
    change (f t : ℤ) = (g t : ℤ) + z * (if t = d then 1 else 0)
    by_cases ht : t = d <;> simp [g, z, ht]
  have hfar : toeplitzMatrix n (f ∘ Equiv.swap d (d + 1)) =
      fun i j => A i j + z * D (d + 1) i j := by
    funext i j
    let t := Int.natAbs ((i.val : ℤ) - j.val)
    change (f (Equiv.swap d (d + 1) t) : ℤ) = (g t : ℤ) + z * (if t = d + 1 then 1 else 0)
    by_cases ht : t = d
    · simp [g, z, ht]
    by_cases ht' : t = d + 1
    · simp [g, z, ht']
    · simp [g, z, ht, ht', Equiv.swap_apply_of_ne_of_ne ht ht']
  have hC0 (e : ℕ) : C e 0 = matrixPerm A := by
    simp [C, M, matrixPerm]
  have hC1 : C (d + 1) 1 ≤ C d 1 := by
    let h := n - (d + 1) - 1
    have hi := h1 n r d f hn hd hdr hr hmatch hzero hbij hfixed hfd hnext 0 h (Nat.zero_le _)
      (by dsimp [h]; omega)
    let I (e l h : ℕ) := (univ : Finset (Fin n)).filter
      (fun i => (l ≤ i.val ∧ i.val ≤ h) ∨ (e + l ≤ i.val ∧ i.val ≤ e + h))
    have hI₁ : I (d + 1) 0 h = B (d + 1) := by
      ext i
      simp only [I, B, mem_filter, mem_univ, true_and]
      have := i.isLt
      dsimp [h]
      omega
    have hI₂ : I d 0 (h + 1) = B d := by
      ext i
      simp only [I, B, mem_filter, mem_univ, true_and]
      have := i.isLt
      dsimp [h]
      omega
    have hf (e : ℕ) : C e 1 = ∑ i ∈ B e, M e {i} := by
      unfold C
      rw [Finset.powersetCard_one, Finset.sum_map]
      rfl
    rw [hf, hf]
    have hM (e : ℕ) (i : Fin n) : M e {i} = ∑ σ : Equiv.Perm (Fin n),
        if Int.natAbs ((i.val : ℤ) - (σ i).val) = e then ∏ j ∈ univ.erase i, A j (σ j) else 0 := by
      simp [M, Finset.compl_singleton]
    simp_rw [hM]
    rw [← hI₁, ← hI₂]
    exact hi
  have hC (k : ℕ) : C (d + 1) k ≤ C d k := by
    by_cases hk0 : k = 0
    · simp [hk0, hC0]
    by_cases hk1 : k = 1
    · simpa [hk1] using hC1
    by_cases hk : k ≤ 2 * (n - (d + 1))
    · obtain ⟨w, _, hx, hy⟩ := h2 n r d f hn hd hdr hr hmatch hzero hbij hfixed hfd hnext
        k (by omega) hk
      exact (Finset.sum_le_sum hx).trans (Finset.sum_comm.trans_le (Finset.sum_le_sum hy))
    · have hc : (B (d + 1)).card = 2 * (n - (d + 1)) :=
        card_active (by omega) (by omega)
      have he : (B (d + 1)).powersetCard k = ∅ :=
        Finset.powersetCard_eq_empty.mpr (by omega)
      change (∑ S ∈ (B (d + 1)).powersetCard k, M (d + 1) S) ≤
        ∑ S ∈ (B d).powersetCard k, M d S
      rw [he, Finset.sum_empty]
      refine Finset.sum_nonneg fun S _ => Finset.sum_nonneg fun σ _ => ?_
      split
      · exact Finset.prod_nonneg fun i _ => Int.natCast_nonneg _
      · exact le_refl _
  rw [hnear, hfar]
  have hep (e : ℕ) : matrixPerm (fun i j => A i j + z * D e i j) =
      ∑ k ∈ range (n + 1), z ^ k * C e k := expand_band A e z
  rw [hep, hep]
  exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hC k) (pow_nonneg hz k)

end OMA.R_oeis_a085807_R1_H2_R1
