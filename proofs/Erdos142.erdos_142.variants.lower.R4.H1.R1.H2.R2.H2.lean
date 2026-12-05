import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R1_H2_R2
import Mathlib

/-!
# Extremal `k`-AP-Free Set Has Only Trivial Diagonal Progressions (`Erdos142...R4.H1.R1.H2.R2.H2`)

For any `k ≥ 3` and `N : ℕ`, let `A ⊆ Finset.Icc 1 N` be a `k`-AP-free subset attaining
`A.card = (Finset.Icc 1 N).maxAPFreeCard k`. Any pair `(a, d) ∈ A ×ˢ Finset.range (N + 1)` with
`∀ i ∈ Finset.range k, a + i * d ∈ A` must satisfy `d = 0`: if `0 < d`, the `k` distinct values
`{a + i * d | i < k}` form a subset of `A` of cardinality `k` that is an arithmetic progression of
length `k`, contradicting `(A : Set ℕ).IsAPOfLengthFree k`. Hence the filtered set is
`A.image (fun a => (a, 0))`, of cardinality `A.card`.
-/

namespace Erdos142R4ExtremalDiag

lemma empty_isAPOfLengthFree {k : ℕ} (hk : 3 ≤ k) : ((∅ : Finset ℕ) : Set ℕ).IsAPOfLengthFree k := by
  intro t ht hAP
  obtain ⟨a, d, hcard, _⟩ := hAP
  have ht_empty : t = ∅ := Set.subset_empty_iff.mp (by simpa using ht)
  rw [ht_empty] at hcard
  simp at hcard
  have hk0 : k = 0 := by exact_mod_cast hcard.symm
  omega

lemma d_eq_zero_of_ap_in_free {A : Finset ℕ} {k a d : ℕ} (hk : 3 ≤ k)
    (hfree : (A : Set ℕ).IsAPOfLengthFree k)
    (hmem : ∀ i < k, a + i * d ∈ A) : d = 0 := by
  by_contra hd_ne
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd_ne
  let T : Finset ℕ := (Finset.range k).image (fun i => a + i * d)
  have hinj : Function.Injective (fun i : ℕ => a + i * d) := by
    intro i j hij
    have hm : i * d = j * d := Nat.add_left_cancel hij
    exact Nat.eq_of_mul_eq_mul_right hd_pos hm
  have hT_card : T.card = k := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
  have hT_sub : (T : Set ℕ) ⊆ (A : Set ℕ) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    exact Finset.mem_coe.mpr (hmem i (Finset.mem_range.mp hi))
  have hT_enat : ENat.card (T : Set ℕ) = (k : ℕ∞) := by
    simp [hT_card]
  have hT_eq : (T : Set ℕ) = {a + n • d | (n : ℕ) (_ : (n : ℕ∞) < (k : ℕ∞))} := by
    ext x
    simp [T]
  have hk_le_one : (k : ℕ∞) ≤ 1 := hfree (T : Set ℕ) hT_sub ⟨a, d, hT_enat, hT_eq⟩
  have hk_le_one_nat : k ≤ 1 := by exact_mod_cast hk_le_one
  omega

end Erdos142R4ExtremalDiag

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R1_H2_R2.H2 := by
  classical
  intro k N hk
  let S := Finset.Icc 1 N
  let P : Finset (Finset ℕ) := S.powerset.filter fun t : Finset ℕ => (t : Set ℕ).IsAPOfLengthFree k
  have hempty_mem : (∅ : Finset ℕ) ∈ P := by
    rw [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨Finset.empty_subset S, Erdos142R4ExtremalDiag.empty_isAPOfLengthFree hk⟩
  obtain ⟨A, hAP, hA_sup⟩ := Finset.exists_mem_eq_sup P ⟨∅, hempty_mem⟩ Finset.card
  have hA_sub : A ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hAP).1
  have hA_free : (A : Set ℕ).IsAPOfLengthFree k := (Finset.mem_filter.mp hAP).2
  have hA_max : S.maxAPFreeCard k = A.card := hA_sup
  refine ⟨A, hA_sub, hA_max.symm, ?_⟩
  have hfilter_eq :
      (A ×ˢ Finset.range (N + 1)).filter (fun p => ∀ i ∈ Finset.range k, p.1 + i * p.2 ∈ A) =
        A.image (fun a => (a, 0)) := by
    ext ⟨a, d⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨ha, _⟩, hprog⟩
      have hd0 : d = 0 := Erdos142R4ExtremalDiag.d_eq_zero_of_ap_in_free hk hA_free hprog
      exact ⟨a, ha, rfl, hd0.symm⟩
    · rintro ⟨a', ha', rfl, h0⟩
      subst h0
      refine ⟨⟨ha', Nat.succ_pos N⟩, ?_⟩
      intro i _
      simpa using ha'
  rw [hfilter_eq]
  exact Finset.card_image_of_injective A (fun x y h => (Prod.mk.inj h).1)
