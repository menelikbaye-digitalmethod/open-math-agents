import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R2_H1_R1
import Mathlib
/-!
# A `k`-AP-free subset of `[1, N]` misses a point of every block of `k` consecutive integers (step `H1`)
The general bound `k |S| ≤ (k - 1) (N + k - 1)` (used here with `k = 4`) by induction on `N`: for `N < k` use `|S| ≤ N ≤ (k - 1)^2`; for `N ≥ k` the top
block `[N - k + 1, N]` is a `k`-term progression of difference `1`, so `S` has at most `k - 1` points there, and
the rest lies in `[1, N - k]`.
The forward half of `no_ap` follows `apFree_iff` in the merged proof of
`Erdos142.erdos_142.variants.lower.R1.H2.R2.H1.R1.H2.R3.H1` (credit: @DPS0340).
-/
namespace E142BlockK
lemma no_ap {A : Set ℕ} {k : ℕ} (hk : 1 < k) (hA : A.IsAPOfLengthFree k) :
    ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
  rintro ⟨a, d, hd, hterms⟩
  let f (i : ℕ) := a + i * d
  let T := (Finset.range k).image f
  have hf : Function.Injective f := fun i j hij =>
    Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
  have hT : ((T : Finset ℕ) : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} := by
    ext x; simp [T, f]
  have hcard : T.card = k := by simp [T, Finset.card_image_of_injective _ hf]
  have hsub : (T : Set ℕ) ⊆ A := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact hterms i (Finset.mem_range.mp hi)
  exact hk'.not_ge (hA _ hsub ⟨a, d, by simp [hcard], hT⟩)
theorem h1_aux (m : ℕ) (hm : 1 ≤ m) : ∀ (N : ℕ) (S : Finset ℕ), S ⊆ Finset.Icc 1 N →
    (S : Set ℕ).IsAPOfLengthFree (m + 1) → (m + 1) * S.card ≤ m * (N + m) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro S hS hfree
    by_cases hNm : N ≤ m
    · have hc : S.card ≤ N := by
        have h := Finset.card_le_card hS
        simpa using h
      nlinarith
    · have hN : m + 1 ≤ N := by omega
      have hk1 : 1 < m + 1 := by omega
      have hno : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < m + 1, a + i * d ∈ (S : Set ℕ) := no_ap hk1 hfree
      have hsplit := Finset.card_filter_add_card_filter_not (s := S) (fun x => x ≤ N - (m + 1))
      have h1 : (m + 1) * (S.filter (fun x => x ≤ N - (m + 1))).card ≤ m * (N - (m + 1) + m) := by
        apply ih (N - (m + 1)) (by omega)
        · intro x hx
          rw [Finset.mem_filter] at hx
          have hx1 := Finset.mem_Icc.mp (hS hx.1)
          exact Finset.mem_Icc.mpr ⟨hx1.1, hx.2⟩
        · intro t ht
          refine hfree t (ht.trans ?_)
          intro x hx
          exact Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).1
      have h2 : (S.filter (fun x => ¬ x ≤ N - (m + 1))).card ≤ m := by
        by_contra hlt
        have hlt' : m + 1 ≤ (S.filter (fun x => ¬ x ≤ N - (m + 1))).card := by omega
        have hsub : S.filter (fun x => ¬ x ≤ N - (m + 1)) ⊆ Finset.Icc (N - (m + 1) + 1) N := by
          intro x hx
          rw [Finset.mem_filter] at hx
          have hx1 := Finset.mem_Icc.mp (hS hx.1)
          exact Finset.mem_Icc.mpr ⟨by omega, hx1.2⟩
        have hcard : (Finset.Icc (N - (m + 1) + 1) N).card = m + 1 := by
          rw [Nat.card_Icc]
          omega
        have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
        apply hno
        refine ⟨N - (m + 1) + 1, 1, one_pos, fun i hi => ?_⟩
        have hmem : N - (m + 1) + 1 + i * 1 ∈ S.filter (fun x => ¬ x ≤ N - (m + 1)) := by
          rw [heq, Finset.mem_Icc]
          omega
        exact Finset.mem_coe.mpr (Finset.mem_filter.mp hmem).1
      have e : N - (m + 1) + m = N - 1 := by omega
      rw [e] at h1
      obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
      simp only [Nat.add_sub_cancel] at h1
      nlinarith
end E142BlockK
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R2_H1_R1.H1 := by
  intro N S hS hfree
  have h := E142BlockK.h1_aux 3 (by norm_num) N S hS hfree
  omega