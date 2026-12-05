import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H2_R2_H1_R2
import Mathlib

/-!
# Extending a `4`-AP-free set by a far translate of a maximal one (step `H3`)

For `L ≥ exp 81` and a `4`-AP-free `X ⊆ [1, L]`, let `Y ⊆ [1, L]` be `4`-AP-free with `|Y| = r 4 L` and
`Z = X ∪ (Y + 3L) ⊆ [1, 4L]`. The two parts are disjoint, so `|Z| = |X| + r 4 L`. A four-term progression in `Z`
with difference `d > 0` cannot have terms in both parts: a step from `[1, L]` to `[3L + 1, 4L]` has `d > 2L`,
so the next term is beyond `4L` and the previous one is below `1`. So it lies in `X` or in `Y + 3L`, and both
are `4`-AP-free.

Size: `r 4 L ≥ r 3 L ≥ L exp(-4 sqrt(log L))` (Mathlib's `Behrend.roth_lower_bound`, `roth_le_r`), and with
`s = sqrt(log L) ≥ 9`: `(L exp(-4 s))^2 = L exp(s^2 - 8 s) ≥ L exp 9 > 4 L`.

The lemmas `apFree_iff`, `exists_maximizer`, `card_le_r` are taken from the merged proof of
`Erdos142.erdos_142.variants.lower.R1.H2.R2.H1.R1.H2.R3.H1` (credit: @DPS0340).
-/

namespace E142Extend

open Erdos142

lemma apFree_iff {A : Set ℕ} {k : ℕ} (hk : 1 < k) :
    A.IsAPOfLengthFree k ↔ ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
  constructor
  · rintro hA ⟨a, d, hd, hterms⟩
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
  · intro hno T hsub hT
    obtain ⟨a, d, hcard, hterms⟩ := hT
    have hmem (i : ℕ) (hi : i < k) : a + i * d ∈ T := by
      rw [hterms]; exact ⟨i, by exact_mod_cast hi, by simp⟩
    have hd : 0 < d := by
      by_contra! h
      have he : d = 0 := Nat.eq_zero_of_le_zero h
      have hs : T = {a} := by
        apply Set.Subset.antisymm
        · rw [hterms, he]; rintro _ ⟨i, -, rfl⟩; simp
        · apply Set.singleton_subset_iff.mpr; simpa using hmem 0 (by omega)
      rw [hs] at hcard
      exact hk'.ne (by simpa using hcard)
    exact (hno ⟨a, d, hd, fun i hi => hsub (hmem i hi)⟩).elim

lemma exists_maximizer {k : ℕ} (hk : 1 < k) (N : ℕ) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ (S : Set ℕ).IsAPOfLengthFree k ∧
      r k N = S.card := by
  let C : Set ℕ := {m | ∃ S : Finset ℕ, ∃ _ : S ⊆ Finset.Icc 1 N,
    ∃ _ : (S : Set ℕ).IsAPOfLengthFree k, S.card = m}
  have hz : 0 ∈ C := by
    refine ⟨∅, Finset.empty_subset _, (apFree_iff hk).mpr ?_, rfl⟩
    rintro ⟨a, d, -, h⟩
    simpa using h 0 (by omega)
  have hb : BddAbove C := by
    refine ⟨N, ?_⟩
    rintro _ ⟨S, hS, -, rfl⟩
    simpa using Finset.card_le_card hS
  obtain ⟨S, hS, hf, he⟩ := Nat.sSup_mem ⟨0, hz⟩ hb
  exact ⟨S, hS, hf, he.symm⟩

lemma card_le_r {k N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hf : (S : Set ℕ).IsAPOfLengthFree k) : S.card ≤ r k N := by
  unfold r Set.IsAPOfLengthFree.maxCard
  refine le_csSup ?_ ⟨S, hS, hf, rfl⟩
  refine ⟨N, ?_⟩
  rintro _ ⟨U, hU, -, rfl⟩
  simpa using Finset.card_le_card hU

theorem roth_le_r (N : ℕ) : rothNumberNat N ≤ r 3 N := by
  classical
  obtain ⟨t, ht, hcard, hfree⟩ := rothNumberNat_spec N
  obtain ⟨S, hSdef⟩ : ∃ S : Finset ℕ, S = t.image (fun x => x + 1) := ⟨_, rfl⟩
  have hSc : S.card = t.card := by
    rw [hSdef]
    exact Finset.card_image_of_injective _ (add_left_injective 1)
  have hsub : S ⊆ Finset.Icc 1 N := by
    intro n hn
    rw [hSdef, Finset.mem_image] at hn
    obtain ⟨x, hx, rfl⟩ := hn
    have hx' := Finset.mem_range.mp (ht hx)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hSfree : (S : Set ℕ).IsAPOfLengthFree ((3 : ℕ) : ℕ∞) := by
    rw [apFree_iff (by norm_num)]
    rintro ⟨a, d, hd, hterms⟩
    have key : ∀ i < 3, ∃ x ∈ t, x + 1 = a + i * d := by
      intro i hi
      have h := Finset.mem_coe.mp (hterms i hi)
      rw [hSdef, Finset.mem_image] at h
      exact h
    obtain ⟨x0, hx0, e0⟩ := key 0 (by norm_num)
    obtain ⟨x1, hx1, e1⟩ := key 1 (by norm_num)
    obtain ⟨x2, hx2, e2⟩ := key 2 (by norm_num)
    have h := hfree (Finset.mem_coe.mpr hx0) (Finset.mem_coe.mpr hx1) (Finset.mem_coe.mpr hx2)
      (by omega)
    omega
  rw [← hcard, ← hSc]
  exact card_le_r (k := 3) hsub hSfree

lemma r3_le_r4 (N : ℕ) : r 3 N ≤ r 4 N := by
  obtain ⟨Y, hY, hYfree, hYcard⟩ := exists_maximizer (k := 3) (by norm_num) N
  rw [hYcard]
  refine card_le_r (k := 4) hY ((apFree_iff (by norm_num)).mpr ?_)
  rintro ⟨a, d, hd, h⟩
  exact (apFree_iff (by norm_num)).mp hYfree ⟨a, d, hd, fun i hi => h i (by omega)⟩

lemma real_ineq (L : ℝ) (hL : Real.exp 81 ≤ L) :
    4 * L < (L * Real.exp (-4 * Real.sqrt (Real.log L))) ^ 2 := by
  have hLpos : 0 < L := lt_of_lt_of_le (Real.exp_pos _) hL
  have hlog : 81 ≤ Real.log L := by
    have h := Real.log_le_log (Real.exp_pos 81) hL
    rwa [Real.log_exp] at h
  obtain ⟨s, hs⟩ : ∃ s, s = Real.sqrt (Real.log L) := ⟨_, rfl⟩
  have hs9 : 9 ≤ s := by
    rw [hs]
    exact (Real.le_sqrt' (by norm_num)).mpr (by norm_num; linarith)
  have hs2 : s ^ 2 = Real.log L := by
    rw [hs]
    exact Real.sq_sqrt (by linarith)
  have hLe : Real.exp (s ^ 2) = L := by rw [hs2, Real.exp_log hLpos]
  rw [← hs]
  have h2 : L * Real.exp (-4 * s) * Real.exp (-4 * s) = Real.exp (s ^ 2 - 8 * s) := by
    rw [← hLe, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have h3 : (10 : ℝ) < Real.exp (s ^ 2 - 8 * s) := by
    have h9 : (9 : ℝ) ≤ s ^ 2 - 8 * s := by nlinarith
    have h10 := Real.add_one_lt_exp (show (9 : ℝ) ≠ 0 by norm_num)
    have h4 := Real.exp_le_exp.mpr h9
    linarith
  calc 4 * L < L * 10 := by linarith
    _ < L * Real.exp (s ^ 2 - 8 * s) := mul_lt_mul_of_pos_left h3 hLpos
    _ = (L * Real.exp (-4 * s)) ^ 2 := by
        rw [← h2]
        ring

theorem h3_main : ∀ᶠ L : ℕ in Filter.atTop, ∀ X : Finset ℕ, X ⊆ Finset.Icc 1 L →
    (X : Set ℕ).IsAPOfLengthFree 4 →
    ∃ Z : Finset ℕ, X ⊆ Z ∧ Z ⊆ Finset.Icc 1 (4 * L) ∧ (Z : Set ℕ).IsAPOfLengthFree 4 ∧
      Erdos142.r 4 L + X.card ≤ Z.card ∧ 4 * L < Z.card ^ 2 := by
  filter_upwards [Filter.eventually_ge_atTop (Nat.ceil (Real.exp 81))] with L hL X hX hXfree
  have hXfree4 : (X : Set ℕ).IsAPOfLengthFree ((4 : ℕ) : ℕ∞) := hXfree
  obtain ⟨Y, hY, hYfree, hYcard⟩ := exists_maximizer (k := 4) (by norm_num) L
  obtain ⟨Z, hZ⟩ : ∃ Z : Finset ℕ, Z = X ∪ Y.image (fun y => y + 3 * L) := ⟨_, rfl⟩
  have hmem : ∀ z, z ∈ Z → (z ∈ X ∧ 1 ≤ z ∧ z ≤ L) ∨
      (3 * L + 1 ≤ z ∧ z ≤ 4 * L ∧ z - 3 * L ∈ Y) := by
    intro z hz
    rw [hZ] at hz
    rcases Finset.mem_union.mp hz with hx | hy
    · have hI := Finset.mem_Icc.mp (hX hx)
      exact Or.inl ⟨hx, hI.1, hI.2⟩
    · obtain ⟨y, hy, hyz⟩ := Finset.mem_image.mp hy
      have hyI := Finset.mem_Icc.mp (hY hy)
      refine Or.inr ⟨by omega, by omega, ?_⟩
      have e : z - 3 * L = y := by omega
      rw [e]
      exact hy
  have hcardZ : Z.card = X.card + Y.card := by
    have hdisj : X ∩ Y.image (fun y => y + 3 * L) = ∅ := by
      rw [← Finset.disjoint_iff_inter_eq_empty, Finset.disjoint_left]
      intro z hzX hzY
      obtain ⟨y, hy, hyz⟩ := Finset.mem_image.mp hzY
      have h1 := Finset.mem_Icc.mp (hX hzX)
      have h2 := Finset.mem_Icc.mp (hY hy)
      omega
    have h := Finset.card_union_add_card_inter X (Y.image (fun y => y + 3 * L))
    rw [hdisj, Finset.card_empty, add_zero,
      Finset.card_image_of_injective _ (add_left_injective (3 * L))] at h
    rw [hZ]
    exact h
  refine ⟨Z, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hZ]
    exact Finset.subset_union_left
  · intro z hz
    rcases hmem z hz with h | h
    · exact Finset.mem_Icc.mpr ⟨h.2.1, by omega⟩
    · exact Finset.mem_Icc.mpr ⟨by omega, h.2.1⟩
  · have hgoal : (Z : Set ℕ).IsAPOfLengthFree ((4 : ℕ) : ℕ∞) := by
      rw [apFree_iff (by norm_num)]
      rintro ⟨a, d, hd, h⟩
      have key : ∀ i < 4, (a + i * d ∈ X ∧ 1 ≤ a + i * d ∧ a + i * d ≤ L) ∨
          (3 * L + 1 ≤ a + i * d ∧ a + i * d ≤ 4 * L ∧ a + i * d - 3 * L ∈ Y) :=
        fun i hi => hmem _ (Finset.mem_coe.mp (h i hi))
      have k0 := key 0 (by norm_num)
      have k1 := key 1 (by norm_num)
      have k2 := key 2 (by norm_num)
      have k3 := key 3 (by norm_num)
      by_cases hlow : a + 3 * d ≤ L
      · refine (apFree_iff (by norm_num)).mp hXfree4 ⟨a, d, hd, fun i hi => ?_⟩
        rcases key i hi with h' | h'
        · exact Finset.mem_coe.mpr h'.1
        · exfalso
          have h3 : i * d ≤ 3 * d := Nat.mul_le_mul_right d (by omega)
          omega
      · have ha : 3 * L + 1 ≤ a := by
          rcases k0 with h0 | h0 <;> rcases k1 with h1 | h1 <;> rcases k2 with h2 | h2 <;>
            rcases k3 with h3 | h3 <;> omega
        refine (apFree_iff (by norm_num)).mp hYfree ⟨a - 3 * L, d, hd, fun i hi => ?_⟩
        rcases key i hi with h' | h'
        · exfalso
          omega
        · have e : a - 3 * L + i * d = a + i * d - 3 * L := by omega
          rw [e]
          exact Finset.mem_coe.mpr h'.2.2
    exact hgoal
  · rw [hcardZ, hYcard]
    omega
  · have hLr : Real.exp 81 ≤ (L : ℝ) := Nat.ceil_le.mp hL
    have h1 := Behrend.roth_lower_bound (N := L)
    have h2 : (rothNumberNat L : ℝ) ≤ (Z.card : ℝ) := by
      have h3 : rothNumberNat L ≤ Z.card := by
        calc rothNumberNat L ≤ r 3 L := roth_le_r L
          _ ≤ r 4 L := r3_le_r4 L
          _ ≤ Z.card := by
              rw [hcardZ, hYcard]
              omega
      exact_mod_cast h3
    have h4 := real_ineq (L : ℝ) hLr
    have h5 : (0 : ℝ) ≤ (L : ℝ) * Real.exp (-4 * Real.sqrt (Real.log (L : ℝ))) := by positivity
    have h6 : ((L : ℝ) * Real.exp (-4 * Real.sqrt (Real.log (L : ℝ)))) ^ 2 ≤ (Z.card : ℝ) ^ 2 :=
      pow_le_pow_left₀ h5 (h1.trans h2) 2
    have h7 : (4 * L : ℝ) < (Z.card : ℝ) ^ 2 := lt_of_lt_of_le h4 h6
    exact_mod_cast h7

end E142Extend

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H2_R2_H1_R2.H3 :=
  E142Extend.h3_main
