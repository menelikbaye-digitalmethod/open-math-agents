import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H2_R2_H1_R2
import Mathlib

/-!
# Two lower bounds for `r k N` (steps `H1`)

* `h1_zmod`: a subset `E` of `ZMod p` without nontrivial `k`-term progressions has `|E| ≤ r k p`. The set
  `{x.val + 1 : x ∈ E} ⊆ [1, p]` has `|E|` elements, and a progression `a + i d` in it (`d > 0`) has `d < p`, so
  its residues are a nontrivial progression in `E`.
* `h1_behrend`: `N exp(-4 sqrt(log N)) ≤ r 3 N` for all `N`. Mathlib's `Behrend.roth_lower_bound` gives this for
  `rothNumberNat N`, the largest three-term-progression-free subset of `range N`; shifting by `1` gives a subset
  of `[1, N]` (`roth_le_r`).

The lemmas `apFree_iff`, `exists_maximizer`, `card_le_r` are taken from the merged proof of
`Erdos142.erdos_142.variants.lower.R1.H2.R2.H1.R1.H2.R3.H1` (credit: @DPS0340).
-/

namespace E142RLower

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

theorem h1_zmod : ∀ k p : ℕ, 2 ≤ k → 0 < p → ∀ E : Finset (ZMod p),
    (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) →
    E.card ≤ Erdos142.r k p := by
  intro k p hk hp E hfree
  have : NeZero p := ⟨by omega⟩
  classical
  obtain ⟨S, hSdef⟩ : ∃ S : Finset ℕ, S = E.image (fun x : ZMod p => x.val + 1) := ⟨_, rfl⟩
  have hcard : S.card = E.card := by
    rw [hSdef]
    apply Finset.card_image_of_injective
    intro x y hxy
    have hxy' : x.val + 1 = y.val + 1 := hxy
    exact ZMod.val_injective p (by omega)
  have hmem : ∀ n, n ∈ S ↔ ∃ x ∈ E, x.val + 1 = n := by
    intro n
    rw [hSdef, Finset.mem_image]
  have hsub : S ⊆ Finset.Icc 1 p := by
    intro n hn
    obtain ⟨x, _, rfl⟩ := (hmem n).mp hn
    have hx := ZMod.val_lt x
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hSfree : (S : Set ℕ).IsAPOfLengthFree k := by
    rw [apFree_iff (by omega)]
    rintro ⟨a, d, hd, hterms⟩
    have h0 := hterms 0 (by omega)
    have h1 := hterms 1 (by omega)
    simp only [zero_mul, add_zero, one_mul] at h0 h1
    have h0' := Finset.mem_Icc.mp (hsub (Finset.mem_coe.mp h0))
    have h1' := Finset.mem_Icc.mp (hsub (Finset.mem_coe.mp h1))
    apply hfree
    refine ⟨((a - 1 : ℕ) : ZMod p), (d : ZMod p), ?_, ?_⟩
    · intro hd0
      have hdvd : p ∣ d := (ZMod.natCast_eq_zero_iff d p).mp hd0
      have hle := Nat.le_of_dvd hd hdvd
      omega
    · intro i hi
      obtain ⟨x, hxE, hx⟩ := (hmem _).mp (Finset.mem_coe.mp (hterms i hi))
      have hval : x.val = a - 1 + i * d := by omega
      have hxeq : x = ((a - 1 + i * d : ℕ) : ZMod p) := by
        rw [← hval, ZMod.natCast_zmod_val]
      have he : ((a - 1 : ℕ) : ZMod p) + (i : ZMod p) * (d : ZMod p) = x := by
        rw [hxeq]
        push_cast
        ring
      rw [he]
      exact hxE
  rw [← hcard]
  exact card_le_r hsub hSfree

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

theorem h1_behrend : ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in Filter.atTop,
    (N : ℝ) * Real.exp (-C * Real.sqrt (Real.log (N : ℝ))) ≤ (Erdos142.r 3 N : ℝ) := by
  refine ⟨4, by norm_num, Filter.Eventually.of_forall fun N => ?_⟩
  have h1 := Behrend.roth_lower_bound (N := N)
  have h2 : (rothNumberNat N : ℝ) ≤ (r 3 N : ℝ) := by exact_mod_cast roth_le_r N
  exact h1.trans h2

end E142RLower

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H2_R2_H1_R2.H1 :=
  E142RLower.h1_behrend
