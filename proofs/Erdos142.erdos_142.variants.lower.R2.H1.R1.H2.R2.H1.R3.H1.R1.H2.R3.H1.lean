import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R1_H2_R3
import Mathlib

/-!
# A product cover from a residue tag and a short-interval palette

Step H1 of reduction R2.H1.R1.H2.R2.H1.R3.H1.R1.H2.R3 of Erdős 142 (reduction by @donghanee): if
tag colours the residues mod b with c colours so that tag(a) = tag(a + d) = tag(a + 2d) (mod b)
forces b | d, and t sets free of 3-term progressions cover [1, m], then c t such sets cover [1, n]
for every n ≤ b m. Elementary.

Proof. colour x in [1, n] by the pair (tag(x mod b), palette colour of the block index (x - 1)/b +
1 in [1, m]). A monochromatic progression x, x + d, x + 2d has equal tags, so d = b e with e > 0,
and then its block indices form the progression y, y + e, y + 2e inside one palette set, which is
impossible.
-/

/-
Borrowed code: the lemma `xl.Dp` below (a set is progression-free exactly when there are no a and
d > 0 with a + i d in the set for all i < k) is taken unchanged from the merged proof of step
lower.R1.H2.R1.H2 in this repository (first submitted by @adammcarter, current shorter version by
@weizj99). Everything after it is new.
-/

section
namespace xl
open Erdos142 Finset
theorem Dp {k : ℕ} (hk : 2 ≤ k) (S : Set ℕ) :
    S.IsAPOfLengthFree k ↔ ∀ a d : ℕ, 0 < d → ¬ (∀ i < k, a + i * d ∈ S) := by
  constructor
  · intro h a d hd yW
    have hinj : Function.Injective (fun i : ℕ => a + i * d) := by
      intro i j hij
      have : i * d = j * d := by simpa using hij
      exact Nat.eq_of_mul_eq_mul_right hd this
    have E0 : Set.IsAPOfLength (((Finset.range k).image (fun i => a + i * d) : Finset ℕ) : Set ℕ) (k : ℕ∞) := by
      refine ⟨a, d, ?_, ?_⟩
      · show Set.encard _ = _
        rw [Set.encard_coe_eq_coe_finsetCard, card_image_of_injective _ hinj, card_range]
      · ext x
        simp [smul_eq_mul]
    have uI : (((Finset.range k).image (fun i => a + i * d) : Finset ℕ) : Set ℕ) ⊆ S := by
      intro x hx
      simp only [coe_image, coe_range, Set.mem_image, Set.mem_Iio] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      exact yW i hi
    have := h _ uI E0
    have : k ≤ 1 := by exact_mod_cast this
    omega
  · intro h t ht E0
    exfalso
    obtain ⟨a, d, fE, heq⟩ := E0
    rcases Nat.eq_zero_or_pos d with hd | hd
    · subst hd
      have : t = {a} := by
        rw [heq]
        ext x
        simp only [smul_zero, add_zero, Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor
        · rintro ⟨n, -, rfl⟩
          rfl
        · rintro rfl
          exact ⟨0, by exact_mod_cast (by omega : 0 < k), rfl⟩
      rw [this] at fE
      simp at fE
      have : k = 1 := by exact_mod_cast fE.symm
      omega
    · apply h a d hd
      intro i hi
      apply ht
      rw [heq]
      exact ⟨i, by exact_mod_cast hi, by simp [smul_eq_mul]⟩
end xl
end

namespace OMATag

open Erdos142

/-- Product cover: colour x in [1, n] by the tag of x mod b and the palette colour of its block
index (x - 1) / b + 1 in [1, m]. -/
theorem cover (n m b c t : ℕ) (hb : 0 < b) (hn : n ≤ b * m) (tag : ℕ → Fin c)
    (htag : ∀ a d : ℕ, tag (a % b) = tag ((a + d) % b) →
      tag ((a + d) % b) = tag ((a + 2 * d) % b) → b ∣ d)
    (B : Fin t → Finset ℕ) (hB : Finset.Icc 1 m ⊆ Finset.univ.biUnion B)
    (hfree : ∀ i, ((B i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3) :
    ∃ A : Fin (c * t) → Finset ℕ, Finset.Icc 1 n ⊆ Finset.univ.biUnion A ∧
      ∀ j, A j ⊆ Finset.Icc 1 n ∧ ((A j : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3 := by
  classical
  refine ⟨fun j => (Finset.Icc 1 n).filter (fun x : ℕ =>
    tag (x % b) = (finProdFinEquiv.symm j).1 ∧
      (x - 1) / b + 1 ∈ B (finProdFinEquiv.symm j).2), ?_, ?_⟩
  · intro x hx
    have hx' := Finset.mem_Icc.mp hx
    have hy : (x - 1) / b + 1 ∈ Finset.Icc 1 m := by
      have h : (x - 1) / b < m := Nat.div_lt_of_lt_mul (by omega)
      exact Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 _, Nat.succ_le_of_lt h⟩
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp (hB hy)
    refine Finset.mem_biUnion.mpr ⟨finProdFinEquiv (tag (x % b), i), Finset.mem_univ _, ?_⟩
    rw [Finset.mem_filter, Equiv.symm_apply_apply]
    exact ⟨hx, rfl, hi⟩
  · intro j
    refine ⟨Finset.filter_subset _ _, (xl.Dp (k := 3) (by norm_num) _).2 ?_⟩
    intro a d hd hall
    have mem : ∀ i < 3, (a + i * d ∈ Finset.Icc 1 n) ∧
        tag ((a + i * d) % b) = (finProdFinEquiv.symm j).1 ∧
        (a + i * d - 1) / b + 1 ∈ B (finProdFinEquiv.symm j).2 := by
      intro i hi
      have h := Finset.mem_filter.mp (Finset.mem_coe.mp (hall i hi))
      exact ⟨h.1, h.2.1, h.2.2⟩
    have m0 := mem 0 (by norm_num)
    have m1 := mem 1 (by norm_num)
    have m2 := mem 2 (by norm_num)
    simp only [zero_mul, add_zero, one_mul] at m0 m1
    have hdvd : b ∣ d := htag a d (m0.2.1.trans m1.2.1.symm) (m1.2.1.trans m2.2.1.symm)
    obtain ⟨e, rfl⟩ := hdvd
    have he : 0 < e := Nat.pos_of_ne_zero (by rintro rfl; simp at hd)
    have ha := (Finset.mem_Icc.mp m0.1).1
    have hBf := (xl.Dp (k := 3) (by norm_num) _).1 (hfree (finProdFinEquiv.symm j).2)
    apply hBf ((a - 1) / b + 1) e he
    intro i hi
    have h3 := (mem i hi).2.2
    have e1 : a + i * (b * e) - 1 = (a - 1) + b * (i * e) := by
      have h4 : i * (b * e) = b * (i * e) := by ring
      omega
    rw [e1, Nat.add_mul_div_left _ _ hb] at h3
    have e2 : (a - 1) / b + i * e + 1 = (a - 1) / b + 1 + i * e := by ring
    rw [e2] at h3
    exact Finset.mem_coe.mpr h3

end OMATag

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R1_H2_R3.H1 := by
  intro n m b c t hb hn tag htag B hB hfree
  exact OMATag.cover n m b c t hb hn tag htag B hB hfree
