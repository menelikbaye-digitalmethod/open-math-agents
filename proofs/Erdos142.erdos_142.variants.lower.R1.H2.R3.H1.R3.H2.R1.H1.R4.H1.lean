import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H2_R1_H1_R4
import Mathlib

/-
Erdos 142, step lower.R1.H2.R3.H1.R3.H2.R1.H1.R4.H1 (reduction by @drdedge): r_k(N) <= 3 r_k(M) for
k >= 2 and N <= 3M. Subadditivity of r_k.

Proof. Take a progression-free E in [1, N] with |E| = r_k(N) (`attained`). Cut it into the
parts in (tM, (t + 1)M], t = 0, 1, 2. Each part shifted down by tM is a progression-free subset
of [1, M], so it has at most r_k(M) elements (`le_r`), and the three parts cover E (`sub3`).

The lemma `xl.Dp` (progression-free means no a, d > 0 with a + i d in the set for all i < k) is
taken unchanged from the merged proof of step lower.R1.H2.R1.H2 in this repository (first
submitted by @adammcarter, current shorter version by @weizj99). The rest is mine.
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

namespace OMADel

open Erdos142

/-- A progression-free subset of [1, N] has at most r_k(N) elements. -/
theorem le_r (k N : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 N)
    (hf : (S : Set ℕ).IsAPOfLengthFree k) : S.card ≤ r k N := by
  show S.card ≤ Set.IsAPOfLengthFree.maxCard k N
  unfold Set.IsAPOfLengthFree.maxCard
  apply le_csSup
  · refine ⟨N, ?_⟩
    rintro _ ⟨T, hT, _, rfl⟩
    have h1 := Finset.card_le_card hT
    rw [Nat.card_Icc] at h1
    omega
  · exact ⟨S, hS, hf, rfl⟩

/-- r_k(N) is attained by a progression-free subset of [1, N]. -/
theorem attained (k N : ℕ) : ∃ E : Finset ℕ, E ⊆ Finset.Icc 1 N ∧
    (E : Set ℕ).IsAPOfLengthFree k ∧ E.card = r k N := by
  have hne : {n : ℕ | ∃ S : Finset ℕ, ∃ (_ : S ⊆ Finset.Icc 1 N)
      (_ : (S : Set ℕ).IsAPOfLengthFree k), S.card = n}.Nonempty := by
    refine ⟨0, ∅, Finset.empty_subset _, ?_, rfl⟩
    intro T hT hAP
    have he : T = ∅ := Set.subset_empty_iff.mp (by simpa using hT)
    subst he
    by_cases hk0 : k = 0
    · subst hk0
      simp
    · exact (Set.not_isAPOfLength_empty
        (by exact_mod_cast Nat.pos_of_ne_zero hk0) hAP).elim
  have hb : BddAbove {n : ℕ | ∃ S : Finset ℕ, ∃ (_ : S ⊆ Finset.Icc 1 N)
      (_ : (S : Set ℕ).IsAPOfLengthFree k), S.card = n} := by
    refine ⟨N, ?_⟩
    rintro _ ⟨S, hS, _, rfl⟩
    have h1 := Finset.card_le_card hS
    rw [Nat.card_Icc] at h1
    omega
  obtain ⟨S, hS, hf, he⟩ := Nat.sSup_mem hne hb
  exact ⟨S, hS, hf, he⟩

/-- r_k(N) ≤ 3 r_k(M) for N ≤ 3M: cut an extremal set into three translates. -/
theorem sub3 (k N M : ℕ) (hk : 2 ≤ k) (hN : N ≤ 3 * M) : r k N ≤ 3 * r k M := by
  classical
  obtain ⟨E, hE, hfree, hcard⟩ := attained k N
  rw [xl.Dp hk] at hfree
  have piece : ∀ t : ℕ, (E.filter (fun x => t * M < x ∧ x ≤ (t + 1) * M)).card ≤ r k M := by
    intro t
    obtain ⟨Pt, hP⟩ : ∃ Pt, Pt = E.filter (fun x => t * M < x ∧ x ≤ (t + 1) * M) := ⟨_, rfl⟩
    rw [← hP]
    have e : (t + 1) * M = t * M + M := by ring
    have hinj : Set.InjOn (fun x => x - t * M) (Pt : Set ℕ) := by
      intro x hx y hy h
      rw [hP] at hx hy
      have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
      have h' : x - t * M = y - t * M := h
      omega
    rw [← Finset.card_image_of_injOn hinj]
    apply le_r k M
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      rw [hP] at hx
      have h1 := (Finset.mem_filter.mp hx).2
      show x - t * M ∈ Finset.Icc 1 M
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · rw [xl.Dp hk]
      intro a d hd hall
      apply hfree (a + t * M) d hd
      intro i hi
      have h := Finset.mem_coe.mp (hall i hi)
      obtain ⟨x, hx, e2⟩ := Finset.mem_image.mp h
      rw [hP] at hx
      obtain ⟨hxE, hx1, hx2⟩ := Finset.mem_filter.mp hx
      have e3 : x - t * M = a + i * d := e2
      have e4 : a + t * M + i * d = x := by omega
      rw [e4]
      exact Finset.mem_coe.mpr hxE
  have p0 := piece 0
  have p1 := piece 1
  have p2 := piece 2
  have hcov : E ⊆ E.filter (fun x => 0 * M < x ∧ x ≤ (0 + 1) * M)
      ∪ E.filter (fun x => 1 * M < x ∧ x ≤ (1 + 1) * M)
      ∪ E.filter (fun x => 2 * M < x ∧ x ≤ (2 + 1) * M) := by
    intro x hx
    have hx' := Finset.mem_Icc.mp (hE hx)
    by_cases h1 : x ≤ M
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨hx, by omega, by omega⟩))
    by_cases h2 : x ≤ 2 * M
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hx, by omega, by omega⟩))
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, by omega, by omega⟩)
  have c1 := Finset.card_le_card hcov
  have c2 := Finset.card_union_le (E.filter (fun x => 0 * M < x ∧ x ≤ (0 + 1) * M)
      ∪ E.filter (fun x => 1 * M < x ∧ x ≤ (1 + 1) * M))
      (E.filter (fun x => 2 * M < x ∧ x ≤ (2 + 1) * M))
  have c3 := Finset.card_union_le (E.filter (fun x => 0 * M < x ∧ x ≤ (0 + 1) * M))
      (E.filter (fun x => 1 * M < x ∧ x ≤ (1 + 1) * M))
  omega

end OMADel

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H2_R1_H1_R4.H1 :=
  fun k N M hk _ hN => OMADel.sub3 k N M hk hN
