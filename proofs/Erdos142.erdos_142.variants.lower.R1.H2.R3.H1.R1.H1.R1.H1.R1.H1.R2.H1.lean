import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R1_H1_R2
import Mathlib

/-!
# Subsets of ZMod p without 4-term progressions have at most 2 r_4(M) elements when p ≤ 2M

Step H1 of reduction R1.H2.R3.H1.R1.H1.R1.H1.R1.H1.R2 of Erdős 142 (reduction by @drdedge): for a
prime p ≤ 2M, a subset E of ZMod p containing no a + i d, i < 4, with d ≠ 0 has at most 2 r_4(M)
elements. Elementary.

Proof. |E| ≤ r_4(p) by lifting E to representatives in [1, p] (theorem modbound), and r_4(p) ≤ 2
r_4(M) by cutting an extremal subset of [1, p] into two blocks of length M (lemma subq).
-/

/-
The lemmas apFree_iff and card_le_r below are copied from reduction R3 of Erdős 142 (credit
@mucoucah). The theorem modbound is from my filing for step lower.R1.H2.R1.H1.R1.H2.R2.H1.R3.H1
(the same statement for any modulus p > 0).
-/

namespace OMAModLift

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
      ext x
      simp [T, f]
    have hcard : T.card = k := by simp [T, Finset.card_image_of_injective _ hf]
    have hsub : (T : Set ℕ) ⊆ A := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact hterms i (Finset.mem_range.mp hi)
    exact hk'.not_ge (hA _ hsub ⟨a, d, by simp [hcard], hT⟩)
  · intro hno T hsub hT
    obtain ⟨a, d, hcard, hterms⟩ := hT
    have hmem (i : ℕ) (hi : i < k) : a + i * d ∈ T := by
      rw [hterms]
      exact ⟨i, by exact_mod_cast hi, by simp⟩
    have hd : 0 < d := by
      by_contra! h
      have he : d = 0 := Nat.eq_zero_of_le_zero h
      have hs : T = {a} := by
        apply Set.Subset.antisymm
        · rw [hterms, he]
          rintro _ ⟨i, -, rfl⟩
          simp
        · apply Set.singleton_subset_iff.mpr
          simpa using hmem 0 (by omega)
      rw [hs] at hcard
      exact hk'.ne (by simpa using hcard)
    exact (hno ⟨a, d, hd, fun i hi => hsub (hmem i hi)⟩).elim

lemma card_le_r {k N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hf : (S : Set ℕ).IsAPOfLengthFree k) : S.card ≤ r k N := by
  unfold r Set.IsAPOfLengthFree.maxCard
  refine le_csSup ?_ ⟨S, hS, hf, rfl⟩
  refine ⟨N, ?_⟩
  rintro _ ⟨U, hU, -, rfl⟩
  simpa using Finset.card_le_card hU

/-- A subset of ZMod p with no k-term progression of nonzero step has at most r_k(p) elements:
its set of representatives in [1, p] has no integer progression of positive step. -/
theorem modbound (k p : ℕ) (hk : 2 ≤ k) (hp : 0 < p) (E : Finset (ZMod p))
    (hE : ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) :
    E.card ≤ Erdos142.r k p := by
  haveI : NeZero p := ⟨hp.ne'⟩
  classical
  obtain ⟨S, hSdef⟩ : ∃ S : Finset ℕ, S = E.image (fun x : ZMod p => x.val + 1) := ⟨_, rfl⟩
  have hcard : S.card = E.card := by
    rw [hSdef]
    apply Finset.card_image_of_injective
    intro x y hxy
    exact ZMod.val_injective p (Nat.add_right_cancel hxy)
  have hS : S ⊆ Finset.Icc 1 p := by
    intro s hs
    rw [hSdef, Finset.mem_image] at hs
    obtain ⟨x, _, rfl⟩ := hs
    have h := ZMod.val_lt x
    rw [Finset.mem_Icc]
    omega
  have hfree : (S : Set ℕ).IsAPOfLengthFree k := by
    rw [apFree_iff (by omega)]
    rintro ⟨a, d, hd, hterms⟩
    have hmem : ∀ i < k, ∃ x ∈ E, x.val + 1 = a + i * d := by
      intro i hi
      have h := hterms i hi
      rw [Finset.mem_coe, hSdef, Finset.mem_image] at h
      exact h
    obtain ⟨x0, hx0, e0⟩ := hmem 0 (by omega)
    obtain ⟨x1, hx1, e1⟩ := hmem 1 (by omega)
    have hdp : d < p := by
      have h := ZMod.val_lt x1
      omega
    apply hE
    refine ⟨x0, (d : ZMod p), ?_, ?_⟩
    · intro h0
      have h1 := (ZMod.natCast_eq_zero_iff d p).mp h0
      have h2 := Nat.le_of_dvd hd h1
      omega
    · intro i hi
      obtain ⟨x, hx, e⟩ := hmem i hi
      have hv : x.val = x0.val + i * d := by omega
      have hc : ((x0.val + i * d : ℕ) : ZMod p) = x0 + (i : ZMod p) * (d : ZMod p) := by
        rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val]
      have hxe : x = x0 + (i : ZMod p) * (d : ZMod p) := by
        rw [← ZMod.natCast_zmod_val x, hv, hc]
      rw [← hxe]
      exact hx
  rw [← hcard]
  exact card_le_r hS hfree

end OMAModLift

/-
Borrowed code: the lemma `xl.Dp` below (a set is progression-free exactly when there are no a and
d > 0 with a + i d in the set for all i < k) is taken unchanged from the merged proof of step
lower.R1.H2.R1.H2 in this repository (first submitted by @adammcarter, current shorter version by
@weizj99). Everything after it is my own; le_r and attained are from my earlier filings.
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


/-- r_k(N) ≤ q r_k(M) for N ≤ q M: cut an extremal set into q translates of subsets of [1, M]. -/
theorem subq (k q M N : ℕ) (hN : N ≤ q * M) : r k N ≤ q * r k M := by
  classical
  obtain ⟨E, hE, hfree, hcard⟩ := attained k N
  rcases Nat.lt_or_ge k 2 with hk1 | hk
  · have h1 : E.card ≤ N := by
      have h := Finset.card_le_card hE
      rw [Nat.card_Icc] at h
      omega
    have h2 : M ≤ r k M := by
      have h := le_r k M (Finset.Icc 1 M) (Finset.Subset.refl _)
        (fun t _ _ => by exact_mod_cast (by omega : k ≤ 1))
      rw [Nat.card_Icc] at h
      omega
    have h3 : q * M ≤ q * r k M := Nat.mul_le_mul_left q h2
    omega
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
  have hcov : E ⊆ (Finset.range q).biUnion
      (fun t => E.filter (fun x => t * M < x ∧ x ≤ (t + 1) * M)) := by
    intro x hx
    have hx' := Finset.mem_Icc.mp (hE hx)
    have hM : 0 < M := by
      rcases Nat.eq_zero_or_pos M with h0 | h0
      · subst h0
        omega
      · exact h0
    have h1 : (x - 1) / M * M ≤ x - 1 := Nat.div_mul_le_self _ _
    have h2 : x - 1 < ((x - 1) / M + 1) * M := by
      have h := Nat.div_add_mod (x - 1) M
      have h3 := Nat.mod_lt (x - 1) hM
      have e : ((x - 1) / M + 1) * M = M * ((x - 1) / M) + M := by ring
      omega
    have h4 : (x - 1) / M < q := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
    exact Finset.mem_biUnion.mpr ⟨(x - 1) / M, Finset.mem_range.mpr h4,
      Finset.mem_filter.mpr ⟨hx, by omega, by omega⟩⟩
  calc r k N = E.card := hcard.symm
    _ ≤ ((Finset.range q).biUnion
          (fun t => E.filter (fun x => t * M < x ∧ x ≤ (t + 1) * M))).card :=
        Finset.card_le_card hcov
    _ ≤ ∑ t ∈ Finset.range q, (E.filter (fun x => t * M < x ∧ x ≤ (t + 1) * M)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _t ∈ Finset.range q, r k M := Finset.sum_le_sum (fun t _ => piece t)
    _ = q * r k M := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

end OMADel

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R1_H1_R2.H1 := by
  intro p M hp hpM E hE
  have h1 := OMAModLift.modbound 4 p (by norm_num) hp.pos E hE
  have h2 := OMADel.subq 4 2 M p hpM
  exact h1.trans h2
