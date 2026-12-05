import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H2_R2_H2_R4
import Mathlib

/-
Erdos 142, step lower.R1.H2.R3.H1.R3.H2.R2.H2.R4.H1 (reduction by @drdedge): for a prime p,
M <= p, d != 0 and A in ZMod p with no k-term progression of nonzero step, the set B of j < M
with a + j d in A has no k-term progression of positive step, and |B| <= r_k(M). A pullback
argument.

Proof. If b + i e is in B for all i < k with e > 0, then e < M <= p, so e d != 0 in ZMod p and
(a + b d) + i (e d) is a progression of nonzero step in A, which is impossible. Shifting B by
one gives a progression-free subset of [1, M], so |B| <= r_k(M) (`le_r`).

The lemma `xl.Dp` (progression-free means no a, d > 0 with a + i d in the set for all i < k) is
taken unchanged from the merged proof of step lower.R1.H2.R1.H2 in this repository (first
submitted by @adammcarter, current shorter version by @weizj99). The namespace OMADel is mine;
`le_r` is from my filing for step lower.R1.H2.R3.H1.R3.H1.R3.H2.R4.H1.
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

/-- Pulling a progression-free subset of ZMod p back along j ↦ a + j d, j < M ≤ p. -/
theorem pull (p k M : ℕ) (hp : p.Prime) (hk : 2 ≤ k) (hMp : M ≤ p)
    (A : Finset (ZMod p)) (a d : ZMod p) (hd : d ≠ 0)
    (hA : ¬ ∃ u v : ZMod p, v ≠ 0 ∧ ∀ i : ℕ, i < k → u + (i : ZMod p) * v ∈ A) :
    ((Finset.range M).filter (fun j : ℕ => a + (j : ZMod p) * d ∈ A)).card ≤ r k M ∧
    (¬ ∃ b e : ℕ, 0 < e ∧ ∀ i : ℕ, i < k →
      b + i * e ∈ (Finset.range M).filter (fun j : ℕ => a + (j : ZMod p) * d ∈ A)) := by
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨B, hB⟩ : ∃ B, B = (Finset.range M).filter
      (fun j : ℕ => a + (j : ZMod p) * d ∈ A) := ⟨_, rfl⟩
  rw [← hB]
  have memB : ∀ j, j ∈ B ↔ j < M ∧ a + (j : ZMod p) * d ∈ A := by
    intro j
    rw [hB, Finset.mem_filter, Finset.mem_range]
  have hno : ¬ ∃ b e : ℕ, 0 < e ∧ ∀ i : ℕ, i < k → b + i * e ∈ B := by
    rintro ⟨b, e, he, hall⟩
    have h1 := ((memB _).mp (hall 1 (by omega))).1
    have he0 : (e : ZMod p) ≠ 0 := by
      intro h
      have hdvd := (ZMod.natCast_eq_zero_iff e p).mp h
      have hle := Nat.le_of_dvd he hdvd
      omega
    apply hA
    refine ⟨a + (b : ZMod p) * d, (e : ZMod p) * d, mul_ne_zero he0 hd, fun i hi => ?_⟩
    have h2 := ((memB _).mp (hall i hi)).2
    have e2 : a + ((b + i * e : ℕ) : ZMod p) * d
        = a + (b : ZMod p) * d + (i : ZMod p) * ((e : ZMod p) * d) := by
      push_cast
      ring
    rw [← e2]
    exact h2
  refine ⟨?_, hno⟩
  have hinj : Function.Injective (fun j : ℕ => j + 1) := fun x y h => Nat.succ.inj h
  rw [← Finset.card_image_of_injective B hinj]
  apply le_r k M
  · intro y hy
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    have h1 := ((memB j).mp hj).1
    show j + 1 ∈ Finset.Icc 1 M
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · rw [xl.Dp hk]
    intro b e he hall
    obtain ⟨j0, hj0, e0⟩ := Finset.mem_image.mp (Finset.mem_coe.mp (hall 0 (by omega)))
    have e0' : j0 + 1 = b + 0 * e := e0
    apply hno
    refine ⟨b - 1, e, he, fun i hi => ?_⟩
    obtain ⟨j, hj, ej⟩ := Finset.mem_image.mp (Finset.mem_coe.mp (hall i hi))
    have ej' : j + 1 = b + i * e := ej
    have e3 : b - 1 + i * e = j := by omega
    rw [e3]
    exact hj

end OMADel

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H2_R2_H2_R4.H1 :=
  fun p k M hp hk _ hMp A a d hd hA => OMADel.pull p k M hp (by omega) hMp A a d hd hA
