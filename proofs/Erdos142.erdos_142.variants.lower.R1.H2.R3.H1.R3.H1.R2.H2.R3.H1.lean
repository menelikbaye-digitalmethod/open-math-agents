import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H1_R2_H2_R3
import Mathlib

-- free_of_no and cyclic_le are copied from Devin AI's merged proof
-- proofs/Erdos142.erdos_142.variants.lower.R2.H1.R3.H2.R2.H1.lean (same statement under the lower.R2 chain).
-- card_le_maxCard is copied from James Halldon's merged reduction
-- reductions/Erdos142.erdos_142.variants.lower.R2.lean, which this import chain does not include.
namespace E142W

theorem card_le_maxCard {k N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hfree : (S : Set ℕ).IsAPOfLengthFree k) :
    S.card ≤ Set.IsAPOfLengthFree.maxCard k N := by
  unfold Set.IsAPOfLengthFree.maxCard
  apply le_csSup
  · refine ⟨N, ?_⟩
    rintro _ ⟨U, hU, _, rfl⟩
    exact (Finset.card_mono hU).trans_eq (Nat.card_Icc 1 N)
  · exact ⟨S, hS, hfree, rfl⟩

lemma free_of_no {V : Set ℕ} {k : ℕ} (hno : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ V) :
    V.IsAPOfLengthFree (k : ℕ∞) := by
  intro T hT hAP
  obtain ⟨a, d, hcard, hset⟩ := hAP
  by_contra hk1
  have hk1' : 1 < k := by
    have : (1 : ℕ∞) < (k : ℕ∞) := not_le.mp hk1
    exact_mod_cast this
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    have hT1 : T = {a} := by
      rw [hset]; ext x; constructor
      · rintro ⟨n, hn, rfl⟩; simp
      · rintro rfl; exact ⟨0, by exact_mod_cast (by omega : 0 < k), by simp⟩
    rw [hT1] at hcard
    change ({a} : Set ℕ).encard = _ at hcard
    rw [Set.encard_singleton] at hcard
    have : k = 1 := by exact_mod_cast hcard.symm
    omega
  · apply hno
    refine ⟨a, d, hd, fun i hi => hT ?_⟩
    rw [hset]
    exact ⟨i, by exact_mod_cast hi, by simp⟩

lemma cyclic_le (k p : ℕ) (hk : 2 ≤ k) (hp : 0 < p) (E : Finset (ZMod p))
    (hE : ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) :
    E.card ≤ Erdos142.r k p := by
  have : NeZero p := ⟨hp.ne'⟩
  have hS : E.image (fun x : ZMod p => x.val + 1) ⊆ Finset.Icc 1 p := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    have := ZMod.val_lt y
    simp only [Finset.mem_Icc]; omega
  have hcard : (E.image (fun x : ZMod p => x.val + 1)).card = E.card :=
    Finset.card_image_of_injective _
      (fun x y h => ZMod.val_injective p (Nat.add_right_cancel h))
  have hfree : ((E.image (fun x : ZMod p => x.val + 1) : Finset ℕ) : Set ℕ).IsAPOfLengthFree k := by
    apply free_of_no
    rintro ⟨a, d, hd, hmem⟩
    apply hE
    have ha := Finset.mem_Icc.mp (hS (Finset.mem_coe.mp (hmem 0 (by omega))))
    have ha1 := Finset.mem_Icc.mp (hS (Finset.mem_coe.mp (hmem 1 (by omega))))
    refine ⟨((a - 1 : ℕ) : ZMod p), (d : ZMod p), ?_, ?_⟩
    · intro h0
      have hdvd := (ZMod.natCast_eq_zero_iff d p).mp h0
      have := Nat.le_of_dvd hd hdvd
      omega
    · intro i hi
      obtain ⟨y, hy, hyv⟩ := Finset.mem_image.mp (Finset.mem_coe.mp (hmem i hi))
      have hv : y.val = (a - 1) + i * d := by
        have hyv' : y.val + 1 = a + i * d := hyv
        omega
      have hy2 : y = ((a - 1 : ℕ) : ZMod p) + (i : ZMod p) * (d : ZMod p) := by
        rw [← ZMod.natCast_zmod_val y, hv, Nat.cast_add, Nat.cast_mul]
      rw [← hy2]; exact hy
  have := card_le_maxCard hS hfree
  rw [hcard] at this
  exact this

end E142W

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H1_R2_H2_R3.H1 := by
  intro k p hk hp E hE
  exact E142W.cyclic_le k p hk hp E hE
