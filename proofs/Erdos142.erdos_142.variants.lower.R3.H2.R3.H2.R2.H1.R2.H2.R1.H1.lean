import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R2_H1_R2_H2_R1
import Mathlib

namespace OMA.S39E

theorem freek_of_no_step {A : Set ℕ} {k : ℕ} (hk : 1 < k)
    (h : ∀ a d : ℕ, 0 < d → (∀ i < k, a + i * d ∈ A) → False) : A.IsAPOfLengthFree k := by
  intro t ht hap
  obtain ⟨a, d, hcard, heq⟩ := hap
  exfalso
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hsub : t ⊆ {a} := by
      rw [heq]
      rintro x ⟨n, _, rfl⟩
      simp
    have hle : t.encard ≤ 1 := by
      have := Set.encard_le_encard hsub
      simpa using this
    have hk' : t.encard = (k : ℕ∞) := hcard
    rw [hk'] at hle
    have : k ≤ 1 := by exact_mod_cast hle
    omega
  · apply h a d hd
    intro i hi
    apply ht
    rw [heq]
    exact ⟨i, by exact_mod_cast hi, by simp [smul_eq_mul]⟩

theorem le_r (k L : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 L) (hf : (S : Set ℕ).IsAPOfLengthFree k) :
    S.card ≤ Erdos142.r k L := by
  have hbdd : BddAbove {n | ∃ (S : Finset ℕ) (_ : S ⊆ Finset.Icc 1 L) (_ : (S : Set ℕ).IsAPOfLengthFree k), S.card = n} := by
    refine ⟨L, ?_⟩
    rintro n ⟨S, hS, _, rfl⟩
    have := Finset.card_le_card hS
    simpa using this
  exact le_csSup hbdd ⟨S, hS, hf, rfl⟩

theorem main (k p : ℕ) (hk : 2 ≤ k) (hp : 0 < p) (E : Finset (ZMod p))
    (hE : ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) :
    E.card ≤ Erdos142.r k p := by
  haveI : NeZero p := ⟨by omega⟩
  set S : Finset ℕ := E.image (fun e => e.val + 1) with hSdef
  have hinj : Function.Injective (fun e : ZMod p => e.val + 1) := by
    intro x y hxy
    have : x.val = y.val := by simpa using hxy
    exact ZMod.val_injective p this
  have hcard : S.card = E.card := Finset.card_image_of_injective _ hinj
  have hsub : S ⊆ Finset.Icc 1 p := by
    intro x hx
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hx
    have := ZMod.val_lt e
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hfree : (S : Set ℕ).IsAPOfLengthFree k := by
    apply freek_of_no_step (by omega)
    intro a d hd h
    have hmem : ∀ i < k, ∃ e ∈ E, e.val + 1 = a + i * d := by
      intro i hi
      have := h i hi
      rw [Finset.mem_coe] at this
      exact Finset.mem_image.mp this
    obtain ⟨e0, _, he0⟩ := hmem 0 (by omega)
    obtain ⟨e1, _, he1⟩ := hmem (k - 1) (by omega)
    have h1 := ZMod.val_lt e1
    have ha : 1 ≤ a := by simp at he0; omega
    have hdp : d < p := by
      have : (k - 1) * d ≥ d := Nat.le_mul_of_pos_left d (by omega)
      omega
    apply hE
    refine ⟨((a - 1 : ℕ) : ZMod p), (d : ZMod p), ?_, ?_⟩
    · intro h0
      rw [ZMod.natCast_eq_zero_iff] at h0
      exact absurd (Nat.le_of_dvd hd h0) (by omega)
    · intro i hi
      obtain ⟨e, he, hev⟩ := hmem i hi
      have : e = ((a - 1 + i * d : ℕ) : ZMod p) := by
        rw [← ZMod.natCast_zmod_val e]
        congr 1
        omega
      rw [this] at he
      simpa [Nat.cast_add, Nat.cast_mul] using he
  rw [← hcard]
  exact le_r k p S hsub hfree

end OMA.S39E

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R2_H1_R2_H2_R1.H1 := by
  intro k p hk hp E hE
  exact OMA.S39E.main k p hk hp E hE
