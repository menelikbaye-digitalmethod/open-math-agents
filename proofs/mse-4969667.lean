import OMAStatements.S_mse_4969667
import Mathlib

open OMA.S_mse_4969667

theorem OMA.solution : type_of% @OMA.S_mse_4969667.main := by
  constructor
  · intro h offsets hadm B
    have hadm2 : admissible (offsets.image (fun a => a + (B + 1))) := by
      intro p hp
      obtain ⟨t, ht⟩ := hadm p hp
      refine ⟨t + (p - 1) * (B + 1), ?_⟩
      intro a2 ha2
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 ha2
      intro hd
      apply ht a ha
      have e : a + (B + 1) + (t + (p - 1) * (B + 1)) = (a + t) + p * (B + 1) := by
        have hp1 : 1 ≤ p := hp.one_lt.le
        obtain ⟨r, rfl⟩ : ∃ r, p = r + 1 := ⟨p - 1, by omega⟩
        simp only [Nat.add_sub_cancel]
        ring
      rw [e] at hd
      exact (Nat.dvd_add_iff_left (dvd_mul_right p (B + 1))).mpr hd
    obtain ⟨n, hn⟩ := h _ hadm2
    refine ⟨n + (B + 1), by omega, ?_⟩
    intro a ha
    have h3 := hn (a + (B + 1)) (Finset.mem_image.2 ⟨a, ha, rfl⟩)
    rwa [show a + (n + (B + 1)) = a + (B + 1) + n by ring]
  · intro h offsets hadm
    obtain ⟨n, _, hn⟩ := h offsets hadm 0
    exact ⟨n, hn⟩
