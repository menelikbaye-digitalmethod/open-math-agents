import OMAReductions.R_Erdos1093_erdos_1093_parts_i_R1

-- Credit: @sntntHb

open Finset in
theorem OMA.solution : OMA.R_Erdos1093_erdos_1093_parts_i_R1.H1 := by
  intro h hf
  obtain ⟨B, hB⟩ := (hf.image fun x : ℕ × ℕ => x.1 + x.2).bddAbove
  obtain ⟨k, n, j, hBk, _, h2k, hj, h1, h2, h3⟩ := h (B + 1)
  have hd : Erdos1093.deficiency n k = 1 := by
    rw [Erdos1093.deficiency, card_eq_one]
    exact ⟨j, ext fun i => by
      simp only [mem_filter, mem_range, mem_singleton, Nat.mem_smoothNumbers']
      exact ⟨fun ⟨hi, hs⟩ => by_contra fun hn => by
          obtain ⟨p, hp, _, hpd⟩ := h2 i hi hn; have := hs p hp hpd; omega,
        fun e => e ▸ ⟨hj, fun p hp hpd => by have := h1 p hp hpd; omega⟩⟩⟩
  have : (k, n).1 + (k, n).2 ≤ B := hB ⟨(k, n), ⟨h2k, hd, h3⟩, rfl⟩
  dsimp at this; omega
