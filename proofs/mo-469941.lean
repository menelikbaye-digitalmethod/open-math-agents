import OMAStatements.S_mo_469941
import Mathlib

/-- The primes below 200 that are `1 (mod 3)`. -/
theorem OMA.primes469941 (p : ℕ) (hp : p.Prime) (h200 : p < 200) (h3 : p % 3 = 1) :
    p ∈ [7, 13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181, 193, 199] := by
  interval_cases p <;> (try decide) <;> (try norm_num at h3) <;> (try norm_num at hp)

set_option maxRecDepth 100000 in
theorem OMA.table469941 :
    ∀ p ∈ [7, 13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181, 193, 199],
      ∀ L < 29, ∀ M < 6, L ^ 2 + 27 * M ^ 2 = 4 * p →
        ((∃ x < p, x ^ 3 % p = 3 % p) ↔ M % 3 = 0) := by
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_469941.main := by
  intro p hp h200 h3 L M hLM
  have hL : L < 29 := by
    by_contra h
    push_neg at h
    nlinarith [h, hLM, h200]
  have hM : M < 6 := by
    by_contra h
    push_neg at h
    nlinarith [h, hLM, h200]
  have key := OMA.table469941 p (OMA.primes469941 p hp h200 h3) L hL M hM hLM
  have hdiv : 3 ∣ M ↔ M % 3 = 0 := by omega
  rw [hdiv, ← key]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x % p, Nat.mod_lt _ hp.pos, by rw [← Nat.pow_mod]; exact hx⟩
  · rintro ⟨x, -, hx⟩
    exact ⟨x, hx⟩
