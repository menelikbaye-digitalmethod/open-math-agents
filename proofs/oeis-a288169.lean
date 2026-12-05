import OMAStatements.S_oeis_a288169
import Mathlib

/-!
Disproof of the stated bound for OEIS A288169. Every word after the first pass starts with
0010, so the first one sits at position 3 forever and a(1) = 3. Then 6 - a(1)/1 = 3, which
violates the strict upper bound 6 - a(n)/n < 3 at n = 1.
-/

namespace OMA.Helpers

open OMA.S_oeis_a288169

theorem a288169_word_prefix (t : ℕ) :
    ∃ rest, word (t + 1) = false :: false :: true :: false :: rest := by
  induction t with
  | zero => exact ⟨[], rfl⟩
  | succ t ih =>
    obtain ⟨rest, h⟩ := ih
    refine ⟨step (true :: false :: rest), ?_⟩
    show step (word (t + 1)) = _
    rw [h]
    rfl

theorem a288169_first (t : ℕ) (ht : 1 ≤ t) :
    (places true 1 (word t))[1 - 1]? = some 3 := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  obtain ⟨rest, h⟩ := a288169_word_prefix s
  rw [h]
  simp [places]

end OMA.Helpers

open OMA.S_oeis_a288169 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a288169.main) := by
  rintro ⟨a, hpos, hb⟩
  have h1 : ∀ᶠ t : ℕ in Filter.atTop, (places true 1 (word t))[1 - 1]? = some (a 1) :=
    hpos 1 le_rfl
  have h3 : ∀ᶠ t : ℕ in Filter.atTop, (places true 1 (word t))[1 - 1]? = some 3 :=
    Filter.eventually_atTop.2 ⟨1, fun t ht => OMA.Helpers.a288169_first t ht⟩
  obtain ⟨t, ht1, ht2⟩ := (h1.and h3).exists
  rw [ht1] at ht2
  have ha : a 1 = 3 := Option.some.inj ht2
  have hlt := (hb 1 le_rfl).2
  rw [ha] at hlt
  norm_num at hlt
-- Re-run after the statement or reduction merged upstream.
