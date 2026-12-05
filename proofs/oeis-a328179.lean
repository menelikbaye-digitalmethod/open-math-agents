import OMAStatements.S_oeis_a328179
import Mathlib

open OMA.S_oeis_a328179 Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a328179.main := fun g => by
  have M (n : ℕ) : ∃ s, Covers n s ∧ s.card = a n :=
    Nat.sInf_mem (s := {k | ∃ t, Covers n t ∧ t.card = k}) ⟨_, (range (2 * n + 1)).filter Nat.Prime, ⟨fun p hp => (mem_filter.1 hp).2, fun m hm hb he => by
      obtain ⟨p, q, hp, hq, h⟩ := g m hm he
      exact ⟨p, mem_filter.2 ⟨mem_range.2 (by omega), hp⟩, q, mem_filter.2 ⟨mem_range.2 (by omega), hq⟩, h⟩⟩, rfl⟩
  refine ⟨fun n hn => ?_, fun n _ => ?_⟩
  · obtain ⟨s, hs, h⟩ := M n
    obtain ⟨p, hp, -⟩ := hs.2 4 le_rfl (by omega) ⟨2, rfl⟩
    exact h ▸ card_pos.2 ⟨p, hp⟩
  · obtain ⟨s, hs, h⟩ := M (n + 1)
    exact Nat.sInf_le ⟨s, ⟨hs.1, fun m a b c => hs.2 m a (by omega) c⟩, h⟩
