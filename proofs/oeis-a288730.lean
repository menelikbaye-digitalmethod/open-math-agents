import OMAStatements.S_oeis_a288730
import Mathlib

namespace OMA.S_oeis_a288730
open Filter Topology

theorem places_append (b : Bool) (P r : List Bool) (s : ℕ) :
    places b s (P ++ r) = places b s P ++ places b (s + P.length) r := by
  induction P generalizing s with
  | nil => simp [places]
  | cons c cs ih =>
    simp only [places, List.cons_append, List.length_cons]
    split_ifs
    · rw [ih]; simp [Nat.add_assoc, Nat.add_comm 1]
    · rw [ih]; simp [Nat.add_assoc, Nat.add_comm 1]

theorem h0 (r : List Bool) : ∃ r', step ([false, false] ++ r) = [true, false, false, false] ++ r' := by
  rcases r with _ | ⟨a, _ | ⟨b, _ | ⟨c, r⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;> (try cases c) <;>
    first | exact ⟨_, rfl⟩ | exact ⟨_, by simp [step]⟩

theorem h1 (r : List Bool) : ∃ r', step ([true, false, false, false] ++ r) =
    [false, true, true, false, false, false] ++ r' := by
  rcases r with _ | ⟨a, _ | ⟨b, _ | ⟨c, r⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;> (try cases c) <;>
    first | exact ⟨_, rfl⟩ | exact ⟨_, by simp [step]⟩

theorem h2 (r : List Bool) : ∃ r', step ([false, true, true, false, false, false] ++ r) =
    [false, true, false, true, true, false, false, false] ++ r' := by
  rcases r with _ | ⟨a, _ | ⟨b, _ | ⟨c, r⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;> (try cases c) <;>
    first | exact ⟨_, rfl⟩ | exact ⟨_, by simp [step]⟩

theorem h3 (r : List Bool) : ∃ r', step ([false, true, false, true, true, false, false, false] ++ r) =
    [false, false] ++ ([true, true, false, true, true, false, false, false] ++ r') := by
  rcases r with _ | ⟨a, _ | ⟨b, _ | ⟨c, r⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;> (try cases c) <;>
    first | exact ⟨_, rfl⟩ | exact ⟨_, by simp [step]⟩

theorem stable (t : ℕ) : ∃ r, word (4 * t) = [false, false] ++ r := by
  induction t with
  | zero => exact ⟨[], rfl⟩
  | succ t ih =>
    obtain ⟨r, hr⟩ := ih
    obtain ⟨r0, e0⟩ := h0 r
    obtain ⟨r1, e1⟩ := h1 r0
    obtain ⟨r2, e2⟩ := h2 r1
    obtain ⟨r3, e3⟩ := h3 r2
    refine ⟨[true, true, false, true, true, false, false, false] ++ r3, ?_⟩
    show step (step (step (step (word (4 * t))))) = _
    rw [hr, e0, e1, e2, e3]

end OMA.S_oeis_a288730

open Filter Topology in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a288730.main) := by
  rintro ⟨a, h1, h2, h3⟩
  have hn := h1 1 (by norm_num)
  have hs : ∀ᶠ t : ℕ in atTop,
      (OMA.S_oeis_a288730.places false 1 (OMA.S_oeis_a288730.word (4 * t)))[1 - 1]? = some 1 := by
    filter_upwards with t
    obtain ⟨r, hr⟩ := OMA.S_oeis_a288730.stable t
    rw [hr, OMA.S_oeis_a288730.places_append, List.getElem?_append_left (by decide)]
    decide +kernel
  obtain ⟨t, h, h'⟩ := (hn.and hs).exists
  rw [h] at h'
  have hap : a 1 = 1 := Option.some.inj h'
  have := h3 1 (by norm_num)
  rw [hap] at this
  norm_num at this
