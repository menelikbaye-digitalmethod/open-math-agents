import OMAReductions.R_CernyConjecture_cerny_conjecture_R2_H1_R1
import Mathlib

/-!
# Iteration step of Kari's argument

Credit: @mht77

Kari (2003) proved the Černý bound for Eulerian automata; this is a known result, and this file
proves the iteration step of the averaging argument as presented by Steinberg (2010).

Fix a state `z` (an automaton with a reset word has one). For a word `w` let `S w` be the
states that `w` sends to `z`. By induction on `k ≤ n - 1` there is a word of length at most
`k (n - 1)` with `|S w| ≥ k + 1`: if `S w` is not everything, an expanding word `u` for it gives
`S (u ++ w) = (S w) u⁻¹`, which is strictly larger. At `k = n - 1` the set `S w` is everything,
so `w` is a reset word of length at most `(n - 1)^2`.
-/

namespace OMA.CernyIteration

theorem grow {α σ : Type} [Fintype σ] (M : DFA α σ)
    (expand : ∀ S : Set σ, S.Nonempty → S ≠ Set.univ →
      ∃ w : List α, w.length ≤ Fintype.card σ - 1 ∧
        Nat.card S < Nat.card {q : σ // M.evalFrom q w ∈ S})
    (z : σ) (k : ℕ) (hk : k ≤ Fintype.card σ - 1) :
    ∃ w : List α, w.length ≤ k * (Fintype.card σ - 1) ∧
      k + 1 ≤ Nat.card {q : σ // M.evalFrom q w = z} := by
  classical
  induction k with
  | zero =>
    refine ⟨[], by simp, ?_⟩
    have : Nonempty {q : σ // M.evalFrom q [] = z} := ⟨⟨z, rfl⟩⟩
    simp only [DFA.evalFrom_nil, zero_add]
    exact (Nat.card_pos (α := {q : σ // M.evalFrom q [] = z}))
  | succ k ih =>
    obtain ⟨w, hlen, hcard⟩ := ih (by omega)
    by_cases full : ∀ q, M.evalFrom q w = z
    · refine ⟨w, le_trans hlen (Nat.mul_le_mul_right _ (Nat.le_succ k)), ?_⟩
      have e : Nat.card {q : σ // M.evalFrom q w = z} = Fintype.card σ := by
        rw [Nat.card_congr (Equiv.subtypeUnivEquiv full), Nat.card_eq_fintype_card]
      rw [e]
      omega
    · push Not at full
      obtain ⟨x, hx⟩ := full
      let S : Set σ := {q | M.evalFrom q w = z}
      have hne : S.Nonempty := by
        have : 0 < Nat.card {q : σ // M.evalFrom q w = z} := by omega
        obtain ⟨⟨q, hq⟩⟩ := Nat.card_pos_iff.mp this |>.1
        exact ⟨q, hq⟩
      have hnu : S ≠ Set.univ := fun h => hx (by
        have : x ∈ S := h ▸ Set.mem_univ x
        exact this)
      obtain ⟨u, hu, hlt⟩ := expand S hne hnu
      refine ⟨u ++ w, ?_, ?_⟩
      · rw [List.length_append]
        calc u.length + w.length ≤ (Fintype.card σ - 1) + k * (Fintype.card σ - 1) :=
              Nat.add_le_add hu hlen
          _ = (k + 1) * (Fintype.card σ - 1) := by ring
      · have e : Nat.card {q : σ // M.evalFrom q u ∈ S} =
            Nat.card {q : σ // M.evalFrom q (u ++ w) = z} := by
          apply Nat.card_congr
          apply Equiv.subtypeEquivRight
          intro q
          simp [S, DFA.evalFrom_of_append]
        have e2 : Nat.card S = Nat.card {q : σ // M.evalFrom q w = z} := rfl
        omega

end OMA.CernyIteration

theorem OMA.solution : OMA.R_CernyConjecture_cerny_conjecture_R2_H1_R1.H2 := by
  intro α σ _ M sync expand
  classical
  obtain ⟨r, z, _⟩ := sync
  obtain ⟨w, hlen, hcard⟩ := OMA.CernyIteration.grow M expand z (Fintype.card σ - 1) le_rfl
  refine ⟨w, ⟨z, ?_⟩, by simpa [sq] using hlen⟩
  by_contra h
  push Not at h
  obtain ⟨x, hx⟩ := h
  have hlt : Fintype.card {q : σ // M.evalFrom q w = z} < Fintype.card σ :=
    Fintype.card_subtype_lt (p := fun q => M.evalFrom q w = z) hx
  rw [Nat.card_eq_fintype_card] at hcard
  have : 0 < Fintype.card σ := Fintype.card_pos_iff.mpr ⟨z⟩
  omega
