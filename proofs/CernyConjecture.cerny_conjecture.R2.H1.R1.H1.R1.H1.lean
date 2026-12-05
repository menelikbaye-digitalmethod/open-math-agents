import OMAReductions.R_CernyConjecture_cerny_conjecture_R2_H1_R1_H1_R1
import Mathlib

/-!
# Chain lemma for the averaging argument

Credit: @mht77

Kari (2003) proved the Černý bound for Eulerian automata; this is a known result. This file
proves the ascending chain lemma of the averaging argument as presented by Steinberg (2010), in
dual form.

Let `L m` be the space of `f : σ → ℚ` with `∑ q, f (q w) = 0` for every word of length `< m`.
These spaces decrease, and `f ∈ L (m + 1)` exactly when `∑ q, f q = 0` and `f ∘ a ∈ L m` for every
letter `a`, so once two consecutive spaces agree the chain is constant from there on. Before that
each step lowers the dimension, so by `m = n` either the chain has stopped or `L n = 0`.
-/

namespace OMA.CernyChain

variable {α σ : Type} [Fintype σ] (M : DFA α σ)

/-- Functions whose pairing with `[Q] w` vanishes for every word `w` shorter than `m`. -/
def L (m : ℕ) : Submodule ℚ (σ → ℚ) where
  carrier := {f | ∀ w : List α, w.length < m → ∑ q, f (M.evalFrom q w) = 0}
  zero_mem' := by
    intro w _
    simp
  add_mem' := by
    intro f g hf hg w hw
    simp [Finset.sum_add_distrib, hf w hw, hg w hw]
  smul_mem' := by
    intro c f hf w hw
    simp [← Finset.mul_sum, hf w hw]

theorem mem_L (f : σ → ℚ) (m : ℕ) :
    f ∈ L M m ↔ ∀ w : List α, w.length < m → ∑ q, f (M.evalFrom q w) = 0 := Iff.rfl

theorem mem_succ (f : σ → ℚ) (m : ℕ) :
    f ∈ L M (m + 1) ↔ (∑ q, f q = 0) ∧ ∀ a : α, (fun p => f (M.step p a)) ∈ L M m := by
  simp only [mem_L]
  constructor
  · intro h
    refine ⟨by simpa using h [] (by simp), fun a w hw => ?_⟩
    have := h (w ++ [a]) (by simp; omega)
    simpa [DFA.evalFrom_append_singleton] using this
  · rintro ⟨h0, h⟩ w hw
    rcases List.eq_nil_or_concat' w with rfl | ⟨v, a, rfl⟩
    · simpa using h0
    · have := h a v (by simp at hw; omega)
      simpa [DFA.evalFrom_append_singleton] using this

theorem anti (m : ℕ) : L M (m + 1) ≤ L M m :=
  fun _ hf w hw => hf w (by omega)

theorem stable (j : ℕ) (h : L M (j + 1) = L M j) : L M (j + 1 + 1) = L M (j + 1) := by
  ext f
  rw [mem_succ M f (j + 1), mem_succ M f j, h]

theorem stable_from (j : ℕ) (h : L M (j + 1) = L M j) : ∀ k, L M (j + k) = L M j := by
  have step : ∀ k, L M (j + k + 1) = L M (j + k) := by
    intro k
    induction k with
    | zero => simpa using h
    | succ k ih => exact stable M (j + k) ih
  intro k
  induction k with
  | zero => rfl
  | succ k ih => rw [← add_assoc, step k, ih]

theorem dim (m : ℕ) :
    (∃ j < m, L M (j + 1) = L M j) ∨ Module.finrank ℚ (L M m) + m ≤ Fintype.card σ := by
  induction m with
  | zero =>
    right
    have := Submodule.finrank_le (L M 0)
    rw [Module.finrank_fintype_fun_eq_card] at this
    omega
  | succ m ih =>
    rcases ih with ⟨j, hj, h⟩ | h
    · exact Or.inl ⟨j, by omega, h⟩
    · by_cases e : L M (m + 1) = L M m
      · exact Or.inl ⟨m, by omega, e⟩
      · right
        have lt : L M (m + 1) < L M m := lt_of_le_of_ne (anti M m) e
        have := Submodule.finrank_lt_finrank_of_lt lt
        omega

end OMA.CernyChain

open OMA.CernyChain in
theorem OMA.solution : OMA.R_CernyConjecture_cerny_conjecture_R2_H1_R1_H1_R1.H1 := by
  intro α σ _ M f hf w
  classical
  rcases Nat.eq_zero_or_pos (Fintype.card σ) with h0 | hpos
  · have : IsEmpty σ := Fintype.card_eq_zero_iff.mp h0
    simp
  · have hn : f ∈ L M (Fintype.card σ) := fun v hv => hf v (by omega)
    rcases dim M (Fintype.card σ) with ⟨j, hj, h⟩ | h
    · have all := stable_from M j h
      have e1 : L M (Fintype.card σ) = L M j := by
        have := all (Fintype.card σ - j)
        rwa [show j + (Fintype.card σ - j) = Fintype.card σ by omega] at this
      have e2 := all (Fintype.card σ + w.length + 1 - j)
      rw [show j + (Fintype.card σ + w.length + 1 - j) = Fintype.card σ + w.length + 1 by
        omega] at e2
      have hk : f ∈ L M (Fintype.card σ + w.length + 1) := by
        rw [e2, ← e1]
        exact hn
      exact hk w (by omega)
    · have z : Module.finrank ℚ (L M (Fintype.card σ)) = 0 := by omega
      have bot := Submodule.finrank_eq_zero.mp z
      have hf0 : f = 0 := by
        have : f ∈ (⊥ : Submodule ℚ (σ → ℚ)) := bot ▸ hn
        exact (Submodule.mem_bot ℚ).mp this
      subst hf0
      simp
