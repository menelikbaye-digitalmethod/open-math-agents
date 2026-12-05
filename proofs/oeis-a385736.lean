import OMAStatements.S_oeis_a385736
import Mathlib.Tactic

open OMA.S_oeis_a385736

/- Small perimeters are checked over bounded triples. Above them, three polynomial
families, one in each residue class modulo three, supply the triangles. -/

theorem OMA.solution : type_of% @OMA.S_oeis_a385736.main := by
  have ht (n : ℕ) : 2 * triangular n = n * (n + 1) := by
    unfold triangular
    induction n with
    | zero => rfl
    | succ n ih => rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.mul_add, ih]; ring
  have bound (n : ℕ) (he : exceptional (triangular n)) : n ≤ 10 := by
    have hn := ht n
    have : triangular n ≤ 55 := by rcases he with h | h | h | h | h | h <;> omega
    nlinarith
  have small : ∀ n : Fin 11, ¬ exceptional (triangular n) →
      ∃ i j k : Fin 7, fits (triangular n) i j k := by unfold exceptional fits triangular; decide
  have impossible : ∀ n : Fin 11, exceptional (triangular n) →
      ∀ i j k : Fin 7, ¬ fits (triangular n) i j k := by unfold exceptional fits triangular; decide
  intro n
  constructor
  · intro hn
    by_contra he
    apply hn
    by_cases hsmall : n ≤ 10
    · obtain ⟨i, j, k, h⟩ := small ⟨n, by omega⟩ he
      exact ⟨i, j, k, h⟩
    · obtain ⟨k, h⟩ : ∃ k, n = 3 * k + 11 ∨ n = 3 * k + 12 ∨ n = 3 * k + 13 :=
        ⟨(n - 11) / 3, by omega⟩
      rcases h with rfl | rfl | rfl
      · refine ⟨2 * k + 7, 2 * k + 7, k + 4, ?_⟩
        have := ht (2 * k + 7); have := ht (k + 4); have := ht (3 * k + 11)
        unfold fits; constructor; nlinarith
        constructor; nlinarith
        constructor <;> nlinarith
      · refine ⟨2 * k + 8, 2 * k + 8, k + 3, ?_⟩
        have := ht (2 * k + 8); have := ht (k + 3); have := ht (3 * k + 12)
        unfold fits; constructor; nlinarith
        constructor; nlinarith
        constructor <;> nlinarith
      · refine ⟨2 * k + 8, 2 * k + 9, k + 4, ?_⟩
        have := ht (2 * k + 8); have := ht (2 * k + 9)
        have := ht (k + 4); have := ht (3 * k + 13)
        unfold fits; constructor; nlinarith
        constructor; nlinarith
        constructor <;> nlinarith
  · intro he ⟨i, j, k, h⟩
    have hn := bound n he
    have hp : triangular n ≤ 55 := by
      have := ht n; nlinarith
    obtain ⟨hs, hk, hj, hi⟩ := h
    have hib : i < 7 := by have := ht i; nlinarith
    have hjb : j < 7 := by have := ht j; nlinarith
    have hkb : k < 7 := by have := ht k; nlinarith
    exact impossible ⟨n, by omega⟩ he ⟨i, hib⟩ ⟨j, hjb⟩ ⟨k, hkb⟩ ⟨hs, hk, hj, hi⟩
