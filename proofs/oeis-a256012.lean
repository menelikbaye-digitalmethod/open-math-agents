import OMAStatements.S_oeis_a256012

-- Builds on the AlphaProof Nexus construction documented on OEIS and
-- the Lean proofs by @ceejcake (#25436) and @nikkkitp (#48682).

namespace OMA.P_oeis_a256012

theorem ns (d : ℕ) {k : ℕ} (hk : d * d ∣ k) (hd : 2 ≤ d := by norm_num) : ¬Squarefree k :=
  fun h => by have := Nat.isUnit_iff.1 (h d hk); omega

theorem w {n : ℕ} (x y : ℕ) (hx : ¬Squarefree x) (hy : ¬Squarefree y) (hxy : x ≠ y := by omega)
    (h1 : 0 < x := by omega) (h2 : 0 < y := by omega) (hs : x + y = n := by omega) :
    0 < OMA.S_oeis_a256012.a n :=
  Finset.card_pos.2 ⟨{x, y}, by simp [Finset.insert_subset_iff, Finset.sum_pair hxy, hx, hy, hs] <;> omega⟩

end OMA.P_oeis_a256012

open OMA.P_oeis_a256012 in
theorem OMA.solution : type_of% @OMA.S_oeis_a256012.main := by
  intro n hn
  by_cases h : n % 4 = 0
  · exact w 4 (n - 4) (ns 2 (by norm_num)) (ns 2 (by omega))
  by_cases h27 : n = 27
  · subst n
    exact w 9 18 (ns 3 (by norm_num)) (ns 3 (by norm_num))
  exact w (9 * (n % 4)) (n - 9 * (n % 4))
    (ns 3 (dvd_mul_right 9 _)) (ns 2 (by omega))
