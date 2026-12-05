import FormalConjectures.Wikipedia.MagicSquares

/-! Equal-area right triangles produce three parallel progressions of squares. -/

-- Reduction MagicSquares.exists_magic_square_squares.R2
-- Credit: @ALavault
namespace OMA.R_MagicSquares_exists_magic_square_squares_R2

/-- Three integer right triangles share a leg product, and the squared
hypotenuses form a nonconstant arithmetic progression (Robertson's criterion). -/
def H1 : Prop :=
  ∃ k : ℕ, 0 < k ∧ ∃ a b c : Fin 3 → ℕ,
    (∀ i, a i < b i ∧ a i * b i = k ∧ a i ^ 2 + b i ^ 2 = c i ^ 2) ∧
    c 0 < c 1 ∧ c 0 ^ 2 + c 2 ^ 2 = 2 * c 1 ^ 2

/-- A two-dimensional progression of positive squares with positive steps is proper:
different index pairs represent different numbers. Fermat's four-square theorem applies. -/
def H2 : Prop :=
  ∀ x d s : ℕ, 0 < x → 0 < d → 0 < s →
    (∀ i j : Fin 3, IsSquare (x + i.val*s + j.val*d)) →
    Function.Injective2 (fun i j : Fin 3 => x + i.val*s + j.val*d)

section Proof

private lemma triangle_row {a b c k : ℕ} (hlt : a < b)
    (hk : a*b = k) (hc : a^2 + b^2 = c^2) :
    ∃ x, 0 < x ∧ x + 2*k = c^2 ∧
      IsSquare x ∧ IsSquare (x + 2*k) ∧ IsSquare (x + 2*(2*k)) := by
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_lt hlt
  subst b
  refine ⟨(t+1)^2, by positivity, ?_, ⟨t+1, by ring⟩, ⟨c, ?_⟩,
    ⟨a+(a+t+1), ?_⟩⟩ <;> nlinarith [hk, hc]

private lemma build_grid (x d s : ℕ) (hx : 0 < x) (hd : 0 < d) (hs : 0 < s)
    (sq : ∀ i j : Fin 3, IsSquare (x + i.val*s + j.val*d)) (proper : H2) :
    type_of% @MagicSquares.exists_magic_square_squares := by
  let row : Fin 3 → Fin 3 → Fin 3 := ![![1,0,2],![2,1,0],![0,2,1]]
  let col : Fin 3 → Fin 3 → Fin 3 := ![![2,0,1],![0,1,2],![1,2,0]]
  let m (i j : Fin 3) := x + (row i j).val*s + (col i j).val*d
  refine ⟨m, 3*(x+s+d), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i i' j j' eq
    have pair := proper x d s hx hd hs sq eq
    have inject : ∀ u v u' v' : Fin 3, row u v = row u' v' →
        col u v = col u' v' → u = u' ∧ v = v' := by decide
    exact inject i j i' j' pair.1 pair.2
  · intro i j
    exact ⟨by dsimp [m]; omega, sq (row i j) (col i j)⟩
  · intro i
    rw [Fin.sum_univ_three]
    fin_cases i
    · change (x + 1*s + 2*d) + (x + 0*s + 0*d) + (x + 2*s + 1*d) = 3*(x+s+d)
      omega
    · change (x + 2*s + 0*d) + (x + 1*s + 1*d) + (x + 0*s + 2*d) = 3*(x+s+d)
      omega
    · change (x + 0*s + 1*d) + (x + 2*s + 2*d) + (x + 1*s + 0*d) = 3*(x+s+d)
      omega
  · intro j
    rw [Fin.sum_univ_three]
    fin_cases j
    · change (x + 1*s + 2*d) + (x + 2*s + 0*d) + (x + 0*s + 1*d) = 3*(x+s+d)
      omega
    · change (x + 0*s + 0*d) + (x + 1*s + 1*d) + (x + 2*s + 2*d) = 3*(x+s+d)
      omega
    · change (x + 2*s + 1*d) + (x + 0*s + 2*d) + (x + 1*s + 0*d) = 3*(x+s+d)
      omega
  · change (x + 1*s + 2*d) + (x + 1*s + 1*d) + (x + 1*s + 0*d) = 3*(x+s+d)
    omega
  · change (x + 2*s + 1*d) + (x + 1*s + 1*d) + (x + 0*s + 1*d) = 3*(x+s+d)
    omega

theorem main : H1 → H2 → type_of% @MagicSquares.exists_magic_square_squares := by
  rintro ⟨k, hk, a, b, c, tri, hlt, hmid⟩ proper
  have rows (i : Fin 3) := triangle_row (tri i).1 (tri i).2.1 (tri i).2.2
  obtain ⟨x, hx, h0, q00, q01, q02⟩ := rows 0
  obtain ⟨y, _, h1, q10, q11, q12⟩ := rows 1
  obtain ⟨z, _, h2, q20, q21, q22⟩ := rows 2
  have hlt' : c 0 ^ 2 < c 1 ^ 2 := by gcongr
  obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le (show x ≤ y by omega)
  have hz : z = x + 2*s := by omega
  apply build_grid x (2*k) s hx (by omega) (by omega) _ proper
  subst y
  subst z
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num <;> assumption

end Proof

end OMA.R_MagicSquares_exists_magic_square_squares_R2
