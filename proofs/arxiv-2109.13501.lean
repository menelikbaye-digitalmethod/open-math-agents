import OMAStatements.S_arxiv_2109_13501
import Mathlib

-- Conjugating x_2 by the double commutator w = [[x_0, x_1], [x_0, x_1^-1]] is a nontrivial
-- automorphism of the free group, but on coordinates each letter acts by an affine map
-- z -> t^(+-1) z + (1 - t^(+-1)) x_j, and these generate a metabelian group: commutators are
-- translations, which commute, so the sixteen moves act trivially on coordinates.

namespace OMA.Proof_arxiv_2109_13501

open OMA.S_arxiv_2109_13501

/-- The sixteen conjugation moves on coordinate `c` by the double commutator in `p` and `q`. -/
def word {n : ℕ} (p q c : Fin n) : List (Move n) :=
  [.conj c p true, .conj c q true, .conj c p false, .conj c q false,
   .conj c p true, .conj c q false, .conj c p false, .conj c q true,
   .conj c q true, .conj c p true, .conj c q false, .conj c p false,
   .conj c q false, .conj c p true, .conj c q true, .conj c p false]

theorem coords {n : ℕ} (p q c : Fin n) (hp : p ≠ c) (hq : q ≠ c) (x : Fin n → R) :
    (word p q c).foldr onCoordinates x = x := by
  have hab : (LaurentPolynomial.T 1 : R) * LaurentPolynomial.T (-1) = 1 := by
    rw [← LaurentPolynomial.T_add]; simp
  set a : R := LaurentPolynomial.T 1
  set b : R := LaurentPolynomial.T (-1)
  funext k
  by_cases hk : k = c
  · rw [hk]
    simp only [word, List.foldr, onCoordinates, if_pos, hp, hq, if_false,
      Bool.false_eq_true]
    linear_combination (1*(x c) + -1*(x p) + -1*a*(x q) + 1*a*(x p) + 1*a*b*(x c) + -1*a*b*(x p) + 1*a^2*(x q) + -1*a^2*(x p) + -2*a^2*b*(x q) + 2*a^2*b*(x p) + 1*a^2*b^2*(x c) + 1*a^2*b^2*(x q) + -2*a^2*b^2*(x p) + 1*a^3*b*(x q) + -1*a^3*b*(x p) + -3*a^3*b^2*(x q) + 3*a^3*b^2*(x p) + 1*a^3*b^3*(x c) + 2*a^3*b^3*(x q) + -3*a^3*b^3*(x p) + -1*a^3*b^4*(x q) + 1*a^3*b^4*(x p) + 1*a^4*b^2*(x q) + -1*a^4*b^2*(x p) + -3*a^4*b^3*(x q) + 3*a^4*b^3*(x p) + 1*a^4*b^4*(x c) + 2*a^4*b^4*(x q) + -3*a^4*b^4*(x p) + -1*a^4*b^5*(x q) + 1*a^4*b^5*(x p) + 1*a^5*b^3*(x q) + -1*a^5*b^3*(x p) + -2*a^5*b^4*(x q) + 2*a^5*b^4*(x p) + 1*a^5*b^5*(x c) + 2*a^5*b^5*(x q) + -3*a^5*b^5*(x p) + -1*a^5*b^6*(x q) + 1*a^5*b^6*(x p) + -1*a^6*b^5*(x q) + 1*a^6*b^5*(x p) + 1*a^6*b^6*(x c) + 1*a^6*b^6*(x q) + -2*a^6*b^6*(x p) + -1*a^7*b^6*(x q) + 1*a^7*b^6*(x p) + 1*a^7*b^7*(x c) + -1*a^7*b^7*(x p)) * hab
  · simp [word, List.foldr, onCoordinates, hk]

theorem notFaithful {n : ℕ} (p q c : Fin n) (hp : p ≠ c) (hq : q ≠ c)
    (hw : (word p q c).foldr onBasis FreeGroup.of c ≠ FreeGroup.of c) : ¬ faithful n := by
  intro h
  have e := h (word p q c) [] (fun x i j => by simp only [coords p q c hp hq x, List.foldr_nil])
  exact hw (congrFun e c)

theorem main_proof : ¬ faithful 3 ∧ ¬ faithful 4 :=
  ⟨notFaithful 0 1 2 (by decide) (by decide) (by decide),
    notFaithful 0 1 2 (by decide) (by decide) (by decide)⟩

end OMA.Proof_arxiv_2109_13501

open OMA.Proof_arxiv_2109_13501 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2109_13501.main := main_proof
