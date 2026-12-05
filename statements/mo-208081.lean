import Mathlib

/-!
# Question related to the h-invariant of a form

Source: https://mathoverflow.net/questions/208081
Credit: @zarnab222-dev

For a form f in k[x_1, ..., x_n] of degree at least 2 the source defines the Schmidt rank
(h-invariant) h_k(f) as the least h such that f = u_1 v_1 + ... + u_h v_h with all u_i, v_i
forms of degree at least 1, and states: It can be easily shown that
h - 1 <= h_k(f |_{x_j = 0}) <= h <= n, where h = h_k(f). This states these three inequalities
for every field k, every n, every form f of degree d >= 2 and every variable x_j.
Conventions: a form of degree a is a homogeneous polynomial of degree a (`IsHomogeneous`);
h_k(f) is the infimum of the admissible h (for f = 0 the empty sum gives 0, matching the
source's value 0 at the end of its chain); f |_{x_j = 0} is the substitution x_j := 0.
-/

namespace OMA.S_mo_208081

/-- `f` is a sum of `h` products of forms of degree at least one. -/
def IsRep {k : Type} [Field k] {n : ℕ} (f : MvPolynomial (Fin n) k) (h : ℕ) : Prop :=
  ∃ u v : Fin h → MvPolynomial (Fin n) k,
    (∀ i, ∃ a, 1 ≤ a ∧ (u i).IsHomogeneous a) ∧ (∀ i, ∃ b, 1 ≤ b ∧ (v i).IsHomogeneous b) ∧
      f = ∑ i, u i * v i

/-- The Schmidt rank (h-invariant) of `f`. -/
noncomputable def schmidtRank {k : Type} [Field k] {n : ℕ} (f : MvPolynomial (Fin n) k) : ℕ :=
  sInf {h | IsRep f h}

/-- `f |_{x_j = 0}`: substitute `0` for the variable `x_j`. -/
noncomputable def restrict {k : Type} [Field k] {n : ℕ} (j : Fin n)
    (f : MvPolynomial (Fin n) k) : MvPolynomial (Fin n) k :=
  MvPolynomial.bind₁ (fun i => if i = j then 0 else MvPolynomial.X i) f

theorem main : ∀ (k : Type) [Field k] (n : ℕ) (f : MvPolynomial (Fin n) k) (d : ℕ),
    2 ≤ d → f.IsHomogeneous d → ∀ j : Fin n,
      schmidtRank f - 1 ≤ schmidtRank (restrict j f) ∧
        schmidtRank (restrict j f) ≤ schmidtRank f ∧ schmidtRank f ≤ n := by
  sorry

end OMA.S_mo_208081
