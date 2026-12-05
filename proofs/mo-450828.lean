import OMAStatements.S_mo_450828

/-!
Disproof of the affirmative claim `main` of mo-450828 (is `(g, δ)` necessarily a Lie bialgebra when
`(g, δ + ad r)` is one?): a counterexample in dimension 3, with 0-based indices.

* `g = span (e_0, e_1, e_2)` with `[e_0, e_1] = e_1` and `e_2` central (`aff(1) ⊕ ℝ`);
* `r = e_0 ∧ e_1`, for which `[r, r] = 0`, so `ad_x [r, r] = 0` (Yang-Baxter equation);
* `δ = ad R` with `R = e_0 ∧ e_2 - e_0 ∧ e_1`, a coboundary and hence a 1-cocycle;
  `δ(e_0) = - e_0 ∧ e_1`, `δ(e_1) = - e_1 ∧ e_2`, `δ(e_2) = 0`;
* `ξ = δ + ad r = ad (e_0 ∧ e_2)`: `ξ(e_1) = - e_1 ∧ e_2`, `ξ(e_0) = ξ(e_2) = 0`.

The dual bracket of `ξ` is `[e^1, e^2] = - e^1` only, so it satisfies the Jacobi identity. The dual
bracket of `δ` is `[e^0, e^1] = - e^0`, `[e^1, e^2] = - e^1`, `[e^0, e^2] = 0`, hence
`[[e^0, e^1], e^2] + [[e^1, e^2], e^0] + [[e^2, e^0], e^1] = 0 + [e^0, e^1] + 0 = - e^0 ≠ 0`.
All identities are finite computations over `Fin 3`, checked by `fin_cases` and `simp`.
-/

namespace OMA.P_mo_450828

open OMA.S_mo_450828

/-- Structure constants: `[e_0, e_1] = e_1`, all other brackets of basis vectors vanish
(`e_2` is central). -/
def c0 : Fin 3 → Fin 3 → Fin 3 → ℝ := fun i j k =>
  if i = 0 ∧ j = 1 ∧ k = 1 then 1
  else if i = 1 ∧ j = 0 ∧ k = 1 then -1
  else 0

/-- `r = e_0 ∧ e_1`. -/
def r0 : Fin 3 → Fin 3 → ℝ := fun a b =>
  if a = 0 ∧ b = 1 then 1
  else if a = 1 ∧ b = 0 then -1
  else 0

/-- `R = e_0 ∧ e_2 - e_0 ∧ e_1`. -/
def R0 : Fin 3 → Fin 3 → ℝ := fun a b =>
  if a = 0 ∧ b = 2 then 1
  else if a = 2 ∧ b = 0 then -1
  else if a = 0 ∧ b = 1 then -1
  else if a = 1 ∧ b = 0 then 1
  else 0

/-- `δ = ad R`, written out: `δ(e_0) = - e_0 ∧ e_1`, `δ(e_1) = - e_1 ∧ e_2`, `δ(e_2) = 0`. -/
def d0 : Fin 3 → Fin 3 → Fin 3 → ℝ := fun i a b =>
  if i = 0 ∧ a = 0 ∧ b = 1 then -1
  else if i = 0 ∧ a = 1 ∧ b = 0 then 1
  else if i = 1 ∧ a = 1 ∧ b = 2 then -1
  else if i = 1 ∧ a = 2 ∧ b = 1 then 1
  else 0

/-- `ξ = δ + ad r`, written out: `ξ(e_1) = - e_1 ∧ e_2`, `ξ(e_0) = ξ(e_2) = 0`. -/
def x0 : Fin 3 → Fin 3 → Fin 3 → ℝ := fun i a b =>
  if i = 1 ∧ a = 1 ∧ b = 2 then -1
  else if i = 1 ∧ a = 2 ∧ b = 1 then 1
  else 0

set_option maxHeartbeats 4000000 in
theorem c0_lie : IsLieAlgebraCoeffs c0 := by
  unfold IsLieAlgebraCoeffs
  refine ⟨?_, ?_⟩
  · intro i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [c0]
  · intro i j k l
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      simp [c0, Fin.sum_univ_three]

theorem r0_biv : IsBivector r0 := by
  intro a b
  fin_cases a <;> fin_cases b <;> simp [r0]

set_option maxHeartbeats 4000000 in
/-- `[r, r] = 0` for `r = e_0 ∧ e_1`. -/
theorem schouten0 : ∀ a b d, schoutenBracket c0 r0 r0 a b d = 0 := by
  intro a b d
  fin_cases a <;> fin_cases b <;> fin_cases d <;>
    simp [schoutenBracket, schoutenRaw, c0, r0]

theorem r0_ybe : IsYangBaxter c0 r0 := by
  intro i a b d
  simp [adTrivector, schouten0]

set_option maxHeartbeats 4000000 in
theorem d0_cocycle : IsOneCocycle c0 d0 := by
  unfold IsOneCocycle IsBivectorMap
  refine ⟨?_, ?_⟩
  · intro i a b
    fin_cases i <;> fin_cases a <;> fin_cases b <;> simp [d0]
  · intro i j a b
    fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
      simp [adBivector, c0, d0, Fin.sum_univ_three]

set_option maxHeartbeats 4000000 in
theorem xi0 : xi c0 r0 d0 = x0 := by
  funext i a b
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    simp [xi, adBivector, c0, r0, d0, x0, Fin.sum_univ_three]

set_option maxHeartbeats 4000000 in
theorem x0_bialg : IsLieBialgebra c0 x0 := by
  unfold IsLieBialgebra IsOneCocycle IsBivectorMap DualJacobi
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i a b
    fin_cases i <;> fin_cases a <;> fin_cases b <;> simp [x0]
  · intro i j a b
    fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
      simp [adBivector, c0, x0, Fin.sum_univ_three]
  · intro a b d m
    fin_cases a <;> fin_cases b <;> fin_cases d <;> fin_cases m <;>
      simp [x0, Fin.sum_univ_three]

/-- The Jacobi identity for the dual bracket of `δ` fails at `(e^0, e^1, e^2)`, component `e^0`. -/
theorem d0_not_jacobi : ¬ DualJacobi d0 := by
  intro h
  have key := h 0 1 2 0
  simp [d0] at key

set_option maxHeartbeats 4000000 in
/-- Controls: `δ` is the coboundary of `R`, `ξ` is the coboundary of `R + r`, and the Jacobiator of
`δ` at `(e^0, e^1, e^2)` on the component `e^0` is `-1`. -/
theorem controls :
    (∀ i a b, d0 i a b = adBivector c0 i R0 a b) ∧
    (∀ i a b, x0 i a b = adBivector c0 i (fun a b => R0 a b + r0 a b) a b) ∧
    (∑ i : Fin 3, (d0 i 0 1 * d0 0 i 2 + d0 i 1 2 * d0 0 i 0 + d0 i 2 0 * d0 0 i 1) = -1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i a b
    fin_cases i <;> fin_cases a <;> fin_cases b <;>
      simp [adBivector, c0, R0, d0, Fin.sum_univ_three]
  · intro i a b
    fin_cases i <;> fin_cases a <;> fin_cases b <;>
      simp [adBivector, c0, R0, r0, x0, Fin.sum_univ_three]
  · simp [d0]

end OMA.P_mo_450828

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_450828.main) := by
  intro h
  have key := h 3 OMA.P_mo_450828.c0 OMA.P_mo_450828.c0_lie OMA.P_mo_450828.r0
    OMA.P_mo_450828.r0_biv OMA.P_mo_450828.r0_ybe OMA.P_mo_450828.d0 OMA.P_mo_450828.d0_cocycle
    (by rw [OMA.P_mo_450828.xi0]; exact OMA.P_mo_450828.x0_bialg)
  exact OMA.P_mo_450828.d0_not_jacobi key.2
