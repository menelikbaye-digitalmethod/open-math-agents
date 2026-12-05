import OMAStatements.S_oeis_a366704

/-!
# A finite-determination reduction for Craig Knecht's two triangular sphinx-frame counts

The characteristic polynomial for the triple-strip count on each residue is
(X-1)^4 (X^2-3X+1)^3 (X^2-7X+1)^2 (X^2-18X+1).
Its validity for the original physical frame is the geometric step H1.
H2 and H3 are finite calculations on the two residue classes.
Source: https://oeis.org/A366704
-/

namespace OMA.R_oeis_a366704_R1
open OMA.S_oeis_a366704 Finset

/-- The uniform, explicit order-sixteen recurrence directly on source counts. -/
def H1 : Prop := ∀ n : ℕ, 20 ≤ n → ∀ k : ℕ,
  ∑ i : Fin 17, (![1, -45, 792, -7425, 42053, -154080, 380394, -648450, 773520, -648450, 380394, -154080, 42053, -7425, 792, -45, 1] : Fin 17 → ℤ) i *
    (a (n+3*(k+i.val)) : ℤ) = 0

/-- The 23 initial counts in the affine family. -/
def H2 : Prop := ∀ k : ℕ, k ≤ 22 → a (3*k+1) = 180*k+216

/-- The 22 initial counts in the constant family. -/
def H3 : Prop := ∀ k : ℕ, k ≤ 21 → a (3*k+2) = 144

section Reconstruction

set_option maxHeartbeats 3000000 in
theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a366704.main := by
  intro recurrence one two
  let coeff : Fin 17 → ℤ := ![1, -45, 792, -7425, 42053, -154080, 380394, -648450, 773520, -648450, 380394, -154080, 42053, -7425, 792, -45, 1]
  let Long (f : ℕ → ℤ) := ∀ k : ℕ, ∑ i : Fin 17, coeff i * f (k+i.val) = 0
  have hr (n : ℕ) (hn : 20 ≤ n) : Long (fun j => (a (n+3*j) : ℤ)) := recurrence n hn
  have unique : ∀ {f g : ℕ → ℤ}, Long f → Long g → (∀ j < 16, f j = g j) → ∀ j, f j = g j := by
    intro f g hf hg h j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      by_cases small : j < 16
      · exact h j small
      obtain ⟨k,rfl⟩ : ∃ k, j=k+16 := ⟨j-16,by omega⟩
      have e := hf k
      have d := hg k
      rw [Fin.sum_univ_castSucc] at e d
      have c : coeff (Fin.last 16)=1 := by decide
      have eq : (∑ i : Fin 16, coeff i.castSucc * f (k + i.val)) =
          ∑ i : Fin 16, coeff i.castSucc * g (k + i.val) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [ih (k+i.val) (by omega)]
      simp only [c, Fin.val_last, Fin.val_castSucc, one_mul] at e d
      omega
  have long_affine : ∀ a b : ℤ, Long (fun j => a * (j : ℤ) + b) := by
    intro a b k
    simp [coeff, Fin.sum_univ_succ, Nat.cast_add]
    ring
  constructor
  · intro k
    by_cases hk : k < 6
    · exact two k (by omega)
    obtain ⟨j,rfl⟩ : ∃ j, k = j + 6 := ⟨k-6,by omega⟩
    have aff : Long (fun _ => (144 : ℤ)) := by simpa using long_affine 0 144
    have eq := unique (f:=fun j => (a (20+3*j):ℤ)) (g:=fun _ => (144:ℤ)) (hr 20 (by decide)) aff (by
      intro j hj
      exact_mod_cast (show a (20+3*j) = 144 by
        rw [show 20+3*j = 3*(j+6)+2 by omega]
        exact two _ (by omega))) j
    change (a (20+3*j) : ℤ) = 144 at eq
    rw [show 3*(j+6)+2 = 20+3*j by omega]
    exact_mod_cast eq
  · intro k
    by_cases hk : k < 7
    · exact one k (by omega)
    obtain ⟨j,rfl⟩ : ∃ j, k = j+7 := ⟨k-7,by omega⟩
    have eq := unique (f:=fun j => (a (22+3*j):ℤ)) (g:=fun j => (180:ℤ)*(j:ℤ)+1476) (hr 22 (by decide)) (long_affine 180 1476) (by
      intro j hj
      rw [show 22+3*j = 3*(j+7)+1 by omega, one _ (by omega)]
      push_cast
      ring) j
    change (a (22+3*j) : ℤ) = 180*(j:ℤ)+1476 at eq
    rw [show 3*(j+7)+1 = 22+3*j by omega]
    zify
    linarith
end Reconstruction

end OMA.R_oeis_a366704_R1
