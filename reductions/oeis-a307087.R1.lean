import OMAStatements.S_oeis_a307087

/-!
# Exact diagonal orbits for the abmod recurrence

The diagonal seed 6k+3 reaches (0,0) after three transitions.
The seed 6k+1 reaches the smaller diagonal 3k+1, except at the fixed
point 1. The remaining even and odd seeds lead to two explicit families of
pairs. Arbitrarily late returns to a bounded box suffice in each family.
-/

namespace OMA.R_oeis_a307087_R1
open OMA.S_oeis_a307087 Filter

def H1 : Prop := ∀ k : ℕ, ∃ B : ℕ, ∃ᶠ j : ℕ in atTop,
  let u := step^[j] (2*k+2, 3*k+4)
  u.1 + u.2 ≤ B

def H2 : Prop := ∀ k : ℕ, ∃ B : ℕ, ∃ᶠ j : ℕ in atTop,
  let u := step^[j] (3*k+3, 6*k+6)
  u.1 + u.2 ≤ B

lemma bounded_returns (u : ℕ × ℕ) {B : ℕ}
    (h : ∃ᶠ j : ℕ in atTop, (step^[j] u).1 + (step^[j] u).2 ≤ B) :
    ∃ i j : ℕ, i < j ∧ step^[i] u = step^[j] u := by
  obtain ⟨φ,mono,hφ⟩ := extraction_of_frequently_atTop h
  let g (i : ℕ) : Fin (B+1) × Fin (B+1) :=
    (⟨(step^[φ i] u).1, by have := hφ i; omega⟩,
     ⟨(step^[φ i] u).2, by have := hφ i; omega⟩)
  obtain ⟨i,j,ne,eq⟩ := Finite.exists_ne_map_eq_of_infinite g
  have same : step^[φ i] u = step^[φ j] u :=
    Prod.ext (congrArg (fun z => z.1.val) eq) (congrArg (fun z => z.2.val) eq)
  rcases lt_or_gt_of_ne ne with hij | hji
  · exact ⟨φ i,φ j,mono hij,same⟩
  · exact ⟨φ j,φ i,mono hji,same.symm⟩

lemma pull_back (u v : ℕ × ℕ) (s : ℕ) (hs : step^[s] u = v)
    (h : ∃ i j : ℕ, i < j ∧ step^[i] v = step^[j] v) :
    ∃ i j : ℕ, i < j ∧ step^[i] u = step^[j] u := by
  obtain ⟨i,j,hij,he⟩ := h
  exact ⟨i+s,j+s,by omega,by simpa only [Function.iterate_add_apply,hs] using he⟩

lemma even_first (k : ℕ) : step (2*k+2,2*k+2) = (2*k+2,3*k+4) := by
  apply Prod.ext
  · rfl
  change (2*k+2)*(2*k+2) % ((2*k+2)+(2*k+2)+1) = 3*k+4
  rw [show (2*k+2)*(2*k+2) = (3*k+4)+((2*k+2)+(2*k+2)+1)*k by ring,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

lemma odd_first (t : ℕ) : step (2*t+1,2*t+1) = (2*t+1,t+1) := by
  apply Prod.ext
  · rfl
  change (2*t+1)*(2*t+1) % ((2*t+1)+(2*t+1)+1) = t+1
  rw [show (2*t+1)*(2*t+1) = (t+1)+((2*t+1)+(2*t+1)+1)*t by ring,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

lemma odd_second (t : ℕ) :
    step^[2] (2*t+1,2*t+1) = (t+1, (t+1)*((2*t+1)%3)) := by
  change step (step _) = _
  rw [odd_first]
  apply Prod.ext
  · rfl
  change (t+1)*(2*t+1) % ((t+1)+(2*t+1)+1) = _
  rw [show (t+1)+(2*t+1)+1 = (t+1)*3 by ring, Nat.mul_mod_mul_left]

lemma three_steps (k : ℕ) : step^[3] (6*k+3,6*k+3) = (0,0) := by
  change step (step^[2] _) = _
  rw [show 6*k+3 = 2*(3*k+1)+1 by ring, odd_second]
  simp [show (2*(3*k+1)+1)%3 = 0 by omega, step]

lemma repeated_diagonal (h₁ : H1) (h₂ : H2) (n : ℕ) :
    ∃ i j : ℕ, i < j ∧ step^[i] (n,n) = step^[j] (n,n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n ≤ 1
    · interval_cases n <;> exact ⟨0,1,by decide,by decide⟩
    by_cases even : n % 2 = 0
    · let k := n/2-1
      have en : n = 2*k+2 := by dsimp [k]; omega
      obtain ⟨B,h⟩ := h₁ k
      exact pull_back _ _ 1 (en ▸ even_first k) (bounded_returns _ h)
    let k := n/6
    have cases : n = 6*k+1 ∨ n = 6*k+3 ∨ n = 6*k+5 := by dsimp [k]; omega
    rcases cases with eq | eq | eq
    · have descent : step^[2] (n,n) = (3*k+1,3*k+1) := by
        rw [show n = 2*(3*k)+1 by omega, odd_second]
        simp [show (2*(3*k)+1)%3 = 1 by omega]
      exact pull_back _ _ 2 descent (ih (3*k+1) (by omega))
    · have hits : step^[3] (n,n) = (0,0) := eq ▸ three_steps k
      exact pull_back _ _ 3 hits ⟨0,1,by decide,by decide⟩
    · have hits : step^[2] (n,n) = (3*k+3,6*k+6) := by
        rw [show n = 2*(3*k+2)+1 by omega, odd_second,
          show (2*(3*k+2)+1)%3 = 2 by omega]
        congr 1
        omega
      obtain ⟨B,h⟩ := h₂ k
      exact pull_back _ _ 2 hits (bounded_returns _ h)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a307087.main := by
  intro h₁ h₂ n
  obtain ⟨i,j,hij,he⟩ := repeated_diagonal h₁ h₂ n
  refine ⟨i,j-i,by omega,fun x hx => ?_⟩
  have eq : step^[(x-i)+j] (n,n) = step^[(x-i)+i] (n,n) := by
    simp only [Function.iterate_add_apply,he]
  simpa only [f, show x+(j-i) = (x-i)+j by omega, Nat.sub_add_cancel hx]
    using congrArg Prod.fst eq

end OMA.R_oeis_a307087_R1
