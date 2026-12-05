import Mathlib

/-!
# Explicit round counts in the overdog and underdog tournaments

Source: https://mathoverflow.net/questions/441780
Credit: @strickvl

The prefix counts sort the teams by score and pair consecutive ranks. Both
variants start with 2M teams. The formula uses the largest achievable entry
of a bounded table of integers with linear constraints. Its row bound depends
only on the team count. The last assertion gives every score class once the
distribution has settled into its two-round pattern.
-/
namespace OMA.S_mo_441780

def under (M : ℕ) : ℕ → ℤ → ℕ
  | 0, w => if 0 ≤ w then 2*M else 0
  | r+1, w => under M r w/2 + (under M r (w-1)+1)/2

def overdog (M : ℕ) : ℕ → ℤ → ℕ
  | 0, w => if 0 ≤ w then 2*M else 0
  | r+1, w => (overdog M r w+1)/2 + overdog M r (w-1)/2

def teams (C : ℤ → ℕ) (w : ℤ) := C w - C (w-1)

def tri : ℕ → ℕ
  | 0 => 0
  | n+1 => tri n+(n+1)

def cap (k j : ℕ) := tri (k-j)

def cutoff (k : ℕ) := ∑ j ∈ Finset.range (k+1), cap k j

def valid (k T : ℕ) (F : ℕ → ℕ → ℕ) : Prop :=
  (∀ j, F 0 j = 0) ∧ (∀ r j, r ≤ T → F r j ≤ cap k j) ∧
  (∀ r < T, F (r+1) 0 ≤ k+F r 1) ∧
  (∀ r < T, ∀ j < k, 2*F (r+1) (j+1) ≤ F r j + F r (j+2))

noncomputable def cell (k r j : ℕ) : ℕ :=
  let T := min r (cutoff k)
  sSup {a : ℕ | ∃ F, valid k T F ∧ a = F T j}

noncomputable def chips (M r : ℕ) (j : ℤ) : ℕ :=
  (if j = 0 then M else 0) + (cell (M/2) r (j-1).natAbs + cell (M/2) r (j+1).natAbs)
    - 2*cell (M/2) r j.natAbs

def profile (M : ℕ) (j : ℤ) : ℕ :=
  if j=0 then M%2 else if j.natAbs ≤ M/2 then 1 else 0

def row (g : ℤ → ℕ) (r : ℕ) (w : ℤ) : ℕ :=
  let x := 2*w-(r : ℤ)
  g (x-1) + 2*g x + g (x+1)

theorem main : ∀ (M r : ℕ) (w : ℤ),
    teams (under M r) w = row (chips M r) r w ∧
    teams (overdog (M+1) r) w =
      row (chips M r) r w + (if w=0 then 1 else 0) + (if w=(r:ℤ) then 1 else 0) ∧
    (cutoff (M/2) ≤ r → teams (under M r) w = row (profile M) r w) := by
  sorry

end OMA.S_mo_441780
