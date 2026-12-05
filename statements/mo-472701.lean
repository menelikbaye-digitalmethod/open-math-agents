import Mathlib

namespace OMA.S_mo_472701

abbrev Row (n d : ℕ) := Fin d → Fin n

def choices (n d : ℕ) (stubs loops : Bool) (v : Fin n) : Finset (Row n d) :=
  if stubs then Finset.univ else
  Finset.univ.filter (fun r => StrictMono r ∧ (loops = true ∨ ∀ j, r j ≠ v))

noncomputable def profile {n d : ℕ} (r : Row n d) : Fin n →₀ ℕ :=
  ∑ j, Finsupp.single (r j) 1

noncomputable def margin (n e : ℕ) : Fin n →₀ ℕ :=
  ∑ v, Finsupp.single v e

noncomputable def tables (n d e : ℕ) (stubs loops : Bool) :=
  (Fintype.piFinset (choices n d stubs loops)).filter
    (fun g => ∑ v, profile (g v) = margin n e)

def multiplicity {n d : ℕ} (r : Row n d) (w : Fin n) : ℕ :=
  (Finset.univ.filter (fun j => r j = w)).card

def mark {n d k : ℕ} [NeZero k] (f : Fin k ↪ Fin n) (v : Fin n) (r : Row n d) : ℕ :=
  ∏ j ∈ Finset.univ.filter (fun j => f j = v), multiplicity r (f (j+1))

noncomputable def coefficient {n d : ℕ} (e : ℕ) (stubs loops : Bool)
    (weight : Fin n → Row n d → ℕ) : ℕ :=
  MvPolynomial.coeff (margin n e) (∏ v, ∑ r ∈ choices n d stubs loops v,
    MvPolynomial.monomial (profile r) (weight v r))

theorem main : ∀ (n d e k : ℕ) [NeZero k] (stubs loops : Bool),
    let G := tables n d e stubs loops
    G.Nonempty →
      ((∑ g ∈ G, ∑ f : Fin k ↪ Fin n, ∏ j, multiplicity (g (f j)) (f (j+1)) : ℕ) : ℚ)
          / (G.card * (k : ℚ)) =
      ((∑ f : Fin k ↪ Fin n, coefficient (d := d) e stubs loops (mark f) : ℕ) : ℚ) /
          (coefficient (n := n) (d := d) e stubs loops (fun _ _ => 1) * (k : ℚ)) := by
  sorry

end OMA.S_mo_472701
