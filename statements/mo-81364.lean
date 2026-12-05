import Mathlib
/-! # Koszul complex for monomials
Source: https://mathoverflow.net/questions/81364

For a fixed multidegree `a`, the monomial wedge basis of the Koszul
complex is indexed by subsets whose product divides `x^a`. The differential
is therefore the oriented augmented face differential on this finite
simplicial collection of faces. In particular the local graded homology is the reduced
simplicial homology in degree one less than the chain degree.
-/
namespace OMA.S_mo_81364
open Finset
abbrev Exp (n : ℕ) := Fin n →₀ ℕ
noncomputable def wt {m n} (u : Fin m → Exp n) (s : Finset (Fin m)) := ∑ i ∈ s, u i
abbrev Atom {m n} (u : Fin m → Exp n) (a : Exp n) (r : ℕ) := {p : Finset (Fin m) × Exp n // p.1.card = r ∧ p.2 + wt u p.1 = a}
abbrev Face {m n} (u : Fin m → Exp n) (a : Exp n) (r : ℕ) := {s : Finset (Fin m) // s.card = r ∧ wt u s ≤ a}
noncomputable instance atomFinite {m n} {u : Fin m → Exp n} {a : Exp n} {r : ℕ} : Finite (Atom u a r) := by
  apply Finite.of_injective (f := fun p : Atom u a r => p.1.1)
  intro p q h
  change p.1.1 = q.1.1 at h
  apply Subtype.ext
  apply Prod.ext h
  apply add_right_cancel (b := wt u p.1.1)
  calc
    p.1.2 + wt u p.1.1 = a := p.2.2
    _ = q.1.2 + wt u q.1.1 := q.2.2.symm
    _ = q.1.2 + wt u p.1.1 := by rw [h]
noncomputable instance atomFintype {m n} {u : Fin m → Exp n} {a : Exp n} {r : ℕ} : Fintype (Atom u a r) := Fintype.ofFinite _
noncomputable instance faceFinite {m n} {u : Fin m → Exp n} {a : Exp n} {r : ℕ} : Finite (Face u a r) := by
  apply Finite.of_injective (f := fun s : Face u a r => s.1)
  intro p q h
  exact Subtype.ext h
noncomputable instance faceFintype {m n} {u : Fin m → Exp n} {a : Exp n} {r : ℕ} : Fintype (Face u a r) := Fintype.ofFinite _
def forget {m n} {u : Fin m → Exp n} {a : Exp n} {r : ℕ} (p : Atom u a r) : Face u a r :=
  ⟨p.1.1, p.2.1, (le_add_left le_rfl).trans_eq p.2.2⟩
variable (K : Type) [Field K]
noncomputable def sign {m : ℕ} (s : Finset (Fin m)) (i : Fin m) : K := (-1 : K) ^ (s.filter (· < i)).card
noncomputable def kd {m n : ℕ} {u : Fin m → Exp n} {a : Exp n} {r : ℕ}
    (x : Atom u a (r+1) → K) (q : Atom u a r) : K :=
  ∑ p, ∑ i ∈ p.1.1, if p.1.1.erase i = q.1.1 ∧ p.1.2 + u i = q.1.2 then sign K p.1.1 i * x p else 0
noncomputable def bd {m n : ℕ} {u : Fin m → Exp n} {a : Exp n} {r : ℕ}
    (x : Face u a (r+1) → K) (q : Face u a r) : K :=
  ∑ p, ∑ i ∈ p.1, if p.1.erase i = q.1 then sign K p.1 i * x p else 0
variable {m n : ℕ} (u : Fin m → Exp n) (a : Exp n)
theorem main : ∃ e : ∀ j, Atom u a j ≃ Face u a j,
    (∀ j p, e j p = forget p) ∧
      ∀ j (x : Atom u a (j+1) → K) q,
        kd K x q = bd K (x ∘ (e (j+1)).symm) (e j q) := by sorry
end OMA.S_mo_81364
