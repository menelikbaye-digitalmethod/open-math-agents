import Mathlib

/-!
# A generating function for labelled bipartite graphs with monovalent vertices

Source: https://mathoverflow.net/questions/368931
Credit: @marcusbuffett

The two labelled parts have sizes n and m. The graph is represented by its left-neighbourhood rows. The row polynomial records edge count, left vertices of degree one, and the degree of each right vertex. Raise it to the nth power and collect precisely those coefficients with k edges and d monovalent vertices.
-/

namespace OMA.S_mo_368931

abbrev Profile (m : ℕ) := ℕ × ℕ × (Fin m → ℕ)

def rowWeight {m : ℕ} (S : Finset (Fin m)) : Profile m :=
  (S.card, if S.card = 1 then 1 else 0, fun j => if j ∈ S then 1 else 0)

noncomputable def rowPoly (m : ℕ) : AddMonoidAlgebra ℕ (Profile m) :=
  ∑ S : Finset (Fin m), AddMonoidAlgebra.single (rowWeight S) 1

def hasCounts {m : ℕ} (k d : ℕ) (v : Profile m) : Prop :=
  v.1 = k ∧ v.2.1 + (Finset.univ.filter (fun j => v.2.2 j = 1)).card = d

noncomputable def extractCount {m : ℕ} (k d : ℕ) (P : AddMonoidAlgebra ℕ (Profile m)) : ℕ := by
  classical
  exact P.coeff.sum fun v c => if hasCounts k d v then c else 0

def edgeCount {n m : ℕ} (G : Fin n → Finset (Fin m)) := ∑ i, (G i).card

def leafCount {n m : ℕ} (G : Fin n → Finset (Fin m)) :=
  (Finset.univ.filter (fun i => (G i).card = 1)).card +
  (Finset.univ.filter (fun j => (Finset.univ.filter (fun i => j ∈ G i)).card = 1)).card

theorem main : ∀ n m k d : ℕ,
    (Finset.univ.filter (fun G : Fin n → Finset (Fin m) =>
      edgeCount G = k ∧ leafCount G = d)).card = extractCount k d ((rowPoly m) ^ n) := by sorry

end OMA.S_mo_368931
