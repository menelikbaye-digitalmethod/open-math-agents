import Mathlib

namespace OMA.S_mo_336294

abbrev History (n : ℕ) := List (Fin n × Fin n)

/-- Include the common initial vertex as the first observation of both walks. -/
def visits {n : ℕ} (v : Fin n) (h : History n) : History n := h ++ [(v, v)]

def hit {n : ℕ} (x y : Fin n) : ℚ := if x = y then 1 else 0

def intersections {n : ℕ} (v : Fin n) (h : History n) : ℚ :=
  let l := visits v h
  (l.map fun a => (l.map fun b => hit a.1 b.2).sum).sum

def additionalHits {n : ℕ} (v : Fin n) (h : History n) (z : Fin n × Fin n) : ℚ :=
  ((visits v h).map fun b => hit z.1 b.2).sum +
  ((visits v h).map fun a => hit a.1 z.2).sum + hit z.1 z.2

noncomputable def moves {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : Finset (Fin n) := by
  classical
  let s := Finset.univ.filter (G.Adj v)
  exact if s.Nonempty then s else {v}

noncomputable def successors {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n)
    (h : History n) : Finset (Fin n × Fin n) :=
  let z := h.headD (v, v)
  (moves G z.1) ×ˢ (moves G z.2)

def Valid {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : History n → Prop
  | [] => True
  | z :: h => Valid G v h ∧ z ∈ successors G v h

noncomputable def compensator {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    History n → ℚ
  | [] => 0
  | _ :: h => compensator G v h +
      (∑ z ∈ successors G v h, additionalHits v h z) / (successors G v h).card

theorem main : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (v : Fin n),
    ∃ M : History n → ℚ, ∀ h, Valid G v h →
      intersections v h = M h + compensator G v h ∧
      (∑ z ∈ successors G v h, M (z :: h)) / (successors G v h).card = M h := by sorry

end OMA.S_mo_336294
