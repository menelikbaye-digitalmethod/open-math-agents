import Mathlib
namespace OMA.S_mo_202352

def IsYoungDiagram (D : Finset (ℕ × ℕ)) : Prop :=
  ∀ ⦃i j i' j' : ℕ⦄, (i, j) ∈ D → i' ≤ i → j' ≤ j → (i', j') ∈ D

def lineRank (s : Finset ℕ) (i : ℕ) : ℕ :=
  (s.filter fun j => j < i).card

def compress (S : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  S.image fun p =>
    (lineRank (S.image Prod.fst) p.1, lineRank (S.image Prod.snd) p.2)

def toCells {k l : ℕ} (P : Finset (Fin k × Fin l)) : Finset (ℕ × ℕ) :=
  P.image fun p => (p.1.val, p.2.val)

def Trimmed {k l : ℕ} (P : Finset (Fin k × Fin l)) : Prop :=
  (∀ i, ∃ j, (i, j) ∈ P) ∧ ∀ j, ∃ i, (i, j) ∈ P

def ContainsPattern (D : Finset (ℕ × ℕ)) {k l : ℕ}
    (P : Finset (Fin k × Fin l)) : Prop :=
  ∃ r : Fin k → ℕ, ∃ c : Fin l → ℕ,
    StrictMono r ∧ StrictMono c ∧
      ∀ i j, (i, j) ∈ P → (r i, c j) ∈ D

theorem main : ∀ (D : Finset (ℕ × ℕ)) (k l : ℕ)
    (P : Finset (Fin k × Fin l)), Trimmed P →
    (((∃ S : Finset (ℕ × ℕ), S ⊆ D ∧ compress S = toCells P) ↔
        ContainsPattern D P) ∧
      (IsYoungDiagram D →
        (ContainsPattern D P ↔ toCells P ⊆ D))) := by
  sorry

end OMA.S_mo_202352
