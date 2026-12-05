import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.List.FinRange
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.SetTheory.Cardinal.NatCard

namespace OMA.S_arxiv_2511_15920

abbrev Cell (n : ℕ) := Fin n × Fin n

def InStaircase {n : ℕ} (c : Cell n) : Prop :=
  c.1.val + c.2.val + 1 < n

def cellSwap {n : ℕ} (c : Cell n) : Equiv.Perm (Fin n) :=
  if h : c.1.val + c.2.val + 1 < n then
    Equiv.swap
      ⟨c.1.val + c.2.val, Nat.lt_trans (Nat.lt_succ_self _) h⟩
      ⟨c.1.val + c.2.val + 1, h⟩
  else 1

def readingOrder (n : ℕ) : List (Cell n) :=
  (List.finRange n).flatMap fun i => (List.finRange n).reverse.map fun j => (i, j)

noncomputable def inversions {n : ℕ} (w : Equiv.Perm (Fin n)) : ℕ :=
  Nat.card {c : Cell n // c.1 < c.2 ∧ w c.2 < w c.1}

/-- Sum over staircase subwords in the row reading order that are reduced words for w. -/
noncomputable def schubert {n : ℕ} (w : Equiv.Perm (Fin n)) : MvPolynomial (Fin n) ℤ := by
  classical
  let staircase := (Finset.univ : Finset (Cell n)).filter InStaircase
  exact ∑ D ∈ staircase.powerset.filter (fun D =>
    D.card = inversions w ∧ (((readingOrder n).filter (· ∈ D)).map cellSwap).prod = w),
    ∏ c ∈ D, MvPolynomial.X c.1

noncomputable def elementary (n m r : ℕ) : MvPolynomial (Fin n) ℤ :=
  ∑ A ∈ ((Finset.univ : Finset (Fin n)).filter (fun i => i.val < m)).powersetCard r,
    ∏ i ∈ A, MvPolynomial.X i

def FactorsElementary {n : ℕ} (p : MvPolynomial (Fin n) ℤ) : Prop :=
  ∃ L : List (ℕ × ℕ),
    (∀ a ∈ L, 1 ≤ a.2 ∧ a.2 ≤ a.1 ∧ a.1 ≤ n) ∧
    p = (L.map fun a => elementary n a.1 a.2).prod

def AvoidsFour {n : ℕ} (w : Equiv.Perm (Fin n)) : Prop :=
  let patterns : List (Fin 4 → Fin 4) :=
    [![0, 3, 2, 1], ![0, 3, 1, 2], ![3, 0, 2, 1], ![2, 0, 3, 1]]
  ∀ p ∈ patterns, ¬ ∃ e : Fin 4 → Fin n, StrictMono e ∧
    ∀ i j : Fin 4, w (e i) < w (e j) ↔ p i < p j

/-- Makhija, Section 1.7, on elementary symmetric factorizations. -/
theorem main :
    ∀ (n : ℕ) (w : Equiv.Perm (Fin n)), FactorsElementary (schubert w) ↔ AvoidsFour w := by
  sorry

end OMA.S_arxiv_2511_15920
