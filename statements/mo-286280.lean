import Mathlib

/-! # Multi-dimensional permanent
https://mathoverflow.net/questions/286280 -/

namespace OMA.S_mo_286280

abbrev Edge (r n : ℕ) := Fin r → Fin n

def Perfect {r n : ℕ} (s : Finset (Edge r n)) : Prop :=
  ∀ j v, ∃! x, x ∈ s ∧ x j = v

noncomputable def permanent {R : Type*} [CommSemiring R] {r n : ℕ}
    (A : Edge r n → R) : R := by
  classical
  exact ∑ s : {s : Finset (Edge r n) // Perfect s}, ∏ x ∈ s.val, A x

def row {k n : ℕ} (p : Fin k → Equiv.Perm (Fin n)) (i : Fin n) : Edge (k+1) n :=
  Fin.cons i (fun j => p j i)

/-- The alternative arrays are injective on each coordinate line. -/
def Latin {k n : ℕ} (M : Edge k n → Fin n) : Prop :=
  ∀ j x y, (∀ l, l ≠ j → x l = y l) → M x = M y → x = y

def graph {k n : ℕ} (M : Edge k n → Fin n) : Finset (Edge (k+1) n) :=
  Finset.univ.image (fun x => Fin.cons (M x) x)

noncomputable def latinPermanent {R : Type*} [CommSemiring R] {k n : ℕ}
    (A : Edge (k+1) n → R) : R := by
  classical
  exact ∑ M : {M : Edge k n → Fin n // Latin M}, ∏ x ∈ graph M.val, A x

theorem main :
    (∀ (R : Type*) [CommSemiring R] (k n : ℕ) (A : Edge (k+1) n → R),
      permanent A = ∑ p : Fin k → Equiv.Perm (Fin n), ∏ i, A (row p i)) ∧
    (∀ (R : Type*) [CommSemiring R] (r n : ℕ) (A : Edge r n → R)
      (q : Equiv.Perm (Fin r)) (p : Fin r → Equiv.Perm (Fin n)),
      permanent (fun x => A (fun j => p j (x (q j)))) = permanent A) ∧
    (∀ (R : Type*) [CommSemiring R] (n : ℕ) (B : Fin n → Fin n → R),
      permanent (fun x : Edge 2 n => B (x 0) (x 1)) =
        ∑ p : Equiv.Perm (Fin n), ∏ i, B i (p i)) ∧
    (∀ (k n : ℕ) (M : Edge k n → Fin n), Latin M ↔
      ∀ j x, Function.Bijective (fun v => M (Function.update x j v))) ∧
    (∀ (R : Type*) [CommSemiring R] (k n : ℕ) (A : Edge (k+1) n → R) (c : R),
      latinPermanent (fun x => c * A x) = c^(n^k) * latinPermanent A ∧
      permanent (fun x => c * A x) = c^n * permanent A) ∧
    (∀ (k n : ℕ) (M : Edge k n → Fin n), Latin M →
      (graph M).card = n^k ∧ (2 ≤ k → 2 ≤ n → ¬ Perfect (graph M))) := by
  sorry
end OMA.S_mo_286280
