import Mathlib

/-!
# Shifted strong Stanley conjecture

Alexandersson and Mickler, Conjecture 4.1, https://arxiv.org/abs/2309.13870.
The interpolation characterization and the product expansion for the
monic shifted Jack polynomials are from Sections 3–4 of
https://arxiv.org/abs/1912.05203.

The structure coefficient is the monic product coefficient times the
two lower hook products of the input shapes and the upper hook product
of the output shape. Equality of the rational functions is expressed
at all positive rational values of the Jack parameter.
-/

namespace OMA.S_arxiv_2309_13870

open scoped BigOperators Classical

abbrev Shape (n : ℕ) := Fin n → ℕ

def size {n : ℕ} (s : Shape n) : ℕ := ∑ i, s i

def boxes {n : ℕ} (s : Shape n) : Finset (Fin n × ℕ) :=
  Finset.univ.biUnion fun i => (Finset.range (s i)).image fun j => (i, j)

def arm {n : ℕ} (s : Shape n) (b : Fin n × ℕ) : ℕ :=
  s b.1 - b.2 - 1

def leg {n : ℕ} (s : Shape n) (b : Fin n × ℕ) : ℕ :=
  (Finset.univ.filter fun i => b.1 < i ∧ b.2 < s i).card

def upperHook {n : ℕ} (a : ℚ) (s : Shape n) (b : Fin n × ℕ) : ℚ :=
  a * ((arm s b : ℚ) + 1) + (leg s b : ℚ)

def lowerHook {n : ℕ} (a : ℚ) (s : Shape n) (b : Fin n × ℕ) : ℚ :=
  a * (arm s b : ℚ) + (leg s b : ℚ) + 1

def hookProduct {n : ℕ} (a : ℚ) (s : Shape n) (upper : Finset (Fin n × ℕ)) : ℚ :=
  ∏ b ∈ boxes s, if b ∈ upper then upperHook a s b else lowerHook a s b

abbrev JackPolynomial (n : ℕ) := MvPolynomial (Fin n) ℚ

/-- Interpolation in the space of polynomials symmetric in the shifted
coordinates xᵢ - i/a. -/
def IsShiftedJack {n : ℕ} (a : ℚ) (s : Shape n) (P : JackPolynomial n) : Prop :=
  P.totalDegree ≤ size s ∧
  (∀ (e : Equiv.Perm (Fin n)) (x : Fin n → ℚ),
    MvPolynomial.eval x P = MvPolynomial.eval
      (fun i => x (e i) + (((i.val : ℚ) - ((e i).val : ℚ)) / a)) P) ∧
  ∀ t : Shape n, Antitone t → size t ≤ size s →
    MvPolynomial.eval (fun i => (t i : ℚ)) P =
      if t = s then hookProduct a s (boxes s) / a ^ size s else 0

def boundedParts {n d : ℕ} (t : Fin n → Fin (d + 1)) : Shape n := fun i => (t i).val

abbrev BoundedPartition (n d : ℕ) :=
  {t : Fin n → Fin (d + 1) // Antitone (boundedParts t) ∧ size (boundedParts t) ≤ d}

def IsProductCoefficient {n : ℕ} (a : ℚ) (s t v : Shape n) (c : ℚ) : Prop :=
  let d := size s + size t
  ∃ (P Q : JackPolynomial n) (basis : BoundedPartition n d → JackPolynomial n)
    (coefficient : BoundedPartition n d → ℚ) (index : BoundedPartition n d),
    IsShiftedJack a s P ∧ IsShiftedJack a t Q ∧
    (∀ j, IsShiftedJack a (boundedParts j.val) (basis j)) ∧
    P * Q = (∑ j, MvPolynomial.C (coefficient j) * basis j) ∧
    boundedParts index.val = v ∧ coefficient index = c

theorem main : ∀ (n : ℕ) (s t v : Shape n), Antitone s → Antitone t → Antitone v →
    IsProductCoefficient 1 s t v 1 →
    ∃ U V W : Finset (Fin n × ℕ),
      U ⊆ boxes s ∧ V ⊆ boxes t ∧ W ⊆ boxes v ∧
      U.card + V.card + W.card = size v ∧
      ∀ a c : ℚ, 0 < a → IsProductCoefficient a s t v c →
        hookProduct a s ∅ * hookProduct a t ∅ * hookProduct a v (boxes v) * c =
          hookProduct a s U * hookProduct a t V * hookProduct a v W := by
  sorry

end OMA.S_arxiv_2309_13870
