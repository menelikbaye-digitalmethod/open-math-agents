import Mathlib
/-! # Algebraic logical structure
Source: https://mathoverflow.net/questions/438224 -/
namespace OMA.S_mo_438224
inductive Modal (P : Type) : Type
  | atom : P → Modal P
  | bot : Modal P
  | imp : Modal P → Modal P → Modal P
  | box : Modal P → Modal P

def satisfies {W P : Type} (R : W → W → Prop) (V : P → W → Prop) : Modal P → W → Prop
  | .atom p, w => V p w
  | .bot, _ => False
  | .imp p q, w => satisfies R V p w → satisfies R V q w
  | .box p, w => ∀ v, R w v → satisfies R V p v

inductive Clause : ℕ → ℕ → Type
  | eq {n k} : Fin n → Fin n → Clause n k
  | rel {n k} : Fin n → Fin n → Clause n k
  | holds {n k} : Fin n → Fin k → Clause n k
  | bot {n k} : Clause n k
  | imp {n k} : Clause n k → Clause n k → Clause n k
  | allWorld {n k} : Clause (n+1) k → Clause n k
  | allProp {n k} : Clause n (k+1) → Clause n k

def denote {W P : Type} (R : W → W → Prop) (V : P → W → Prop) :
    {n k : ℕ} → Clause n k → (Fin n → W) → (Fin k → Modal P) → Prop
  | _, _, .eq i j, x, _ => x i = x j
  | _, _, .rel i j, x, _ => R (x i) (x j)
  | _, _, .holds i j, x, p => satisfies R V (p j) (x i)
  | _, _, .bot, _, _ => False
  | _, _, .imp a b, x, p => denote R V a x p → denote R V b x p
  | _, _, .allWorld a, x, p => ∀ w, denote R V a (Fin.cases w x) p
  | _, _, .allProp a, x, p => ∀ q, denote R V a x (Fin.cases q p)

def mismatch {W P : Type} (R : W → W → Prop) (V : P → W → Prop)
    {n : ℕ} (φ : Clause n 1) (x : Fin n → W) (q : Modal P) : Set W :=
  {w | ¬ (satisfies R V q w ↔ denote R V φ x (fun _ => q))}

def IsALM {W P : Type} (R : W → W → Prop) (V : P → W → Prop)
    {m : ℕ} (n : Fin m → ℕ) (Φ : (i : Fin m) → Clause (n i) 1)
    (A : (i : Fin m) → (Fin (n i) → W) → W) : Prop :=
  ∀ i x q, satisfies R V q (A i x) ↔ denote R V (Φ i) x (fun _ => q)

theorem main :
    ∀ {W P : Type} (R : W → W → Prop) (V : P → W → Prop)
      {m : ℕ} (n : Fin m → ℕ) (Φ : (i : Fin m) → Clause (n i) 1),
    (∀ A, IsALM R V n Φ A ↔
      ∀ i x, A i x ∉ ⋃ q, mismatch R V (Φ i) x q) ∧
    ((¬ ∃ A, IsALM R V n Φ A) ↔
      ∃ i x, (⋃ q, mismatch R V (Φ i) x q) = Set.univ) ∧
    (∀ [Fintype W], (¬ ∃ A, IsALM R V n Φ A) ↔
      ∃ i x, ∃ s : Finset (Modal P), s.card ≤ Fintype.card W ∧
        (⋃ q ∈ s, mismatch R V (Φ i) x q) = Set.univ) := by sorry
end OMA.S_mo_438224
