import Mathlib

namespace OMA.S_mo_141377

abbrev MatrixN (N : ℕ) := Option (Fin N) → Option (Fin N) → ℕ

def bits {N : ℕ} (column : Fin N → Bool) : Option (Fin N) → Bool
  | none => false
  | some i => column i

def distance {L : ℕ} (u v : Fin L → Bool) : ℕ :=
  ∑ c, if u c = v c then 0 else 1

def packing {N : ℕ} (W : ℕ) (d : Fin N → Fin N → ℕ) : ℕ :=
  ((Finset.univ : Finset (Finset (Fin N))).filter fun A =>
    ∀ i ∈ A, ∀ j ∈ A, i ≠ j → 2*W ≤ d i j).sup Finset.card

def degree {N : ℕ} (countSelf : Bool) (W : ℕ) (d : Fin N → Fin N → ℕ) (i : Fin N) : ℕ :=
  (Finset.univ.filter fun j => (countSelf = true ∨ j ≠ i) ∧ d i j < 2*W).card

def attainable (N L W D a : ℕ) (countSelf : Bool) : Prop :=
  ∃ v : Fin N → Fin L → Bool,
    Function.Injective v ∧ (∀ i, distance (fun _ => false) (v i) = W) ∧
    (∀ i, degree countSelf W (fun i j => distance (v i) (v j)) i = D) ∧
    packing W (fun i j => distance (v i) (v j)) = a

def step {N : ℕ} (B : ℕ) (s : MatrixN N) (u : Fin N → Bool) : MatrixN N :=
  fun i j => min B (s i j + if bits u i = bits u j then 0 else 1)

def states (N B : ℕ) : ℕ → Finset (MatrixN N)
  | 0 => {fun _ _ => 0}
  | L+1 => (states N B L).biUnion fun s =>
      (Finset.univ : Finset (Fin N → Bool)).image (step B s)

def spectrum (N L W D : ℕ) (countSelf : Bool) : Finset ℕ :=
  ((states N (2*W+1) L).filter fun s =>
    (∀ i j : Fin N, i ≠ j → 0 < s (some i) (some j)) ∧
    (∀ i : Fin N, s none (some i) = W) ∧
    (∀ i, degree countSelf W (fun a b => s (some a) (some b)) i = D)).image
    (fun s => packing W (fun a b => s (some a) (some b)))

theorem main : ∀ p k w N : ℕ, p.Prime → 2 ≤ w → ∀ a : ℕ, ∀ countSelf : Bool,
    attainable N (p^k) (w^k) ((2*w-1)^k-1) a countSelf ↔
    a ∈ spectrum N (p^k) (w^k) ((2*w-1)^k-1) countSelf := by
  sorry

end OMA.S_mo_141377
