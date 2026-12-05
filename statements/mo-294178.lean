import Mathlib

open Filter Finset
open scoped Topology

namespace OMA.S_mo_294178

def blockCount (m w : ℕ) : ℕ := (m-1)/w+1

def pack (w : ℕ) (f : Fin w → Bool) : BitVec w :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast (by simp)

def validMask (m w k : ℕ) : BitVec w :=
  pack w (fun i ↦ decide (k*w+i.val < m))

/-- Each column and Boolean value is preprocessed as a sequence of masks. -/
def columnMask {m n : ℕ} (M : Fin m → Fin n → Bool) (w : ℕ)
    (j : Fin n) (b : Bool) (k : ℕ) : BitVec w :=
  pack w fun i ↦ if h : k*w+i.val < m then M ⟨k*w+i.val, h⟩ j == b else false

def queryMask {m n : ℕ} (M : Fin m → Fin n → Bool) (w k : ℕ)
    (query : List (Fin n × Bool)) : BitVec w :=
  query.foldr (fun q mask ↦ columnMask M w q.1 q.2 k &&& mask) (validMask m w k)

def firstLive {w : ℕ} (bits : ℕ → BitVec w) : List ℕ → Option (ℕ × BitVec w)
  | [] => none
  | k :: ks =>
    let word := bits k
    if word = 0 then firstLive bits ks else some (k, word)

def findRow {m n : ℕ} (M : Fin m → Fin n → Bool) (w : ℕ)
    (query : List (Fin n × Bool)) : Option ℕ :=
  (firstLive (fun k ↦ queryMask M w k query) (List.range (blockCount m w))).bind
    (fun (k, word) ↦ ((List.range w).find? word.getLsbD).map (fun i ↦ k*w+i))

def agrees {m n : ℕ} (M : Fin m → Fin n → Bool) (query : List (Fin n × Bool))
    (r : Fin m) : Prop :=
  ∀ p ∈ query, M r p.1 = p.2

/-- The arithmetic work bound for one packed query, including the input and final bit scan. -/
def wordWork (m w s : ℕ) : ℕ := s + (2*s+2)*blockCount m w + w

def chosenWidth (m n : ℕ) : ℕ := min m (1+n.log2)

inductive ProbeTree (s n : ℕ) where
  | answer (row : Bool)
  | read (j : Fin s) (next : Fin n × Bool → ProbeTree s n)

def result {s n : ℕ} (Q : Fin s → Fin n × Bool) : ProbeTree s n → Bool
  | .answer b => b
  | .read j k => result Q (k (Q j))

def inspected {s n : ℕ} (Q : Fin s → Fin n × Bool) : ProbeTree s n → Finset (Fin s)
  | .answer _ => ∅
  | .read j k => insert j (inspected Q (k (Q j)))

def sparseRow {n : ℕ} (c : Fin n) (r : Bool) (j : Fin n) : Bool :=
  if j = c then r else false

theorem main :
    (∀ m n (M : Fin m → Fin n → Bool) (w : ℕ) (Q : List (Fin n × Bool)), 0 < w →
      (∀ r, findRow M w Q = some r → ∃ h : r < m, agrees M Q ⟨r,h⟩) ∧
      ((findRow M w Q).isSome = true ↔ ∃ r : Fin m, agrees M Q r)) ∧
    (∀ m w s, 0 < w → w ≤ m → 0 < s →
      2 * blockCount m w * w ≤ 4*m ∧
      (wordWork m w s : ℝ) / ((m : ℝ) * s) ≤ 4/(w:ℝ) + 5/(m:ℝ) + 1/(s:ℝ)) ∧
    (∀ (m n s : ℕ → ℕ), Tendsto m atTop atTop → Tendsto n atTop atTop →
      Tendsto s atTop atTop →
      Tendsto (fun k ↦ (wordWork (m k) (chosenWidth (m k) (n k)) (s k) : ℝ) /
        ((m k : ℝ) * (s k : ℝ))) atTop (𝓝 0)) ∧
    (∀ n s (c : Fin n) (T : ProbeTree s n),
      (∀ (Q : Fin s → Fin n × Bool) (r : Bool), Function.Injective (fun j ↦ (Q j).1) →
        (∀ j, (Q j).2 = sparseRow c r (Q j).1) →
        (∀ j, (Q j).2 = sparseRow c (result Q T) (Q j).1)) →
      ∀ Q : Fin s → Fin n × Bool, Function.Injective (fun j ↦ (Q j).1) →
        (∀ j, (Q j).1 ≠ c ∧ (Q j).2 = false) →
        (inspected Q T).card = s) ∧
    (∀ n s (c : Fin n), s ≤ n →
      ((Finset.univ.erase c).powersetCard s).card = (n-1).choose s ∧
      ((n-1).choose s : ℝ) / (n.choose s : ℝ) = ((n:ℝ)-s)/n) := by
  sorry

end OMA.S_mo_294178

