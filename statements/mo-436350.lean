import Mathlib

/-!
# Comparing a residue tuple with half the modulus

Source: https://mathoverflow.net/questions/436350
Credit: @marcusbuffett

For repeated queries, precompute one table per prime. Each entry is the CRT
representative for a residue in one coordinate and zero in all others. A
query adds the table entries, with at most one subtraction of N per entry,
and compares with a threshold. No online multiplications or inverses are needed.
-/

namespace OMA.S_mo_436350

def lookup {k : ℕ} (p : Fin k → ℕ) (hp : ∀ i, p i ≠ 0)
    (hc : (List.finRange k).Pairwise (fun i j => (p i).Coprime (p j)))
    (i : Fin k) (r : ℕ) : ℕ :=
  Nat.chineseRemainderOfList (fun j => if j = i then r else 0) p (List.finRange k) hc

def combine (N : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: tail =>
    let s := a + combine N tail
    if N ≤ s then s - N else s

theorem main :
    ∀ (k : ℕ) (p : Fin k → ℕ) (hp : ∀ i, p i ≠ 0)
      (hc : (List.finRange k).Pairwise (fun i j => (p i).Coprime (p j))),
      (∀ i, (p i).Prime ∧ Odd (p i)) →
      let N := (List.ofFn p).prod
      ∀ z : ℕ, 0 < z → z < N →
        (combine N (List.ofFn (fun i => lookup p hp hc i (z % p i))) <
          (N + 1) / 2 ↔ 2 * z < N) := by sorry

end OMA.S_mo_436350
