import Mathlib

/-!
# Binäre Core-Partitionen

Quelle: https://mathoverflow.net/questions/402670/enumerating-multi-core-binary-partitions

Eine Partition wird durch die Multimenge ihrer Zeilenlängen bestimmt. In einer Gruppe von
Zeilen der Länge `p` nummeriert `r` die Zeilen von unten ab null, `c` die Spalten ab eins.
Die Hakenlänge ist `hookBase P p c + r`. Die leere Partition zählt mit.
-/

namespace OMA.S_mo_402670

def hookBase (P : Multiset ℕ) (p c : ℕ) : ℕ :=
  p - c + 1 + (P.filter (fun q => c ≤ q ∧ q < p)).card

def IsCore (s : ℕ) (P : Multiset ℕ) : Prop :=
  ∀ p ∈ P, ∀ c, 1 ≤ c → c ≤ p → ∀ r, r < P.count p →
    hookBase P p c + r ≠ s ∧ hookBase P p c + r ≠ s + 1

def IsBinaryCore (s : ℕ) (P : Multiset ℕ) : Prop :=
  (∀ p ∈ P, ∃ j : ℕ, p = 2 ^ j) ∧ IsCore s P

/-- Höchstens so viele neue Zeilen der Länge `p` dürfen über die kleineren Zeilen. -/
def room (s p : ℕ) (P : Multiset ℕ) : ℕ :=
  ((List.range p).map (fun j =>
    let b := hookBase P p (j + 1)
    if b ≤ s + 1 then s - b else s)).foldr min s

/-- Numerische Rekursion über die nächsten `k` Zweierpotenzen, beginnend bei `2^i`. -/
def countFrom (s : ℕ) : ℕ → ℕ → Multiset ℕ → ℕ
  | 0, _, _ => 1
  | k + 1, i, P => ((List.range (room s (2 ^ i) P + 1)).map (fun m =>
      countFrom s k (i + 1) (Multiset.replicate m (2 ^ i) + P))).sum

def total (s : ℕ) : ℕ := countFrom s (Nat.log 2 (2 * s - 1) + 1) 0 0

theorem main : (∀ s : ℕ, 1 ≤ s → {P : Multiset ℕ | IsBinaryCore s P}.ncard = total s) ∧
    total 13 = 1233 := by
  sorry

end OMA.S_mo_402670
