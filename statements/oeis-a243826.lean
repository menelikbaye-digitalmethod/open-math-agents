import Mathlib

namespace OMA.S_oeis_a243826

abbrev Grid (n : ℕ) := Fin n × Fin n → Bool

def white {n : ℕ} (g : Grid n) (r c : ℕ) : Bool :=
  if hr : r < n then
    if hc : c < n then g (⟨r, hr⟩, ⟨c, hc⟩) else false
  else false

def across {n : ℕ} (g : Grid n) (p : Fin n × Fin n) : Bool :=
  g p && (p.2.val == 0 || !white g p.1.val (p.2.val - 1))

def down {n : ℕ} (g : Grid n) (p : Fin n × Fin n) : Bool :=
  g p && (p.1.val == 0 || !white g (p.1.val - 1) p.2.val)

def adjacent {n : ℕ} (g : Grid n) (p q : Fin n × Fin n) : Prop :=
  g p = true ∧ g q = true ∧
    ((p.1 = q.1 ∧ (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val)) ∨
      (p.2 = q.2 ∧ (p.1.val + 1 = q.1.val ∨ q.1.val + 1 = p.1.val)))

def legal {n : ℕ} (g : Grid n) : Prop :=
  (∀ p, g p = white g (n - 1 - p.1.val) (n - 1 - p.2.val)) ∧
  (∀ p, across g p = true →
    white g p.1.val (p.2.val + 1) = true ∧ white g p.1.val (p.2.val + 2) = true) ∧
  (∀ p, down g p = true →
    white g (p.1.val + 1) p.2.val = true ∧ white g (p.1.val + 2) p.2.val = true) ∧
  (∀ p q, g p = true → g q = true → Relation.ReflTransGen (adjacent g) p q)

def clues {n : ℕ} (g : Grid n) : ℕ :=
  (Finset.univ.filter (fun p => across g p = true)).card +
    (Finset.univ.filter (fun p => down g p = true)).card

noncomputable def maximum (n : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun g : Grid n => legal g)).sup clues

theorem main :
    (∀ n : ℕ, 5 ≤ n → n ≠ 7 → n ≠ 11 → n ≠ 19 →
      maximum n = maximum (n - 4) + 4 * (n - 3) -
        (if n % 8 = 1 ∨ n % 8 = 7 then 2 else 0)) ∧
    (∀ n : ℕ, n % 4 = 2 → maximum n = 2 * n * ((n + 1) / 4)) := by
  sorry

end OMA.S_oeis_a243826
