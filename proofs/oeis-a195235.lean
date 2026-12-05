import OMAStatements.S_oeis_a195235
import Mathlib

/-!
Proof. `nb`: any two distinct cells p, q of the triangle have a king-move neighbour r of p that is
strictly closer to q (finite check), so by induction on the king distance the entries of a valid
array differ by at most 4 (`sp`). Hence (`st`) for m >= 3 the arrays with entries in 0..m+1 split
into those avoiding m+1 (the arrays with entries in 0..m) and those reaching m+1, which are the
translates by m-3 of the arrays in 0..4 reaching 4. So a(m+1) - a(m) is constant for m >= 3.
-/

open OMA.S_oeis_a195235

def D (p q : Cell) := max (Nat.dist p.1.1 q.1.1) (Nat.dist p.1.2 q.1.2)

theorem nb : ∀ p q : Cell, D p q ≤ 4 ∧ (p = q ∨ ∃ r : Cell, Adj p.1 r.1 ∧ D r q < D p q) := by
  unfold Adj D; decide

theorem sp {n} {f : Cell → Fin (n + 1)} (hf : Good f) (p q : Cell) : (f p : ℕ) ≤ f q + 4 := by
  suffices (f p : ℕ) ≤ f q + D p q by have := (nb p q).1; omega
  induction h : D p q using Nat.strong_induction_on generalizing p with
  | _ d ih =>
    obtain rfl | ⟨r, ha, hr⟩ := (nb p q).2
    · simp
    · have := abs_le.1 (hf p r ha)
      have := ih _ (h ▸ hr) r rfl
      omega

open Classical in
theorem st (m : ℕ) (hm : 3 ≤ m) : a (m + 1) = a m +
    Fintype.card {g : {g : Cell → Fin 5 // Good g} // ∃ p, (g.1 p : ℕ) = 4} := by
  unfold a
  rw [← Fintype.card_congr (Equiv.sumCompl fun x : {f : Cell → Fin (m + 1 + 1) // Good f} =>
    ∃ p, (x.1 p : ℕ) = m + 1), Fintype.card_sum, add_comm]
  refine congrArg₂ _ ?_ ?_
  · exact Fintype.card_congr ⟨fun x => ⟨fun p => ⟨x.1.1 p, by
        have := (x.1.1 p).2; have : (x.1.1 p : ℕ) ≠ m + 1 := fun e => x.2 ⟨p, e⟩; omega⟩, x.1.2⟩,
      fun g => ⟨⟨fun p => ⟨g.1 p, by have := (g.1 p).2; omega⟩, g.2⟩, fun ⟨p, h⟩ => (g.1 p).2.ne h⟩,
      fun _ => rfl, fun _ => rfl⟩
  · exact Fintype.card_congr ⟨fun x => ⟨⟨fun p => ⟨x.1.1 p - (m - 3), by
          obtain ⟨q, h⟩ := x.2; have := sp x.1.2 q p; have := (x.1.1 p).2; omega⟩, fun p q h => by
          obtain ⟨r, e⟩ := x.2
          have := sp x.1.2 r p; have := sp x.1.2 r q; have := abs_le.1 (x.1.2 p q h)
          rw [abs_le]; dsimp only; omega⟩, by
          obtain ⟨q, h⟩ := x.2; exact ⟨q, by dsimp only; omega⟩⟩,
      fun g => ⟨⟨fun p => ⟨g.1.1 p + (m - 3), by have := (g.1.1 p).2; omega⟩, fun p q h => by
          have := abs_le.1 (g.1.2 p q h)
          rw [abs_le]; dsimp only; omega⟩, by
          obtain ⟨q, h⟩ := g.2; exact ⟨q, by dsimp only; omega⟩⟩,
      fun ⟨⟨f, hf⟩, q, h⟩ => by
        ext p; have := sp hf q p; dsimp only at h ⊢; omega,
      fun g => by ext p; simp⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a195235.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have h1 := st (m + 1) (by omega)
  have h2 := st m (by omega)
  show (a (m + 1 + 1) : ℤ) = 2 * a (m + 1) - a m
  omega
