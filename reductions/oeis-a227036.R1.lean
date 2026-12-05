import OMAStatements.S_oeis_a227036

/-!
Count oriented sides of dragon edges. An enclosed unit square accounts
for exactly four sides removed from the two sides of every traced edge.
The resulting perimeter recurrence follows from the square recurrence
recorded for https://oeis.org/A003230.
-/

namespace OMA.R_oeis_a227036_R1

open OMA.S_oeis_a227036 Finset

private def squareEdge (s : ℤ × ℤ) (i : Fin 4) : GridEdge :=
  ![.horiz s.1 s.2, .horiz s.1 (s.2 + 1),
    .vert s.1 s.2, .vert (s.1 + 1) s.2] i

private def squares (n : ℕ) : Finset (ℤ × ℤ) :=
  ((dragonEdges n).image side1).filter fun s =>
    ∀ i : Fin 4, squareEdge s i ∈ dragonEdges n

private def incidentSquare : GridEdge × Bool → (ℤ × ℤ) × Fin 4
  | (.horiz x y, false) => ((x, y), 0)
  | (.horiz x y, true) => ((x, y - 1), 1)
  | (.vert x y, false) => ((x, y), 2)
  | (.vert x y, true) => ((x - 1, y), 3)

private def orientedEdge (q : (ℤ × ℤ) × Fin 4) : GridEdge × Bool :=
  (squareEdge q.1 q.2, q.2 == 1 || q.2 == 3)

private theorem oriented_incident (e : GridEdge × Bool) :
    orientedEdge (incidentSquare e) = e := by
  rcases e with ⟨e, b⟩
  cases e <;> cases b <;> simp [orientedEdge, incidentSquare, squareEdge]

private theorem incident_oriented (q : (ℤ × ℤ) × Fin 4) :
    incidentSquare (orientedEdge q) = q := by
  rcases q with ⟨s, i⟩
  obtain ⟨x, y⟩ := s
  fin_cases i <;> simp [orientedEdge, incidentSquare, squareEdge]

private theorem incident_square (e : GridEdge × Bool) :
    (incidentSquare e).1 = if e.2 then side2 e.1 else side1 e.1 := by
  rcases e with ⟨e, b⟩
  cases e <;> cases b <;> rfl

private theorem complete_square_bounded (n : ℕ) (s : ℤ × ℤ)
    (h : ∀ i : Fin 4, squareEdge s i ∈ dragonEdges n) : ¬ IsExterior n s := by
  have noStep (t : ℤ × ℤ) : ¬ DualAdj n s t := by
    rintro ⟨e, he, sides⟩
    rcases sides with ⟨hs, _⟩ | ⟨_, hs⟩
    · subst s
      cases e with
      | horiz x y => exact he (by simpa [squareEdge, side1] using h 0)
      | vert x y => exact he (by simpa [squareEdge, side1] using h 2)
    · subst s
      cases e with
      | horiz x y => exact he (by simpa [squareEdge, side2] using h 1)
      | vert x y => exact he (by simpa [squareEdge, side2] using h 3)
  have onlySelf {t : ℤ × ℤ} (path : Relation.ReflTransGen (DualAdj n) s t) : t = s := by
    induction path with
    | refl => rfl
    | tail _ hlast ih =>
      rw [ih] at hlast
      exact (noStep _ hlast).elim
  intro hExterior
  obtain ⟨t, ht, path⟩ := hExterior (s.1.natAbs + s.2.natAbs + 1)
  rw [onlySelf path] at ht
  omega

private theorem sides_count (n : ℕ) (h : ∀ s, ¬ IsExterior n s →
    ∀ i : Fin 4, squareEdge s i ∈ dragonEdges n) :
    dragonPerimeter n + 4 * (squares n).card = 2 * (dragonEdges n).card := by
  classical
  let edges := dragonEdges n ×ˢ (univ : Finset Bool)
  let isOutside (e : GridEdge × Bool) := IsExterior n (incidentSquare e).1
  have hs (s : ℤ × ℤ) : s ∈ squares n ↔ ¬ IsExterior n s := by
    constructor
    · intro hm
      exact complete_square_bounded n s (mem_filter.mp hm).2
    · intro hm
      have hall := h s hm
      exact mem_filter.mpr ⟨mem_image.mpr ⟨squareEdge s 0, hall 0, rfl⟩, hall⟩
  have hOut : (edges.filter isOutside).card = dragonPerimeter n := by
    rw [card_eq_sum_ones, sum_filter, sum_product]
    unfold dragonPerimeter
    apply sum_congr rfl
    intro e _
    rw [Fintype.sum_bool]
    simp [isOutside, incident_square, add_comm]
  have hIn : (edges.filter (fun e => ¬ isOutside e)).card = (squares n).card * 4 := by
    calc
      _ = ((squares n) ×ˢ (univ : Finset (Fin 4))).card := by
        refine card_nbij' incidentSquare orientedEdge ?_ ?_
          (fun e _ => oriented_incident e) (fun q _ => incident_oriented q)
        · intro e he
          exact mem_product.mpr ⟨(hs _).mpr (mem_filter.mp he).2, mem_univ _⟩
        · intro q hq
          have hm := (mem_filter.mp (mem_product.mp hq).1).2
          refine mem_filter.mpr ⟨mem_product.mpr ⟨hm q.2, mem_univ _⟩, ?_⟩
          simpa only [isOutside, incident_oriented] using (hs _).mp (mem_product.mp hq).1
      _ = _ := by simp
  have hf := edges.card_filter_add_card_filter_not isOutside
  rw [hOut, hIn] at hf
  have ht : edges.card = (dragonEdges n).card * 2 := by simp [edges]
  rw [ht] at hf
  omega

private theorem trace_length (p d : ℤ × ℤ) (ts : List Bool) :
    (traceEdges p d ts).length = ts.length + 1 := by
  induction ts generalizing p d with
  | nil => rfl
  | cons t ts ih => simp [traceEdges, ih, Nat.add_comm]

private theorem turn_length (n : ℕ) : (dragonTurns n).length + 1 = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [dragonTurns, List.length_append, List.length_cons, List.length_nil,
      List.length_map, List.length_reverse, pow_succ]
    omega

private def candidate (n : ℕ) : ℤ := 2 * 2 ^ n - 4 * (squares n).card

private theorem candidate_eq (h : ∀ n : ℕ, ((squares (n + 3)).card : ℤ) =
    (squares (n + 2)).card + 2 * (squares n).card + 2 ^ n - 1)
    (n : ℕ) : candidate n = a227036 n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hsmall : n < 4
    · interval_cases n <;> decide +kernel
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
      rw [a227036, ← ih (m + 3) (by omega), ← ih (m + 2) (by omega),
        ← ih (m + 1) (by omega), ← ih m (by omega)]
      have hc := h m
      have hc' := h (m + 1)
      change ((squares (m + 4)).card : ℤ) = _ at hc'
      unfold candidate
      simp only [pow_succ] at hc hc' ⊢
      linarith

/-- Every bounded region in the dual grid consists of one unit square. -/
def H1 : Prop := ∀ n s, ¬ IsExterior n s →
  ∀ i : Fin 4, squareEdge s i ∈ dragonEdges n

/-- The dragon visits every unoriented edge at most once. -/
def H2 : Prop := ∀ n : ℕ, (traceEdges (0, 0) (1, 0) (dragonTurns n)).Nodup

/-- Inhomogeneous recurrence for the complete unit squares, starting at level zero. -/
def H3 : Prop := ∀ n : ℕ, ((squares (n + 3)).card : ℤ) =
  (squares (n + 2)).card + 2 * (squares n).card + 2 ^ n - 1

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a227036.main := by
  intro h1 h2 h3 n
  have he : (dragonEdges n).card = 2 ^ n := by
    unfold dragonEdges
    rw [List.toFinset_card_of_nodup (h2 n), trace_length, turn_length]
  have hs := sides_count n (h1 n)
  rw [he] at hs
  have hs' : (dragonPerimeter n : ℤ) + 4 * (squares n).card = 2 * 2 ^ n := by
    exact_mod_cast hs
  rw [← candidate_eq h3 n, candidate]
  omega

end OMA.R_oeis_a227036_R1
