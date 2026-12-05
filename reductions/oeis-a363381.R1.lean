import OMAStatements.S_oeis_a363381

-- Reduction oeis-a363381.R1 of A363381: a(n) is the number of distinct n-cell patterns (or quasi-polyominoes) that tile an n X n square.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A363381: the prime direction is Andrew Young's conjecture

The entry states two conjectures and M. F. Hasler notes that they are equivalent. This file makes
that remark formal. The target (Young and Young) says: an odd `n ≥ 3` is prime iff all `n`-cell
patterns of the `n × n` board are congruent. It follows from

* `H1`: the bar `{(i, 0) : i < n}` is an `n`-cell pattern (stack `n` translates of it);
* `H2`, Andrew Young's conjecture: for an odd prime `p`, every `p`-cell pattern is congruent to
  the bar. This is the open core. It has been checked only for `p = 3, 5, 7`;
* `H3`: for odd composite `n ≥ 3` some `n`-cell pattern is not congruent to the bar (the
  `a × b` rectangle with `a = minFac n`, `b = n / a`, both at least `3`).

`main` proves that congruence is symmetric and transitive. A `Motion` is a signed permutation of
the two coordinates, so it has an explicit inverse and composition, and its action is additive.
With that, `main` assembles both directions.
-/

namespace OMA.R_oeis_a363381_R1
open OMA.S_oeis_a363381

/-- The `1 × n` bar `{(i, 0) : i < n}` is an `n`-cell pattern of the `n × n` board. -/
def H1 : Prop :=
  ∀ n : ℕ, IsPattern n ((Finset.range n).image (fun i : ℕ => ((i : ℤ), (0 : ℤ))))

/-- Andrew Young's conjecture: for an odd prime `p`, every `p`-cell pattern of the `p × p` board
is congruent to the bar. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → Odd p → ∀ Q : Finset Cell, IsPattern p Q →
    Congruent ((Finset.range p).image (fun i : ℕ => ((i : ℤ), (0 : ℤ)))) Q

/-- For odd composite `n ≥ 3`, some `n`-cell pattern of the `n × n` board is not congruent to the
bar (for instance an `a × b` rectangle with `1 < a ≤ b < n`, `a * b = n`). -/
def H3 : Prop :=
  ∀ n : ℕ, Odd n → 3 ≤ n → ¬ n.Prime → ∃ Q : Finset Cell, IsPattern n Q ∧
    ¬ Congruent ((Finset.range n).image (fun i : ℕ => ((i : ℤ), (0 : ℤ)))) Q

/-- The linear part of a motion is additive. -/
theorem move_add (m : Motion) (c d : Cell) : m.move (c + d) = m.move c + m.move d := by
  obtain ⟨s, a, b⟩ := m
  obtain ⟨c1, c2⟩ := c
  obtain ⟨d1, d2⟩ := d
  cases s <;> cases a <;> cases b <;> refine Prod.ext ?_ ?_ <;> simp [Motion.move] <;> ring

/-- Every motion has an inverse motion. -/
theorem move_inv (m : Motion) : ∃ m' : Motion, ∀ c : Cell, m'.move (m.move c) = c := by
  obtain ⟨s, a, b⟩ := m
  refine ⟨⟨s, if s then b else a, if s then a else b⟩, ?_⟩
  rintro ⟨c1, c2⟩
  cases s <;> cases a <;> cases b <;> simp [Motion.move]

/-- Two motions compose to a motion. -/
theorem move_comp (m1 m2 : Motion) :
    ∃ m3 : Motion, ∀ c : Cell, m3.move c = m2.move (m1.move c) := by
  obtain ⟨s1, a1, b1⟩ := m1
  obtain ⟨s2, a2, b2⟩ := m2
  refine ⟨⟨xor s1 s2, if s2 then xor a2 b1 else xor a2 a1,
    if s2 then xor b2 a1 else xor b2 b1⟩, ?_⟩
  rintro ⟨c1, c2⟩
  cases s1 <;> cases a1 <;> cases b1 <;> cases s2 <;> cases a2 <;> cases b2 <;>
    simp [Motion.move]

theorem congruent_symm {P Q : Finset Cell} (h : Congruent P Q) : Congruent Q P := by
  obtain ⟨m, v, rfl⟩ := h
  obtain ⟨m', hm'⟩ := move_inv m
  refine ⟨m', -(m'.move v), ?_⟩
  have hid : ((fun c : Cell => m'.move c + -(m'.move v)) ∘ fun c : Cell => m.move c + v) = id := by
    funext c
    simp only [Function.comp_apply, id_eq, move_add, hm', add_neg_cancel_right]
  simp only [copy, Finset.image_image]
  rw [hid, Finset.image_id]

theorem congruent_trans {P Q R : Finset Cell} (h1 : Congruent P Q) (h2 : Congruent Q R) :
    Congruent P R := by
  obtain ⟨m1, v1, rfl⟩ := h1
  obtain ⟨m2, v2, rfl⟩ := h2
  obtain ⟨m3, hm3⟩ := move_comp m1 m2
  refine ⟨m3, m2.move v1 + v2, ?_⟩
  have hf : ((fun c : Cell => m2.move c + v2) ∘ fun c : Cell => m1.move c + v1) =
      fun c : Cell => m3.move c + (m2.move v1 + v2) := by
    funext c
    simp only [Function.comp_apply, move_add, hm3, add_assoc]
  simp only [copy, Finset.image_image]
  rw [hf]

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a363381.main := by
  intro h1 h2 h3 n hodd hn
  constructor
  · intro hp
    exact ⟨_, h1 n, h2 n hp hodd⟩
  · rintro ⟨P, -, huniq⟩
    by_contra hnp
    obtain ⟨Q, hQ, hnc⟩ := h3 n hodd hn hnp
    exact hnc (congruent_trans (congruent_symm (huniq _ (h1 n))) (huniq _ hQ))

end OMA.R_oeis_a363381_R1
