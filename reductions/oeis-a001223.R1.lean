import OMAStatements.S_oeis_a001223

-- Reduction of the exact prime-gap ratio conjectures.
-- Credit: @perturbedmuffin
-- M. F. Hasler suggested the prime-tuples approach in OEIS A001223 (2018).
-- The factorial dilation allows the gap separation j to be arbitrary.
-- https://oeis.org/A001223


namespace A001223

/-- A pattern on the factorial lattice with two prescribed prime-gap scales. -/
theorem exists_scaled_gap_offsets {x y j : ℕ} (hx : 0 < x) (hy : 0 < y) (hj : 0 < j) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ f 0 = 0 ∧
      f 1 - f 0 = (j + 2).factorial * x ∧
      f (j + 1) - f j = (j + 2).factorial * y ∧
      ∀ i, (j + 2).factorial ∣ f i := by
  let g (i : ℕ) := if i = 0 then x else if i = j then y else 1
  let f (i : ℕ) := (j + 2).factorial * ∑ t ∈ Finset.range i, g t
  have hstep (i : ℕ) : f (i+1) = f i + (j+2).factorial * g i := by
    simp [f, Finset.sum_range_succ, Nat.mul_add]
  have hpos (i : ℕ) : 0 < g i := by
    dsimp [g]
    split_ifs <;> omega
  refine ⟨f, strictMono_nat_of_lt_succ (fun i => ?_), by simp [f], ?_, ?_, ?_⟩
  · rw [hstep]
    exact Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.factorial_pos _) (hpos i))
  · simpa [g] using congrArg (fun z => z - f 0) (hstep 0)
  · simpa [g, hj.ne'] using congrArg (fun z => z - f j) (hstep j)
  · intro i
    exact dvd_mul_right _ _


theorem consecutive_pattern_eq_nth (f : ℕ → ℕ) (m : ℕ) (hf : StrictMono f)
    (hprime : ∀ i ≤ m, (f i).Prime)
    (hbetween : ∀ i < m, ∀ q, f i < q → q < f (i + 1) → ¬q.Prime) :
    ∃ k, ∀ i ≤ m, Nat.nth Nat.Prime (k + i) = f i := by
  obtain ⟨k, hk⟩ := Nat.subset_range_nth (hprime 0 (Nat.zero_le _))
  refine ⟨k, ?_⟩
  intro i
  induction i with
  | zero => exact fun _ => hk
  | succ i ih =>
    intro hi
    have hprev := ih (Nat.le_of_succ_le hi)
    have hstep : f i < Nat.nth Nat.Prime (k + i + 1) := by
      rw [← hprev]
      exact Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self _)
    apply le_antisymm
    · by_contra! hlarge
      have hle : f (i + 1) ≤ Nat.nth Nat.Prime (k + i) :=
        Nat.le_nth_of_lt_nth_succ hlarge (hprime (i + 1) hi)
      exact (hf (Nat.lt_succ_self i)).not_ge (hle.trans_eq hprev)
    · by_contra! hsmall
      exact hbetween i hi _ hstep hsmall
        (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (k + i + 1))

end A001223

namespace OMA.R_oeis_a001223_R1

/-- The common-slope case of Dickson's conjecture. Local admissibility of a
finite family of affine forms gives a simultaneous prime value. -/
def H1 : Prop :=
  ∀ (m A b : ℕ) (f : ℕ → ℕ), 0 < A → StrictMono f →
    (∀ p : ℕ, p.Prime → ∃ t : ℕ, ∀ i ≤ m, ¬ p ∣ A*t + b + f i) →
    ∃ t : ℕ, ∀ i ≤ m, (A*t + b + f i).Prime

/-- Isolate a finite tuple on a factorial lattice. The desired progression
makes each omitted offset composite while preserving local admissibility on
the selected offsets. The CRT construction assigns a different large prime
to every omitted position. -/
def H2 : Prop :=
  ∀ (m : ℕ) (f : ℕ → ℕ), StrictMono f → f 0 = 0 →
    (∀ i ≤ m, (m+1).factorial ∣ f i) →
    ∃ A b : ℕ, 0 < A ∧
      (∀ p : ℕ, p.Prime → ∃ t : ℕ, ∀ i ≤ m, ¬ p ∣ A*t + b + f i) ∧
      ∀ t h : ℕ, h ≤ f m → (∀ i ≤ m, h ≠ f i) → ¬ (A*t + b + h).Prime

theorem find_gap_ratio (hprime : H1) (hcover : H2) {x y j : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hj : 0 < j) :
    ∃ k, x * OMA.S_oeis_a001223.gap (k+j) = y * OMA.S_oeis_a001223.gap k := by
  obtain ⟨f, hf, hf0, hfirst, hlast, hdvd⟩ := A001223.exists_scaled_gap_offsets hx hy hj
  obtain ⟨A,b,hA,hlocal,hcomposite⟩ := hcover (j+1) f hf hf0 (fun i _ => hdvd i)
  obtain ⟨t, ht⟩ := hprime (j+1) A b f hA hf hlocal
  let z := A*t+b
  let run (i : ℕ) := z + f i
  have hrun : StrictMono run := fun _ _ hij => Nat.add_lt_add_left (hf hij) _
  have hbetween : ∀ i < j+1, ∀ q, run i < q → q < run (i+1) → ¬q.Prime := by
    intro i hi q hlo hhi
    change z + f i < q at hlo
    change q < z + f (i+1) at hhi
    have hbound := hf.monotone (show i+1 ≤ j+1 by omega)
    have hh := hcomposite t (q-z) (by omega) (by
      intro a _ h
      by_cases ha : a ≤ i
      · have := hf.monotone ha
        omega
      · have := hf.monotone (show i+1 ≤ a by omega)
        omega)
    change ¬(z + (q-z)).Prime at hh
    rwa [show z + (q-z) = q by omega] at hh
  obtain ⟨k,hk⟩ := A001223.consecutive_pattern_eq_nth run (j+1) hrun ht hbetween
  have h0 := hk 0 (by omega)
  have h1 := hk 1 (by omega)
  have hj0 := hk j (by omega)
  have hj1 := hk (j+1) le_rfl
  simp only [Nat.add_zero, ← Nat.add_assoc, run] at h0 h1 hj0 hj1
  refine ⟨k, ?_⟩
  unfold OMA.S_oeis_a001223.gap
  rw [hj1, hj0, h1, h0, Nat.add_sub_add_left, Nat.add_sub_add_left, hfirst, hlast]
  ac_rfl

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a001223.main := by
  intro hprime hcover
  exact ⟨fun _ _ hx hy => find_gap_ratio hprime hcover hx hy (by decide : 0 < 1),
    fun _ _ _ hx hy hj => find_gap_ratio hprime hcover hx hy hj⟩

end OMA.R_oeis_a001223_R1
