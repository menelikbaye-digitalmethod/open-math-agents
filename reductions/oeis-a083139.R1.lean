import OMAStatements.S_oeis_a083139

-- Reduction oeis-a083139.R1 of A083139: Primes in A083137.
-- Credit: @julianibarz
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a083139_R1

open OMA.S_oeis_a083139

-- The existence theorem for A083137, proved in proofs/oeis-a083137.lean.
def H1 : Prop := ∃ a : ℕ → ℕ, IsA083137 a

-- The conjecture in OEIS A113576 implies this cofinal-length version.
def H2 : Prop :=
  ∀ B : ℕ, ∃ L > B, Odd L ∧ ∃ p : ℕ,
    p.Prime ∧ palindrome p ∧ (Nat.digits 10 p).length = L ∧ L ∣ p - 1

lemma prime_mem_range_iff {a : ℕ → ℕ} (ha : IsA083137 a) {p : ℕ} (hp : p.Prime) :
    p ∈ Set.range a ↔ palindrome p := by
  constructor
  · rintro ⟨i, rfl⟩
    cases i with
    | zero => exact (hp.ne_one ha.1).elim
    | succ n => exact ((ha.2 n).1).1
  · intro hpal
    have hstep (n : ℕ) : a n < a (n + 1) := ((ha.2 n).1.2 n le_rfl).1
    have hmono : StrictMono a := strictMono_nat_of_lt_succ hstep
    have hbound (n : ℕ) : n + 1 ≤ a n := by
      induction n with
      | zero => simp [ha.1]
      | succ n ih => have := hstep n; omega
    have reach (n : ℕ) : p ≤ a n → p ∈ Set.range a := by
      induction n with
      | zero =>
        rw [ha.1]
        have := hp.two_le
        intro h
        omega
      | succ n ih =>
        intro hnext
        by_cases hprev : p ≤ a n
        · exact ih hprev
        have heligible : eligible a n p := by
          refine ⟨hpal, fun i hi => ?_⟩
          have hlt : a i < p := (hmono.monotone hi).trans_lt (lt_of_not_ge hprev)
          refine ⟨hlt, hp.coprime_iff_not_dvd.mpr fun hd => ?_⟩
          have hpos : 0 < a i := (Nat.succ_pos i).trans_le (hbound i)
          exact (not_le_of_gt hlt) (Nat.le_of_dvd hpos hd)
        exact ⟨n + 1, le_antisymm ((ha.2 n).2 heligible) hnext⟩
    exact reach p ((Nat.le_succ p).trans (hbound p))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a083139.main := by
  rintro ⟨a, ha⟩ hlengths
  refine ⟨a, ha, Set.Infinite.of_image (fun p : ℕ => (Nat.digits 10 p).length) ?_⟩
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨L, hL, _, p, hp, hpal, hlen, _⟩ := hlengths B
  exact ⟨L, ⟨p, ⟨hp, (prime_mem_range_iff ha hp).mpr hpal⟩, hlen⟩, hL⟩

end OMA.R_oeis_a083139_R1
