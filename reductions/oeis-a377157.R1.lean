import OMAStatements.S_oeis_a377157

-- Reduction oeis-a377157.R1 of A377157: a(n) = n for n <= 3; for n > 3, a(n) is the smallest unused positive number that is coprime to a(n-1) if a(n-1) is prime and copri
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a377157: injectivity, and infinitely many prime terms

`Set.BijOn a (Set.Ici 1) (Set.Ici 1)` follows from two statements.

* `H1` (provable): `a` maps `n ≥ 1` to positive values injectively. Every candidate set is nonempty: with `u, v` the
  two newest terms (both `≥ 2`, since `1` is used at the start) and `S` the sum of the terms so far,
  `u * v * (S + 1) + 1` is new and admissible when `u` or `v` is prime, and `u * v * (S + 1)` otherwise.
* `H2` (open): infinitely many terms are prime.

`main` proves surjectivity from them by a mex argument. Let `m` be missing with every smaller positive value
already used by some index `N`. Every later term exceeds `m`. Take a prime term `a n₀` with `n₀ > N + 3`; then `m`
is new, coprime to the prime `a n₀ > m`, and coprime to `a (n₀ - 1) > m` if that is prime, so `m` is admissible and
`a (n₀ + 1) ≤ m`. Every smaller positive value is already used, so `a (n₀ + 1) = m`.
-/

namespace OMA.R_oeis_a377157_R1

open OMA.S_oeis_a377157

/-- `a` maps `n ≥ 1` to positive values, injectively. -/
def H1 : Prop :=
  Set.MapsTo OMA.S_oeis_a377157.a (Set.Ici 1) (Set.Ici 1) ∧ Set.InjOn OMA.S_oeis_a377157.a (Set.Ici 1)

/-- Infinitely many terms are prime. -/
def H2 : Prop := {n : ℕ | 1 ≤ n ∧ (OMA.S_oeis_a377157.a n).Prime}.Infinite

lemma a_head (k : ℕ) : a (k + 3) = (terms k).headD 0 := by
  cases k with
  | zero => rfl
  | succ k =>
    unfold a
    rw [if_neg (by omega), show k + 1 + 3 - 3 = k + 1 by omega]

lemma a_next (k : ℕ) : a (k + 4) = next (terms k) := by
  rw [show k + 4 = (k + 1) + 3 by omega, a_head, terms]
  rfl

lemma a_second (k : ℕ) : a (k + 2) = ((terms k).drop 1).headD 0 := by
  cases k with
  | zero => rfl
  | succ k =>
    rw [show k + 1 + 2 = k + 3 by omega, a_head, terms]
    rfl

lemma mem_terms : ∀ k x, x ∈ terms k ↔ ∃ i, 1 ≤ i ∧ i ≤ k + 3 ∧ a i = x
  | 0, x => by
    constructor
    · intro hx
      have hx' : x = 3 ∨ x = 2 ∨ x = 1 := by simpa [terms] using hx
      rcases hx' with rfl | rfl | rfl
      · exact ⟨3, by omega, by omega, rfl⟩
      · exact ⟨2, by omega, by omega, rfl⟩
      · exact ⟨1, by omega, by omega, rfl⟩
    · rintro ⟨i, hi1, hi3, rfl⟩
      interval_cases i <;> decide
  | k + 1, x => by
    rw [terms, List.mem_cons, mem_terms k x]
    constructor
    · rintro (rfl | ⟨i, hi1, hik, rfl⟩)
      · exact ⟨k + 4, by omega, by omega, a_next k⟩
      · exact ⟨i, hi1, by omega, rfl⟩
    · rintro ⟨i, hi1, hik, rfl⟩
      rcases Nat.lt_or_ge i (k + 4) with h | h
      · exact Or.inr ⟨i, hi1, by omega, rfl⟩
      · obtain rfl : i = k + 4 := by omega
        exact Or.inl (a_next k).symm

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a377157.main := by
  intro h1 h2
  have hpos : ∀ n, 1 ≤ n → 1 ≤ a n := fun n hn => h1.1 (Set.mem_Ici.2 hn)
  have hinj : ∀ i j, 1 ≤ i → 1 ≤ j → a i = a j → i = j :=
    fun i j hi hj h => h1.2 (Set.mem_Ici.2 hi) (Set.mem_Ici.2 hj) h
  have hsurj : ∀ m, 1 ≤ m → ∃ n, 1 ≤ n ∧ a n = m := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm
      by_contra hno
      have hno' : ∀ n, 1 ≤ n → a n ≠ m := fun n hn he => hno ⟨n, hn, he⟩
      -- an index `N` by which every value in `[1, m)` has occurred
      have hN : ∀ t, t ≤ m → ∃ N, ∀ y, 1 ≤ y → y < t → ∃ i, 1 ≤ i ∧ i ≤ N ∧ a i = y := by
        intro t
        induction t with
        | zero => exact fun _ => ⟨0, fun y _ hy => absurd hy (Nat.not_lt_zero y)⟩
        | succ t iht =>
          intro ht
          obtain ⟨N, hNall⟩ := iht (by omega)
          rcases Nat.eq_zero_or_pos t with ht0 | ht0
          · subst ht0
            exact ⟨N, fun y hy1 hy => absurd hy (by omega)⟩
          · obtain ⟨i, hi1, hi⟩ := ih t (by omega) ht0
            refine ⟨max N i, fun y hy1 hy => ?_⟩
            rcases Nat.lt_or_ge y t with hyt | hyt
            · obtain ⟨j, hj1, hjN, hj⟩ := hNall y hy1 hyt
              exact ⟨j, hj1, le_trans hjN (le_max_left N i), hj⟩
            · obtain rfl : y = t := by omega
              exact ⟨i, hi1, le_max_right N i, hi⟩
      obtain ⟨N, hNall⟩ := hN m le_rfl
      -- every term after index `N` exceeds `m`
      have hbig : ∀ n, N < n → m < a n := by
        intro n hn
        have h1n := hpos n (by omega)
        by_contra hle
        rcases Nat.lt_or_ge (a n) m with hlt | hge
        · obtain ⟨i, hi1, hiN, hi⟩ := hNall (a n) h1n hlt
          have := hinj i n hi1 (by omega) hi
          omega
        · exact hno' n (by omega) (by omega)
      obtain ⟨n0, ⟨hn01, hn0p⟩, hn0N⟩ := h2.exists_gt (N + 3)
      obtain ⟨k, rfl⟩ : ∃ k, n0 = k + 3 := ⟨n0 - 3, by omega⟩
      have hu := hbig (k + 3) (by omega)
      have hv := hbig (k + 2) (by omega)
      have hle : next (terms k) ≤ m := by
        unfold next
        apply Nat.sInf_le
        refine ⟨by omega, fun hmem => ?_, ?_⟩
        · obtain ⟨i, hi1, -, hi⟩ := (mem_terms k m).1 hmem
          exact hno' i hi1 hi
        · rw [← a_head k, ← a_second k]
          unfold Ok
          refine ⟨fun hp => ?_, fun hp => ?_, fun hp _ => absurd hn0p hp⟩
          · exact ((Nat.Prime.coprime_iff_not_dvd hp).2
              (fun hd => absurd (Nat.le_of_dvd (by omega) hd) (by omega))).symm
          · exact ((Nat.Prime.coprime_iff_not_dvd hp).2
              (fun hd => absurd (Nat.le_of_dvd (by omega) hd) (by omega))).symm
      have hge : m ≤ next (terms k) := by
        by_contra hlt
        have hp4 := hpos (k + 4) (by omega)
        rw [a_next] at hp4
        obtain ⟨i, hi1, hiN, hi⟩ := hNall _ hp4 (by omega)
        have := hinj i (k + 4) hi1 (by omega) (hi.trans (a_next k).symm)
        omega
      exact hno' (k + 4) (by omega) (by rw [a_next]; omega)
  exact ⟨h1.1, h1.2, fun m hm => by
    obtain ⟨n, hn1, hn⟩ := hsurj m (Set.mem_Ici.1 hm)
    exact ⟨n, Set.mem_Ici.2 hn1, hn⟩⟩

end OMA.R_oeis_a377157_R1
