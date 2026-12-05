import OMAReductions.R_oeis_a335360_R1

/-!
`353` satisfies `G (4 * 353) < G (2 * 353)`, where `G n` counts the ways to write `n` as `p + q` with odd
primes `p ≤ q`. Direct computation gives `G 1412 = 18` and `G 706 = 19`.

To keep the kernel computation small, primality is decided by trial division up to `√p`
(`a335360_trial`), proved equivalent to `Nat.Prime` via `Nat.prime_def_le_sqrt`; the two counts are then
evaluated by `decide`.
-/

open OMA.S_oeis_a335360

/-- `a335360_trial p fuel d` checks that no `m` with `d ≤ m` and `m * m ≤ p` divides `p`
(given enough fuel). -/
def a335360_trial (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, d => p < d * d || (p % d != 0 && a335360_trial p fuel (d + 1))

theorem a335360_trial_spec (p : ℕ) :
    ∀ fuel d, p < (d + fuel) * (d + fuel) →
      (a335360_trial p fuel d = true ↔ ∀ m, d ≤ m → m * m ≤ p → ¬ m ∣ p) := by
  intro fuel
  induction fuel with
  | zero =>
    intro d hd
    simp only [a335360_trial, true_iff]
    intro m hm hmm
    have : d * d ≤ m * m := Nat.mul_le_mul hm hm
    simp at hd
    omega
  | succ fuel ih =>
    intro d hd
    have ih' := ih (d + 1) (by rw [show d + 1 + fuel = d + (fuel + 1) by omega]; exact hd)
    simp only [a335360_trial, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, bne_iff_ne,
      ne_eq, ih']
    constructor
    · rintro (h | ⟨h1, h2⟩) m hm hmm hdvd
      · have : d * d ≤ m * m := Nat.mul_le_mul hm hm
        omega
      · rcases Nat.eq_or_lt_of_le hm with rfl | hlt
        · exact h1 (Nat.mod_eq_zero_of_dvd hdvd)
        · exact h2 m hlt hmm hdvd
    · intro h
      by_cases hp : p < d * d
      · exact Or.inl hp
      · refine Or.inr ⟨fun h0 => h d le_rfl (by omega) (Nat.dvd_of_mod_eq_zero h0), ?_⟩
        intro m hm hmm
        exact h m (by omega) hmm

/-- Boolean primality test agreeing with `Nat.Prime`. -/
def a335360_isPrime (p : ℕ) : Bool := 2 ≤ p && a335360_trial p p 2

theorem a335360_isPrime_iff (p : ℕ) : a335360_isPrime p = true ↔ p.Prime := by
  rw [Nat.prime_def_le_sqrt]
  simp only [a335360_isPrime, Bool.and_eq_true, decide_eq_true_eq]
  rw [a335360_trial_spec p p 2 (by nlinarith)]
  constructor
  · rintro ⟨h2, h⟩
    exact ⟨h2, fun m hm hms => h m hm (Nat.le_sqrt.mp hms)⟩
  · rintro ⟨h2, h⟩
    exact ⟨h2, fun m hm hmm => h m hm (Nat.le_sqrt.mpr hmm)⟩

theorem a335360_G_eq (n : ℕ) : G n = ((Finset.range (n + 1)).filter
    (fun p => a335360_isPrime p = true ∧ p ≠ 2 ∧ a335360_isPrime (n - p) = true ∧ n - p ≠ 2 ∧
      p ≤ n - p)).card := by
  unfold G
  congr 1
  apply Finset.filter_congr
  intro p _
  rw [a335360_isPrime_iff, a335360_isPrime_iff]

theorem OMA.solution : OMA.R_oeis_a335360_R1.H1 := by
  unfold OMA.R_oeis_a335360_R1.H1
  refine ⟨by norm_num, ?_⟩
  show G 1412 < G 706
  rw [a335360_G_eq, a335360_G_eq]
  decide +kernel
