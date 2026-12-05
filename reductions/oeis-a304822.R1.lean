import OMAStatements.S_oeis_a304822

namespace OMA.R_oeis_a304822_R1

open OMA.S_oeis_a304822

def H1 : Prop := ∀ offset : ℕ, offset = 0 ∨ offset = 2 → ∀ count : ℕ,
  ∃ spare : ℕ, (spare = 1 ∨ spare.Prime) ∧
    offset + 3 * count + 2 ∣ spare * (6 * ∏ prior ∈ Finset.range count,
      if (offset + 3 * prior + 2).Prime ∧ 5 ≤ offset + 3 * prior + 2 then
        offset + 3 * prior + 2 + 1 else 1)

def H2 : Prop := ∀ count : ℕ, ∃ spare : ℕ, (spare = 1 ∨ spare.Prime) ∧
  count + 1 ∣ spare * (2 * ∏ prior ∈ Finset.range count,
    if (prior + 1).Prime ∧ 5 ≤ prior + 1 then prior + 1 + 1 else 1)

theorem state_invariant : ∀ index : ℕ, 0 < a304821 index ∧ 6 ∣ a304821 index
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | index + 3 => by
    obtain ⟨positive, multiple⟩ := state_invariant index
    rw [a304821]
    exact ⟨Nat.add_pos_left positive _, dvd_add multiple
      (multiple.trans (Nat.dvd_lcm_left _ _))⟩

theorem state_initial (offset : ℕ) (small : offset < 3) : a304821 offset = 6 := by
  interval_cases offset <;> rfl

theorem term_times_state (index : ℕ) :
    a304821 index * a index = Nat.lcm (a304821 index) (index + 2) := by
  obtain ⟨quotient, divisible⟩ := Nat.dvd_lcm_left (a304821 index) (index + 2)
  have next : a304821 (index + 3) = a304821 index * (quotient + 1) := by
    rw [a304821, divisible]; ring
  have value : a index = quotient := by
    rw [a, next, Nat.mul_div_cancel_left _ (state_invariant index).1]; omega
  rw [value, divisible]

theorem state_step (index : ℕ) :
    a304821 (index + 3) = a304821 index * (a index + 1) := by
  rw [a304821, ← term_times_state]; ring

theorem term_dvd_of_cover (index spare : ℕ)
    (cover : index + 2 ∣ a304821 index * spare) : a index ∣ spare := by
  apply Nat.dvd_of_mul_dvd_mul_left (state_invariant index).1
  rw [term_times_state]
  exact Nat.lcm_dvd (Nat.dvd_mul_right _ _) cover

theorem scaled_bound (index scale argument : ℕ) (form : index + 2 = scale * argument)
    (factor : scale ∣ a304821 index) : a index ∣ argument := by
  apply term_dvd_of_cover
  rw [form]
  exact Nat.mul_dvd_mul_right factor argument

theorem prime_absent (offset prime : ℕ) (small : offset < 3)
    (primality : prime.Prime) (large : 5 ≤ prime) (count : ℕ)
    (earlier : ∀ prior < count, a (offset + 3 * prior) + 1 < prime) :
    ¬ prime ∣ a304821 (offset + 3 * count) := by
  induction count with
  | zero =>
    simp only [Nat.mul_zero, Nat.add_zero, state_initial offset small]
    intro divides
    rcases primality.dvd_mul.mp (show prime ∣ 2 * 3 from divides) with two | three
    · have := Nat.le_of_dvd (by decide : 0 < 2) two; omega
    · have := Nat.le_of_dvd (by decide : 0 < 3) three; omega
  | succ prior ih =>
    rw [show offset + 3 * (prior + 1) = offset + 3 * prior + 3 by omega, state_step]
    intro divides
    rcases primality.dvd_mul.mp divides with old | new
    · exact ih (fun before less => earlier before (by omega)) old
    · have bound := earlier prior (by omega)
      have := Nat.le_of_dvd (Nat.succ_pos _) new
      omega

theorem fresh_prime_value (index scale prime : ℕ) (form : index + 2 = scale * prime)
    (factor : scale ∣ a304821 index) (primality : prime.Prime)
    (absent : ¬ prime ∣ a304821 index) : a index = prime := by
  apply Nat.dvd_antisymm (scaled_bound index scale prime form factor)
  have input : prime ∣ index + 2 := by rw [form]; exact Nat.dvd_mul_left _ _
  have product := input.trans (Nat.dvd_lcm_right (a304821 index) (index + 2))
  rw [← term_times_state] at product
  exact (primality.dvd_mul.mp product).resolve_left absent

theorem prime_on_spaced_lane (offset count : ℕ) (small : offset < 3)
    (primality : (offset + 3 * count + 2).Prime) (large : 5 ≤ offset + 3 * count + 2) :
    a (offset + 3 * count) = offset + 3 * count + 2 := by
  apply fresh_prime_value (offset + 3 * count) 1 _ (by simp) (one_dvd _) primality
  apply prime_absent offset _ small primality large count
  intro prior less
  have divides := scaled_bound (offset + 3 * prior) 1 (offset + 3 * prior + 2)
    (by simp) (one_dvd _)
  have := Nat.le_of_dvd (by omega : 0 < offset + 3 * prior + 2) divides
  omega

theorem prime_on_scaled_lane (count : ℕ) (primality : (count + 1).Prime)
    (large : 5 ≤ count + 1) : a (1 + 3 * count) = count + 1 := by
  have factor (index : ℕ) : 3 ∣ a304821 index :=
    (by decide : 3 ∣ 6).trans (state_invariant index).2
  apply fresh_prime_value (1 + 3 * count) 3 _ (by omega) (factor _) primality
  apply prime_absent 1 _ (by decide) primality large count
  intro prior less
  by_cases immediate : prior + 1 = count
  · obtain ⟨half, odd⟩ := primality.odd_of_ne_two (by omega)
    have divides := scaled_bound (1 + 3 * prior) 6 half (by omega) (state_invariant _).2
    have := Nat.le_of_dvd (by omega : 0 < half) divides
    omega
  · have divides := scaled_bound (1 + 3 * prior) 3 (prior + 1) (by omega) (factor _)
    have := Nat.le_of_dvd (Nat.succ_pos _) divides
    omega

theorem companion_product_dvd (offset : ℕ) (small : offset < 3) (argument : ℕ → ℕ)
    (visible : ∀ prior, (argument prior).Prime → 5 ≤ argument prior →
      a (offset + 3 * prior) = argument prior) (count : ℕ) :
    6 * (∏ prior ∈ Finset.range count,
      if (argument prior).Prime ∧ 5 ≤ argument prior then argument prior + 1 else 1) ∣
        a304821 (offset + 3 * count) := by
  induction count with
  | zero => simp [state_initial offset small]
  | succ prior ih =>
    rw [Finset.prod_range_succ, ← Nat.mul_assoc,
      show offset + 3 * (prior + 1) = offset + 3 * prior + 3 by omega, state_step]
    apply Nat.mul_dvd_mul ih
    by_cases selected : (argument prior).Prime ∧ 5 ≤ argument prior
    · simp [selected, visible prior selected.1 selected.2]
    · simp [selected]

theorem close_with_spare (index spare : ℕ) (size : spare = 1 ∨ spare.Prime)
    (cover : index + 2 ∣ spare * a304821 index) : a index = 1 ∨ (a index).Prime := by
  have divides := term_dvd_of_cover index spare (by simpa only [Nat.mul_comm] using cover)
  rcases size with rfl | prime
  · exact Or.inl (Nat.dvd_one.mp divides)
  · rcases (Nat.dvd_prime prime).mp divides with unit | equal
    · exact Or.inl unit
    · exact Or.inr (equal ▸ prime)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a304822.main := by
  intro spaced scaled index
  let offset := index % 3
  let count := index / 3
  have small : offset < 3 := Nat.mod_lt _ (by decide)
  have position : index = offset + 3 * count := by dsimp [offset, count]; omega
  rw [position]
  by_cases middle : offset = 1
  · rw [middle]
    obtain ⟨spare, size, cover⟩ := scaled count
    apply close_with_spare _ spare size
    let product := ∏ prior ∈ Finset.range count,
      if (prior + 1).Prime ∧ 5 ≤ prior + 1 then prior + 1 + 1 else 1
    have factor : 6 * product ∣ a304821 (1 + 3 * count) :=
      companion_product_dvd 1 (by decide) (fun prior => prior + 1) prime_on_scaled_lane count
    have lifted : 3 * (count + 1) ∣ 3 * (spare * (2 * product)) :=
      Nat.mul_dvd_mul_left 3 cover
    rw [show 3 * (count + 1) = 1 + 3 * count + 2 by omega,
      show 3 * (spare * (2 * product)) = spare * (6 * product) by ring] at lifted
    exact lifted.trans (Nat.mul_dvd_mul_left spare factor)
  · obtain ⟨spare, size, cover⟩ := spaced offset (by omega) count
    apply close_with_spare _ spare size
    exact cover.trans (Nat.mul_dvd_mul_left spare
      (companion_product_dvd offset small (fun prior => offset + 3 * prior + 2)
        (fun prior => prime_on_spaced_lane offset prior small) count))

end OMA.R_oeis_a304822_R1
