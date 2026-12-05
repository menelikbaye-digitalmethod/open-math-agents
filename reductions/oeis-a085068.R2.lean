import OMAStatements.S_oeis_a085068

namespace OMA.R_oeis_a085068_R2

open OMA.S_oeis_a085068

/-- Exact integer orbit after two steps from `n = 9s + 1` (`s % 3 ≠ 0`): `16s + 3`. -/
def H1 : Prop :=
  ∀ s : ℕ, s % 3 ≠ 0 → ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4 * x + 2) / 3)^[j] (16 * s + 3)

/-- Exact integer orbit after two steps from `n = 9s + 5` (`s % 3 ≠ 2`): `16s + 10`. -/
def H2 : Prop :=
  ∀ s : ℕ, s % 3 ≠ 2 → ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4 * x + 2) / 3)^[j] (16 * s + 10)

/-- Exact integer orbit after two steps from `n = 9s + 7` (`s % 3 ≠ 1`): `16s + 14`. -/
def H3 : Prop :=
  ∀ s : ℕ, s % 3 ≠ 1 → ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4 * x + 2) / 3)^[j] (16 * s + 14)

/-- Exact integer orbit after two steps from `n = 9s + 8` (`s % 3 ≠ 0`): `16s + 15`. -/
def H4 : Prop :=
  ∀ s : ℕ, s % 3 ≠ 0 → ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4 * x + 2) / 3)^[j] (16 * s + 15)

lemma step_natCast (n : ℕ) :
    step (n : ℚ) = (4 / 3 : ℚ) * (n : ℚ) := by
  unfold step
  have hceil : ⌈(n : ℚ)⌉ = (n : ℤ) := by
    rw [Int.ceil_eq_iff]
    constructor <;> push_cast <;> linarith
  rw [hceil, Int.cast_natCast]

lemma ceil_four_thirds_nat (x : ℕ) :
    ⌈(4 / 3 : ℚ) * (x : ℚ)⌉ = (((4 * x + 2) / 3 : ℕ) : ℤ) := by
  rw [Int.ceil_eq_iff]
  have hlo : 3 * ((4 * x + 2) / 3) < 4 * x + 3 := by omega
  have hhi : 4 * x ≤ 3 * ((4 * x + 2) / 3) := by omega
  have hlo_q : (3 : ℚ) * (((4 * x + 2) / 3 : ℕ) : ℚ) < 4 * (x : ℚ) + 3 := by
    exact_mod_cast hlo
  have hhi_q : (4 : ℚ) * (x : ℚ) ≤ 3 * (((4 * x + 2) / 3 : ℕ) : ℚ) := by
    exact_mod_cast hhi
  constructor
  · rw [Int.cast_natCast]
    linarith
  · rw [Int.cast_natCast]
    linarith

lemma step_iterate_succ (n j : ℕ) :
    (step^[j + 1]) (n : ℚ) =
      (4 / 3 : ℚ) * (((fun x : ℕ => (4 * x + 2) / 3)^[j] n : ℕ) : ℚ) := by
  induction j with
  | zero =>
    change step (n : ℚ) = (4 / 3 : ℚ) * (n : ℚ)
    exact step_natCast n
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    unfold step
    rw [ceil_four_thirds_nat, Int.cast_natCast]

lemma step_iterate_succ_mem_int_iff (n j : ℕ) :
    (∃ m : ℤ, (step^[j + 1]) (n : ℚ) = (m : ℚ)) ↔
      3 ∣ (fun x : ℕ => (4 * x + 2) / 3)^[j] n := by
  rw [step_iterate_succ]
  set c : ℕ := (fun x : ℕ => (4 * x + 2) / 3)^[j] n
  constructor
  · rintro ⟨m, hm⟩
    have hq : ((4 * (c : ℤ) : ℤ) : ℚ) = ((3 * m : ℤ) : ℚ) := by
      push_cast
      linarith
    have hz : (4 : ℤ) * (c : ℤ) = 3 * m := Int.cast_injective hq
    exact Nat.dvd_iff_mod_eq_zero.mpr (by omega)
  · rintro ⟨q, hq⟩
    refine ⟨4 * (q : ℤ), ?_⟩
    rw [hq]
    push_cast
    ring

lemma exists_step_mem_int_iff (n : ℕ) :
    (∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, (step^[k]) (n : ℚ) = (m : ℚ)) ↔
      ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4 * x + 2) / 3)^[j] n := by
  constructor
  · rintro ⟨k, hk, hm⟩
    obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = j + 1 := ⟨k - 1, by omega⟩
    exact ⟨j, (step_iterate_succ_mem_int_iff n j).mp hm⟩
  · rintro ⟨j, hj⟩
    exact ⟨j + 1, by omega, (step_iterate_succ_mem_int_iff n j).mpr hj⟩

lemma intStep_mod3_eq1 (q : ℕ) :
    (fun x : ℕ => (4 * x + 2) / 3) (3 * q + 1) = 4 * q + 2 := by
  dsimp only
  omega

lemma intStep_mod3_eq2 (q : ℕ) :
    (fun x : ℕ => (4 * x + 2) / 3) (3 * q + 2) = 4 * q + 3 := by
  dsimp only
  omega

lemma hits_three_of_iterate (n a : ℕ)
    (h : ∃ j : ℕ,
      3 ∣ (fun x : ℕ => (4 * x + 2) / 3)^[j] ((fun x : ℕ => (4 * x + 2) / 3)^[a] n)) :
    ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4 * x + 2) / 3)^[j] n := by
  obtain ⟨j, hj⟩ := h
  refine ⟨j + a, ?_⟩
  rw [Function.iterate_add_apply]
  exact hj

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a085068.main := by
  intro h1 h2 h3 h4 n _
  rw [exists_step_mem_int_iff]
  obtain ⟨s, r, hr, rfl⟩ : ∃ s r, r < 9 ∧ n = 9 * s + r :=
    ⟨n / 9, n % 9, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod n 9).symm⟩
  interval_cases r
  · refine ⟨0, ?_⟩
    change 3 ∣ 9 * s + 0
    exact ⟨3 * s, by omega⟩
  · have hstep1 : (4 * (9 * s + 1) + 2) / 3 = 12 * s + 2 := by omega
    have hstep2 : (fun x : ℕ => (4 * x + 2) / 3)^[2] (9 * s + 1) = 16 * s + 3 := by
      change (4 * ((4 * (9 * s + 1) + 2) / 3) + 2) / 3 = 16 * s + 3
      rw [hstep1]
      omega
    by_cases hs : s % 3 = 0
    · refine ⟨2, ?_⟩
      rw [hstep2]
      exact Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    · refine hits_three_of_iterate (9 * s + 1) 2 ?_
      rw [hstep2]
      exact h1 s hs
  · refine ⟨1, ?_⟩
    change 3 ∣ (4 * (9 * s + 2) + 2) / 3
    have hstep1 : (4 * (9 * s + 2) + 2) / 3 = 12 * s + 3 := by omega
    rw [hstep1]
    exact ⟨4 * s + 1, by omega⟩
  · refine ⟨0, ?_⟩
    change 3 ∣ 9 * s + 3
    exact ⟨3 * s + 1, by omega⟩
  · refine ⟨1, ?_⟩
    change 3 ∣ (4 * (9 * s + 4) + 2) / 3
    have hstep1 : (4 * (9 * s + 4) + 2) / 3 = 12 * s + 6 := by omega
    rw [hstep1]
    exact ⟨4 * s + 2, by omega⟩
  · have hstep1 : (4 * (9 * s + 5) + 2) / 3 = 12 * s + 7 := by omega
    have hstep2 : (fun x : ℕ => (4 * x + 2) / 3)^[2] (9 * s + 5) = 16 * s + 10 := by
      change (4 * ((4 * (9 * s + 5) + 2) / 3) + 2) / 3 = 16 * s + 10
      rw [hstep1]
      omega
    by_cases hs : s % 3 = 2
    · refine ⟨2, ?_⟩
      rw [hstep2]
      exact Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    · refine hits_three_of_iterate (9 * s + 5) 2 ?_
      rw [hstep2]
      exact h2 s hs
  · refine ⟨0, ?_⟩
    change 3 ∣ 9 * s + 6
    exact ⟨3 * s + 2, by omega⟩
  · have hstep1 : (4 * (9 * s + 7) + 2) / 3 = 12 * s + 10 := by omega
    have hstep2 : (fun x : ℕ => (4 * x + 2) / 3)^[2] (9 * s + 7) = 16 * s + 14 := by
      change (4 * ((4 * (9 * s + 7) + 2) / 3) + 2) / 3 = 16 * s + 14
      rw [hstep1]
      omega
    by_cases hs : s % 3 = 1
    · refine ⟨2, ?_⟩
      rw [hstep2]
      exact Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    · refine hits_three_of_iterate (9 * s + 7) 2 ?_
      rw [hstep2]
      exact h3 s hs
  · have hstep1 : (4 * (9 * s + 8) + 2) / 3 = 12 * s + 11 := by omega
    have hstep2 : (fun x : ℕ => (4 * x + 2) / 3)^[2] (9 * s + 8) = 16 * s + 15 := by
      change (4 * ((4 * (9 * s + 8) + 2) / 3) + 2) / 3 = 16 * s + 15
      rw [hstep1]
      omega
    by_cases hs : s % 3 = 0
    · refine ⟨2, ?_⟩
      rw [hstep2]
      exact Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    · refine hits_three_of_iterate (9 * s + 8) 2 ?_
      rw [hstep2]
      exact h4 s hs

end OMA.R_oeis_a085068_R2