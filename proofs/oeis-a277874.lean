import OMAStatements.S_oeis_a277874

open OMA.S_oeis_a277874

private theorem trajectory_add (k l x : ℕ) :
    trajectory (k + l) x = trajectory k (trajectory l x) :=
  Function.iterate_add_apply _ _ _ _

private theorem power_step (m : ℕ) : collatzStep (2 ^ (m + 1)) = 2 ^ m := by
  have hp : 0 < (2 : ℕ) ^ m := by positivity
  rw [pow_succ]
  simp [collatzStep, show ¬ (2 : ℕ) ^ m * 2 ≤ 1 by omega]

private theorem power_bound (k m : ℕ) : trajectory k (2 ^ m) ≤ 2 ^ m := by
  induction k generalizing m with
  | zero => simp [trajectory]
  | succ k ih =>
    rw [trajectory_add]
    change trajectory k (collatzStep (2 ^ m)) ≤ 2 ^ m
    cases m with
    | zero => simpa [collatzStep] using ih 0
    | succ m =>
      rw [power_step]
      exact (ih m).trans (by rw [pow_succ]; omega)

-- Starting at 4t - 2, a pair of steps goes through 2t - 1 to 6t - 2.
private theorem alternating_segment (n q : ℕ) (hq : 2 ≤ q)
    (hbound : ∀ k, trajectory k (2 * 3 ^ n * q - 2) ≤ 2 * 3 ^ n * q - 2) :
    let x := 2 * 2 ^ n * q - 2
    let y := 2 * 3 ^ n * q - 2
    trajectory (2 * n) x = y ∧
    (∀ j < n, trajectory (2 * j) x % 2 = 0 ∧
      trajectory (2 * j + 1) x % 2 = 1 ∧ 1 < trajectory (2 * j + 1) x) ∧
    (∀ k, trajectory k x ≤ y) := by
  induction n generalizing q with
  | zero => simpa [trajectory] using hbound
  | succ n ih =>
    dsimp only
    let t := 2 ^ n * q
    have ht : 2 ≤ t := by
      have hp : 1 ≤ (2 : ℕ) ^ n := Nat.succ_le_of_lt (by positivity)
      exact hq.trans (by simpa [t] using Nat.mul_le_mul_right q hp)
    have hx : 2 * 2 ^ n.succ * q - 2 = 4 * t - 2 := by
      congr 1
      simp [t, pow_succ]; ring
    have hnext : 2 * 2 ^ n * (3 * q) - 2 = 6 * t - 2 := by
      congr 1
      dsimp [t]
      ring
    have hy : 2 * 3 ^ n.succ * q - 2 = 2 * 3 ^ n * (3 * q) - 2 := by
      congr 1
      rw [pow_succ]
      ring
    have h₁ : trajectory 1 (4 * t - 2) = 2 * t - 1 := by
      change collatzStep _ = _
      simp [collatzStep, show ¬ 4 * t - 2 ≤ 1 by omega,
        show (4 * t - 2) % 2 = 0 by omega]
      omega
    have hodd : (2 * t - 1) % 2 = 1 := by omega
    have h₂ : trajectory 2 (4 * t - 2) = 6 * t - 2 := by
      rw [show 2 = 1 + 1 by rfl, trajectory_add, h₁]
      change collatzStep _ = _
      simp [collatzStep, show ¬ 2 * t - 1 ≤ 1 by omega, hodd]
      omega
    obtain ⟨hend, halt, hb⟩ := ih (3 * q) (by omega) (by simpa only [hy] using hbound)
    rw [hnext] at hend halt hb
    rw [hx, hy]
    refine ⟨?_, ?_, ?_⟩
    · rw [show 2 * n.succ = 2 * n + 2 by omega, trajectory_add, h₂]
      exact hend
    · intro j hj
      cases j with
      | zero =>
        change (4 * t - 2) % 2 = 0 ∧
          trajectory 1 (4 * t - 2) % 2 = 1 ∧ 1 < trajectory 1 (4 * t - 2)
        rw [h₁]
        omega
      | succ j =>
        rw [show 2 * j.succ = 2 * j + 2 by omega,
          show 2 * j + 2 + 1 = (2 * j + 1) + 2 by omega,
          trajectory_add (2 * j), trajectory_add (2 * j + 1), h₂]
        exact halt j (by omega)
    · intro k
      cases k with
      | zero =>
        have h := hb 0
        change 6 * t - 2 ≤ _ at h
        change 4 * t - 2 ≤ _
        omega
      | succ k =>
        cases k with
        | zero =>
          change trajectory 1 (4 * t - 2) ≤ _
          rw [h₁]
          have h := hb 0
          change 6 * t - 2 ≤ _ at h
          omega
        | succ k =>
          rw [show k + 1 + 1 = k + 2 by omega, trajectory_add, h₂]
          exact hb k

-- Use an odd exponent with exactly n factors of 3. The factor 5 makes the
-- remaining quotient large enough that the segment avoids the fixed point 1.
private theorem power_witness (n : ℕ) :
    ∃ m q : ℕ, 0 < m ∧ 2 ≤ q ∧ ¬ 3 ∣ q ∧ 2 ^ m + 1 = 3 ^ (n + 1) * q := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  let m := 5 * 3 ^ n
  have hm : 0 < m := by dsimp [m]; positivity
  have hodd : Odd m := (by decide : Odd (5 : ℕ)).mul ((by decide : Odd (3 : ℕ)).pow)
  have hv : padicValNat 3 (2 ^ m + 1) = n + 1 := by
    have hl := padicValNat.pow_add_pow (p := 3) (x := 2) (y := 1)
      (by decide) (by decide) (by decide) hodd
    rw [one_pow] at hl
    rw [hl, show 2 + 1 = 3 by decide, padicValNat_self]
    rw [show m = 5 * 3 ^ n by rfl, padicValNat.mul (by decide) (by positivity),
      padicValNat.prime_pow, show padicValNat 3 5 = 0 by simp]
    omega
  have hne : 2 ^ m + 1 ≠ 0 := by positivity
  obtain ⟨q, hq⟩ := (padicValNat_dvd_iff_le hne).mpr hv.ge
  refine ⟨m, q, hm, ?_, ?_, hq⟩
  · have hle : 3 ^ (n + 1) ≤ m := by
      dsimp [m]
      rw [pow_succ]
      omega
    have hp : m ≤ 2 ^ m := Nat.le_of_lt (Nat.lt_two_pow_self (n := m))
    by_contra! h
    interval_cases q <;> simp_all; omega
  · rintro ⟨r, rfl⟩
    have hd : 3 ^ (n + 1 + 1) ∣ 2 ^ m + 1 := by
      refine ⟨r, ?_⟩
      rw [hq, pow_succ (3 : ℕ) (n + 1), mul_assoc]
    have := (padicValNat_dvd_iff_le hne).mp hd
    omega

private theorem exists_start (n : ℕ) : ∃ x, isStart n x := by
  cases n with
  | zero =>
    refine ⟨0, ?_⟩
    have hz (k : ℕ) : trajectory k 0 = 0 := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [trajectory_add]
        exact ih
    simp [isStart, hz]
  | succ n =>
    obtain ⟨m, q, hm, hq, hq₃, hp⟩ := power_witness n
    have hy : 2 * 3 ^ n.succ * q - 2 = 2 ^ (m + 1) := by
      rw [mul_assoc, ← hp, pow_succ]
      omega
    obtain ⟨hend, halt, hb⟩ := alternating_segment n.succ q hq (by rw [hy]; exact fun k => power_bound k _)
    let x := 2 * 2 ^ n.succ * q - 2
    have hx : x + 2 = 2 ^ (n.succ + 1) * q := by
      rw [pow_succ', mul_assoc]
      dsimp [x]
      rw [mul_assoc]
      have h : 0 < (2 : ℕ) ^ n.succ * q := by positivity
      exact Nat.sub_add_cancel (by omega : 2 ≤ 2 * (2 ^ n.succ * q))
    refine ⟨x, (halt 0 (by omega)).1, ?_, halt, ?_, ?_⟩
    · intro hx₃
      have hd : 3 ∣ x + 2 := by
        rw [Nat.dvd_iff_mod_eq_zero]
        omega
      rw [hx] at hd
      rcases (by decide : Nat.Prime 3).dvd_mul.mp hd with h | h
      · exact (by decide : ¬ 3 ∣ 2) ((by decide : Nat.Prime 3).dvd_of_dvd_pow h)
      · exact hq₃ h
    · rw [hend, hy]
      obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
      rw [show l.succ + 1 = l + 2 by omega, pow_add]
      omega
    · rw [hend]
      exact hb

theorem OMA.solution : type_of% @OMA.S_oeis_a277874.main := by
  intro n
  classical
  unfold a277874 a277215
  rw [if_pos (exists_start n)]
  exact ⟨_, rfl⟩
