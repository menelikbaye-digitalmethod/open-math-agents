import OMAReductions.R_oeis_a087665_R2

namespace A087665Entry

open OMA.S_oeis_a087665 (b)

def step (x : Nat) : Nat := x * (x / 4)

def run : Nat → Nat → Nat
  | 0, x => x
  | k + 1, x => run k (step x)

theorem step_factor (c a : Nat) (hc : c = 5 ∨ c = 7) :
    step (c + 4 * a) = c + a * (c + 4 * a + 4) := by
  have hq : (c + 4 * a) / 4 = a + 1 := by omega
  unfold step
  rw [hq, Nat.mul_add, Nat.mul_one, Nat.mul_add, Nat.mul_comm a]
  omega

theorem run_factor (k c a : Nat) (hc : c = 5 ∨ c = 7) :
    ∃ u : Nat, u % 2 = 1 ∧ run k (c + 4 ^ k * a) = c + a * u := by
  induction k generalizing a with
  | zero =>
    exact ⟨1, by decide, by simp [run]⟩
  | succ k ih =>
    let b := c + 4 ^ (k + 1) * a + 4
    have hb : b % 2 = 1 := by
      dsimp [b]
      rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm 4 a, ← Nat.mul_assoc, Nat.mul_comm _ 4]
      omega
    have hform : c + 4 ^ (k + 1) * a = c + 4 * (4 ^ k * a) := by
      simp [Nat.pow_succ, Nat.mul_left_comm, Nat.mul_comm]
    have hstep : step (c + 4 ^ (k + 1) * a) = c + 4 ^ k * (a * b) := by
      conv => lhs; rw [hform, step_factor c _ hc, ← hform, Nat.mul_assoc]
    obtain ⟨u, hu, he⟩ := ih (a * b)
    refine ⟨b * u, ?_, ?_⟩
    · rw [Nat.mul_mod, hb, hu]
    · change run k (step (c + 4 ^ (k + 1) * a)) = _
      rw [hstep, he, Nat.mul_assoc]

theorem run_exit (k c a : Nat) (hc : c = 5 ∨ c = 7) (ha : ¬ 4 ∣ a) :
    let y := run k (c + 4 ^ k * a)
    y % 4 ≠ c % 4 ∧ y % 2 = (1 + a % 2) % 2 := by
  obtain ⟨u, hu, he⟩ := run_factor k c a hc
  dsimp
  rw [he]
  have h4 := Nat.mul_mod a u 4
  have h2 := Nat.mul_mod a u 2
  have hcu : c % 2 = 1 := by omega
  have hu4 : u % 4 = 1 ∨ u % 4 = 3 := by omega
  constructor
  · rw [Nat.add_mod, h4]
    have ha0 : a % 4 ≠ 0 := by omega
    rcases hc with rfl | rfl <;> rcases hu4 with h | h <;> rw [h] <;> omega
  · rw [Nat.add_mod, h2, hcu, hu]
    omega

theorem run_prefix (j k c a : Nat) (hc : c = 5 ∨ c = 7) (hj : j < k) :
    run j (c + 4 ^ k * a) % 4 = c % 4 := by
  obtain ⟨l, hl⟩ : ∃ l, k = j + (l + 1) := ⟨k - j - 1, by omega⟩
  subst k
  rw [Nat.pow_add, Nat.mul_assoc]
  obtain ⟨u, _, he⟩ := run_factor j c (4 ^ (l + 1) * a) hc
  rw [he, Nat.pow_succ]
  have hdiv : 4 ∣ (4 ^ l * 4 * a) * u := by
    exact ⟨4 ^ l * a * u, by ac_rfl⟩
  omega

theorem run_succ_step (j x : Nat) : run (j + 1) x = step (run j x) := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih => exact ih (step x)

theorem state_dvd_later (i k x : Nat) : run i x ∣ run (i + k) x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_succ, run_succ_step]
    exact Nat.dvd_trans ih (Nat.dvd_mul_right _ _)

theorem residue_three_step (x : Nat) (hr : x % 4 = 3) :
    step x % 3 = (x % 3 * (x % 3)) % 3 := by
  have hq : x / 4 % 3 = x % 3 := by omega
  rw [step, Nat.mul_mod, hq]

theorem residue_one_step (x : Nat) (hr : x % 4 = 1) (hx : x % 3 ≠ 2) :
    3 ∣ step x := by
  have hs : x % 3 = 0 ∨ x / 4 % 3 = 0 := by omega
  apply Nat.dvd_of_mod_eq_zero
  rw [step, Nat.mul_mod]
  rcases hs with h | h <;> simp [h]

theorem mod_three_ne_two_persists (x : Nat) (ho : x % 2 = 1) (hx : x % 3 ≠ 2) :
    step x % 3 ≠ 2 := by
  have hrs : x % 4 = 1 ∨ x % 4 = 3 := by omega
  rcases hrs with h | h
  · have hz := Nat.mod_eq_zero_of_dvd (residue_one_step x h hx)
    omega
  · rw [residue_three_step x h]
    have hc : x % 3 = 0 ∨ x % 3 = 1 := by omega
    rcases hc with h0 | h1
    · simp [h0]
    · simp [h1]

theorem residue_three_starts_ne_two (x : Nat) (hr : x % 4 = 3) :
    step x % 3 ≠ 2 := by
  rw [residue_three_step x hr]
  have hc : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  rcases hc with h | h | h <;> rw [h] <;> decide

theorem residue_three_step_dvd_nine (x : Nat) (hr : x % 4 = 3) (hx : 3 ∣ x) :
    9 ∣ step x := by
  have hq : 3 ∣ x / 4 := by omega
  exact Nat.mul_dvd_mul hx hq

theorem run_ne_two_later (x i k : Nat) (ho : ∀ j, run j x % 2 = 1)
    (hi : run i x % 3 ≠ 2) : run (i + k) x % 3 ≠ 2 := by
  induction k with
  | zero => simpa using hi
  | succ k ih =>
    rw [Nat.add_succ, run_succ_step]
    exact mod_three_ne_two_persists _ (ho (i + k)) ih

theorem odd_pattern_forces_nine (x i j k : Nat) (ho : ∀ t, run t x % 2 = 1)
    (hij : i < j) (hjk : j < k) (hi : run i x % 4 = 3)
    (hj : run j x % 4 = 1) (hk : run k x % 4 = 3) :
    9 ∣ run (k + 1) x := by
  have hfirst : run (i + 1) x % 3 ≠ 2 := by
    rw [run_succ_step]
    exact residue_three_starts_ne_two _ hi
  have hmid : run j x % 3 ≠ 2 := by
    have he : i + 1 + (j - (i + 1)) = j := by omega
    simpa only [he] using run_ne_two_later x (i + 1) (j - (i + 1)) ho hfirst
  have hdiv : 3 ∣ run (j + 1) x := by
    rw [run_succ_step]
    exact residue_one_step _ hj hmid
  have hreach : run (j + 1) x ∣ run k x := by
    have he : j + 1 + (k - (j + 1)) = k := by omega
    simpa only [he] using state_dvd_later (j + 1) (k - (j + 1)) x
  rw [run_succ_step]
  exact residue_three_step_dvd_nine _ hk (Nat.dvd_trans hdiv hreach)

theorem run_add (i j x : Nat) : run (i + j) x = run j (run i x) := by
  induction i generalizing x with
  | zero => simp [run]
  | succ i ih =>
    rw [Nat.succ_add]
    exact ih (step x)

theorem run_ge_initial (j x : Nat) (hx : 8 ≤ x) : x ≤ run j x := by
  induction j with
  | zero => simp [run]
  | succ j ih =>
    rw [run_succ_step]
    have hq : 1 ≤ run j x / 4 := by omega
    exact Nat.le_trans ih (by
      simpa only [Nat.mul_one, step] using Nat.mul_le_mul_left (run j x) hq)

theorem extract_four_power (d : Nat) (hd : 0 < d) :
    ∃ k a : Nat, d = 4 ^ k * a ∧ ¬ 4 ∣ a := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    by_cases h4 : 4 ∣ d
    · obtain ⟨t, ht⟩ := h4
      obtain ⟨k, a, ha, hna⟩ := ih t (by omega) (by omega)
      refine ⟨k + 1, a, ?_, hna⟩
      rw [ht, ha, Nat.pow_succ]
      ac_rfl
    · exact ⟨0, d, by simp, h4⟩

theorem odd_run_switch_after (x i : Nat) (hx : 8 ≤ x)
    (ho : ∀ t, run t x % 2 = 1) :
    ∃ j ≥ i, run j x % 4 = run i x % 4 ∧ run (j + 1) x % 4 ≠ run i x % 4 := by
  let y := run i x
  let c := 4 + y % 4
  have hy : 8 ≤ y := Nat.le_trans hx (run_ge_initial i x hx)
  have hodd : y % 2 = 1 := ho i
  have hc : c = 5 ∨ c = 7 := by dsimp [c]; omega
  have hcy : c < y := by omega
  have hcr : c % 4 = y % 4 := by dsimp [c]; omega
  obtain ⟨k, a, he, ha⟩ := extract_four_power (y - c) (by omega)
  have hf : y = c + 4 ^ k * a := by omega
  have hk : 0 < k := by
    cases k with
    | zero =>
      simp at he
      have hdiv : 4 ∣ a := by omega
      exact (ha hdiv).elim
    | succ k => omega
  refine ⟨i + (k - 1), by omega, ?_, ?_⟩
  · rw [run_add]
    change run (k - 1) y % 4 = y % 4
    have hh := run_prefix (k - 1) k c a hc (by omega)
    rwa [← hf, hcr] at hh
  · rw [show i + (k - 1) + 1 = i + k by omega, run_add]
    change run k y % 4 ≠ y % 4
    have hh := (run_exit k c a hc ha).1
    rwa [← hf, hcr] at hh

theorem odd_run_changes_after (x i : Nat) (hx : 8 ≤ x)
    (ho : ∀ t, run t x % 2 = 1) :
    ∃ j > i, run j x % 4 ≠ run i x % 4 := by
  obtain ⟨j, hji, _, hj⟩ := odd_run_switch_after x i hx ho
  exact ⟨j + 1, by omega, hj⟩

theorem opposite_odd_residue_later (x i r : Nat) (hx : 8 ≤ x)
    (ho : ∀ t, run t x % 2 = 1) (hr : r = 1 ∨ r = 3) :
    ∃ j ≥ i, run j x % 4 = r := by
  by_cases hi : run i x % 4 = r
  · exact ⟨i, Nat.le_refl _, hi⟩
  · obtain ⟨j, hji, hj⟩ := odd_run_changes_after x i hx ho
    have hpari := ho i
    have hparj := ho j
    exact ⟨j, by omega, by omega⟩

theorem all_odd_reaches_switch_class (x : Nat) (hx : 8 ≤ x)
    (ho : ∀ t, run t x % 2 = 1) :
    ∃ j, run j x % 144 = 45 := by
  obtain ⟨i, _, hi⟩ := opposite_odd_residue_later x 0 3 hx ho (Or.inr rfl)
  obtain ⟨j, hji, hj⟩ := opposite_odd_residue_later x (i + 1) 1 hx ho (Or.inl rfl)
  obtain ⟨k, hkj, hk⟩ := opposite_odd_residue_later x (j + 1) 3 hx ho (Or.inr rfl)
  have h9 := odd_pattern_forces_nine x i j k ho (by omega) (by omega) hi hj hk
  obtain ⟨a, hak, ha⟩ := opposite_odd_residue_later x (k + 1) 1 hx ho (Or.inl rfl)
  obtain ⟨b, hba, hb, hnext⟩ := odd_run_switch_after x a hx ho
  have hb1 : run b x % 4 = 1 := hb.trans ha
  have hb3 : run (b + 1) x % 4 = 3 := by
    have hpar := ho (b + 1)
    omega
  have hd : run (k + 1) x ∣ run b x := by
    have he : k + 1 + (b - (k + 1)) = b := by omega
    simpa only [he] using state_dvd_later (k + 1) (b - (k + 1)) x
  have hb9 := Nat.dvd_trans h9 hd
  have hq : (run b x / 4) % 4 = 3 := by
    rw [run_succ_step, step, Nat.mul_mod, hb1, Nat.one_mul, Nat.mod_mod] at hb3
    exact hb3
  exact ⟨b, by omega⟩

private theorem orbit_eq (n k : Nat) : b n k = ((run k n : Nat) : ℚ) / 4 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [run_succ_step]
    exact OMA.R_oeis_a087665_R2.b_step n k (run k n) ih

end A087665Entry

theorem OMA.solution : OMA.R_oeis_a087665_R2.H1 := by
  intro n hn
  open A087665Entry in
  by_cases evenHit : ∃ j, run j n % 2 = 0
  · obtain ⟨j, hj⟩ := evenHit
    exact ⟨j, run j n, Nat.le_trans hn (run_ge_initial j n hn), orbit_eq n j, Or.inl hj⟩
  · have odd (j : Nat) : run j n % 2 = 1 := by
      have hne : run j n % 2 ≠ 0 := fun h => evenHit ⟨j, h⟩
      omega
    obtain ⟨j, hj⟩ := all_odd_reaches_switch_class n hn odd
    exact ⟨j, run j n, Nat.le_trans hn (run_ge_initial j n hn), orbit_eq n j, Or.inr hj⟩
