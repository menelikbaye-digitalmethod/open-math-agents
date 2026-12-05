import OMAStatements.S_mo_486288
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_486288.main := by
  intro p k hp
  let S := {n : ℕ | p < n ∧ ¬ n ∣ p.factorial ^ n + n.factorial ^ p}
  let T := {n : ℕ | p < n ∧ n.Prime}
  have sub : T ⊆ S := fun q ⟨hpq, hq⟩ => ⟨hpq, fun h => by
    rw [add_comm] at h
    have := (hq.dvd_factorial.1 (hq.dvd_of_dvd_pow ((Nat.dvd_add_right (dvd_pow (Nat.dvd_factorial hq.pos le_rfl) hp.ne_zero)).1 h)))
    omega⟩
  have low {j : ℕ} (hj : j ∈ S) : ∃ r ∈ T, r ≤ j := by
    by_contra! h
    refine hj.2 (dvd_add ?_ (dvd_pow (Nat.dvd_factorial (by linarith [hj.1]) le_rfl) hp.ne_zero))
    have hj0 : j ≠ 0 := by linarith [hj.1]
    have hm0 := Nat.factorial_ne_zero p
    rw [← Nat.factorization_le_iff_dvd hj0 (pow_ne_zero _ hm0), Nat.factorization_pow, Finsupp.le_def]
    intro r; simp only [Finsupp.smul_apply, smul_eq_mul]
    by_cases hr : r.Prime
    · by_cases hrj : r ∣ j
      · have hrp : r ≤ p := le_of_not_gt fun hp' => not_le_of_gt (h r ⟨hp', hr⟩) (Nat.le_of_dvd (by omega) hrj)
        nlinarith [Nat.factorization_lt r hj0, hr.factorization_pos_of_dvd hm0 (hr.dvd_factorial.2 hrp)]
      · simp [Nat.factorization_eq_zero_of_not_dvd hrj]
    · simp [Nat.factorization_eq_zero_of_not_prime j hr]
  exact ⟨fun ⟨hkS, hmS⟩ => let ⟨r, hrT, hrk⟩ := low hkS; ⟨le_antisymm hrk (hmS (sub hrT)) ▸ hrT, fun q hq => hmS (sub hq)⟩,
    fun ⟨hkT, hmT⟩ => ⟨sub hkT, fun j hj => let ⟨r, hrT, hrj⟩ := low hj; (hmT hrT).trans hrj⟩⟩
