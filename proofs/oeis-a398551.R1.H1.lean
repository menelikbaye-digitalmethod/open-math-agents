import OMAReductions.R_oeis_a398551_R1

open OMA.S_oeis_a398551

private def isPrimeFuel (n : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | d, fuel + 1 =>
    if d * d > n then true
    else if n % d == 0 then false
    else isPrimeFuel n (d + 1) fuel

private def isPrimeB (n : ℕ) : Bool :=
  if n < 2 then false else isPrimeFuel n 2 26

private lemma isPrimeFuel_sound {n : ℕ} (hn : 2 ≤ n) (hsq : ∀ d, d ≥ 2 + 26 → d * d > n) :
    ∀ fuel d, 2 ≤ d → d + fuel = 28 → (∀ k, 2 ≤ k → k < d → ¬ k ∣ n) →
      (isPrimeFuel n d fuel = true ↔ n.Prime) := by
  intro fuel
  induction fuel with
  | zero =>
    intro d _ hd hnd
    have hgt : d * d > n := hsq d (by omega)
    simp only [isPrimeFuel, true_iff]
    rw [Nat.prime_def_lt']
    refine ⟨hn, fun m hm2 hmlt hmdvd => ?_⟩
    by_cases hmd : m < d
    · exact hnd m hm2 hmd hmdvd
    · obtain ⟨q, hq⟩ := hmdvd
      have hq2 : 2 ≤ q := by
        by_contra hq1
        have : q = 0 ∨ q = 1 := by omega
        rcases this with rfl | rfl <;> omega
      have hqd : q < d := by nlinarith
      exact hnd q hq2 hqd ⟨m, by linarith⟩
  | succ fuel ih =>
    intro d hd2 hd hnd
    simp only [isPrimeFuel]
    by_cases hgt : d * d > n
    · rw [if_pos hgt]
      simp only [true_iff]
      rw [Nat.prime_def_lt']
      refine ⟨hn, fun m hm2 hmlt hmdvd => ?_⟩
      by_cases hmd : m < d
      · exact hnd m hm2 hmd hmdvd
      · obtain ⟨q, hq⟩ := hmdvd
        have hq2 : 2 ≤ q := by
          by_contra hq1
          have : q = 0 ∨ q = 1 := by omega
          rcases this with rfl | rfl <;> omega
        have hqd : q < d := by nlinarith
        exact hnd q hq2 hqd ⟨m, by linarith⟩
    · rw [if_neg hgt]
      by_cases hdiv : n % d = 0
      · have hb : (n % d == 0) = true := beq_iff_eq.mpr hdiv
        rw [if_pos hb]
        simp only [Bool.false_eq_true, false_iff]
        intro hp
        have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hdiv
        have hdlt : d < n := by nlinarith
        rcases (Nat.dvd_prime hp).mp hdvd with h1 | h2 <;> omega
      · have hb : (n % d == 0) = false := beq_false_of_ne hdiv
        rw [if_neg (by simp [hb])]
        refine ih (d + 1) (by omega) (by omega) fun k hk2 hklt hkdiv => ?_
        by_cases hkd : k < d
        · exact hnd k hk2 hkd hkdiv
        · have : k = d := by omega
          subst this
          exact hdiv (Nat.mod_eq_zero_of_dvd hkdiv)

private lemma isPrimeB_iff {n : ℕ} (hn : n ≤ 630) : isPrimeB n = true ↔ n.Prime := by
  unfold isPrimeB
  by_cases hlt : n < 2
  · rw [if_pos hlt]
    simp only [Bool.false_eq_true, false_iff]
    intro hp; have := hp.two_le; omega
  · rw [if_neg hlt]
    exact isPrimeFuel_sound (by omega) (fun d hd => by nlinarith) 26 2 (by omega) rfl (fun k hk1 hk2 => by omega)

private def isIsoB (n : ℕ) : Bool :=
  isPrimeB n && !(isPrimeB (n - 2)) && !(isPrimeB (n + 2))

private lemma no_iso_628 : ∀ p : Fin 629, !(isIsoB p.val && isIsoB (628 - p.val)) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a398551_R1.H1 := by
  rintro ⟨p, q, hp, hq, hpq⟩
  have hp_le : p ≤ 628 := by omega
  have hq_eq : q = 628 - p := by omega
  subst hq_eq
  have hiso : ∀ n ≤ 628, IsIsolated n → isIsoB n = true := by
    intro n hn ⟨h1, h2, h3⟩
    simp only [isIsoB, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff]
    refine ⟨⟨(isPrimeB_iff (by omega)).mpr h1, fun h => h2 ((isPrimeB_iff (by omega)).mp h)⟩,
      fun h => h3 ((isPrimeB_iff (by omega)).mp h)⟩
  have h1 := hiso p hp_le hp
  have h2 := hiso (628 - p) (by omega) hq
  have hchk := no_iso_628 ⟨p, by omega⟩
  simp [h1, h2] at hchk
