import OMAReductions.R_oeis_a060264_R1

open OMA.S_oeis_a060264

theorem OMA.solution : OMA.R_oeis_a060264_R1.H1 := by
  intro n _hn
  have hspec := Nat.find_spec (Nat.exists_infinite_primes (2 * n + 1))
  change (a n).Prime ∧ Set.InjOn (fun i : ℕ => i ^ 2 % a n) (Set.Icc 1 n)
  have hp : (a n).Prime := hspec.2
  have hge : 2 * n + 1 ≤ a n := hspec.1
  refine ⟨hp, ?_⟩
  intro i hi j hj heq
  rw [Set.mem_Icc] at hi hj
  have hsym : ∀ u v : ℕ, 1 ≤ u → u ≤ n → 1 ≤ v → v ≤ n → v ≤ u → u ^ 2 % a n = v ^ 2 % a n → u = v := by
    intro u v hu1 hun hv1 hvn hvu hmod
    have hdvd : a n ∣ u ^ 2 - v ^ 2 := by
      have h1 : v ^ 2 ≤ u ^ 2 := Nat.pow_le_pow_left hvu 2
      have hmod' : u ^ 2 ≡ v ^ 2 [MOD a n] := hmod
      have hZ : (a n : ℤ) ∣ ((u ^ 2 : ℕ) : ℤ) - ((v ^ 2 : ℕ) : ℤ) :=
        Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hmod').symm
      rw [← Int.natCast_sub h1] at hZ
      exact Int.natCast_dvd_natCast.mp hZ
    have hfac : u ^ 2 - v ^ 2 = (u + v) * (u - v) := Nat.sq_sub_sq u v
    rw [hfac] at hdvd
    rcases hp.dvd_mul.mp hdvd with h2 | h1
    · have hle : a n ≤ u + v := Nat.le_of_dvd (by omega) h2
      omega
    · by_contra hne
      have hle : a n ≤ u - v := Nat.le_of_dvd (by omega) h1
      omega
  rcases le_total j i with hji | hij
  · exact hsym i j hi.1 hi.2 hj.1 hj.2 hji heq
  · exact (hsym j i hj.1 hj.2 hi.1 hi.2 hij heq.symm).symm
