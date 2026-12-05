import FormalConjectures.ErdosProblems.«860»
/-! Choosing the multiples modulo `N !` shows `h N` is attained. If `h N < (3-ε)N` for all large `N = (k+1)^4`,
the Chinese remainder theorem gives an `m` such that every prime `p` in `(k^4, N]` can only use one of two
multiples, at offset `k^4 - p % k^2` or that plus `p`, i.e. `k^4 + k^2 * (p / k^2)`; these lie in a set of
`18 k^2` points, so `π((k+1)^4) ≤ π(k^4) + 18 k^2`. Summing, `π(k^4) ≤ C + 18 k^3`, against the Chebyshev lower
bound of Mathlib (taken at `k = s^2`).

Reused from the incumbent proof (it names no author): the scales `N = (k+1)^4`, modulus `k^2`, the Chinese
remainder choice of `m`, the two-position obstruction with target `3k^4 - k^2`, the injection of primes into
`O(k^2)` points (the two families of positions, `(k+1)^4 ≤ (2k)^4`), and the final comparison of
`(3-ε)(k+1)^4` with `3k^4-k^2` for large `εk`.
New here: indexing directly by `Fin (π N)` with a capped interval of indices, residues that avoid the product of
the primes, the factorial argument for attainment, the quotient argument replacing `only_two`, and Chebyshev with
telescoping in place of the divergence of the sum of reciprocals of primes. -/
open Finset Nat
theorem OMA.solution : type_of% @Erdos860.erdos_860.variants.erdos_selfridge_lower := by
  intro ε e H
  obtain ⟨C,H⟩ := Filter.eventually_atTop.1 (H.and (tendsto_natCast_atTop_atTop.eventually_gt_atTop (12/ε)))
  have Q k (c : C ≤ k) : primeCounting (k^4) ≤ primeCounting (C^4)+18*k^3 := by
    induction k, c using Nat.le_induction with
    | base => omega
    | succ k c i =>
    by_contra! T
    obtain ⟨N,hN⟩ : ∃ N, N=(k+1)^4 := ⟨_,rfl⟩
    rw [← hN] at T
    have T : primeCounting (k^4)+18*k^2 < primeCounting N := by nlinarith
    let p := nth Nat.Prime
    have P j : (p j).Prime := prime_nth_prime j
    have f := (div_lt_iff₀ e).1 (H k c).2
    have k0 : (0:ℝ)<k := by nlinarith
    have k1 : 0<k := mod_cast k0
    have g : Erdos860.h N+k^2 ≤ 3*k^4 := by
      have := not_le.1 (H N (by grind [Nat.le_self_pow four_ne_zero (k+1)])).1
      rify
      rw [hN] at *
      push_cast at this
      nlinarith [mul_lt_mul_of_pos_right f (show 0<(k:ℝ)^3+4*k^2+6*k+4 by positivity)]
    obtain ⟨u,hu⟩ := chineseRemainderOfFinset (fun j => p j+p j%k^2-k^4-1) p (range (primeCounting N)) (fun j _ => (P j).ne_zero) fun i _ j _ x => (coprime_primes (P i) (P j)).2 (x <| nth_injective infinite_setOfPred_prime ·)
    have n {j} : j < primeCounting N → p j < N+1 := nth_lt_of_lt_count
    obtain ⟨a,A,hA⟩ := Nat.sInf_mem (s := {L | ∀ m, 1 ≤ m → Erdos860.HasPrimeMultiples N m L}) ⟨N !*primeCounting N+1, fun m _ => ⟨fun i => N !*(m/N !+1+i), fun i j x => by simpa [factorial_ne_zero, Fin.val_inj] using x, fun i => ⟨(Nat.lt_mul_div_succ m (factorial_pos _)).trans_le (Nat.mul_le_mul_left _ (by omega)), by linarith [Nat.mul_div_le m N !, Nat.mul_le_mul_left N ! i.2], dvd_mul_of_dvd_left (dvd_factorial (P i).pos (le_of_lt_succ (n i.2))) _⟩⟩⟩ (u+1) (by omega)
    have M : ∀ j ∈ Ici (⟨primeCounting (k^4), by omega⟩ : Fin _), a j ∈ (range (18*k^2)).image fun i => if i<k^2 then u+1+k^4-i else u+1+k^4+k^2*(i-k^2) := by
      intro j J
      obtain ⟨l,r,d⟩ := hA j
      change _ < _ + Erdos860.h _ at r
      have b : k^4+1 ≤ p j := not_lt.1 ((lt_nth_iff_count_lt infinite_setOfPred_prime).not.1 (mem_Ici.1 J).not_gt)
      have v := mod_lt (p j) (pow_pos k1 2)
      have w := div_add_mod (p j) (k^2)
      have z : p j/k^2 < 17*k^2 := Nat.div_lt_of_lt_mul (by
        have := Nat.pow_le_pow_left (show k+1 ≤ 2*k by omega) 4
        nlinarith [n j.2, pow_pos k1 4])
      obtain ⟨t,h⟩ := dvd_add (modEq_iff_dvd.1 (hu j (mem_range.2 j.2))) (Int.natCast_dvd_natCast.2 d)
      have := Int.natCast_nonneg (p j%k^2)
      have x : (p j:ℤ)*0 < p j*t ∧ p j*t < p j*3 := by omega
      have := lt_of_mul_lt_mul_left x.1 (by positivity)
      have := lt_of_mul_lt_mul_left x.2 (by positivity)
      obtain rfl | rfl : t=1 ∨ t=2 := by omega
      · exact mem_image.2 ⟨p j%k^2, by simp; omega, by simp [v]; omega⟩
      · exact mem_image.2 ⟨k^2+p j/k^2, by simp; omega, by simp; omega⟩
    have := (card_le_card_of_injOn a M A.injOn).trans card_image_le
    simp at this
    omega
  obtain ⟨s,q⟩ : ∃ s, s=C+primeCounting (C^4)+1000 := ⟨_,rfl⟩
  have Q := Q (s^2) (by nlinarith)
  have h := (Chebyshev.psi_ge _).trans (Chebyshev.psi_le_primeCounting_mul_log ((s^2)^4))
  have l : Real.log (((s^2)^4:ℕ)+1) ≤ 8*s := by
    have := Real.log_le_sub_one_of_pos (show 0<(s:ℝ)+1 by positivity)
    have := Real.log_le_log (by positivity) (show (((s^2)^4:ℕ):ℝ)+1 ≤ (s+1)^8 from le_of_sub_nonneg (by push_cast; ring_nf; positivity))
    rw [Real.log_pow] at this
    norm_num at *
    linarith
  have m := (Real.log_le_log (by rw [q]; positivity) (lt_add_one _).le).trans l
  have Q : (primeCounting ((s^2)^4):ℝ) ≤ s+18*(s^2)^3 := by norm_cast; omega
  have y : (1000:ℝ) ≤ s := mod_cast (by omega)
  have := mul_le_mul Q m (Real.log_natCast_nonneg _) (by positivity)
  have := pow_le_pow_right₀ (show 1 ≤ (s:ℝ) by linarith) (show 2 ≤ 7 by simp)
  have : (s:ℝ)^8*(1/2) ≤ s^8*Real.log 2 := by gcongr; linarith [Real.log_two_gt_d9]
  push_cast at *
  nlinarith [mul_le_mul_of_nonneg_right y (show 0 ≤ (s:ℝ)^7 by positivity)]
