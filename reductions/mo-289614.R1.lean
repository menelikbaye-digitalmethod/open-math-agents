import OMAStatements.S_mo_289614

/-!
Every counterexample must occur at an odd divisor of a finite least common
multiple offset by one of the first k odd primes. This formalizes the
pigeonhole approach described by Gerhard Paseman in the source discussion.
The largest divisor needed in the LCM is half the largest prime gap in the
prefix, since every common prime power is odd and divides an even difference.
-/

namespace OMA.R_mo_289614_R1

open OMA.S_mo_289614 (q)

private theorem q_strict : StrictMono q := by
  intro i j hij
  exact Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega : i + 1 < j + 1)

private theorem q_odd (i : ℕ) : Odd (q i) := by
  have hp := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (i + 1)
  have ht := Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega : 0 < i + 1)
  rw [Nat.nth_prime_zero_eq_two] at ht
  exact hp.odd_of_ne_two (ne_of_gt ht)

private theorem odd_dvd_even_le_half {d m : ℕ} (hodd : Odd d) (heven : Even m)
    (hm : 0 < m) (hd : d ∣ m) : d ≤ m / 2 := by
  obtain ⟨l, rfl⟩ := hd
  have hl : l % 2 = 0 := by
    have he := Nat.even_iff.mp heven
    rwa [Nat.mul_mod, Nat.odd_iff.mp hodd, one_mul, Nat.mod_mod] at he
  have hlpos : 0 < l := Nat.pos_of_ne_zero fun hz => by simp [hz] at hm
  have hmul := Nat.mul_le_mul_left d (show 2 ≤ l by omega)
  omega

private theorem odd_lcm_of_prime_power_bounds {x B : ℕ} (hx : x ≠ 0)
    (hodd : ¬ 2 ∣ x) (hb : ∀ p ∈ x.primeFactors, p ^ x.factorization p ≤ B) :
    x ∣ ((Finset.Icc 1 B).filter Odd).lcm id := by
  let candidates := (Finset.Icc 1 B).filter Odd
  have hpos : candidates.lcm id ≠ 0 := by
    apply Finset.lcm_ne_zero_iff.mpr
    intro p hp
    have hlow := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
    exact Nat.ne_of_gt hlow
  apply (Nat.factorization_le_iff_dvd hx hpos).mp
  intro p
  by_cases hpp : p ∈ x.primeFactors
  · obtain ⟨hp, hpx, _⟩ := Nat.mem_primeFactors.mp hpp
    have hp2 : p ≠ 2 := fun h => hodd (h ▸ hpx)
    apply (hp.pow_dvd_iff_le_factorization hpos).mp
    apply Finset.dvd_lcm (f := id)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨Nat.pow_pos hp.pos, hb p hpp⟩, (hp.odd_of_ne_two hp2).pow⟩
  · have hz : x.factorization p = 0 := by
      rwa [← Finsupp.notMem_support_iff, Nat.support_factorization]
    rw [hz]
    exact Nat.zero_le _

private theorem candidate_divisor {k n : ℕ} (hk : 1 ≤ k) (he : Even n)
    (hn : q (k - 1) < n)
    (hpbound : ∀ i < k, ∀ p, p.Prime → p ∣ n - q i → p < q (k - 1)) :
    ∃ i < k, n - q i ∣ ((Finset.Icc 1 ((q (k - 1) - 3) / 2)).filter Odd).lcm id := by
  classical
  let x : ℕ → ℕ := fun i => n - q i
  have hqi (i : ℕ) (hi : i < k) : q i ≤ q (k - 1) := q_strict.monotone (by omega)
  have hx (i : ℕ) (hi : i < k) : x i ≠ 0 := by
    dsimp [x]
    have := hqi i hi
    omega
  have hodd (i : ℕ) (hi : i < k) : ¬ 2 ∣ x i := by
    have hqn := hqi i hi
    have hqodd := Nat.odd_iff.mp (q_odd i)
    have hnrem := Nat.even_iff.mp he
    rw [Nat.dvd_iff_mod_eq_zero]
    dsimp [x]
    omega
  by_cases hone : ∃ i < k, x i = 1
  · obtain ⟨i, hi, hxone⟩ := hone
    refine ⟨i, hi, ?_⟩
    change x i ∣ _
    rw [hxone]
    exact one_dvd _
  have hchoose (i : Fin k) : ∃ p ∈ (x i).primeFactors,
      ∀ r ∈ (x i).primeFactors, r ^ (x i).factorization r ≤ p ^ (x i).factorization p := by
    obtain ⟨r, hr, hrd⟩ := Nat.exists_prime_and_dvd (show x i ≠ 1 from fun h => hone ⟨i, i.isLt, h⟩)
    exact Finset.exists_max_image _ _ ⟨r, hr.mem_primeFactors hrd (hx i i.isLt)⟩
  choose p hp hmax using hchoose
  let idx : Fin k → ℕ := fun i => Nat.count Nat.Prime (p i) - 1
  have idx_eq (i : Fin k) : q (idx i) = p i := by
    obtain ⟨hpprime, hpdvd, _⟩ := Nat.mem_primeFactors.mp (hp i)
    have gt_two : 2 < p i := by
      have hpne : p i ≠ 2 := fun h => hodd i i.isLt (h ▸ hpdvd)
      exact lt_of_le_of_ne hpprime.two_le hpne.symm
    have hcount : q (Nat.count Nat.Prime (p i) - 1) = p i := by
      have heq := Nat.nth_count hpprime
      have hcnt : 0 < Nat.count Nat.Prime (p i) := by
        have h := (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mp
          (show Nat.nth Nat.Prime 0 < Nat.nth Nat.Prime (Nat.count Nat.Prime (p i)) by
            simpa [heq] using gt_two)
        exact h
      unfold q
      rw [show Nat.count Nat.Prime (p i) - 1 + 1 = Nat.count Nat.Prime (p i) by omega, heq]
    exact hcount
  have idx_lt (i : Fin k) : idx i < k - 1 := by
    have hfac := Nat.mem_primeFactors.mp (hp i)
    have hlt := hpbound i i.isLt (p i) hfac.1 hfac.2.1
    rw [← idx_eq i] at hlt
    exact q_strict.lt_iff_lt.mp hlt
  obtain ⟨i, _, j, _, hne, hij⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (s := (Finset.univ : Finset (Fin k))) (t := Finset.range (k - 1)) (f := idx)
      (by simpa using (show k - 1 < k by omega))
      (fun v _ => Finset.mem_coe.mpr (Finset.mem_range.mpr (idx_lt v)))
  have heqp : p i = p j := by rw [← idx_eq i, ← idx_eq j, hij]
  let e := min ((x i).factorization (p i)) ((x j).factorization (p j))
  have hpowi : p i ^ e ∣ x i :=
    ((Nat.prime_of_mem_primeFactors (hp i)).pow_dvd_iff_le_factorization (hx i i.isLt)).mpr
      (min_le_left _ _)
  have hpowj : p i ^ e ∣ x j := by
    rw [heqp]
    exact ((Nat.prime_of_mem_primeFactors (hp j)).pow_dvd_iff_le_factorization (hx j j.isLt)).mpr
      (min_le_right _ _)
  have hi_ne_j : q i ≠ q j := by
    intro h
    exact hne (Fin.ext (q_strict.injective h))
  have hmin (v : ℕ) : 3 ≤ q v := by
    simpa [q] using (q_strict.monotone (Nat.zero_le v))
  have hodd_pow : Odd (p i ^ e) := by
    have h := Nat.mem_primeFactors.mp (hp i)
    exact (h.1.odd_of_ne_two fun heq => hodd i i.isLt (heq ▸ h.2.1)).pow
  have hgap (a b : ℕ) (hb : b < k) (hab : q a < q b) (hd : p i ^ e ∣ q b - q a) :
      p i ^ e ≤ (q (k - 1) - 3) / 2 := by
    have haodd := Nat.odd_iff.mp (q_odd a)
    have hbodd := Nat.odd_iff.mp (q_odd b)
    have hdiffeven : Even (q b - q a) := Nat.even_iff.mpr (by omega)
    have hlo := hmin a
    have hhi := hqi b hb
    exact (odd_dvd_even_le_half hodd_pow hdiffeven (by omega) hd).trans (by omega)
  have hpow_le : p i ^ e ≤ (q (k - 1) - 3) / 2 := by
    rcases lt_or_gt_of_ne hi_ne_j with hi | hj
    · have hdiff : x i - x j = q j - q i := by
        have := hqi j j.isLt
        dsimp [x]
        omega
      have hd := Nat.dvd_sub hpowi hpowj
      rw [hdiff] at hd
      exact hgap i j j.isLt hi hd
    · have hdiff : x j - x i = q i - q j := by
        have := hqi i i.isLt
        dsimp [x]
        omega
      have hd := Nat.dvd_sub hpowj hpowi
      rw [hdiff] at hd
      exact hgap j i i.isLt hj hd
  by_cases hei : (x i).factorization (p i) ≤ (x j).factorization (p j)
  · have hbound : p i ^ (x i).factorization (p i) ≤ (q (k - 1) - 3) / 2 := by
      simpa [e, min_eq_left hei] using hpow_le
    exact ⟨i, i.isLt, odd_lcm_of_prime_power_bounds (hx i i.isLt) (hodd i i.isLt)
      fun r hr => (hmax i r hr).trans hbound⟩
  · have hbound : p j ^ (x j).factorization (p j) ≤ (q (k - 1) - 3) / 2 := by
      simpa [e, min_eq_right (le_of_not_ge hei), heqp] using hpow_le
    exact ⟨j, j.isLt, odd_lcm_of_prime_power_bounds (hx j j.isLt) (hodd j j.isLt)
      fun r hr => (hmax j r hr).trans hbound⟩

/-- Goldbach for the even integer immediately following the last prime in the prefix. -/
def H1 : Prop := ∀ k : ℕ, 1 ≤ k → 6 ≤ q (k - 1) + 1 →
    ∃ i < k, (q (k - 1) + 1 - q i).Prime

/-- Beyond that boundary, check only offsets by divisors of the finite odd LCM. -/
def H2 : Prop := ∀ k n : ℕ, 1 ≤ k → Even n → 6 ≤ n → q (k - 1) + 1 < n →
    (∀ i < k, ¬ (n - q i).Prime) →
    (∃ i < k, n - q i ∣ ((Finset.Icc 1 ((q (k - 1) - 3) / 2)).filter Odd).lcm id) →
    ∃ i < k, ∃ r, r.Prime ∧ r ∣ n - q i ∧ q (k - 1) ≤ r

theorem main : H1 → H2 → type_of% @OMA.S_mo_289614.main := by
  intro boundary_check finite_check k n hk he h6 hn hnp
  by_cases hb : n = q (k - 1) + 1
  · subst n
    obtain ⟨i, hi, hprime⟩ := boundary_check k hk h6
    exact False.elim (hnp i hi hprime)
  by_contra bad
  apply bad (finite_check k n hk he h6 (by omega) hnp ?_)
  apply candidate_divisor hk he hn
  intro i hi p hp hdvd
  exact lt_of_not_ge fun hle => bad ⟨i, hi, p, hp, hdvd, hle⟩

end OMA.R_mo_289614_R1
