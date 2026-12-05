import OMAReductions.R_Erdos938_erdos_938_R1

/-! Parity of prime exponents gives the square-times-cube description of powerful numbers. -/

open Nat

private theorem powerful_form (u v : ℕ) : Powerful (u^2 * v^3) := by
  intro p hp
  have prime := prime_of_mem_primeFactors hp
  rcases prime.dvd_mul.mp (dvd_of_mem_primeFactors hp) with h | h
  · exact (pow_dvd_pow_of_dvd (prime.dvd_of_dvd_pow h) 2).mul_right _
  · exact ((pow_dvd_pow p (by decide : 2 ≤ 3)).trans
      (pow_dvd_pow_of_dvd (prime.dvd_of_dvd_pow h) 3)).mul_left _

private theorem representation (n : ℕ) (hn : Powerful n) : ∃ u v : ℕ, u^2 * v^3 = n := by
  rcases eq_or_ne n 0 with rfl | h
  · exact ⟨0, 0, by decide⟩
  let e := n.factorization
  refine ⟨∏ p ∈ n.primeFactors, p ^ ((e p - 3 * (e p % 2))/2),
    ∏ p ∈ n.primeFactors, p ^ (e p % 2), ?_⟩
  conv_rhs => rw [← prod_factorization_pow_eq_self h]
  rw [← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib,
    Finsupp.prod, support_factorization]
  apply Finset.prod_congr rfl
  intro p hp
  have : 2 ≤ e p := ((prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization h).mp (hn p hp)
  rw [← pow_mul, ← pow_mul, ← pow_add]
  congr 1
  change _ = e p
  omega

theorem OMA.solution : OMA.R_Erdos938_erdos_938_R1.H1 := by
  rintro ⟨B, bound⟩
  apply Set.Finite.subset (Finset.finite_toSet (Finset.range (B+1)).powerset)
  rintro P ⟨⟨s,d,-,hs⟩,k,rfl⟩
  have inf : (Set.ofPred Powerful).Infinite := Set.infinite_of_forall_exists_gt fun n =>
    ⟨(n+1)^2 * 1^3, powerful_form _ _, by nlinarith⟩
  let f := nth Powerful
  have mono : StrictMono f := nth_strictMono inf
  have rep (i) := representation (f i) (nth_mem_of_infinite inf i)
  have ab : f k < f (k+1) := mono (by omega)
  have bc : f (k+1) < f (k+2) := mono (by omega)
  have idx (x : ℕ) (hx : x ∈ ({f k, f (k+1), f (k+2)} : Finset ℕ)) :
      ∃ j < 3, s + j*d = x := by
    have hx' : x ∈ (↑({f k, f (k+1), f (k+2)} : Finset ℕ) : Set ℕ) := hx
    rw [hs] at hx'
    obtain ⟨j, hj, e⟩ := hx'
    exact ⟨j, by exact_mod_cast hj, e⟩
  have sum : f k + f (k+2) = 2*f (k+1) := by
    obtain ⟨i,hi,ei⟩ := idx (f k) (by simp)
    obtain ⟨j,hj,ej⟩ := idx (f (k+1)) (by simp)
    obtain ⟨l,hl,el⟩ := idx (f (k+2)) (by simp)
    interval_cases i <;> interval_cases j <;> interval_cases l <;> omega
  have last := bound _ _ _ ab bc sum (rep _) (rep _) (rep _) (by
    rintro m ha hc hne u v rfl
    have eqn : f (count Powerful (u^2*v^3)) = u^2*v^3 := nth_count (powerful_form u v)
    rw [← eqn] at ha hc
    have := mono.lt_iff_lt.mp ha
    have := mono.lt_iff_lt.mp hc
    rw [show count Powerful (u^2*v^3) = k+1 by omega] at eqn
    exact hne eqn.symm)
  apply Finset.mem_powerset.2
  intro x hx
  change x ∈ ({f k, f (k+1), f (k+2)} : Finset ℕ) at hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  apply Finset.mem_range.2
  omega
