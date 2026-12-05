import OMAStatements.S_oeis_a276270

open OMA.S_oeis_a276270 Polynomial

private theorem prod_residue (l : List ℕ) (h : ∀ q ∈ l, q % 4 = 1) :
    l.prod % 4 = 1 := by
  induction l with
  | nil => decide
  | cons q l ih =>
    have hq := h q (by simp)
    have hl := ih (fun r hr => h r (by simp [hr]))
    rw [List.prod_cons, Nat.mul_mod, hq, hl]

private theorem prime_residue (N : ℕ) : ∃ p, p.Prime ∧ N < p ∧ p % 4 = 3 := by
  let w := 4 * N.factorial - 1
  have hn := Nat.factorial_pos N
  have hw : w % 4 = 3 := by dsimp [w]; omega
  have hpositive : w ≠ 0 := by omega
  have hprod := Nat.prod_primeFactorsList hpositive
  by_contra! hall
  have hu (p : ℕ) (hp : p ∈ w.primeFactorsList) : p % 4 = 1 := by
    have hprime := Nat.prime_of_mem_primeFactorsList hp
    have hd : p ∣ w := Nat.dvd_of_mem_primeFactorsList hp
    have hgt : N < p := by
      by_contra! hle
      have := Nat.dvd_sub (dvd_mul_of_dvd_right (Nat.dvd_factorial hprime.pos hle) 4) hd
      rw [show 4 * N.factorial - w = 1 by dsimp [w]; omega] at this
      exact hprime.ne_one (Nat.dvd_one.1 this)
    have htwo : p ≠ 2 := by rintro rfl; omega
    obtain ⟨j, hj⟩ := hprime.odd_of_ne_two htwo
    have := hall p hprime hgt
    omega
  have hp := prod_residue w.primeFactorsList hu
  rw [hprod, hw] at hp
  omega

private theorem nonsquare {p : ℕ} (hp : p.Prime) (hm : p % 4 = 3) :
    ∀ x : ZMod p, x ^ 2 ≠ -1 := by
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  intro x hx
  have htwo : (2 : ZMod p) ≠ 0 := fun hz => by
    have := Nat.le_of_dvd two_pos ((CharP.cast_eq_zero_iff (ZMod p) p 2).mp hz)
    omega
  have hne : x ≠ 0 := by rintro rfl; norm_num at hx
  have hf := ZMod.pow_card_sub_one_eq_one hne
  have he : p-1 = 2*(p/2) := by omega
  have ho : p/2 = 2*(p/4)+1 := by omega
  rw [he, pow_mul, hx, ho, pow_succ, pow_mul] at hf
  simp at hf
  exact htwo (by linear_combination -hf)

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a276270.main) := by
  intro h
  let P : ℤ[X] := (X^2+1)^2
  have hP : 1 ≤ P.natDegree := by
    have hd : (X^2+1 : ℤ[X]).natDegree = 2 := by
      rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_X_pow]
      simp
    simp [P, natDegree_pow, hd]
  obtain ⟨N, _, hc⟩ := h.2.1 P P hP hP
  obtain ⟨p, hp, hnp, hm⟩ := prime_residue N
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  obtain ⟨x, _, y, _, hs⟩ := hc p hp hnp 0
  let A : ZMod p := (x : ZMod p)^2+1
  let B : ZMod p := (y : ZMod p)^2+1
  have he : A^2+B^2 = 0 := by
    simpa [P,A,B] using hs
  by_cases hb : B = 0
  · apply nonsquare hp hm (y : ZMod p)
    change (y : ZMod p)^2+1=0 at hb
    linear_combination hb
  · apply nonsquare hp hm (A/B)
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hb)]
    linear_combination he
