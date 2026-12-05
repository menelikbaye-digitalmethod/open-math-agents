import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R3_H2_R1

import Mathlib.Data.Nat.Sqrt

import Mathlib.Tactic



/-!

A repeated prime z in the registered range has even exponent.

For an odd exponent, the odd part of z+1 could only be 1 or one

of the four unsupplied small primes. The resulting seven values

of z are all composite.



At exponent two modulo four, the odd part of z^2+1 must be prime.

Small factors are excluded by the supply and product bounds. Two

distinct medium factors would both be repeated and exceed the

thin budget. A small finite square check excludes two equal factors.

-/



namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R3_H2_R1_H1_R3



open scoped BigOperators



theorem component_divides {n z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (mem : z ∈ n.primeFactors) : 1 + z ^ n.factorization z ∣ 2*n := by
  rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
  exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) mem

/-- Every odd prime in a unitary contribution divides n. -/
theorem component_prime_divides {n z p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (zmem : z ∈ n.primeFactors) (prime : p.Prime) (p2 : p ≠ 2)
    (div : p ∣ 1 + z ^ n.factorization z) : p ∣ n := by
  have base : ¬p∣2 := fun h =>
    p2 ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp h)
  exact ((prime.dvd_mul.mp (div.trans (component_divides hn zmem))).resolve_left base)

private theorem two_components {n z r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (zmem : z ∈ n.primeFactors) (rmem : r ∈ n.primeFactors) (ne : z ≠ r) :
    (1+z^n.factorization z)*(1+r^n.factorization r) ∣ 2*n := by
  rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
  have sub : ({z,r} : Finset ℕ) ⊆ n.primeFactors := Finset.insert_subset_iff.mpr
    ⟨zmem, Finset.singleton_subset_iff.mpr rmem⟩
  simpa only [Finset.prod_pair ne] using
    Finset.prod_dvd_prod_of_subset _ _ (fun p => 1+p^n.factorization p) sub

private theorem v_one {n p : ℕ} (n0 : n ≠ 0) (hp : p.Prime) (d : p ∣ n)
    (simple : ¬p^2∣n) : n.factorization p = 1 := by
  have lo := hp.factorization_pos_of_dvd n0 d
  have hi := mt (hp.pow_dvd_iff_le_factorization n0).mpr simple
  omega

/-- A first-power odd prime cannot be supplied by two distinct components. -/
theorem no_second_simple_supply {n z r p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (zmem : z ∈ n.primeFactors) (rmem : r ∈ n.primeFactors) (ne : z ≠ r)
    (prime : p.Prime) (p2 : p ≠ 2) (simple : ¬p^2∣n)
    (supplied : p∣1+r^n.factorization r) : ¬p∣1+z^n.factorization z := by
  intro second
  have dd : p^2∣2*n := by
    rw [pow_two]
    exact (mul_dvd_mul second supplied).trans (two_components hn zmem rmem ne)
  have cop := ((Nat.coprime_primes prime Nat.prime_two).mpr p2).pow_left 2
  exact simple (cop.dvd_mul_left.mp dd)


private theorem supplied_by_forced {p : ℕ} (h : p ∈ ({3,5,7,19,31,607} : Finset ℕ)) :
    ∃ r ∈ ({3,5,7,19,31,223,607,3967,8191,19423} : Finset ℕ), r.Prime ∧ r ≠ 2 ∧ r ≤ 19423 ∧ p ∣ r+1 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨5, by decide, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨19, by decide, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨223, by decide, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨607, by decide, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨3967, by decide, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨19423, by decide, by norm_num, by decide, by decide, by decide⟩


/-- The listed small primes already have their one allowed incoming occurrence. -/
theorem saturated_excluded {n z p : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (spec : ∀ x, x∈S ↔ x.Prime ∧ x≠2 ∧ x^2∣n)
    (large : ∀ x∈S, 25000≤x) (forcedDvd : ∀ x∈({3,5,7,19,31,223,607,3967,8191,19423} : Finset ℕ), x∣n)
    (zmem : z∈n.primeFactors) (zlarge : 25000≤z) (prime : p.Prime)
    (psat : p∈({3,5,7,19,31,607} : Finset ℕ)) : ¬p∣1+z^n.factorization z := by
  have pbounds : p≠2 ∧ p≤607 := by
    have cert : ∀ r∈({3,5,7,19,31,607} : Finset ℕ), r≠2 ∧ r≤607 := by decide +kernel
    exact cert p psat
  have psimple : ¬p^2∣n := by
    intro sq
    have plarge := large p ((spec p).mpr ⟨prime,pbounds.1,sq⟩)
    omega
  obtain ⟨r, rf, rp, r2, rl, pr⟩ := supplied_by_forced psat
  have rd := forcedDvd r rf
  have rmem := Nat.mem_primeFactors.mpr ⟨rp,rd,hn.2.ne'⟩
  have rsimple : ¬r^2∣n := by
    intro sq
    have rlarge := large r ((spec r).mpr ⟨rp,r2,sq⟩)
    omega
  have supply : p∣1+r^n.factorization r := by
    simpa [v_one hn.2.ne' rp rd rsimple, Nat.add_comm] using pr
  exact no_second_simple_supply hn zmem rmem (by omega) prime pbounds.1 psimple supply

private theorem pair_lower {S : Finset ℕ} {z p : ℕ} (zS : z∈S) (pS : p∈S)
    (ne : p≠z) :
    (1+5/(p:ℚ))*(1+5/(z:ℚ)) ≤ ∏ i∈S, (1+5/(i:ℚ)) := by
  have sub : ({p,z} : Finset ℕ) ⊆ S := Finset.insert_subset pS (Finset.singleton_subset_iff.mpr zS)
  have le := Finset.prod_le_prod_of_subset_of_one_le (f := fun i : ℕ => 1 + 5/(i:ℚ))
    sub (fun _ _ => by positivity) (fun _ _ _ => le_add_of_nonneg_right (by positivity))
  simpa only [Finset.prod_pair ne] using le

private theorem reciprocal_lower {x y : ℕ} (xp : 0<x) (xy : x≤y) :
    (1+5/(y:ℚ)) ≤ 1+5/(x:ℚ) := by
  have xqp : (0:ℚ) < x := by exact_mod_cast xp
  have hxy : (x:ℚ) ≤ y := by exact_mod_cast xy
  exact add_le_add (le_rfl : (1:ℚ)≤1) (div_le_div_of_nonneg_left (by norm_num) xqp hxy)

/-- A second repeated prime cannot be below 41249 in this branch. -/
theorem other_repeat_large {S : Finset ℕ} {z p : ℕ} (zS : z∈S) (pS : p∈S)
    (ne : p≠z) (zp : 0<z) (pp : 0<p) (zwide : z<63473)
    (thin : ∏ i∈S, (1+5/(i:ℚ)) ≤ 5001/5000) : 41249≤p := by
  by_contra! low
  have zl := reciprocal_lower (y := 63472) zp (by omega)
  have pl := reciprocal_lower (y := 41248) pp (by omega)
  have both := mul_le_mul pl zl (by positivity) (by positivity)
  have allowed := both.trans ((pair_lower zS pS ne).trans thin)
  norm_num at allowed

/-- Two additional repeated primes at most 50000 cannot coexist with z. -/
theorem small_pair_not_repeated {S : Finset ℕ} {z p r : ℕ} (zS : z∈S) (pS : p∈S) (rS : r∈S)
    (ne : p≠r) (pz : p≠z) (rz : r≠z) (zp : 0<z) (pp : 0<p) (rp : 0<r)
    (zwide : z<63473) (pwide : p≤50000) (rwide : r≤50000)
    (thin : ∏ i∈S, (1+5/(i:ℚ)) ≤ 5001/5000) : False := by
  have sub : ({p,r,z} : Finset ℕ) ⊆ S := Finset.insert_subset_iff.mpr
    ⟨pS, Finset.insert_subset_iff.mpr ⟨rS, Finset.singleton_subset_iff.mpr zS⟩⟩
  have tri := (Finset.prod_le_prod_of_subset_of_one_le (f := fun i : ℕ => 1+5/(i:ℚ))
    sub (fun _ _ => by positivity) (fun _ _ _ => le_add_of_nonneg_right (by positivity))).trans thin
  rw [Finset.prod_insert (by simp [ne,pz]), Finset.prod_pair rz] at tri
  have zl := reciprocal_lower (y := 63472) zp (by omega)
  have pl := reciprocal_lower pp pwide
  have rl := reciprocal_lower rp rwide
  have lower := (mul_le_mul pl (mul_le_mul rl zl (by positivity) (by positivity))
    (by positivity) (by positivity)).trans tri
  norm_num at lower

/-- A small odd divisor of the contribution must be one of the unsupplied terminals. -/
theorem small_component_terminal {n z p : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (spec : ∀ x, x∈S ↔ x.Prime ∧ x≠2 ∧ x^2∣n)
    (large : ∀ x∈S, 25000≤x) (forcedDvd : ∀ x∈({3,5,7,19,31,223,607,3967,8191,19423} : Finset ℕ), x∣n)
    (small : ∀ x : ℕ, x.Prime → x∣n → ¬x^2∣n → x<41348 → x=2 ∨ x∈({3,5,7,19,31,223,607,3967,8191,19423} : Finset ℕ))
    (thin : ∏ x∈S, (1+5/(x:ℚ)) ≤ 5001/5000)
    (zS : z∈S) (zhi : z<63473) (hp : p.Prime) (p2 : p≠2) (pl : p<41249)
    (divide : p∣1+z^n.factorization z) : p∈({223,3967,8191,19423} : Finset ℕ) := by
  obtain ⟨zp,z2,zsq⟩ := (spec z).mp zS
  have zn := (dvd_pow_self z (by decide : 2≠0)).trans zsq
  have zmem := Nat.mem_primeFactors.mpr ⟨zp,zn,hn.2.ne'⟩
  have pn := component_prime_divides hn zmem hp p2 divide
  have pz : p≠z := by
    rintro rfl
    have ep := zp.factorization_pos_of_dvd hn.2.ne' zn
    exact zp.not_dvd_one ((Nat.dvd_add_iff_left (dvd_pow_self p ep.ne')).mpr divide)
  have simple : ¬p^2∣n := by
    intro sq
    have repeated := (spec p).mpr ⟨hp,p2,sq⟩
    exact (not_lt_of_ge (other_repeat_large zS repeated pz zp.pos hp.pos zhi thin)) pl
  have fm := (small p hp pn simple (by omega)).resolve_left p2
  have partition : ∀ r∈({3,5,7,19,31,223,607,3967,8191,19423} : Finset ℕ), r∈({3,5,7,19,31,607} : Finset ℕ) ∨ r∈({223,3967,8191,19423} : Finset ℕ) := by decide +kernel
  rcases partition p fm with full | t
  · exact False.elim (saturated_excluded hn spec large forcedDvd zmem (large z zS) hp full divide)
  · exact t

private theorem terminal_simple {n p : ℕ} {S : Finset ℕ}
    (spec : ∀ x, x∈S ↔ x.Prime ∧ x≠2 ∧ x^2∣n)
    (large : ∀ x∈S, 25000≤x) (hp : p.Prime) (term : p∈({223,3967,8191,19423} : Finset ℕ)) : ¬p^2∣n := by
  have bounds : ∀ r∈({223,3967,8191,19423} : Finset ℕ), r≠2 ∧ r<25000 := by decide +kernel
  intro sq
  obtain ⟨p2,pl⟩ := bounds p term
  exact (not_lt_of_ge (large p ((spec p).mpr ⟨hp,p2,sq⟩))) pl

private theorem odd_divisor_small {z p : ℕ} (zp : z.Prime) (zl : 25000≤z) (zhi : z<63473)
    (hp : p.Prime) (p2 : p≠2) (d : p∣z+1) : p<41249 := by
  have binary := (zp.odd_of_ne_two (by omega)).add_one.two_dvd
  have cop := (Nat.coprime_primes Nat.prime_two hp).mpr p2.symm
  have pd := cop.mul_dvd_of_dvd_of_dvd binary d
  have bound := Nat.le_of_dvd (by positivity) pd
  omega

/-- The odd part of z+1 is one or a single unsupplied small prime. -/
theorem odd_exponent_shape {n z : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (spec : ∀ x, x∈S ↔ x.Prime ∧ x≠2 ∧ x^2∣n)
    (large : ∀ x∈S, 25000≤x) (forcedDvd : ∀ x∈({3,5,7,19,31,223,607,3967,8191,19423} : Finset ℕ), x∣n)
    (small : ∀ x : ℕ, x.Prime → x∣n → ¬x^2∣n → x<41348 → x=2 ∨ x∈({3,5,7,19,31,223,607,3967,8191,19423} : Finset ℕ))
    (thin : ∏ x∈S, (1+5/(x:ℚ)) ≤ 5001/5000)
    (zS : z∈S) (zhi : z<63473) (odd : Odd (n.factorization z)) :
    ∃ b : Fin 16, ∃ r∈insert 1 ({223,3967,8191,19423} : Finset ℕ), z+1=2^(b:ℕ)*r := by
  obtain ⟨zp,z2,zsq⟩ := (spec z).mp zS
  have zl := large z zS
  have zn := (dvd_pow_self z (by decide : 2≠0)).trans zsq
  have zmem := Nat.mem_primeFactors.mpr ⟨zp,zn,hn.2.ne'⟩
  have divide : z+1∣1+z^n.factorization z := by
    simpa [Nat.add_comm] using odd.nat_add_dvd_pow_add_pow z 1
  let b := (z+1).factorization 2
  obtain ⟨w,shape⟩ := Nat.ordProj_dvd (z+1) 2
  change z+1=2^b*w at shape
  have b16 : b<16 := by
    have lower := Nat.le_of_dvd (Nat.succ_pos z)
      (show (2:ℕ)^b∣z+1 from ⟨w,shape⟩)
    by_contra! big
    have heavy := Nat.pow_le_pow_right (n := 2) (by decide) big
    norm_num at heavy
    omega
  have no2 : ¬2∣w := by
    intro h
    have high : (2:ℕ)^(b+1)∣z+1 := by
      rw [shape, pow_succ]
      exact mul_dvd_mul_left _ h
    have impossible := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.succ_ne_zero z)).mp high
    change b+1≤b at impossible
    omega
  have classification {p : ℕ} (hp : p.Prime) (pd : p∣w) : p∈({223,3967,8191,19423} : Finset ℕ) := by
    have p2 : p≠2 := by rintro rfl; exact no2 pd
    have total : p∣z+1 := shape ▸ pd.mul_left _
    apply small_component_terminal hn spec large forcedDvd small thin zS zhi hp p2
      (odd_divisor_small zp zl zhi hp p2 total)
    exact total.trans divide
  refine ⟨⟨b,b16⟩,w,?_,shape⟩
  by_cases one : w=1
  · simp [one]
  obtain ⟨p,hp,pw⟩ := Nat.exists_prime_and_dvd one
  have pt := classification hp pw
  have pn2 : p≠2 := by rintro rfl; exact no2 pw
  obtain ⟨v,wshape⟩ := pw
  have vs : v=1 := by
    by_contra vn
    obtain ⟨r,hr,rv⟩ := Nat.exists_prime_and_dvd vn
    have rW : r∣w := wshape ▸ rv.mul_left p
    have rt := classification hr rW
    have smallW : w≤63473 := by
      have val : w≤z+1 := Nat.le_of_dvd (Nat.succ_pos z) (shape ▸ dvd_mul_left w (2^b))
      omega
    by_cases e : p=r
    · subst r
      have sq : p^2∣w := by rw [wshape,pow_two]; exact mul_dvd_mul_left p rv
      have sqZ : p^2∣z+1 := shape ▸ sq.mul_left _
      have total := (sqZ.trans divide).trans (component_divides hn zmem)
      have cop := ((Nat.coprime_primes hp Nat.prime_two).mpr pn2).pow_left 2
      exact terminal_simple spec large hp pt (cop.dvd_mul_left.mp total)
    · have gap : ∀ a∈({223,3967,8191,19423} : Finset ℕ), ∀ c∈({223,3967,8191,19423} : Finset ℕ), a≠c → 63473<a*c := by decide +kernel
      have dvd : p*r∣w := wshape ▸ mul_dvd_mul_left p rv
      have wp : 0<w := by
        by_contra! zero
        have wz : w=0 := by omega
        simp [wz] at shape
      exact (not_lt_of_ge ((Nat.le_of_dvd wp dvd).trans smallW)) (gap p pt r rt e)
  rw [wshape,vs,mul_one]
  exact Finset.mem_insert_of_mem pt

private theorem no_odd_shape (b : Fin 16) {r : ℕ} (hr : r∈insert 1 ({223,3967,8191,19423} : Finset ℕ))
    (lo : 25001≤2^(b:ℕ)*r) (hi : 2^(b:ℕ)*r≤63473) : ¬ (2^(b:ℕ)*r-1).Prime := by
  have table : ∀ b : Fin 16, ∀ r∈insert 1 ({223,3967,8191,19423} : Finset ℕ),
      25001≤2^(b:ℕ)*r → 2^(b:ℕ)*r≤63473 →
      2^(b:ℕ)*r-1∈({28543,31735,32763,32767,38845,57087,63471} : Finset ℕ) := by
    decide +kernel
  have possibilities := table b r hr lo hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at possibilities
  intro prime
  rcases possibilities with e|e|e|e|e|e|e <;> rw [e] at prime <;> norm_num at prime


/-- The repeated prime in the registered range must occur to an even exponent. -/
theorem exponent_even {n z : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (spec : ∀ x, x∈S ↔ x.Prime ∧ x≠2 ∧ x^2∣n)
    (large : ∀ x∈S, 25000≤x) (forcedDvd : ∀ x∈({3,5,7,19,31,223,607,3967,8191,19423} : Finset ℕ), x∣n)
    (small : ∀ x : ℕ, x.Prime → x∣n → ¬x^2∣n → x<41348 → x=2 ∨ x∈({3,5,7,19,31,223,607,3967,8191,19423} : Finset ℕ))
    (thin : ∏ x∈S, (1+5/(x:ℚ)) ≤ 5001/5000)
    (zS : z∈S) (zhi : z<63473) : Even (n.factorization z) := by
  by_contra uneven
  have odd := Nat.not_even_iff_odd.mp uneven
  obtain ⟨b,r,mem,eq⟩ := odd_exponent_shape hn spec large forcedDvd small thin zS zhi odd
  have zl := large z zS
  have fake := no_odd_shape b mem (by omega) (by omega)
  rw [← eq, Nat.add_sub_cancel] at fake
  exact fake ((spec z).mp zS).1

private theorem half_norm {z : ℕ} (odd : Odd z) :
    z^2+1=2*((z^2+1)/2) ∧ Odd ((z^2+1)/2) := by
  obtain ⟨t, shape⟩ := odd
  have eq : z^2+1=2*(2*t*(t+1)+1) := by rw [shape]; ring
  have half : (z^2+1)/2=2*t*(t+1)+1 := by
    rw [eq, Nat.mul_comm 2, Nat.mul_div_cancel _ (by decide : 0<2)]
  refine ⟨by rwa [half], ⟨t*(t+1),?_⟩⟩
  rw [half]
  ring

private theorem square_layer_divides {z e : ℕ} (residue : e%4=2) :
    z^2+1∣1+z^e := by
  have repr : e=2*(2*(e/4)+1) := by omega
  have odd : Odd (2*(e/4)+1) := ⟨e/4,rfl⟩
  nth_rw 1 [repr, pow_mul]
  rw [Nat.add_comm 1 ((z^2)^(2*(e/4)+1))]
  simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow (z^2) 1

private theorem quadratic_prime_residue {z p : ℕ} (prime : p.Prime) (p2 : p≠2)
    (dvd : p∣z^2+1) : p%4=1 := by
  have dvd' : p ∣ z^(2^1)+1 := by simpa using dvd
  obtain ⟨j, eq⟩ := Nat.pow_pow_add_primeFactors_one_lt prime p2 dvd'
  change p=j*4+1 at eq
  omega

set_option maxRecDepth 14000 in
set_option maxHeartbeats 20000000 in
private theorem square_table :
    ∀ i : Fin 938,
      let p : ℕ := 41249+4*(i:ℕ)
      let value := 2*p^2-1
      (Nat.sqrt value)^2≠value := by decide +kernel

private theorem no_square_norm {z p : ℕ} (lo : 41249≤p) (hi : p<45000) (residue : p%4=1) :
    z^2+1≠2*p^2 := by
  intro eq
  let i : Fin 938 := ⟨(p-41249)/4,by omega⟩
  have shape : p=41249+4*(i:ℕ) := by dsimp [i]; omega
  have not_square := square_table i
  dsimp only at not_square
  rw [← shape] at not_square
  have zy : z^2=2*p^2-1 := by omega
  apply not_square
  rw [← zy]
  simp [pow_two]

/-- If z has exponent two modulo four, the odd part of z^2+1 is a prime of n. -/
theorem quadratic_norm_prime {n z q : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (spec : ∀ x, x∈S ↔ x.Prime ∧ x≠2 ∧ x^2∣n)
    (large : ∀ x∈S, 25000≤x) (forcedDvd : ∀ x∈({3,5,7,19,31,223,607,3967,8191,19423} : Finset ℕ), x∣n)
    (small : ∀ x : ℕ, x.Prime → x∣n → ¬x^2∣n → x<41348 → x=2 ∨ x∈({3,5,7,19,31,223,607,3967,8191,19423} : Finset ℕ))
    (thin : ∏ x∈S, (1+5/(x:ℚ)) ≤ 5001/5000)
    (zS : z∈S) (zhi : z<63473) (qlo : 50000<q)
    (unique : ∀ p : ℕ, p.Prime → p∣n → ¬p^2∣n → 19423<p → p<126943 → p=q)
    (residue : n.factorization z%4=2) : ((z^2+1)/2).Prime ∧ (z^2+1)/2∣n := by
  obtain ⟨zp,z2,zsq⟩ := (spec z).mp zS
  have zl := large z zS
  have zn := (dvd_pow_self z (by decide : 2≠0)).trans zsq
  have zmem := Nat.mem_primeFactors.mpr ⟨zp,zn,hn.2.ne'⟩
  let D := (z^2+1)/2
  change D.Prime ∧ D∣n
  have norm : z^2+1=2*D ∧ Odd D := half_norm (zp.odd_of_ne_two z2)
  have supply := square_layer_divides (z := z) residue
  have Dlo : 1<D := by
    have sq := Nat.pow_le_pow_left zl 2
    have eq := norm.1
    omega
  have Dhi : D≤2014347392 := by
    have sq := Nat.pow_le_pow_left (show z≤63472 by omega) 2
    have eq := norm.1
    norm_num at sq
    omega
  have details {p : ℕ} (hp : p.Prime) (pd : p∣D) :
      41249≤p ∧ p%4=1 ∧ p∣n ∧ p≠z := by
    have p2 : p≠2 := by rintro rfl; exact norm.2.not_two_dvd_nat pd
    have pNorm : p∣z^2+1 := norm.1 ▸ pd.mul_left 2
    have pclass := quadratic_prime_residue hp p2 pNorm
    have pin := component_prime_divides hn zmem hp p2 (pNorm.trans supply)
    have pz : p≠z := by
      intro same
      subst p
      have d := Nat.dvd_sub pNorm (dvd_pow_self z (by decide : 2≠0))
      rw [Nat.add_sub_cancel_left] at d
      exact zp.not_dvd_one d
    have pmin : 41249≤p := by
      by_contra! low
      have tm := small_component_terminal hn spec large forcedDvd small thin zS zhi hp p2 low
        (pNorm.trans supply)
      have bad : ∀ r∈({223,3967,8191,19423} : Finset ℕ), r%4=3 := by decide +kernel
      have := bad p tm
      omega
    exact ⟨pmin,pclass,pin,pz⟩
  have Dprime : D.Prime := by
    by_contra not_prime
    obtain ⟨p,hp,pD⟩ := Nat.exists_prime_and_dvd (show D≠1 by omega)
    obtain ⟨m,shape⟩ := pD
    have m1 : m≠1 := by rintro rfl; exact not_prime (by simpa [shape] using hp)
    obtain ⟨r,hr,rm⟩ := Nat.exists_prime_and_dvd m1
    have rD : r∣D := shape ▸ rm.mul_left p
    have product : p*r∣D := shape ▸ mul_dvd_mul_left p rm
    have up := (Nat.le_of_dvd (by omega : 0<D) product).trans Dhi
    obtain ⟨pl,pclass,pn,pz⟩ := details hp (show p∣D from ⟨m,shape⟩)
    obtain ⟨rl,rclass,rn,rz⟩ := details hr rD
    by_cases equal : p=r
    · subst r
      have square : p^2∣D := by simpa [pow_two] using product
      obtain ⟨j,eq⟩ := square
      have j1 : j=1 := by
        have jpos : 0<j := by
          by_contra! zero
          have jzero : j=0 := by omega
          simp [jzero] at eq
          omega
        by_contra neq
        have hbig := Nat.mul_le_mul (Nat.pow_le_pow_left pl 2) (show 2≤j by omega)
        norm_num at hbig
        omega
      have zsq : z^2+1=2*p^2 := by rw [norm.1,eq,j1,mul_one]
      have pHi : p<45000 := by
        by_contra! big
        have squareHeavy := Nat.pow_le_pow_left big 2
        norm_num at squareHeavy
        rw [j1,mul_one] at eq
        omega
      exact no_square_norm pl pHi pclass zsq
    · have pHi : p≤50000 := by
        by_contra! big
        have hbig := Nat.mul_le_mul (show 50001≤p by omega) rl
        norm_num at hbig
        omega
      have rHi : r≤50000 := by
        by_contra! big
        have hbig := Nat.mul_le_mul pl (show 50001≤r by omega)
        norm_num at hbig
        omega
      have pS : p∈S := by
        apply (spec p).mpr
        refine ⟨hp,by omega,?_⟩
        by_contra! nor
        have eq := unique p hp pn nor (by omega) (by omega)
        omega
      have rS : r∈S := by
        apply (spec r).mpr
        refine ⟨hr,by omega,?_⟩
        by_contra! nor
        have eq := unique r hr rn nor (by omega) (by omega)
        omega
      exact small_pair_not_repeated zS pS rS equal pz rz zp.pos hp.pos hr.pos zhi pHi rHi thin
  exact ⟨Dprime,(details Dprime dvd_rfl).2.2.1⟩

/-- The first even exponent class forces a further prime divisor. -/

def H1 : Prop :=

  ∀ z : Fin 63473, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → ¬ 16381 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 41348 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423) →
    let extra := fun q : ℕ => 19423 < q ∧ q.Prime ∧ q ∣ n ∧ ¬ q ^ 2 ∣ n
    let window := fun q : ℕ => extra q ∧ q < 126943
    ∀ q, window q → 50000 < q → (∀ r, window r → r = q) →
      (z : ℕ) ∈ S → q+1 = 2*(z : ℕ) → (z : ℕ)%3 = 1 →
      n.factorization (z : ℕ) % 4 = 2 →
      ((((z : ℕ)^2+1)/2).Prime ∧ ((z : ℕ)^2+1)/2 ∣ n) → padicValNat 2 n ≤ A



/-- The remaining exponent is a positive multiple of four. -/

def H2 : Prop :=

  ∀ z : Fin 63473, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → ¬ 16381 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 41348 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423) →
    let extra := fun q : ℕ => 19423 < q ∧ q.Prime ∧ q ∣ n ∧ ¬ q ^ 2 ∣ n
    let window := fun q : ℕ => extra q ∧ q < 126943
    ∀ q, window q → 50000 < q → (∀ r, window r → r = q) →
      (z : ℕ) ∈ S → q+1 = 2*(z : ℕ) → (z : ℕ)%3 = 1 →
      4 ∣ n.factorization (z : ℕ) → 4 ≤ n.factorization (z : ℕ) → padicValNat 2 n ≤ A



set_option maxHeartbeats 1500000 in

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R3_H2_R1.H1 := by

  intro h₁ h₂ z
  obtain ⟨A,one⟩ := h₁ z
  obtain ⟨B,two⟩ := h₂ z
  refine ⟨max A B,?_⟩
  intro n hn nonsquare S spec minimum budget h4 d3 d5 d7 d19 extension
    h16 no32 d31 d223 d607 d3967 lowA thin big d8191 no7933 no16381 d19423 small
  dsimp only
  intro q window qlarge unique zS link z3
  have required : ∀ p∈({3,5,7,19,31,223,607,3967,8191,19423} : Finset ℕ), p∣n := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact d3
    · exact d5
    · exact d7
    · exact d19
    · exact d31
    · exact d223
    · exact d607
    · exact d3967
    · exact d8191
    · exact d19423
  have smallClass : ∀ p : ℕ, p.Prime → p∣n → ¬p^2∣n → p<41348 → p=2 ∨ p∈({3,5,7,19,31,223,607,3967,8191,19423} : Finset ℕ) := by
    intro p hp pn p1 psmall
    simpa only [Finset.mem_insert, Finset.mem_singleton] using small p hp pn p1 psmall
  have eEven := exponent_even hn spec big required smallClass thin zS z.isLt
  have residue : n.factorization (z : ℕ) % 4 = 2 ∨ n.factorization (z : ℕ) % 4 = 0 := by
    obtain ⟨v,shape⟩ := eEven
    clear * - shape
    omega
  rcases residue with e2|e0
  · have uniq : ∀ p : ℕ, p.Prime → p∣n → ¬p^2∣n → 19423<p → p<126943 → p=q :=
      fun p pp pn p1 lower upper => unique p ⟨⟨lower,pp,pn,p1⟩,upper⟩
    have norm := quadratic_norm_prime hn spec big required smallClass thin zS z.isLt qlarge uniq e2
    exact (one n hn nonsquare S spec minimum budget h4 d3 d5 d7 d19 extension
      h16 no32 d31 d223 d607 d3967 lowA thin big d8191 no7933 no16381 d19423 small
      q window qlarge unique zS link z3 e2 norm).trans (le_max_left _ _)
  · have dz : 4∣n.factorization (z : ℕ) := Nat.dvd_of_mod_eq_zero e0
    obtain ⟨zp,_,zsq⟩ := (spec (z : ℕ)).mp zS
    have e2 := (zp.pow_dvd_iff_le_factorization hn.2.ne').mp zsq
    have e4 : 4≤n.factorization (z : ℕ) := by
      clear * - e2 e0
      omega
    exact (two n hn nonsquare S spec minimum budget h4 d3 d5 d7 d19 extension
      h16 no32 d31 d223 d607 d3967 lowA thin big d8191 no7933 no16381 d19423 small
      q window qlarge unique zS link z3 dz e4).trans (le_max_right _ _)



end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R3_H2_R1_H1_R3

