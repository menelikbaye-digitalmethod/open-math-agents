import OMAReductions.R_oeis_a001013_R1

/-!
# Products of smaller factorials and prime-free final intervals

Given a factorization of k!, remove a factorial m! that contains the largest
prime at most k. The other factors multiply to (m+1)(m+2)...k. If the interval
has length one, k is already a product of factorials. The two remaining
hypotheses concern intervals of length two and of length at least three.

For k at most 256 the proof checks all possible intervals. A prime divisor r
of a product of factorials must occur in some j! with j at least r. Trying
each such j! as a factor rules out a candidate when every choice fails.
A separate bound on products of factorials shows that the final interval
product must be divisible by 64 when k is greater than 256. In the pair
case, its odd member also forces divisibility by 9.
-/

namespace OMA.R_oeis_a001013_R1_H2_R1

open OMA.S_oeis_a001013

/-- Every prime divisor of a product of factorials brings its entire factorial with it. -/
private theorem factorial_of_prime_divisor {n r : ℕ} (hn : IsJordanPolya n)
    (hr : r.Prime) (hd : r ∣ n) : r.factorial ∣ n := by
  obtain ⟨s, _, rfl⟩ := hn
  obtain ⟨j, hj, h⟩ := hr.prime.exists_mem_multiset_map_dvd hd
  exact (Nat.factorial_dvd_factorial (hr.dvd_factorial.mp h)).trans
    (Multiset.dvd_prod (Multiset.mem_map_of_mem _ hj))

/-- Remove a factorial that contains the largest prime up to k. -/
private theorem strip {k : ℕ} (hk : 3 ≤ k) (h : FactorialOfSmaller k) :
    ∃ m < k, k / 2 < m ∧ (∀ p ≤ k, p.Prime → p ≤ m) ∧
      IsJordanPolya (k.descFactorial (k-m)) := by
  classical
  obtain ⟨s, hs, hprod⟩ := h
  let primes := (Finset.range (k+1)).filter Nat.Prime
  have nonempty : primes.Nonempty := ⟨2, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), Nat.prime_two⟩⟩
  let p := primes.max' nonempty
  have hp := Finset.mem_filter.mp (primes.max'_mem nonempty)
  have hpk : p ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp.1)
  have hd : p ∣ (s.map Nat.factorial).prod := hprod ▸ hp.2.dvd_factorial.mpr hpk
  obtain ⟨m, hm, hpm⟩ := hp.2.prime.exists_mem_multiset_map_dvd hd
  have largest (r : ℕ) (hr : r ≤ k) (hprime : r.Prime) : r ≤ m :=
    (primes.le_max' r (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hprime⟩)).trans
      (hp.2.dvd_factorial.mp hpm)
  obtain ⟨b, hb, hbhalf, hbk⟩ := Nat.exists_prime_lt_and_le_two_mul (k/2) (by omega)
  refine ⟨m,(hs m hm).2, hbhalf.trans_le (largest b (by omega) hb), largest, ?_⟩
  have hmk := (hs m hm).2
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hm
  refine ⟨t, fun j hj => (hs j (Multiset.mem_cons_of_mem hj)).1, ?_⟩
  simp only [Multiset.map_cons, Multiset.prod_cons] at hprod
  apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos m)
  rw [hprod]
  have ht := Nat.factorial_mul_descFactorial (Nat.sub_le k m)
  rw [show k - (k-m) = m by omega] at ht
  exact ht.symm


/-- Peel a factorial containing a prime divisor. The depth bound makes this a necessary test. -/
private def trial : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | fuel+1, x, cap =>
    let r := Nat.findGreatest (fun p => Nat.Prime p ∧ p ∣ x) cap
    if r = 0 then true else if ¬ r.factorial ∣ x then false else
    if cap.factorial ≤ x then true else
      (List.range (cap+1-r)).any fun d =>
        let f := (r+d).factorial
        decide (f ∣ x) && trial fuel (x / f) cap

private theorem trial_of_jp (fuel x cap : ℕ) (hx : IsJordanPolya x) : trial fuel x cap := by
  induction fuel generalizing x with
  | zero => rfl
  | succ fuel ih =>
    simp only [trial]
    split
    · rfl
    next hne =>
      let r := Nat.findGreatest (fun p => Nat.Prime p ∧ p ∣ x) cap
      have hr : r.Prime ∧ r ∣ x := Nat.findGreatest_of_ne_zero rfl hne
      have hfac := factorial_of_prime_divisor hx hr.1 hr.2
      dsimp only [r] at hfac
      rw [if_neg (not_not.mpr hfac)]
      split
      · rfl
      next hsize =>
        obtain ⟨s, hs, hprod⟩ := hx
        have hd : r ∣ (s.map Nat.factorial).prod := hprod ▸ hr.2
        obtain ⟨j, hj, hdj⟩ := hr.1.prime.exists_mem_multiset_map_dvd hd
        have hrj := hr.1.dvd_factorial.mp hdj
        obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hj
        simp only [Multiset.map_cons, Multiset.prod_cons] at hprod
        have htx : (t.map Nat.factorial).prod = x / j.factorial := by
          rw [← hprod, Nat.mul_div_cancel_left _ (Nat.factorial_pos _)]
        have hxpos : 0 < x := by
          rw [← hprod]
          exact Nat.mul_pos (Nat.factorial_pos _) (Multiset.prod_pos (by
            intro y hy
            obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hy
            exact Nat.factorial_pos _))
        have hjdx : j.factorial ∣ x := ⟨_, hprod.symm⟩
        have hjc : j < cap := by
          by_contra! h
          have := Nat.le_of_dvd hxpos hjdx
          have := Nat.factorial_le h
          omega
        apply List.any_eq_true.mpr
        refine ⟨j-r, List.mem_range.mpr (by omega), ?_⟩
        change (decide ((r + (j-r)).factorial ∣ x) && trial fuel (x/(r+(j-r)).factorial) cap) = true
        rw [show r + (j-r) = j by omega]
        simp only [decide_eq_true hjdx, Bool.true_and]
        exact ih _ ⟨t, fun i hi => hs i (Multiset.mem_cons_of_mem hi), htx⟩


/-- Every small index recognized here is a product of copies of 2!, 3!, and 5!. -/
private def smallProduct (k : ℕ) : Prop := ∃ a : Fin 9, ∃ b : Fin 5, ∃ c : Fin 2,
    2^a.val * 6^b.val * 120^c.val = k

private instance (k : ℕ) : Decidable (smallProduct k) := by unfold smallProduct; infer_instance

private theorem jp_of_small {k : ℕ} (h : smallProduct k) : IsJordanPolya k := by
  obtain ⟨a,b,c,rfl⟩ := h
  refine ⟨Multiset.replicate a.val 2 + Multiset.replicate b.val 3 + Multiset.replicate c.val 5, ?_, ?_⟩
  · intro i hi
    simp only [Multiset.mem_add, Multiset.mem_replicate] at hi
    rcases hi with ((⟨_,rfl⟩ | ⟨_,rfl⟩) | ⟨_,rfl⟩) <;> decide
  · simp [Nat.factorial]

private def lastPrime (k : ℕ) : ℕ := Nat.findGreatest Nat.Prime k

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
/-- The offset d indexes the interval of length d+2 ending at k. -/
private theorem small_cases : ∀ k : Fin 257,
    3 ≤ k.val → k.val ≠ 9 → k.val ≠ 10 →
    smallProduct k.val ∨ ((lastPrime k.val).Prime ∧
      ∀ d : Fin (k.val - lastPrime k.val - 1),
        trial 3 (k.val.descFactorial (d.val+2)) k.val = false) := by
  decide +kernel


/-- Largest products allowed by budgets of zero through five factors of two. -/
private def budget : Fin 6 → ℕ := ![1, 6, 36, 216, 5040, 30240]

private theorem budget_bound {x : ℕ} (hx : IsJordanPolya x) (t : Fin 6)
    (h : ¬ 2^(t.val+1) ∣ x) : x ≤ budget t := by
  have rules : ∀ j : Fin 8, 2 ≤ j.val → ∀ t : Fin 6,
      2^(t.val+1) ∣ j.val.factorial ∨ ∃ u : Fin 6,
        2^(t.val+1) ∣ j.val.factorial * 2^(u.val+1) ∧
        j.val.factorial * budget u ≤ budget t := by decide +kernel
  obtain ⟨s, hs, rfl⟩ := hx
  induction s using Multiset.induction_on generalizing t with
  | empty =>
    change 1 ≤ budget t
    exact (show ∀ i : Fin 6, 1 ≤ budget i by decide) t
  | cons j s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons] at h ⊢
    let y := (s.map Nat.factorial).prod
    change ¬ 2^(t.val+1) ∣ j.factorial * y at h
    change j.factorial * y ≤ budget t
    have hsmall : j < 8 := by
      by_contra! hbig
      have hd : 2^(t.val+1) ∣ (8 : ℕ).factorial :=
        (Nat.pow_dvd_pow 2 (by omega : t.val+1 ≤ 6)).trans (by decide)
      exact h (dvd_mul_of_dvd_left (hd.trans (Nat.factorial_dvd_factorial hbig)) _)
    obtain done | ⟨u, hd, hbound⟩ := rules ⟨j,hsmall⟩ (hs j (by simp)) t
    · exact (h (dvd_mul_of_dvd_left done _)).elim
    have hy : ¬ 2^(u.val+1) ∣ y := fun div =>
      h (hd.trans (Nat.mul_dvd_mul_left j.factorial div))
    exact (Nat.mul_le_mul_left j.factorial
      (ih u (fun i hi => hs i (Multiset.mem_cons_of_mem hi)) hy)).trans hbound

/-- Without a factor of three, each factorial in the product must be 2!. -/
private theorem only_twos {s : Multiset ℕ} (hs : ∀ j ∈ s, 2 ≤ j)
    (h : ¬ 3 ∣ (s.map Nat.factorial).prod) : (s.map Nat.factorial).prod = 2^s.card := by
  have same : ∀ j ∈ s, j = 2 := by
    intro j hj
    have lower := hs j hj
    by_contra ne
    exact h ((Nat.prime_three.dvd_factorial.mpr (by omega : 3 ≤ j)).trans
      (Multiset.dvd_prod (Multiset.mem_map_of_mem _ hj)))
  have hc := Multiset.eq_replicate_of_mem same
  conv_lhs => rw [hc]
  simp [Nat.factorial]

/-- At most one factorial divisible by three can occur if nine does not divide x.
Its index is at most five. All other factors are powers of two. -/
private theorem odd_divisor_bound {x d : ℕ} (hx : IsJordanPolya x)
    (hn : ¬ 9 ∣ x) (odd : Odd d) (hd : d ∣ x) : d ≤ 120 := by
  obtain ⟨s, hs, rfl⟩ := hx
  by_cases three : 3 ∣ (s.map Nat.factorial).prod
  · obtain ⟨j, hj, hit⟩ := Nat.prime_three.prime.exists_mem_multiset_map_dvd three
    obtain ⟨t,rfl⟩ := Multiset.exists_cons_of_mem hj
    simp only [Multiset.map_cons, Multiset.prod_cons] at hn hd
    have cap : j ≤ 5 := by
      by_contra! large
      exact hn (dvd_mul_of_dvd_left ((show 9 ∣ (6 : ℕ).factorial by decide).trans
        (Nat.factorial_dvd_factorial large)) _)
    have rest : ¬ 3 ∣ (t.map Nat.factorial).prod := fun other => hn (Nat.mul_dvd_mul hit other)
    rw [only_twos (fun i hi => hs i (Multiset.mem_cons_of_mem hi)) rest] at hd
    have dvd := (odd.coprime_two_right.pow_right t.card).dvd_of_dvd_mul_right hd
    exact (Nat.le_of_dvd (Nat.factorial_pos _) dvd).trans (Nat.factorial_le cap)
  · rw [only_twos hs three] at hd
    have one := (odd.coprime_two_right.pow_right s.card).eq_one_of_dvd hd
    omega

private theorem pair_nine {k : ℕ} (hk : 256 < k)
    (hj : IsJordanPolya (k*(k-1))) : 9 ∣ k ∨ 9 ∣ k-1 := by
  have nine : 9 ∣ k*(k-1) := by
    by_contra hn
    rcases Nat.even_or_odd k with even | odd
    · have odd : Odd (k-1) := Nat.odd_iff.mpr (by obtain ⟨a,ha⟩ := even; omega)
      have := odd_divisor_bound hj hn odd (dvd_mul_left (k-1) k)
      omega
    · have := odd_divisor_bound hj hn odd (dvd_mul_right k (k-1))
      omega
  have cop : k.Coprime (k-1) := (Nat.coprime_self_sub_right (by omega)).mpr k.coprime_one_right
  exact (cop.isPrimePow_dvd_mul (show IsPrimePow 9 from ⟨3,2,Nat.prime_three.prime,by decide,by decide⟩)).mp nine

private theorem pair_residue {k : ℕ} (hk : 256 < k)
    (hj : IsJordanPolya (k*(k-1))) : 64 ∣ k ∨ 64 ∣ k-1 := by
  have h64 : 64 ∣ k*(k-1) := by
    by_contra hn
    have small := budget_bound hj (5 : Fin 6) hn
    change k*(k-1) ≤ 30240 at small
    have := Nat.mul_le_mul (show 257 ≤ k by omega) (show 256 ≤ k-1 by omega)
    omega
  have hcop : k.Coprime (k-1) :=
    (Nat.coprime_self_sub_right (by omega)).mpr k.coprime_one_right
  exact (hcop.isPrimePow_dvd_mul (show IsPrimePow 64 from ⟨2,6,Nat.prime_two.prime,by decide,by decide⟩)).mp h64

set_option maxRecDepth 4096 in
private theorem pair_classes {k : ℕ} (hk : 256 < k)
    (hj : IsJordanPolya (k*(k-1))) : k%576 ∈ ([0,1,64,513] : List ℕ) := by
  have htwo := pair_residue hk hj
  have hthree := pair_nine hk hj
  have table : ∀ r : Fin 576, (r.val%64 = 0 ∨ r.val%64 = 1) →
      (r.val%9 = 0 ∨ r.val%9 = 1) → r.val ∈ ([0,1,64,513] : List ℕ) := by decide +kernel
  apply table ⟨k%576, Nat.mod_lt _ (by decide)⟩
  · change (k%576)%64 = 0 ∨ (k%576)%64 = 1
    rw [Nat.mod_mod_of_dvd k (by decide : 64 ∣ 576)]
    omega
  · change (k%576)%9 = 0 ∨ (k%576)%9 = 1
    rw [Nat.mod_mod_of_dvd k (by decide : 9 ∣ 576)]
    omega

/-- A product of the two final consecutive integers, after the finite range. -/
def H1 : Prop := ∀ k : ℕ, 256 < k → ¬ k.Prime → ¬ (k-1).Prime → k%576 ∈ ([0,1,64,513] : List ℕ) →
    IsJordanPolya (k * (k-1)) → IsJordanPolya k

/-- Longer final intervals start after every prime up to k. -/
def H2 : Prop := ∀ k m : ℕ, 256 < k → k / 2 < m → m+3 ≤ k →
    (∀ p ≤ k, p.Prime → p ≤ m) → 64 ∣ k.descFactorial (k-m) →
    IsJordanPolya (k.descFactorial (k-m)) → IsJordanPolya k

theorem main : H1 → H2 → OMA.R_oeis_a001013_R1.H2 := by
  intro pair longer k hk composite nine ten smaller
  obtain ⟨m, hmk, half, primes, tail⟩ := strip hk smaller
  by_cases single : k-m = 1
  · simpa [single, Nat.descFactorial] using tail
  have two : 2 ≤ k-m := by omega
  by_cases small : k ≤ 256
  · obtain certified | ⟨hp, table⟩ := small_cases ⟨k, by omega⟩ hk nine ten
    · exact jp_of_small certified
    have hlast : lastPrime k ≤ m := primes _ (Nat.findGreatest_le k) hp
    have idx : k-m-2 < k-lastPrime k-1 := by omega
    have ht := table ⟨k-m-2, idx⟩
    change trial 3 (k.descFactorial (k-m-2+2)) k = false at ht
    rw [show k-m-2+2 = k-m by omega] at ht
    exact Bool.noConfusion ((trial_of_jp 3 _ k tail).symm.trans ht)
  by_cases short : k-m = 2
  · have product : IsJordanPolya (k*(k-1)) := by
      simpa [short, Nat.descFactorial, Nat.mul_comm] using tail
    apply pair k (by omega) composite
    · intro hp
      have := primes (k-1) (by omega) hp
      omega
    · exact pair_classes (by omega) product
    · exact product
  apply longer k m (by omega) half (by omega) primes _ tail
  by_contra h
  have cap := budget_bound tail (5 : Fin 6) h
  change k.descFactorial (k-m) ≤ 30240 at cap
  have base : 129 ≤ k+1-(k-m) := by omega
  have bound : 129^3 ≤ k.descFactorial (k-m) :=
    (Nat.pow_le_pow_left base 3).trans
      ((Nat.pow_le_pow_right (by omega) (by omega)).trans (Nat.pow_sub_le_descFactorial k (k-m)))
  omega

end OMA.R_oeis_a001013_R1_H2_R1
