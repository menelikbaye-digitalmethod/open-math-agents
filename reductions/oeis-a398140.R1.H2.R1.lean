import OMAReductions.R_oeis_a398140_R1

/-!
# Prime-complete products of four consecutive positive integers

Credit: @csjune

The first input is the four-term case of Luca and Najman, *On the largest
prime factor of x²−1*, Corollary 6 (Math. Comp. 80 (2011), 429–435).
The consecutive-neighbor substitution is recorded in OEIS A398140.
-/

namespace OMA.R_oeis_a398140_R1_H2_R1

open OMA.S_oeis_a398140

/-- The published maximum starting point of four consecutive 100-smooth integers. -/
def H1 : Prop := ∀ m : ℕ, 0 < m →
  (∀ p : ℕ, p.Prime → p ∣ m*(m+1)*(m+2)*(m+3) → p < 100) → m ≤ 97524

/-- For a large prime, split its primorial into two relatively prime parts.
Multiplying each part by numbers supported on its own primes can produce
neighbors. Exclude a square discriminant for such a pair in the required range. -/
def H2 : Prop := ∀ p a b u w z : ℕ, p.Prime → 101 ≤ p →
  a*b = primorial p → a.Coprime b → u.primeFactors ⊆ a.primeFactors →
  w.primeFactors ⊆ b.primeFactors → a*u+1 = b*w → 15259828451149028592 ≤ a*u →
  (∀ q : ℕ, q.Prime → q ∣ z → q ≤ p → q = 3) → z^2 ≠ 8*(a*u)+9

/-- A positive integer below 2^k supported on the prime divisors of B divides B^k. -/
lemma dvd_power_of_support (k B : ℕ) {x : ℕ} (hx : 0 < x) (bound : x < 2^k)
    (support : ∀ p : ℕ, p.Prime → p ∣ x → p ∣ B) : x ∣ B^k := by
  induction k generalizing x with
  | zero => simp at bound; omega
  | succ k ih =>
    by_cases one : x = 1
    · simp [one]
    obtain ⟨p, hp, hpx⟩ := Nat.exists_prime_and_dvd one
    obtain ⟨y, hy⟩ := hpx
    have hypos : 0 < y := by by_contra! h; simp [show y = 0 by omega] at hy; omega
    have boundy : y < 2^k := by
      rw [pow_succ] at bound
      have h2 := Nat.mul_le_mul_right y hp.two_le
      omega
    have yd : y ∣ x := hy ▸ dvd_mul_left y p
    have h := ih hypos boundy (fun q hq hqy => support q hq (hqy.trans yd))
    have pd := support p hp (hy ▸ dvd_mul_right p y)
    rw [hy, pow_succ']
    exact Nat.mul_dvd_mul pd h

lemma primorial_dvd_of_cover {n k : ℕ} (h : ∀ q, q.Prime → q ≤ k → q ∣ n) : primorial k ∣ n := by
  rw [primorial_eq_prod_primesLE]
  exact Finset.prod_primes_dvd n (fun _ hq => (Nat.mem_primesLE.mp hq).2.prime)
    (fun _ hq => h _ (Nat.mem_primesLE.mp hq).2 (Nat.mem_primesLE.mp hq).1)

-- A multiple of 31 in a quartet is m+i=31t for some i<4. This reduces
-- the certificate for the 31-primorial to four short progressions.
set_option maxHeartbeats 2000000 in
lemma sieve_31 : (List.range 50).all (fun a => (List.range 64).all (fun b =>
    (List.range 4).all (fun i => let m := 31*(64*a+b)-i
      decide (200 < m → m ≤ 97524 → ¬ 200560490130 ∣ m*(m+1)*(m+2)*(m+3))))) = true := by
  decide +kernel

lemma no_31_primorial {m : ℕ} (lo : 200 < m) (hi : m ≤ 97524) :
    ¬ 200560490130 ∣ m*(m+1)*(m+2)*(m+3) := by
  intro h
  have d : 31 ∣ m*(m+1)*(m+2)*(m+3) := (by decide : 31 ∣ 200560490130).trans h
  have prime : Nat.Prime 31 := by decide
  have witness : ∃ i < 4, 31 ∣ m+i := by
    rcases prime.dvd_mul.mp d with h2 | h3
    · rcases prime.dvd_mul.mp h2 with h1 | h2
      · rcases prime.dvd_mul.mp h1 with h0 | h1
        · exact ⟨0, by decide, by simpa using h0⟩
        · exact ⟨1, by decide, h1⟩
      · exact ⟨2, by decide, h2⟩
    · exact ⟨3, by decide, h3⟩
  obtain ⟨i, hi4, t, ht⟩ := witness
  have row := List.all_eq_true.mp sieve_31 (t/64) (List.mem_range.mpr (by omega))
  have cell := List.all_eq_true.mp row (t%64) (List.mem_range.mpr (by omega))
  have test := List.all_eq_true.mp cell i (List.mem_range.mpr hi4)
  have index : 31*(64*(t/64)+t%64)-i = m := by omega
  simp only [index, decide_eq_true_eq] at test
  exact test lo hi h

-- All four windows starting at 4k,..,4k+3 contain the odd number 4k+3.
-- Discard the whole block when this number is not a divisor of the smooth bound.
set_option maxHeartbeats 2000000 in
lemma sieve_smooth (part : ℕ) (hr : part < 4) :
    (List.range 24).all (fun a => (List.range 256).all (fun b =>
      let k := 6144*part + 256*a + b
      let l := 6469693230 ^ 17
      decide (l % (4*k+3) = 0 → (List.range 4).all (fun i => let m := 4*k+i
        decide (200 < m → m ≤ 97524 →
          (l % m ≠ 0 ∨ l % (m+1) ≠ 0 ∨ l % (m+2) ≠ 0 ∨ l % (m+3) ≠ 0 ∨ m=207 ∨ m=322))) = true))) = true := by
  interval_cases part <;> decide +kernel

lemma finite_range {m : ℕ} (lo : 200 < m) (hi : m ≤ 97524) : ¬ PC (m*(m+1)*(m+2)*(m+3)) := by
  intro pc
  have missing := no_31_primorial lo hi
  let N := m*(m+1)*(m+2)*(m+3)
  have small (p : ℕ) (hp : p.Prime) (hpn : p ∣ N) : p ≤ 30 := by
    by_contra! large
    have all (q : ℕ) (hq : q.Prime) (h : q ≤ 31) : q ∣ N := by
      rcases eq_or_lt_of_le (h.trans large) with hqp | hqp
      · exact hqp ▸ hpn
      · exact pc p q hp hq hqp hpn
    apply missing
    exact (show primorial 31 = 200560490130 by decide +kernel) ▸ primorial_dvd_of_cover all
  have smooth (x : ℕ) (hx : 0 < x) (hsize : x ≤ 97527) (hxn : x ∣ N) :
      6469693230 ^ 17 % x = 0 := by
    apply Nat.mod_eq_zero_of_dvd
    apply dvd_power_of_support 17 _ hx (by omega)
    intro p hp hpx
    rw [← show primorial 30 = 6469693230 by decide +kernel]
    exact hp.dvd_primorial_iff.mpr (small p hp (hpx.trans hxn))
  have h0 := smooth m (by omega) (by omega) (by dsimp [N]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _)
  have h1 := smooth (m+1) (by omega) (by omega) (by dsimp [N]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
  have h2 := smooth (m+2) (by omega) (by omega) (by dsimp [N]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have h3 := smooth (m+3) (by omega) (by omega) (by dsimp [N]; exact dvd_mul_left _ _)
  let k := m / 4
  have row := sieve_smooth (k/6144) (by dsimp [k]; omega)
  have cells := List.all_eq_true.mp row (k%6144/256) (List.mem_range.mpr (by omega))
  have check := List.all_eq_true.mp cells (k%256) (List.mem_range.mpr (by omega))
  have ix : 6144*(k/6144) + 256*(k%6144/256) + k%256 = k := by omega
  simp only [ix, decide_eq_true_eq] at check
  have atOdd : 6469693230 ^ 17 % (4*k+3) = 0 := by
    have cases : 4*k+3=m ∨ 4*k+3=m+1 ∨ 4*k+3=m+2 ∨ 4*k+3=m+3 := by dsimp [k]; omega
    rcases cases with e | e | e | e <;> rw [e] <;> assumption
  have atM := List.all_eq_true.mp (check atOdd) (m%4) (List.mem_range.mpr (by omega))
  have im : 4*k + m%4=m := by dsimp [k]; omega
  simp only [im, decide_eq_true_eq] at atM
  have gaps := atM lo hi
  rcases gaps with h | h | h | h | rfl | rfl
  · exact h h0
  · exact h h1
  · exact h h2
  · exact h h3
  · exact (by decide : ¬ 17 ∣ 207*208*209*210) (pc 23 17 (by decide) (by decide) (by decide) (by decide))
  · exact (by decide : ¬ 11 ∣ 322*323*324*325) (pc 23 11 (by decide) (by decide) (by decide) (by decide))

/-- The four-term product has the prime support of a pair of consecutive integers. -/
lemma neighbors {m : ℕ} (hm : 0 < m) : ∃ v : ℕ, 0 < v ∧
    2*v=m*(m+3) ∧ 4*(v*(v+1))=m*(m+1)*(m+2)*(m+3) ∧ (2*m+3)^2=8*v+9 := by
  have even : 2 ∣ m*(m+3) := by
    by_cases h : 2 ∣ m
    · exact dvd_mul_of_dvd_left h _
    · exact dvd_mul_of_dvd_right (by omega : 2 ∣ m+3) _
  obtain ⟨v, hv⟩ := even
  have pos : 0 < m*(m+3) := by positivity
  refine ⟨v, by omega, hv.symm, ?_, ?_⟩
  · have plus : 2*(v+1) = (m+1)*(m+2) := by nlinarith [hv]
    calc
      4*(v*(v+1)) = (2*v)*(2*(v+1)) := by ring
      _ = m*(m+1)*(m+2)*(m+3) := by rw [← hv, plus]; ring
  · nlinarith [hv]

lemma paired_prime {v p : ℕ} (hp : p.Prime) : p ∣ 4*(v*(v+1)) ↔ p ∣ v*(v+1) := by
  refine ⟨fun h => ?_, fun h => dvd_mul_of_dvd_right h _⟩
  rcases hp.dvd_mul.mp h with h | h
  · have h2 : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2^2 from h)
    have eq := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2
    subst p
    by_cases e : 2 ∣ v
    · exact dvd_mul_of_dvd_left e _
    · exact dvd_mul_of_dvd_right (by omega : 2 ∣ v+1) _
  · exact h

/-- A square root of 8v+9 can share only the prime 3 with v(v+1). -/
lemma root_prime {q v z : ℕ} (hq : q.Prime) (hz : q ∣ z) (hv : q ∣ v*(v+1))
    (square : z^2=8*v+9) : q=3 := by
  have z2 : q ∣ z^2 := dvd_pow hz (by decide)
  rcases hq.dvd_mul.mp hv with h | h
  · have h9 := (Nat.dvd_add_right (dvd_mul_of_dvd_right h 8)).mp (square ▸ z2)
    exact (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow (show q ∣ 3^2 from h9))
  · have eq : 8*(v+1)+1 = z^2 := by omega
    have h1 := (Nat.dvd_add_right (dvd_mul_of_dvd_right h 8)).mp (eq ▸ z2)
    exact False.elim (hq.not_dvd_one h1)

/-- The 101-primorial already forces this lower bound for the smaller neighbor. -/
lemma neighbor_floor {v : ℕ} (hv : 0 < v) (h : primorial 101 ∣ v*(v+1)) :
    15259828451149028592 ≤ v := by
  have bound := Nat.le_of_dvd (show 0 < v*(v+1) by positivity) h
  rw [show primorial 101 = 232862364358497360900063316880507363070 by decide +kernel] at bound
  by_contra! small
  have le : v ≤ 15259828451149028591 := by omega
  have hmax := Nat.mul_le_mul le (Nat.add_le_add_right le 1)
  omega

/-- In terms of the starting index the same bound excludes over five billion indices. -/
lemma index_floor {v m : ℕ} (h : 2*v=m*(m+3)) (hv : 15259828451149028592 ≤ v) :
    5524459873 ≤ m := by
  by_contra! low
  have le : m ≤ 5524459872 := by omega
  have hmax := Nat.mul_le_mul le (Nat.add_le_add_right le 3)
  omega

/-- Above 200 a prime-complete quartet must have a prime factor at least 101,
assuming the four-term smooth bound. -/
lemma large_factor (hundred : H1) {m : ℕ} (hm : 200 < m)
    (pc : PC (m*(m+1)*(m+2)*(m+3))) :
    ∃ t : ℕ, t.Prime ∧ t ∣ m*(m+1)*(m+2)*(m+3) ∧ 101 ≤ t := by
  by_cases small : ∀ p : ℕ, p.Prime → p ∣ m*(m+1)*(m+2)*(m+3) → p < 100
  · exact False.elim (finite_range hm (hundred m (by omega) small) pc)
  push Not at small
  obtain ⟨t, ht, htN, size⟩ := small
  have ne : t ≠ 100 := by rintro rfl; exact (by decide : ¬ Nat.Prime 100) ht
  exact ⟨t, ht, htN, by omega⟩

/-- Under the published smooth bound, a counterexample above 200 starts at
5,524,459,873 or later. -/
lemma counterexample_floor (hundred : H1) {m : ℕ} (hm : 200 < m)
    (pc : PC (m*(m+1)*(m+2)*(m+3))) : 5524459873 ≤ m := by
  obtain ⟨t, ht, htN, size⟩ := large_factor hundred hm pc
  obtain ⟨v, hv, eqv, prod, _⟩ := neighbors (m := m) (by omega)
  apply index_floor eqv (neighbor_floor hv ?_)
  apply primorial_dvd_of_cover
  intro q hq hle
  apply (paired_prime hq).mp
  rw [prod]
  rcases eq_or_lt_of_le (hle.trans size) with rfl | lt
  · exact htN
  · exact pc t q ht hq lt htN

theorem main : H1 → H2 → OMA.R_oeis_a398140_R1.H2 := by
  classical
  intro hundred large m hm pos pc
  let N := m*(m+1)*(m+2)*(m+3)
  obtain ⟨t, ht, htN, t101⟩ := large_factor hundred hm pc
  obtain ⟨v, hv, _, prod, disc⟩ := neighbors pos
  have hpN (p : ℕ) (hp : p.Prime) : p ∣ N ↔ p ∣ v*(v+1) := by
    dsimp [N]; rw [← prod]; exact paired_prime hp
  have nonzero : v*(v+1) ≠ 0 := by positivity
  let F := (v*(v+1)).primeFactors
  have htF : t ∈ F := Nat.mem_primeFactors.mpr ⟨ht, (hpN t ht).mp htN, nonzero⟩
  let p := F.max' ⟨t, htF⟩
  have hpF : p ∈ F := F.max'_mem _
  obtain ⟨hp, hpd, _⟩ := Nat.mem_primeFactors.mp hpF
  have high : 101 ≤ p := t101.trans (F.le_max' t htF)
  have cover (q : ℕ) (hq : q.Prime) (le : q ≤ p) : q ∣ v*(v+1) := by
    rcases eq_or_lt_of_le le with rfl | lt
    · exact hpd
    · exact (hpN q hq).mp (pc p q hp hq lt ((hpN p hp).mpr hpd))
  have supports : F = p.primesLE := by
    ext q
    refine ⟨fun h => Nat.mem_primesLE.mpr ⟨F.le_max' q h, Nat.prime_of_mem_primeFactors h⟩, ?_⟩
    intro h
    obtain ⟨le, hq⟩ := Nat.mem_primesLE.mp h
    exact Nat.mem_primeFactors.mpr ⟨hq, cover q hq le, nonzero⟩
  have cop : v.Coprime (v+1) := by simp
  let a := ∏ q ∈ v.primeFactors, q
  let b := ∏ q ∈ (v+1).primeFactors, q
  have split : a*b=primorial p := by
    rw [primorial_eq_prod_primesLE, ← supports]
    change _ = ∏ q ∈ (v*(v+1)).primeFactors, q
    rw [cop.primeFactors_mul, Finset.prod_union cop.disjoint_primeFactors]
  obtain ⟨u, hu⟩ := Nat.prod_primeFactors_dvd v
  obtain ⟨w, hw⟩ := Nat.prod_primeFactors_dvd (v+1)
  change v = a*u at hu
  change v+1 = b*w at hw
  have hcop : a.Coprime b := Nat.Coprime.coprime_dvd_right ⟨w, hw⟩ (Nat.Coprime.coprime_dvd_left ⟨u,hu⟩ cop)
  have us : u.primeFactors ⊆ a.primeFactors := by
    rw [show a.primeFactors = v.primeFactors from Nat.primeFactors_prod_primeFactors _]
    exact Nat.primeFactors_mono (hu ▸ dvd_mul_left u a) hv.ne'
  have ws : w.primeFactors ⊆ b.primeFactors := by
    rw [show b.primeFactors = (v+1).primeFactors from Nat.primeFactors_prod_primeFactors _]
    exact Nat.primeFactors_mono (hw ▸ dvd_mul_left w b) (by omega)
  have floor := neighbor_floor hv (primorial_dvd_of_cover fun q hq h => cover q hq (h.trans high))
  have impossible := large p a b u w (2*m+3) hp high split hcop us ws (hu ▸ hw) (hu ▸ floor)
    (fun q hq hqz hqp => root_prime hq hqz (cover q hq hqp) disc)
  exact False.elim (impossible (hu ▸ disc))

end OMA.R_oeis_a398140_R1_H2_R1
