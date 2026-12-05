import OMAReductions.R_oeis_a353008_R1

/-!
For a cutoff B, discard all cofactors with a prime factor at most B. In the
odd-index family the prescribed part of k²+1 is 5^(n−1); in the even-index
family it is 2·5^(n/2−1). In both families the remaining set is nonempty
for every cutoff: the proof lifts a square root of −1 while keeping k divisible
by the trial primes other than 2 and 5, and arranges the exact 2- and 5-parts.
The two remaining quantitative hypotheses bound the least surviving cofactor
below (B+1)² at some cutoff, which forces that cofactor to be prime.

Source: https://oeis.org/A353008
-/

namespace OMA.R_oeis_a353008_R1_H2_R1

/-- In the odd-index family, the least surviving cofactor meets the prime threshold. -/
def H1 : Prop := ∀ n : ℕ, 32 < n → Odd n → ∃ B : ℕ, 5 ≤ B ∧
    sInf {q : ℕ | 1 < q ∧ (∃ k : ℕ, 0 < k ∧ k^2+1 = 5^(n-1)*q) ∧
      ∀ p : ℕ, p.Prime → p ≤ B → ¬p ∣ q} < (B+1)^2

/-- For even indices, remove the extra factor 2 before bounding the least cofactor. -/
def H2 : Prop := ∀ n : ℕ, 32 < n → Even n → ∃ B : ℕ, 5 ≤ B ∧
    sInf {q : ℕ | 1 < q ∧ (∃ k : ℕ, 0 < k ∧ k^2+1 = (2*5^(n/2-1))*q) ∧
      ∀ p : ℕ, p.Prime → p ≤ B → ¬p ∣ q} < (B+1)^2

theorem sifted_prime {q B : ℕ} (hq : 1 < q) (hbound : q < (B+1)^2)
    (hs : ∀ p : ℕ, p.Prime → p ≤ B → ¬p ∣ q) : q.Prime := by
  by_contra h
  have sq := Nat.minFac_sq_le_self (by omega : 0 < q) h
  have small : q.minFac ≤ B := by
    by_contra! large
    have := Nat.pow_le_pow_left (show B+1 ≤ q.minFac by omega) 2
    omega
  exact hs q.minFac (Nat.minFac_prime (by omega)) small (Nat.minFac_dvd q)

theorem divisor_count {e p k : ℕ} (hp : p.Prime) (h5 : p ≠ 5)
    (hk : k^2+1 = 5^e*p) : (k^2+1).divisors.card = 2*(e+1) := by
  have cop : p.Coprime 5 := hp.coprime_iff_not_dvd.mpr
    (fun h => h5 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).mp h))
  rw [hk, (cop.symm.pow_left e).card_divisors_mul, Nat.divisors_prime_pow Nat.prime_five,
    hp.divisors]
  simp [Ne.symm hp.ne_one, Nat.mul_comm]

theorem divisor_count_even {e p k : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h5 : p ≠ 5)
    (hk : k^2+1 = (2*5^e)*p) : (k^2+1).divisors.card = 4*(e+1) := by
  have cop (r : ℕ) (hr : r.Prime) (diff : p ≠ r) : r.Coprime p :=
    (hp.coprime_iff_not_dvd.mpr
      (fun h => diff ((Nat.prime_dvd_prime_iff_eq hp hr).mp h))).symm
  have cp := (cop 2 Nat.prime_two h2).mul_left ((cop 5 Nat.prime_five h5).pow_left e)
  have c5 := (show Nat.Coprime 2 5 by decide).pow_right e
  rw [hk, cp.card_divisors_mul, c5.card_divisors_mul, Nat.divisors_prime_pow Nat.prime_five,
    hp.divisors]
  have two : (Nat.divisors 2).card = 2 := by decide
  simp [two, Ne.symm hp.ne_one]
  omega

/-- A multiple of every trial prime other than 2 and 5, itself prime to 10. -/
theorem trial_multiple (B : ℕ) : ∃ L : ℕ, 11 ≤ L ∧ ¬2 ∣ L ∧ ¬5 ∣ L ∧
    ∀ p : ℕ, p.Prime → p ≤ B → p ≠ 2 → p ≠ 5 → p ∣ L := by
  induction B with
  | zero =>
    refine ⟨11, by decide, by decide, by decide, ?_⟩
    intro p hp h
    have hpos := hp.pos
    omega
  | succ B ih =>
    obtain ⟨L, hL, h2, h5, hall⟩ := ih
    by_cases h : (B+1).Prime ∧ B+1 ≠ 2 ∧ B+1 ≠ 5
    · obtain ⟨hp, hp2, hp5⟩ := h
      have hnd (p : ℕ) (hprime : p.Prime) (hne : B+1 ≠ p) : ¬p ∣ B+1 :=
        fun hd => hne ((Nat.prime_dvd_prime_iff_eq hprime hp).mp hd).symm
      refine ⟨L*(B+1), by nlinarith [hp.one_lt], ?_, ?_, ?_⟩
      · exact fun hd => (Nat.prime_two.dvd_mul.mp hd).elim h2 (hnd 2 Nat.prime_two hp2)
      · exact fun hd => (Nat.prime_five.dvd_mul.mp hd).elim h5 (hnd 5 Nat.prime_five hp5)
      · intro p hprime hle hn2 hn5
        by_cases he : p = B+1
        · rw [he]; exact dvd_mul_left _ _
        · exact dvd_mul_of_dvd_left (hall p hprime (by omega) hn2 hn5) _
    · refine ⟨L, hL, h2, h5, ?_⟩
      intro p hp hle hn2 hn5
      have hn : p ≠ B+1 := by rintro rfl; exact h ⟨hp, hn2, hn5⟩
      exact hall p hp (by omega) hn2 hn5

/-- Lift a root while preserving divisibility by the trial primes and its parity. -/
theorem lift_root (e L c : ℕ) (he : 0 < e) (hL : 11 ≤ L)
    (h2 : ¬2 ∣ L) (h5 : ¬5 ∣ L) (hc : c = 2 ∨ c = 3) :
    ∃ a : ℕ, 5^e ≤ a ∧ L ∣ a ∧ a%2 = c%2 ∧ 5^e ∣ a^2+1 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show e ≠ 0 by omega)
  induction j with
  | zero =>
    have hmod : L % 5 = 1 ∨ L % 5 = 2 ∨ L % 5 = 3 ∨ L % 5 = 4 := by omega
    have hfour : L^4 % 5 = 1 := by
      rw [Nat.pow_mod]; rcases hmod with h|h|h|h <;> norm_num [h]
    have hodd : L^4 % 2 = 1 := by rw [Nat.pow_mod]; norm_num [show L%2=1 by omega]
    refine ⟨c*L^4, ?_, dvd_mul_of_dvd_right (dvd_pow_self L (by decide : 4 ≠ 0)) c, ?_, ?_⟩
    · have hpow : L ≤ L^4 := Nat.le_self_pow (by decide : 4 ≠ 0) L
      rcases hc with rfl|rfl <;> simp only [pow_one] <;> omega
    · rw [Nat.mul_mod, hodd, mul_one, Nat.mod_mod]
    · simp only [pow_one, Nat.dvd_iff_mod_eq_zero]
      rw [Nat.add_mod, Nat.pow_mod, Nat.mul_mod, hfour]
      rcases hc with rfl|rfl <;> decide
  | succ j ih =>
    obtain ⟨a, hlarge, hd, hpar, hr⟩ := ih (by omega)
    let M := 5^(j+1)
    let r := a^2+1
    have hMr : M ∣ r := hr
    have h5M : 5 ∣ M := dvd_pow_self 5 (by omega : j+1 ≠ 0)
    have h5r : 5 ∣ r := dvd_trans h5M hMr
    let u := 1+16*a^2+64*a^2*r
    have hu : 5 ∣ u := by
      have hd' : 5 ∣ r*(16+64*a^2) := dvd_mul_of_dvd_left h5r _
      have hid : u+15 = r*(16+64*a^2) := by dsimp [u,r]; ring
      rw [← hid] at hd'
      omega
    let b := a*(1+8*r)
    have hcalc : b^2+1 = r*u := by dsimp [b,r,u]; ring
    refine ⟨b, ?_, dvd_mul_of_dvd_left hd _, ?_, ?_⟩
    · change M*5 ≤ b
      have h : M ≤ a := hlarge
      dsimp [b,r]
      nlinarith [Nat.zero_le (a*a^2)]
    · have hid : b = a + 2*(4*a*r) := by dsimp [b]; ring
      rw [hid]; omega
    · change 5^(j+1+1) ∣ b^2+1
      rw [pow_succ, hcalc]
      exact Nat.mul_dvd_mul hMr hu

/-- Make the 5-adic exponent exact without changing the parity or the trial divisors. -/
theorem exact_root {M a L : ℕ} (hM : 5 ∣ M) (hlarge : M ≤ a) (hL : L ∣ a)
    (hnL : ¬5 ∣ L) (hr : M ∣ a^2+1) :
    ∃ k z : ℕ, M ≤ k ∧ L ∣ k ∧ k%2 = a%2 ∧ k^2+1 = M*z ∧ ¬5 ∣ z := by
  obtain ⟨z, hz⟩ := hr
  by_cases h5 : 5 ∣ z
  · have hna : ¬5 ∣ a := by
      intro ha
      have h := dvd_trans hM (show M ∣ a^2+1 from ⟨z,hz⟩)
      have hs : 5 ∣ a^2 := dvd_pow ha (by decide : 2 ≠ 0)
      omega
    let k := a+2*M*L
    let z' := z+4*a*L+4*M*L^2
    refine ⟨k, z', by dsimp [k]; omega, dvd_add hL (dvd_mul_left L (2*M)), ?_, ?_, ?_⟩
    · have h : k = a+2*(M*L) := by dsimp [k]; ring
      rw [h]; omega
    · calc k^2+1 = (a^2+1)+M*(4*a*L+4*M*L^2) := by dsimp [k]; ring
           _ = M*z' := by rw [hz]; dsimp [z']; ring
    · have ht : 5 ∣ 4*M*L^2 := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hM 4) _
      have hu : ¬5 ∣ 4*a*L := fun h =>
        (Nat.prime_five.dvd_mul.mp h).elim
          (fun h' => (Nat.prime_five.dvd_mul.mp h').elim (by decide) hna) hnL
      dsimp [z']; omega
  · exact ⟨a,z,hlarge,hL,rfl,hz,h5⟩

/-- Every prescribed prime cutoff leaves a nontrivial cofactor in both parity families. -/
theorem nonempty_sieve (e B d : ℕ) (he : 0 < e) (hd : d=1 ∨ d=2) :
    ({q : ℕ | 1 < q ∧ (∃ k : ℕ, 0 < k ∧ k^2+1 = (d*5^e)*q) ∧
      ∀ p : ℕ, p.Prime → p ≤ B → ¬p ∣ q} : Set ℕ).Nonempty := by
  obtain ⟨L,hL,h2,h5,hpr⟩ := trial_multiple B
  let c := d+1
  have hc : c=2 ∨ c=3 := by dsimp [c]; omega
  obtain ⟨a,ha,haL,ha2,hroot⟩ := lift_root e L c he hL h2 h5 hc
  let M := 5^e
  have hM : 5 ∣ M := dvd_pow_self 5 (by omega : e ≠ 0)
  have hM5 : 5 ≤ M := Nat.le_of_dvd (by dsimp [M]; positivity) hM
  obtain ⟨k,z,hk,hkL,hpar,hz,hz5⟩ := exact_root hM ha haL h5 hroot
  have hkpos : 0 < k := by omega
  have hzlarge : 4 < z := by
    by_contra! h
    have h' := Nat.mul_le_mul_left M h
    nlinarith [Nat.mul_le_mul_left k (show 5 ≤ k by omega)]
  have htrial (p : ℕ) (hp : p.Prime) (hpB : p ≤ B) (hp2 : p ≠ 2) (hp5 : p ≠ 5) : ¬p ∣ z := by
    intro hpz
    have hpk : p ∣ k := dvd_trans (hpr p hp hpB hp2 hp5) hkL
    have hpk2 : p ∣ k^2 := dvd_pow hpk (by decide : 2 ≠ 0)
    have hpt : p ∣ k^2+1 := by rw [hz]; exact dvd_mul_of_dvd_right hpz _
    have h1 : p ∣ 1 := (Nat.dvd_add_right hpk2).mp hpt
    exact hp.not_dvd_one h1
  rcases hd with rfl|rfl
  · have hk2 : k%2 = 0 := by simpa [c] using hpar.trans ha2
    have hn2 : ¬2 ∣ z := by
      intro bad
      have h : 2 ∣ k^2+1 := by rw [hz]; exact dvd_mul_of_dvd_right bad _
      rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod, hk2] at h
      norm_num at h
    refine ⟨z, by omega, ⟨k, hkpos, by simpa [M] using hz⟩, ?_⟩
    intro p hp hpB
    by_cases h : p=2
    · simpa only [h] using hn2
    by_cases t : p=5
    · simpa only [t] using hz5
    exact htrial p hp hpB h t
  · have hk2 : k%2 = 1 := by simpa [c] using hpar.trans ha2
    have hk4 : (k^2+1)%4 = 2 := by
      have h : k%4=1 ∨ k%4=3 := by omega
      rw [Nat.add_mod, Nat.pow_mod]
      rcases h with h|h <;> norm_num [h]
    have hz2 : 2 ∣ z := by
      have ht : 2 ∣ k^2+1 := by omega
      rw [hz] at ht
      exact (Nat.prime_two.dvd_mul.mp ht).resolve_left (fun h =>
        (by decide : ¬2 ∣ 5) (Nat.prime_two.dvd_of_dvd_pow h))
    obtain ⟨q,hq⟩ := hz2
    have hqz : q ∣ z := by rw [hq]; exact dvd_mul_left q 2
    have hq2 : ¬2 ∣ q := by
      rintro ⟨w,hw⟩
      have ht : 4 ∣ k^2+1 := ⟨M*w, by rw [hz,hq,hw]; ring⟩
      omega
    refine ⟨q, by omega, ⟨k, hkpos, by rw [hz,hq]; dsimp [M]; ring⟩, ?_⟩
    intro p hp hpB hpq
    by_cases h : p=2
    · exact hq2 (by simpa only [h] using hpq)
    by_cases t : p=5
    · exact hz5 (by simpa only [t] using dvd_trans hpq hqz)
    exact htrial p hp hpB h t (dvd_trans hpq hqz)

theorem prime_at_cutoff {e B d : ℕ} (he : 0 < e) (hB : 5 ≤ B) (hd : d=1 ∨ d=2)
    (hbound : sInf {q : ℕ | 1 < q ∧ (∃ k : ℕ, 0 < k ∧ k^2+1 = (d*5^e)*q) ∧
      ∀ p : ℕ, p.Prime → p ≤ B → ¬p ∣ q} < (B+1)^2) :
    ∃ k q : ℕ, 0 < k ∧ k^2+1 = (d*5^e)*q ∧ q.Prime ∧ q ≠ 2 ∧ q ≠ 5 := by
  have h := csInf_mem (nonempty_sieve e B d he hd)
  obtain ⟨hl, ⟨k,hk,hkq⟩, hs⟩ := h
  refine ⟨k, _, hk, hkq, sifted_prime hl hbound hs, ?_, ?_⟩
  · intro hq
    exact hs 2 Nat.prime_two (by omega) (by rw [hq])
  · intro hq
    exact hs 5 Nat.prime_five hB (by rw [hq])

theorem main : H1 → H2 → OMA.R_oeis_a353008_R1.H2 := by
  intro h1 h2 n hn
  rcases Nat.even_or_odd n with h|h
  · obtain ⟨B,hB,hbound⟩ := h2 n hn h
    obtain ⟨k,q,hk,hkq,hp,hq2,hq5⟩ :=
      prime_at_cutoff (e:=n/2-1) (d:=2) (by omega) hB (Or.inr rfl) hbound
    refine ⟨k,hk,?_⟩
    rw [divisor_count_even hp hq2 hq5 hkq]
    obtain ⟨m,hm⟩ := h
    omega
  · obtain ⟨B,hB,hbound⟩ := h1 n hn h
    obtain ⟨k,q,hk,hkq,hp,_,hq5⟩ :=
      prime_at_cutoff (e:=n-1) (d:=1) (by omega) hB (Or.inl rfl)
        (by simpa only [one_mul] using hbound)
    refine ⟨k,hk,?_⟩
    rw [divisor_count hp hq5 (by simpa only [one_mul] using hkq)]
    omega

end OMA.R_oeis_a353008_R1_H2_R1
