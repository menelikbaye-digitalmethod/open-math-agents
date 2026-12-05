import OMAReductions.R_mo_504693_R1_H2_R1
import Mathlib.Data.Nat.Prime.Factorial

/-!
# A run of ten consecutive even noncototients
OEIS A072296 records 3340304 as the first start for length ten.
We certify the ten terms of that known run. See https://oeis.org/A072296.

To test a scaled value, enumerate the initial prime factors of the odd part
of the input in nondecreasing order. Once a cofactor is chosen, its last
prime is determined by an affine equation. The kernel checks the resulting
finite computations in disjoint intervals for the first prime.
-/

namespace NoncototientTen

open OMA.R_mo_504693_R1_H2_R1 (scaled)

/-- An odd prime already dividing the odd part factors out of the cototient. -/
theorem repeatedPrime {p t : ℕ} (hp : p.Prime) (h : p ∣ t) :
    2*(p*t) - (p*t).totient = p*(2*t - t.totient) := by
  rw [Nat.totient_mul_of_prime_of_dvd hp h, Nat.mul_sub]
  ring_nf

/-- At a new prime the cototient of the odd part is affine in that prime. -/
theorem newPrime {p t : ℕ} (hp : p.Prime) (h : ¬ p ∣ t) :
    2*(p*t) - (p*t).totient = p*(2*t - t.totient) + t.totient := by
  rw [Nat.totient_mul_of_prime_of_not_dvd hp h, Nat.mul_sub]
  have ht := Nat.totient_le t
  have hp1 : (p-1)*t.totient + t.totient = p*t.totient := by
    have h1 := Nat.sub_add_cancel (show 1 ≤ p from hp.pos)
    calc
      _ = (p-1+1)*t.totient := by ring
      _ = _ := by rw [h1]
  have hle : p*t.totient ≤ p*(2*t) :=
    Nat.mul_le_mul_left _ (by omega)
  have hh : 2*(p*t) = p*(2*t) := by ring
  omega

/-- Product of the primes through 43. -/
private def primeProduct43 : ℕ := 13082761331670030
/-- Product of the primes through 1830. Both constants divide their respective factorials. -/
private def primeProduct1830 : ℕ := 173612121527175555197830306798995424395521530380877189404550552429604844687481954250304104661928539519189705738866587704027652657185605653170936452579102967330629788660930234838257508614937580567913094199021428512969805678100129780925509065587326112758510691352495532935519415990807361982791706454786989877238602773082848967113928789200338006913060986158676581323809546555275179293241461748770791103374826907364983515787737440232734862266795069422510498837313000754800452878321105859893410488362299826113684192165147365501664414053790277899210507109746074508197164917485643939051846469018998011111527135686102800936446648528811117657185275426689637293083703909071873140000989473512881564588726995577721020409350576354050240516429250905560107751072022081896200405981046690

/-- Each prime passes this test. The largest candidate in the run is below the square of 1830. -/
private def possiblePrime (p : ℕ) : Bool :=
  if p ≤ 43 then decide p.Prime
  else if p ≤ 1830 then p.gcd primeProduct43 == 1 else p.gcd primeProduct1830 == 1

private def possibleCore (d t phi : ℕ) : Bool :=
  (d % (t.gcd phi) == 0) &&
    (!(t%2 == 1 && phi%4 == 0) || (d%4 == 2)) &&
    (!(1 < t) || d%2 == 0)

private def lastPrime (d t phi lo p : ℕ) : Bool :=
  (p*(2*t-phi) + (if p ∣ t then 0 else phi) == d) && decide (lo ≤ p) && possiblePrime p

def checkCore (d : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | f+1, t, phi, lo =>
    possibleCore d t phi && (
      (d == 2*t-phi) || lastPrime d t phi lo (d/(2*t-phi)) ||
        lastPrime d t phi lo ((d-phi)/(2*t-phi)) ||
      (List.range' lo ((d/t).sqrt+1-lo)).any fun p =>
        possiblePrime p && checkCore d f (t*p) ((if p ∣ t then p else p-1)*phi) p)

private theorem coprime_wheel {p w B : ℕ} (hp : p.Prime) (h : B < p)
    (hw : w ∣ B.factorial) : p.gcd w = 1 :=
  hp.coprime_iff_not_dvd.mpr fun hd => (not_le.mpr h) (hp.dvd_factorial.mp (hd.trans hw))

set_option maxRecDepth 12000 in
private theorem small_wheel : primeProduct43 ∣ Nat.factorial 43 := by decide +kernel
set_option maxRecDepth 12000 in
private theorem large_wheel : primeProduct1830 ∣ Nat.factorial 1830 := by decide +kernel

private theorem possible_of_prime {p : ℕ} (hp : p.Prime) : possiblePrime p = true := by
  by_cases hs : p ≤ 43
  · simp [possiblePrime, hs, hp]
  by_cases hm : p ≤ 1830
  · simp [possiblePrime, hs, hm, coprime_wheel hp (by omega : 43 < p) small_wheel]
  · simp [possiblePrime, hs, hm, coprime_wheel hp (by omega : 1830 < p) large_wheel]

private theorem lastPrime_accepts_prime {d t phi lo p : ℕ} (hp : p.Prime) (hlo : lo ≤ p)
    (h : p*(2*t-phi) + (if p ∣ t then 0 else phi) = d) :
    lastPrime d t phi lo p = true := by
  simp [lastPrime, hlo, h, possible_of_prime hp]

private theorem possibleCore_of_value {d t r lo : ℕ} (hr : 0 < r) (hl : 3 ≤ lo)
    (htodd : Odd t) (hpmin : ∀ p : ℕ, p.Prime → p ∣ r → lo ≤ p)
    (hd : 2*(t*r) - (t*r).totient = d) : possibleCore d t t.totient = true := by
  have hrOdd : Odd r := by
    rcases Nat.even_or_odd r with he | ho
    · have := hpmin 2 Nat.prime_two he.two_dvd
      omega
    · exact ho
  have hφ := Nat.totient_dvd_of_dvd (show t ∣ t*r from dvd_mul_right _ _)
  have hg : t.gcd t.totient ∣ d := by
    rw [←hd]
    exact Nat.dvd_sub ((Nat.gcd_dvd_left t _).trans ((dvd_mul_right t r).trans
      (dvd_mul_left _ _))) ((Nat.gcd_dvd_right t _).trans hφ)
  have hmod := Nat.mod_eq_zero_of_dvd hg
  have hto := htodd.mul hrOdd
  have htle := Nat.totient_le (t*r)
  have ht2 : t%2=1 := by obtain ⟨j,hj⟩ := htodd; omega
  have hft : t.totient%4=0 → d%4=2 := by
    intro hh
    obtain ⟨w,hw⟩ := (Nat.dvd_of_mod_eq_zero hh).trans hφ
    obtain ⟨v,hv⟩ := hto
    omega
  have heven : 1 < t → d%2=0 := by
    intro ht
    have htr := Nat.le_mul_of_pos_right t hr
    obtain ⟨w,hw⟩ := Nat.totient_even (n:=t*r) (by omega)
    omega
  by_cases h4 : t.totient % 4 = 0 <;> by_cases h1 : 1 < t <;>
    simp_all [possibleCore]

theorem checkCore_complete (d f t r lo : ℕ) (ht : 0 < t) (hr : 0 < r) (hl : 3 ≤ lo) (htodd : Odd t)
    (hpmin : ∀ p : ℕ, p.Prime → p ∣ r → lo ≤ p)
    (hf : r < 3^f) (hd : 2*(t*r) - (t*r).totient = d) :
    checkCore d f t t.totient lo = true := by
  induction f generalizing t r lo with
  | zero => simp at hf; omega
  | succ f ih =>
    rw [checkCore, Bool.and_eq_true]
    refine ⟨possibleCore_of_value hr hl htodd hpmin hd, ?_⟩
    simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true, Bool.and_eq_true]
    by_cases hr1 : r = 1
    · subst r
      exact Or.inl (Or.inl (Or.inl (by simpa using hd.symm)))
    by_cases hp : r.Prime
    · have hlow := hpmin r hp dvd_rfl
      have htphi := Nat.totient_le t
      have hA : 0 < 2*t - t.totient := by omega
      rw [Nat.mul_comm t r] at hd
      by_cases hdiv : r ∣ t
      · rw [repeatedPrime hp hdiv] at hd
        have heq : d / (2*t-t.totient) = r := by
          rw [←hd, Nat.mul_div_cancel _ hA]
        apply Or.inl (Or.inl (Or.inr ?_))
        rw [heq]
        apply lastPrime_accepts_prime hp hlow
        simpa [hdiv] using hd
      · rw [newPrime hp hdiv] at hd
        have heq : (d-t.totient) / (2*t-t.totient) = r := by
          rw [←hd, Nat.add_sub_cancel, Nat.mul_div_cancel _ hA]
        apply Or.inl (Or.inr ?_)
        rw [heq]
        apply lastPrime_accepts_prime hp hlow
        simpa [hdiv] using hd
    · let p := r.minFac
      have hpp : p.Prime := Nat.minFac_prime hr1
      have hdiv : p ∣ r := Nat.minFac_dvd r
      have hplo := hpmin p hpp hdiv
      have hsq : p ^ 2 ≤ r := Nat.minFac_sq_le_self hr hp
      have htφ := Nat.totient_le (t*r)
      have htr : r ≤ d/t := (Nat.le_div_iff_mul_le ht).2 (by
        rw [mul_comm]; omega)
      have hroot : p ≤ (d/t).sqrt := Nat.le_sqrt.mpr (by simpa [pow_two] using hsq.trans htr)
      apply Or.inr
      refine ⟨p, ?_, possible_of_prime hpp, ?_⟩
      · apply List.mem_range'_1.mpr
        omega
      obtain ⟨s, hrs⟩ := hdiv
      have hsp : 0 < s := by
        by_contra! hz
        have hs0 : s = 0 := by omega
        simp [hs0] at hrs
        omega
      have hsmall : s < 3^f := by
        rw [hrs, pow_succ] at hf
        by_contra! hh
        have := Nat.mul_le_mul (show 3 ≤ p by omega) hh
        nlinarith
      have hsprime (q : ℕ) (hq : q.Prime) (hqs : q ∣ s) : p ≤ q :=
        Nat.minFac_le_of_dvd hq.two_le (hqs.trans (hrs ▸ dvd_mul_left _ _))
      have hphi : (t*p).totient = (if p ∣ t then p else p-1) * t.totient := by
        rw [Nat.mul_comm t p]
        split <;> next h =>
          first | exact Nat.totient_mul_of_prime_of_dvd hpp h
                | exact Nat.totient_mul_of_prime_of_not_dvd hpp h
      rw [←hphi]
      apply ih (t*p) s p (Nat.mul_pos ht hpp.pos) hsp (by omega) (htodd.mul (hpp.odd_of_ne_two (by omega))) hsprime hsmall
      simpa [hrs, Nat.mul_assoc] using hd

def checkScales (depth : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f+1, m => checkCore m depth 1 1 3 || ((m%2 == 0) && checkScales depth f (m/2))

theorem checkScales_complete (depth f a u m : ℕ) (hu : Odd u) (hu0 : 0 < u)
    (hw : m < 3^depth) (hb : m < 2^f) (hd : m = 2^a*(2*u-u.totient)) :
    checkScales depth f m = true := by
  have ht := Nat.totient_le u
  have hc : 0 < 2*u-u.totient := by omega
  induction f generalizing m a with
  | zero =>
    have hpos : 0 < m := hd ▸ Nat.mul_pos (by positivity) hc
    simp only [pow_zero] at hb
    omega
  | succ f ih =>
    rw [checkScales, Bool.or_eq_true]
    cases a with
    | zero =>
      simp only [pow_zero, one_mul] at hd
      apply Or.inl
      have hpmin (p : ℕ) (hpp : p.Prime) (hdiv : p ∣ u) : 3 ≤ p := by
        have h2 := hpp.two_le
        by_contra! h
        obtain rfl : p = 2 := by omega
        exact hu.not_two_dvd_nat hdiv
      have h := checkCore_complete m depth 1 u 3 (by decide) hu0 (by decide) (by decide) hpmin
        (by omega) (by simpa using hd.symm)
      simpa using h
    | succ a =>
      apply Or.inr
      rw [Bool.and_eq_true, beq_iff_eq]
      have hdouble : m = 2*(2^a*(2*u-u.totient)) := by rw [hd, pow_succ]; ring
      constructor
      · omega
      · apply ih a (m/2) (by omega) (by rw [pow_succ] at hb; omega)
        rw [hdouble, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

/-- A rejected even value has no preimage under n ↦ n - φ(n). -/
theorem noncototient_of_rejection (depth f m : ℕ) (hm : 2 < m) (he : Even m)
    (hw : m < 3^depth) (hb : m < 2^f) (hr : checkScales depth f m = false) :
    ∀ n : ℕ, n-n.totient ≠ m := by
  intro n h
  have hφ := Nat.totient_le n
  have hn : 2 < n := by omega
  have hen : Even n := by
    obtain ⟨s, hs⟩ := he
    obtain ⟨j, hj⟩ := Nat.totient_even hn
    exact ⟨s+j, by omega⟩
  obtain ⟨k,u,hu,hu'⟩ := Nat.exists_eq_two_pow_mul_odd (n:=n) (by omega)
  cases k with
  | zero =>
    simp only [pow_zero, one_mul] at hu'
    exact hu.not_two_dvd_nat (hu' ▸ hen.two_dvd)
  | succ a =>
    have hu0 : 0 < u := by
      by_contra! hz
      obtain rfl : u = 0 := by omega
      simp at hu
    have hsc := checkScales_complete depth f a u m hu hu0 hw hb
      (by simpa only [hu', scaled _ _ hu] using h.symm)
    simp [hr] at hsc

private def firstPrimeRange (d s count : ℕ) : Bool :=
  (List.range' s count).any fun p =>
    possiblePrime p && checkCore d 15 (1*p) ((if p ∣ 1 then p else p-1)*1) p

private theorem joinRanges {d s a b : ℕ} (ha : firstPrimeRange d s a = false)
    (hb : firstPrimeRange d (s+a) b = false) : firstPrimeRange d s (a+b) = false := by
  unfold firstPrimeRange at *
  rw [← List.range'_append_1, List.any_append, ha, hb]
  rfl

private theorem rejectCore {d : ℕ}
    (hf : ((d == 1) || lastPrime d 1 1 3 (d/1) ||
      lastPrime d 1 1 3 ((d-1)/1)) = false)
    (hb : firstPrimeRange d 3 ((d/1).sqrt+1-3) = false) :
    checkCore d 16 1 1 3 = false := by
  change (possibleCore d 1 1 && (_ || firstPrimeRange d 3 ((d/1).sqrt+1-3))) = false
  rw [hf, hb]
  simp

private theorem rejectScale {m f : ℕ} (v : checkCore m 16 1 1 3 = false)
    (next : checkScales 16 f (m/2) = false) : checkScales 16 (f+1) m = false := by
  simp [checkScales, v, next]

private theorem rejectOddScale {m f : ℕ} (v : checkCore m 16 1 1 3 = false)
    (h : m%2 ≠ 0) : checkScales 16 (f+1) m = false := by
  simp [checkScales, v, h]

private theorem restrictRange {d s x y : ℕ} (hxy : x ≤ y) (h : firstPrimeRange d s y = false) :
    firstPrimeRange d s x = false := by
  cases he : firstPrimeRange d s x with
  | false => rfl
  | true =>
    obtain ⟨p,hp,hb⟩ := List.any_eq_true.mp he
    have hh := List.mem_range'_1.mp hp
    have hp' : p ∈ List.range' s y := List.mem_range'_1.mpr (by omega)
    have hbad : firstPrimeRange d s y = true := List.any_eq_true.mpr ⟨p,hp',hb⟩
    simp [h] at hbad

/-- Check disjoint prime ranges separately to keep kernel reductions small. -/
private theorem checkFirstPrimeRanges {d : ℕ} (hd : (d/1).sqrt+1-3 ≤ 2045)
    (hf : ((d == 1) || lastPrime d 1 1 3 (d/1) ||
      lastPrime d 1 1 3 ((d-1)/1)) = false)
    (h0 : firstPrimeRange d 3 1 = false)
    (h1 : firstPrimeRange d 4 2 = false)
    (h2 : firstPrimeRange d 6 2 = false)
    (h3 : firstPrimeRange d 8 4 = false)
    (h4 : firstPrimeRange d 12 6 = false)
    (h5 : firstPrimeRange d 18 14 = false)
    (h6 : firstPrimeRange d 32 32 = false)
    (h7 : firstPrimeRange d 64 64 = false)
    (h8 : firstPrimeRange d 128 128 = false)
    (h9 : firstPrimeRange d 256 256 = false)
    (h10 : firstPrimeRange d 512 512 = false)
    (h11 : firstPrimeRange d 1024 1024 = false) : checkCore d 16 1 1 3 = false := by
  apply rejectCore hf
  apply restrictRange hd
  exact (joinRanges h0 (joinRanges h1 (joinRanges h2 (joinRanges h3 (joinRanges h4 (joinRanges h5 (joinRanges h6 (joinRanges h7 (joinRanges h8 (joinRanges h9 (joinRanges h10 h11)))))))))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
private theorem rejects3340304 : checkCore 3340304 16 1 1 3 = false := by
  apply checkFirstPrimeRanges <;> decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
private theorem rejects1670152 : checkCore 1670152 16 1 1 3 = false := by
  apply checkFirstPrimeRanges <;> decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
private theorem rejects835076 : checkCore 835076 16 1 1 3 = false := by
  apply checkFirstPrimeRanges <;> decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
private theorem rejects417538 : checkCore 417538 16 1 1 3 = false := by
  apply checkFirstPrimeRanges <;> decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
private theorem rejects208769 : checkCore 208769 16 1 1 3 = false := by
  apply checkFirstPrimeRanges <;> decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
private theorem rejects3340306 : checkCore 3340306 16 1 1 3 = false := by
  apply checkFirstPrimeRanges <;> decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
private theorem rejects1670153 : checkCore 1670153 16 1 1 3 = false := by
  apply checkFirstPrimeRanges <;> decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
private theorem rejects3340308 : checkCore 3340308 16 1 1 3 = false := by
  apply checkFirstPrimeRanges <;> decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
private theorem rejects1670154 : checkCore 1670154 16 1 1 3 = false := by
  apply checkFirstPrimeRanges <;> decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
private theorem rejects835077 : checkCore 835077 16 1 1 3 = false := by
  apply checkFirstPrimeRanges <;> decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
private theorem rejects3340310 : checkCore 3340310 16 1 1 3 = false := by
  apply checkFirstPrimeRanges <;> decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
private theorem rejects1670155 : checkCore 1670155 16 1 1 3 = false := by
  apply checkFirstPrimeRanges <;> decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
private theorem rejects3340312 : checkCore 3340312 16 1 1 3 = false := by
  apply checkFirstPrimeRanges <;> decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
private theorem rejects1670156 : checkCore 1670156 16 1 1 3 = false := by
  apply checkFirstPrimeRanges <;> decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
private theorem rejects835078 : checkCore 835078 16 1 1 3 = false := by
  apply checkFirstPrimeRanges <;> decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
private theorem rejects417539 : checkCore 417539 16 1 1 3 = false := by
  apply checkFirstPrimeRanges <;> decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
private theorem rejects3340314 : checkCore 3340314 16 1 1 3 = false := by
  apply checkFirstPrimeRanges <;> decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
private theorem rejects1670157 : checkCore 1670157 16 1 1 3 = false := by
  apply checkFirstPrimeRanges <;> decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
private theorem rejects3340316 : checkCore 3340316 16 1 1 3 = false := by
  apply checkFirstPrimeRanges <;> decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
private theorem rejects1670158 : checkCore 1670158 16 1 1 3 = false := by
  apply checkFirstPrimeRanges <;> decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
private theorem rejects835079 : checkCore 835079 16 1 1 3 = false := by
  apply checkFirstPrimeRanges <;> decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
private theorem rejects3340318 : checkCore 3340318 16 1 1 3 = false := by
  apply checkFirstPrimeRanges <;> decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
private theorem rejects1670159 : checkCore 1670159 16 1 1 3 = false := by
  apply checkFirstPrimeRanges <;> decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
private theorem rejects3340320 : checkCore 3340320 16 1 1 3 = false := by
  apply checkFirstPrimeRanges <;> decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
private theorem rejects1670160 : checkCore 1670160 16 1 1 3 = false := by
  apply checkFirstPrimeRanges <;> decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
private theorem rejects835080 : checkCore 835080 16 1 1 3 = false := by
  apply checkFirstPrimeRanges <;> decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
private theorem rejects417540 : checkCore 417540 16 1 1 3 = false := by
  apply checkFirstPrimeRanges <;> decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
private theorem rejects208770 : checkCore 208770 16 1 1 3 = false := by
  apply checkFirstPrimeRanges <;> decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
private theorem rejects104385 : checkCore 104385 16 1 1 3 = false := by
  apply checkFirstPrimeRanges <;> decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
private theorem rejects3340322 : checkCore 3340322 16 1 1 3 = false := by
  apply checkFirstPrimeRanges <;> decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
private theorem rejects1670161 : checkCore 1670161 16 1 1 3 = false := by
  apply checkFirstPrimeRanges <;> decide +kernel

private theorem case0 : checkScales 16 24 3340304 = false :=
  (rejectScale rejects3340304 (rejectScale rejects1670152 (rejectScale rejects835076 (rejectScale rejects417538 (rejectOddScale rejects208769 (by decide))))))

private theorem case1 : checkScales 16 24 3340306 = false :=
  (rejectScale rejects3340306 (rejectOddScale rejects1670153 (by decide)))

private theorem case2 : checkScales 16 24 3340308 = false :=
  (rejectScale rejects3340308 (rejectScale rejects1670154 (rejectOddScale rejects835077 (by decide))))

private theorem case3 : checkScales 16 24 3340310 = false :=
  (rejectScale rejects3340310 (rejectOddScale rejects1670155 (by decide)))

private theorem case4 : checkScales 16 24 3340312 = false :=
  (rejectScale rejects3340312 (rejectScale rejects1670156 (rejectScale rejects835078 (rejectOddScale rejects417539 (by decide)))))

private theorem case5 : checkScales 16 24 3340314 = false :=
  (rejectScale rejects3340314 (rejectOddScale rejects1670157 (by decide)))

private theorem case6 : checkScales 16 24 3340316 = false :=
  (rejectScale rejects3340316 (rejectScale rejects1670158 (rejectOddScale rejects835079 (by decide))))

private theorem case7 : checkScales 16 24 3340318 = false :=
  (rejectScale rejects3340318 (rejectOddScale rejects1670159 (by decide)))

private theorem case8 : checkScales 16 24 3340320 = false :=
  (rejectScale rejects3340320 (rejectScale rejects1670160 (rejectScale rejects835080 (rejectScale rejects417540 (rejectScale rejects208770 (rejectOddScale rejects104385 (by decide)))))))

private theorem case9 : checkScales 16 24 3340322 = false :=
  (rejectScale rejects3340322 (rejectOddScale rejects1670161 (by decide)))

theorem ten (i : Fin 10) : ∀ n : ℕ, n-n.totient ≠ 3340304+2*i.val := by
  have hi := i.isLt
  apply noncototient_of_rejection 16 24
  · omega
  · exact ⟨1670152+i.val, by omega⟩
  · norm_num
    omega
  · norm_num
    omega
  · fin_cases i
    · exact case0
    · exact case1
    · exact case2
    · exact case3
    · exact case4
    · exact case5
    · exact case6
    · exact case7
    · exact case8
    · exact case9

end NoncototientTen

theorem OMA.solution : OMA.R_mo_504693_R1_H2_R1.H1 := NoncototientTen.ten
