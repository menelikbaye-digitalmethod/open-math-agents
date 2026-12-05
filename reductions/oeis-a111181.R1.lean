import OMAStatements.S_oeis_a111181
import Mathlib

/-! On OEIS A111181: a(n) = prime(n) - pi(n).

The conjecture is that every positive integer k occurs as a(x+1) - a x.
For even k this forces a prime gap of size k at a composite index, for odd k a gap
of size k+1 at a prime index: the residual hypothesis H1 is Polignac-type.
The finite range 1 <= k <= 31 is proved here by certified rank tables.
The gcd/prime-table machinery is adapted from reductions/oeis-a237496.R1.lean
(@author of that merged reduction). -/

namespace OMA.R_oeis_a111181_R1

def H1 : Prop := ∀ k : ℕ, 31 < k → Even k → ∃ x : ℕ, 1 ≤ x ∧ OMA.S_oeis_a111181.a (x + 1) - OMA.S_oeis_a111181.a x = (k : ℤ)

def H2 : Prop := ∀ k : ℕ, 31 < k → ¬ Even k → ∃ x : ℕ, 1 ≤ x ∧ OMA.S_oeis_a111181.a (x + 1) - OMA.S_oeis_a111181.a x = (k : ℤ)

lemma nth_val (m P : ℕ) (hP : Nat.Prime P) (hc : Nat.count Nat.Prime P = m) :
    Nat.nth Nat.Prime m = P := by
  rw [← hc]
  exact Nat.nth_count hP

private lemma a_sub (x P Q : ℕ)
    (hP : Nat.nth Nat.Prime (x - 1) = P) (hQ : Nat.nth Nat.Prime x = Q) :
    OMA.S_oeis_a111181.a (x+1) - OMA.S_oeis_a111181.a x
      = (Q:ℤ) - (P:ℤ) - ((Nat.count Nat.Prime (x+2):ℤ) - (Nat.count Nat.Prime (x+1):ℤ)) := by
  have h1 : OMA.S_oeis_a111181.a (x+1) = (Q:ℤ) - (Nat.count Nat.Prime (x+2):ℤ) := by
    unfold OMA.S_oeis_a111181.a OMA.S_oeis_a111181.pr Nat.primeCounting Nat.primeCounting'
    simp [hQ]
  have h2 : OMA.S_oeis_a111181.a x = (P:ℤ) - (Nat.count Nat.Prime (x+1):ℤ) := by
    unfold OMA.S_oeis_a111181.a OMA.S_oeis_a111181.pr Nat.primeCounting Nat.primeCounting'
    simp [hP]
  rw [h1, h2]; ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem primeTable (p : ℕ) (hp : p.Prime) :
    p ∣ 279734996817854936178276161872067809674997230 ↔ p ≤ 109 := by
  constructor
  · intro h
    exact hp.dvd_factorial.mp (dvd_trans h (by decide +kernel : 279734996817854936178276161872067809674997230 ∣ (109 : ℕ).factorial))
  · intro h
    have ht : ∀ k : Fin 110, k.val.Prime → k.val ∣ 279734996817854936178276161872067809674997230 := by decide +kernel
    exact ht ⟨p,by omega⟩ hp

private theorem gcdPrime {Q m : ℕ} (tab : ∀ p : ℕ, p.Prime → (p ∣ Q ↔ p ≤ 109))
    (hl : 109 < m) (hu : m < 12100) : m.Prime ↔ Nat.gcd m Q = 1 := by
  constructor
  · intro hp
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    exact (not_le.mpr hl) ((tab m hp).mp hd)
  · intro h
    by_contra hn
    let p := m.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hsq : p^2 ≤ m := Nat.minFac_sq_le_self (by omega) hn
    have hple : p ≤ 109 := by
      by_contra! bad
      have hi := Nat.pow_le_pow_left (by omega : 110 ≤ p) 2
      omega
    have hd : p ∣ Nat.gcd m Q := Nat.dvd_gcd (Nat.minFac_dvd m) ((tab p hp).mpr hple)
    rw [h] at hd
    exact hp.not_dvd_one hd

private theorem grow {Q a d A D : ℕ} (tab : ∀ p : ℕ, p.Prime → (p ∣ Q ↔ p ≤ 109))
    (ha : 109 < a) (hu : a+d ≤ 12100) (hx : Nat.count Nat.Prime a = A)
    (hm : Nat.count (fun j : ℕ => Nat.gcd (a+j) Q = 1) d = D) :
    Nat.count Nat.Prime (a+d) = A+D := by
  rw [Nat.count_add,hx,←hm]
  congr 1
  rw [Nat.count_eq_card_filter_range,Nat.count_eq_card_filter_range]
  apply congrArg Finset.card
  ext i
  simp only [Finset.mem_filter,Finset.mem_range]
  by_cases hi : i<d
  · simpa only [hi,true_and] using (gcdPrime tab (by omega : 109<a+i) (by omega : a+i<12100))
  · simp [hi]

private theorem at3 : Nat.count Nat.Prime 3 = 1 := by decide +kernel
private theorem at4 : Nat.count Nat.Prime 4 = 2 := by decide +kernel
private theorem at5 : Nat.count Nat.Prime 5 = 2 := by decide +kernel
private theorem at6 : Nat.count Nat.Prime 6 = 3 := by decide +kernel
private theorem at7 : Nat.count Nat.Prime 7 = 3 := by decide +kernel
private theorem at9 : Nat.count Nat.Prime 9 = 4 := by decide +kernel
private theorem at10 : Nat.count Nat.Prime 10 = 4 := by decide +kernel
private theorem at11 : Nat.count Nat.Prime 11 = 4 := by decide +kernel
private theorem at17 : Nat.count Nat.Prime 17 = 6 := by decide +kernel
private theorem at18 : Nat.count Nat.Prime 18 = 7 := by decide +kernel
private theorem at19 : Nat.count Nat.Prime 19 = 7 := by decide +kernel
private theorem at23 : Nat.count Nat.Prime 23 = 8 := by decide +kernel
private theorem at25 : Nat.count Nat.Prime 25 = 9 := by decide +kernel
private theorem at26 : Nat.count Nat.Prime 26 = 9 := by decide +kernel
private theorem at29 : Nat.count Nat.Prime 29 = 9 := by decide +kernel
private theorem at31 : Nat.count Nat.Prime 31 = 10 := by decide +kernel
private theorem at32 : Nat.count Nat.Prime 32 = 11 := by decide +kernel
private theorem at35 : Nat.count Nat.Prime 35 = 11 := by decide +kernel
private theorem at36 : Nat.count Nat.Prime 36 = 11 := by decide +kernel
private theorem at43 : Nat.count Nat.Prime 43 = 13 := by decide +kernel
private theorem at44 : Nat.count Nat.Prime 44 = 14 := by decide +kernel
private theorem at47 : Nat.count Nat.Prime 47 = 14 := by decide +kernel
private theorem at48 : Nat.count Nat.Prime 48 = 15 := by decide +kernel
private theorem at49 : Nat.count Nat.Prime 49 = 15 := by decide +kernel
private theorem at53 : Nat.count Nat.Prime 53 = 15 := by decide +kernel
private theorem at59 : Nat.count Nat.Prime 59 = 16 := by decide +kernel
private theorem at63 : Nat.count Nat.Prime 63 = 18 := by decide +kernel
private theorem at64 : Nat.count Nat.Prime 64 = 18 := by decide +kernel
private theorem at73 : Nat.count Nat.Prime 73 = 20 := by decide +kernel
private theorem at74 : Nat.count Nat.Prime 74 = 21 := by decide +kernel
private theorem at89 : Nat.count Nat.Prime 89 = 23 := by decide +kernel
private theorem at97 : Nat.count Nat.Prime 97 = 24 := by decide +kernel
private theorem at100 : Nat.count Nat.Prime 100 = 25 := by decide +kernel
private theorem at101 : Nat.count Nat.Prime 101 = 25 := by decide +kernel
private theorem at113 : Nat.count Nat.Prime 113 = 29 := by decide +kernel
private theorem at127 : Nat.count Nat.Prime 127 = 30 := by decide +kernel
private theorem at139 : Nat.count Nat.Prime 139 = 33 := by decide +kernel
private theorem at149 : Nat.count Nat.Prime 149 = 34 := by decide +kernel
private theorem at155 : Nat.count Nat.Prime 155 = 36 := by decide +kernel
private theorem at156 : Nat.count Nat.Prime 156 = 36 := by decide +kernel
private theorem at181 : Nat.count Nat.Prime 181 = 41 := by decide +kernel
private theorem at182 : Nat.count Nat.Prime 182 = 42 := by decide +kernel
private theorem at190 : Nat.count Nat.Prime 190 = 42 := by decide +kernel
private theorem at191 : Nat.count Nat.Prime 191 = 42 := by decide +kernel
private theorem at199 : Nat.count Nat.Prime 199 = 45 := by decide +kernel
private theorem at211 : Nat.count Nat.Prime 211 = 46 := by decide +kernel
private theorem at223 : Nat.count Nat.Prime 223 = 47 := by decide +kernel
private theorem at264 : Nat.count Nat.Prime 264 = 56 := by decide +kernel
private theorem at265 : Nat.count Nat.Prime 265 = 56 := by decide +kernel
private theorem at283 : Nat.count Nat.Prime 283 = 60 := by decide +kernel
private theorem at284 : Nat.count Nat.Prime 284 = 61 := by decide +kernel
private theorem at293 : Nat.count Nat.Prime 293 = 61 := by decide +kernel
private theorem at296 : Nat.count Nat.Prime 296 = 62 := by decide +kernel
private theorem at297 : Nat.count Nat.Prime 297 = 62 := by decide +kernel
private theorem at307 : Nat.count Nat.Prime 307 = 62 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at314 : Nat.count Nat.Prime 314 = 65 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at359 : Nat.count Nat.Prime 359 = 71 :=
  grow (a:=314) (d:=45) (A:=65) (D:=6) primeTable (by decide) (by decide) at314 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at367 : Nat.count Nat.Prime 367 = 72 :=
  grow (a:=359) (d:=8) (A:=71) (D:=1) primeTable (by decide) (by decide) at359 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at368 : Nat.count Nat.Prime 368 = 73 :=
  grow (a:=367) (d:=1) (A:=72) (D:=1) primeTable (by decide) (by decide) at367 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at369 : Nat.count Nat.Prime 369 = 73 :=
  grow (a:=368) (d:=1) (A:=73) (D:=0) primeTable (by decide) (by decide) at368 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at430 : Nat.count Nat.Prime 430 = 82 :=
  grow (a:=369) (d:=61) (A:=73) (D:=9) primeTable (by decide) (by decide) at369 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at431 : Nat.count Nat.Prime 431 = 82 :=
  grow (a:=430) (d:=1) (A:=82) (D:=0) primeTable (by decide) (by decide) at430 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at443 : Nat.count Nat.Prime 443 = 85 :=
  grow (a:=431) (d:=12) (A:=82) (D:=3) primeTable (by decide) (by decide) at431 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at444 : Nat.count Nat.Prime 444 = 86 :=
  grow (a:=443) (d:=1) (A:=85) (D:=1) primeTable (by decide) (by decide) at443 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at463 : Nat.count Nat.Prime 463 = 89 :=
  grow (a:=444) (d:=19) (A:=86) (D:=3) primeTable (by decide) (by decide) at444 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at464 : Nat.count Nat.Prime 464 = 90 :=
  grow (a:=463) (d:=1) (A:=89) (D:=1) primeTable (by decide) (by decide) at463 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at523 : Nat.count Nat.Prime 523 = 98 :=
  grow (a:=464) (d:=59) (A:=90) (D:=8) primeTable (by decide) (by decide) at464 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at524 : Nat.count Nat.Prime 524 = 99 :=
  grow (a:=523) (d:=1) (A:=98) (D:=1) primeTable (by decide) (by decide) at523 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at541 : Nat.count Nat.Prime 541 = 99 :=
  grow (a:=524) (d:=17) (A:=99) (D:=0) primeTable (by decide) (by decide) at524 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at591 : Nat.count Nat.Prime 591 = 107 :=
  grow (a:=541) (d:=50) (A:=99) (D:=8) primeTable (by decide) (by decide) at541 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at592 : Nat.count Nat.Prime 592 = 107 :=
  grow (a:=591) (d:=1) (A:=107) (D:=0) primeTable (by decide) (by decide) at591 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at709 : Nat.count Nat.Prime 709 = 126 :=
  grow (a:=592) (d:=117) (A:=107) (D:=19) primeTable (by decide) (by decide) at592 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at710 : Nat.count Nat.Prime 710 = 127 :=
  grow (a:=709) (d:=1) (A:=126) (D:=1) primeTable (by decide) (by decide) at709 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at733 : Nat.count Nat.Prime 733 = 129 :=
  grow (a:=710) (d:=23) (A:=127) (D:=2) primeTable (by decide) (by decide) at710 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at734 : Nat.count Nat.Prime 734 = 130 :=
  grow (a:=733) (d:=1) (A:=129) (D:=1) primeTable (by decide) (by decide) at733 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at739 : Nat.count Nat.Prime 739 = 130 :=
  grow (a:=734) (d:=5) (A:=130) (D:=0) primeTable (by decide) (by decide) at734 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at740 : Nat.count Nat.Prime 740 = 131 :=
  grow (a:=739) (d:=1) (A:=130) (D:=1) primeTable (by decide) (by decide) at739 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at887 : Nat.count Nat.Prime 887 = 153 :=
  grow (a:=740) (d:=147) (A:=131) (D:=22) primeTable (by decide) (by decide) at740 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at907 : Nat.count Nat.Prime 907 = 154 :=
  grow (a:=887) (d:=20) (A:=153) (D:=1) primeTable (by decide) (by decide) at887 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at1069 : Nat.count Nat.Prime 1069 = 179 :=
  grow (a:=907) (d:=162) (A:=154) (D:=25) primeTable (by decide) (by decide) at907 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at1087 : Nat.count Nat.Prime 1087 = 180 :=
  grow (a:=1069) (d:=18) (A:=179) (D:=1) primeTable (by decide) (by decide) at1069 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at1129 : Nat.count Nat.Prime 1129 = 188 :=
  grow (a:=1087) (d:=42) (A:=180) (D:=8) primeTable (by decide) (by decide) at1087 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at1151 : Nat.count Nat.Prime 1151 = 189 :=
  grow (a:=1129) (d:=22) (A:=188) (D:=1) primeTable (by decide) (by decide) at1129 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at1447 : Nat.count Nat.Prime 1447 = 228 :=
  grow (a:=1151) (d:=296) (A:=189) (D:=39) primeTable (by decide) (by decide) at1151 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at1448 : Nat.count Nat.Prime 1448 = 229 :=
  grow (a:=1447) (d:=1) (A:=228) (D:=1) primeTable (by decide) (by decide) at1447 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at1669 : Nat.count Nat.Prime 1669 = 262 :=
  grow (a:=1448) (d:=221) (A:=229) (D:=33) primeTable (by decide) (by decide) at1448 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at1693 : Nat.count Nat.Prime 1693 = 263 :=
  grow (a:=1669) (d:=24) (A:=262) (D:=1) primeTable (by decide) (by decide) at1669 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at1831 : Nat.count Nat.Prime 1831 = 281 :=
  grow (a:=1693) (d:=138) (A:=263) (D:=18) primeTable (by decide) (by decide) at1693 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at1847 : Nat.count Nat.Prime 1847 = 282 :=
  grow (a:=1831) (d:=16) (A:=281) (D:=1) primeTable (by decide) (by decide) at1831 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at1933 : Nat.count Nat.Prime 1933 = 294 :=
  grow (a:=1847) (d:=86) (A:=282) (D:=12) primeTable (by decide) (by decide) at1847 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at1949 : Nat.count Nat.Prime 1949 = 295 :=
  grow (a:=1933) (d:=16) (A:=294) (D:=1) primeTable (by decide) (by decide) at1933 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at2349 : Nat.count Nat.Prime 2349 = 348 :=
  grow (a:=1949) (d:=400) (A:=295) (D:=53) primeTable (by decide) (by decide) at1949 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at2477 : Nat.count Nat.Prime 2477 = 366 :=
  grow (a:=2349) (d:=128) (A:=348) (D:=18) primeTable (by decide) (by decide) at2349 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at2503 : Nat.count Nat.Prime 2503 = 367 :=
  grow (a:=2477) (d:=26) (A:=366) (D:=1) primeTable (by decide) (by decide) at2477 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at2903 : Nat.count Nat.Prime 2903 = 419 :=
  grow (a:=2503) (d:=400) (A:=367) (D:=52) primeTable (by decide) (by decide) at2503 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at2971 : Nat.count Nat.Prime 2971 = 428 :=
  grow (a:=2903) (d:=68) (A:=419) (D:=9) primeTable (by decide) (by decide) at2903 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at2999 : Nat.count Nat.Prime 2999 = 429 :=
  grow (a:=2971) (d:=28) (A:=428) (D:=1) primeTable (by decide) (by decide) at2971 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at3089 : Nat.count Nat.Prime 3089 = 441 :=
  grow (a:=2999) (d:=90) (A:=429) (D:=12) primeTable (by decide) (by decide) at2999 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at3109 : Nat.count Nat.Prime 3109 = 442 :=
  grow (a:=3089) (d:=20) (A:=441) (D:=1) primeTable (by decide) (by decide) at3089 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at3271 : Nat.count Nat.Prime 3271 = 461 :=
  grow (a:=3109) (d:=162) (A:=442) (D:=19) primeTable (by decide) (by decide) at3109 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at3299 : Nat.count Nat.Prime 3299 = 462 :=
  grow (a:=3271) (d:=28) (A:=461) (D:=1) primeTable (by decide) (by decide) at3271 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at3699 : Nat.count Nat.Prime 3699 = 516 :=
  grow (a:=3299) (d:=400) (A:=462) (D:=54) primeTable (by decide) (by decide) at3299 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at3739 : Nat.count Nat.Prime 3739 = 521 :=
  grow (a:=3699) (d:=40) (A:=516) (D:=5) primeTable (by decide) (by decide) at3699 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at3761 : Nat.count Nat.Prime 3761 = 522 :=
  grow (a:=3739) (d:=22) (A:=521) (D:=1) primeTable (by decide) (by decide) at3739 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at4161 : Nat.count Nat.Prime 4161 = 573 :=
  grow (a:=3761) (d:=400) (A:=522) (D:=51) primeTable (by decide) (by decide) at3761 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at4297 : Nat.count Nat.Prime 4297 = 589 :=
  grow (a:=4161) (d:=136) (A:=573) (D:=16) primeTable (by decide) (by decide) at4161 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at4327 : Nat.count Nat.Prime 4327 = 590 :=
  grow (a:=4297) (d:=30) (A:=589) (D:=1) primeTable (by decide) (by decide) at4297 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at4727 : Nat.count Nat.Prime 4727 = 637 :=
  grow (a:=4327) (d:=400) (A:=590) (D:=47) primeTable (by decide) (by decide) at4327 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at5127 : Nat.count Nat.Prime 5127 = 685 :=
  grow (a:=4727) (d:=400) (A:=637) (D:=48) primeTable (by decide) (by decide) at4727 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at5351 : Nat.count Nat.Prime 5351 = 707 :=
  grow (a:=5127) (d:=224) (A:=685) (D:=22) primeTable (by decide) (by decide) at5127 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at5381 : Nat.count Nat.Prime 5381 = 708 :=
  grow (a:=5351) (d:=30) (A:=707) (D:=1) primeTable (by decide) (by decide) at5351 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at5531 : Nat.count Nat.Prime 5531 = 731 :=
  grow (a:=5381) (d:=150) (A:=708) (D:=23) primeTable (by decide) (by decide) at5381 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at5557 : Nat.count Nat.Prime 5557 = 732 :=
  grow (a:=5531) (d:=26) (A:=731) (D:=1) primeTable (by decide) (by decide) at5531 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at5591 : Nat.count Nat.Prime 5591 = 737 :=
  grow (a:=5557) (d:=34) (A:=732) (D:=5) primeTable (by decide) (by decide) at5557 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at5623 : Nat.count Nat.Prime 5623 = 738 :=
  grow (a:=5591) (d:=32) (A:=737) (D:=1) primeTable (by decide) (by decide) at5591 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at6023 : Nat.count Nat.Prime 6023 = 785 :=
  grow (a:=5623) (d:=400) (A:=738) (D:=47) primeTable (by decide) (by decide) at5623 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at6423 : Nat.count Nat.Prime 6423 = 835 :=
  grow (a:=6023) (d:=400) (A:=785) (D:=50) primeTable (by decide) (by decide) at6023 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at6823 : Nat.count Nat.Prime 6823 = 876 :=
  grow (a:=6423) (d:=400) (A:=835) (D:=41) primeTable (by decide) (by decide) at6423 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at7223 : Nat.count Nat.Prime 7223 = 923 :=
  grow (a:=6823) (d:=400) (A:=876) (D:=47) primeTable (by decide) (by decide) at6823 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at7623 : Nat.count Nat.Prime 7623 = 968 :=
  grow (a:=7223) (d:=400) (A:=923) (D:=45) primeTable (by decide) (by decide) at7223 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at8023 : Nat.count Nat.Prime 8023 = 1010 :=
  grow (a:=7623) (d:=400) (A:=968) (D:=42) primeTable (by decide) (by decide) at7623 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at8423 : Nat.count Nat.Prime 8423 = 1052 :=
  grow (a:=8023) (d:=400) (A:=1010) (D:=42) primeTable (by decide) (by decide) at8023 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at8823 : Nat.count Nat.Prime 8823 = 1099 :=
  grow (a:=8423) (d:=400) (A:=1052) (D:=47) primeTable (by decide) (by decide) at8423 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at9223 : Nat.count Nat.Prime 9223 = 1143 :=
  grow (a:=8823) (d:=400) (A:=1099) (D:=44) primeTable (by decide) (by decide) at8823 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at9623 : Nat.count Nat.Prime 9623 = 1187 :=
  grow (a:=9223) (d:=400) (A:=1143) (D:=44) primeTable (by decide) (by decide) at9223 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at10023 : Nat.count Nat.Prime 10023 = 1231 :=
  grow (a:=9623) (d:=400) (A:=1187) (D:=44) primeTable (by decide) (by decide) at9623 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at10423 : Nat.count Nat.Prime 10423 = 1274 :=
  grow (a:=10023) (d:=400) (A:=1231) (D:=43) primeTable (by decide) (by decide) at10023 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at10823 : Nat.count Nat.Prime 10823 = 1315 :=
  grow (a:=10423) (d:=400) (A:=1274) (D:=41) primeTable (by decide) (by decide) at10423 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at11223 : Nat.count Nat.Prime 11223 = 1357 :=
  grow (a:=10823) (d:=400) (A:=1315) (D:=42) primeTable (by decide) (by decide) at10823 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at11623 : Nat.count Nat.Prime 11623 = 1398 :=
  grow (a:=11223) (d:=400) (A:=1357) (D:=41) primeTable (by decide) (by decide) at11223 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at12023 : Nat.count Nat.Prime 12023 = 1440 :=
  grow (a:=11623) (d:=400) (A:=1398) (D:=42) primeTable (by decide) (by decide) at11623 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at12073 : Nat.count Nat.Prime 12073 = 1445 :=
  grow (a:=12023) (d:=50) (A:=1440) (D:=5) primeTable (by decide) (by decide) at12023 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem at12097 : Nat.count Nat.Prime 12097 = 1446 :=
  grow (a:=12073) (d:=24) (A:=1445) (D:=1) primeTable (by decide) (by decide) at12073 (by decide +kernel)

private theorem w1 : ∃ x : ℕ, 1 ≤ x ∧ OMA.S_oeis_a111181.a (x + 1) - OMA.S_oeis_a111181.a x = (1 : ℤ) := by
  refine ⟨2, by norm_num, ?_⟩
  have hnP : Nat.nth Nat.Prime (2 - 1) = 3 := nth_val (2 - 1) 3 (by norm_num) (by simpa using at3)
  have hnQ : Nat.nth Nat.Prime 2 = 5 := nth_val 2 5 (by norm_num) (by simpa using at5)
  rw [a_sub 2 3 5 hnP hnQ]
  rw [at4, at3]
  norm_num

private theorem w2 : ∃ x : ℕ, 1 ≤ x ∧ OMA.S_oeis_a111181.a (x + 1) - OMA.S_oeis_a111181.a x = (2 : ℤ) := by
  refine ⟨3, by norm_num, ?_⟩
  have hnP : Nat.nth Nat.Prime (3 - 1) = 5 := nth_val (3 - 1) 5 (by norm_num) (by simpa using at5)
  have hnQ : Nat.nth Nat.Prime 3 = 7 := nth_val 3 7 (by norm_num) (by simpa using at7)
  rw [a_sub 3 5 7 hnP hnQ]
  rw [at5, at4]
  norm_num

private theorem w3 : ∃ x : ℕ, 1 ≤ x ∧ OMA.S_oeis_a111181.a (x + 1) - OMA.S_oeis_a111181.a x = (3 : ℤ) := by
  refine ⟨4, by norm_num, ?_⟩
  have hnP : Nat.nth Nat.Prime (4 - 1) = 7 := nth_val (4 - 1) 7 (by norm_num) (by simpa using at7)
  have hnQ : Nat.nth Nat.Prime 4 = 11 := nth_val 4 11 (by norm_num) (by simpa using at11)
  rw [a_sub 4 7 11 hnP hnQ]
  rw [at6, at5]
  norm_num

private theorem w4 : ∃ x : ℕ, 1 ≤ x ∧ OMA.S_oeis_a111181.a (x + 1) - OMA.S_oeis_a111181.a x = (4 : ℤ) := by
  refine ⟨8, by norm_num, ?_⟩
  have hnP : Nat.nth Nat.Prime (8 - 1) = 19 := nth_val (8 - 1) 19 (by norm_num) (by simpa using at19)
  have hnQ : Nat.nth Nat.Prime 8 = 23 := nth_val 8 23 (by norm_num) (by simpa using at23)
  rw [a_sub 8 19 23 hnP hnQ]
  rw [at10, at9]
  norm_num

private theorem w5 : ∃ x : ℕ, 1 ≤ x ∧ OMA.S_oeis_a111181.a (x + 1) - OMA.S_oeis_a111181.a x = (5 : ℤ) := by
  refine ⟨16, by norm_num, ?_⟩
  have hnP : Nat.nth Nat.Prime (16 - 1) = 53 := nth_val (16 - 1) 53 (by norm_num) (by simpa using at53)
  have hnQ : Nat.nth Nat.Prime 16 = 59 := nth_val 16 59 (by norm_num) (by simpa using at59)
  rw [a_sub 16 53 59 hnP hnQ]
  rw [at18, at17]
  norm_num

private theorem w6 : ∃ x : ℕ, 1 ≤ x ∧ OMA.S_oeis_a111181.a (x + 1) - OMA.S_oeis_a111181.a x = (6 : ℤ) := by
  refine ⟨9, by norm_num, ?_⟩
  have hnP : Nat.nth Nat.Prime (9 - 1) = 23 := nth_val (9 - 1) 23 (by norm_num) (by simpa using at23)
  have hnQ : Nat.nth Nat.Prime 9 = 29 := nth_val 9 29 (by norm_num) (by simpa using at29)
  rw [a_sub 9 23 29 hnP hnQ]
  rw [at11, at10]
  norm_num

private theorem w7 : ∃ x : ℕ, 1 ≤ x ∧ OMA.S_oeis_a111181.a (x + 1) - OMA.S_oeis_a111181.a x = (7 : ℤ) := by
  refine ⟨72, by norm_num, ?_⟩
  have hnP : Nat.nth Nat.Prime (72 - 1) = 359 := nth_val (72 - 1) 359 (by norm_num) (by simpa using at359)
  have hnQ : Nat.nth Nat.Prime 72 = 367 := nth_val 72 367 (by norm_num) (by simpa using at367)
  rw [a_sub 72 359 367 hnP hnQ]
  rw [at74, at73]
  norm_num

private theorem w8 : ∃ x : ℕ, 1 ≤ x ∧ OMA.S_oeis_a111181.a (x + 1) - OMA.S_oeis_a111181.a x = (8 : ℤ) := by
  refine ⟨24, by norm_num, ?_⟩
  have hnP : Nat.nth Nat.Prime (24 - 1) = 89 := nth_val (24 - 1) 89 (by norm_num) (by simpa using at89)
  have hnQ : Nat.nth Nat.Prime 24 = 97 := nth_val 24 97 (by norm_num) (by simpa using at97)
  rw [a_sub 24 89 97 hnP hnQ]
  rw [at26, at25]
  norm_num

private theorem w9 : ∃ x : ℕ, 1 ≤ x ∧ OMA.S_oeis_a111181.a (x + 1) - OMA.S_oeis_a111181.a x = (9 : ℤ) := by
  refine ⟨42, by norm_num, ?_⟩
  have hnP : Nat.nth Nat.Prime (42 - 1) = 181 := nth_val (42 - 1) 181 (by norm_num) (by simpa using at181)
  have hnQ : Nat.nth Nat.Prime 42 = 191 := nth_val 42 191 (by norm_num) (by simpa using at191)
  rw [a_sub 42 181 191 hnP hnQ]
  rw [at44, at43]
  norm_num

private theorem w10 : ∃ x : ℕ, 1 ≤ x ∧ OMA.S_oeis_a111181.a (x + 1) - OMA.S_oeis_a111181.a x = (10 : ℤ) := by
  refine ⟨34, by norm_num, ?_⟩
  have hnP : Nat.nth Nat.Prime (34 - 1) = 139 := nth_val (34 - 1) 139 (by norm_num) (by simpa using at139)
  have hnQ : Nat.nth Nat.Prime 34 = 149 := nth_val 34 149 (by norm_num) (by simpa using at149)
  rw [a_sub 34 139 149 hnP hnQ]
  rw [at36, at35]
  norm_num

private theorem w11 : ∃ x : ℕ, 1 ≤ x ∧ OMA.S_oeis_a111181.a (x + 1) - OMA.S_oeis_a111181.a x = (11 : ℤ) := by
  refine ⟨46, by norm_num, ?_⟩
  have hnP : Nat.nth Nat.Prime (46 - 1) = 199 := nth_val (46 - 1) 199 (by norm_num) (by simpa using at199)
  have hnQ : Nat.nth Nat.Prime 46 = 211 := nth_val 46 211 (by norm_num) (by simpa using at211)
  rw [a_sub 46 199 211 hnP hnQ]
  rw [at48, at47]
  norm_num

private theorem w12 : ∃ x : ℕ, 1 ≤ x ∧ OMA.S_oeis_a111181.a (x + 1) - OMA.S_oeis_a111181.a x = (12 : ℤ) := by
  refine ⟨47, by norm_num, ?_⟩
  have hnP : Nat.nth Nat.Prime (47 - 1) = 211 := nth_val (47 - 1) 211 (by norm_num) (by simpa using at211)
  have hnQ : Nat.nth Nat.Prime 47 = 223 := nth_val 47 223 (by norm_num) (by simpa using at223)
  rw [a_sub 47 211 223 hnP hnQ]
  rw [at49, at48]
  norm_num

private theorem w13 : ∃ x : ℕ, 1 ≤ x ∧ OMA.S_oeis_a111181.a (x + 1) - OMA.S_oeis_a111181.a x = (13 : ℤ) := by
  refine ⟨30, by norm_num, ?_⟩
  have hnP : Nat.nth Nat.Prime (30 - 1) = 113 := nth_val (30 - 1) 113 (by norm_num) (by simpa using at113)
  have hnQ : Nat.nth Nat.Prime 30 = 127 := nth_val 30 127 (by norm_num) (by simpa using at127)
  rw [a_sub 30 113 127 hnP hnQ]
  rw [at32, at31]
  norm_num

private theorem w14 : ∃ x : ℕ, 1 ≤ x ∧ OMA.S_oeis_a111181.a (x + 1) - OMA.S_oeis_a111181.a x = (14 : ℤ) := by
  refine ⟨62, by norm_num, ?_⟩
  have hnP : Nat.nth Nat.Prime (62 - 1) = 293 := nth_val (62 - 1) 293 (by norm_num) (by simpa using at293)
  have hnQ : Nat.nth Nat.Prime 62 = 307 := nth_val 62 307 (by norm_num) (by simpa using at307)
  rw [a_sub 62 293 307 hnP hnQ]
  rw [at64, at63]
  norm_num

private theorem w15 : ∃ x : ℕ, 1 ≤ x ∧ OMA.S_oeis_a111181.a (x + 1) - OMA.S_oeis_a111181.a x = (15 : ℤ) := by
  refine ⟨282, by norm_num, ?_⟩
  have hnP : Nat.nth Nat.Prime (282 - 1) = 1831 := nth_val (282 - 1) 1831 (by norm_num) (by simpa using at1831)
  have hnQ : Nat.nth Nat.Prime 282 = 1847 := nth_val 282 1847 (by norm_num) (by simpa using at1847)
  rw [a_sub 282 1831 1847 hnP hnQ]
  rw [at284, at283]
  norm_num

private theorem w16 : ∃ x : ℕ, 1 ≤ x ∧ OMA.S_oeis_a111181.a (x + 1) - OMA.S_oeis_a111181.a x = (16 : ℤ) := by
  refine ⟨295, by norm_num, ?_⟩
  have hnP : Nat.nth Nat.Prime (295 - 1) = 1933 := nth_val (295 - 1) 1933 (by norm_num) (by simpa using at1933)
  have hnQ : Nat.nth Nat.Prime 295 = 1949 := nth_val 295 1949 (by norm_num) (by simpa using at1949)
  rw [a_sub 295 1933 1949 hnP hnQ]
  rw [at297, at296]
  norm_num

private theorem w17 : ∃ x : ℕ, 1 ≤ x ∧ OMA.S_oeis_a111181.a (x + 1) - OMA.S_oeis_a111181.a x = (17 : ℤ) := by
  refine ⟨180, by norm_num, ?_⟩
  have hnP : Nat.nth Nat.Prime (180 - 1) = 1069 := nth_val (180 - 1) 1069 (by norm_num) (by simpa using at1069)
  have hnQ : Nat.nth Nat.Prime 180 = 1087 := nth_val 180 1087 (by norm_num) (by simpa using at1087)
  rw [a_sub 180 1069 1087 hnP hnQ]
  rw [at182, at181]
  norm_num

private theorem w18 : ∃ x : ℕ, 1 ≤ x ∧ OMA.S_oeis_a111181.a (x + 1) - OMA.S_oeis_a111181.a x = (18 : ℤ) := by
  refine ⟨99, by norm_num, ?_⟩
  have hnP : Nat.nth Nat.Prime (99 - 1) = 523 := nth_val (99 - 1) 523 (by norm_num) (by simpa using at523)
  have hnQ : Nat.nth Nat.Prime 99 = 541 := nth_val 99 541 (by norm_num) (by simpa using at541)
  rw [a_sub 99 523 541 hnP hnQ]
  rw [at101, at100]
  norm_num

private theorem w19 : ∃ x : ℕ, 1 ≤ x ∧ OMA.S_oeis_a111181.a (x + 1) - OMA.S_oeis_a111181.a x = (19 : ℤ) := by
  refine ⟨442, by norm_num, ?_⟩
  have hnP : Nat.nth Nat.Prime (442 - 1) = 3089 := nth_val (442 - 1) 3089 (by norm_num) (by simpa using at3089)
  have hnQ : Nat.nth Nat.Prime 442 = 3109 := nth_val 442 3109 (by norm_num) (by simpa using at3109)
  rw [a_sub 442 3089 3109 hnP hnQ]
  rw [at444, at443]
  norm_num

private theorem w20 : ∃ x : ℕ, 1 ≤ x ∧ OMA.S_oeis_a111181.a (x + 1) - OMA.S_oeis_a111181.a x = (20 : ℤ) := by
  refine ⟨154, by norm_num, ?_⟩
  have hnP : Nat.nth Nat.Prime (154 - 1) = 887 := nth_val (154 - 1) 887 (by norm_num) (by simpa using at887)
  have hnQ : Nat.nth Nat.Prime 154 = 907 := nth_val 154 907 (by norm_num) (by simpa using at907)
  rw [a_sub 154 887 907 hnP hnQ]
  rw [at156, at155]
  norm_num

private theorem w21 : ∃ x : ℕ, 1 ≤ x ∧ OMA.S_oeis_a111181.a (x + 1) - OMA.S_oeis_a111181.a x = (21 : ℤ) := by
  refine ⟨522, by norm_num, ?_⟩
  have hnP : Nat.nth Nat.Prime (522 - 1) = 3739 := nth_val (522 - 1) 3739 (by norm_num) (by simpa using at3739)
  have hnQ : Nat.nth Nat.Prime 522 = 3761 := nth_val 522 3761 (by norm_num) (by simpa using at3761)
  rw [a_sub 522 3739 3761 hnP hnQ]
  rw [at524, at523]
  norm_num

private theorem w22 : ∃ x : ℕ, 1 ≤ x ∧ OMA.S_oeis_a111181.a (x + 1) - OMA.S_oeis_a111181.a x = (22 : ℤ) := by
  refine ⟨189, by norm_num, ?_⟩
  have hnP : Nat.nth Nat.Prime (189 - 1) = 1129 := nth_val (189 - 1) 1129 (by norm_num) (by simpa using at1129)
  have hnQ : Nat.nth Nat.Prime 189 = 1151 := nth_val 189 1151 (by norm_num) (by simpa using at1151)
  rw [a_sub 189 1129 1151 hnP hnQ]
  rw [at191, at190]
  norm_num

private theorem w23 : ∃ x : ℕ, 1 ≤ x ∧ OMA.S_oeis_a111181.a (x + 1) - OMA.S_oeis_a111181.a x = (23 : ℤ) := by
  refine ⟨1446, by norm_num, ?_⟩
  have hnP : Nat.nth Nat.Prime (1446 - 1) = 12073 := nth_val (1446 - 1) 12073 (by norm_num) (by simpa using at12073)
  have hnQ : Nat.nth Nat.Prime 1446 = 12097 := nth_val 1446 12097 (by norm_num) (by simpa using at12097)
  rw [a_sub 1446 12073 12097 hnP hnQ]
  rw [at1448, at1447]
  norm_num

private theorem w24 : ∃ x : ℕ, 1 ≤ x ∧ OMA.S_oeis_a111181.a (x + 1) - OMA.S_oeis_a111181.a x = (24 : ℤ) := by
  refine ⟨263, by norm_num, ?_⟩
  have hnP : Nat.nth Nat.Prime (263 - 1) = 1669 := nth_val (263 - 1) 1669 (by norm_num) (by simpa using at1669)
  have hnQ : Nat.nth Nat.Prime 263 = 1693 := nth_val 263 1693 (by norm_num) (by simpa using at1693)
  rw [a_sub 263 1669 1693 hnP hnQ]
  rw [at265, at264]
  norm_num

private theorem w25 : ∃ x : ℕ, 1 ≤ x ∧ OMA.S_oeis_a111181.a (x + 1) - OMA.S_oeis_a111181.a x = (25 : ℤ) := by
  refine ⟨732, by norm_num, ?_⟩
  have hnP : Nat.nth Nat.Prime (732 - 1) = 5531 := nth_val (732 - 1) 5531 (by norm_num) (by simpa using at5531)
  have hnQ : Nat.nth Nat.Prime 732 = 5557 := nth_val 732 5557 (by norm_num) (by simpa using at5557)
  rw [a_sub 732 5531 5557 hnP hnQ]
  rw [at734, at733]
  norm_num

private theorem w26 : ∃ x : ℕ, 1 ≤ x ∧ OMA.S_oeis_a111181.a (x + 1) - OMA.S_oeis_a111181.a x = (26 : ℤ) := by
  refine ⟨367, by norm_num, ?_⟩
  have hnP : Nat.nth Nat.Prime (367 - 1) = 2477 := nth_val (367 - 1) 2477 (by norm_num) (by simpa using at2477)
  have hnQ : Nat.nth Nat.Prime 367 = 2503 := nth_val 367 2503 (by norm_num) (by simpa using at2503)
  rw [a_sub 367 2477 2503 hnP hnQ]
  rw [at369, at368]
  norm_num

private theorem w27 : ∃ x : ℕ, 1 ≤ x ∧ OMA.S_oeis_a111181.a (x + 1) - OMA.S_oeis_a111181.a x = (27 : ℤ) := by
  refine ⟨462, by norm_num, ?_⟩
  have hnP : Nat.nth Nat.Prime (462 - 1) = 3271 := nth_val (462 - 1) 3271 (by norm_num) (by simpa using at3271)
  have hnQ : Nat.nth Nat.Prime 462 = 3299 := nth_val 462 3299 (by norm_num) (by simpa using at3299)
  rw [a_sub 462 3271 3299 hnP hnQ]
  rw [at464, at463]
  norm_num

private theorem w28 : ∃ x : ℕ, 1 ≤ x ∧ OMA.S_oeis_a111181.a (x + 1) - OMA.S_oeis_a111181.a x = (28 : ℤ) := by
  refine ⟨429, by norm_num, ?_⟩
  have hnP : Nat.nth Nat.Prime (429 - 1) = 2971 := nth_val (429 - 1) 2971 (by norm_num) (by simpa using at2971)
  have hnQ : Nat.nth Nat.Prime 429 = 2999 := nth_val 429 2999 (by norm_num) (by simpa using at2999)
  rw [a_sub 429 2971 2999 hnP hnQ]
  rw [at431, at430]
  norm_num

private theorem w29 : ∃ x : ℕ, 1 ≤ x ∧ OMA.S_oeis_a111181.a (x + 1) - OMA.S_oeis_a111181.a x = (29 : ℤ) := by
  refine ⟨708, by norm_num, ?_⟩
  have hnP : Nat.nth Nat.Prime (708 - 1) = 5351 := nth_val (708 - 1) 5351 (by norm_num) (by simpa using at5351)
  have hnQ : Nat.nth Nat.Prime 708 = 5381 := nth_val 708 5381 (by norm_num) (by simpa using at5381)
  rw [a_sub 708 5351 5381 hnP hnQ]
  rw [at710, at709]
  norm_num

private theorem w30 : ∃ x : ℕ, 1 ≤ x ∧ OMA.S_oeis_a111181.a (x + 1) - OMA.S_oeis_a111181.a x = (30 : ℤ) := by
  refine ⟨590, by norm_num, ?_⟩
  have hnP : Nat.nth Nat.Prime (590 - 1) = 4297 := nth_val (590 - 1) 4297 (by norm_num) (by simpa using at4297)
  have hnQ : Nat.nth Nat.Prime 590 = 4327 := nth_val 590 4327 (by norm_num) (by simpa using at4327)
  rw [a_sub 590 4297 4327 hnP hnQ]
  rw [at592, at591]
  norm_num

private theorem w31 : ∃ x : ℕ, 1 ≤ x ∧ OMA.S_oeis_a111181.a (x + 1) - OMA.S_oeis_a111181.a x = (31 : ℤ) := by
  refine ⟨738, by norm_num, ?_⟩
  have hnP : Nat.nth Nat.Prime (738 - 1) = 5591 := nth_val (738 - 1) 5591 (by norm_num) (by simpa using at5591)
  have hnQ : Nat.nth Nat.Prime 738 = 5623 := nth_val 738 5623 (by norm_num) (by simpa using at5623)
  rw [a_sub 738 5591 5623 hnP hnQ]
  rw [at740, at739]
  norm_num

private theorem finite (k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ 31) :
    ∃ x : ℕ, 1 ≤ x ∧ OMA.S_oeis_a111181.a (x + 1) - OMA.S_oeis_a111181.a x = (k : ℤ) := by
  interval_cases k
  · exact w1
  · exact w2
  · exact w3
  · exact w4
  · exact w5
  · exact w6
  · exact w7
  · exact w8
  · exact w9
  · exact w10
  · exact w11
  · exact w12
  · exact w13
  · exact w14
  · exact w15
  · exact w16
  · exact w17
  · exact w18
  · exact w19
  · exact w20
  · exact w21
  · exact w22
  · exact w23
  · exact w24
  · exact w25
  · exact w26
  · exact w27
  · exact w28
  · exact w29
  · exact w30
  · exact w31

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a111181.main := by
  intro h1 h2 k hk
  by_cases h : k ≤ 31
  · exact finite k hk h
  · by_cases he : Even k
    · exact h1 k (by omega) he
    · exact h2 k (by omega) he

end OMA.R_oeis_a111181_R1
