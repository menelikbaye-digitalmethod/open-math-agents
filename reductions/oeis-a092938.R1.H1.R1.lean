import OMAReductions.R_oeis_a092938_R1
import Mathlib

/-!
# Prime midpoints in the class 1 modulo 6

The small-window lemma checks every admissible integer through 9781. Table 4 of
Oliveira e Silva, Herzog and Pardi records 9781 as the maximum smaller prime in a
minimal Goldbach partition up to 4 · 10^18 (doi:10.1090/S0025-5718-2013-02787-1).
H1 isolates the finite portion covered by their computation. H2 isolates the
unbounded case in which the endpoint 3 does not work. In that case a proper
partition is equivalent to a symmetric pair of primes in the midpoint's
residue class, as shown below.
-/

namespace OMA.R_oeis_a092938_R1_H1_R1

def H1 : Prop :=
  ∀ q : ℕ, q.Prime → q % 6 = 1 → 9781 < q → q ≤ 2 * 10^18 →
    ∃ p ≤ 9781, p.Prime ∧ (2 * q - p).Prime

def H2 : Prop :=
  ∀ k : ℕ, 2 * 10^18 < 6*k+1 → (6*k+1).Prime → ¬ (12*k-1).Prime →
    ∃ d : ℕ, 0 < d ∧ d < k ∧ (6*(k-d)+1).Prime ∧ (6*(k+d)+1).Prime

/-- Every integer congruent to one modulo six in this window admits a Goldbach
representation of its double whose smaller prime is at most 151. -/
lemma finite_window {q : ℕ} (lo : 7 ≤ q) (hi : q ≤ 9781) (res : q % 6 = 1) :
    ∃ p ≤ 151, p.Prime ∧ p < q ∧ (2 * q - p).Prime := by
  -- All prime factors needed for trial division below 140² divide this product.
  let modulus : ℕ := 10014646650599190067509233131649940057366334653200433090
  have small_divides : ∀ d : Fin 140, d.val.Prime → d.val ∣ modulus := by
    dsimp only [modulus]
    decide +kernel
  let trial (n : ℕ) : Bool :=
    if n < 140 then decide n.Prime else decide (n.gcd modulus = 1)
  have trial_sound {n : ℕ} (cap : n < 19600) (ok : trial n = true) : n.Prime := by
    by_cases small : n < 140
    · simpa only [trial, if_pos small, decide_eq_true_eq] using ok
    have cop : n.gcd modulus = 1 := by
      simpa only [trial, if_neg small, decide_eq_true_eq] using ok
    by_contra composite
    have prime := Nat.minFac_prime (show n ≠ 1 by omega)
    have sq := Nat.minFac_sq_le_self (show 0 < n by omega) composite
    have below : n.minFac < 140 := by
      by_contra! high
      have lower := Nat.mul_le_mul high high
      rw [pow_two] at sq
      omega
    have dvd := Nat.dvd_gcd (Nat.minFac_dvd n) (small_divides ⟨n.minFac, below⟩ prime)
    rw [cop] at dvd
    exact prime.not_dvd_one dvd
  let witnesses : List ℕ := [3, 7, 13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139, 151]
  have witnesses_ok : ∀ p ∈ witnesses, p.Prime ∧ p ≤ 151 := by
    dsimp only [witnesses]
    decide +kernel
  let test (x : ℕ) : Bool := witnesses.any fun p => decide (p < x) && trial (2 * x - p)
  have batch : ∀ j : Fin 51, ∀ i : Fin 32, test (6 * (32 * j.val + i.val) + 7) = true := by
    dsimp only [test, witnesses, trial, modulus]
    decide +kernel
  let k := (q - 7) / 6
  have kl : k < 1630 := by dsimp only [k]; omega
  have index : 6 * k + 7 = q := by dsimp only [k]; omega
  have cert := batch ⟨k / 32, by omega⟩ ⟨k % 32, Nat.mod_lt _ (by decide)⟩
  change test (6 * (32 * (k / 32) + k % 32) + 7) = true at cert
  rw [show 32 * (k / 32) + k % 32 = k by omega, index] at cert
  obtain ⟨p, hp, good⟩ := List.any_eq_true.mp cert
  simp only [Bool.and_eq_true, decide_eq_true_eq] at good
  obtain ⟨pr, up⟩ := witnesses_ok p hp
  exact ⟨p, up, pr, good.1, trial_sound (by omega) good.2⟩

/-- When the endpoint 3 fails, a proper partition is exactly a symmetric pair
in the residue class 1 modulo 6. -/
lemma symmetric_pair_iff (k : ℕ) (hk : 1 ≤ k) (h3 : ¬ (12*k-1).Prime) :
    (∃ p : ℕ, p.Prime ∧ p < 6*k+1 ∧ (2*(6*k+1)-p).Prime) ↔
    (∃ d : ℕ, 0 < d ∧ d < k ∧ (6*(k-d)+1).Prime ∧ (6*(k+d)+1).Prime) := by
  constructor
  · rintro ⟨p,hp,hp_lt,hr⟩
    have hp2 := hp.two_le
    have hr_gt : 6*k+1 < 2*(6*k+1)-p := by omega
    have odd : ¬ 2 ∣ p := by
      intro h
      rcases hp.eq_one_or_self_of_dvd 2 h with h | h
      · omega
      · have hd : 2 ∣ 2*(6*k+1)-p := by omega
        rcases hr.eq_one_or_self_of_dvd 2 hd with h | h <;> omega
    have hnot3 : ¬ 3 ∣ p := by
      intro h
      rcases hp.eq_one_or_self_of_dvd 3 h with h | h
      · omega
      · exact h3 (by simpa only [show 2*(6*k+1)-p = 12*k-1 by omega] using hr)
    have hres : p%6 = 1 := by
      by_contra hn
      have h5 : p % 6 = 5 := by
        have h2mod := Nat.mod_mod_of_dvd p (by decide : 2 ∣ 6)
        have h3mod := Nat.mod_mod_of_dvd p (by decide : 3 ∣ 6)
        have hlt := Nat.mod_lt p (by decide : 0 < 6)
        rw [Nat.dvd_iff_mod_eq_zero] at odd hnot3
        interval_cases h : p % 6 <;> simp_all
      have hd : 3 ∣ 2*(6*k+1)-p := by
        refine ⟨4*k-2*(p/6)-1,?_⟩
        omega
      rcases hr.eq_one_or_self_of_dvd 3 hd with h | h <;> omega
    refine ⟨k - p/6,by omega,by omega,?_,?_⟩
    · rwa [show 6*(k-(k-p/6))+1 = p by omega]
    · rwa [show 6*(k+(k-p/6))+1 = 2*(6*k+1)-p by omega]
  · rintro ⟨d,hpos,hd,hp,hr⟩
    refine ⟨6*(k-d)+1,hp,by omega,?_⟩
    rwa [show 2*(6*k+1)-(6*(k-d)+1) = 6*(k+d)+1 by omega]

theorem main : H1 → H2 → OMA.R_oeis_a092938_R1.H1 := by
  intro hmid htail q hq h6
  have lower : 7 ≤ q := by have := hq.two_le; omega
  by_cases small : q ≤ 9781
  · obtain ⟨p,_,hp,hlt,hr⟩ := finite_window lower small h6
    exact ⟨p,hp,hlt,hr⟩
  by_cases mid : q ≤ 2*10^18
  · obtain ⟨p,hp,hprime,hr⟩ := hmid q hq h6 (by omega) mid
    exact ⟨p,hprime,by omega,hr⟩
  let k := q/6
  have hk : 1 ≤ k := by dsimp [k]; omega
  have hform : 6*k+1 = q := by dsimp [k]; omega
  have hlarge : 2*10^18 < 6*k+1 := by omega
  have hcenter : (6*k+1).Prime := hform.symm ▸ hq
  rw [← hform]
  by_cases edge : (12*k-1).Prime
  · exact ⟨3,by decide,by omega,by rwa [show 2*(6*k+1)-3 = 12*k-1 by omega]⟩
  · exact (symmetric_pair_iff k hk edge).mpr (htail k hlarge hcenter edge)

end OMA.R_oeis_a092938_R1_H1_R1
