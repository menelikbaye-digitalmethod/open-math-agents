import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H3_R3

/-!
Cancel the twelve forced primes from the six-prime stripped equation.
The residual constant has one factor of three. The binary source accounts for
it, and every other residual prime is 1 modulo 3. The smallest remaining prime
is at least 463 by finite factor checking and descent. In the all-large branch
we remove the binary source, leaving only a pure abundance estimate.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H3_R3_H3_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H3_R3 (binary_source)


theorem strip {a : ℕ} {Q : Finset ℕ} (hF : ({5,11,23,29,31,43,47,61,71,127,283,367} : Finset ℕ) ⊆ Q)
    (balance : (2^a+1)*8192*(∏ p ∈ Q, (p+1)) = 2^(a+1)*6561*(∏ p ∈ Q,p)) :
    (2^a+1)*2^48*(∏ p ∈ Q \ ({5,11,23,29,31,43,47,61,71,127,283,367} : Finset ℕ), (p+1)) =
      2^(a+1)*(141472367660109 : ℕ)*(∏ p ∈ Q \ ({5,11,23,29,31,43,47,61,71,127,283,367} : Finset ℕ),p) := by
  rw [← Finset.prod_sdiff (f := fun p : ℕ => p+1) hF,
      ← Finset.prod_sdiff (f := fun p : ℕ => p) hF] at balance
  have hnum : (∏ p ∈ ({5,11,23,29,31,43,47,61,71,127,283,367} : Finset ℕ), (p+1)) = 209222891263481610240 := by decide
  have hden : (∏ p ∈ ({5,11,23,29,31,43,47,61,71,127,283,367} : Finset ℕ), p) = 131298853914391128295 := by decide
  rw [hnum,hden] at balance
  nlinarith only [balance]

theorem large {a : ℕ} {R : Finset ℕ} (primes : ∀ p ∈ R, p.Prime)
    (balance : (2^a+1)*2^48*(∏ p ∈ R,(p+1)) = 2^(a+1)*(141472367660109 : ℕ)*(∏ p ∈ R,p)) :
    ∀ p ∈ R, 192 ≤ p := by
  intro p hp
  have hX := Finset.mul_prod_erase R (fun p => p+1) hp
  have hY := Finset.mul_prod_erase R (fun p => p) hp
  have hle : (∏ q ∈ R.erase p, q) ≤ (∏ q ∈ R.erase p, (q+1)) :=
    Finset.prod_le_prod' (s := R.erase p) fun q _ => (show q ≤ q+1 from Nat.le_succ q)
  have hpos : 0 < ∏ q ∈ R.erase p, q :=
    Finset.prod_pos fun q hq => (primes q (Finset.mem_of_mem_erase hq)).pos
  rw [← hX, ← hY] at balance
  have hbprod : ((2^a+1)*2^48*(p+1))*(∏ q ∈ R.erase p, q) ≤
      (2^a*2*(141472367660109 : ℕ)*p)*(∏ q ∈ R.erase p, q) := by
    calc
      _ ≤ ((2^a+1)*2^48*(p+1))*(∏ q ∈ R.erase p, (q+1)) := Nat.mul_le_mul_left _ hle
      _ = _ := by
        simpa only [show 2^(a+1) = 2^a*2 from pow_succ 2 a, Nat.mul_assoc] using balance
  have hb := Nat.le_of_mul_le_mul_right hbprod hpos
  have hcoef : (2^a*2^48)*(p+1) ≤ 2^a*(2*(141472367660109 : ℕ)*p) := by
    calc
      _ ≤ ((2^a+1)*2^48)*(p+1) := Nat.mul_le_mul_right _
        (Nat.mul_le_mul_right _ (Nat.le_succ _))
      _ ≤ _ := by simpa only [Nat.mul_assoc] using hb
  have hfinal := Nat.le_of_mul_le_mul_left
    (by simpa only [Nat.mul_assoc] using hcoef :
      2^a*(2^48*(p+1)) ≤ 2^a*(2*(141472367660109 : ℕ)*p)) (by positivity)
  norm_num at hfinal
  omega

theorem three_budget {a : ℕ} {R : Finset ℕ} (even : 2 ∣ a)
    (primes : ∀ p ∈ R, p.Prime)
    (balance : (2^a+1)*2^48*(∏ p ∈ R,(p+1)) = 2^(a+1)*(141472367660109 : ℕ)*(∏ p ∈ R,p)) :
    ∑ p ∈ R, (p+1).factorization 3 = 1 := by
  have hp0 (p : ℕ) (hp : p ∈ R) : p ≠ 0 := (primes p hp).ne_zero
  have hps0 (p : ℕ) (_ : p ∈ R) : p+1 ≠ 0 := by omega
  have hP0 := Finset.prod_ne_zero_iff.mpr hp0
  have hX0 := Finset.prod_ne_zero_iff.mpr hps0
  have hz (p : ℕ) (hp : p ∈ R) : p.factorization 3 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd fun hd => by
      have e := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (primes p hp)).mp hd
      have := large primes balance p hp
      omega
  have hsumz : ∑ p ∈ R, p.factorization 3 = 0 := Finset.sum_eq_zero hz
  have htwo (k : ℕ) : (2^k).factorization 3 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd
      (fun hd => (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hd))
  have hbinary : (2^a+1).factorization 3 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    obtain ⟨k, rfl⟩ := even
    have hpow (j : ℕ) : 4^j % 3 = 1 := by
      induction j with
      | zero => decide
      | succ j hj =>
        rw [pow_succ, Nat.mul_mod, hj]
    rw [pow_mul]
    change ¬3 ∣ 4^k + 1
    intro hd
    have hm := Nat.mod_eq_zero_of_dvd hd
    rw [Nat.add_mod, hpow k] at hm
    contradiction
  have hres : (141472367660109 : ℕ).factorization 3 = 1 := by
    change (3*47157455886703 : ℕ).factorization 3 = 1
    rw [Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_three,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬3 ∣ 47157455886703)]
  have h := congrArg (fun x : ℕ => x.factorization 3) balance
  change ((2^a+1)*2^48*(∏ p ∈ R,(p+1))).factorization 3 =
    (2^(a+1)*(141472367660109 : ℕ)*(∏ p ∈ R,p)).factorization 3 at h
  rw [Nat.factorization_mul (Nat.mul_ne_zero (by positivity) (by decide)) hX0, Nat.factorization_mul (Nat.mul_ne_zero (pow_ne_zero _ (by decide)) (by decide)) hP0,
      Nat.factorization_mul (by positivity : 2^a+1 ≠ 0) (by decide : 2^48 ≠ 0),
      Nat.factorization_mul (pow_ne_zero (a+1) (by decide : (2:ℕ) ≠ 0)) (by decide : (141472367660109 : ℕ) ≠ 0)] at h
  simpa only [Finsupp.add_apply, hbinary, htwo, hres,
    Nat.factorization_prod_apply hps0, Nat.factorization_prod_apply hp0, hsumz,
    Nat.zero_add, Nat.add_zero] using h

private theorem prime_mem_of_dvd_prod {c : ℕ} (hc : c.Prime) {T : Finset ℕ}
    (primeT : ∀ p ∈ T, p.Prime) (hd : c ∣ ∏ p ∈ T,p) : c ∈ T := by
  revert hd
  induction T using Finset.induction_on with
  | empty => simp [hc.not_dvd_one]
  | @insert p T hp ih =>
    rw [Finset.prod_insert hp]
    intro h
    rcases (Nat.Prime.dvd_mul hc).mp h with hd | hd
    · exact Finset.mem_insert.mpr (Or.inl
        ((Nat.prime_dvd_prime_iff_eq hc (primeT p (Finset.mem_insert_self _ _))).mp hd))
    · exact Finset.mem_insert_of_mem (ih (fun q hq => primeT q (Finset.mem_insert_of_mem hq)) hd)

private theorem factor_in_residual {a c : ℕ} {R : Finset ℕ}
    (primes : ∀ p ∈ R, p.Prime)
    (balance : (2^a+1)*2^48*(∏ p ∈ R,(p+1)) = 2^(a+1)*(141472367660109 : ℕ)*(∏ p ∈ R,p))
    (hc : c.Prime) (hc2 : c ≠ 2)
    (hd : c ∣ (2^a+1)*2^48*(∏ p ∈ R,(p+1))) :
    c ∣ (141472367660109 : ℕ) ∨ c ∈ R := by
  rw [balance] at hd
  rcases (Nat.Prime.dvd_mul hc).mp hd with h | h
  · rcases (Nat.Prime.dvd_mul hc).mp h with h | h
    · exact False.elim (hc2 ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp
        (hc.dvd_of_dvd_pow h)))
    · exact Or.inl h
  · exact Or.inr (prime_mem_of_dvd_prod hc primes h)

private theorem find_smaller :
    ∀ p : Fin 463, 192 ≤ p.val → p.val.Prime → p.val % 3 ≠ 2 →
      ∃ c ∈ (p.val+1).primeFactors, c < p.val ∧ c ≠ 2 ∧ ¬c ∣ (141472367660109 : ℕ) := by
  decide +kernel

theorem minimum {a : ℕ} {R : Finset ℕ} (even : 128 ∣ a)
    (primes : ∀ p ∈ R, p.Prime)
    (balance : (2^a+1)*2^48*(∏ p ∈ R,(p+1)) = 2^(a+1)*(141472367660109 : ℕ)*(∏ p ∈ R,p))
    {s : ℕ} (hs : s.Prime) (hsd : s ∣ 2^a+1) (hsm : s % 3 = 2) (hsl : 11777 ≤ s) :
    s ∈ R ∧ (s+1).factorization 3 = 1 ∧
      ∀ p ∈ R, 463 ≤ p ∧ (p ≠ s → p % 3 = 1) := by
  have hsR : s ∈ R := by
    rcases factor_in_residual primes balance hs (by omega) ((hsd.mul_right _).mul_right _) with h | h
    · have hprod : (141472367660109 : ℕ) = 3 * 29 * 43 * 47 * 61 * 127 * 283 * 367 := by decide
      rw [hprod] at h
      simp only [Nat.Prime.dvd_mul hs] at h
      have impossible {d : ℕ} (hd : 0 < d) (hlt : d < s) : ¬s ∣ d :=
        Nat.not_dvd_of_pos_of_lt hd hlt
      rcases h with ((((((h|h)|h)|h)|h)|h)|h)|h <;>
        exact False.elim (impossible (by decide) (by omega) h)
    · exact h
  have hsum := three_budget ((by decide : 2 ∣ 128).trans even) primes balance
  have hsv : 0 < (s+1).factorization 3 :=
    Nat.prime_three.factorization_pos_of_dvd (by omega) (by omega)
  have heq := Finset.sum_erase_add R (fun p => (p+1).factorization 3) hsR
  have hs1 : (s+1).factorization 3 = 1 := by omega
  have hzero : ∑ p ∈ R.erase s, (p+1).factorization 3 = 0 := by omega
  have hmod (p : ℕ) (hp : p ∈ R) (hps : p ≠ s) : p % 3 = 1 := by
    have hno3 : p % 3 ≠ 0 := by
      intro h
      have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h
      have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (primes p hp)).mp hd
      have := large primes balance p hp
      omega
    have hno2 : p % 3 ≠ 2 := by
      intro h
      have hpos := Nat.prime_three.factorization_pos_of_dvd (show p+1 ≠ 0 by omega)
        (show 3 ∣ p+1 by omega)
      have hle := Finset.single_le_sum (f := fun p => (p+1).factorization 3)
        (fun _ _ => Nat.zero_le _) (Finset.mem_erase.mpr ⟨hps,hp⟩)
      omega
    omega
  refine ⟨hsR, hs1, ?_⟩
  intro p hp
  refine ⟨?_, hmod p hp⟩
  induction p using Nat.strong_induction_on with
  | h p ih =>
    by_contra! hlt
    have hps : p ≠ s := by omega
    obtain ⟨c,hc,hcp,hc2,hnot⟩ := find_smaller ⟨p,hlt⟩
      (large primes balance p hp) (primes p hp) (by change p % 3 ≠ 2; have := hmod p hp hps; omega)
    have hcprime := Nat.prime_of_mem_primeFactors hc
    have hcd := Nat.dvd_of_mem_primeFactors hc
    have hpd : c ∣ (2^a+1)*2^48*(∏ q ∈ R,(q+1)) :=
      (hcd.trans (Finset.dvd_prod_of_mem (fun q => q+1) hp)).mul_left _
    rcases factor_in_residual primes balance hcprime hc2 hpd with h | h
    · exact hnot h
    · have := ih c hcp h
      omega

theorem remove_source {a s X Y : ℕ} (ha : 128 ≤ a) (hs : 11777 ≤ s)
    (hmod : s % 3 = 2) (hd : s ∣ 2^a+1)
    (H : (2^a+1)*281474976710656*((s+1)*X) = 2^(a+1)*141472367660109*(s*Y)) :
    X ∣ 2^(a+1)*47157455886703*Y ∧ 1005*Y ≤ 1000*X := by
  obtain ⟨k,hk⟩ := hd
  obtain ⟨u,hu⟩ : 3 ∣ s+1 := by omega
  have product : (3*s)*(k*281474976710656*u*X) = (3*s)*(2^(a+1)*47157455886703*Y) := by
    calc
      _ = (s*k)*281474976710656*((3*u)*X) := by ring
      _ = 2^(a+1)*141472367660109*(s*Y) := by rw [← hk, ← hu, H]
      _ = _ := by ring
  have cancel := Nat.eq_of_mul_eq_mul_left (show 0 < 3*s by omega) product
  constructor
  · exact ⟨k*281474976710656*u, by rw [← cancel]; ring⟩
  · have hx : 65536 ≤ 2^a :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (show 16 ≤ a by omega)
    have coefficient :
        1005*((2^a+1)*281474976710656*(s+1)) ≤ 1000*(2^a*2*141472367660109*s) := by
      obtain ⟨x,hx'⟩ := Nat.exists_eq_add_of_le hx
      obtain ⟨y,hy'⟩ := Nat.exists_eq_add_of_le hs
      rw [hx',hy']
      nlinarith only [Nat.zero_le x,Nat.zero_le y,Nat.zero_le (x*y)]
    have exact_balance : (2^a+1)*281474976710656*(s+1)*X = (2^a*2*141472367660109*s)*Y := by
      rw [pow_succ] at H
      simpa only [Nat.mul_assoc] using H
    have h : ((2^a+1)*281474976710656*(s+1))*(1005*Y) ≤ ((2^a+1)*281474976710656*(s+1))*(1000*X) :=
      calc
        _ = (1005*((2^a+1)*281474976710656*(s+1)))*Y := by ring
        _ ≤ (1000*(2^a*2*141472367660109*s))*Y := Nat.mul_le_mul_right _ coefficient
        _ = 1000*((2^a+1)*281474976710656*(s+1)*X) := by rw [exact_balance]; ring
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_left h (by positivity)


/-- Abundance bound when the non-source primes are all at least 4096. -/
def H1 : Prop :=
  ∀ (b : ℕ) (T : Finset ℕ),
    (∀ p ∈ T, p.Prime ∧ 4096 ≤ p ∧ p % 3 = 1) →
    (∏ p ∈ T, (p+1)) ∣ 2^b*47157455886703*(∏ p ∈ T,p) →
    1000*(∏ p ∈ T, (p+1)) < 1005*(∏ p ∈ T,p)

/-- Exponent bound when the smallest residual prime is less than 4096. -/
def H2 : Prop := ∃ A : ℕ, ∀ a : ℕ,
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      a % (2 * d) ≠ d) →
    (∀ d ∈ ({4, 16} : Finset ℕ), a % (2 * d) ≠ d) →
    (∀ d ∈ ({6, 15, 17, 19, 21, 41, 107, 113, 159, 166, 173, 178, 194, 200, 202, 206, 213, 214,
        218, 226, 227, 232, 233, 237, 239, 241, 248, 253, 254, 263, 267, 274, 278, 279, 283, 293,
        296, 298, 299, 301, 305, 309, 326, 327, 329, 331, 337, 341, 344, 365, 367, 373, 381, 382,
        386, 394, 395, 397, 398} : Finset ℕ),
      a % (2 * d) ≠ d) →
    1000^6 < a →
    (∀ d ∈ ({419, 421, 446, 454, 458, 461, 466, 499, 502, 509, 526, 536, 538, 541, 542, 554, 557, 562, 569, 577, 586, 607, 614, 617, 622, 626, 641, 659, 661, 662, 674, 683, 698, 712, 718, 727, 746, 751, 758, 766, 769, 773, 776, 778, 787, 794, 797, 807, 808, 809, 813, 818, 821, 823, 824, 838, 856, 862, 866, 877, 878, 881, 883, 887, 898, 904, 911, 914, 922, 933, 934, 937, 941, 947, 967, 971, 974, 977, 997, 998} : Finset ℕ), a % (2*d) ≠ d) →
    128 ∣ a →
    ∀ (R : Finset ℕ) (s : ℕ),
      s ∈ R → s ∣ 2^a+1 → s % 3 = 2 → 11777 ≤ s →
      (s+1).factorization 3 = 1 →
      (∀ p ∈ R, p.Prime ∧ 463 ≤ p ∧ (p ≠ s → p % 3 = 1)) →
      (2^a+1)*2^48*(∏ p ∈ R, (p+1)) = 2^(a+1)*(141472367660109 : ℕ)*(∏ p ∈ R,p) →
      (∃ p ∈ R, 463 ≤ p ∧ p < 4096 ∧ ∀ q ∈ R, p ≤ q) →
      a ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H3_R3.H3 := by
  rintro upper ⟨A, hA⟩
  refine ⟨A, ?_⟩
  intro n hperfect unique he old₁ old₂ old₃ _ lower sieve even twelve
  let a := padicValNat 2 n
  have hn0 := hperfect.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hp := Nat.prime_of_mem_primeFactors hr
    have pos := hp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have upper : ¬2 ≤ n.factorization r := fun h =>
      hr3 ((unique r).mp ⟨hp,hr2,(hp.pow_dvd_iff_le_factorization hn0).mpr h⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,h3n,hn0⟩
  obtain ⟨hP,E⟩ := kernel_balance_one hperfect h3pf (by decide) hs
  rw [he, Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({3} : Finset ℕ))
  obtain ⟨advance,_,_,_,_,_,from3,_⟩ := facts hP
    (prime_dvd_prime_pow (e:=11) (by decide : Nat.Prime 3)) E
  have fixed := E1052Strip.forced_fixed advance from3
  have stripped := E1052Strip.strip_eleven fixed E
  let Q := P \ ({7,17,67,83,331,661} : Finset ℕ)
  have hT : ({5,11,23,29,31,43,47,61,71,127,283,367} : Finset ℕ) ⊆ Q := by
    intro p hp
    have hdiv := twelve p hp
    have hdisj : ∀ x ∈ ({5,11,23,29,31,43,47,61,71,127,283,367} : Finset ℕ), x.Prime ∧ x ≠ 2 ∧ x ≠ 3 ∧
        x ∉ ({7,17,67,83,331,661} : Finset ℕ) := by decide +kernel
    obtain ⟨hpprime, hp2, hp3, hpexcl⟩ := hdisj p hp
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_erase.mpr
      ⟨hp2, Nat.mem_primeFactors.mpr ⟨hpprime,hdiv,hn0⟩⟩, by simpa using hp3⟩, hpexcl⟩
  let R := Q \ ({5,11,23,29,31,43,47,61,71,127,283,367} : Finset ℕ)
  have hR : ∀ p ∈ R, p.Prime := fun p hp => (hP p (mem_sdiff.mp (mem_sdiff.mp hp).1).1).1
  have balance := strip hT stripped
  obtain ⟨s, hs, hsd, hsm, hsl⟩ := binary_source even (show 0 < a by omega)
  obtain ⟨hsR, hsv, hcert⟩ := minimum even hR balance hs hsd hsm hsl
  have cert (p : ℕ) (hp : p ∈ R) : p.Prime ∧ 463 ≤ p ∧ (p ≠ s → p % 3 = 1) := ⟨hR p hp, hcert p hp⟩
  by_cases hbig : ∀ p ∈ R, 4096 ≤ p
  · exfalso
    let T := R.erase s
    have hX := Finset.mul_prod_erase R (fun p => p+1) hsR
    have hY := Finset.mul_prod_erase R (fun p => p) hsR
    rw [← hX, ← hY] at balance
    have ha : 128 ≤ a := by dsimp [a]; omega
    obtain ⟨hdvd, habund⟩ := remove_source ha hsl hsm hsd balance
    have hpT (p : ℕ) (hp : p ∈ T) : p.Prime ∧ 4096 ≤ p ∧ p % 3 = 1 := by
      obtain ⟨hne, hpR⟩ := mem_erase.mp hp
      exact ⟨hR p hpR, hbig p hpR, (hcert p hpR).2 hne⟩
    exact (not_lt_of_ge habund) (upper (a+1) T hpT hdvd)

  · push Not at hbig
    obtain ⟨p, hp, hlt⟩ := hbig
    let q := R.min' ⟨p,hp⟩
    have hq : q ∈ R := R.min'_mem _
    have hmin : ∀ r ∈ R, q ≤ r := fun r hr => R.min'_le r hr
    exact hA a old₁ old₂ old₃ lower sieve even R s hsR hsd hsm hsl hsv cert balance
      ⟨q,hq,(hcert q hq).1,(hmin p hp).trans_lt hlt,hmin⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H3_R3_H3_R1
