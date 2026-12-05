import OMAReductions.R_oeis_a342916_R1
import Mathlib

/-! # Finite support tests for the nonsquarefree Dedekind-psi conjecture

For a proposed finite set S of odd prime factors, put R=∏p∈S p,
B=∏p∈S (p+1), u=B%R and j=B/R. The divisibility n+1∣ψ(n) with
nonsquarefree n implies 0<u, u∣j and n=R*K for K=j/u. The two
children ask whether this K has a prime divisor outside S. They separate
supports containing 3 from those with least prime at least 5.

At least 1243 retained primes p have p+1 coprime to R. In the first
child they avoid 2 modulo 3. In both cases 2^1214 divides R*K+1.
For r=|S|, the canonical value must also satisfy R*K≤(r²)^(2^r).
The lower rank follows from four integer product comparisons using only trial
divisors 2, 3, 5, 7, 11. Above each cutoff the normalized weight is
at most one. To bound the size, order the support and compare the product over each proper
prefix with its rational target. Its deficiency bounds the next prime,
and iterating this step gives the displayed ceiling.

Thomas Ordowski posed the divisibility question in OEIS A001615 in 2017.
OEIS A342916 records the conjecture and PR 66986 settles prime powers.
Solé and Planat studied extremal Dedekind-psi products (arXiv:1011.1825,
Proposition 1). @whiteshade15 identified the necessary divisibility of
the shifted-prime product in desk note 496764.
-/

namespace OMA.R_oeis_a342916_R1_H2_R1

namespace DedekindSupport

open OMA.S_oeis_a342916

theorem split_rad {n : ℕ} (hn : n ≠ 0) :
    n = (∏ p ∈ n.primeFactors, p ^ (n.factorization p - 1)) *
      (∏ p ∈ n.primeFactors, p) := by
  calc
    n = ∏ p ∈ n.primeFactors, p ^ n.factorization p := Nat.prod_primeFactors_pow_factorization hn
    _ = ∏ p ∈ n.primeFactors, (p ^ (n.factorization p - 1)) * p := by
      apply Finset.prod_congr rfl
      intro p hp
      have pos := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn
        (Nat.dvd_of_mem_primeFactors hp)
      rw [← pow_succ, Nat.sub_add_cancel pos]
    _ = _ := Finset.prod_mul_distrib

theorem dvd_shifts_iff {n : ℕ} (hn : n ≠ 0) :
    n+1 ∣ psi n ↔ n+1 ∣ ∏ p ∈ n.primeFactors, (p+1) := by
  let K := ∏ p ∈ n.primeFactors, p ^ (n.factorization p - 1)
  have hK : K ∣ n := ⟨_, split_rad hn⟩
  have cop : Nat.Coprime (n+1) K := Nat.Coprime.of_dvd_right hK (by simp)
  unfold psi
  rw [Finset.prod_mul_distrib]
  exact ⟨fun h => cop.dvd_of_dvd_mul_left h, fun h => dvd_mul_of_dvd_right h _⟩

theorem dvd_shifts {n : ℕ} (hn : n ≠ 0) (hd : n+1 ∣ psi n) :
    n+1 ∣ ∏ p ∈ n.primeFactors, (p+1) := (dvd_shifts_iff hn).mp hd

theorem repeated_prime {n : ℕ} (hn : n ≠ 0) (hs : ¬ Squarefree n) :
    ∃ p ∈ n.primeFactors, p ∣ (∏ q ∈ n.primeFactors, q ^ (n.factorization q - 1)) := by
  rw [Nat.squarefree_iff_factorization_le_one hn] at hs
  push Not at hs
  obtain ⟨p, hp⟩ := hs
  have mem : p ∈ n.primeFactors := by
    change p ∈ n.factorization.support
    exact Finsupp.mem_support_iff.mpr (by omega)
  refine ⟨p, mem, dvd_trans ?_ (Finset.dvd_prod_of_mem _ mem)⟩
  exact dvd_pow_self p (by omega)

theorem repeat_rad_le {n m : ℕ} (hn : n ≠ 0) (hs : ¬ Squarefree n)
    (lo : ∀ p ∈ n.primeFactors, m ≤ p) : m*(∏ p ∈ n.primeFactors,p) ≤ n := by
  obtain ⟨p, hp, hd⟩ := repeated_prime hn hs
  have nz : (∏ q ∈ n.primeFactors, q ^ (n.factorization q - 1)) ≠ 0 := by
    intro he
    have ht := split_rad hn
    rw [he, zero_mul] at ht
    exact hn ht
  calc
    _ ≤ (∏ q ∈ n.primeFactors, q^(n.factorization q-1)) * (∏ p ∈ n.primeFactors,p) :=
      Nat.mul_le_mul_right _ ((lo p hp).trans (Nat.le_of_dvd (Nat.pos_of_ne_zero nz) hd))
    _ = n := (split_rad hn).symm

theorem three_rad_le {n : ℕ} (hn : n ≠ 0) (ho : Odd n) (hs : ¬ Squarefree n) :
    3*(∏ p ∈ n.primeFactors,p) ≤ n := by
  apply repeat_rad_le hn hs
  intro p hp
  have prime := Nat.prime_of_mem_primeFactors hp
  have dvd := Nat.dvd_of_mem_primeFactors hp
  have n2 : p ≠ 2 := by
    rintro rfl
    exact ho.not_two_dvd_nat dvd
  have := prime.two_le
  omega

theorem five_rad_le {n : ℕ} (hn : n ≠ 0) (ho : Odd n) (hs : ¬ Squarefree n)
    (h3 : ¬3∣n) : 5*(∏ p ∈ n.primeFactors,p) ≤ n := by
  apply repeat_rad_le hn hs
  intro p hp
  have prime := Nat.prime_of_mem_primeFactors hp
  have dvd := Nat.dvd_of_mem_primeFactors hp
  have n2 : p ≠ 2 := by
    rintro rfl
    exact ho.not_two_dvd_nat dvd
  have n3 : p ≠ 3 := fun h => h3 (h ▸ dvd)
  have n4 : p ≠ 4 := by rintro rfl; exact (by decide : ¬ Nat.Prime 4) prime
  have := prime.two_le
  omega

/-- Removing a factor two from each odd prime shift leaves a total small
enough to absorb the shift 2+1 from the even prime. -/
theorem shrink_odd {s : Finset ℕ} (nonempty : s.Nonempty)
    (lower : ∀ p ∈ s, 3 ≤ p) :
    3*(∏ p ∈ s, (p+1)/2) ≤ 2*(∏ p ∈ s,p) := by
  obtain ⟨q, hq⟩ := nonempty
  have base : 3*((q+1)/2) ≤ 2*q := by have := lower q hq; omega
  have rest : (∏ p ∈ s.erase q, (p+1)/2) ≤ ∏ p ∈ s.erase q, p := by
    apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
    intro p hp
    have := lower p (Finset.mem_of_mem_erase hp)
    omega
  calc
    _ = 3 * (((q+1)/2)*(∏ p ∈ s.erase q, (p+1)/2)) := by
      rw [Finset.mul_prod_erase s (fun p => (p+1)/2) hq]
    _ ≤ 2 * (q*(∏ p ∈ s.erase q, p)) := by
      simpa only [mul_assoc] using Nat.mul_le_mul base rest
    _ = _ := by rw [Finset.mul_prod_erase s (fun p => p) hq]

theorem odd_of_dvd {n : ℕ} (hn : 2 < n) (hd : n+1 ∣ psi n) : Odd n := by
  by_contra h
  have h2 : 2 ∣ n := (Nat.not_odd_iff_even.mp h).two_dvd
  have mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, by omega⟩
  let s := n.primeFactors.erase 2
  have lower (p : ℕ) (hp : p ∈ s) : 3 ≤ p := by
    obtain ⟨hNot, hIn⟩ := Finset.mem_erase.mp hp
    have := (Nat.prime_of_mem_primeFactors hIn).two_le
    omega
  have shift (p : ℕ) (hp : p ∈ s) : p+1 = 2*((p+1)/2) := by
    obtain ⟨hNot, hIn⟩ := Finset.mem_erase.mp hp
    obtain ⟨u, hu⟩ := (Nat.prime_of_mem_primeFactors hIn).odd_of_ne_two hNot
    omega
  have hsrc := dvd_shifts (by omega : n ≠ 0) hd
  have id₁ : 3 * (∏ p ∈ s, (p+1)) = ∏ p ∈ n.primeFactors, (p+1) :=
    Finset.mul_prod_erase _ (fun p : ℕ => p+1) mem
  have id₂ : 2 * (∏ p ∈ s, p) = ∏ p ∈ n.primeFactors, p := Finset.mul_prod_erase _ (fun p : ℕ => p) mem
  have shifted : (∏ p ∈ s, (p+1)) = 2^s.card * (∏ p ∈ s, (p+1)/2) := by
    calc
      _ = ∏ p ∈ s, 2*((p+1)/2) := Finset.prod_congr rfl shift
      _ = _ := by simp [Finset.prod_mul_distrib]
  rw [← id₁, shifted, mul_left_comm] at hsrc
  have cop : Nat.Coprime (n+1) 2 := Nat.Coprime.of_dvd_right h2 (by simp)
  have dsmall := (cop.pow_right s.card).dvd_of_dvd_mul_left hsrc
  have positive : 0 < 3 * (∏ p ∈ s, (p+1)/2) := by
    apply Nat.mul_pos (by decide)
    apply Finset.prod_pos
    intro p hp
    have := lower p hp
    omega
  have ub := Nat.le_of_dvd positive dsmall
  rcases s.eq_empty_or_nonempty with he | he
  · simp [he] at ub
    omega
  · have bound := shrink_odd he lower
    rw [id₂] at bound
    have := Nat.le_of_dvd (by omega : 0<n) n.prod_primeFactors_dvd
    omega

/-- The complete prime-support input for the nonsquarefree registered child. -/
theorem actual_inputs {n : ℕ} (hn : 1 < n) (hs : ¬ Squarefree n) (hd : n+1 ∣ psi n) :
    (∀ p ∈ n.primeFactors, p.Prime ∧ 3≤p ∧ p∣n) ∧
    3*(∏ p ∈ n.primeFactors,p) ≤ n ∧
    (¬3∣n → 5*(∏ p ∈ n.primeFactors,p) ≤ n) ∧
    n+1 ∣ ∏ p ∈ n.primeFactors,(p+1) := by
  have ne2 : n ≠ 2 := by
    rintro rfl
    exact hs Nat.prime_two.prime.squarefree
  have odd := odd_of_dvd (by omega : 2 < n) hd
  have nz : n ≠ 0 := by omega
  refine ⟨fun p hp => ?_, three_rad_le nz odd hs, five_rad_le nz odd hs, dvd_shifts nz hd⟩
  have prime := Nat.prime_of_mem_primeFactors hp
  have div := Nat.dvd_of_mem_primeFactors hp
  have low := prime.two_le
  have ne : p ≠ 2 := by
    rintro rfl
    exact odd.not_two_dvd_nat div
  exact ⟨prime, by omega, div⟩

end DedekindSupport

namespace DedekindBounds

/-- Common factors of n and each shifted support prime may be removed
simultaneously when testing divisibility by n+1. -/
theorem coprime_shifts {n : ℕ} {s : Finset ℕ}
    (h : n+1 ∣ ∏ p ∈ s, (p+1)) :
    n+1 ∣ ∏ p ∈ s, ((p+1) / (p+1).gcd n) := by
  let g := fun p : ℕ => (p+1).gcd n
  let u := fun p : ℕ => (p+1) / g p
  have split : (∏ p ∈ s, (p+1)) = (∏ p ∈ s, g p)*(∏ p ∈ s, u p) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p _
    exact (Nat.mul_div_cancel' (Nat.gcd_dvd_left (p+1) n)).symm
  have cop : (n+1).Coprime (∏ p ∈ s, g p) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro p _
    exact Nat.Coprime.of_dvd_right (Nat.gcd_dvd_right _ _) (by simp)
  exact cop.dvd_of_dvd_mul_left (split ▸ h)

/-- Only the shifted primes coprime to n can increase the Euler product
above n divided by the product of the support. This also applies to any
finite positive set satisfying the indicated divisibility test. -/
theorem pruned_abundance {n : ℕ} {s : Finset ℕ}
    (hs : ∀ p ∈ s, 0 < p) (h : n+1 ∣ ∏ p ∈ s, (p+1)) :
    (n:ℚ) < (∏ p ∈ s, (p:ℚ)) *
      ∏ p ∈ s.filter (fun p => (p+1).Coprime n), (((p:ℚ)+1)/p) := by
  have positive : 0 < ∏ p ∈ s, ((p+1)/(p+1).gcd n) := by
    apply Finset.prod_pos
    intro p _
    exact Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left (p+1) n)) (Nat.gcd_pos_of_pos_left n (by omega))
  have low := Nat.le_of_dvd positive (coprime_shifts h)
  have hlt : (n:ℚ) < ∏ p ∈ s, (↑((p+1)/(p+1).gcd n):ℚ) := by
    exact_mod_cast (show n < ∏ p ∈ s, ((p+1)/(p+1).gcd n) by omega)
  refine hlt.trans_le ?_
  rw [Finset.prod_filter, ←Finset.prod_mul_distrib]
  apply Finset.prod_le_prod (fun _ _ => by positivity)
  intro p hp
  by_cases cp : (p+1).Coprime n
  · rw [if_pos cp, cp.gcd_eq_one, Nat.div_one]
    have pp : (p:ℚ) ≠ 0 := by exact_mod_cast (hs p hp).ne'
    push_cast
    field_simp
    norm_num
  · rw [if_neg cp, mul_one]
    have pg := Nat.gcd_pos_of_pos_left n (by omega : 0 < p+1)
    have gt : 1 < (p+1).gcd n := by
      have one : (p+1).gcd n ≠ 1 := cp
      omega
    exact_mod_cast (show (p+1)/(p+1).gcd n ≤ p from Nat.le_of_lt_succ (Nat.div_lt_self (by omega) gt))

end DedekindBounds

namespace DedekindBounds

/-- Normalize by the ratio at k. Terms above k may be discarded after
normalization and the remaining factors may be enlarged to those of t. -/
theorem product_cutoff (s t : Finset ℕ) (k : ℕ) (hk : 0 < k)
    (hs : ∀ p ∈ s, 0 < p) (ht : ∀ p ∈ t, 0 < p ∧ p ≤ k)
    (cover : ∀ p ∈ s, p < k → p ∈ t) (d : ℚ) (hd : 0 < d) :
    (∏ p ∈ s, ((p:ℚ)+1)/d) ≤ (((k:ℚ)+1)/(k*d))^s.card *
      (∏ p ∈ s, (p:ℚ)) * ∏ p ∈ t, (k:ℚ)*(p+1)/(((k:ℚ)+1)*p) := by
  let z := fun p : ℕ => (k:ℚ)*(p+1)/(((k:ℚ)+1)*p)
  have kpos : 0 < (k:ℚ) := by exact_mod_cast hk
  have zpos (p : ℕ) : 0 ≤ z p := by dsimp [z]; positivity
  have low (p : ℕ) (hp : p ∈ t) : 1 ≤ z p := by
    have pos : 0 < (p:ℚ) := by exact_mod_cast (ht p hp).1
    have bound : (p:ℚ) ≤ k := by exact_mod_cast (ht p hp).2
    dsimp [z]
    apply (le_div_iff₀ (by positivity)).2
    linarith
  have corr : (∏ p ∈ s, if p ∈ t then z p else 1) ≤ ∏ p ∈ t, z p := by
    rw [Finset.prod_ite_mem]
    exact Finset.prod_le_prod_of_subset_of_one_le Finset.inter_subset_right
      (fun p _ => zpos p) (fun p hp _ => low p hp)
  calc
    _ ≤ ∏ p ∈ s, ((((k:ℚ)+1)/(k*d))*(p:ℚ)) * (if p ∈ t then z p else 1) := by
      apply Finset.prod_le_prod (fun _ _ => by positivity)
      intro p hp
      have pp : 0 < (p:ℚ) := by exact_mod_cast hs p hp
      by_cases h : p ∈ t
      · rw [if_pos h]
        dsimp [z]
        apply le_of_eq
        field_simp
      · rw [if_neg h, mul_one]
        have hlarge : k ≤ p := le_of_not_gt (fun hlt => h (cover p hp hlt))
        have hlarge' : (k:ℚ) ≤ p := by exact_mod_cast hlarge
        field_simp
        linarith
    _ = (((k:ℚ)+1)/(k*d))^s.card * (∏ p ∈ s, (p:ℚ)) *
        (∏ p ∈ s, if p ∈ t then z p else 1) := by
      simp only [Finset.prod_mul_distrib, Finset.prod_const]
    _ ≤ _ := mul_le_mul_of_nonneg_left corr (by positivity)

/-- The fifteen odd primes below 59 give a uniform bound on a product
over any finite set of odd primes. -/
theorem prime_product_upper (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ 3 ≤ p)
    (d : ℚ) (hd : 0 < d) :
    (∏ p ∈ s, ((p:ℚ)+1)/d) ≤ (60/(59*d))^s.card *
      (∏ p ∈ s, (p:ℚ)) * (2557868505924318929022120293/1101270230735583197021484375) := by
  let small := (Finset.range 59).filter (fun p => p.Prime ∧ 3 ≤ p)
  have bound := product_cutoff s small 59 (by decide)
    (fun p hp => (hs p hp).1.pos)
    (fun p hp => ⟨(Finset.mem_filter.mp hp).2.1.pos,
      (Finset.mem_range.mp (Finset.mem_filter.mp hp).1).le⟩)
    (fun p hp hlt => Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hs p hp⟩) d hd
  have primes :
      small = {3,5,7,11,13,17,19,23,29,31,37,41,43,47,53} := by decide
  rw [primes] at bound
  norm_num [Finset.prod_insert] at bound
  simpa only [Finset.prod_div_distrib, Finset.prod_const] using bound

end DedekindBounds

namespace DedekindBounds

theorem block_spec {M : Type*} [CommMonoid M] (f : ℕ → M) (d a : ℕ) :
    (fun (f : ℕ → M) => Nat.rec (motive := fun _ => ℕ → M) f (fun d g x => g x * g (x+2^d))) f d a = ∏ i ∈ Finset.Ico a (a+2^d), f i := by
  induction d generalizing a with
  | zero => simp 
  | succ d ih =>
    change (fun (f : ℕ → M) => Nat.rec (motive := fun _ => ℕ → M) f (fun d g x => g x * g (x+2^d))) f d a * (fun (f : ℕ → M) => Nat.rec (motive := fun _ => ℕ → M) f (fun d g x => g x * g (x+2^d))) f d (a+2^d) = _
    rw [ih, ih]
    rw [Finset.prod_Ico_consecutive f (Nat.le_add_right _ _) (Nat.le_add_right _ _)]
    congr 2
    rw [pow_succ]
    omega

theorem wheel_stats (cutoff : ℕ) (mask : ℕ → Bool) (d : ℕ) :
    let t := (Finset.Ico 0 (2^d)).filter (fun p => mask p)
    (fun (f : ℕ → ℕ × ℕ) => Nat.rec (motive := fun _ => ℕ → ℕ × ℕ) f (fun d g x => g x * g (x+2^d))) ((fun (k : ℕ) (f : ℕ → Bool) (p : ℕ) => (if f p then (k*(p+1), (k+1)*p) else 1 : ℕ × ℕ)) cutoff mask) d 0 =
      (∏ p ∈ t, (cutoff*(p+1)), ∏ p ∈ t, ((cutoff+1)*p)) := by
  rw [block_spec, Nat.zero_add]
  dsimp only
  simp only [Finset.prod_ite, Finset.prod_const_one, mul_one]
  rw [prod_mk_prod]

/-- A normalized product bound uses only the admissible factors below one
cutoff. Every possible larger prime contributes at most (cutoff+1)/cutoff. -/
theorem wheel_rank (mask : ℕ → Bool) (d k r b : ℕ) (hk : 0<k) (span : k<2^d)
    (positive : ∀ p, mask p → 0<p ∧ p≤k)
    (check : let z := (fun (f : ℕ → ℕ × ℕ) => Nat.rec (motive := fun _ => ℕ → ℕ × ℕ) f (fun d g x => g x * g (x+2^d))) ((fun (k : ℕ) (f : ℕ → Bool) (p : ℕ) => (if f p then (k*(p+1), (k+1)*p) else 1 : ℕ × ℕ)) k mask) d 0
      (k+1)^r*z.1 < b*k^r*z.2)
    (s : Finset ℕ) (hs : ∀ p ∈ s, 0<p)
    (covers : ∀ p ∈ s, p<k → mask p)
    (mass : (b:ℚ) < ∏ p ∈ s, ((p:ℚ)+1)/p) : (r + 1) ≤ Finset.card s := by
  let t := (Finset.Ico 0 (2^d)).filter (fun p => mask p)
  have ht (p : ℕ) (h : p∈t) := positive p (Finset.mem_filter.mp h).2
  have inside (p : ℕ) (h : p∈s) (lt : p<k) : p∈t :=
    Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.zero_le _,lt.trans span⟩,covers p h lt⟩
  by_contra! too_small
  have kc : (0:ℚ)<k := by exact_mod_cast hk
  have radpos : 0 < ∏ p ∈ s, (p:ℚ) :=
    Finset.prod_pos (fun p h => by exact_mod_cast hs p h)
  have denom : 0 < ∏ p ∈ t, (((k:ℚ)+1)*p) :=
    Finset.prod_pos (fun p h => mul_pos (by positivity) (by exact_mod_cast (ht p h).1))
  have top := product_cutoff s t k hk hs ht inside 1 (by decide)
  simp only [div_one,mul_one] at top
  have cancel : (∏ p ∈ s, ((p:ℚ)+1)/p) ≤
      (((k:ℚ)+1)/k)^s.card * (∏ p ∈ t, (k:ℚ)*(p+1)/((k+1)*p)) := by
    rw [Finset.prod_div_distrib,div_le_iff₀ radpos]
    simpa only [mul_right_comm] using top
  have one : (1:ℚ)≤((k:ℚ)+1)/k := (le_div_iff₀ kc).2 (by linarith)
  have bigger := pow_le_pow_right₀ one (show s.card≤r by omega)
  have corr_nonneg : 0≤∏ p ∈ t, (k:ℚ)*(p+1)/((k+1)*p) :=
    Finset.prod_nonneg (fun _ _ => by positivity)
  have lower := mass.trans_le (cancel.trans (mul_le_mul_of_nonneg_right bigger corr_nonneg))
  rw [Finset.prod_div_distrib,div_pow,div_mul_div_comm] at lower
  rw [lt_div_iff₀ (mul_pos (pow_pos kc _) denom)] at lower
  rw [wheel_stats] at check
  change (k+1)^r*(∏ p ∈ t, (k*(p+1))) < b*k^r*(∏ p ∈ t, ((k+1)*p)) at check
  have upper : (((k:ℚ)+1)^r)*(∏ p ∈ t, (k:ℚ)*(p+1)) <
      (b:ℚ)*(k^r*(∏ p ∈ t, (((k:ℚ)+1)*p))) := by
    exact_mod_cast (by simpa only [mul_assoc] using check :
      (k+1)^r*(∏ p ∈ t,(k*(p+1))) < b*(k^r*(∏ p ∈ t,((k+1)*p))))
  exact upper.asymm lower

theorem wheel_contains {p : ℕ} (prime : p.Prime) (h : 3≤p) :
    p=3 ∨ p=5 ∨ p=7 ∨ p=11 ∨ p.Coprime 2310 := by
  by_cases small : p≤11
  · interval_cases p <;> norm_num at *
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Nat.Coprime.of_dvd_right
      (by decide : 2310 ∣ Nat.factorial 11) (prime.coprime_factorial_of_lt (by omega))))))

end DedekindBounds

namespace DedekindBounds

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem noThreeNoFive_numeric :
    let z := (fun (f : ℕ → ℕ × ℕ) => Nat.rec (motive := fun _ => ℕ → ℕ × ℕ) f (fun d g x => g x * g (x+2^d))) ((fun (k : ℕ) (f : ℕ → Bool) (p : ℕ) => (if f p then (k*(p+1), (k+1)*p) else 1 : ℕ × ℕ)) 1457 (fun p : ℕ => decide (p ≤ 1457 ∧ (7 ≤ p) ∧ (p=3 ∨ p=5 ∨ p=7 ∨ p=11 ∨ p.Coprime 2310)))) 11 0
    (1457+1)^1242*z.1 < 7*1457^1242*z.2 := by
  decide +kernel

theorem rank_NoThreeNoFive (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ 7 ≤ p)
    (mass : (7:ℚ) < ∏ p ∈ s, ((p:ℚ)+1)/p) : 1243 ≤ s.card := by
  apply wheel_rank (fun p : ℕ => decide (p ≤ 1457 ∧ (7 ≤ p) ∧ (p=3 ∨ p=5 ∨ p=7 ∨ p=11 ∨ p.Coprime 2310))) 11 1457 1242 7 (by decide) (by decide) ?_ noThreeNoFive_numeric s
    (fun p h => (hs p h).1.pos) ?_ mass
  · intro p h
    simp only [decide_eq_true_eq] at h
    obtain ⟨bound,cl,_⟩ := h
    exact ⟨by omega,bound⟩
  · intro p hp lt
    obtain ⟨prime,lo⟩ := hs p hp
    simp only [decide_eq_true_eq]
    exact ⟨lt.le,lo,wheel_contains prime (by omega)⟩

end DedekindBounds

namespace DedekindBounds

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem noThreeWithFive_numeric :
    let z := (fun (f : ℕ → ℕ × ℕ) => Nat.rec (motive := fun _ => ℕ → ℕ × ℕ) f (fun d g x => g x * g (x+2^d))) ((fun (k : ℕ) (f : ℕ → Bool) (p : ℕ) => (if f p then (k*(p+1), (k+1)*p) else 1 : ℕ × ℕ)) 2797 (fun p : ℕ => decide (p ≤ 2797 ∧ (5 ≤ p ∧ p%5 ≠ 4) ∧ (p=3 ∨ p=5 ∨ p=7 ∨ p=11 ∨ p.Coprime 2310)))) 12 0
    (2797+1)^1242*z.1 < 5*2797^1242*z.2 := by
  decide +kernel

theorem rank_NoThreeWithFive (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ 5 ≤ p ∧ p%5 ≠ 4)
    (mass : (5:ℚ) < ∏ p ∈ s, ((p:ℚ)+1)/p) : 1243 ≤ s.card := by
  apply wheel_rank (fun p : ℕ => decide (p ≤ 2797 ∧ (5 ≤ p ∧ p%5 ≠ 4) ∧ (p=3 ∨ p=5 ∨ p=7 ∨ p=11 ∨ p.Coprime 2310))) 12 2797 1242 5 (by decide) (by decide) ?_ noThreeWithFive_numeric s
    (fun p h => (hs p h).1.pos) ?_ mass
  · intro p h
    simp only [decide_eq_true_eq] at h
    obtain ⟨bound,cl,_⟩ := h
    exact ⟨by omega,bound⟩
  · intro p hp lt
    obtain ⟨prime,⟨lo,res⟩⟩ := hs p hp
    simp only [decide_eq_true_eq]
    exact ⟨lt.le,⟨lo,res⟩,wheel_contains prime (by omega)⟩

end DedekindBounds

namespace DedekindBounds

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem threeNoSeven_numeric :
    let z := (fun (f : ℕ → ℕ × ℕ) => Nat.rec (motive := fun _ => ℕ → ℕ × ℕ) f (fun d g x => g x * g (x+2^d))) ((fun (k : ℕ) (f : ℕ → Bool) (p : ℕ) => (if f p then (k*(p+1), (k+1)*p) else 1 : ℕ × ℕ)) 5404 (fun p : ℕ => decide (p ≤ 5404 ∧ (3 ≤ p ∧ p%3 ≠ 2 ∧ p≠7) ∧ (p=3 ∨ p=5 ∨ p=7 ∨ p=11 ∨ p.Coprime 2310)))) 13 0
    (5404+1)^1242*z.1 < 3*5404^1242*z.2 := by
  decide +kernel

theorem rank_ThreeNoSeven (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ 3 ≤ p ∧ p%3 ≠ 2 ∧ p≠7)
    (mass : (3:ℚ) < ∏ p ∈ s, ((p:ℚ)+1)/p) : 1243 ≤ s.card := by
  apply wheel_rank (fun p : ℕ => decide (p ≤ 5404 ∧ (3 ≤ p ∧ p%3 ≠ 2 ∧ p≠7) ∧ (p=3 ∨ p=5 ∨ p=7 ∨ p=11 ∨ p.Coprime 2310))) 13 5404 1242 3 (by decide) (by decide) ?_ threeNoSeven_numeric s
    (fun p h => (hs p h).1.pos) ?_ mass
  · intro p h
    simp only [decide_eq_true_eq] at h
    obtain ⟨bound,cl,_⟩ := h
    exact ⟨by omega,bound⟩
  · intro p hp lt
    obtain ⟨prime,⟨lo,res,skip⟩⟩ := hs p hp
    simp only [decide_eq_true_eq]
    exact ⟨lt.le,⟨lo,res,skip⟩,wheel_contains prime (by omega)⟩

end DedekindBounds

namespace DedekindBounds

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem threeWithSeven_numeric :
    let z := (fun (f : ℕ → ℕ × ℕ) => Nat.rec (motive := fun _ => ℕ → ℕ × ℕ) f (fun d g x => g x * g (x+2^d))) ((fun (k : ℕ) (f : ℕ → Bool) (p : ℕ) => (if f p then (k*(p+1), (k+1)*p) else 1 : ℕ × ℕ)) 5312 (fun p : ℕ => decide (p ≤ 5312 ∧ (3 ≤ p ∧ p%3 ≠ 2 ∧ p%7 ≠ 6) ∧ (p=3 ∨ p=5 ∨ p=7 ∨ p=11 ∨ p.Coprime 2310)))) 13 0
    (5312+1)^1242*z.1 < 3*5312^1242*z.2 := by
  decide +kernel

theorem rank_ThreeWithSeven (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ 3 ≤ p ∧ p%3 ≠ 2 ∧ p%7 ≠ 6)
    (mass : (3:ℚ) < ∏ p ∈ s, ((p:ℚ)+1)/p) : 1243 ≤ s.card := by
  apply wheel_rank (fun p : ℕ => decide (p ≤ 5312 ∧ (3 ≤ p ∧ p%3 ≠ 2 ∧ p%7 ≠ 6) ∧ (p=3 ∨ p=5 ∨ p=7 ∨ p=11 ∨ p.Coprime 2310))) 13 5312 1242 3 (by decide) (by decide) ?_ threeWithSeven_numeric s
    (fun p h => (hs p h).1.pos) ?_ mass
  · intro p h
    simp only [decide_eq_true_eq] at h
    obtain ⟨bound,cl,_⟩ := h
    exact ⟨by omega,bound⟩
  · intro p hp lt
    obtain ⟨prime,⟨lo,res,skip⟩⟩ := hs p hp
    simp only [decide_eq_true_eq]
    exact ⟨lt.le,⟨lo,res,skip⟩,wheel_contains prime (by omega)⟩

end DedekindBounds

namespace DedekindBounds

/-- A prime dividing n excludes the residue −1 from the pruned support. -/
theorem wheel_not_dvd_shift {n p q : ℕ} (hp : (p+1).Coprime n) (hq : q.Prime)
    (hqn : q ∣ n) : ¬q ∣ p+1 :=
  fun h => hq.not_dvd_one (hp.gcd_eq_one ▸ Nat.dvd_gcd h hqn)

/-- The four product bounds control the number of support primes whose
successors are coprime to n. The lower bound r can be chosen independently
of the four-case reduction. -/
theorem wheel_pruned_rank {r n : ℕ} (hn : 1 < n) (hns : ¬Squarefree n)
    (hd : n+1 ∣ OMA.S_oeis_a342916.psi n)
    (cap7 : ∀ t : Finset ℕ, (∀ p ∈ t, p.Prime ∧ 7 ≤ p) →
      (7:ℚ) < ∏ p ∈ t, ((p:ℚ)+1)/p → r ≤ t.card)
    (cap5 : ∀ t : Finset ℕ, (∀ p ∈ t, p.Prime ∧ 5 ≤ p ∧ p%5 ≠ 4) →
      (5:ℚ) < ∏ p ∈ t, ((p:ℚ)+1)/p → r ≤ t.card)
    (cap3no7 : ∀ t : Finset ℕ, (∀ p ∈ t, p.Prime ∧ 3 ≤ p ∧ p%3 ≠ 2 ∧ p ≠ 7) →
      (3:ℚ) < ∏ p ∈ t, ((p:ℚ)+1)/p → r ≤ t.card)
    (cap3with7 : ∀ t : Finset ℕ, (∀ p ∈ t, p.Prime ∧ 3 ≤ p ∧ p%3 ≠ 2 ∧ p%7 ≠ 6) →
      (3:ℚ) < ∏ p ∈ t, ((p:ℚ)+1)/p → r ≤ t.card) :
    r ≤ (n.primeFactors.filter (fun p => (p+1).Coprime n)).card := by
  obtain ⟨members, size3, size5, shifts⟩ := DedekindSupport.actual_inputs hn hns hd
  let T := n.primeFactors.filter (fun p => (p+1).Coprime n)
  have mem {p : ℕ} (hp : p ∈ T) : p ∈ n.primeFactors := (Finset.mem_filter.mp hp).1
  have cp {p : ℕ} (hp : p ∈ T) : (p+1).Coprime n := (Finset.mem_filter.mp hp).2
  have prune := pruned_abundance (fun p hp => (members p hp).1.pos) shifts
  change (n:ℚ) < (∏ p ∈ n.primeFactors, (p:ℚ))*(∏ p ∈ T, ((p:ℚ)+1)/p) at prune
  have mass (b : ℕ) (h : b*(∏ p ∈ n.primeFactors, p) ≤ n) :
      (b:ℚ) < ∏ p ∈ T, ((p:ℚ)+1)/p := by
    have q : (↑(b*(∏ p ∈ n.primeFactors, p):ℕ):ℚ) ≤ (n:ℚ) := by exact_mod_cast h
    push_cast at q
    have high := q.trans_lt prune
    rw [mul_comm (b:ℚ)] at high
    by_contra! small
    exact high.not_ge (mul_le_mul_of_nonneg_left small (Finset.prod_nonneg (fun _ _ => by positivity)))
  change r ≤ T.card
  by_cases h3 : 3 ∣ n
  · have avoid3 {p : ℕ} (hp : p ∈ T) : p%3 ≠ 2 := by
      have no := wheel_not_dvd_shift (cp hp) Nat.prime_three h3
      omega
    by_cases h7 : 7 ∣ n
    · refine cap3with7 T ?_ (mass 3 size3)
      intro p hp
      have pm := members p (mem hp)
      have no := wheel_not_dvd_shift (cp hp) (by decide : Nat.Prime 7) h7
      exact ⟨pm.1, pm.2.1, avoid3 hp, by omega⟩
    · refine cap3no7 T ?_ (mass 3 size3)
      intro p hp
      have pm := members p (mem hp)
      exact ⟨pm.1, pm.2.1, avoid3 hp, fun eq => h7 (eq ▸ pm.2.2)⟩
  · have low5 {p : ℕ} (hp : p ∈ n.primeFactors) : 5 ≤ p := by
      obtain ⟨prime, low, divides⟩ := members p hp
      have ne3 : p ≠ 3 := fun eq => h3 (eq ▸ divides)
      have ne4 : p ≠ 4 := by rintro rfl; exact (by decide : ¬Nat.Prime 4) prime
      omega
    by_cases h5 : 5 ∣ n
    · refine cap5 T ?_ (mass 5 (size5 h3))
      intro p hp
      have no := wheel_not_dvd_shift (cp hp) (by decide : Nat.Prime 5) h5
      exact ⟨(members p (mem hp)).1, low5 (mem hp), by omega⟩
    · have low7 {p : ℕ} (hp : p ∈ n.primeFactors) : 7 ≤ p := by
        obtain ⟨prime, _, divides⟩ := members p hp
        have lo := low5 hp
        have ne5 : p ≠ 5 := fun eq => h5 (eq ▸ divides)
        have ne6 : p ≠ 6 := by rintro rfl; exact (by decide : ¬Nat.Prime 6) prime
        omega
      have size7 : 7*(∏ p ∈ n.primeFactors, p) ≤ n :=
        DedekindSupport.repeat_rad_le (n := n) (by omega) hns (fun _ hp => low7 hp)
      refine cap7 T ?_ (mass 7 size7)
      exact fun p hp => ⟨(members p (mem hp)).1, low7 (mem hp)⟩

end DedekindBounds

namespace DedekindBounds

theorem wheel_1243 {n : ℕ} (hn : 1<n) (hs : ¬ Squarefree n)
    (hit : n+1 ∣ OMA.S_oeis_a342916.psi n) :
    1243 ≤ (n.primeFactors.filter (fun p => (p+1).Coprime n)).card :=
  wheel_pruned_rank hn hs hit rank_NoThreeNoFive rank_NoThreeWithFive
    rank_ThreeNoSeven rank_ThreeWithSeven

end DedekindBounds

namespace DedekindBounds

/-- Remove the powers of two occurring in a product according to the
two-adic valuation of its divisor. -/
theorem remove_twos {x y r : ℕ} (hx : 0 < x) (h : x ∣ 2^r*y) :
    x ∣ 2^(x.factorization 2)*y := by
  let u := x / 2^(x.factorization 2)
  have cop : u.Coprime (2^r) := (Nat.coprime_ordCompl Nat.prime_two hx.ne').symm.pow_right _
  have du : u ∣ x := Nat.ordCompl_dvd x 2
  have dy : u ∣ y := cop.dvd_of_dvd_mul_left (du.trans h)
  have eqn : 2^(x.factorization 2)*u = x := Nat.ordProj_mul_ordCompl_eq_self x 2
  calc
    x = 2^(x.factorization 2)*u := eqn.symm
    _ ∣ 2^(x.factorization 2)*y := Nat.mul_dvd_mul_left _ dy

/-- A known lower bound on the support cardinality forces a two-adic
congruence, with a single explicit rational inequality as certificate. -/
theorem twos_of_rank (n : ℕ) (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ 3 ≤ p)
    (hsize : 3*(∏ p ∈ s, p) ≤ n) (hd : n+1 ∣ ∏ p ∈ s, (p+1))
    (r w : ℕ) (rank : r ≤ s.card)
    (small : (2:ℚ)^w*((30/59:ℚ)^r*
      (2557868505924318929022120293/1101270230735583197021484375)) < 3) :
    2^(w+1) ∣ n+1 := by
  let R := ∏ p ∈ s, p
  let B := ∏ p ∈ s, (p+1)
  let C := ∏ p ∈ s, ((p+1)/2)
  let K : ℚ := 2557868505924318929022120293/1101270230735583197021484375
  have kpos : 0 < K := by norm_num [K]
  have hr : 0 < R := Finset.prod_pos (fun p hp => (hs p hp).1.pos)
  have hrQ : 0 < (R:ℚ) := by exact_mod_cast hr
  have cast_R : (∏ p ∈ s, (p:ℚ)) = (R:ℚ) := by simp [R]
  have hterm (p : ℕ) (hp : p ∈ s) : 2*((p+1)/2) = p+1 := by
    have hp' := hs p hp
    have modtwo := Nat.odd_iff.mp (hp'.1.odd_of_ne_two (by omega))
    omega
  have positiveC : 0 < C := Finset.prod_pos (fun p hp => by have := hs p hp; omega)
  have split : 2^s.card*C = B := by
    calc
      _ = ∏ p ∈ s, 2*((p+1)/2) := by simp [C, Finset.prod_mul_distrib]
      _ = B := Finset.prod_congr rfl hterm
  have cast_C : (∏ p ∈ s, ((p:ℚ)+1)/2) = (C:ℚ) := by
    simp only [C, Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro p hp
    have e : (2:ℚ)*(((p+1)/2:ℕ):ℚ) = (p:ℚ)+1 := by exact_mod_cast hterm p hp
    linarith
  by_contra hnot
  let e := (n+1).factorization 2
  have smallE : e ≤ w := by
    by_contra! h
    exact hnot ((pow_dvd_pow 2 (by omega : w+1≤e)).trans (Nat.ordProj_dvd (n+1) 2))
  have de : n+1 ∣ 2^e*C := remove_twos (r := s.card) (Nat.succ_pos _) (by rwa [split])
  have dc : n+1 ∣ 2^w*C := de.trans (Nat.mul_dvd_mul (pow_dvd_pow 2 smallE) (dvd_refl C))
  have lower : 3*R < 2^w*C := lt_of_lt_of_le (Nat.lt_succ_of_le hsize)
    (Nat.le_of_dvd (Nat.mul_pos (by positivity) positiveC) dc)
  have lowerQ : 3*(R:ℚ) < 2^w*(C:ℚ) := by exact_mod_cast lower
  have ub := prime_product_upper s hs 2 (by decide)
  rw [cast_C, cast_R, show (60/(59*2):ℚ) = 30/59 by norm_num] at ub
  have cardPow : (30/59:ℚ)^s.card ≤ (30/59:ℚ)^r :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) rank
  have steps : (C:ℚ) ≤ ((30/59:ℚ)^r*K)*R :=
    calc
      _ ≤ (30/59:ℚ)^s.card*(R:ℚ)*K := ub
      _ ≤ (30/59:ℚ)^r*(R:ℚ)*K :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cardPow hrQ.le) kpos.le
      _ = _ := by ring
  have scaled := mul_le_mul_of_nonneg_left steps (by positivity : 0 ≤ (2:ℚ)^w)
  rw [← mul_assoc] at scaled
  exact (not_lt_of_ge scaled) (lt_trans (mul_lt_mul_of_pos_right small hrQ) lowerQ)
end DedekindBounds

namespace DedekindBounds

set_option maxRecDepth 8192 in
/-- The support rank 1243 forces at least 1214 powers of two in n+1. -/
theorem twos_of_rank1243 (n : ℕ) (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ 3 ≤ p)
    (hsize : 3*(∏ p ∈ s, p) ≤ n) (hd : n+1 ∣ ∏ p ∈ s, (p+1))
    (rank : 1243 ≤ s.card) : 2^1214 ∣ n+1 := by
  have small : (2:ℚ)^1213*((30/59:ℚ)^1243*
      (2557868505924318929022120293/1101270230735583197021484375)) < 3 := by
    rw [div_pow, div_mul_div_comm, ← mul_div_assoc]
    apply (div_lt_iff₀ (by positivity)).2
    exact_mod_cast (by decide +kernel :
      (2:ℕ)^1213*(30^1243*2557868505924318929022120293) <
        3*(59^1243*1101270230735583197021484375))
  have out := twos_of_rank n s hs hsize hd 1243 1213 rank small
  rw [show (1213+1:ℕ) = 1214 from rfl] at out
  exact out

end DedekindBounds

namespace DedekindBounds

/-- The ratio of shifted to unshifted products of distinct odd integers ≥3
is at most the square root of one plus the number of factors. -/
theorem odd_product_square (s : Finset ℕ) (hs : ∀ p ∈ s, 3≤p ∧ Odd p) :
    (∏ p ∈ s, ((p:ℚ)+1)/p)^2 ≤ (s.card:ℚ)+1 := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s lt ih =>
    have na : a∉s := fun h => (lt_irrefl a) (lt a h)
    have sa (p : ℕ) (hp : p∈s) : 3≤p ∧ Odd p := hs p (Finset.mem_insert_of_mem hp)
    have ha := hs a (Finset.mem_insert_self a s)
    have map : Set.MapsTo (fun x : ℕ => x/2) (s : Set ℕ) (Finset.Icc 1 ((a-3)/2) : Finset ℕ) := by
      intro x hx
      have lower := (sa x hx).1
      have ⟨u,hu⟩ := (sa x hx).2
      have ⟨v,hv⟩ := ha.2
      have upper := lt x hx
      change x/2 ∈ Finset.Icc 1 ((a-3)/2)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have inj : (s : Set ℕ).InjOn (fun x : ℕ => x/2) := by
      intro x hx y hy h
      obtain ⟨u,hu⟩ := (sa x hx).2
      obtain ⟨v,hv⟩ := (sa y hy).2
      dsimp only at h
      omega
    have size := Finset.card_le_card_of_injOn (fun x : ℕ => x/2) map inj
    rw [Nat.card_Icc] at size
    have nn : 2*s.card+3 ≤ a := by omega
    have scale : 2*(s.card:ℚ)+3 ≤ a := by exact_mod_cast nn
    have pos : (0:ℚ)<a := by linarith
    have pos' : (0:ℚ)<a-1 := by linarith
    have ratio : (((a:ℚ)+1)/a)^2 ≤ (a+1)/(a-1) := by
      rw [div_pow,div_le_div_iff₀ (sq_pos_of_pos pos) pos']
      nlinarith
    have next : (((a:ℚ)+1)/(a-1))*(s.card+1) ≤ s.card+2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ pos']
      linarith
    rw [Finset.prod_insert na, mul_pow, Finset.card_insert_of_notMem na, Nat.cast_add_one]
    calc
      _ ≤ (((a:ℚ)+1)/(a-1))*(s.card+1) := mul_le_mul ratio (ih sa) (sq_nonneg _) (by positivity)
      _ ≤ _ := by linarith

/-- If B=t(n+1), with kernel index K=n/rad(n), the necessary strict inequality
tK < B/rad(n) forces at least (tK)^2 distinct prime factors. -/
theorem quotient_card {s : Finset ℕ} {t K : ℕ} (hs : ∀ p ∈ s, 3≤p ∧ Odd p)
    (abundant : ((t*K:ℕ):ℚ) < ∏ p ∈ s, ((p:ℚ)+1)/p) :
    (t*K)^2 ≤ s.card := by
  have hpos : 0 ≤ ((t*K:ℕ):ℚ) := by positivity
  have squarelt := pow_lt_pow_left₀ abundant hpos (by decide : (2:ℕ) ≠ 0)
  have bound := squarelt.trans_le (odd_product_square s hs)
  have hcast : (((t*K)^2 : ℕ):ℚ) < ((s.card+1:ℕ):ℚ) := by simpa using bound
  exact Nat.le_of_lt_succ (by exact_mod_cast hcast)

end DedekindBounds

namespace DedekindSearch

/-- Removing one unit from each factor reduces the product by at most the
sum of the individually removed fractions. This integer version only uses
a lower bound q for the elements of the list. -/
theorem tail_gap (q : ℕ) (xs : List ℕ) (lo : ∀ x ∈ xs, q≤x) :
    (q+1)*(xs.map (·+1)).prod ≤
      (q+1)*xs.prod + xs.length*(xs.map (·+1)).prod := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := lo a (by simp)
    have ht := ih (fun x hx => lo x (List.mem_cons_of_mem _ hx))
    have main := Nat.mul_le_mul_left a ht
    have step := Nat.mul_le_mul_right (xs.map (·+1)).prod (show q+1≤a+1 by omega)
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    nlinarith [Nat.zero_le (xs.length*(xs.map (·+1)).prod)]

theorem shifted_gt (q : ℕ) (xs : List ℕ) :
    (q::xs).prod < ((q::xs).map (·+1)).prod := by
  have aux (ys : List ℕ) : ys.prod ≤ (ys.map (·+1)).prod := by
    induction ys with
    | nil => simp
    | cons a ys ih =>
      simpa only [List.map_cons, List.prod_cons] using
        Nat.mul_le_mul (Nat.le_succ a) ih
  have positive (ys : List ℕ) : 0 < (ys.map (·+1)).prod := by
    induction ys with
    | nil => simp
    | cons a ys ih => simp [ih]
  simp only [List.map_cons, List.prod_cons]
  nlinarith [Nat.mul_le_mul_left q (aux xs), positive xs]

/-- A proper prefix has abundance strictly below J. The next prime is bounded
by the remaining number of factors and the integer deficit J*R−B. Here R and
B denote the prefix product and its shifted product. -/
theorem next_factor {R B J t q : ℕ} (xs : List ℕ) (rr : 0<R) (tt : 0<t) (tj : t<J)
    (lo : ∀ x ∈ xs, q≤x)
    (eqn : B*((q::xs).map (·+1)).prod = J*R*(q::xs).prod+t) :
    B<J*R ∧ (q+1)*(J*R-B) < (q::xs).length*(J*R) := by
  let U := (q::xs).prod
  let V := ((q::xs).map (·+1)).prod
  let m := (q::xs).length
  have less : U<V := shifted_gt q xs
  have eq' : B*V = J*R*U+t := eqn
  have base : t<J*R := lt_of_lt_of_le tj (Nat.le_mul_of_pos_right J rr)
  have deficit : B<J*R := by
    by_contra! h
    have bound := Nat.mul_le_mul_left (J*R) (Nat.succ_le_of_lt less)
    have scale := Nat.mul_le_mul_right V h
    nlinarith
  refine ⟨deficit, ?_⟩
  have loss : (q+1)*V ≤ (q+1)*U+m*V :=
    tail_gap q (q::xs) (fun x hx => (List.mem_cons.mp hx).elim (fun e => by omega) (lo x))
  have a := Nat.mul_le_mul_left (J*R) loss
  have b := Nat.mul_lt_mul_of_pos_left (show J*R*U < B*V by omega) (Nat.zero_lt_succ q)
  have raw : (q+1)*(J*R-B)*V < m*(J*R)*V := by
    have diff := Nat.sub_add_cancel deficit.le
    nlinarith [congrArg (fun n : ℕ => (q+1)*n*V) diff]
  exact Nat.lt_of_mul_lt_mul_right raw

/-- Uniform numeric bound on all factors of a solution, with a prescribed
total rank. One new factor can grow the current scaled product at most by
squaring it. -/
theorem extend_bound {r J t : ℕ} (tj : t < J) (tt : 0 < t) (xs : List ℕ)
    (sorted : xs.Pairwise (· ≤ ·)) (pos : ∀ x ∈ xs, 0 < x) (count : xs.length ≤ r)
    (R B : ℕ) (rr : 0<R) (eqn : B*(xs.map (·+1)).prod = J*R*xs.prod+t) :
    r*J*(R*xs.prod) ≤ (r*J*R)^(2^xs.length) := by
  induction xs generalizing R B with
  | nil => simp
  | cons q xs ih =>
    obtain ⟨lo, rest⟩ := List.pairwise_cons.mp sorted
    have qpos := pos q (by simp)
    have ⟨deficit, bound⟩ := next_factor xs rr tt tj lo eqn
    have inc : q+1 ≤ (q+1)*(J*R-B) := Nat.le_mul_of_pos_right _ (by omega)
    have step : q ≤ r*J*R := by
      calc
        q ≤ q+1 := Nat.le_succ _
        _ ≤ (q+1)*(J*R-B) := inc
        _ ≤ (q::xs).length*(J*R) := bound.le
        _ ≤ r*(J*R) := Nat.mul_le_mul_right _ count
        _ = r*J*R := by ac_rfl
    have eq' : (B*(q+1))*(xs.map (·+1)).prod = J*(R*q)*xs.prod+t := by
      simpa only [List.map_cons, List.prod_cons, Nat.mul_assoc] using eqn
    have tailsize : xs.length ≤ r := by simp at count; omega
    have u := ih rest (fun x h => pos x (List.mem_cons_of_mem _ h)) tailsize
      (R*q) (B*(q+1)) (Nat.mul_pos rr qpos) eq'
    have g : r*J*(R*q) ≤ (r*J*R)^2 := by
      calc
        r*J*(R*q) = (r*J*R)*q := by ac_rfl
        _ ≤ (r*J*R)*(r*J*R) := Nat.mul_le_mul_left _ step
        _ = _ := (sq _).symm
    calc
      r*J*(R*(q::xs).prod) = r*J*((R*q)*xs.prod) := by simp [Nat.mul_assoc]
      _ ≤ (r*J*(R*q))^(2^xs.length) := u
      _ ≤ ((r*J*R)^2)^(2^xs.length) := Nat.pow_le_pow_left g _
      _ = (r*J*R)^(2^(q::xs).length) := by rw [← pow_mul]; simp [pow_succ']

end DedekindSearch

namespace DedekindSearch

/-- A failure of the nonsquarefree Dedekind psi conjecture has a numerical
ceiling depending only on its number of distinct prime factors. In particular
each fixed-rank problem is a finite search over the original integers. -/
theorem registered_rank_bound {n : ℕ} (hn : 1<n) (hs : ¬Squarefree n)
    (hit : n+1 ∣ OMA.S_oeis_a342916.psi n) :
    n ≤ (n.primeFactors.card^2)^(2^n.primeFactors.card) := by
  let s := n.primeFactors
  let r := s.card
  let R := ∏ p ∈ s, p
  let B := ∏ p ∈ s, (p+1)
  let K := ∏ p ∈ s, p^(n.factorization p-1)
  have split : n=K*R := DedekindSupport.split_rad (by omega)
  obtain ⟨members, three, _, shift⟩ := DedekindSupport.actual_inputs hn hs hit
  have pp (p : ℕ) (h : p∈s) : 3≤p ∧ Odd p := by
    have m := members p h
    exact ⟨m.2.1, m.1.odd_of_ne_two (by omega)⟩
  have rr : 0<R := Finset.prod_pos (fun p h => (members p h).1.pos)
  have bb : 0<B := Finset.prod_pos (fun p _ => Nat.zero_lt_succ p)
  obtain ⟨t,ht⟩ := shift
  change B=(n+1)*t at ht
  have tt : 0<t := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at ht; omega
  have klo : 3 ≤ K := by
    apply Nat.le_of_mul_le_mul_right _ rr
    show 3*R ≤ K*R
    exact split ▸ three
  let J := t*K
  have tJ : t<J := by
    change t<t*K
    calc
      t = t*1 := (Nat.mul_one _).symm
      _ < _ := Nat.mul_lt_mul_of_pos_left (by omega) tt
  have heq : B=J*R+t := by rw [ht,split]; dsimp [J]; ring
  have abundant : ((t*K:ℕ):ℚ) < ∏ p ∈ s, ((p:ℚ)+1)/p := by
    rw [Finset.prod_div_distrib]
    have rad : (∏ p ∈ s, (p:ℚ))=(R:ℚ) := by simp [R]
    have numer : (∏ p ∈ s, ((p:ℚ)+1))=(B:ℚ) := by simp [B]
    rw [numer,rad,lt_div_iff₀ (by exact_mod_cast rr)]
    have below : J*R < B := heq ▸ Nat.lt_add_of_pos_right tt
    exact_mod_cast below
  have jsq : J^2 ≤ r := DedekindBounds.quotient_card pp abundant
  have jr : J≤r := by nlinarith [Nat.le_mul_self J]
  have rankpos : 0<r := by omega
  let xs := s.sort (· ≤ ·)
  have sorted : xs.Pairwise (· ≤ ·) := Finset.pairwise_sort s _
  have pos : ∀ x ∈ xs, 0<x := fun x h => (members x ((Finset.mem_sort _).1 h)).1.pos
  have sz : xs.length=r := Finset.length_sort _
  have xv : xs.prod = R := by
    simpa [xs,R] using (List.prod_toFinset id (s.sort_nodup (· ≤ ·))).symm
  have yv : (xs.map (·+1)).prod = B := by
    simpa [xs,B] using (List.prod_toFinset (·+1) (s.sort_nodup (· ≤ ·))).symm
  have rng := extend_bound (r:=r) tJ tt xs sorted pos sz.le 1 1 (by decide)
    (by simpa only [one_mul, mul_one, xv, yv] using heq)
  rw [xv,sz] at rng
  simp only [Nat.one_mul,Nat.mul_one] at rng
  have kj : K≤J := Nat.le_mul_of_pos_left _ tt
  have kbase : K≤r*J := kj.trans (Nat.le_mul_of_pos_left _ rankpos)
  calc
    n = K*R := split
    _ ≤ r*J*R := Nat.mul_le_mul_right R kbase
    _ ≤ (r*J)^(2^r) := rng
    _ ≤ (r^2)^(2^r) := Nat.pow_le_pow_left (by simpa [pow_two] using Nat.mul_le_mul_left r jr) _
end DedekindSearch

namespace DedekindUnique

/-- Given the radical r and the product b of the shifted primes, division
with remainder recovers both multipliers in b=t(r*k+1). -/
theorem recover {b r k : ℕ} (pr : 0<r) (pk : 0<k) (pb : 0<b) (cap : b≤r^2)
    (h : r*k+1 ∣ b) :
    0 < b%r ∧ b%r ∣ b/r ∧ (b/r)/(b%r) = k ∧ b = (b%r)*(r*k+1) := by
  obtain ⟨t,eq⟩ := h
  have pt : 0<t := by
    by_contra! z
    have : t=0 := Nat.eq_zero_of_le_zero z
    simp [this] at eq
    omega
  have few : t < r := by
    by_contra! many
    have rsmall : r ≤ r*k := Nat.le_mul_of_pos_right _ pk
    have large : (r*k+1)*r ≤ b := eq ▸ Nat.mul_le_mul_left _ many
    nlinarith [Nat.mul_le_mul_right r rsmall]
  have expr : b = t+r*(k*t) := by rw [eq]; ring
  have rm : b%r = t := by rw [expr,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt few]
  have qt : b/r = k*t := by rw [expr,Nat.add_mul_div_left _ _ pr,Nat.div_eq_of_lt few,zero_add]
  rw [rm,qt]
  exact ⟨pt,dvd_mul_left _ _,Nat.mul_div_cancel _ pt,by simpa only [Nat.mul_comm t] using eq⟩

/-- Recover n from the mere fact that its radical r divides n, provided the
shift-product b is bounded by r² and divisible by n+1. -/
theorem canonical {b r n : ℕ} (pr : 0<r) (pn : 0<n) (pb : 0<b) (cap : b≤r^2)
    (dr : r∣n) (hit : n+1∣b) :
    0 < b%r ∧ b%r ∣ b/r ∧ (b/r)/(b%r) = n/r ∧ r*((b/r)/(b%r)) = n := by
  have id : r*(n/r)=n := Nat.mul_div_cancel' dr
  have pos : 0<n/r := Nat.div_pos (Nat.le_of_dvd pn dr) pr
  have both := recover pr pos pb cap (show r*(n/r)+1 ∣ b by rwa [id])
  exact ⟨both.1,both.2.1,both.2.2.1,by rw [both.2.2.1,id]⟩

/-- Every odd prime support yields a shift-product at most its radical squared. -/
theorem shifts_le_rad_square {s : Finset ℕ} (hs : ∀p∈s, 2≤p) :
    (∏p∈s,(p+1)) ≤ (∏p∈s,p)^2 := by
  rw [← Finset.prod_pow]
  apply Finset.prod_le_prod'
  intro p hp
  have low := hs p hp
  nlinarith [Nat.mul_le_mul_right p low]

end DedekindUnique

/-- The radical and its shifted product determine one possible excess factor.
When 3 belongs to the proposed support, the retained primes avoid 2 modulo 3. -/
def H1 : Prop :=
  ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ 3 ≤ p) → 3 ∈ s →
    let r := ∏ p ∈ s, p
    let b := ∏ p ∈ s, (p+1)
    let u := b%r
    let j := b/r
    let k := j/u
    1243 ≤ (s.filter (fun p => p%3 ≠ 2 ∧ (p+1).Coprime r)).card →
    u ∣ j → 3 ≤ k → 2^1214 ∣ r*k+1 →
    r*k ≤ (s.card^2)^(2^s.card) →
    ∃ q ∈ k.primeFactors, q ∉ s

/-- For supports whose least prime is at least 5, only the canonical
excess factor from the same Euclidean division can yield a counterexample. -/
def H2 : Prop :=
  ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ 5 ≤ p) →
    let r := ∏ p ∈ s, p
    let b := ∏ p ∈ s, (p+1)
    let u := b%r
    let j := b/r
    let k := j/u
    1243 ≤ (s.filter (fun p => (p+1).Coprime r)).card →
    u ∣ j → 5 ≤ k → 2^1214 ∣ r*k+1 →
    r*k ≤ (s.card^2)^(2^s.card) →
    ∃ q ∈ k.primeFactors, q ∉ s

theorem criterion (first : H1) (second : H2) (n : ℕ) (hn : n ≠ 0)
    (ceiling : n ≤ (n.primeFactors.card^2)^(2^n.primeFactors.card))
    (members : ∀ p ∈ n.primeFactors, 3 ≤ p)
    (rank : 1243 ≤ (n.primeFactors.filter (fun p => (p+1).Coprime n)).card)
    (bits : 2^1214 ∣ n+1)
    (size3 : 3*(∏p∈n.primeFactors,p) ≤ n)
    (size5 : ¬3∣n → 5*(∏p∈n.primeFactors,p) ≤ n)
    (shift : n+1 ∣ ∏p∈n.primeFactors,(p+1)) : False := by
  let s := n.primeFactors
  let r := ∏ p ∈ s, p
  let b := ∏ p ∈ s, (p+1)
  let k := (b/r)/(b%r)
  have dr : r ∣ n := Nat.prod_primeFactors_dvd n
  have posr : 0<r := Finset.prod_pos (fun p mem => (Nat.prime_of_mem_primeFactors mem).pos)
  have posb : 0<b := Finset.prod_pos (fun p _ => Nat.succ_pos p)
  have cap : b≤r^2 := DedekindUnique.shifts_le_rad_square (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
  obtain ⟨_,u,dk,id⟩ := DedekindUnique.canonical posr (Nat.pos_of_ne_zero hn) posb cap dr shift
  change k=n/r at dk
  change r*k=n at id
  have bits' : 2^1214 ∣ r*k+1 := id ▸ bits
  have cap' : r*k ≤ (s.card^2)^(2^s.card) := id ▸ ceiling
  have outside : ¬∃ q ∈ k.primeFactors, q∉s := by
    rintro ⟨q,hq,miss⟩
    rw [dk] at hq
    exact miss (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq,
      (Nat.dvd_of_mem_primeFactors hq).trans (Nat.div_dvd_of_dvd dr),hn⟩)
  have grow {p : ℕ} (cp : (p+1).Coprime n) : (p+1).Coprime r :=
    Nat.Coprime.of_dvd_right dr cp
  have basic (p : ℕ) (hp : p∈s) := Nat.prime_of_mem_primeFactors hp
  by_cases three : 3∣n
  · have fit : 1243 ≤ (s.filter (fun p => p%3 ≠ 2 ∧ (p+1).Coprime r)).card := by
      refine rank.trans (Finset.card_le_card ?_)
      intro p h
      obtain ⟨mem,cp⟩ := Finset.mem_filter.mp h
      have none : ¬3∣p+1 := fun hd => Nat.prime_three.not_dvd_one (cp.gcd_eq_one ▸ Nat.dvd_gcd hd three)
      exact Finset.mem_filter.mpr ⟨mem,by clear * - none; omega,grow cp⟩
    have thr := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,three,hn⟩
    have lo : 3≤k := dk ▸ (Nat.le_div_iff_mul_le posr).mpr size3
    exact outside (first s (fun p hp => ⟨basic p hp,members p hp⟩) thr fit u lo bits' cap')
  · have fit : 1243 ≤ (s.filter (fun p => (p+1).Coprime r)).card := by
      refine rank.trans (Finset.card_le_card ?_)
      intro p h
      obtain ⟨mem,cp⟩ := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨mem,grow cp⟩
    have above (p : ℕ) (hp : p∈s) : p.Prime ∧ 5≤p := by
      have prime := basic p hp
      have low := members p hp
      have not3 : p≠3 := fun eq => three (eq ▸ Nat.dvd_of_mem_primeFactors hp)
      have not4 : p≠4 := by rintro rfl; norm_num at prime
      exact ⟨prime, by clear * - low not3 not4; omega⟩
    have lo : 5≤k := dk ▸ (Nat.le_div_iff_mul_le posr).mpr (size5 three)
    exact outside (second s above fit u lo bits' cap')

theorem main : H1 → H2 → OMA.R_oeis_a342916_R1.H2 := by
  intro first second n hn _ nonsquarefree divides
  obtain ⟨members,size3,size5,shift⟩ := DedekindSupport.actual_inputs hn nonsquarefree divides
  have rank := DedekindBounds.wheel_1243 hn nonsquarefree divides
  have whole := rank.trans (Finset.card_le_card (Finset.filter_subset _ _))
  have bits := DedekindBounds.twos_of_rank1243 n _ (fun p hp => ⟨(members p hp).1,(members p hp).2.1⟩)
    size3 shift whole
  have ceiling := DedekindSearch.registered_rank_bound hn nonsquarefree divides
  exact criterion first second n (Nat.ne_zero_of_lt hn) ceiling (fun p hp => (members p hp).2.1) rank bits size3 size5 shift

end OMA.R_oeis_a342916_R1_H2_R1
