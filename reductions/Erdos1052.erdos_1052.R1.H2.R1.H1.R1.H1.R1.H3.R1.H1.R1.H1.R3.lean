import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1

/-!
# Separate bounds for the contributions from the exponents of 2 and 3

For a prime p greater than 3, factor p+1 and repeat on its prime factors greater than 3.
They are all less than p, so the procedure terminates. Let U count the resulting factors of 2
with multiplicity. The number of factors from 2^a+1 plus the number from 3^e+1 is exactly a+1.

H1 asks for a uniform bound on the count from 2^a+1. H2 asks for a uniform bound on the count
from 3^e+1. Both questions are open. The test on the two exponents and a finite set of primes
is necessary and sufficient for such a unitary perfect number to exist (exponents_realizable).
The two greatest common divisor identities give extra tests on each exponent separately.
Counting a chosen prime instead of terminal twos recovers every simple prime of the number.
Consequently each exponent pair specifies at most one number (determined_by_exponents).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R3

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

namespace ThreeExponentGcd

theorem square_divides_of_exponent {p b e : ℕ} (hp : p.Prime) (odd : Odd p)
    (exp : p ∣ e) (hit : p ∣ b^e+1) : p^2 ∣ b^e+1 := by
  let fact : Fact p.Prime := ⟨hp⟩
  obtain ⟨k,rfl⟩ := exp
  let y := b^k
  have eq : b^(p*k) = y^p := by rw [Nat.mul_comm p k,pow_mul]
  rw [eq] at hit ⊢
  have divides : p ∣ y+1 := by
    have zero := (ZMod.natCast_eq_zero_iff _ p).mpr hit
    push_cast at zero
    rw [ZMod.pow_card] at zero
    exact (ZMod.natCast_eq_zero_iff _ p).mp (by push_cast; exact zero)
  have avoids : ¬ p ∣ y := fun py => hp.not_dvd_one ((Nat.dvd_add_right py).mp divides)
  have lte := padicValNat.pow_add_pow (x:=y) (y:=1) odd divides avoids odd
  rw [one_pow, padicValNat_self] at lte
  apply (padicValNat_dvd_iff_le (by positivity : y^p+1 ≠ 0)).mpr
  rw [lte]
  exact Nat.add_le_add_right (one_le_padicValNat_of_dvd (by positivity) divides) 1

theorem odd_common {n b p : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : ∀ q : ℕ, q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=3) (bm : b ∈ n.primeFactors)
    (hp : p.Prime) (p2 : p ≠ 2) (exp : p ∣ n.factorization b) (hit : p ∣ b^n.factorization b+1) : p=3 := by
  have sq := square_divides_of_exponent hp (hp.odd_of_ne_two p2) exp hit
  have total : b^n.factorization b+1 ∣ 2*n := by
    rw [← prod_eq_two_mul h]
    simpa only [Nat.add_comm 1] using Finset.dvd_prod_of_mem (fun q : ℕ => 1+q^n.factorization q) bm
  exact (only _).mp ⟨hp,p2,(Nat.coprime_two_right.mpr (hp.odd_of_ne_two p2).pow).dvd_of_dvd_mul_left (sq.trans total)⟩

theorem exponent_gcd {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : ∀ q : ℕ, q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=3) :
    let e := n.factorization 3
    Nat.gcd e (3^e+1) = Nat.gcd e 2 := by
  let e := n.factorization 3
  have hp : Nat.Prime 3 := by decide
  have threesq := ((only 3).mpr rfl).2.2
  have threed := (dvd_pow_self 3 (by decide : 2 ≠ 0)).trans threesq
  have bm := Nat.mem_primeFactors.mpr ⟨hp,threed,h.2.ne'⟩
  have ep : 0 < e := hp.factorization_pos_of_dvd h.2.ne' threed
  have twoOnly {p : ℕ} (prime : p.Prime) (pe : p ∣ e) (ps : p ∣ 3^e+1) : p=2 := by
    by_contra ne
    have three := odd_common h only bm prime ne pe ps
    have both : 3 ∣ 3^e+1 := three ▸ ps
    exact hp.not_dvd_one ((Nat.dvd_add_right (dvd_pow_self 3 ep.ne')).mp both)
  change Nat.gcd e (3^e+1) = Nat.gcd e 2
  have twoSeed : 2 ∣ 3^e+1 := even_iff_two_dvd.mp ((by decide : Odd (3 : ℕ)).pow.add_one)
  by_cases ev : Even e
  · have modpow : 3^e%4=1 := by
      obtain ⟨m,hm⟩ := ev
      have eq : e=2*m := by omega
      rw [eq,pow_mul]
      simpa only [Nat.ModEq,one_pow,Nat.one_mod] using (show 3^2 ≡ 1 [MOD 4] by decide).pow m
    let c := (3^e+1)/2
    have twice : 3^e+1=2*c := by dsimp [c]; omega
    have oc : Odd c := Nat.odd_iff.mpr (by dsimp [c]; omega)
    have cop : e.Coprime c := Nat.coprime_of_dvd (fun p prime pe pc =>
      oc.not_two_dvd_nat (twoOnly prime pe (pc.trans (twice ▸ dvd_mul_left c 2)) ▸ pc))
    have g : Nat.gcd e (3^e+1) ∣ 2*c := (Nat.gcd_dvd_right e (3^e+1)).trans (dvd_of_eq twice)
    have cp := cop.coprime_dvd_left (Nat.gcd_dvd_left e (3^e+1))
    have d2 := cp.dvd_of_dvd_mul_right g
    exact Nat.dvd_antisymm (Nat.dvd_gcd (Nat.gcd_dvd_left ..) d2)
      (Nat.dvd_gcd (Nat.gcd_dvd_left ..) ((Nat.gcd_dvd_right e 2).trans twoSeed))
  · have odd := Nat.not_even_iff_odd.mp ev
    have cs : e.Coprime (3^e+1) := Nat.coprime_of_dvd (fun p prime pe ps => odd.not_two_dvd_nat (twoOnly prime pe ps ▸ pe))
    exact Eq.trans cs (Eq.symm (show Nat.gcd e 2 = 1 from Nat.coprime_two_right.mpr odd))

end ThreeExponentGcd
namespace ThreeExponentGcd

/-- The common divisor of the binary exponent and its divisor sum in the one-repeated-prime case. -/
theorem binary_gcd {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : ∀ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n ↔ q = 3) :
    let a := n.factorization 2
    Nat.gcd a (2 ^ a + 1) = if Odd a then 3 ^ padicValNat 3 a else 1 := by
  let a := n.factorization 2
  let s := 2 ^ a + 1
  have two := two_dvd_of_isUnitaryPerfect h
  have bm := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two, h.2.ne'⟩
  have ap : 0 < a := Nat.prime_two.factorization_pos_of_dvd h.2.ne' two
  have os : Odd s := (even_iff_two_dvd.mpr (dvd_pow_self 2 ap.ne')).add_one
  have common {p : ℕ} (hp : p.Prime) (pa : p ∣ a) (ps : p ∣ s) : p = 3 :=
    odd_common h only bm hp (fun eq => os.not_two_dvd_nat (eq ▸ ps)) pa ps
  change Nat.gcd a s = if Odd a then 3 ^ padicValNat 3 a else 1
  by_cases oa : Odd a
  · rw [if_pos oa]
    have lte := padicValNat.pow_add_pow (p := 3) (x := 2) (y := 1) (by decide : Odd 3)
      (by decide : 3 ∣ 2 + 1) (by decide : ¬ 3 ∣ 2) oa
    rw [one_pow, show (2 : ℕ) + 1 = 3 from rfl, padicValNat_self] at lte
    let b := 3 ^ a.factorization 3
    let u := a / b
    have ub : u * b = a := (Nat.mul_comm _ _).trans (Nat.ordProj_mul_ordCompl_eq_self a 3)
    have fu : u ∣ a := ⟨b, ub.symm⟩
    have avoid : ¬ 3 ∣ u := Nat.not_dvd_ordCompl Nat.prime_three ap.ne'
    have cop : u.Coprime s := Nat.coprime_of_dvd fun p hp pu ps =>
      avoid (common hp (pu.trans fu) ps ▸ pu)
    have bs : b ∣ s := by
      change 3 ^ a.factorization 3 ∣ 2 ^ a + 1
      rw [Nat.factorization_def a Nat.prime_three]
      exact (padicValNat_dvd_iff_le (by positivity : 2 ^ a + 1 ≠ 0)).mpr (by omega)
    calc
      Nat.gcd a s = Nat.gcd (u * b) s := congrArg (fun k => Nat.gcd k s) ub.symm
      _ = b := Nat.gcd_mul_of_coprime_of_dvd cop bs
      _ = 3 ^ padicValNat 3 a := by simp [b, Nat.factorization_def a Nat.prime_three]
  · rw [if_neg oa]
    have ev := Nat.not_odd_iff_even.mp oa
    obtain ⟨k, hk⟩ := ev
    have ak : a = 2 * k := by omega
    have powmod : 2 ^ a % 3 = 1 := by
      rw [ak, pow_mul]
      simpa only [Nat.ModEq, one_pow, Nat.one_mod] using (show 2 ^ 2 ≡ 1 [MOD 3] by decide).pow k
    have avoid : ¬ 3 ∣ s := by dsimp [s]; omega
    exact Nat.coprime_of_dvd fun p hp pa ps => avoid (common hp pa ps ▸ ps)

end ThreeExponentGcd

namespace ThreeWeight

/-- Choose weights for 2 and 3 and count any selected larger prime each time it occurs. -/
theorem weight_exists (u v : ℕ) (toll : ℕ → ℕ) :
    ∃ W : ℕ → ℕ, W 2 = u ∧ W 3 = v ∧
      (∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x*y) = W x + W y) ∧
      (∀ p : ℕ, p.Prime → 3 < p → W (p+1) + toll p = W p) := by
  classical
  let rule (p : ℕ) (prev : ∀ q : ℕ, q < p → ℕ) : ℕ :=
    if hp : 3 < p then
      u + (∑ q ∈ (p/2+1).primeFactors.attach, (p/2+1).factorization q.val *
        prev q.val (by have hq := Nat.le_of_mem_primeFactors q.property; omega)) + toll p
    else if p = 2 then u else if p = 3 then v else 0
  let weight (p : ℕ) : ℕ := Nat.strongRecOn p rule
  have rec_eq (p : ℕ) : weight p = rule p (fun q _ => weight q) :=
    Nat.strongRecOn_eq rule p
  let W : ℕ → ℕ := fun n => n.factorization.sum fun q k => k * weight q
  have primeValue {p : ℕ} (hp : p.Prime) : W p = weight p := by simp [W, hp.factorization]
  have two : W 2 = u := by
    rw [primeValue Nat.prime_two]
    rw [rec_eq 2]
    norm_num [rule]
  have three : W 3 = v := by
    rw [primeValue Nat.prime_three]
    rw [rec_eq 3]
    norm_num [rule]
  have mul (x y : ℕ) (hx : x ≠ 0) (hy : y ≠ 0) : W (x*y) = W x + W y := by
    dsimp only [W]
    rw [Nat.factorization_mul hx hy]
    exact Finsupp.sum_add_index' (fun q => Nat.zero_mul _) (fun q i j => Nat.add_mul i j _)
  refine ⟨W, two, three, mul, ?_⟩
  intro p hp p3
  have odd := hp.odd_of_ne_two (by omega)
  obtain ⟨r, hr⟩ := odd
  have eq : p+1 = 2*(p/2+1) := by omega
  rw [eq, mul 2 (p/2+1) (by decide) (by omega), two, primeValue hp]
  rw [rec_eq p]
  dsimp only [rule]
  split
  · apply congrArg (fun t : ℕ => u+t+toll p)
    exact (Finset.sum_attach (p/2+1).primeFactors (fun q => (p/2+1).factorization q * weight q)).symm
  · rename_i no
    exact (no p3).elim

end ThreeWeight
namespace ThreeWeight

theorem exact_balance {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    (W toll : ℕ → ℕ) (mul : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x*y) = W x + W y)
    (step : ∀ p : ℕ, p.Prime → 3 < p → W (p+1) + toll p = W p) :
    let a := n.factorization 2
    let e := n.factorization 3
    W (2^a + 1) + W (3^e + 1) = (a+1) * W 2 + e * W 3 +
      ∑ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)), toll p := by
  classical
  have one : W 1 = 0 := by
    have eq := mul 1 1 (by decide) (by decide)
    simp only [Nat.one_mul] at eq
    omega
  have power (b k : ℕ) (hb : b ≠ 0) : W (b^k) = k * W b := by
    induction k with
    | zero => simpa using one
    | succ k ih => rw [pow_succ, mul _ _ (pow_ne_zero _ hb) hb, ih, Nat.succ_mul]
  have product (s : Finset ℕ) (f : ℕ → ℕ) (nonzero : ∀ p ∈ s, f p ≠ 0) :
      W (∏ p ∈ s, f p) = ∑ p ∈ s, W (f p) := by
    induction s using Finset.induction_on with
    | empty => simpa using one
    | @insert p s hp ih =>
      have nz : ∀ q ∈ s, f q ≠ 0 := fun q hq => nonzero q (Finset.mem_insert_of_mem hq)
      rw [Finset.prod_insert hp, Finset.sum_insert hp,
        mul _ _ (nonzero p (Finset.mem_insert_self ..)) (Finset.prod_ne_zero_iff.mpr nz), ih nz]
  have threesq := ((only 3).mpr rfl).2.2
  have three : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_three, (dvd_pow_self 3 (by decide : 2 ≠ 0)).trans threesq, h.2.ne'⟩
  have simple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr r2 r3
    have pr := Nat.prime_of_mem_primeFactors hr
    have pos := pr.factorization_pos_of_dvd h.2.ne' (Nat.dvd_of_mem_primeFactors hr)
    have small : ¬ 2 ≤ n.factorization r := fun big => r3 ((only r).mp
      ⟨pr, r2, (pr.pow_dvd_iff_le_factorization h.2.ne').mpr big⟩)
    omega
  obtain ⟨primes, eq⟩ := kernel_balance_one h three (by decide) simple
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))
  have cancel : (∑ p ∈ P, W p) = (∑ p ∈ P, W (p+1)) + ∑ p ∈ P, toll p := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    have pp := primes p hp
    have n3 : p ≠ 3 := fun e => (Finset.mem_filter.mp hp).2 (Finset.mem_singleton.mpr e)
    exact (step p pp.1 (by have := pp.1.two_le; have := pp.2; omega)).symm
  have nz : ∀ p ∈ P, p ≠ 0 := fun p hp => (primes p hp).1.ne_zero
  have nz' : ∀ p ∈ P, p+1 ≠ 0 := fun _ _ => Nat.succ_ne_zero _
  let a := n.factorization 2
  let e := n.factorization 3
  change (2^a + 1) * (1 + 3^e) * (∏ p ∈ P, (p+1)) =
    2^(a+1) * 3^e * (∏ p ∈ P, p) at eq
  rw [Nat.add_comm 1 (3^e)] at eq
  have result := congrArg W eq
  rw [mul _ _ (by positivity) (Finset.prod_ne_zero_iff.mpr nz'),
    mul _ _ (by positivity) (Finset.prod_ne_zero_iff.mpr nz),
    mul _ _ (by positivity) (by positivity), mul _ _ (by positivity) (by positivity),
    product P (·+1) nz', product P (fun q => q) nz, cancel,
    power 2 (a+1) (by decide), power 3 e (by decide)] at result
  change W (2^a+1) + W (3^e+1) = (a+1)* W 2 + e * W 3 + ∑ p ∈ P, toll p
  omega

end ThreeWeight
namespace ThreeWeight

theorem terminal_balances :
    ∃ U V : ℕ → ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) →
      let a := n.factorization 2
      let e := n.factorization 3
      U (2^a+1) + U (3^e+1) = a+1 ∧ V (2^a+1) + V (3^e+1) = e := by
  obtain ⟨U, u2, u3, um, us⟩ := weight_exists 1 0 (fun _ => 0)
  obtain ⟨V, v2, v3, vm, vs⟩ := weight_exists 0 1 (fun _ => 0)
  refine ⟨U,V,fun n h only => ⟨?_, ?_⟩⟩
  · simpa [u2,u3] using exact_balance h only U (fun _ => 0) um us
  · simpa [v2,v3] using exact_balance h only V (fun _ => 0) vm vs

/-- A function of each seed gives the exact multiplicity of any chosen nonterminal factor. -/
theorem component (q : ℕ) (q2 : q ≠ 2) (q3 : q ≠ 3) :
    ∃ W : ℕ → ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) →
      W (2^n.factorization 2+1) + W (3^n.factorization 3+1) = n.factorization q := by
  classical
  let toll (p : ℕ) : ℕ := if p = q then 1 else 0
  obtain ⟨W,w2,w3,wm,ws⟩ := weight_exists 0 0 toll
  refine ⟨W,fun n h only => ?_⟩
  have eq := exact_balance h only W toll wm ws
  have sum : W (2^n.factorization 2+1) + W (3^n.factorization 3+1) =
      if q ∈ n.primeFactors then 1 else 0 := by
    simpa [w2, w3, toll, Finset.sum_ite_eq', q2, q3] using eq
  rw [sum]
  by_cases qm : q ∈ n.primeFactors
  · rw [if_pos qm]
    have pr := Nat.prime_of_mem_primeFactors qm
    have pos := pr.factorization_pos_of_dvd h.2.ne' (Nat.dvd_of_mem_primeFactors qm)
    have small : ¬ 2 ≤ n.factorization q := fun big => q3 ((only q).mp
      ⟨pr,q2,(pr.pow_dvd_iff_le_factorization h.2.ne').mpr big⟩)
    omega
  · rw [if_neg qm]
    exact (Finsupp.notMem_support_iff.mp (by simpa using qm)).symm

/-- For this family the exponents of 2 and 3 uniquely determine the whole number. -/
theorem determined_by_exponents {n m : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hm : Erdos1052.IsUnitaryPerfect m)
    (sn : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    (sm : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ m ↔ p = 3)
    (two : n.factorization 2 = m.factorization 2) (three : n.factorization 3 = m.factorization 3) :
    n = m := by
  apply Nat.eq_of_factorization_eq hn.2.ne' hm.2.ne'
  intro q
  by_cases q2 : q = 2
  · simpa [q2] using two
  by_cases q3 : q = 3
  · simpa [q3] using three
  obtain ⟨W,eq⟩ := component q q2 q3
  rw [← eq n hn sn, ← eq m hm sm, two, three]

end ThreeWeight
namespace ThreeWeight

/-- The tests on additive weights also imply the full integer product equation. -/
theorem recover_product (a e : ℕ) (P : Finset ℕ) (prime : ∀ p ∈ P, p.Prime)
    (test : ∀ W toll : ℕ → ℕ,
      (∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x*y) = W x + W y) →
      (∀ p : ℕ, p.Prime → 3 < p → W (p+1) + toll p = W p) →
      W (2^a+1) + W (3^e+1) = (a+1)*W 2 + e*W 3 + ∑ p ∈ P, toll p) :
    (2^a+1)*(3^e+1)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^e*(∏ p ∈ P, p) := by
  classical
  have nz : ∀ p ∈ P, p ≠ 0 := fun p hp => (prime p hp).ne_zero
  have nz' : ∀ p ∈ P, p+1 ≠ 0 := fun _ _ => Nat.succ_ne_zero _
  have p0 := Finset.prod_ne_zero_iff.mpr nz
  have p1 := Finset.prod_ne_zero_iff.mpr nz'
  apply Nat.eq_of_factorization_eq (mul_ne_zero (by positivity) p1) (mul_ne_zero (by positivity) p0)
  intro q
  let F : ℕ → ℕ := fun x => x.factorization q
  have fm (x y : ℕ) (hx : x ≠ 0) (hy : y ≠ 0) : F (x*y) = F x + F y := by
    simp only [F, Nat.factorization_mul hx hy, Finsupp.add_apply]
  obtain ⟨Z,z2,z3,zm,zs⟩ := weight_exists 0 0 (fun p => F (p+1))
  let Y (x : ℕ) := Z x + F x
  have ym (x y : ℕ) (hx : x ≠ 0) (hy : y ≠ 0) : Y (x*y) = Y x + Y y := by
    dsimp only [Y]
    rw [zm x y hx hy, fm x y hx hy]
    omega
  have ys (p : ℕ) (pp : p.Prime) (h3 : 3 < p) : Y (p+1) + F p = Y p := by
    dsimp only [Y]
    rw [zs p pp h3]
  have unadjusted := test Z (fun p => F (p+1)) zm zs
  have adjusted := test Y F ym ys
  simp only [Y, z2, z3, Nat.zero_add, Nat.mul_zero] at unadjusted adjusted
  have prod (f : ℕ → ℕ) (hf : ∀ p ∈ P, f p ≠ 0) : F (∏ p ∈ P, f p) = ∑ p ∈ P, F (f p) :=
    Nat.factorization_prod_apply hf
  have power (b k : ℕ) : F (b^k) = k * F b := by
    simp only [F, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  change F ((2^a+1)*(3^e+1)*(∏ p ∈ P, (p+1))) = F (2^(a+1)*3^e*(∏ p ∈ P, p))
  rw [fm _ _ (by positivity) p1, fm _ _ (by positivity) p0, fm _ _ (by positivity) (by positivity),
    fm _ _ (by positivity) (by positivity), prod (·+1) nz', prod (fun p => p) nz,
    power 2 (a+1), power 3 e]
  omega

end ThreeWeight
namespace ThreeWeight

/-- An admissible exponent pair and set of simple primes give an actual unitary perfect number. -/
theorem realize {a e : ℕ} (ap : 0 < a) (ep : 2 ≤ e) (P : Finset ℕ)
    (primes : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (balance : (2^a+1)*(3^e+1)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^e*(∏ p ∈ P, p)) :
    ∃ n : ℕ, Erdos1052.IsUnitaryPerfect n ∧ n.factorization 2 = a ∧ n.factorization 3 = e ∧
      (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) := by
  classical
  let m := ∏ p ∈ P, p
  let n := 2^a * 3^e * m
  have pos : ∀ p ∈ P, p ≠ 0 := fun p h => (primes p h).1.ne_zero
  have mp : m ≠ 0 := Finset.prod_ne_zero_iff.mpr pos
  have np : n ≠ 0 := mul_ne_zero (by positivity) mp
  have no2 : 2 ∉ P := fun h => by have := (primes 2 h).2; omega
  have no3 : 3 ∉ P := fun h => by have := (primes 3 h).2; omega
  have simpleFactor (q : ℕ) : m.factorization q = if q ∈ P then 1 else 0 := by
    calc
      m.factorization q = ∑ p ∈ P, p.factorization q := Nat.factorization_prod_apply pos
      _ = ∑ p ∈ P, if p = q then 1 else 0 := by
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [(primes p hp).1.factorization, Finsupp.single_apply]
      _ = _ := by simp
  have fac (q : ℕ) : n.factorization q =
      (if 2 = q then a else 0) + (if 3 = q then e else 0) + (if q ∈ P then 1 else 0) := by
    simp only [n, Nat.factorization_mul (by positivity : 2^a*3^e ≠ 0) mp,
      Nat.factorization_mul (by positivity : 2^a ≠ 0) (by positivity : 3^e ≠ 0),
      Finsupp.add_apply, Nat.prime_two.factorization_pow, Nat.prime_three.factorization_pow,
      Finsupp.single_apply, simpleFactor q]
  have fa : n.factorization 2 = a := by simp [fac, no2]
  have fe : n.factorization 3 = e := by simp [fac, no3]
  have fp (p : ℕ) (hp : p ∈ P) : n.factorization p = 1 := by
    have lt := (primes p hp).2
    simp [fac, hp, show 2 ≠ p by omega, show 3 ≠ p by omega]
  have support : n.primeFactors = insert 2 (insert 3 P) := by
    ext q
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, fac]
    by_cases h2 : q = 2
    · subst q; simp [ap.ne',no2]
    by_cases h3 : q = 3
    · subst q; simp [show e ≠ 0 by omega,no3]
    simp [h2,h3,Ne.symm h2,Ne.symm h3]
  have partialProduct : (∏ p ∈ P, (1+p^n.factorization p)) = ∏ p ∈ P, (p+1) := by
    exact Finset.prod_congr rfl (fun p hp => by rw [fp p hp,pow_one,Nat.add_comm])
  have full : (∏ p ∈ n.primeFactors, (1+p^n.factorization p)) = 2*n := by
    rw [support, Finset.prod_insert (by simpa using no2), Finset.prod_insert no3,
      fa, fe, partialProduct, Nat.add_comm 1 (2^a), Nat.add_comm 1 (3^e), ← Nat.mul_assoc, balance,
      pow_succ]
    dsimp [n,m]
    ring
  have proper := (sum_udiv_eq_sum_proper_add np).symm.trans ((sum_udiv_eq_prod np).trans full)
  refine ⟨n, ⟨by omega, Nat.pos_of_ne_zero np⟩, fa, fe, ?_⟩
  intro p
  constructor
  · rintro ⟨pp,p2,big⟩
    by_contra p3
    have low := (pp.pow_dvd_iff_le_factorization np).mp big
    rw [fac, if_neg (Ne.symm p2), if_neg (Ne.symm p3)] at low
    split at low <;> omega
  · rintro rfl
    exact ⟨Nat.prime_three, by decide, (Nat.prime_three.pow_dvd_iff_le_factorization np).mpr (fe ▸ ep)⟩

end ThreeWeight

namespace ThreeWeight

/-- The weight condition on a finite set is equivalent to existence of a number at these exponents. -/
theorem exponents_realizable {a e : ℕ} (ap : 0 < a) (ep : 2 ≤ e) :
    (∃ n : ℕ, Erdos1052.IsUnitaryPerfect n ∧ n.factorization 2 = a ∧ n.factorization 3 = e ∧
      (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)) ↔
    ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 3 < p) ∧
      ∀ W toll : ℕ → ℕ, (∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x*y) = W x + W y) →
        (∀ p : ℕ, p.Prime → 3 < p → W (p+1) + toll p = W p) →
        W (2^a+1) + W (3^e+1) = (a+1)*W 2 + e*W 3 + ∑ p ∈ P, toll p := by
  classical
  constructor
  · rintro ⟨n,h,rfl,rfl,only⟩
    refine ⟨(n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({3} : Finset ℕ)), ?_, ?_⟩
    · intro p hp
      have er := (Finset.mem_filter.mp hp).1
      have p2 := Finset.ne_of_mem_erase er
      have p3 : p ≠ 3 := fun eq => (Finset.mem_filter.mp hp).2 (Finset.mem_singleton.mpr eq)
      have prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase er)
      exact ⟨prime, by have := prime.two_le; omega⟩
    · exact exact_balance h only
  · rintro ⟨P,hp,test⟩
    exact realize ap ep P hp (recover_product a e P (fun p pp => (hp p pp).1) test)

end ThreeWeight

/-- Bound the terminal twos obtained by expanding the binary seed. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ a e : ℕ, 0 < a → 800 < e →
    (∀ d ∈ ({502, 503, 508, 509, 512, 514, 521, 523, 524, 526, 538, 541, 542, 547, 548, 554, 556, 557,
        562, 563, 566, 569, 571, 586, 587, 593, 596, 599, 601, 604, 607, 613, 614, 617, 619,
        622, 626, 628, 631, 634, 641, 643, 647, 652, 653, 659, 661, 662, 668, 673, 674, 677,
        683, 691, 692, 694, 698, 701, 706, 709, 716, 718, 719, 724, 727, 733, 734, 739, 743,
        746, 751, 757, 758, 761, 766, 769, 772, 773, 778, 787, 788, 794, 796, 797} : Finset ℕ),
      e % (2 * d) ≠ d) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      a % (2 * d) ≠ d) →
    Nat.gcd e (3^e+1) = Nat.gcd e 2 →
    Nat.gcd a (2^a+1) = (if Odd a then 3^padicValNat 3 a else 1) →
    (∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 3 < p) ∧
      ∀ W toll : ℕ → ℕ, (∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x*y) = W x + W y) →
        (∀ p : ℕ, p.Prime → 3 < p → W (p+1) + toll p = W p) →
        W (2^a+1) + W (3^e+1) = (a+1)*W 2 + e*W 3 + ∑ p ∈ P, toll p) →
    ∀ U : ℕ → ℕ, U 2 = 1 → U 3 = 0 →
      (∀ x y : ℕ, x ≠ 0 → y ≠ 0 → U (x*y) = U x + U y) →
      (∀ p : ℕ, p.Prime → 3 < p → U (p+1) = U p) →
      U (2^a+1) ≤ B

/-- Bound the terminal twos obtained by expanding the ternary seed. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ a e : ℕ, 0 < a → 800 < e →
    (∀ d ∈ ({502, 503, 508, 509, 512, 514, 521, 523, 524, 526, 538, 541, 542, 547, 548, 554, 556, 557,
        562, 563, 566, 569, 571, 586, 587, 593, 596, 599, 601, 604, 607, 613, 614, 617, 619,
        622, 626, 628, 631, 634, 641, 643, 647, 652, 653, 659, 661, 662, 668, 673, 674, 677,
        683, 691, 692, 694, 698, 701, 706, 709, 716, 718, 719, 724, 727, 733, 734, 739, 743,
        746, 751, 757, 758, 761, 766, 769, 772, 773, 778, 787, 788, 794, 796, 797} : Finset ℕ),
      e % (2 * d) ≠ d) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      a % (2 * d) ≠ d) →
    Nat.gcd e (3^e+1) = Nat.gcd e 2 →
    Nat.gcd a (2^a+1) = (if Odd a then 3^padicValNat 3 a else 1) →
    (∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 3 < p) ∧
      ∀ W toll : ℕ → ℕ, (∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x*y) = W x + W y) →
        (∀ p : ℕ, p.Prime → 3 < p → W (p+1) + toll p = W p) →
        W (2^a+1) + W (3^e+1) = (a+1)*W 2 + e*W 3 + ∑ p ∈ P, toll p) →
    ∀ U : ℕ → ℕ, U 2 = 1 → U 3 = 0 →
      (∀ x y : ℕ, x ≠ 0 → y ≠ 0 → U (x*y) = U x + U y) →
      (∀ p : ℕ, p.Prime → 3 < p → U (p+1) = U p) →
      U (3^e+1) ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
  rintro ⟨B, binary⟩ ⟨C, ternary⟩
  refine ⟨B+C, ?_⟩
  intro n h only large excludeE excludeA
  rw [← Nat.factorization_def n Nat.prime_two] at excludeA ⊢
  have ap := Nat.prime_two.factorization_pos_of_dvd h.2.ne' (two_dvd_of_isUnitaryPerfect h)
  have profile := (ThreeWeight.exponents_realizable ap (show 2 ≤ n.factorization 3 by omega)).mp
    ⟨n,h,rfl,rfl,only⟩
  have ge := ThreeExponentGcd.exponent_gcd h only
  have ga := ThreeExponentGcd.binary_gcd h only
  obtain ⟨W, w2, w3, wm, ws⟩ := ThreeWeight.weight_exists 1 0 (fun _ => 0)
  have invariant : ∀ p : ℕ, p.Prime → 3 < p → W (p+1) = W p := by simpa using ws
  have first := binary _ _ ap large excludeE excludeA ge ga profile W w2 w3 wm invariant
  have second := ternary _ _ ap large excludeE excludeA ge ga profile W w2 w3 wm invariant
  have sum := ThreeWeight.exact_balance h only W (fun _ => 0) wm ws
  simp only [w2,w3,Nat.mul_one,Nat.mul_zero,Finset.sum_const_zero,Nat.add_zero] at sum
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R3
