import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1

/-!
# Forced prime factors for a binary exponent of exact valuation twenty

Write the binary exponent as 2^20 times an odd multiplier u. For each d
dividing u, the number 2^(2^20*d)+1 divides the binary component sum.
Each prime p>3 dividing it occurs to the first power in n. Therefore all
odd prime factors larger than three of p+1 occur in the same way. The
component 3^7 supplies a second starting prime, 547.

A finite set of these forced primes is impossible if its successor product
is divisible by 3^8 or by the square of a prime larger than three. The
69 certificates below rule out 56 primes at height one and bound the
multiplicity of 13 others. In particular, an odd multiplier with all prime
divisors at most 29 is at most 47630773485.

The remaining hypotheses bound the sizes of the surviving primes and their
multiplicities. The multiplicity bound may depend on the prime, and any
forced-source obstruction at a finite height settles it for that prime.
-/

-- Credit: @Pixelstorm44
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)

/-- The odd multiplier of the prescribed binary exponent, written as a parameter. -/
private def Occurs (u : ℕ) : Prop :=
  Odd u ∧ ∃ n : ℕ, Erdos1052.IsUnitaryPerfect n ∧
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) ∧
    n.factorization 3 = 7 ∧ padicValNat 2 n = 1048576*u

/-- A prime forced by the two specified components and the simple-prime successor rule. -/
private inductive Forced (d : ℕ) : ℕ → Prop
  | fixed : Forced d 547
  | seed {p} : p.Prime → 3 < p → p ∣ 2^(1048576*d)+1 → Forced d p
  | next {r p} : Forced d r → p.Prime → 3 < p → p ∣ r+1 → Forced d p

/-- A finite set of forced sources exceeds the multiplicity of an odd target. -/
private def Obstructed (d : ℕ) : Prop := ∃ S : Finset ℕ, (∀ r ∈ S, Forced d r) ∧
  (3^8 ∣ ∏ r ∈ S, (r+1) ∨ ∃ t : ℕ, t.Prime ∧ 3<t ∧ t^2 ∣ ∏ r ∈ S, (r+1))

private theorem ordinary {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ r, r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n ↔ r=3)
    (hp : p.Prime) (hg : 3<p) (hd : p ∣ n) : n.factorization p = 1 := by
  have pos := hp.factorization_pos_of_dvd hn.2.ne' hd
  have hno : ¬ 2 ≤ n.factorization p := fun h =>
    (by omega : p ≠ 3) ((hs p).mp ⟨hp,by omega,(hp.pow_dvd_iff_le_factorization hn.2.ne').mpr h⟩)
  omega

private theorem excluded {u d : ℕ} (occ : Occurs u) (hd : d ∣ u) : ¬ Obstructed d := by
  obtain ⟨hu,n,hn,hs,he,hm⟩ := occ
  obtain ⟨v,rfl⟩ := hd
  have hv : Odd v := (Nat.odd_mul.mp hu).2
  have component {p : ℕ} (hp : p.Prime) (hd : p ∣ n) : p^n.factorization p+1 ∣ 2*n := by
    rw [← prod_eq_two_mul hn, add_comm]
    exact Finset.dvd_prod_of_mem (fun r => 1+r^n.factorization r)
      (Nat.mem_primeFactors.mpr ⟨hp,hd,hn.2.ne'⟩)
  have lift {p : ℕ} (hp : p.Prime) (hg : 3<p) (hd : p ∣ 2*n) : p ∣ n :=
    ((Nat.coprime_primes hp Nat.prime_two).mpr (by omega)).dvd_of_dvd_mul_left hd
  have force {p : ℕ} (f : Forced d p) : p.Prime ∧ 3<p ∧ p ∣ n := by
    induction f with
    | fixed =>
      have h3 := component Nat.prime_three (Nat.dvd_of_factorization_pos (by omega : n.factorization 3 ≠ 0))
      rw [he] at h3
      exact ⟨by norm_num,by decide, lift (by norm_num) (by decide) ((by decide : 547 ∣ 3^7+1).trans h3)⟩
    | seed hp hg hpd =>
      have h2 := component Nat.prime_two (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect hn)
      rw [Nat.factorization_def n Nat.prime_two, hm, ←Nat.mul_assoc] at h2
      have h := hv.nat_add_dvd_pow_add_pow (2^(1048576*d)) 1
      rw [one_pow, ←pow_mul] at h
      exact ⟨hp,hg,lift hp hg (hpd.trans (h.trans h2))⟩
    | next f hp hg hpd ih =>
      obtain ⟨hr,hrg,hrd⟩ := ih
      have h := component hr hrd
      rw [ordinary hn hs hr hrg hrd,pow_one] at h
      exact ⟨hp,hg,lift hp hg (hpd.trans h)⟩
  rintro ⟨S,hS,bad⟩
  have sub : S ⊆ n.primeFactors := fun r hr =>
    Nat.mem_primeFactors.mpr ⟨(force (hS r hr)).1,(force (hS r hr)).2.2,hn.2.ne'⟩
  have prod : (∏ r ∈ S, (r+1)) ∣ 2*n := by
    rw [←prod_eq_two_mul hn]
    have eqn : (∏ r ∈ S, (r+1)) = ∏ r ∈ S, (1+r^n.factorization r) := by
      apply Finset.prod_congr rfl
      intro r hr
      obtain ⟨hp,hg,hd⟩ := force (hS r hr)
      rw [ordinary hn hs hp hg hd,pow_one,Nat.add_comm]
    rw [eqn]
    exact Finset.prod_dvd_prod_of_subset S n.primeFactors _ sub
  rcases bad with h | ⟨t,ht,hg,h⟩
  · have h3 : 3^8 ∣ n := (show Nat.Coprime (3^8) 2 by decide).dvd_of_dvd_mul_left (h.trans prod)
    have := (Nat.prime_three.pow_dvd_iff_le_factorization hn.2.ne').mp h3
    omega
  · have cop := ((Nat.coprime_primes ht Nat.prime_two).mpr (by omega)).pow_left 2
    have := (hs t).mp ⟨ht,by omega,cop.dvd_of_dvd_mul_left (h.trans prod)⟩
    omega

private def residue (a M : ℕ) : ℕ → ℕ → ℕ
  | 0, e => a^e%M
  | fuel+1, e =>
    if e=0 then 1%M else
      let v := residue a M fuel (e/2)
      (v*v*a^(e%2))%M

private theorem residue_spec (a M fuel e : ℕ) : residue a M fuel e = a^e%M := by
  induction fuel generalizing e with
  | zero => rfl
  | succ fuel ih =>
    rw [residue]
    split
    next he => simp [he]
    next he =>
      rw [ih]
      have eqn : a^e=(a^(e/2)*a^(e/2))*a^(e%2) := by
        rw [← pow_add,← pow_add]
        congr 1
        omega
      rw [eqn]
      exact ((Nat.mod_modEq _ M).mul (Nat.mod_modEq _ M)).mul_right _


private theorem residue_dvd (d p : ℕ)
    (h : (residue 2 p 64 (1048576*d)+1)%p=0) : p ∣ 2^(1048576*d)+1 := by
  rw [residue_spec,Nat.mod_add_mod] at h
  exact Nat.dvd_of_mod_eq_zero h

private theorem primeCert (p g : ℕ) (L : List (ℕ × ℕ))
    (hp : ∀ a ∈ L, Nat.Prime a.1) (hl : p-1 = (L.map (fun a => a.1^a.2)).prod)
    (h1 : residue g p 64 (p-1)=1)
    (ht : L.all (fun a => decide (residue g p 64 ((p-1)/a.1) ≠ 1%p)) = true) :
    Nat.Prime p := by
  refine lucas_primality p (g : ZMod p) ?_ (fun q hq hd => ?_)
  · rw [residue_spec] at h1
    have H := congrArg (fun t : ℕ => (t : ZMod p)) h1
    simpa only [ZMod.natCast_mod,Nat.cast_pow,Nat.cast_one] using H
  · rw [hl] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    have eqn : q = a.1 := (Nat.prime_dvd_prime_iff_eq hq (hp a ha)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    have ht' := List.all_eq_true.mp ht a ha
    simp only [decide_eq_true_eq,residue_spec] at ht'
    intro he
    apply ht'
    apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
    simpa using he

private theorem pr3510632449 : Nat.Prime 3510632449 := by
  apply primeCert 3510632449 41 [(2, 22), (3, 3), (31, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr2093167411201 : Nat.Prime 2093167411201 := by
  apply primeCert 2093167411201 14 [(2, 23), (3, 2), (5, 2), (1109, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr49891 : Nat.Prime 49891 := by
  apply primeCert 49891 2 [(2, 1), (3, 1), (5, 1), (1663, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr24546373 : Nat.Prime 24546373 := by
  apply primeCert 24546373 5 [(2, 2), (3, 1), (41, 1), (49891, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact pr49891

private theorem pr12273187 : Nat.Prime 12273187 := by
  apply primeCert 12273187 3 [(2, 1), (3, 1), (41, 1), (49891, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact pr49891

private theorem pr3068297 : Nat.Prime 3068297 := by
  apply primeCert 3068297 5 [(2, 3), (7, 1), (11, 1), (17, 1), (293, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr201704079361 : Nat.Prime 201704079361 := by
  apply primeCert 201704079361 37 [(2, 23), (3, 1), (5, 1), (7, 1), (229, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr25127 : Nat.Prime 25127 := by
  apply primeCert 25127 5 [(2, 1), (17, 1), (739, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr126539573 : Nat.Prime 126539573 := by
  apply primeCert 126539573 2 [(2, 2), (1259, 1), (25127, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact pr25127

private theorem pr18041 : Nat.Prime 18041 := by
  apply primeCert 18041 3 [(2, 3), (5, 1), (11, 1), (41, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr645922817 : Nat.Prime 645922817 := by
  apply primeCert 645922817 3 [(2, 23), (7, 1), (11, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr35884601 : Nat.Prime 35884601 := by
  apply primeCert 35884601 3 [(2, 3), (5, 2), (23, 1), (29, 1), (269, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr153353 : Nat.Prime 153353 := by
  apply primeCert 153353 3 [(2, 3), (29, 1), (661, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr163577857 : Nat.Prime 163577857 := by
  apply primeCert 163577857 23 [(2, 22), (3, 1), (13, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr81788929 : Nat.Prime 81788929 := by
  apply primeCert 81788929 7 [(2, 21), (3, 1), (13, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr174019 : Nat.Prime 174019 := by
  apply primeCert 174019 2 [(2, 1), (3, 1), (13, 1), (23, 1), (97, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr29776559472641 : Nat.Prime 29776559472641 := by
  apply primeCert 29776559472641 3 [(2, 22), (5, 1), (17, 5)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr541129 : Nat.Prime 541129 := by
  apply primeCert 541129 11 [(2, 3), (3, 1), (7, 1), (3221, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr5411291 : Nat.Prime 5411291 := by
  apply primeCert 5411291 2 [(2, 1), (5, 1), (541129, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact pr541129

private theorem pr12045533767 : Nat.Prime 12045533767 := by
  apply primeCert 12045533767 3 [(2, 1), (3, 1), (7, 1), (53, 1), (5411291, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact pr5411291

private theorem pr48182135069 : Nat.Prime 48182135069 := by
  apply primeCert 48182135069 2 [(2, 2), (12045533767, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl
  · exact (by norm_num)
  · exact pr12045533767

private theorem pr46619 : Nat.Prime 46619 := by
  apply primeCert 46619 6 [(2, 1), (11, 1), (13, 1), (163, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr59051606017 : Nat.Prime 59051606017 := by
  apply primeCert 59051606017 5 [(2, 22), (3, 1), (13, 1), (19, 2)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr17053 : Nat.Prime 17053 := by
  apply primeCert 17053 2 [(2, 2), (3, 1), (7, 2), (29, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr440683627 : Nat.Prime 440683627 := by
  apply primeCert 440683627 2 [(2, 1), (3, 1), (59, 1), (73, 1), (17053, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact pr17053

private theorem pr113158127617 : Nat.Prime 113158127617 := by
  apply primeCert 113158127617 5 [(2, 22), (3, 1), (17, 1), (23, 2)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr5882011 : Nat.Prime 5882011 := by
  apply primeCert 5882011 11 [(2, 1), (3, 1), (5, 1), (89, 1), (2203, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr50707 : Nat.Prime 50707 := by
  apply primeCert 50707 3 [(2, 1), (3, 4), (313, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr14109638657 : Nat.Prime 14109638657 := by
  apply primeCert 14109638657 3 [(2, 24), (29, 2)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr59393 : Nat.Prime 59393 := by
  apply primeCert 59393 5 [(2, 11), (29, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr2351606443 : Nat.Prime 2351606443 := by
  apply primeCert 2351606443 3 [(2, 1), (3, 1), (6599, 1), (59393, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact pr59393

private theorem pr212454080513 : Nat.Prime 212454080513 := by
  apply primeCert 212454080513 3 [(2, 22), (37, 3)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr2344615937 : Nat.Prime 2344615937 := by
  apply primeCert 2344615937 3 [(2, 22), (13, 1), (43, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr59833 : Nat.Prime 59833 := by
  apply primeCert 59833 5 [(2, 3), (3, 3), (277, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr29917 : Nat.Prime 29917 := by
  apply primeCert 29917 2 [(2, 2), (3, 3), (277, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr433888165889 : Nat.Prime 433888165889 := by
  apply primeCert 433888165889 3 [(2, 22), (31, 1), (47, 1), (71, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr5262117087215617 : Nat.Prime 5262117087215617 := by
  apply primeCert 5262117087215617 7 [(2, 22), (3, 1), (53, 5)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr927317 : Nat.Prime 927317 := by
  apply primeCert 927317 3 [(2, 2), (13, 1), (17, 1), (1049, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr278195101 : Nat.Prime 278195101 := by
  apply primeCert 278195101 6 [(2, 2), (3, 1), (5, 2), (927317, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact pr927317

private theorem pr375865506229687 : Nat.Prime 375865506229687 := by
  apply primeCert 375865506229687 3 [(2, 1), (3, 1), (11, 2), (1861, 1), (278195101, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact pr278195101

private theorem pr237091 : Nat.Prime 237091 := by
  apply primeCert 237091 3 [(2, 1), (3, 1), (5, 1), (7, 1), (1129, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr112131714269 : Nat.Prime 112131714269 := by
  apply primeCert 112131714269 2 [(2, 2), (7, 2), (19, 1), (127, 1), (237091, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact pr237091

private theorem pr1273181658677249 : Nat.Prime 1273181658677249 := by
  apply primeCert 1273181658677249 3 [(2, 23), (59, 3), (739, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr33502166777857 : Nat.Prime 33502166777857 := by
  apply primeCert 33502166777857 5 [(2, 22), (3, 1), (7, 2), (67, 1), (811, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr13339 : Nat.Prime 13339 := by
  apply primeCert 13339 2 [(2, 1), (3, 3), (13, 1), (19, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr15401 : Nat.Prime 15401 := by
  apply primeCert 15401 6 [(2, 3), (5, 2), (7, 1), (11, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr6163018171 : Nat.Prime 6163018171 := by
  apply primeCert 6163018171 2 [(2, 1), (3, 1), (5, 1), (13339, 1), (15401, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact pr13339
  · exact pr15401

private theorem pr110934327079 : Nat.Prime 110934327079 := by
  apply primeCert 110934327079 3 [(2, 1), (3, 2), (6163018171, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact pr6163018171

private theorem pr304741070405633 : Nat.Prime 304741070405633 := by
  apply primeCert 304741070405633 3 [(2, 22), (7, 1), (29, 1), (71, 3)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr6875951870771201 : Nat.Prime 6875951870771201 := by
  apply primeCert 6875951870771201 3 [(2, 22), (5, 2), (7, 1), (19, 1), (79, 3)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr11882327 : Nat.Prime 11882327 := by
  apply primeCert 11882327 5 [(2, 1), (2293, 1), (2591, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr3208228291 : Nat.Prime 3208228291 := by
  apply primeCert 3208228291 2 [(2, 1), (3, 3), (5, 1), (11882327, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact pr11882327

private theorem pr327239285683 : Nat.Prime 327239285683 := by
  apply primeCert 327239285683 2 [(2, 1), (3, 1), (17, 1), (3208228291, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact pr3208228291

private theorem pr1145991978461867 : Nat.Prime 1145991978461867 := by
  apply primeCert 1145991978461867 2 [(2, 1), (17, 1), (103, 1), (327239285683, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact pr327239285683

private theorem pr319782125569 : Nat.Prime 319782125569 := by
  apply primeCert 319782125569 23 [(2, 23), (3, 1), (97, 1), (131, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr221849 : Nat.Prime 221849 := by
  apply primeCert 221849 3 [(2, 3), (11, 1), (2521, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr3105887 : Nat.Prime 3105887 := by
  apply primeCert 3105887 5 [(2, 1), (7, 1), (221849, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact pr221849

private theorem pr7994553139 : Nat.Prime 7994553139 := by
  apply primeCert 7994553139 11 [(2, 1), (3, 2), (11, 1), (13, 1), (3105887, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact pr3105887

private theorem pr31978212557 : Nat.Prime 31978212557 := by
  apply primeCert 31978212557 2 [(2, 2), (7994553139, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl
  · exact (by norm_num)
  · exact pr7994553139

private theorem pr10853 : Nat.Prime 10853 := by
  apply primeCert 10853 2 [(2, 2), (2713, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr12277 : Nat.Prime 12277 := by
  apply primeCert 12277 2 [(2, 2), (3, 2), (11, 1), (31, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr491081 : Nat.Prime 491081 := by
  apply primeCert 491081 3 [(2, 3), (5, 1), (12277, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact pr12277

private theorem pr81847 : Nat.Prime 81847 := by
  apply primeCert 81847 3 [(2, 1), (3, 2), (4547, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr10782095966209 : Nat.Prime 10782095966209 := by
  apply primeCert 10782095966209 11 [(2, 24), (3, 2), (7, 1), (101, 2)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr7776239617 : Nat.Prime 7776239617 := by
  apply primeCert 7776239617 5 [(2, 23), (3, 2), (103, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr34750643306497 : Nat.Prime 34750643306497 := by
  apply primeCert 34750643306497 5 [(2, 22), (3, 1), (13, 1), (109, 1), (1949, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr41729 : Nat.Prime 41729 := by
  apply primeCert 41729 3 [(2, 8), (163, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr80070606697 : Nat.Prime 80070606697 := by
  apply primeCert 80070606697 20 [(2, 3), (3, 1), (17, 1), (4703, 1), (41729, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact pr41729

private theorem pr1353145384961 : Nat.Prime 1353145384961 := by
  apply primeCert 1353145384961 3 [(2, 22), (5, 1), (113, 1), (571, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr8591541010433 : Nat.Prime 8591541010433 := by
  apply primeCert 8591541010433 3 [(2, 22), (127, 3)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr203419 : Nat.Prime 203419 := by
  apply primeCert 203419 3 [(2, 1), (3, 3), (3767, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr13186891777 : Nat.Prime 13186891777 := by
  apply primeCert 13186891777 5 [(2, 25), (3, 1), (131, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr6593445889 : Nat.Prime 6593445889 := by
  apply primeCert 6593445889 17 [(2, 24), (3, 1), (131, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr659344589 : Nat.Prime 659344589 := by
  apply primeCert 659344589 2 [(2, 2), (7, 2), (23, 1), (37, 1), (59, 1), (67, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr2442017 : Nat.Prime 2442017 := by
  apply primeCert 2442017 3 [(2, 5), (17, 1), (67, 2)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr13933477889 : Nat.Prime 13933477889 := by
  apply primeCert 13933477889 3 [(2, 23), (11, 1), (151, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr683671553 : Nat.Prime 683671553 := by
  apply primeCert 683671553 3 [(2, 22), (163, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr1582573 : Nat.Prime 1582573 := by
  apply primeCert 1582573 2 [(2, 2), (3, 1), (43, 1), (3067, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr37981753 : Nat.Prime 37981753 := by
  apply primeCert 37981753 7 [(2, 3), (3, 1), (1582573, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact pr1582573

private theorem pr935329793 : Nat.Prime 935329793 := by
  apply primeCert 935329793 3 [(2, 22), (223, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr22093 : Nat.Prime 22093 := by
  apply primeCert 22093 6 [(2, 2), (3, 1), (7, 1), (263, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr1855813 : Nat.Prime 1855813 := by
  apply primeCert 1855813 5 [(2, 2), (3, 1), (7, 1), (22093, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact pr22093

private theorem pr22269757 : Nat.Prime 22269757 := by
  apply primeCert 22269757 2 [(2, 2), (3, 1), (1855813, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact pr1855813

private theorem pr6014631937 : Nat.Prime 6014631937 := by
  apply primeCert 6014631937 7 [(2, 23), (3, 1), (239, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr69709 : Nat.Prime 69709 := by
  apply primeCert 69709 11 [(2, 2), (3, 1), (37, 1), (157, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr4132844863489 : Nat.Prime 4132844863489 := by
  apply primeCert 4132844863489 19 [(2, 22), (3, 2), (11, 1), (37, 1), (269, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr5136130768897 : Nat.Prime 5136130768897 := by
  apply primeCert 5136130768897 15 [(2, 22), (3, 2), (359, 1), (379, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr28854667241 : Nat.Prime 28854667241 := by
  apply primeCert 28854667241 15 [(2, 3), (5, 1), (7, 2), (2473, 1), (5953, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr3807689 : Nat.Prime 3807689 := by
  apply primeCert 3807689 3 [(2, 3), (179, 1), (2659, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr970092183553 : Nat.Prime 970092183553 := by
  apply primeCert 970092183553 37 [(2, 25), (3, 1), (23, 1), (419, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr292667 : Nat.Prime 292667 := by
  apply primeCert 292667 2 [(2, 1), (11, 1), (53, 1), (251, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr95747571713 : Nat.Prime 95747571713 := by
  apply primeCert 95747571713 3 [(2, 24), (13, 1), (439, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr45403 : Nat.Prime 45403 := by
  apply primeCert 45403 3 [(2, 1), (3, 1), (7, 1), (23, 1), (47, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr11351 : Nat.Prime 11351 := by
  apply primeCert 11351 7 [(2, 1), (5, 2), (227, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr5423901966337 : Nat.Prime 5423901966337 := by
  apply primeCert 5423901966337 5 [(2, 22), (3, 1), (7, 2), (19, 1), (463, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr44979533 : Nat.Prime 44979533 := by
  apply primeCert 44979533 2 [(2, 2), (13, 1), (89, 1), (9719, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr34231 : Nat.Prime 34231 := by
  apply primeCert 34231 6 [(2, 1), (3, 1), (5, 1), (7, 1), (163, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr15073 : Nat.Prime 15073 := by
  apply primeCert 15073 5 [(2, 5), (3, 1), (157, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr60293 : Nat.Prime 60293 := by
  apply primeCert 60293 2 [(2, 2), (15073, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl
  · exact (by norm_num)
  · exact pr15073

private theorem pr1218101379073 : Nat.Prime 1218101379073 := by
  apply primeCert 1218101379073 11 [(2, 23), (3, 1), (97, 1), (499, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr126311 : Nat.Prime 126311 := by
  apply primeCert 126311 23 [(2, 1), (5, 1), (17, 1), (743, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr40166899 : Nat.Prime 40166899 := by
  apply primeCert 40166899 2 [(2, 1), (3, 1), (53, 1), (126311, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact pr126311

private theorem pr322214821889 : Nat.Prime 322214821889 := by
  apply primeCert 322214821889 15 [(2, 23), (71, 1), (541, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr7084179457 : Nat.Prime 7084179457 := by
  apply primeCert 7084179457 5 [(2, 22), (3, 1), (563, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr1283831 : Nat.Prime 1283831 := by
  apply primeCert 1283831 19 [(2, 1), (5, 1), (19, 1), (29, 1), (233, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr37685821441 : Nat.Prime 37685821441 := by
  apply primeCert 37685821441 31 [(2, 22), (3, 1), (5, 1), (599, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr468869 : Nat.Prime 468869 := by
  apply primeCert 468869 2 [(2, 2), (251, 1), (467, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr5626429 : Nat.Prime 5626429 := by
  apply primeCert 5626429 2 [(2, 2), (3, 1), (468869, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact pr468869

private theorem pr13723 : Nat.Prime 13723 := by
  apply primeCert 13723 2 [(2, 1), (3, 1), (2287, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr3666400509953 : Nat.Prime 3666400509953 := by
  apply primeCert 3666400509953 3 [(2, 23), (23, 1), (31, 1), (613, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr5528092673 : Nat.Prime 5528092673 := by
  apply primeCert 5528092673 3 [(2, 23), (659, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr44606423041 : Nat.Prime 44606423041 := by
  apply primeCert 44606423041 13 [(2, 22), (3, 1), (5, 1), (709, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr22303211521 : Nat.Prime 22303211521 := by
  apply primeCert 22303211521 14 [(2, 21), (3, 1), (5, 1), (709, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr12757 : Nat.Prime 12757 := by
  apply primeCert 12757 2 [(2, 2), (3, 1), (1063, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr229627 : Nat.Prime 229627 := by
  apply primeCert 229627 2 [(2, 1), (3, 2), (12757, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact pr12757

private theorem pr97821103 : Nat.Prime 97821103 := by
  apply primeCert 97821103 6 [(2, 1), (3, 1), (71, 1), (229627, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact pr229627

private theorem pr586926619 : Nat.Prime 586926619 := by
  apply primeCert 586926619 2 [(2, 1), (3, 1), (97821103, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact pr97821103

private theorem pr81025564673 : Nat.Prime 81025564673 := by
  apply primeCert 81025564673 3 [(2, 23), (13, 1), (743, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr3515819 : Nat.Prime 3515819 := by
  apply primeCert 3515819 2 [(2, 1), (223, 1), (7883, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr304808460289 : Nat.Prime 304808460289 := by
  apply primeCert 304808460289 19 [(2, 27), (3, 1), (757, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr743435269 : Nat.Prime 743435269 := by
  apply primeCert 743435269 6 [(2, 2), (3, 1), (19, 1), (331, 1), (9851, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr13297 : Nat.Prime 13297 := by
  apply primeCert 13297 5 [(2, 4), (3, 1), (277, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr3451912193 : Nat.Prime 3451912193 := by
  apply primeCert 3451912193 3 [(2, 22), (823, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr7774577 : Nat.Prime 7774577 := by
  apply primeCert 7774577 3 [(2, 4), (17, 1), (101, 1), (283, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr575318699 : Nat.Prime 575318699 := by
  apply primeCert 575318699 2 [(2, 1), (37, 1), (7774577, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact pr7774577

private theorem pr52785315841 : Nat.Prime 52785315841 := by
  apply primeCert 52785315841 13 [(2, 22), (3, 1), (5, 1), (839, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr17839 : Nat.Prime 17839 := by
  apply primeCert 17839 6 [(2, 1), (3, 2), (991, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr198441037 : Nat.Prime 198441037 := by
  apply primeCert 198441037 2 [(2, 2), (3, 3), (103, 1), (17839, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact pr17839

private theorem pr99220519 : Nat.Prime 99220519 := by
  apply primeCert 99220519 6 [(2, 1), (3, 3), (103, 1), (17839, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact pr17839

private theorem pr3577741313 : Nat.Prime 3577741313 := by
  apply primeCert 3577741313 3 [(2, 22), (853, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr129263 : Nat.Prime 129263 := by
  apply primeCert 129263 5 [(2, 1), (7, 2), (1319, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr32350666753 : Nat.Prime 32350666753 := by
  apply primeCert 32350666753 5 [(2, 22), (3, 2), (857, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr23071 : Nat.Prime 23071 := by
  apply primeCert 23071 3 [(2, 1), (3, 1), (5, 1), (769, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr138427 : Nat.Prime 138427 := by
  apply primeCert 138427 2 [(2, 1), (3, 1), (23071, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact pr23071

private theorem pr34607 : Nat.Prime 34607 := by
  apply primeCert 34607 10 [(2, 1), (11, 3), (13, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr16693 : Nat.Prime 16693 := by
  apply primeCert 16693 2 [(2, 2), (3, 1), (13, 1), (107, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr1210576797697 : Nat.Prime 1210576797697 := by
  apply primeCert 1210576797697 31 [(2, 26), (3, 1), (7, 1), (859, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr19381 : Nat.Prime 19381 := by
  apply primeCert 19381 7 [(2, 2), (3, 1), (5, 1), (17, 1), (19, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr2643180781 : Nat.Prime 2643180781 := by
  apply primeCert 2643180781 2 [(2, 2), (3, 1), (5, 1), (2273, 1), (19381, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact pr19381

private theorem pr6323399 : Nat.Prime 6323399 := by
  apply primeCert 6323399 11 [(2, 1), (797, 1), (3967, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr240186818561 : Nat.Prime 240186818561 := by
  apply primeCert 240186818561 3 [(2, 22), (5, 1), (13, 1), (881, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr163653353473 : Nat.Prime 163653353473 := by
  apply primeCert 163653353473 5 [(2, 23), (3, 1), (7, 1), (929, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr75223 : Nat.Prime 75223 := by
  apply primeCert 75223 3 [(2, 1), (3, 3), (7, 1), (199, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr6294359749 : Nat.Prime 6294359749 := by
  apply primeCert 6294359749 2 [(2, 2), (3, 1), (19, 1), (367, 1), (75223, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact pr75223

private theorem pr232142143489 : Nat.Prime 232142143489 := by
  apply primeCert 232142143489 29 [(2, 22), (3, 1), (19, 1), (971, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr3543073 : Nat.Prime 3543073 := by
  apply primeCert 3543073 5 [(2, 5), (3, 1), (13, 1), (17, 1), (167, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr446427199 : Nat.Prime 446427199 := by
  apply primeCert 446427199 6 [(2, 1), (3, 2), (7, 1), (3543073, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact pr3543073

private theorem pr23214214349 : Nat.Prime 23214214349 := by
  apply primeCert 23214214349 2 [(2, 2), (13, 1), (446427199, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact pr446427199

private theorem pr602700513281 : Nat.Prime 602700513281 := by
  apply primeCert 602700513281 3 [(2, 22), (5, 1), (29, 1), (991, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr68597 : Nat.Prime 68597 := by
  apply primeCert 68597 2 [(2, 2), (11, 1), (1559, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr16726884353 : Nat.Prime 16726884353 := by
  apply primeCert 16726884353 3 [(2, 24), (997, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr18839 : Nat.Prime 18839 := by
  apply primeCert 18839 7 [(2, 1), (9419, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr51388612609 : Nat.Prime 51388612609 := by
  apply primeCert 51388612609 19 [(2, 24), (3, 1), (1021, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr6172954329089 : Nat.Prime 6172954329089 := by
  apply primeCert 6172954329089 3 [(2, 22), (23, 1), (61, 1), (1049, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr608333463553 : Nat.Prime 608333463553 := by
  apply primeCert 608333463553 5 [(2, 23), (3, 1), (23, 1), (1051, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr107251 : Nat.Prime 107251 := by
  apply primeCert 107251 3 [(2, 1), (3, 1), (5, 3), (11, 1), (13, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr26813 : Nat.Prime 26813 := by
  apply primeCert 26813 2 [(2, 2), (6703, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr4483710977 : Nat.Prime 4483710977 := by
  apply primeCert 4483710977 3 [(2, 22), (1069, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr238673 : Nat.Prime 238673 := by
  apply primeCert 238673 3 [(2, 4), (7, 1), (2131, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr19889 : Nat.Prime 19889 := by
  apply primeCert 19889 3 [(2, 4), (11, 1), (113, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr39779 : Nat.Prime 39779 := by
  apply primeCert 39779 2 [(2, 1), (19889, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl
  · exact (by norm_num)
  · exact pr19889

private theorem pr215071326209 : Nat.Prime 215071326209 := by
  apply primeCert 215071326209 3 [(2, 22), (47, 1), (1091, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr41911 : Nat.Prime 41911 := by
  apply primeCert 41911 3 [(2, 1), (3, 1), (5, 1), (11, 1), (127, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr551464939 : Nat.Prime 551464939 := by
  apply primeCert 551464939 3 [(2, 1), (3, 2), (17, 1), (43, 1), (41911, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact pr41911

private theorem pr6068918812673 : Nat.Prime 6068918812673 := by
  apply primeCert 6068918812673 3 [(2, 22), (1097, 1), (1319, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr777716236289 : Nat.Prime 777716236289 := by
  apply primeCert 777716236289 3 [(2, 23), (83, 1), (1117, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr29251 : Nat.Prime 29251 := by
  apply primeCert 29251 2 [(2, 1), (3, 2), (5, 3), (13, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr90327089 : Nat.Prime 90327089 := by
  apply primeCert 90327089 3 [(2, 4), (193, 1), (29251, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact pr29251

private theorem pr471020339201 : Nat.Prime 471020339201 := by
  apply primeCert 471020339201 3 [(2, 24), (5, 2), (1123, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr214630924289 : Nat.Prime 214630924289 := by
  apply primeCert 214630924289 7 [(2, 24), (11, 1), (1163, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr7154364143 : Nat.Prime 7154364143 := by
  apply primeCert 7154364143 5 [(2, 1), (239, 1), (2467, 1), (6067, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr34380709889 : Nat.Prime 34380709889 := by
  apply primeCert 34380709889 3 [(2, 22), (7, 1), (1171, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr5817379 : Nat.Prime 5817379 := by
  apply primeCert 5817379 2 [(2, 1), (3, 1), (7, 2), (47, 1), (421, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr12119 : Nat.Prime 12119 := by
  apply primeCert 12119 7 [(2, 1), (73, 1), (83, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr24239 : Nat.Prime 24239 := by
  apply primeCert 24239 13 [(2, 1), (12119, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl
  · exact (by norm_num)
  · exact pr12119

private theorem pr290869 : Nat.Prime 290869 := by
  apply primeCert 290869 2 [(2, 2), (3, 1), (24239, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact pr24239

private theorem pr320524517377 : Nat.Prime 320524517377 := by
  apply primeCert 320524517377 23 [(2, 22), (3, 2), (7, 1), (1213, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr3470683 : Nat.Prime 3470683 := by
  apply primeCert 3470683 3 [(2, 1), (3, 1), (113, 1), (5119, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr333185569 : Nat.Prime 333185569 := by
  apply primeCert 333185569 11 [(2, 5), (3, 1), (3470683, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact pr3470683

private theorem pr336894885889 : Nat.Prime 336894885889 := by
  apply primeCert 336894885889 19 [(2, 23), (3, 1), (11, 1), (1217, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr265021 : Nat.Prime 265021 := by
  apply primeCert 265021 2 [(2, 2), (3, 1), (5, 1), (7, 1), (631, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr2650211 : Nat.Prime 2650211 := by
  apply primeCert 2650211 2 [(2, 1), (5, 1), (265021, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact pr265021

private theorem pr5300423 : Nat.Prime 5300423 := by
  apply primeCert 5300423 5 [(2, 1), (2650211, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl
  · exact (by norm_num)
  · exact pr2650211

private theorem pr33689488589 : Nat.Prime 33689488589 := by
  apply primeCert 33689488589 3 [(2, 2), (7, 1), (227, 1), (5300423, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact pr5300423

private theorem pr15841886209 : Nat.Prime 15841886209 := by
  apply primeCert 15841886209 11 [(2, 22), (3, 1), (1259, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr49549 : Nat.Prime 49549 := by
  apply primeCert 49549 6 [(2, 2), (3, 1), (4129, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr198197 : Nat.Prime 198197 := by
  apply primeCert 198197 2 [(2, 2), (49549, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl
  · exact (by norm_num)
  · exact pr49549

private theorem pr5440012289 : Nat.Prime 5440012289 := by
  apply primeCert 5440012289 3 [(2, 22), (1297, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr60444581 : Nat.Prime 60444581 := by
  apply primeCert 60444581 3 [(2, 2), (5, 1), (7, 1), (97, 1), (4451, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr49186603009 : Nat.Prime 49186603009 := by
  apply primeCert 49186603009 7 [(2, 22), (3, 2), (1303, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr400740581377 : Nat.Prime 400740581377 := by
  apply primeCert 400740581377 5 [(2, 25), (3, 2), (1327, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr200370290689 : Nat.Prime 200370290689 := by
  apply primeCert 200370290689 11 [(2, 24), (3, 2), (1327, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr3204899 : Nat.Prime 3204899 := by
  apply primeCert 3204899 2 [(2, 1), (911, 1), (1759, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr38458789 : Nat.Prime 38458789 := by
  apply primeCert 38458789 2 [(2, 2), (3, 1), (3204899, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact pr3204899

private theorem pr86381690881 : Nat.Prime 86381690881 := by
  apply primeCert 86381690881 11 [(2, 22), (3, 1), (5, 1), (1373, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr101869 : Nat.Prime 101869 := by
  apply primeCert 101869 6 [(2, 2), (3, 1), (13, 1), (653, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr2241119 : Nat.Prime 2241119 := by
  apply primeCert 2241119 11 [(2, 1), (11, 1), (101869, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact pr101869

private theorem pr591655417 : Nat.Prime 591655417 := by
  apply primeCert 591655417 5 [(2, 3), (3, 1), (11, 1), (2241119, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact pr2241119

private theorem pr89293 : Nat.Prime 89293 := by
  apply primeCert 89293 5 [(2, 2), (3, 1), (7, 1), (1063, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr44647 : Nat.Prime 44647 := by
  apply primeCert 44647 5 [(2, 1), (3, 1), (7, 1), (1063, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem obs3 : Obstructed 27 := by
  have h3510632449 : Forced 27 3510632449 := Forced.seed pr3510632449 (by decide) (residue_dvd 27 3510632449 (by decide +kernel))
  refine ⟨{3510632449}, ?_, ?_⟩
  · intro r hr
    simp only [Finset.mem_singleton] at hr
    subst r
    exact h3510632449
  · exact Or.inr ⟨5,(by norm_num),by decide,by decide +kernel⟩

private theorem obs5 : Obstructed 25 := by
  have h547 : Forced 25 547 := Forced.fixed
  have h137 : Forced 25 137 := Forced.next h547 (by norm_num) (by decide) (by decide)
  have h2093167411201 : Forced 25 2093167411201 := Forced.seed pr2093167411201 (by decide) (residue_dvd 25 2093167411201 (by decide +kernel))
  have h24546373 : Forced 25 24546373 := Forced.next h2093167411201 pr24546373 (by decide) (by decide)
  have h12273187 : Forced 25 12273187 := Forced.next h24546373 pr12273187 (by decide) (by decide)
  have h3068297 : Forced 25 3068297 := Forced.next h12273187 pr3068297 (by decide) (by decide)
  have h457 : Forced 25 457 := Forced.next h3068297 (by norm_num) (by decide) (by decide)
  have h229 : Forced 25 229 := Forced.next h457 (by norm_num) (by decide) (by decide)
  refine ⟨{137,229}, ?_, ?_⟩
  · intro r hr
    simp only [Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact h137
    · exact h229
  · exact Or.inr ⟨23,(by norm_num),by decide,by decide +kernel⟩

private theorem obs7 : Obstructed 7 := by
  have h201704079361 : Forced 7 201704079361 := Forced.seed pr201704079361 (by decide) (residue_dvd 7 201704079361 (by decide +kernel))
  have h126539573 : Forced 7 126539573 := Forced.next h201704079361 pr126539573 (by decide) (by decide)
  have h18041 : Forced 7 18041 := Forced.next h126539573 pr18041 (by decide) (by decide)
  have h97 : Forced 7 97 := Forced.next h18041 (by norm_num) (by decide) (by decide)
  refine ⟨{97}, ?_, ?_⟩
  · intro r hr
    simp only [Finset.mem_singleton] at hr
    subst r
    exact h97
  · exact Or.inr ⟨7,(by norm_num),by decide,by decide +kernel⟩

private theorem obs11 : Obstructed 11 := by
  have h645922817 : Forced 11 645922817 := Forced.seed pr645922817 (by decide) (residue_dvd 11 645922817 (by decide +kernel))
  have h35884601 : Forced 11 35884601 := Forced.next h645922817 pr35884601 (by decide) (by decide)
  have h13 : Forced 11 13 := Forced.next h35884601 (by norm_num) (by decide) (by decide)
  have h153353 : Forced 11 153353 := Forced.next h35884601 pr153353 (by decide) (by decide)
  have h419 : Forced 11 419 := Forced.next h153353 (by norm_num) (by decide) (by decide)
  refine ⟨{13,419}, ?_, ?_⟩
  · intro r hr
    simp only [Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact h13
    · exact h419
  · exact Or.inr ⟨7,(by norm_num),by decide,by decide +kernel⟩

private theorem obs13 : Obstructed 13 := by
  have h163577857 : Forced 13 163577857 := Forced.seed pr163577857 (by decide) (residue_dvd 13 163577857 (by decide +kernel))
  have h81788929 : Forced 13 81788929 := Forced.next h163577857 pr81788929 (by decide) (by decide)
  have h174019 : Forced 13 174019 := Forced.next h81788929 pr174019 (by decide) (by decide)
  have h113 : Forced 13 113 := Forced.next h174019 (by norm_num) (by decide) (by decide)
  have h19 : Forced 13 19 := Forced.next h113 (by norm_num) (by decide) (by decide)
  refine ⟨{19,174019}, ?_, ?_⟩
  · intro r hr
    simp only [Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact h19
    · exact h174019
  · exact Or.inr ⟨5,(by norm_num),by decide,by decide +kernel⟩

private theorem obs17 : Obstructed 1419857 := by
  have h29776559472641 : Forced 1419857 29776559472641 := Forced.seed pr29776559472641 (by decide) (residue_dvd 1419857 29776559472641 (by decide +kernel))
  have h48182135069 : Forced 1419857 48182135069 := Forced.next h29776559472641 pr48182135069 (by decide) (by decide)
  have h46619 : Forced 1419857 46619 := Forced.next h48182135069 pr46619 (by decide) (by decide)
  have h37 : Forced 1419857 37 := Forced.next h46619 (by norm_num) (by decide) (by decide)
  have h19 : Forced 1419857 19 := Forced.next h37 (by norm_num) (by decide) (by decide)
  refine ⟨{19,46619}, ?_, ?_⟩
  · intro r hr
    simp only [Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact h19
    · exact h46619
  · exact Or.inr ⟨5,(by norm_num),by decide,by decide +kernel⟩

private theorem obs19 : Obstructed 361 := by
  have h59051606017 : Forced 361 59051606017 := Forced.seed pr59051606017 (by decide) (residue_dvd 361 59051606017 (by decide +kernel))
  have h440683627 : Forced 361 440683627 := Forced.next h59051606017 pr440683627 (by decide) (by decide)
  have h211 : Forced 361 211 := Forced.next h440683627 (by norm_num) (by decide) (by decide)
  have h6781 : Forced 361 6781 := Forced.next h440683627 (by norm_num) (by decide) (by decide)
  have h3391 : Forced 361 3391 := Forced.next h6781 (by norm_num) (by decide) (by decide)
  refine ⟨{211,3391}, ?_, ?_⟩
  · intro r hr
    simp only [Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact h211
    · exact h3391
  · exact Or.inr ⟨53,(by norm_num),by decide,by decide +kernel⟩

private theorem obs23 : Obstructed 529 := by
  have h113158127617 : Forced 529 113158127617 := Forced.seed pr113158127617 (by decide) (residue_dvd 529 113158127617 (by decide +kernel))
  have h9619 : Forced 529 9619 := Forced.next h113158127617 (by norm_num) (by decide) (by decide)
  have h13 : Forced 529 13 := Forced.next h9619 (by norm_num) (by decide) (by decide)
  have h5882011 : Forced 529 5882011 := Forced.next h113158127617 pr5882011 (by decide) (by decide)
  have h50707 : Forced 529 50707 := Forced.next h5882011 pr50707 (by decide) (by decide)
  refine ⟨{13,50707}, ?_, ?_⟩
  · intro r hr
    simp only [Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact h13
    · exact h50707
  · exact Or.inr ⟨7,(by norm_num),by decide,by decide +kernel⟩

private theorem obs29 : Obstructed 841 := by
  have h14109638657 : Forced 841 14109638657 := Forced.seed pr14109638657 (by decide) (residue_dvd 841 14109638657 (by decide +kernel))
  have h2351606443 : Forced 841 2351606443 := Forced.next h14109638657 pr2351606443 (by decide) (by decide)
  refine ⟨{2351606443}, ?_, ?_⟩
  · intro r hr
    simp only [Finset.mem_singleton] at hr
    subst r
    exact h2351606443
  · exact Or.inr ⟨11,(by norm_num),by decide,by decide +kernel⟩

private theorem obs37 : Obstructed 50653 := by
  have h212454080513 : Forced 50653 212454080513 := Forced.seed pr212454080513 (by decide) (residue_dvd 50653 212454080513 (by decide +kernel))
  have h13 : Forced 50653 13 := Forced.next h212454080513 (by norm_num) (by decide) (by decide)
  have h811 : Forced 50653 811 := Forced.next h212454080513 (by norm_num) (by decide) (by decide)
  refine ⟨{13,811}, ?_, ?_⟩
  · intro r hr
    simp only [Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact h13
    · exact h811
  · exact Or.inr ⟨7,(by norm_num),by decide,by decide +kernel⟩

private theorem obs43 : Obstructed 43 := by
  have h2344615937 : Forced 43 2344615937 := Forced.seed pr2344615937 (by decide) (residue_dvd 43 2344615937 (by decide +kernel))
  have h311 : Forced 43 311 := Forced.next h2344615937 (by norm_num) (by decide) (by decide)
  have h13 : Forced 43 13 := Forced.next h311 (by norm_num) (by decide) (by decide)
  have h59833 : Forced 43 59833 := Forced.next h2344615937 pr59833 (by decide) (by decide)
  have h29917 : Forced 43 29917 := Forced.next h59833 pr29917 (by decide) (by decide)
  refine ⟨{13,29917}, ?_, ?_⟩
  · intro r hr
    simp only [Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact h13
    · exact h29917
  · exact Or.inr ⟨7,(by norm_num),by decide,by decide +kernel⟩

private theorem obs47 : Obstructed 47 := by
  have h433888165889 : Forced 47 433888165889 := Forced.seed pr433888165889 (by decide) (residue_dvd 47 433888165889 (by decide +kernel))
  refine ⟨{433888165889}, ?_, ?_⟩
  · intro r hr
    simp only [Finset.mem_singleton] at hr
    subst r
    exact h433888165889
  · exact Or.inr ⟨59,(by norm_num),by decide,by decide +kernel⟩

private theorem obs53 : Obstructed 418195493 := by
  have h5262117087215617 : Forced 418195493 5262117087215617 := Forced.seed pr5262117087215617 (by decide) (residue_dvd 418195493 5262117087215617 (by decide +kernel))
  have h375865506229687 : Forced 418195493 375865506229687 := Forced.next h5262117087215617 pr375865506229687 (by decide) (by decide)
  have h112131714269 : Forced 418195493 112131714269 := Forced.next h375865506229687 pr112131714269 (by decide) (by decide)
  have h59 : Forced 418195493 59 := Forced.next h112131714269 (by norm_num) (by decide) (by decide)
  have h419 : Forced 418195493 419 := Forced.next h375865506229687 (by norm_num) (by decide) (by decide)
  refine ⟨{59,419}, ?_, ?_⟩
  · intro r hr
    simp only [Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact h59
    · exact h419
  · exact Or.inr ⟨5,(by norm_num),by decide,by decide +kernel⟩

private theorem obs59 : Obstructed 205379 := by
  have h1273181658677249 : Forced 205379 1273181658677249 := Forced.seed pr1273181658677249 (by decide) (residue_dvd 205379 1273181658677249 (by decide +kernel))
  refine ⟨{1273181658677249}, ?_, ?_⟩
  · intro r hr
    simp only [Finset.mem_singleton] at hr
    subst r
    exact h1273181658677249
  · exact Or.inr ⟨5,(by norm_num),by decide,by decide +kernel⟩

private theorem obs67 : Obstructed 67 := by
  have h33502166777857 : Forced 67 33502166777857 := Forced.seed pr33502166777857 (by decide) (residue_dvd 67 33502166777857 (by decide +kernel))
  have h151 : Forced 67 151 := Forced.next h33502166777857 (by norm_num) (by decide) (by decide)
  have h19 : Forced 67 19 := Forced.next h151 (by norm_num) (by decide) (by decide)
  have h110934327079 : Forced 67 110934327079 := Forced.next h33502166777857 pr110934327079 (by decide) (by decide)
  have h109 : Forced 67 109 := Forced.next h110934327079 (by norm_num) (by decide) (by decide)
  refine ⟨{19,109}, ?_, ?_⟩
  · intro r hr
    simp only [Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact h19
    · exact h109
  · exact Or.inr ⟨5,(by norm_num),by decide,by decide +kernel⟩

private theorem obs71 : Obstructed 357911 := by
  have h304741070405633 : Forced 357911 304741070405633 := Forced.seed pr304741070405633 (by decide) (residue_dvd 357911 304741070405633 (by decide +kernel))
  refine ⟨{304741070405633}, ?_, ?_⟩
  · intro r hr
    simp only [Finset.mem_singleton] at hr
    subst r
    exact h304741070405633
  · exact Or.inr ⟨47,(by norm_num),by decide,by decide +kernel⟩

private theorem obs79 : Obstructed 493039 := by
  have h6875951870771201 : Forced 493039 6875951870771201 := Forced.seed pr6875951870771201 (by decide) (residue_dvd 493039 6875951870771201 (by decide +kernel))
  have h1145991978461867 : Forced 493039 1145991978461867 := Forced.next h6875951870771201 pr1145991978461867 (by decide) (by decide)
  have h673 : Forced 493039 673 := Forced.next h1145991978461867 (by norm_num) (by decide) (by decide)
  have h337 : Forced 493039 337 := Forced.next h673 (by norm_num) (by decide) (by decide)
  refine ⟨{337}, ?_, ?_⟩
  · intro r hr
    simp only [Finset.mem_singleton] at hr
    subst r
    exact h337
  · exact Or.inr ⟨13,(by norm_num),by decide,by decide +kernel⟩

private theorem obs97 : Obstructed 97 := by
  have h319782125569 : Forced 97 319782125569 := Forced.seed pr319782125569 (by decide) (residue_dvd 97 319782125569 (by decide +kernel))
  have h31978212557 : Forced 97 31978212557 := Forced.next h319782125569 pr31978212557 (by decide) (by decide)
  have h10853 : Forced 97 10853 := Forced.next h31978212557 pr10853 (by decide) (by decide)
  have h67 : Forced 97 67 := Forced.next h10853 (by norm_num) (by decide) (by decide)
  have h17 : Forced 97 17 := Forced.next h67 (by norm_num) (by decide) (by decide)
  have h491081 : Forced 97 491081 := Forced.next h31978212557 pr491081 (by decide) (by decide)
  have h81847 : Forced 97 81847 := Forced.next h491081 pr81847 (by decide) (by decide)
  have h787 : Forced 97 787 := Forced.next h81847 (by norm_num) (by decide) (by decide)
  have h197 : Forced 97 197 := Forced.next h787 (by norm_num) (by decide) (by decide)
  refine ⟨{10853,17,197}, ?_, ?_⟩
  · intro r hr
    simp only [Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl
    · exact h10853
    · exact h17
    · exact h197
  · exact Or.inl (by decide +kernel)

private theorem obs101 : Obstructed 10201 := by
  have h10782095966209 : Forced 10201 10782095966209 := Forced.seed pr10782095966209 (by decide) (residue_dvd 10201 10782095966209 (by decide +kernel))
  have h8999 : Forced 10201 8999 := Forced.next h10782095966209 (by norm_num) (by decide) (by decide)
  refine ⟨{8999}, ?_, ?_⟩
  · intro r hr
    simp only [Finset.mem_singleton] at hr
    subst r
    exact h8999
  · exact Or.inr ⟨5,(by norm_num),by decide,by decide +kernel⟩

private theorem obs103 : Obstructed 103 := by
  have h7776239617 : Forced 103 7776239617 := Forced.seed pr7776239617 (by decide) (residue_dvd 103 7776239617 (by decide +kernel))
  have h839 : Forced 103 839 := Forced.next h7776239617 (by norm_num) (by decide) (by decide)
  refine ⟨{839,7776239617}, ?_, ?_⟩
  · intro r hr
    simp only [Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact h839
    · exact h7776239617
  · exact Or.inr ⟨7,(by norm_num),by decide,by decide +kernel⟩

private theorem obs109 : Obstructed 109 := by
  have h547 : Forced 109 547 := Forced.fixed
  have h137 : Forced 109 137 := Forced.next h547 (by norm_num) (by decide) (by decide)
  have h34750643306497 : Forced 109 34750643306497 := Forced.seed pr34750643306497 (by decide) (residue_dvd 109 34750643306497 (by decide +kernel))
  have h80070606697 : Forced 109 80070606697 := Forced.next h34750643306497 pr80070606697 (by decide) (by decide)
  refine ⟨{137,80070606697}, ?_, ?_⟩
  · intro r hr
    simp only [Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact h137
    · exact h80070606697
  · exact Or.inr ⟨23,(by norm_num),by decide,by decide +kernel⟩

private theorem obs113 : Obstructed 113 := by
  have h1353145384961 : Forced 113 1353145384961 := Forced.seed pr1353145384961 (by decide) (residue_dvd 113 1353145384961 (by decide +kernel))
  refine ⟨{1353145384961}, ?_, ?_⟩
  · intro r hr
    simp only [Finset.mem_singleton] at hr
    subst r
    exact h1353145384961
  · exact Or.inr ⟨7,(by norm_num),by decide,by decide +kernel⟩

private theorem obs127 : Obstructed 2048383 := by
  have h8591541010433 : Forced 2048383 8591541010433 := Forced.seed pr8591541010433 (by decide) (residue_dvd 2048383 8591541010433 (by decide +kernel))
  have h5419 : Forced 2048383 5419 := Forced.next h8591541010433 (by norm_num) (by decide) (by decide)
  have h203419 : Forced 2048383 203419 := Forced.next h8591541010433 pr203419 (by decide) (by decide)
  refine ⟨{5419,203419}, ?_, ?_⟩
  · intro r hr
    simp only [Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact h5419
    · exact h203419
  · exact Or.inr ⟨5,(by norm_num),by decide,by decide +kernel⟩

private theorem obs131 : Obstructed 131 := by
  have h13186891777 : Forced 131 13186891777 := Forced.seed pr13186891777 (by decide) (residue_dvd 131 13186891777 (by decide +kernel))
  have h6593445889 : Forced 131 6593445889 := Forced.next h13186891777 pr6593445889 (by decide) (by decide)
  have h659344589 : Forced 131 659344589 := Forced.next h6593445889 pr659344589 (by decide) (by decide)
  have h2442017 : Forced 131 2442017 := Forced.next h659344589 pr2442017 (by decide) (by decide)
  have h1109 : Forced 131 1109 := Forced.next h2442017 (by norm_num) (by decide) (by decide)
  have h37 : Forced 131 37 := Forced.next h1109 (by norm_num) (by decide) (by decide)
  have h19 : Forced 131 19 := Forced.next h37 (by norm_num) (by decide) (by decide)
  refine ⟨{19,1109}, ?_, ?_⟩
  · intro r hr
    simp only [Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact h19
    · exact h1109
  · exact Or.inr ⟨5,(by norm_num),by decide,by decide +kernel⟩

private theorem obs151 : Obstructed 151 := by
  have h13933477889 : Forced 151 13933477889 := Forced.seed pr13933477889 (by decide) (residue_dvd 151 13933477889 (by decide +kernel))
  have h4519 : Forced 151 4519 := Forced.next h13933477889 (by norm_num) (by decide) (by decide)
  have h113 : Forced 151 113 := Forced.next h4519 (by norm_num) (by decide) (by decide)
  have h19 : Forced 151 19 := Forced.next h113 (by norm_num) (by decide) (by decide)
  refine ⟨{19,4519}, ?_, ?_⟩
  · intro r hr
    simp only [Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact h19
    · exact h4519
  · exact Or.inr ⟨5,(by norm_num),by decide,by decide +kernel⟩

private theorem obs163 : Obstructed 163 := by
  have h683671553 : Forced 163 683671553 := Forced.seed pr683671553 (by decide) (residue_dvd 163 683671553 (by decide +kernel))
  have h37981753 : Forced 163 37981753 := Forced.next h683671553 pr37981753 (by decide) (by decide)
  have h73 : Forced 163 73 := Forced.next h37981753 (by norm_num) (by decide) (by decide)
  have h37 : Forced 163 37 := Forced.next h73 (by norm_num) (by decide) (by decide)
  have h19 : Forced 163 19 := Forced.next h37 (by norm_num) (by decide) (by decide)
  have h157 : Forced 163 157 := Forced.next h37981753 (by norm_num) (by decide) (by decide)
  have h79 : Forced 163 79 := Forced.next h157 (by norm_num) (by decide) (by decide)
  refine ⟨{19,79}, ?_, ?_⟩
  · intro r hr
    simp only [Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact h19
    · exact h79
  · exact Or.inr ⟨5,(by norm_num),by decide,by decide +kernel⟩

private theorem obs223 : Obstructed 223 := by
  have h935329793 : Forced 223 935329793 := Forced.seed pr935329793 (by decide) (residue_dvd 223 935329793 (by decide +kernel))
  have h22269757 : Forced 223 22269757 := Forced.next h935329793 pr22269757 (by decide) (by decide)
  have h293 : Forced 223 293 := Forced.next h22269757 (by norm_num) (by decide) (by decide)
  refine ⟨{293}, ?_, ?_⟩
  · intro r hr
    simp only [Finset.mem_singleton] at hr
    subst r
    exact h293
  · exact Or.inr ⟨7,(by norm_num),by decide,by decide +kernel⟩

private theorem obs239 : Obstructed 239 := by
  have h6014631937 : Forced 239 6014631937 := Forced.seed pr6014631937 (by decide) (residue_dvd 239 6014631937 (by decide +kernel))
  have h69709 : Forced 239 69709 := Forced.next h6014631937 pr69709 (by decide) (by decide)
  have h6971 : Forced 239 6971 := Forced.next h69709 (by norm_num) (by decide) (by decide)
  have h83 : Forced 239 83 := Forced.next h6971 (by norm_num) (by decide) (by decide)
  refine ⟨{83,6971}, ?_, ?_⟩
  · intro r hr
    simp only [Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact h83
    · exact h6971
  · exact Or.inr ⟨7,(by norm_num),by decide,by decide +kernel⟩

private theorem obs269 : Obstructed 269 := by
  have h4132844863489 : Forced 269 4132844863489 := Forced.seed pr4132844863489 (by decide) (residue_dvd 269 4132844863489 (by decide +kernel))
  have h19 : Forced 269 19 := Forced.next h4132844863489 (by norm_num) (by decide) (by decide)
  have h9203 : Forced 269 9203 := Forced.next h4132844863489 (by norm_num) (by decide) (by decide)
  have h59 : Forced 269 59 := Forced.next h9203 (by norm_num) (by decide) (by decide)
  refine ⟨{19,59}, ?_, ?_⟩
  · intro r hr
    simp only [Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact h19
    · exact h59
  · exact Or.inr ⟨5,(by norm_num),by decide,by decide +kernel⟩

private theorem obs359 : Obstructed 359 := by
  have h5136130768897 : Forced 359 5136130768897 := Forced.seed pr5136130768897 (by decide) (residue_dvd 359 5136130768897 (by decide +kernel))
  have h89 : Forced 359 89 := Forced.next h5136130768897 (by norm_num) (by decide) (by decide)
  have h28854667241 : Forced 359 28854667241 := Forced.next h5136130768897 pr28854667241 (by decide) (by decide)
  have h3807689 : Forced 359 3807689 := Forced.next h28854667241 pr3807689 (by decide) (by decide)
  refine ⟨{89,3807689}, ?_, ?_⟩
  · intro r hr
    simp only [Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact h89
    · exact h3807689
  · exact Or.inr ⟨5,(by norm_num),by decide,by decide +kernel⟩

private theorem obs419 : Obstructed 419 := by
  have h970092183553 : Forced 419 970092183553 := Forced.seed pr970092183553 (by decide) (residue_dvd 419 970092183553 (by decide +kernel))
  have h292667 : Forced 419 292667 := Forced.next h970092183553 pr292667 (by decide) (by decide)
  refine ⟨{292667}, ?_, ?_⟩
  · intro r hr
    simp only [Finset.mem_singleton] at hr
    subst r
    exact h292667
  · exact Or.inr ⟨29,(by norm_num),by decide,by decide +kernel⟩

private theorem obs439 : Obstructed 439 := by
  have h95747571713 : Forced 439 95747571713 := Forced.seed pr95747571713 (by decide) (residue_dvd 439 95747571713 (by decide +kernel))
  have h45403 : Forced 439 45403 := Forced.next h95747571713 pr45403 (by decide) (by decide)
  have h11351 : Forced 439 11351 := Forced.next h45403 pr11351 (by decide) (by decide)
  have h43 : Forced 439 43 := Forced.next h11351 (by norm_num) (by decide) (by decide)
  have h131 : Forced 439 131 := Forced.next h95747571713 (by norm_num) (by decide) (by decide)
  refine ⟨{43,131}, ?_, ?_⟩
  · intro r hr
    simp only [Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact h43
    · exact h131
  · exact Or.inr ⟨11,(by norm_num),by decide,by decide +kernel⟩

private theorem obs463 : Obstructed 463 := by
  have h5423901966337 : Forced 463 5423901966337 := Forced.seed pr5423901966337 (by decide) (residue_dvd 463 5423901966337 (by decide +kernel))
  have h44979533 : Forced 463 44979533 := Forced.next h5423901966337 pr44979533 (by decide) (by decide)
  have h34231 : Forced 463 34231 := Forced.next h44979533 pr34231 (by decide) (by decide)
  have h389 : Forced 463 389 := Forced.next h34231 (by norm_num) (by decide) (by decide)
  have h60293 : Forced 463 60293 := Forced.next h5423901966337 pr60293 (by decide) (by decide)
  refine ⟨{389,60293}, ?_, ?_⟩
  · intro r hr
    simp only [Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact h389
    · exact h60293
  · exact Or.inr ⟨13,(by norm_num),by decide,by decide +kernel⟩

private theorem obs499 : Obstructed 499 := by
  have h1218101379073 : Forced 499 1218101379073 := Forced.seed pr1218101379073 (by decide) (residue_dvd 499 1218101379073 (by decide +kernel))
  have h40166899 : Forced 499 40166899 := Forced.next h1218101379073 pr40166899 (by decide) (by decide)
  refine ⟨{40166899}, ?_, ?_⟩
  · intro r hr
    simp only [Finset.mem_singleton] at hr
    subst r
    exact h40166899
  · exact Or.inr ⟨5,(by norm_num),by decide,by decide +kernel⟩

private theorem obs541 : Obstructed 541 := by
  have h322214821889 : Forced 541 322214821889 := Forced.seed pr322214821889 (by decide) (residue_dvd 541 322214821889 (by decide +kernel))
  have h1433 : Forced 541 1433 := Forced.next h322214821889 (by norm_num) (by decide) (by decide)
  have h239 : Forced 541 239 := Forced.next h1433 (by norm_num) (by decide) (by decide)
  refine ⟨{239,322214821889}, ?_, ?_⟩
  · intro r hr
    simp only [Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact h239
    · exact h322214821889
  · exact Or.inr ⟨5,(by norm_num),by decide,by decide +kernel⟩

private theorem obs563 : Obstructed 563 := by
  have h7084179457 : Forced 563 7084179457 := Forced.seed pr7084179457 (by decide) (residue_dvd 563 7084179457 (by decide +kernel))
  have h1283831 : Forced 563 1283831 := Forced.next h7084179457 pr1283831 (by decide) (by decide)
  have h1621 : Forced 563 1621 := Forced.next h1283831 (by norm_num) (by decide) (by decide)
  have h811 : Forced 563 811 := Forced.next h1621 (by norm_num) (by decide) (by decide)
  have h29 : Forced 563 29 := Forced.next h811 (by norm_num) (by decide) (by decide)
  have h89 : Forced 563 89 := Forced.next h7084179457 (by norm_num) (by decide) (by decide)
  refine ⟨{29,89}, ?_, ?_⟩
  · intro r hr
    simp only [Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact h29
    · exact h89
  · exact Or.inr ⟨5,(by norm_num),by decide,by decide +kernel⟩

private theorem obs599 : Obstructed 599 := by
  have h37685821441 : Forced 599 37685821441 := Forced.seed pr37685821441 (by decide) (residue_dvd 599 37685821441 (by decide +kernel))
  have h5626429 : Forced 599 5626429 := Forced.next h37685821441 pr5626429 (by decide) (by decide)
  have h13723 : Forced 599 13723 := Forced.next h5626429 pr13723 (by decide) (by decide)
  have h73 : Forced 599 73 := Forced.next h13723 (by norm_num) (by decide) (by decide)
  have h37 : Forced 599 37 := Forced.next h73 (by norm_num) (by decide) (by decide)
  have h19 : Forced 599 19 := Forced.next h37 (by norm_num) (by decide) (by decide)
  refine ⟨{19,5626429}, ?_, ?_⟩
  · intro r hr
    simp only [Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact h19
    · exact h5626429
  · exact Or.inr ⟨5,(by norm_num),by decide,by decide +kernel⟩

private theorem obs613 : Obstructed 613 := by
  have h3666400509953 : Forced 613 3666400509953 := Forced.seed pr3666400509953 (by decide) (residue_dvd 613 3666400509953 (by decide +kernel))
  have h2027 : Forced 613 2027 := Forced.next h3666400509953 (by norm_num) (by decide) (by decide)
  refine ⟨{2027}, ?_, ?_⟩
  · intro r hr
    simp only [Finset.mem_singleton] at hr
    subst r
    exact h2027
  · exact Or.inr ⟨13,(by norm_num),by decide,by decide +kernel⟩

private theorem obs659 : Obstructed 659 := by
  have h5528092673 : Forced 659 5528092673 := Forced.seed pr5528092673 (by decide) (residue_dvd 659 5528092673 (by decide +kernel))
  have h19 : Forced 659 19 := Forced.next h5528092673 (by norm_num) (by decide) (by decide)
  have h59 : Forced 659 59 := Forced.next h5528092673 (by norm_num) (by decide) (by decide)
  refine ⟨{19,59}, ?_, ?_⟩
  · intro r hr
    simp only [Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact h19
    · exact h59
  · exact Or.inr ⟨5,(by norm_num),by decide,by decide +kernel⟩

private theorem obs709 : Obstructed 709 := by
  have h44606423041 : Forced 709 44606423041 := Forced.seed pr44606423041 (by decide) (residue_dvd 709 44606423041 (by decide +kernel))
  have h22303211521 : Forced 709 22303211521 := Forced.next h44606423041 pr22303211521 (by decide) (by decide)
  have h586926619 : Forced 709 586926619 := Forced.next h22303211521 pr586926619 (by decide) (by decide)
  have h199 : Forced 709 199 := Forced.next h586926619 (by norm_num) (by decide) (by decide)
  refine ⟨{199}, ?_, ?_⟩
  · intro r hr
    simp only [Finset.mem_singleton] at hr
    subst r
    exact h199
  · exact Or.inr ⟨5,(by norm_num),by decide,by decide +kernel⟩

private theorem obs743 : Obstructed 743 := by
  have h81025564673 : Forced 743 81025564673 := Forced.seed pr81025564673 (by decide) (residue_dvd 743 81025564673 (by decide +kernel))
  have h167 : Forced 743 167 := Forced.next h81025564673 (by norm_num) (by decide) (by decide)
  have h3515819 : Forced 743 3515819 := Forced.next h81025564673 pr3515819 (by decide) (by decide)
  refine ⟨{167,3515819}, ?_, ?_⟩
  · intro r hr
    simp only [Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact h167
    · exact h3515819
  · exact Or.inr ⟨7,(by norm_num),by decide,by decide +kernel⟩

private theorem obs757 : Obstructed 757 := by
  have h304808460289 : Forced 757 304808460289 := Forced.seed pr304808460289 (by decide) (residue_dvd 757 304808460289 (by decide +kernel))
  have h743435269 : Forced 757 743435269 := Forced.next h304808460289 pr743435269 (by decide) (by decide)
  have h13297 : Forced 757 13297 := Forced.next h743435269 pr13297 (by decide) (by decide)
  have h109 : Forced 757 109 := Forced.next h13297 (by norm_num) (by decide) (by decide)
  refine ⟨{109,743435269}, ?_, ?_⟩
  · intro r hr
    simp only [Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact h109
    · exact h743435269
  · exact Or.inr ⟨5,(by norm_num),by decide,by decide +kernel⟩

private theorem obs823 : Obstructed 823 := by
  have h3451912193 : Forced 823 3451912193 := Forced.seed pr3451912193 (by decide) (residue_dvd 823 3451912193 (by decide +kernel))
  have h575318699 : Forced 823 575318699 := Forced.next h3451912193 pr575318699 (by decide) (by decide)
  refine ⟨{575318699}, ?_, ?_⟩
  · intro r hr
    simp only [Finset.mem_singleton] at hr
    subst r
    exact h575318699
  · exact Or.inr ⟨5,(by norm_num),by decide,by decide +kernel⟩

private theorem obs839 : Obstructed 839 := by
  have h52785315841 : Forced 839 52785315841 := Forced.seed pr52785315841 (by decide) (residue_dvd 839 52785315841 (by decide +kernel))
  have h198441037 : Forced 839 198441037 := Forced.next h52785315841 pr198441037 (by decide) (by decide)
  have h99220519 : Forced 839 99220519 := Forced.next h198441037 pr99220519 (by decide) (by decide)
  refine ⟨{99220519,52785315841}, ?_, ?_⟩
  · intro r hr
    simp only [Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact h99220519
    · exact h52785315841
  · exact Or.inr ⟨7,(by norm_num),by decide,by decide +kernel⟩

private theorem obs853 : Obstructed 853 := by
  have h3577741313 : Forced 853 3577741313 := Forced.seed pr3577741313 (by decide) (residue_dvd 853 3577741313 (by decide +kernel))
  have h129263 : Forced 853 129263 := Forced.next h3577741313 pr129263 (by decide) (by decide)
  have h2693 : Forced 853 2693 := Forced.next h129263 (by norm_num) (by decide) (by decide)
  have h449 : Forced 853 449 := Forced.next h2693 (by norm_num) (by decide) (by decide)
  refine ⟨{449}, ?_, ?_⟩
  · intro r hr
    simp only [Finset.mem_singleton] at hr
    subst r
    exact h449
  · exact Or.inr ⟨5,(by norm_num),by decide,by decide +kernel⟩

private theorem obs857 : Obstructed 857 := by
  have h32350666753 : Forced 857 32350666753 := Forced.seed pr32350666753 (by decide) (residue_dvd 857 32350666753 (by decide +kernel))
  have h138427 : Forced 857 138427 := Forced.next h32350666753 pr138427 (by decide) (by decide)
  have h34607 : Forced 857 34607 := Forced.next h138427 pr34607 (by decide) (by decide)
  have h103 : Forced 857 103 := Forced.next h34607 (by norm_num) (by decide) (by decide)
  have h13 : Forced 857 13 := Forced.next h103 (by norm_num) (by decide) (by decide)
  have h16693 : Forced 857 16693 := Forced.next h32350666753 pr16693 (by decide) (by decide)
  have h491 : Forced 857 491 := Forced.next h16693 (by norm_num) (by decide) (by decide)
  have h41 : Forced 857 41 := Forced.next h491 (by norm_num) (by decide) (by decide)
  refine ⟨{13,41}, ?_, ?_⟩
  · intro r hr
    simp only [Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact h13
    · exact h41
  · exact Or.inr ⟨7,(by norm_num),by decide,by decide +kernel⟩

private theorem obs859 : Obstructed 859 := by
  have h1210576797697 : Forced 859 1210576797697 := Forced.seed pr1210576797697 (by decide) (residue_dvd 859 1210576797697 (by decide +kernel))
  have h2643180781 : Forced 859 2643180781 := Forced.next h1210576797697 pr2643180781 (by decide) (by decide)
  have h6323399 : Forced 859 6323399 := Forced.next h2643180781 pr6323399 (by decide) (by decide)
  refine ⟨{6323399}, ?_, ?_⟩
  · intro r hr
    simp only [Finset.mem_singleton] at hr
    subst r
    exact h6323399
  · exact Or.inr ⟨5,(by norm_num),by decide,by decide +kernel⟩

private theorem obs881 : Obstructed 881 := by
  have h240186818561 : Forced 881 240186818561 := Forced.seed pr240186818561 (by decide) (residue_dvd 881 240186818561 (by decide +kernel))
  refine ⟨{240186818561}, ?_, ?_⟩
  · intro r hr
    simp only [Finset.mem_singleton] at hr
    subst r
    exact h240186818561
  · exact Or.inr ⟨17,(by norm_num),by decide,by decide +kernel⟩

private theorem obs929 : Obstructed 929 := by
  have h163653353473 : Forced 929 163653353473 := Forced.seed pr163653353473 (by decide) (residue_dvd 929 163653353473 (by decide +kernel))
  have h6294359749 : Forced 929 6294359749 := Forced.next h163653353473 pr6294359749 (by decide) (by decide)
  refine ⟨{6294359749}, ?_, ?_⟩
  · intro r hr
    simp only [Finset.mem_singleton] at hr
    subst r
    exact h6294359749
  · exact Or.inr ⟨5,(by norm_num),by decide,by decide +kernel⟩

private theorem obs971 : Obstructed 971 := by
  have h232142143489 : Forced 971 232142143489 := Forced.seed pr232142143489 (by decide) (residue_dvd 971 232142143489 (by decide +kernel))
  have h23214214349 : Forced 971 23214214349 := Forced.next h232142143489 pr23214214349 (by decide) (by decide)
  refine ⟨{23214214349}, ?_, ?_⟩
  · intro r hr
    simp only [Finset.mem_singleton] at hr
    subst r
    exact h23214214349
  · exact Or.inr ⟨5,(by norm_num),by decide,by decide +kernel⟩

private theorem obs991 : Obstructed 991 := by
  have h602700513281 : Forced 991 602700513281 := Forced.seed pr602700513281 (by decide) (residue_dvd 991 602700513281 (by decide +kernel))
  have h68597 : Forced 991 68597 := Forced.next h602700513281 pr68597 (by decide) (by decide)
  refine ⟨{68597,602700513281}, ?_, ?_⟩
  · intro r hr
    simp only [Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact h68597
    · exact h602700513281
  · exact Or.inr ⟨103,(by norm_num),by decide,by decide +kernel⟩

private theorem obs997 : Obstructed 997 := by
  have h16726884353 : Forced 997 16726884353 := Forced.seed pr16726884353 (by decide) (residue_dvd 997 16726884353 (by decide +kernel))
  have h18839 : Forced 997 18839 := Forced.next h16726884353 pr18839 (by decide) (by decide)
  have h157 : Forced 997 157 := Forced.next h18839 (by norm_num) (by decide) (by decide)
  have h79 : Forced 997 79 := Forced.next h157 (by norm_num) (by decide) (by decide)
  refine ⟨{79,18839}, ?_, ?_⟩
  · intro r hr
    simp only [Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact h79
    · exact h18839
  · exact Or.inr ⟨5,(by norm_num),by decide,by decide +kernel⟩

private theorem obs1021 : Obstructed 1021 := by
  have h547 : Forced 1021 547 := Forced.fixed
  have h137 : Forced 1021 137 := Forced.next h547 (by norm_num) (by decide) (by decide)
  have h51388612609 : Forced 1021 51388612609 := Forced.seed pr51388612609 (by decide) (residue_dvd 1021 51388612609 (by decide +kernel))
  have h457 : Forced 1021 457 := Forced.next h51388612609 (by norm_num) (by decide) (by decide)
  have h229 : Forced 1021 229 := Forced.next h457 (by norm_num) (by decide) (by decide)
  refine ⟨{137,229}, ?_, ?_⟩
  · intro r hr
    simp only [Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact h137
    · exact h229
  · exact Or.inr ⟨23,(by norm_num),by decide,by decide +kernel⟩

private theorem obs1049 : Obstructed 1049 := by
  have h6172954329089 : Forced 1049 6172954329089 := Forced.seed pr6172954329089 (by decide) (residue_dvd 1049 6172954329089 (by decide +kernel))
  have h19 : Forced 1049 19 := Forced.next h6172954329089 (by norm_num) (by decide) (by decide)
  have h269 : Forced 1049 269 := Forced.next h6172954329089 (by norm_num) (by decide) (by decide)
  refine ⟨{19,269}, ?_, ?_⟩
  · intro r hr
    simp only [Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact h19
    · exact h269
  · exact Or.inr ⟨5,(by norm_num),by decide,by decide +kernel⟩

private theorem obs1051 : Obstructed 1051 := by
  have h608333463553 : Forced 1051 608333463553 := Forced.seed pr608333463553 (by decide) (residue_dvd 1051 608333463553 (by decide +kernel))
  have h727 : Forced 1051 727 := Forced.next h608333463553 (by norm_num) (by decide) (by decide)
  have h13 : Forced 1051 13 := Forced.next h727 (by norm_num) (by decide) (by decide)
  have h107251 : Forced 1051 107251 := Forced.next h608333463553 pr107251 (by decide) (by decide)
  have h26813 : Forced 1051 26813 := Forced.next h107251 pr26813 (by decide) (by decide)
  have h41 : Forced 1051 41 := Forced.next h26813 (by norm_num) (by decide) (by decide)
  refine ⟨{13,41}, ?_, ?_⟩
  · intro r hr
    simp only [Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact h13
    · exact h41
  · exact Or.inr ⟨7,(by norm_num),by decide,by decide +kernel⟩

private theorem obs1069 : Obstructed 1069 := by
  have h4483710977 : Forced 1069 4483710977 := Forced.seed pr4483710977 (by decide) (residue_dvd 1069 4483710977 (by decide +kernel))
  have h101 : Forced 1069 101 := Forced.next h4483710977 (by norm_num) (by decide) (by decide)
  have h238673 : Forced 1069 238673 := Forced.next h4483710977 pr238673 (by decide) (by decide)
  have h39779 : Forced 1069 39779 := Forced.next h238673 pr39779 (by decide) (by decide)
  refine ⟨{101,39779}, ?_, ?_⟩
  · intro r hr
    simp only [Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact h101
    · exact h39779
  · exact Or.inr ⟨17,(by norm_num),by decide,by decide +kernel⟩

private theorem obs1091 : Obstructed 1091 := by
  have h215071326209 : Forced 1091 215071326209 := Forced.seed pr215071326209 (by decide) (residue_dvd 1091 215071326209 (by decide +kernel))
  have h551464939 : Forced 1091 551464939 := Forced.next h215071326209 pr551464939 (by decide) (by decide)
  refine ⟨{551464939,215071326209}, ?_, ?_⟩
  · intro r hr
    simp only [Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact h551464939
    · exact h215071326209
  · exact Or.inr ⟨13,(by norm_num),by decide,by decide +kernel⟩

private theorem obs1097 : Obstructed 1097 := by
  have h6068918812673 : Forced 1097 6068918812673 := Forced.seed pr6068918812673 (by decide) (residue_dvd 1097 6068918812673 (by decide +kernel))
  have h29 : Forced 1097 29 := Forced.next h6068918812673 (by norm_num) (by decide) (by decide)
  have h4357 : Forced 1097 4357 := Forced.next h6068918812673 (by norm_num) (by decide) (by decide)
  have h2179 : Forced 1097 2179 := Forced.next h4357 (by norm_num) (by decide) (by decide)
  have h109 : Forced 1097 109 := Forced.next h2179 (by norm_num) (by decide) (by decide)
  refine ⟨{29,109}, ?_, ?_⟩
  · intro r hr
    simp only [Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact h29
    · exact h109
  · exact Or.inr ⟨5,(by norm_num),by decide,by decide +kernel⟩

private theorem obs1117 : Obstructed 1117 := by
  have h777716236289 : Forced 1117 777716236289 := Forced.seed pr777716236289 (by decide) (residue_dvd 1117 777716236289 (by decide +kernel))
  have h90327089 : Forced 1117 90327089 := Forced.next h777716236289 pr90327089 (by decide) (by decide)
  refine ⟨{90327089}, ?_, ?_⟩
  · intro r hr
    simp only [Finset.mem_singleton] at hr
    subst r
    exact h90327089
  · exact Or.inr ⟨7,(by norm_num),by decide,by decide +kernel⟩

private theorem obs1123 : Obstructed 1123 := by
  have h471020339201 : Forced 1123 471020339201 := Forced.seed pr471020339201 (by decide) (residue_dvd 1123 471020339201 (by decide +kernel))
  have h641 : Forced 1123 641 := Forced.next h471020339201 (by norm_num) (by decide) (by decide)
  have h107 : Forced 1123 107 := Forced.next h641 (by norm_num) (by decide) (by decide)
  have h6323 : Forced 1123 6323 := Forced.next h471020339201 (by norm_num) (by decide) (by decide)
  have h17 : Forced 1123 17 := Forced.next h6323 (by norm_num) (by decide) (by decide)
  have h2767 : Forced 1123 2767 := Forced.next h471020339201 (by norm_num) (by decide) (by decide)
  have h173 : Forced 1123 173 := Forced.next h2767 (by norm_num) (by decide) (by decide)
  have h29 : Forced 1123 29 := Forced.next h173 (by norm_num) (by decide) (by decide)
  have h5 : Forced 1123 5 := Forced.next h29 (by norm_num) (by decide) (by decide)
  have h547 : Forced 1123 547 := Forced.fixed
  have h137 : Forced 1123 137 := Forced.next h547 (by norm_num) (by decide) (by decide)
  have h23 : Forced 1123 23 := Forced.next h137 (by norm_num) (by decide) (by decide)
  refine ⟨{107,17,5,23,29}, ?_, ?_⟩
  · intro r hr
    simp only [Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact h107
    · exact h17
    · exact h5
    · exact h23
    · exact h29
  · exact Or.inl (by decide +kernel)

private theorem obs1163 : Obstructed 1163 := by
  have h547 : Forced 1163 547 := Forced.fixed
  have h137 : Forced 1163 137 := Forced.next h547 (by norm_num) (by decide) (by decide)
  have h214630924289 : Forced 1163 214630924289 := Forced.seed pr214630924289 (by decide) (residue_dvd 1163 214630924289 (by decide +kernel))
  have h7154364143 : Forced 1163 7154364143 := Forced.next h214630924289 pr7154364143 (by decide) (by decide)
  have h4001 : Forced 1163 4001 := Forced.next h7154364143 (by norm_num) (by decide) (by decide)
  refine ⟨{137,4001}, ?_, ?_⟩
  · intro r hr
    simp only [Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact h137
    · exact h4001
  · exact Or.inr ⟨23,(by norm_num),by decide,by decide +kernel⟩

private theorem obs1171 : Obstructed 1171 := by
  have h34380709889 : Forced 1171 34380709889 := Forced.seed pr34380709889 (by decide) (residue_dvd 1171 34380709889 (by decide +kernel))
  have h5817379 : Forced 1171 5817379 := Forced.next h34380709889 pr5817379 (by decide) (by decide)
  have h290869 : Forced 1171 290869 := Forced.next h5817379 pr290869 (by decide) (by decide)
  have h29 : Forced 1171 29 := Forced.next h290869 (by norm_num) (by decide) (by decide)
  have h59 : Forced 1171 59 := Forced.next h290869 (by norm_num) (by decide) (by decide)
  refine ⟨{29,59}, ?_, ?_⟩
  · intro r hr
    simp only [Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact h29
    · exact h59
  · exact Or.inr ⟨5,(by norm_num),by decide,by decide +kernel⟩

private theorem obs1213 : Obstructed 1213 := by
  have h320524517377 : Forced 1213 320524517377 := Forced.seed pr320524517377 (by decide) (residue_dvd 1213 320524517377 (by decide +kernel))
  have h333185569 : Forced 1213 333185569 := Forced.next h320524517377 pr333185569 (by decide) (by decide)
  have h9161 : Forced 1213 9161 := Forced.next h333185569 (by norm_num) (by decide) (by decide)
  have h509 : Forced 1213 509 := Forced.next h9161 (by norm_num) (by decide) (by decide)
  have h3637 : Forced 1213 3637 := Forced.next h333185569 (by norm_num) (by decide) (by decide)
  refine ⟨{509,3637}, ?_, ?_⟩
  · intro r hr
    simp only [Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact h509
    · exact h3637
  · exact Or.inr ⟨17,(by norm_num),by decide,by decide +kernel⟩

private theorem obs1217 : Obstructed 1217 := by
  have h336894885889 : Forced 1217 336894885889 := Forced.seed pr336894885889 (by decide) (residue_dvd 1217 336894885889 (by decide +kernel))
  have h33689488589 : Forced 1217 33689488589 := Forced.next h336894885889 pr33689488589 (by decide) (by decide)
  have h7333 : Forced 1217 7333 := Forced.next h33689488589 (by norm_num) (by decide) (by decide)
  have h193 : Forced 1217 193 := Forced.next h7333 (by norm_num) (by decide) (by decide)
  have h97 : Forced 1217 97 := Forced.next h193 (by norm_num) (by decide) (by decide)
  refine ⟨{97}, ?_, ?_⟩
  · intro r hr
    simp only [Finset.mem_singleton] at hr
    subst r
    exact h97
  · exact Or.inr ⟨7,(by norm_num),by decide,by decide +kernel⟩

private theorem obs1259 : Obstructed 1259 := by
  have h15841886209 : Forced 1259 15841886209 := Forced.seed pr15841886209 (by decide) (residue_dvd 1259 15841886209 (by decide +kernel))
  have h198197 : Forced 1259 198197 := Forced.next h15841886209 pr198197 (by decide) (by decide)
  refine ⟨{198197}, ?_, ?_⟩
  · intro r hr
    simp only [Finset.mem_singleton] at hr
    subst r
    exact h198197
  · exact Or.inr ⟨11,(by norm_num),by decide,by decide +kernel⟩

private theorem obs1297 : Obstructed 1297 := by
  have h5440012289 : Forced 1297 5440012289 := Forced.seed pr5440012289 (by decide) (residue_dvd 1297 5440012289 (by decide +kernel))
  have h60444581 : Forced 1297 60444581 := Forced.next h5440012289 pr60444581 (by decide) (by decide)
  refine ⟨{60444581}, ?_, ?_⟩
  · intro r hr
    simp only [Finset.mem_singleton] at hr
    subst r
    exact h60444581
  · exact Or.inr ⟨11,(by norm_num),by decide,by decide +kernel⟩

private theorem obs1303 : Obstructed 1303 := by
  have h49186603009 : Forced 1303 49186603009 := Forced.seed pr49186603009 (by decide) (residue_dvd 1303 49186603009 (by decide +kernel))
  have h2063 : Forced 1303 2063 := Forced.next h49186603009 (by norm_num) (by decide) (by decide)
  have h43 : Forced 1303 43 := Forced.next h2063 (by norm_num) (by decide) (by decide)
  have h3607 : Forced 1303 3607 := Forced.next h49186603009 (by norm_num) (by decide) (by decide)
  refine ⟨{43,3607}, ?_, ?_⟩
  · intro r hr
    simp only [Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact h43
    · exact h3607
  · exact Or.inr ⟨11,(by norm_num),by decide,by decide +kernel⟩

private theorem obs1327 : Obstructed 1327 := by
  have h400740581377 : Forced 1327 400740581377 := Forced.seed pr400740581377 (by decide) (residue_dvd 1327 400740581377 (by decide +kernel))
  have h200370290689 : Forced 1327 200370290689 := Forced.next h400740581377 pr200370290689 (by decide) (by decide)
  have h38458789 : Forced 1327 38458789 := Forced.next h200370290689 pr38458789 (by decide) (by decide)
  have h4673 : Forced 1327 4673 := Forced.next h38458789 (by norm_num) (by decide) (by decide)
  have h19 : Forced 1327 19 := Forced.next h4673 (by norm_num) (by decide) (by decide)
  have h521 : Forced 1327 521 := Forced.next h200370290689 (by norm_num) (by decide) (by decide)
  have h29 : Forced 1327 29 := Forced.next h521 (by norm_num) (by decide) (by decide)
  refine ⟨{19,29}, ?_, ?_⟩
  · intro r hr
    simp only [Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact h19
    · exact h29
  · exact Or.inr ⟨5,(by norm_num),by decide,by decide +kernel⟩

private theorem obs1373 : Obstructed 1373 := by
  have h86381690881 : Forced 1373 86381690881 := Forced.seed pr86381690881 (by decide) (residue_dvd 1373 86381690881 (by decide +kernel))
  have h591655417 : Forced 1373 591655417 := Forced.next h86381690881 pr591655417 (by decide) (by decide)
  have h89293 : Forced 1373 89293 := Forced.next h591655417 pr89293 (by decide) (by decide)
  have h44647 : Forced 1373 44647 := Forced.next h89293 pr44647 (by decide) (by decide)
  have h5581 : Forced 1373 5581 := Forced.next h44647 (by norm_num) (by decide) (by decide)
  have h2791 : Forced 1373 2791 := Forced.next h5581 (by norm_num) (by decide) (by decide)
  have h349 : Forced 1373 349 := Forced.next h2791 (by norm_num) (by decide) (by decide)
  refine ⟨{349}, ?_, ?_⟩
  · intro r hr
    simp only [Finset.mem_singleton] at hr
    subst r
    exact h349
  · exact Or.inr ⟨5,(by norm_num),by decide,by decide +kernel⟩

/-- Each row (q,j) excludes the divisor q^j of the odd multiplier. -/
private def sieve : List (ℕ × ℕ) := [(3,3), (5,2), (7,1), (11,1), (13,1), (17,5), (19,2), (23,2), (29,2), (37,3), (43,1), (47,1), (53,5), (59,3), (67,1), (71,3), (79,3), (97,1), (101,2), (103,1), (109,1), (113,1), (127,3), (131,1), (151,1), (163,1), (223,1), (239,1), (269,1), (359,1), (419,1), (439,1), (463,1), (499,1), (541,1), (563,1), (599,1), (613,1), (659,1), (709,1), (743,1), (757,1), (823,1), (839,1), (853,1), (857,1), (859,1), (881,1), (929,1), (971,1), (991,1), (997,1), (1021,1), (1049,1), (1051,1), (1069,1), (1091,1), (1097,1), (1117,1), (1123,1), (1163,1), (1171,1), (1213,1), (1217,1), (1259,1), (1297,1), (1303,1), (1327,1), (1373,1)]

private theorem sieve_correct {q j : ℕ} (h : (q,j) ∈ sieve) : Obstructed (q^j) := by
  simp only [sieve,List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · cases h; exact obs3
  · cases h; exact obs5
  · cases h; exact obs7
  · cases h; exact obs11
  · cases h; exact obs13
  · cases h; exact obs17
  · cases h; exact obs19
  · cases h; exact obs23
  · cases h; exact obs29
  · cases h; exact obs37
  · cases h; exact obs43
  · cases h; exact obs47
  · cases h; exact obs53
  · cases h; exact obs59
  · cases h; exact obs67
  · cases h; exact obs71
  · cases h; exact obs79
  · cases h; exact obs97
  · cases h; exact obs101
  · cases h; exact obs103
  · cases h; exact obs109
  · cases h; exact obs113
  · cases h; exact obs127
  · cases h; exact obs131
  · cases h; exact obs151
  · cases h; exact obs163
  · cases h; exact obs223
  · cases h; exact obs239
  · cases h; exact obs269
  · cases h; exact obs359
  · cases h; exact obs419
  · cases h; exact obs439
  · cases h; exact obs463
  · cases h; exact obs499
  · cases h; exact obs541
  · cases h; exact obs563
  · cases h; exact obs599
  · cases h; exact obs613
  · cases h; exact obs659
  · cases h; exact obs709
  · cases h; exact obs743
  · cases h; exact obs757
  · cases h; exact obs823
  · cases h; exact obs839
  · cases h; exact obs853
  · cases h; exact obs857
  · cases h; exact obs859
  · cases h; exact obs881
  · cases h; exact obs929
  · cases h; exact obs971
  · cases h; exact obs991
  · cases h; exact obs997
  · cases h; exact obs1021
  · cases h; exact obs1049
  · cases h; exact obs1051
  · cases h; exact obs1069
  · cases h; exact obs1091
  · cases h; exact obs1097
  · cases h; exact obs1117
  · cases h; exact obs1123
  · cases h; exact obs1163
  · cases h; exact obs1171
  · cases h; exact obs1213
  · cases h; exact obs1217
  · cases h; exact obs1259
  · cases h; exact obs1297
  · cases h; exact obs1303
  · cases h; exact obs1327
  · cases h; exact obs1373

private def smallExp : ℕ → ℕ
  | 3 => 2
  | 5 => 1
  | 17 => 4
  | 19 => 1
  | 23 => 1
  | 29 => 1
  | _ => 0

/-- A concrete unconditional bound when every prime of the odd multiplier is at most 29. -/
private theorem smooth_bound {u : ℕ} (hu : Occurs u) (hb : ∀ q ∈ u.primeFactors, q ≤ 29) :
    u ≤ 47630773485 := by
  have hu0 : u ≠ 0 := by
    intro hz
    have := hu.1
    simp [hz] at this
  have inside : u.primeFactors ⊆ Finset.range 30 :=
    fun q hq => Finset.mem_range.mpr (by have := hb q hq; omega)
  have small : ∀ q : Fin 30, q.val.Prime → q.val ≠ 2 →
      (q.val,smallExp q.val+1) ∈ sieve := by decide +kernel
  calc
    u = ∏ q ∈ u.primeFactors, q^u.factorization q := Nat.prod_primeFactors_pow_factorization hu0
    _ ≤ ∏ q ∈ u.primeFactors, q^smallExp q := by
      apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
      intro q hq
      obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hq
      have qo : q ≠ 2 := by
        rintro rfl
        have hh := Nat.odd_iff.mp hu.1
        have := Nat.mod_eq_zero_of_dvd hd
        omega
      have hx := sieve_correct (small ⟨q,Finset.mem_range.mp (inside hq)⟩ hp qo)
      have hle : u.factorization q ≤ smallExp q := by
        by_contra! hh
        exact excluded hu ((hp.pow_dvd_iff_le_factorization hu0).mpr hh) hx
      exact Nat.pow_le_pow_right hp.pos hle
    _ ≤ ∏ q ∈ Finset.range 30, q^smallExp q := by
      apply Finset.prod_le_prod_of_subset_of_one_le inside (fun _ _ => Nat.zero_le _)
      intro q _ _
      by_cases hz : q=0
      · subst q; decide
      · exact Nat.one_le_pow _ _ (Nat.pos_of_ne_zero hz)
    _ = 47630773485 := by decide +kernel

/-- For an odd multiplier supported on primes at most 29 the prime-power
certificates give this numerical bound independently of both hypotheses. -/
theorem smooth_multiplier_bound {n u : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) (he : n.factorization 3=7)
    (hu : Odd u) (hm : padicValNat 2 n=1048576*u)
    (hb : ∀ q ∈ u.primeFactors, q≤29) : u ≤ 47630773485 :=
  smooth_bound ⟨hu,n,hn,hs,he,hm⟩ hb

/-- Any further certificate can be supplied by tracing primes in an arbitrary
set closed under the seed and successor rules. -/
theorem exclude_by_forced_sources {n u d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) (he : n.factorization 3=7)
    (hu : Odd u) (hm : padicValNat 2 n=1048576*u)
    (cert : ∀ P : Set ℕ, 547 ∈ P →
      (∀ p : ℕ, p.Prime → 3<p → p ∣ 2^(1048576*d)+1 → p ∈ P) →
      (∀ r ∈ P, ∀ p : ℕ, p.Prime → 3<p → p ∣ r+1 → p ∈ P) →
      ∃ S : Finset ℕ, (∀ r ∈ S, r ∈ P) ∧
        (3^8 ∣ ∏ r ∈ S, (r+1) ∨ ∃ t : ℕ, t.Prime ∧ 3<t ∧ t^2 ∣ ∏ r ∈ S, (r+1))) :
    ¬ d ∣ u := by
  intro hd
  apply excluded (u := u) ⟨hu,n,hn,hs,he,hm⟩ hd
  exact cert {p | Forced d p} Forced.fixed (fun _ => Forced.seed)
    (fun _ h _ => Forced.next h)

/-- Each listed prime power is individually excluded as a divisor of the
odd multiplier, independently of the other prime factors of that multiplier. -/
theorem excluded_prime_powers {n u q j : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) (he : n.factorization 3=7)
    (hu : Odd u) (hm : padicValNat 2 n=1048576*u)
    (row : (q,j) ∈ ([(3,3), (5,2), (7,1), (11,1), (13,1), (17,5), (19,2), (23,2), (29,2), (37,3), (43,1), (47,1), (53,5), (59,3), (67,1), (71,3), (79,3), (97,1), (101,2), (103,1), (109,1), (113,1), (127,3), (131,1), (151,1), (163,1), (223,1), (239,1), (269,1), (359,1), (419,1), (439,1), (463,1), (499,1), (541,1), (563,1), (599,1), (613,1), (659,1), (709,1), (743,1), (757,1), (823,1), (839,1), (853,1), (857,1), (859,1), (881,1), (929,1), (971,1), (991,1), (997,1), (1021,1), (1049,1), (1051,1), (1069,1), (1091,1), (1097,1), (1117,1), (1123,1), (1163,1), (1171,1), (1213,1), (1217,1), (1259,1), (1297,1), (1303,1), (1327,1), (1373,1)] : List (ℕ × ℕ))) :
    ¬ q^j ∣ u := fun hd =>
  excluded (u := u) ⟨hu,n,hn,hs,he,hm⟩ hd (sieve_correct row)

/-- Bound the sizes of prime divisors above the finite search range. -/
def H1 : Prop := ∃ B : ℕ, ∀ n u : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) →
    n.factorization 3=7 → Odd u → padicValNat 2 n=1048576*u →
    ∀ q : ℕ, q.Prime → 1373<q → q ∣ u → q≤B

/-- For each unlisted prime above 29, bound its multiplicity separately. -/
def H2 : Prop := ∀ q : ℕ, q.Prime → 29<q → q ∉ ([37, 43, 47, 53, 59, 67, 71, 79, 97, 101, 103, 109, 113, 127, 131, 151, 163, 223, 239, 269, 359, 419, 439, 463, 499, 541, 563, 599, 613, 659, 709, 743, 757, 823, 839, 853, 857, 859, 881, 929, 971, 991, 997, 1021, 1049, 1051, 1069, 1091, 1097, 1117, 1123, 1163, 1171, 1213, 1217, 1259, 1297, 1303, 1327, 1373] : List ℕ) →
    ∃ k : ℕ, ∀ n u : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) →
    n.factorization 3=7 → Odd u → padicValNat 2 n=1048576*u → ¬ q^k ∣ u

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
  classical
  rintro ⟨B,hB⟩ hH
  let M := max B 1373
  have heights (q : ℕ) : ∃ k : ℕ, ∀ u, Occurs u → q.Prime → q ∣ u → ¬ q^k ∣ u := by
    by_cases hq : q.Prime ∧ q ≠ 2
    · by_cases obs : ∃ j, Obstructed (q^j)
      · obtain ⟨j,hj⟩ := obs
        exact ⟨j,fun u hu _ _ hd => excluded hu hd hj⟩
      · have no := not_exists.mp obs
        have hn : q ∉ sieve.map Prod.fst := by
          rintro h
          obtain ⟨⟨a,j⟩,hj,eqn⟩ := List.mem_map.mp h
          change a=q at eqn
          subst a
          exact no j (sieve_correct hj)
        have small : ∀ x : Fin 30, x.val.Prime → x.val ≠ 2 →
            x.val ∈ sieve.map Prod.fst := by decide +kernel
        have large : 29<q := by
          by_contra! le
          exact hn (small ⟨q,by omega⟩ hq.1 hq.2)
        have cover : ([37, 43, 47, 53, 59, 67, 71, 79, 97, 101, 103, 109, 113, 127, 131, 151, 163, 223, 239, 269, 359, 419, 439, 463, 499, 541, 563, 599, 613, 659, 709, 743, 757, 823, 839, 853, 857, 859, 881, 929, 971, 991, 997, 1021, 1049, 1051, 1069, 1091, 1097, 1117, 1123, 1163, 1171, 1213, 1217, 1259, 1297, 1303, 1327, 1373] : List ℕ) ⊆ sieve.map Prod.fst := by decide +kernel
        obtain ⟨k,hk⟩ := hH q hq.1 large (fun mem => hn (cover mem))
        refine ⟨k,?_⟩
        rintro u ⟨ho,n,h,hs,he,hm⟩ _ _
        exact hk n u h hs he ho hm
    · refine ⟨1,fun u hu hprime hd => ?_⟩
      have hodd := hu.1
      have ne : q ≠ 2 := by
        rintro rfl
        rw [Nat.odd_iff] at hodd
        have := Nat.mod_eq_zero_of_dvd hd
        omega
      exact (hq ⟨hprime,ne⟩).elim
  choose K hK using heights
  let T := (Finset.range (M+1)).erase 0
  refine ⟨1048576 * ∏ q ∈ T, q^(K q), fun n hn hs he hm => ?_⟩
  let m := padicValNat 2 n
  let u := 2*(m/2097152)+1
  have mEq : padicValNat 2 n = 1048576*u := by
    have eqn := Nat.div_add_mod m 2097152
    change m % 2097152 = 1048576 at hm
    change m=1048576*(2*(m/2097152)+1)
    omega
  have hu : Occurs u := ⟨⟨_,rfl⟩,n,hn,hs,he,mEq⟩
  have hu0 : u ≠ 0 := by dsimp [u]; omega
  have sub : u.primeFactors ⊆ T := by
    intro q hq
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hq
    have ne : q ≠ 2 := by
      rintro rfl
      have hh := Nat.odd_iff.mp hu.1
      have := Nat.mod_eq_zero_of_dvd hd
      omega
    apply Finset.mem_erase.mpr
    refine ⟨hp.ne_zero,Finset.mem_range.mpr (Nat.lt_succ_of_le ?_)⟩
    by_cases large : 1373<q
    · exact (hB n u hn hs he hu.1 mEq q hp large hd).trans (le_max_left _ _)
    · exact (Nat.le_of_not_gt large).trans (le_max_right _ _)
  rw [mEq]
  apply Nat.mul_le_mul_left
  calc
    u = ∏ q ∈ u.primeFactors, q^u.factorization q := Nat.prod_primeFactors_pow_factorization hu0
    _ ≤ ∏ q ∈ u.primeFactors, q^(K q) := by
      apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
      intro q hq
      obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hq
      have h := hK q u hu hp hd
      have hlt := Nat.lt_of_not_ge (fun hk => h ((hp.pow_dvd_iff_le_factorization hu0).mpr hk))
      exact Nat.pow_le_pow_right hp.pos hlt.le
    _ ≤ ∏ q ∈ T, q^(K q) := by
      apply Finset.prod_le_prod_of_subset_of_one_le sub (fun _ _ => Nat.zero_le _)
      intro q hq _
      exact Nat.one_le_pow _ _ (Nat.pos_of_ne_zero (Finset.mem_erase.mp hq).1)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
