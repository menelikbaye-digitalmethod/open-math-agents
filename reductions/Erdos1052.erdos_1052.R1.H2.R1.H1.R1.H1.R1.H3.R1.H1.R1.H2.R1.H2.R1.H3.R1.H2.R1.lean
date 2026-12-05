import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1

/-!
# Terminal weights in successor-prime trees

Write the binary exponent as 8m. Factor the two component sums and expand
each ordinary prime p into the prime factors of p+1, with multiplicity.
For each positive factor the recursion descends after removing a factor
of two. The unitary-perfect identity determines its terminal counts and
the number of visits to each ordinary prime exactly.

For an odd divisor d of m, the tree rooted at (256^d+1)(1+3^764) must
respect every finite marking budget. If every power of q passes these
tests, every sufficiently late quotient block in its tower must reach a
Mersenne prime larger than any prescribed cutoff.

The two hypotheses concern only arithmetic functions of integers. One
bounds possible prime divisors. The other controls Mersenne leaves along
the remaining prime-power towers.
-/

-- Credit: @Pixelstorm44

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1

/-- The weight of a prime after expanding p into the factors of p+1.
The recursion removes one factor of two before descending. -/
private def primeWeight (g : ℕ → ℕ) (b c p : ℕ) : ℕ :=
  if _h : 3 < p then
    g p + (b + (((p+1)/2).primeFactorsList.attach.map
      (fun r => primeWeight g b c r.val)).sum)
  else if p = 3 then c else if p = 2 then b else 0
termination_by p
decreasing_by
  have le := Nat.le_of_mem_primeFactorsList r.property
  omega

/-- Additive extension, counting prime factors with multiplicity. -/
private def weight (g : ℕ → ℕ) (b c x : ℕ) : ℕ := (x.primeFactorsList.map (primeWeight g b c)).sum

theorem weight_mul (g : ℕ → ℕ) (b c : ℕ) {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    weight g b c (x*y) = weight g b c x + weight g b c y := by
  simpa [weight] using ((Nat.perm_primeFactorsList_mul hx hy).map (primeWeight g b c)).sum_eq

theorem weight_prime (g : ℕ → ℕ) (b c : ℕ) {p : ℕ} (hp : p.Prime) :
    weight g b c p = primeWeight g b c p := by simp [weight,Nat.primeFactorsList_prime hp]

theorem weight_two (g : ℕ → ℕ) (b c : ℕ) : weight g b c 2 = b := by
  rw [weight_prime g b c Nat.prime_two,primeWeight]; simp

theorem weight_three (g : ℕ → ℕ) (b c : ℕ) : weight g b c 3 = c := by
  rw [weight_prime g b c Nat.prime_three,primeWeight]; simp

theorem weight_successor (g : ℕ → ℕ) (b c : ℕ) {p : ℕ} (hp : p.Prime) (hg : 3 < p) :
    g p + weight g b c (p+1) = weight g b c p := by
  have ho := hp.eq_two_or_odd
  have he : p+1 = 2*((p+1)/2) := by omega
  conv_lhs => rw [he, weight_mul g b c (by decide) (by omega), weight_two]
  rw [weight_prime g b c hp,primeWeight,dif_pos hg]
  simp [weight,List.map_subtype]

theorem weight_pow (g : ℕ → ℕ) (b c : ℕ) {x : ℕ} (hx : x ≠ 0) (k : ℕ) :
    weight g b c (x^k) = k * weight g b c x := by
  induction k with
  | zero => simp [weight]
  | succ k ih => rw [pow_succ,weight_mul g b c (pow_ne_zero _ hx) hx,ih,Nat.succ_mul]

private theorem weight_prod (g : ℕ → ℕ) (b c : ℕ) (P : Finset ℕ) (f : ℕ → ℕ)
    (hf : ∀ p ∈ P, f p ≠ 0) :
    weight g b c (∏ p ∈ P, f p) = ∑ p ∈ P, weight g b c (f p) := by
  induction P using Finset.induction_on with
  | empty => simp [weight]
  | insert p P h ih =>
    have h' : ∀ q ∈ P, f q ≠ 0 := fun q hq => hf q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert h,Finset.sum_insert h,weight_mul g b c (hf p (Finset.mem_insert_self ..))
      (Finset.prod_ne_zero_iff.mpr h'),ih h']

/-- Both terminal counts are determined solely by the two nonsimple component sums. -/
theorem root_balance {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) (he : n.factorization 3 = 764)
    (g : ℕ → ℕ) (b c : ℕ) : weight g b c (2^(padicValNat 2 n)+1) + weight g b c (1+3^764) =
      (padicValNat 2 n + 1)*b + 764*c +
      ∑ p ∈ (n.primeFactors.erase 2).erase 3, g p := by
  have simple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr h2 h3
    have hp := Nat.prime_of_mem_primeFactors hr
    have pos := hp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hr)
    have upper : ¬ 2 ≤ n.factorization r := fun h =>
      h3 ((hs r).mp ⟨hp,h2,(hp.pow_dvd_iff_le_factorization hn.2.ne').mpr h⟩)
    omega
  have mem3 := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,
    Nat.dvd_of_factorization_pos (by omega : n.factorization 3 ≠ 0),hn.2.ne'⟩
  obtain ⟨hP,E⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kernel_balance_one hn mem3 (by decide) simple
  rw [he,Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))
  have hp : ∀ p ∈ P, p ≠ 0 := fun p h => (hP p h).1.ne_zero
  have hsp : ∀ p ∈ P, p+1 ≠ 0 := fun _ _ => by omega
  have eqn := congrArg (weight g b c) E
  rw [weight_mul g b c (by positivity) (Finset.prod_ne_zero_iff.mpr hsp),
    weight_mul g b c (by positivity) (by positivity),
    weight_mul g b c (by positivity) (Finset.prod_ne_zero_iff.mpr hp),
    weight_mul g b c (by positivity) (by positivity),
    weight_pow g b c (by decide : 2 ≠ 0), weight_pow g b c (by decide : 3 ≠ 0),
    weight_two,weight_three,weight_prod g b c P _ hsp,weight_prod g b c P _ hp] at eqn
  have seteq : (n.primeFactors.erase 2).erase 3 = P := by
    ext x
    simp [P,Finset.mem_erase,and_comm]
  rw [seteq]
  have cancel : (∑ p ∈ P, g p) + (∑ p ∈ P, weight g b c (p+1)) = ∑ p ∈ P, weight g b c p := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p h
    obtain ⟨pr,two⟩ := hP p h
    have t := (Finset.mem_filter.mp h).2
    simp only [Finset.mem_singleton] at t
    have := pr.two_le
    exact weight_successor g b c pr (by omega)
  omega

private def binarySeed (d : ℕ) : ℕ := 256^d+1

private def roots (d : ℕ) : ℕ := binarySeed d * (1+3^764)

private def visits (p x : ℕ) : ℕ := weight (fun r => if p=r then 1 else 0) 0 0 x

theorem weight_le_of_dvd (g : ℕ → ℕ) (b c : ℕ) {x y : ℕ} (hy : y ≠ 0) (hd : x ∣ y) :
    weight g b c x ≤ weight g b c y := by
  obtain ⟨t,rfl⟩ := hd
  rw [weight_mul g b c (left_ne_zero_of_mul hy) (right_ne_zero_of_mul hy)]
  omega

private theorem seed_dvd {d m : ℕ} (hm : Odd m) (hd : d ∣ m) : binarySeed d ∣ binarySeed m := by
  obtain ⟨t,rfl⟩ := hd
  have h := (Nat.odd_mul.mp hm).2.nat_add_dvd_pow_add_pow (256^d) 1
  simpa [binarySeed,← pow_mul] using h

private theorem collected {n m : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) (he : n.factorization 3 = 764)
    (ha : padicValNat 2 n = 8*m) (g : ℕ → ℕ) (b c : ℕ) :
    weight g b c (roots m) = (8*m+1)*b + 764*c +
      ∑ p ∈ (n.primeFactors.erase 2).erase 3, g p := by
  have eqn := root_balance hn hs he g b c
  rw [ha,pow_mul,show (2:ℕ)^8 = 256 by decide] at eqn
  simpa only [roots,binarySeed,weight_mul g b c (by positivity : 256^m+1 ≠ 0)
    (by positivity : 1+3^764 ≠ 0)] using eqn

/-- The recursion recovers membership in the ordinary prime support. -/
theorem visits_eq_indicator {n m : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) (he : n.factorization 3 = 764)
    (ha : padicValNat 2 n = 8*m) (r : ℕ) :
    visits r (roots m) = if r ∈ (n.primeFactors.erase 2).erase 3 then 1 else 0 := by
  simpa [visits] using collected hn hs he ha (fun p => if r=p then 1 else 0) 0 0

/-- Every finitely supported nonnegative marking fits its supply of ordinary
primes and the 764 available copies of three. -/
private def Fits (d : ℕ) : Prop :=
  ∀ (g : ℕ → ℕ) (B c : ℕ), (∀ p, B < p → g p = 0) →
    weight g 0 c (roots d) ≤ 764*c + ∑ p ∈ Finset.range (B+1), g p

theorem fits_divisors {n m : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) (he : n.factorization 3 = 764)
    (hm : Odd m) (ha : padicValNat 2 n = 8*m) {d : ℕ} (hd : d ∣ m) : Fits d := by
  classical
  intro g B c supp
  let P := (n.primeFactors.erase 2).erase 3
  have sub : (∑ p ∈ P, g p) ≤ ∑ p ∈ Finset.range (B+1), g p := by
    calc
      _ = ∑ p ∈ P.filter (· ≤ B), g p := by
        symm
        apply Finset.sum_subset (Finset.filter_subset ..)
        intro p hp h
        apply supp
        by_contra! hl
        exact h (Finset.mem_filter.mpr ⟨hp,hl⟩)
      _ ≤ _ := Finset.sum_le_sum_of_subset (fun p hp =>
        Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hp).2; omega))
  have droot : roots d ∣ roots m := mul_dvd_mul (seed_dvd hm hd) (dvd_refl _)
  have le := weight_le_of_dvd g 0 c (by unfold roots binarySeed; positivity : roots m ≠ 0) droot
  rw [collected hn hs he ha g 0 c] at le
  change (∑ p ∈ (n.primeFactors.erase 2).erase 3, g p) ≤ _ at sub
  omega

private def ternary (x : ℕ) : ℕ := weight (fun _ => 0) 0 1 x

theorem ternary_le_size {x : ℕ} (hx : 0 < x) : 3^(ternary x) ≤ x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases h1 : x = 1
    · subst x; simp [ternary,weight]
    by_cases pr : x.Prime
    · by_cases h2 : x = 2
      · subst x; simp [ternary,weight_two]
      by_cases h3 : x = 3
      · subst x; simp [ternary,weight_three]
      have big : 3 < x := by omega
      have ho := pr.eq_two_or_odd
      have eqn : x+1 = 2*((x+1)/2) := by omega
      have h := weight_successor (fun _ => 0) 0 1 pr big
      rw [eqn,weight_mul _ _ _ (by decide) (by omega),weight_two] at h
      change 3^(weight (fun _ => 0) 0 1 x) ≤ x
      simp only [Nat.zero_add] at h
      rw [← h]
      exact (ih _ (by omega) (by omega)).trans (by omega)
    · obtain ⟨u,v,hu,hv,eqn⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega)).mp pr
      have nz : u*v ≠ 0 := eqn ▸ hx.ne'
      have zu := left_ne_zero_of_mul nz
      have zv := right_ne_zero_of_mul nz
      rw [← eqn,ternary,weight_mul _ _ _ zu zv,pow_add]
      exact Nat.mul_le_mul (ih u hu (Nat.pos_of_ne_zero zu)) (ih v hv (Nat.pos_of_ne_zero zv))

/-- The remaining binary quotient must supply between two and 761 copies
of three, independently of the unknown factorization of the fixed cofactor. -/
theorem ternary_remainder {n m : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) (he : n.factorization 3 = 764)
    (hm : Odd m) (ha : padicValNat 2 n = 8*m) :
    let C := (1+3^764)/82
    let F := binarySeed m / 257
    ternary F + ternary C = 761 ∧ 2 ≤ ternary F := by
  let C : ℕ := (1+3^764)/82
  let F := binarySeed m / 257
  have hC : (1+3^764 : ℕ) = 82*C := by decide +kernel
  have zC : C ≠ 0 := by decide +kernel
  have hd : 257 ∣ binarySeed m := seed_dvd (d:=1) hm (one_dvd m)
  have hF : binarySeed m = 257*F := (Nat.mul_div_cancel' hd).symm
  have zF : F ≠ 0 := by
    have pos : 0 < binarySeed m := by unfold binarySeed; positivity
    omega
  have w1 : ternary 257 = 2 := by decide +kernel
  have w2 : ternary 82 = 1 := by decide +kernel
  have eqn := collected hn hs he ha (fun _ => 0) 0 1
  rw [roots,weight_mul _ _ _ (by unfold binarySeed; positivity) (by positivity),
    hF,hC,weight_mul _ _ _ (by decide) zF,weight_mul _ _ _ (by decide) zC] at eqn
  simp only [Nat.mul_zero,Nat.zero_add,Nat.mul_one,Finset.sum_const_zero,Nat.add_zero] at eqn
  change ternary 257 + ternary F + (ternary 82 + ternary C) = 764 at eqn
  have bound := ternary_le_size (Nat.pos_of_ne_zero zC)
  have cap : ternary C < 760 := by
    by_contra! h
    have lo := Nat.pow_le_pow_right (by decide : 0 < 3) h
    exact (by decide +kernel : ¬ 3^760 ≤ C) (lo.trans bound)
  change ternary F + ternary C = 761 ∧ 2 ≤ ternary F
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

private theorem pr457229 : Nat.Prime 457229 := by
  apply primeCert 457229 2 [(2, 2), (151, 1), (757, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr457024161409 : Nat.Prime 457024161409 := by
  apply primeCert 457024161409 11 [(2, 7), (3, 1), (19, 1), (137, 1), (457229, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact pr457229

private theorem pr38219 : Nat.Prime 38219 := by
  apply primeCert 38219 2 [(2, 1), (97, 1), (197, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr17504303 : Nat.Prime 17504303 := by
  apply primeCert 17504303 5 [(2, 1), (229, 1), (38219, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact pr38219

private theorem pr934309676929 : Nat.Prime 934309676929 := by
  apply primeCert 934309676929 11 [(2, 7), (3, 1), (139, 1), (17504303, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact pr17504303

private theorem pr3152147041 : Nat.Prime 3152147041 := by
  apply primeCert 3152147041 11 [(2, 5), (3, 2), (5, 1), (7, 1), (179, 1), (1747, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
private theorem repeated_visit {d p t u : ℕ} (hp : p.Prime) (big : 3 < p)
    (un : u ≠ 0) (base : p*u ∣ roots d) (child : t ∣ p+1)
    (first : 0 < visits t t) (second : 0 < visits t u) : ¬ Fits d := by
  intro fits
  let g := fun r : ℕ => if t=r then 1 else 0
  have cap := fits g t 0 (by intro r hr; simp [g,show t ≠ r by omega])
  have lim : visits t (roots d) ≤ 1 := by simpa [g,visits] using cap
  have edge := weight_successor g 0 0 hp big
  have hit := weight_le_of_dvd g 0 0 (by omega : p+1 ≠ 0) child
  have both := weight_le_of_dvd g 0 0 (by unfold roots binarySeed; positivity : roots d ≠ 0) base
  rw [weight_mul _ _ _ hp.ne_zero un] at both
  change 0 < weight g 0 0 t at first
  change 0 < weight g 0 0 u at second
  change weight g 0 0 (roots d) ≤ 1 at lim
  omega

/-- Three first-level obstructions to the finite marking tests. The large
seed primes were located using FactorDB and certified above. -/
theorem three_obstructions : ¬ Fits 137 ∧ ¬ Fits 139 ∧ ¬ Fits 179 := by
  refine ⟨?_,?_,?_⟩
  · exact repeated_visit (p:=457024161409) (t:=257) (u:=257) pr457024161409 (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
  · exact repeated_visit (p:=934309676929) (t:=7) (u:=41) pr934309676929 (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
  · exact repeated_visit (p:=3152147041) (t:=11) (u:=257) pr3152147041 (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

/-- The contribution from a single step in the q-power tower. -/
private def block (q j : ℕ) : ℕ := binarySeed (q^(j+1)) / binarySeed (q^j)

private def IsLeaf (p : ℕ) : Prop := p.Prime ∧ 3 < p ∧ ∃ k : ℕ, p+1 = 2^k

private def mark (B p : ℕ) : ℕ := if p ≤ B then 1 else 0

/-- A non-power of two that spends no ternary weight and visits no small
ordinary prime must reach a Mersenne prime beyond the cutoff. -/
theorem leaf_of_zero (B : ℕ) {x : ℕ} (hx : x ≠ 0) (np : ¬ ∃ k : ℕ, x = 2^k)
    (zero : weight (mark B) 0 1 x = 0) :
    ∃ p : ℕ, B < p ∧ IsLeaf p ∧ 0 < visits p x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    have h1 : x ≠ 1 := fun h => np ⟨0,by simpa using h⟩
    by_cases pr : x.Prime
    · have h2 : x ≠ 2 := fun h => np ⟨1,by simpa using h⟩
      have h3 : x ≠ 3 := by rintro rfl; simp [weight_three] at zero
      have big : 3 < x := by omega
      have h := weight_successor (mark B) 0 1 pr big
      rw [zero] at h
      by_cases pow : ∃ k : ℕ, x+1 = 2^k
      · have beyond : B < x := by
          by_contra! le
          simp [mark,le] at h
        refine ⟨x,beyond,⟨pr,big,pow⟩,?_⟩
        have seen := weight_successor (fun r => if x=r then 1 else 0) 0 0 pr big
        simp only [if_true] at seen
        unfold visits
        omega
      · let y := (x+1)/2
        have odd := pr.eq_two_or_odd
        have eqn : x+1 = 2*y := by dsimp [y]; omega
        have ny : ¬ ∃ k : ℕ, y = 2^k := by
          rintro ⟨k,hk⟩
          exact pow ⟨k+1,by rw [eqn,hk,pow_succ']⟩
        have yp : 0 < y := by dsimp [y]; omega
        have lt : y < x := by dsimp [y]; omega
        have yz : weight (mark B) 0 1 y = 0 := by
          rw [eqn,weight_mul _ _ _ (by decide) yp.ne',weight_two] at h
          omega
        obtain ⟨p,pl,leaf,seen⟩ := ih y lt yp.ne' ny yz
        refine ⟨p,pl,leaf,?_⟩
        have trans := weight_successor (fun r => if p=r then 1 else 0) 0 0 pr big
        rw [eqn,weight_mul _ _ _ (by decide) yp.ne',weight_two] at trans
        unfold visits at *
        omega
    · obtain ⟨u,v,ult,vlt,eqn⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega)).mp pr
      have nz : u*v ≠ 0 := eqn ▸ hx
      have zu := left_ne_zero_of_mul nz
      have zv := right_ne_zero_of_mul nz
      rw [← eqn,weight_mul _ _ _ zu zv] at zero
      have step (y : ℕ) (lt : y < x) (z : y ≠ 0) (hd : y ∣ x)
          (hw : weight (mark B) 0 1 y = 0) (ny : ¬ ∃ k : ℕ, y=2^k) :
          ∃ p : ℕ, B < p ∧ IsLeaf p ∧ 0 < visits p x := by
        obtain ⟨p,hp,hl,hv⟩ := ih y lt z ny hw
        exact ⟨p,hp,hl,hv.trans_le (weight_le_of_dvd _ _ _ hx hd)⟩
      by_cases up : ∃ k : ℕ, u=2^k
      · apply step v vlt zv (eqn ▸ dvd_mul_left v u) (by omega)
        rintro ⟨k,hk⟩
        obtain ⟨l,hl⟩ := up
        exact np ⟨l+k,by rw [← eqn,hl,hk,pow_add]⟩
      · exact step u ult zu (eqn ▸ dvd_mul_right u v) (by omega) up

private theorem block_spec {q : ℕ} (qo : Odd q) (ql : 1 < q) (j : ℕ) :
    binarySeed (q^j) * block q j = binarySeed (q^(j+1)) ∧
    1 < block q j ∧ Odd (block q j) := by
  have hd := seed_dvd (qo.pow (n:=j+1)) (pow_dvd_pow q (Nat.le_succ j))
  have eqn : binarySeed (q^j) * block q j = binarySeed (q^(j+1)) := Nat.mul_div_cancel' hd
  have lt : binarySeed (q^j) < binarySeed (q^(j+1)) := by
    unfold binarySeed
    exact Nat.add_lt_add_right (Nat.pow_lt_pow_right (by decide) (Nat.pow_lt_pow_right ql (by omega))) _
  have pos : 0 < binarySeed (q^j) := by unfold binarySeed; positivity
  have greater : 1 < block q j := by
    by_contra! small
    have := Nat.mul_le_mul_left (binarySeed (q^j)) small
    omega
  have os : Odd (binarySeed (q^(j+1))) := by
    unfold binarySeed
    exact (Even.pow_of_ne_zero (by decide : Even 256) (pow_ne_zero _ (by omega))).add_one
  exact ⟨eqn,greater,(Nat.odd_mul.mp (eqn ▸ os)).2⟩

/-- If the full q-power tower fits every finite marking, every sufficiently
late quotient block reaches a Mersenne prime beyond any prescribed cutoff. -/
theorem escaping_leaves {q : ℕ} (qo : Odd q) (ql : 1 < q)
    (fits : ∀ j : ℕ, Fits (q^j)) (B : ℕ) :
    ∃ J : ℕ, ∀ j ≥ J, ∃ p : ℕ, B < p ∧ IsLeaf p ∧ 0 < visits p (block q j) := by
  classical
  let f (j : ℕ) := weight (mark B) 0 1 (binarySeed (q^j))
  let cap := 764 + ∑ p ∈ Finset.range (B+1), mark B p
  have bound (j : ℕ) : f j ≤ cap := by
    have h := fits j (mark B) B 1 (by intro p hp; simp [mark,Nat.not_le.mpr hp])
    unfold roots at h
    rw [weight_mul _ _ _ (by unfold binarySeed; positivity) (by positivity)] at h
    dsimp [f,cap]
    omega
  have inc (j : ℕ) : f j + weight (mark B) 0 1 (block q j) = f (j+1) := by
    obtain ⟨eqn,large,_⟩ := block_spec qo ql j
    dsimp [f]
    rw [← eqn,weight_mul _ _ _ (by unfold binarySeed; positivity) (by omega)]
  have mono : Monotone f := monotone_nat_of_le_succ (fun j => by have := inc j; omega)
  let S := (Finset.range (cap+1)).filter (fun t => ∃ j, f j=t)
  have mem (j : ℕ) : f j ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by have := bound j; omega),⟨j,rfl⟩⟩
  have nonempty : S.Nonempty := ⟨_,mem 0⟩
  obtain ⟨J,hJ⟩ := (Finset.mem_filter.mp (S.max'_mem nonempty)).2
  refine ⟨J,fun j hj => ?_⟩
  have hi := inc j
  have top := Finset.le_max' S _ (mem (j+1))
  have lo := mono hj
  have zero : weight (mark B) 0 1 (block q j) = 0 := by omega
  obtain ⟨_,large,odd⟩ := block_spec qo ql j
  apply leaf_of_zero B (by omega) _ zero
  rintro ⟨k,hk⟩
  cases k with
  | zero => simp [hk] at large
  | succ k =>
    exact odd.not_two_dvd_nat (hk ▸ dvd_pow_self 2 (Nat.succ_ne_zero _))

/-- Bound the primes that pass the first-level collision and ternary tests
and divide an odd index satisfying both terminal balance equations. -/
def H1 : Prop :=
  ∀ W : (ℕ → ℕ) → ℕ → ℕ → ℕ → ℕ,
    (∀ g b c, W g b c 2 = b ∧ W g b c 3 = c ∧
      (∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W g b c (x*y) = W g b c x + W g b c y) ∧
      (∀ p : ℕ, p.Prime → 3 < p → W g b c p = g p + W g b c (p+1))) →
    let R := fun d : ℕ => (256^d+1)*(1+3^764)
    let fits := fun d : ℕ => ∀ (g : ℕ → ℕ) (B c : ℕ), (∀ p, B < p → g p = 0) →
      W g 0 c (R d) ≤ 764*c + ∑ p ∈ Finset.range (B+1), g p
    ∃ Q : ℕ, ∀ q : ℕ, q.Prime → 127 < q → q ∉ ([137,139,179] : List ℕ) → fits q →
    (∃ m : ℕ, Odd m ∧ q ∣ m ∧ W (fun _ => 0) 1 0 (R m) = 8*m+1 ∧
      W (fun _ => 0) 0 1 (R m) = 764) → q ≤ Q

/-- In a tower passing every finite marking test, rule out the escape of
Mersenne leaves by finding arbitrarily late blocks without a leaf above
one fixed cutoff. The cutoff may depend on the prime. -/
def H2 : Prop :=
  ∀ W : (ℕ → ℕ) → ℕ → ℕ → ℕ → ℕ,
    (∀ g b c, W g b c 2 = b ∧ W g b c 3 = c ∧
      (∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W g b c (x*y) = W g b c x + W g b c y) ∧
      (∀ p : ℕ, p.Prime → 3 < p → W g b c p = g p + W g b c (p+1))) →
    let R := fun d : ℕ => (256^d+1)*(1+3^764)
    let fits := fun d : ℕ => ∀ (g : ℕ → ℕ) (B c : ℕ), (∀ p, B < p → g p = 0) →
      W g 0 c (R d) ≤ 764*c + ∑ p ∈ Finset.range (B+1), g p
    ∀ q : ℕ, q.Prime → 127 < q → q ∉ ([137,139,179] : List ℕ) → (∀ j : ℕ, fits (q^j)) →
    ∃ B : ℕ, ∀ J : ℕ, ∃ j ≥ J, ∀ p : ℕ, B < p → p.Prime → (∃ k : ℕ, p+1=2^k) →
      W (fun r => if p=r then 1 else 0) 0 0 ((256^(q^(j+1))+1)/(256^(q^j)+1)) = 0

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
  classical
  intro h1 h2
  have model : ∀ g b c, weight g b c 2 = b ∧ weight g b c 3 = c ∧
      (∀ x y : ℕ, x ≠ 0 → y ≠ 0 → weight g b c (x*y) = weight g b c x + weight g b c y) ∧
      (∀ p : ℕ, p.Prime → 3 < p → weight g b c p = g p + weight g b c (p+1)) :=
    fun g b c => ⟨weight_two g b c,weight_three g b c,fun _ _ => weight_mul g b c,
      fun _ hp hg => (weight_successor g b c hp hg).symm⟩
  obtain ⟨Q,primeBound⟩ := h1 weight model
  have leafBound := h2 weight model
  have omitted {q : ℕ} (hq : Fits q) : q ∉ ([137,139,179] : List ℕ) := by
    intro h
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
    rcases h with rfl|rfl|rfl
    · exact three_obstructions.1 hq
    · exact three_obstructions.2.1 hq
    · exact three_obstructions.2.2 hq
  have heights (q : ℕ) : ∃ j : ℕ, ¬ (q.Prime ∧ 127 < q) ∨ ¬ Fits (q^j) := by
    by_cases hq : q.Prime ∧ 127 < q
    · have odd : Odd q := hq.1.odd_of_ne_two (by have := hq.2; omega)
      by_contra! all
      have allfit (j : ℕ) : Fits (q^j) := (all j).2
      obtain ⟨B,avoid⟩ := leafBound q hq.1 hq.2 (omitted (by simpa using allfit 1)) allfit
      obtain ⟨J,hit⟩ := escaping_leaves odd hq.1.one_lt allfit B
      obtain ⟨j,lj,no⟩ := avoid J
      obtain ⟨p,lp,leaf,present⟩ := hit j lj
      exact present.ne' (no p lp leaf.1 leaf.2.2)
    · exact ⟨0,Or.inl hq⟩
  choose J hJ using heights
  let S := (Finset.range (Q+1)).erase 0
  refine ⟨8 * ∏ q ∈ S, q^(J q), ?_⟩
  intro n hn hs he residue _ _ _ rough
  let m := padicValNat 2 n / 8
  have ha : padicValNat 2 n = 8*m := by dsimp [m]; omega
  have hm : Odd m := by rw [Nat.odd_iff]; dsimp [m]; omega
  have fits {d : ℕ} (hd : d ∣ m) : Fits d := fits_divisors hn hs he hm ha hd
  have tw := collected hn hs he ha (fun _ => 0) 1 0
  have th := collected hn hs he ha (fun _ => 0) 0 1
  simp only [Nat.mul_one,Nat.mul_zero,Nat.add_zero,Nat.zero_add,Finset.sum_const_zero] at tw th
  have large {q : ℕ} (hp : q.Prime) (hd : q ∣ m) : 127 < q := by
    by_contra! small
    exact rough q hp small hd
  have sub : m.primeFactors ⊆ S := by
    intro q hq
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hq
    exact Finset.mem_erase.mpr ⟨hp.ne_zero,Finset.mem_range.mpr (Nat.lt_succ_of_le
      (primeBound q hp (large hp hd) (omitted (fits hd)) (fits hd) ⟨m,hm,hd,tw,th⟩))⟩
  rw [ha]
  apply Nat.mul_le_mul_left
  calc
    m = ∏ q ∈ m.primeFactors, q^m.factorization q := Nat.prod_primeFactors_pow_factorization (Odd.pos hm).ne'
    _ ≤ ∏ q ∈ m.primeFactors, q^(J q) := by
      apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
      intro q hq
      obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hq
      apply Nat.pow_le_pow_right hp.pos
      apply le_of_lt
      by_contra! le
      exact ((hJ q).resolve_left (fun h => h ⟨hp,large hp hd⟩)) (fits ((hp.pow_dvd_iff_le_factorization (Odd.pos hm).ne').mpr le))
    _ ≤ ∏ q ∈ S, q^(J q) := Finset.prod_le_prod_of_subset_of_one_le' sub
      (fun p hp _ => Nat.one_le_pow _ _ (Nat.pos_of_ne_zero (Finset.mem_erase.mp hp).1))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
