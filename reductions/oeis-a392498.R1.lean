import OMAStatements.S_oeis_a392498

/-!
# Divisor sums for sparse and perfect numbers

This proves the equivalence with the odd perfect number problem observed
by @perturbedmuffin on the project desk. For any composite n, sparsity is
equivalent to the sum of its proper divisors being at most twice its largest
proper divisor. A perfect number is therefore sparse exactly when it is even.

For the residual problem the file derives the Euler form, Touchard's
congruences and two equations for the square cofactor. Testing divisors of
its square root gives an abundancy inequality and explicit exclusions.
The remaining hypotheses ask for incompatibility of the cofactor equations
in the cases divisible by 3 and coprime to 3. The odd perfect number
problem is open.

Sources and credits:
* https://oeis.org/A392498 and the catalog statement by @jarrettbranch.
* The seven-prime lemma is Marcus Buffett's formal proof in
  PerfectNumbers.odd_perfect_number_conjecture.R1.H2.R1.H2.R1.H1,
  commit 86640c5b033ab81d5553488e4d7213ba5860e6ab.
* The elementary abundancy monotonicity lemma is by @swaymun in
  PerfectNumbers.odd_perfect_number_conjecture.R2.H1,
  commit 4198bd2ecf02fe93e4edf4942a9f9e7a91a821ad.
* @romechenko also formalized Touchard's congruences in PR #141410.
  Here they follow from the Euler-prime cofactor divisibility.
-/


open OMA.S_oeis_a392498

namespace Sparse392498

/-- The largest proper divisor of a composite n is n divided by its least prime factor. -/
theorem largest_proper {n : ℕ} (big : 1 < n) (comp : ¬ n.Prime) :
    1 < n/n.minFac ∧ n/n.minFac ∈ n.properDivisors ∧
    ∀ d ∈ n.properDivisors, d ≤ n/n.minFac := by
  have pp := Nat.minFac_prime big.ne'
  have div := Nat.minFac_dvd n
  have eq := Nat.div_mul_cancel div
  have pos := Nat.div_pos (Nat.le_of_dvd (by omega) div) pp.pos
  have lt : n/n.minFac < n := Nat.div_lt_self (by omega) pp.one_lt
  refine ⟨?_,Nat.mem_properDivisors.mpr ⟨Nat.div_dvd_of_dvd div,lt⟩,?_⟩
  · by_contra! small
    have e : n/n.minFac=1 := by omega
    rw [e,one_mul] at eq
    exact comp (eq ▸ pp)
  · intro d hd
    have ⟨dn,dl⟩ := Nat.mem_properDivisors.mp hd
    have deq := Nat.div_mul_cancel dn
    have d2 : 2 ≤ n/d := by
      by_contra! small
      interval_cases h : n/d <;> simp [h] at deq <;> omega
    have low := Nat.minFac_le_of_dvd d2 (Nat.div_dvd_of_dvd dn)
    apply (Nat.le_div_iff_mul_le pp.pos).mpr
    simpa only [Nat.mul_comm d n.minFac,deq] using Nat.mul_le_mul_right d low

/-- The interior divisor sum plus the two discarded endpoints exactly
recovers the sum of all proper divisors. -/
theorem interior_sum {n : ℕ} (big : 1 < n) (comp : ¬ n.Prime) :
    (∑ d ∈ n.divisors.filter (fun d => 1 < d ∧ d < n/n.minFac), d) + n/n.minFac + 1 =
        ∑ d ∈ n.properDivisors, d := by
  classical
  let S := n.divisors.filter (fun d => 1 < d ∧ d < n/n.minFac)
  have ⟨lb,mem,bound⟩ := largest_proper big comp
  have lt := (Nat.mem_properDivisors.mp mem).2
  have eq : n.properDivisors = insert 1 (insert (n/n.minFac) S) := by
    ext x
    simp only [Finset.mem_insert]
    constructor
    · intro hx
      have dx := (Nat.mem_properDivisors.mp hx).1
      have xp := Nat.pos_of_dvd_of_pos dx (by omega : 0 < n)
      have b := bound x hx
      by_cases o : x=1
      · exact Or.inl o
      by_cases top : x=n/n.minFac
      · exact Or.inr (Or.inl top)
      exact Or.inr (Or.inr (Finset.mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨dx,by omega⟩,by omega,by omega⟩))
    · rintro (rfl | rfl | hx)
      · exact Nat.mem_properDivisors.mpr ⟨one_dvd _,big⟩
      · exact mem
      · have ⟨d,_,b⟩ := Finset.mem_filter.mp hx
        exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mem_divisors d,b.trans lt⟩
  have hn : n/n.minFac ∉ S := by simp [S]
  have h1 : 1 ∉ insert (n/n.minFac) S := by simp [S,show 1 ≠ n/n.minFac by omega]
  rw [eq,Finset.sum_insert h1,Finset.sum_insert hn]
  change (∑ x ∈ S,x) + _ + 1 = 1 + (_ + ∑ x ∈ S,x)
  omega

theorem perfect_composite {n : ℕ} (h : Nat.Perfect n) : 1 < n ∧ ¬ n.Prime := by
  have ⟨hs,hpos⟩ := h
  have big : 1 < n := by
    by_contra! low
    have eq : n=1 := by omega
    simpa [eq] using hs
  refine ⟨big,fun hp => ?_⟩
  rw [hp.properDivisors] at hs
  simp only [Finset.sum_singleton] at hs
  omega

theorem sparse_threshold {n : ℕ} (big : 1 < n) (comp : ¬ n.Prime) :
    IsSparse n ↔ (∑ d ∈ n.properDivisors, d) ≤ 2*(n/n.minFac) := by
  have eq := interior_sum big comp
  simp only [IsSparse, big, comp, not_false_eq_true, true_and]
  omega

theorem perfect_sparse_iff_even {n : ℕ} (h : Nat.Perfect n) : IsSparse n ↔ Even n := by
  have ⟨big, comp⟩ := perfect_composite h
  rw [sparse_threshold big comp,h.1,even_iff_two_dvd,←Nat.minFac_eq_two_iff]
  have L := (largest_proper big comp).1
  have pp := (Nat.minFac_prime big.ne').two_le
  have eq := Nat.div_mul_cancel (Nat.minFac_dvd n)
  constructor
  · intro small
    by_contra! ne
    have bound := Nat.mul_le_mul_left (n/n.minFac) (show 3 ≤ n.minFac by omega)
    rw [eq] at bound
    omega
  · intro two
    nth_rw 1 [←eq]
    rw [two]
    omega

theorem conjecture_iff_no_odd_perfect : (type_of% @OMA.S_oeis_a392498.main) ↔
    ¬ ∃ n : ℕ, Nat.Perfect n ∧ Odd n := by
  constructor
  · rintro all ⟨n,h,odd⟩
    exact (Nat.not_even_iff_odd.mpr odd) ((perfect_sparse_iff_even h).mp (all n h))
  · intro no n h
    exact (perfect_sparse_iff_even h).mpr (by
      by_contra ne
      exact no ⟨n,h,Nat.not_even_iff_odd.mp ne⟩)

end Sparse392498

namespace Sparse392498

theorem geometric_mod {p m : ℕ} (h : p ≡ 1 [MOD m]) (k : ℕ) :
    (∑ j ∈ Finset.range k, p^j) ≡ k [MOD m] := by
  induction k with
  | zero => simp [Nat.ModEq]
  | succ k ih =>
    rw [Finset.sum_range_succ]
    simpa using ih.add (h.pow k)

theorem paired_geometric_dvd (p t : ℕ) : p+1 ∣ ∑ j ∈ Finset.range (2*t), p^j := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ,Finset.sum_range_succ,Finset.sum_range_succ]
    have eq : p^(2*t) + p^(2*t+1) = (p+1)*p^(2*t) := by rw [pow_succ]; ring
    rw [Nat.add_assoc,eq]
    exact dvd_add ih (dvd_mul_right _ _)

theorem euler_shape {n : ℕ} (perfect : Nat.Perfect n) (odd : Odd n) :
    ∃ q e b : ℕ, q.Prime ∧ q%4=1 ∧ e%4=1 ∧ n=q^e*b^2 ∧
      ¬ q ∣ b ∧ q+1 ∣ 2*b^2 := by
  classical
  have nz := perfect.2.ne'
  have nod := Nat.odd_iff.mp odd
  let S := n.primeFactors
  let E := n.factorization
  let G := fun p : ℕ => ∑ j ∈ Finset.range (E p + 1), p^j
  have sig : ∏ p ∈ S, G p = 2*n := by
    have h := ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul
      (k := 1) nz
    simp only [Nat.mul_one,ArithmeticFunction.sigma_one_apply] at h
    exact h.symm.trans ((Nat.perfect_iff_sum_divisors_eq_two_mul perfect.2).mp perfect)
  have evenProd : 2 ∣ ∏ p ∈ S, G p := sig ▸ dvd_mul_right _ _
  obtain ⟨q,hq,evenQ⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff _).mp evenProd
  have pq := Nat.prime_of_mem_primeFactors hq
  have od (p : ℕ) (hp : p ∈ S) : Odd p :=
    Odd.of_dvd_nat odd (Nat.dvd_of_mem_primeFactors hp)
  have par (p : ℕ) (hp : p ∈ S) : G p ≡ E p+1 [MOD 2] :=
    geometric_mod (Nat.odd_iff.mp (od p hp) : p ≡ 1 [MOD 2]) _
  have qe : Odd (E q) := by
    have h := par q hq
    change G q % 2 = (E q + 1)%2 at h
    exact Nat.odd_iff.mpr (by omega)
  have pair := paired_geometric_dvd q ((E q+1)/2)
  have evenLen : 2*((E q+1)/2) = E q+1 := by have := Nat.odd_iff.mp qe; omega
  rw [evenLen] at pair
  change q+1 ∣ G q at pair
  have qfac : G q ∣ 2*n := sig ▸ Finset.dvd_prod_of_mem G hq
  have nofour : ¬4 ∣ 2*n := by omega
  have qmod : q%4=1 := by
    have oddq := Nat.odd_iff.mp (od q hq)
    by_contra! h
    have d : 4 ∣ q+1 := by omega
    exact nofour (d.trans (pair.trans qfac))
  have emod : E q % 4 = 1 := by
    have gm := geometric_mod (show q ≡ 1 [MOD 4] from qmod) (E q+1)
    change G q % 4 = (E q+1)%4 at gm
    have not4 : ¬4 ∣ G q := fun h => nofour (h.trans qfac)
    omega
  let R := S.erase q
  have otherEven (p : ℕ) (hp : p ∈ R) : Even (E p) := by
    obtain ⟨ne,hs⟩ := Finset.mem_erase.mp hp
    have pp := par p hs
    change G p % 2 = (E p+1)%2 at pp
    by_contra wrong
    have pe := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp wrong)
    have evenP : 2 ∣ G p := by omega
    have div : 2 ∣ ∏ r ∈ R, G r := evenP.trans (Finset.dvd_prod_of_mem G hp)
    apply nofour
    rw [← sig, ← Finset.mul_prod_erase S G hq]
    exact Nat.mul_dvd_mul evenQ div
  let b := ∏ p ∈ R, p^(E p / 2)
  have beq : b^2 = ∏ p ∈ R, p^(E p) := by
    rw [show b=∏ p ∈ R, p^(E p/2) from rfl, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [← pow_mul]
    congr 1
    have hv := (otherEven p hp).two_dvd
    omega
  have eq : n = q^(E q)*b^2 := by
    rw [beq,Finset.mul_prod_erase S (fun p => p^(E p)) hq]
    exact Nat.prod_primeFactors_pow_factorization nz
  have cop : ¬ q ∣ b := by
    intro d
    obtain ⟨p,hp,h⟩ := (pq.prime.dvd_finsetProd_iff _).mp d
    have hqp := pq.dvd_of_dvd_pow h
    obtain ⟨ne,hs⟩ := Finset.mem_erase.mp hp
    exact ne ((Nat.prime_dvd_prime_iff_eq pq (Nat.prime_of_mem_primeFactors hs)).mp hqp).symm
  refine ⟨q,E q,b,pq,qmod,emod,eq,cop,?_⟩
  have d := pair.trans qfac
  rw [eq] at d
  have rearrange : 2*(q^(E q)*b^2) = q^(E q)*(2*b^2) := by ring
  rw [rearrange] at d
  have hcop : Nat.Coprime (q+1) q := by simp [Nat.Coprime, Nat.add_comm q 1]
  exact (hcop.pow_right (E q)).dvd_of_dvd_mul_left d

end Sparse392498

namespace Sparse392498

theorem geometric_unit {q : ℕ} (hq : q.Prime) (e : ℕ) :
    ¬q ∣ ∑ j ∈ Finset.range (e+1),q^j := by
  have mod (k : ℕ) : (∑ j ∈ Finset.range (k+1),q^j)%q = 1 := by
    induction k with
    | zero => simp [Nat.mod_eq_of_lt hq.one_lt]
    | succ k ih => rw [Finset.sum_range_succ,Nat.add_mod,pow_succ,Nat.mul_mod_left,Nat.add_zero,ih,
                        Nat.mod_eq_of_lt hq.one_lt]
  intro h
  have z := Nat.mod_eq_zero_of_dvd h
  rw [mod] at z
  contradiction

/-- The odd perfect number condition gives two equations in the square cofactor.
The same odd multiplier occurs in both. -/
theorem cofactor_equations {n q e b : ℕ} (h : Nat.Perfect n) (hp : q.Prime)
    (eq : n = q^e*b^2) (free : ¬q ∣ b) :
    ∃ t : ℕ, (∑ i ∈ Finset.range (e+1), q^i)*t = 2*b^2 ∧
      (∑ d ∈ (b^2).divisors, d) = q^e*t := by
  let g := ∑ i ∈ Finset.range (e+1),q^i
  let s := ∑ d ∈ (b^2).divisors,d
  have cp : (q^e).Coprime (b^2) := ((hp.coprime_iff_not_dvd.mpr free).pow_left _).pow_right _
  have mult := (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime cp
  rw [←eq,ArithmeticFunction.sigma_one_apply_prime_pow hp,
    ArithmeticFunction.sigma_one_apply,ArithmeticFunction.sigma_one_apply] at mult
  have sig := (Nat.perfect_iff_sum_divisors_eq_two_mul h.2).mp h
  have total : g*s=2*(q^e*b^2) := mult.symm.trans (sig.trans (congrArg (2*·) eq))
  have cop : (q^e).Coprime g := (hp.coprime_iff_not_dvd.mpr (geometric_unit hp e)).pow_left _
  have dv : q^e ∣ g*s := total ▸ dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  obtain ⟨t,ht⟩ := cop.dvd_of_dvd_mul_left dv
  refine ⟨t,?_,ht⟩
  rw [ht] at total
  apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos e)
  calc q^e*(g*t) = g*(q^e*t) := by ring
       _ = 2*(q^e*b^2) := total
       _ = q^e*(2*b^2) := by ring

theorem touchard_parameters {n q e b : ℕ} (odd : Odd n) (hp : q.Prime)
    (hq : q%4=1) (eq : n=q^e*b^2) (d : q+1 ∣ 2*b^2) :
    Odd b ∧ ((3 ∣ b ∧ n%36=9) ∨ (¬3 ∣ b ∧ q%12=1 ∧ n%12=1)) := by
  have bn : b ∣ n := by rw [eq,pow_two]; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have bo := Odd.of_dvd_nat odd bn
  have b4 : b^2%4=1 := by
    have par := Nat.odd_iff.mp bo
    have bound := Nat.mod_lt b (by decide : 0<4)
    rw [Nat.pow_mod]; interval_cases h : b%4 <;> first | decide | omega
  have qpow : q^e%4=1 := by rw [Nat.pow_mod,hq,one_pow]; decide
  have n4 : n%4=1 := by rw [eq,Nat.mul_mod,qpow,b4]
  refine ⟨bo,?_⟩
  by_cases three : 3 ∣ b
  · left
    obtain ⟨v,hv⟩ := three
    have nine : 9 ∣ n := by rw [eq,hv]; exact ⟨q^e*v^2,by ring⟩
    exact ⟨⟨v,hv⟩,by omega⟩
  · right
    have b3 : b^2%3=1 := by
      have bound := Nat.mod_lt b (by decide : 0<3)
      rw [Nat.pow_mod]; interval_cases h : b%3 <;> first | decide | omega
    have q3 : q%3=1 := by
      have neq : q≠3 := by omega
      have nd : ¬3 ∣ q := fun h => neq ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h).symm
      have nds : ¬3 ∣ 2*b^2 := by
        intro h
        have t := Nat.mod_eq_zero_of_dvd h
        rw [Nat.mul_mod,b3] at t
        contradiction
      have ndq : ¬3 ∣ q+1 := fun h => nds (h.trans d)
      omega
    have n3 : n%3=1 := by rw [eq,Nat.mul_mod,b3,Nat.pow_mod,q3,one_pow]; decide
    exact ⟨three,by omega,by omega⟩

end Sparse392498

namespace Sparse392498.Seven

open ArithmeticFunction Finset

lemma geom' (c : ℕ) : ∀ i : ℕ, (∑ k ∈ range (i + 1), (c + 1) ^ k) * c + 1 = (c + 1) ^ (i + 1) := by
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    have e : (c + 1) ^ (i + 1 + 1) = (c + 1) ^ (i + 1) * (c + 1) := pow_succ _ _
    rw [Finset.sum_range_succ, e]
    nlinarith [ih]

lemma geom (p : ℕ) (hp : 1 ≤ p) (i : ℕ) : (∑ k ∈ range (i + 1), p ^ k) * (p - 1) + 1 = p ^ (i + 1) := by
  obtain ⟨c, rfl⟩ : ∃ c, p = c + 1 := ⟨p - 1, by omega⟩
  simpa using geom' c i

/-- The abundancy bound: `σ(n) * ∏ (p - 1) ≤ n * ∏ p` over the primes dividing `n`. -/
lemma sigma_bound (n : ℕ) :
    sigma 1 n * ∏ p ∈ n.primeFactors, (p - 1) ≤ n * ∏ p ∈ n.primeFactors, p := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    rw [Nat.primeFactors_prime_pow hk.ne' hp, Finset.prod_singleton, Finset.prod_singleton,
      sigma_one_apply_prime_pow hp]
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have h := geom p hp.one_lt.le (j + 1)
    have h2 : p ^ (j + 1 + 1) = p ^ (j + 1) * p := pow_succ p (j + 1)
    omega
  | zero => simp
  | one => simp
  | coprime a b ha hb hab iha ihb =>
    rw [isMultiplicative_sigma.map_mul_of_coprime hab, hab.primeFactors_mul,
      Finset.prod_union hab.disjoint_primeFactors, Finset.prod_union hab.disjoint_primeFactors]
    calc sigma 1 a * sigma 1 b * ((∏ p ∈ a.primeFactors, (p - 1)) * ∏ p ∈ b.primeFactors, (p - 1))
        = (sigma 1 a * ∏ p ∈ a.primeFactors, (p - 1)) *
            (sigma 1 b * ∏ p ∈ b.primeFactors, (p - 1)) := by ring
      _ ≤ (a * ∏ p ∈ a.primeFactors, p) * (b * ∏ p ∈ b.primeFactors, p) :=
          Nat.mul_le_mul iha ihb
      _ = a * b * ((∏ p ∈ a.primeFactors, p) * ∏ p ∈ b.primeFactors, p) := by ring

/-- For distinct numbers `≥ 5` coprime to `6`: `∏ p / (p - 1)` is at most the product over the first
`r` such numbers `5, 7, 11, 13, 17, 19, ...`, the `j`-th being `6 * (j / 2) + 5 + 2 * (j % 2)`. -/
lemma six_prod_bound (s : Finset ℕ) :
    (∀ p ∈ s, 5 ≤ p ∧ (p % 6 = 1 ∨ p % 6 = 5)) →
    (∏ j ∈ range s.card, (6 * (j / 2) + 4 + 2 * (j % 2))) * ∏ p ∈ s, p ≤
      (∏ j ∈ range s.card, (6 * (j / 2) + 4 + 2 * (j % 2) + 1)) * ∏ p ∈ s, (p - 1) := by
  induction s using Finset.induction_on_max with
  | empty => intro _; simp
  | insert a s ha ih =>
    intro hs
    have hans : a ∉ s := fun h => lt_irrefl a (ha a h)
    have hs' : ∀ p ∈ s, 5 ≤ p ∧ (p % 6 = 1 ∨ p % 6 = 5) :=
      fun p hp => hs p (Finset.mem_insert_of_mem hp)
    have ha3 := hs a (Finset.mem_insert_self a s)
    have ih' := ih hs'
    have hmap : ∀ x ∈ s, 2 * ((x - 5) / 6) + x % 6 % 5 ∈ range (2 * ((a - 5) / 6) + a % 6 % 5) := by
      intro x hx
      have h1 := hs' x hx
      have h2 := ha x hx
      rw [Finset.mem_range]
      omega
    have hinj : Set.InjOn (fun x : ℕ => 2 * ((x - 5) / 6) + x % 6 % 5) (s : Set ℕ) := by
      intro x hx y hy hxy
      have h1 := hs' x hx
      have h2 := hs' y hy
      simp only at hxy
      omega
    have hcard : s.card ≤ 2 * ((a - 5) / 6) + a % 6 % 5 := by
      have h := Finset.card_le_card_of_injOn (fun x : ℕ => 2 * ((x - 5) / 6) + x % 6 % 5) hmap hinj
      rwa [Finset.card_range] at h
    have hstep : (6 * (s.card / 2) + 4 + 2 * (s.card % 2)) * a ≤
        (6 * (s.card / 2) + 4 + 2 * (s.card % 2) + 1) * (a - 1) := by
      obtain ⟨d, rfl⟩ : ∃ d, a = d + 1 := ⟨a - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      have h3 : 6 * (s.card / 2) + 4 + 2 * (s.card % 2) ≤ d := by omega
      nlinarith
    rw [Finset.card_insert_of_notMem hans, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_insert hans, Finset.prod_insert hans]
    calc (∏ j ∈ range s.card, (6 * (j / 2) + 4 + 2 * (j % 2))) *
          (6 * (s.card / 2) + 4 + 2 * (s.card % 2)) * (a * ∏ p ∈ s, p)
        = ((∏ j ∈ range s.card, (6 * (j / 2) + 4 + 2 * (j % 2))) * ∏ p ∈ s, p) *
            ((6 * (s.card / 2) + 4 + 2 * (s.card % 2)) * a) := by ring
      _ ≤ ((∏ j ∈ range s.card, (6 * (j / 2) + 4 + 2 * (j % 2) + 1)) * ∏ p ∈ s, (p - 1)) *
            ((6 * (s.card / 2) + 4 + 2 * (s.card % 2) + 1) * (a - 1)) := Nat.mul_le_mul ih' hstep
      _ = (∏ j ∈ range s.card, (6 * (j / 2) + 4 + 2 * (j % 2) + 1)) *
            (6 * (s.card / 2) + 4 + 2 * (s.card % 2) + 1) * ((a - 1) * ∏ p ∈ s, (p - 1)) := by
          ring

/-- An odd perfect number not divisible by `3` has at least seven distinct prime factors. -/
theorem seven (n : ℕ) (hperf : Nat.Perfect n) (hodd : Odd n) (h3 : ¬ 3 ∣ n)
    (hc : n.primeFactors.card ≤ 6) : False := by
  have hpos : 0 < n := hperf.2
  have hs : sigma 1 n = 2 * n := by
    rw [sigma_one_apply]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul hpos).mp hperf
  have hbound := sigma_bound n
  rw [hs] at hbound
  have hkey : 2 * ∏ p ∈ n.primeFactors, (p - 1) ≤ ∏ p ∈ n.primeFactors, p := by
    have h2 : n * (2 * ∏ p ∈ n.primeFactors, (p - 1)) ≤ n * ∏ p ∈ n.primeFactors, p := by
      calc n * (2 * ∏ p ∈ n.primeFactors, (p - 1)) = 2 * n * ∏ p ∈ n.primeFactors, (p - 1) := by ring
        _ ≤ _ := hbound
    exact Nat.le_of_mul_le_mul_left h2 hpos
  have hge : ∀ p ∈ n.primeFactors, 5 ≤ p ∧ (p % 6 = 1 ∨ p % 6 = 5) := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hpo : p % 2 = 1 := by
      obtain ⟨e, hcb⟩ := hodd
      obtain ⟨d, hd⟩ := hpd
      by_contra hne
      have hpe : p % 2 = 0 := by omega
      have : (p * d) % 2 = 0 := by rw [Nat.mul_mod, hpe]; simp
      omega
    have hp3 : p % 3 ≠ 0 := by
      intro h0
      exact h3 ((Nat.dvd_of_mod_eq_zero h0).trans hpd)
    have h2 := hpp.two_le
    have hp3' : p ≠ 3 := fun e => hp3 (by rw [e])
    exact ⟨by omega, by omega⟩
  have hsix := six_prod_bound n.primeFactors hge
  have hQ : 0 < ∏ p ∈ n.primeFactors, (p - 1) :=
    Finset.prod_pos fun p hp => by have := (hge p hp).1; omega
  have hfinal : 2 * (∏ j ∈ range n.primeFactors.card, (6 * (j / 2) + 4 + 2 * (j % 2))) ≤
      ∏ j ∈ range n.primeFactors.card, (6 * (j / 2) + 4 + 2 * (j % 2) + 1) := by
    have h6 : (∏ q ∈ n.primeFactors, (q - 1)) *
        (2 * ∏ j ∈ range n.primeFactors.card, (6 * (j / 2) + 4 + 2 * (j % 2))) ≤
        (∏ q ∈ n.primeFactors, (q - 1)) *
          ∏ j ∈ range n.primeFactors.card, (6 * (j / 2) + 4 + 2 * (j % 2) + 1) := by
      calc (∏ q ∈ n.primeFactors, (q - 1)) *
            (2 * ∏ j ∈ range n.primeFactors.card, (6 * (j / 2) + 4 + 2 * (j % 2)))
          = (∏ j ∈ range n.primeFactors.card, (6 * (j / 2) + 4 + 2 * (j % 2))) *
              (2 * ∏ q ∈ n.primeFactors, (q - 1)) := by ring
        _ ≤ (∏ j ∈ range n.primeFactors.card, (6 * (j / 2) + 4 + 2 * (j % 2))) *
              ∏ q ∈ n.primeFactors, q := Nat.mul_le_mul_left _ hkey
        _ ≤ (∏ j ∈ range n.primeFactors.card, (6 * (j / 2) + 4 + 2 * (j % 2) + 1)) *
              ∏ q ∈ n.primeFactors, (q - 1) := hsix
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_left h6 hQ
  generalize n.primeFactors.card = r at hc hfinal
  interval_cases r <;> simp [Finset.prod_range_succ] at hfinal

end Sparse392498.Seven

namespace Sparse392498
open Finset

/-- The abundancy `σ(n) / n` does not decrease along divisibility, written without division. -/
lemma abundancy_mono (m n : ℕ) (hmn : m ∣ n) (hn : 0 < n) :
    n * ∑ d ∈ m.divisors, d ≤ m * ∑ d ∈ n.divisors, d := by
  calc n * ∑ d ∈ m.divisors, d = n * ∑ d ∈ m.divisors, m / d := by
        rw [Nat.sum_div_divisors m (fun x => x)]
    _ = ∑ d ∈ m.divisors, n * (m / d) := Finset.mul_sum _ _ _
    _ = ∑ d ∈ m.divisors, m * (n / d) := by
        refine Finset.sum_congr rfl fun d hd => ?_
        have hdm : d ∣ m := Nat.dvd_of_mem_divisors hd
        have hdn : d ∣ n := hdm.trans hmn
        rw [← Nat.mul_div_assoc _ hdm, ← Nat.mul_div_assoc _ hdn, Nat.mul_comm]
    _ ≤ ∑ d ∈ n.divisors, m * (n / d) :=
        Finset.sum_le_sum_of_subset (Nat.divisors_subset_of_dvd hn.ne' hmn)
    _ = m * ∑ d ∈ n.divisors, n / d := (Finset.mul_sum _ _ _).symm
    _ = m * ∑ d ∈ n.divisors, d := by rw [Nat.sum_div_divisors n (fun x => x)]


end Sparse392498

namespace Sparse392498

/-- Testing any divisor of the square root of the cofactor gives a necessary
inequality involving just that divisor and the distinguished Euler prime. -/
theorem cofactor_sieve {n q e b : ℕ} (perf : Nat.Perfect n) (pq : q.Prime)
    (ep : 0 < e) (eq : n=q^e*b^2) (free : ¬q ∣ b) (d : ℕ) (hd : d ∣ b) :
    (q+1)*(∑ i ∈ (d^2).divisors,i) ≤ 2*q*d^2 := by
  have cp : q.Coprime (d^2) := (pq.coprime_iff_not_dvd.mpr (fun h => free (h.trans hd))).pow_right _
  have dn : q*d^2 ∣ n := eq ▸ Nat.mul_dvd_mul (dvd_pow_self _ ep.ne') (pow_dvd_pow_of_dvd hd _)
  have bound := abundancy_mono _ _ dn perf.2
  rw [Nat.Coprime.sum_divisors_mul cp, (Nat.perfect_iff_sum_divisors_eq_two_mul perf.2).mp perf] at bound
  have qs : ∑ i ∈ q.divisors,i = q+1 := by
    rw [pq.divisors,Finset.sum_insert (by simpa using pq.ne_one.symm),Finset.sum_singleton]
    omega
  rw [qs] at bound
  apply (Nat.mul_le_mul_left_iff perf.2).mp
  calc n*((q+1)*∑ i ∈ (d^2).divisors,i) ≤ q*d^2*(2*n) := bound
       _ = n*(2*q*d^2) := by ring

/-- The cofactor equations also suffice for perfection when the prime and
square root are coprime. -/
theorem perfect_of_equations {q e b t : ℕ} (hp : q.Prime) (bp : 0<b) (free : ¬q ∣ b)
    (ge : (∑ i ∈ Finset.range (e+1),q^i)*t=2*b^2)
    (se : (∑ d ∈ (b^2).divisors,d)=q^e*t) : Nat.Perfect (q^e*b^2) := by
  have cp : (q^e).Coprime (b^2) := ((hp.coprime_iff_not_dvd.mpr free).pow_left _).pow_right _
  apply (Nat.perfect_iff_sum_divisors_eq_two_mul (Nat.mul_pos (pow_pos hp.pos _) (pow_pos bp _))).mpr
  rw [Nat.Coprime.sum_divisors_mul cp,←ArithmeticFunction.sigma_one_apply (q^e),
    ArithmeticFunction.sigma_one_apply_prime_pow hp,se]
  calc _ = q^e*((∑ i ∈ Finset.range (e+1),q^i)*t) := by ring
       _ = _ := by rw [ge]; ring

end Sparse392498

namespace Sparse392498

theorem cofactor_examples {q b : ℕ} (hq : q.Prime) (qm : q%4=1)
    (test : ∀ d : ℕ, d ∣ b → (q+1)*(∑ i ∈ (d^2).divisors,i) ≤ 2*q*d^2) :
    (¬105 ∣ b) ∧ (21 ∣ b → q ≠ 5) ∧ (165 ∣ b → 73 ≤ q) := by
  have sh (c : ℕ) (hc : c.Prime) : (∑ i ∈ (c^2).divisors,i) = 1+c+c^2 := by
    rw [←ArithmeticFunction.sigma_one_apply,ArithmeticFunction.sigma_one_apply_prime_pow hc]
    simp [Finset.sum_range_succ]
  have s21 : (∑ i ∈ ((21:ℕ)^2).divisors,i) = 741 := by
    rw [show (21:ℕ)^2 = 3^2*7^2 by decide,Nat.Coprime.sum_divisors_mul (by norm_num),
        sh 3 (by decide),sh 7 (by decide)] <;> decide
  have s105 : (∑ i ∈ ((105:ℕ)^2).divisors,i) = 22971 := by
    rw [show (105:ℕ)^2 = 21^2*5^2 by decide,Nat.Coprime.sum_divisors_mul (by norm_num),
        s21,sh 5 (by decide)] <;> decide
  have s165 : (∑ i ∈ ((165:ℕ)^2).divisors,i) = 53599 := by
    rw [show (165:ℕ)^2 = 3^2*(5^2*11^2) by decide,Nat.Coprime.sum_divisors_mul (by norm_num),
      Nat.Coprime.sum_divisors_mul (by norm_num : Nat.Coprime (5^2) (11^2)),
      sh 3 (by decide),sh 5 (by decide),sh 11 (by decide)] <;> decide
  constructor
  · intro d
    have h := test 105 d
    rw [s105] at h
    omega
  refine ⟨?_,?_⟩
  · intro d e
    have h := test 21 d
    rw [s21,e] at h
    omega
  · intro d
    have h := test 165 d
    rw [s165] at h
    have bound : 63 ≤ q := by omega
    by_contra! small
    have opts : q=65 ∨ q=69 := by omega
    rcases opts with rfl | rfl <;> norm_num at hq

end Sparse392498

namespace OMA.R_oeis_a392498_R1

open OMA.S_oeis_a392498 Sparse392498

/-- The case where 3 divides the square cofactor's root. The candidate
would be 9 modulo 36. Exclude the cofactor divisor-sum equation. -/
def H1 : Prop := ∀ q e b t : ℕ, q.Prime → q%4=1 → e%4=1 → Odd b → ¬q ∣ b →
  3 ∣ b → ¬105 ∣ b → (21 ∣ b → q ≠ 5) → (165 ∣ b → 73 ≤ q) →
  q+1 ∣ 2*b^2 →
  (∀ d : ℕ, d ∣ b → (q+1)*(∑ i ∈ (d^2).divisors, i) ≤ 2*q*d^2) →
  (∑ i ∈ Finset.range (e+1), q^i)*t = 2*b^2 →
  (∑ d ∈ (b^2).divisors, d) ≠ q^e*t

/-- The case coprime to 3. The Euler prime is 1 modulo 12 and at least
seven distinct primes divide the candidate. -/
def H2 : Prop := ∀ q e b t : ℕ, q.Prime → q%12=1 → e%4=1 → Odd b → ¬q ∣ b →
  ¬3 ∣ b → 7 ≤ (q^e*b^2).primeFactors.card → q+1 ∣ 2*b^2 →
  (∀ d : ℕ, d ∣ b → (q+1)*(∑ i ∈ (d^2).divisors, i) ≤ 2*q*d^2) →
  (∑ i ∈ Finset.range (e+1), q^i)*t = 2*b^2 →
  (∑ d ∈ (b^2).divisors, d) ≠ q^e*t

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a392498.main := by
  intro three other
  apply conjecture_iff_no_odd_perfect.mpr
  rintro ⟨n,hn,odd⟩
  obtain ⟨q,e,b,hq,qm,em,eq,free,d⟩ := euler_shape hn odd
  obtain ⟨t,ge,se⟩ := cofactor_equations hn hq eq free
  have test := cofactor_sieve hn hq (by omega : 0<e) eq free
  obtain ⟨bo,cases⟩ := touchard_parameters odd hq qm eq d
  rcases cases with ⟨div,_⟩ | ⟨nd,qr,nr⟩
  · obtain ⟨x,y,z⟩ := cofactor_examples hq qm test
    exact three q e b t hq qm em bo free div x y z d test ge se
  · have n3 : ¬3 ∣ n := by omega
    have card : 7 ≤ n.primeFactors.card := by
      by_contra! small
      exact Seven.seven n hn odd n3 (by omega)
    rw [eq] at card
    exact other q e b t hq qr em bo free nd card d test ge se

end OMA.R_oeis_a392498_R1
