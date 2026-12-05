import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1

/-!
# Supplier chains when 3967 and 607 divide the unitary perfect number

Starting from the 3967-positive case of #54672, the seven forced simple primes
give a finite classification of ordinary prime divisors up to one million.
The classification excludes that entire range from both power-sum sources.
It also certifies 315 explicit prime divisors that the odd part of the two-adic exponent avoids.
Every prime divisor of that odd part is at least 167, proving an unconditional
lower bound of 1336 for the exponent.

The generic binary modular-power and Lucas certificate implementation in
`Val257SmallOdd` follows Carlos Baquero's #43072, itself based on
`mse-4756846.R1`. The explicit power-sum factors were located using
FactorDB. The divisibilities, successor chains and primality certificates
are proved here.

A supplier chain above 3967 must exit the classified range within three steps.
The three remaining goals correspond to the different first suppliers.
-/

open Finset
open scoped BigOperators

namespace Val257Core

private abbrev base : Finset ℕ := {3,5,7,19,31,223,607}

theorem stripped {m e : ℕ} {P : Finset ℕ}
    (hbase : base ⊆ P)
    (E : (2^m + 1)*(1 + 257^e) * ∏ p ∈ P, (p+1) =
      2^(m+1)*257^e * ∏ p ∈ P, p) :
    (2^m + 1)*(1 + 257^e)*8388608 * ∏ p ∈ P \ base, (p+1) =
      2^(m+1)*257^e*4196191 * ∏ p ∈ P \ base, p := by
  have a : ∏ p ∈ base, p = 8371401045 := by decide +kernel
  have b : ∏ p ∈ base, (p+1) = 16735272960 := by decide +kernel
  rw [← prod_sdiff hbase (f:=fun p : ℕ => p+1),
      ← prod_sdiff hbase (f:=fun p : ℕ => p)] at E
  change (2^m+1)*(1+257^e)*((∏ p ∈ P \ base, (p+1))*(∏ p ∈ base, (p+1))) =
    2^(m+1)*257^e*((∏ p ∈ P \ base, p)*(∏ p ∈ base, p)) at E
  rw [a,b] at E
  apply Nat.eq_of_mul_eq_mul_left (n:=1995) (by decide)
  calc _ = (2^m+1)*(1+257^e)*((∏ p ∈ P \ base, (p+1))*16735272960) := by ring
       _ = _ := E
       _ = _ := by ring

theorem lower {m e : ℕ} {Q : Finset ℕ} (hQ : ∀ p ∈ Q, p.Prime)
    (E : (2^m+1)*(1+257^e)*8388608*∏ p ∈ Q, (p+1) =
      2^(m+1)*257^e*4196191*∏ p ∈ Q, p)
    {p : ℕ} (hp : p ∈ Q) : 2222 < p := by
  have hd : 0 < ∏ r ∈ Q.erase p, r :=
    Finset.prod_pos fun r hr => (hQ r (mem_of_mem_erase hr)).pos
  have hle : ∏ r ∈ Q.erase p, r ≤ ∏ r ∈ Q.erase p, (r+1) :=
    Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.le_succ _)
  rw [← Finset.prod_erase_mul Q (fun r : ℕ => r+1) hp,
    ← Finset.prod_erase_mul Q (fun r : ℕ => r) hp] at E
  have bin : 0 < 2^m := by positivity
  have seed : 0 < 257^e := by positivity
  rw [pow_succ] at E
  have hnum : 2^m*257^e*8388608 < (2^m+1)*(1+257^e)*8388608 := by nlinarith
  by_contra! hsmall
  have hweight : 2*4196191*p ≤ 8388608*(p+1) := by omega
  have hleft : 2^m*257^e*(2*4196191*p)*(∏ r ∈ Q.erase p, r) <
      (2^m+1)*(1+257^e)*8388608*(p+1)*∏ r ∈ Q.erase p, (r+1) := by
    calc _ ≤ 2^m*257^e*(8388608*(p+1))*(∏ r ∈ Q.erase p, r) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hweight)
         _ = (2^m*257^e*8388608)*((p+1)*(∏ r ∈ Q.erase p, r)) := by ring
         _ < ((2^m+1)*(1+257^e)*8388608)*((p+1)*(∏ r ∈ Q.erase p, r)) :=
      Nat.mul_lt_mul_of_pos_right hnum (Nat.mul_pos (by omega) hd)
         _ ≤ ((2^m+1)*(1+257^e)*8388608)*((p+1)*(∏ r ∈ Q.erase p, (r+1))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hle)
         _ = _ := by ring
  nlinarith only [E,hleft]

theorem extra_residue {m e : ℕ} {Q : Finset ℕ}
    (hQ : ∀ p ∈ Q, p.Prime) (hQ3 : 3 ∉ Q)
    (E : (2^m+1)*(1+257^e)*8388608*∏ p ∈ Q, (p+1) =
      2^(m+1)*257^e*4196191*∏ p ∈ Q, p)
    {p : ℕ} (hp : p ∈ Q) : p % 3 = 1 := by
  have no : ¬ 3 ∣ ∏ r ∈ Q, r := by
    intro h
    obtain ⟨r,hr,hd⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff id).mp h
    exact hQ3 (((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hQ r hr)).mp hd) ▸ hr)
  have out : ¬ 3 ∣ 2^(m+1)*257^e*4196191*∏ r ∈ Q,r := by
    have h₂ : ¬3 ∣ 2^(m+1) := fun h => (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)
    have h₂₅₇ : ¬3 ∣ 257^e := fun h => (by decide : ¬3 ∣ 257) (Nat.prime_three.dvd_of_dvd_pow h)
    norm_num [Nat.Prime.dvd_mul Nat.prime_three,h₂,h₂₅₇,no]
  have no_add : ¬ 3 ∣ p+1 := fun h =>
    out (E ▸ dvd_mul_of_dvd_right (h.trans (Finset.dvd_prod_of_mem (fun r : ℕ => r+1) hp)) _)
  have no_p : ¬3 ∣ p := fun h =>
    hQ3 (((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hQ p hp)).mp h) ▸ hp)
  omega

theorem donor {m e : ℕ} {Q : Finset ℕ} (hQ : ∀ p ∈ Q, p.Prime)
    (E : (2^m+1)*(1+257^e)*8388608*∏ p ∈ Q, (p+1) =
      2^(m+1)*257^e*4196191*∏ p ∈ Q, p)
    {r p : ℕ} (hr : r.Prime) (hp : p ∈ Q) (hd : r ∣ p+1) :
    r = 2 ∨ r = 257 ∨ r = 31 ∨ r = 223 ∨ r = 607 ∨ r ∈ Q := by
  have divis : r ∣ 2^(m+1)*257^e*4196191*∏ q ∈ Q, q := by
    rw [← E]
    exact dvd_mul_of_dvd_right (hd.trans (Finset.dvd_prod_of_mem (fun q : ℕ => q+1) hp)) _
  rw [show (4196191:ℕ)=31*223*607 by decide] at divis
  simp only [hr.dvd_mul, hr.prime.dvd_finsetProd_iff] at divis
  rcases divis with (((h|h)|((h|h)|h))|⟨q,hq,h⟩)
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr (by decide)).mp (hr.dvd_of_dvd_pow h))
  · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow h)))
  · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hr (by decide)).mp h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (((Nat.prime_dvd_prime_iff_eq hr (hQ q hq)).mp h) ▸ hq)))))

theorem protected_exponent {m e r p : ℕ} {Q : Finset ℕ} (hQ : ∀ q ∈ Q, q.Prime)
    (E : (2^m+1)*(1+257^e)*8388608*∏ q ∈ Q, (q+1) =
      2^(m+1)*257^e*4196191*∏ q ∈ Q, q)
    (hp : p ∈ Q) (hr : r.Prime) (h₂ : ¬r ∣ 2) (h₂₅₇ : ¬r ∣ 257) (hab : r ∉ Q) :
    (p+1).factorization r ≤ (4196191:ℕ).factorization r := by
  have D : p+1 ∣ 2^(m+1)*257^e*4196191*∏ q ∈ Q,q := by
    rw [← E]
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun q : ℕ => q+1) hp) _
  have HQ : 0 < ∏ q ∈ Q,q := Finset.prod_pos (fun q hq => (hQ q hq).pos)
  have no : ¬r ∣ ∏ q ∈ Q,q := by
    intro h
    obtain ⟨q,hq,dq⟩ := (hr.prime.dvd_finsetProd_iff id).mp h
    exact hab (((Nat.prime_dvd_prime_iff_eq hr (hQ q hq)).mp dq) ▸ hq)
  have v := (Nat.factorization_le_iff_dvd (d:=p+1) (by omega)
    (n:=2^(m+1)*257^e*4196191*∏ q ∈ Q,q) (by positivity)).2 D r
  have vn₂ : ¬ r ∣ 2^(m+1) := fun h => h₂ (hr.dvd_of_dvd_pow h)
  have vn₂₅₇ : ¬ r ∣ 257^e := fun h => h₂₅₇ (hr.dvd_of_dvd_pow h)
  simpa only [Nat.factorization_mul (by positivity : 2^(m+1)*257^e*4196191 ≠ 0) HQ.ne',
    Nat.factorization_mul (by positivity : 2^(m+1)*257^e ≠ 0) (by decide : 4196191 ≠ 0),
    Nat.factorization_mul (by positivity : 2^(m+1) ≠ 0) (by positivity : 257^e ≠ 0),
    Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd vn₂,
    Nat.factorization_eq_zero_of_not_dvd vn₂₅₇,Nat.factorization_eq_zero_of_not_dvd no,
    zero_add, add_zero] using v

end Val257Core

namespace Val257Smooth

/-- Enumerate products by prime-power slots and omit products larger than the cutoff. -/
private def products (U : ℕ) : List (ℕ × ℕ) → List ℕ
  | [] => [1]
  | (p,j)::ps => (products U ps).flatMap fun n =>
      ((List.range (j+1)).map fun i => p^i*n).filter (· ≤ U)

theorem mem_products {U n : ℕ} (ps : List (ℕ × ℕ))
    (hn : n ≠ 0) (hU : n ≤ U)
    (sup : ∀ r : ℕ, r.Prime → r ∣ n → ∃ j, (r,j) ∈ ps ∧ n.factorization r ≤ j) :
    n ∈ products U ps := by
  induction ps generalizing n with
  | nil =>
    have eq : n=1 := by
      by_contra h
      obtain ⟨r,hr,hd⟩ := Nat.exists_prime_and_dvd h
      obtain ⟨j,hj,_⟩ := sup r hr hd
      simp at hj
    simp [products,eq]
  | cons u ps ih =>
    obtain ⟨p,j⟩ := u
    let v := n.factorization p
    let a := ordCompl[p] n
    have H : p^v*a=n := Nat.ordProj_mul_ordCompl_eq_self n p
    have av : a ≠ 0 := (Nat.ordCompl_pos p hn).ne'
    have div : a ∣ n := Nat.ordCompl_dvd n p
    by_cases pv : v ≤ j
    · have ah : a ∈ products U ps := by
        apply ih av ((Nat.ordCompl_le n p).trans hU)
        intro r hr hd
        obtain ⟨t,ht,he⟩ := sup r hr (hd.trans div)
        have ne : r ≠ p := by
          rintro rfl
          exact Nat.not_dvd_ordCompl hr hn hd
        exact ⟨t,(List.mem_cons.mp ht).resolve_left (fun h => ne (congrArg Prod.fst h)),
          ((Nat.factorization_le_iff_dvd av hn).2 div r).trans he⟩
      rw [products,List.mem_flatMap]
      refine ⟨a,ah,?_⟩
      apply List.mem_filter.mpr
      exact ⟨List.mem_map.mpr ⟨v,List.mem_range.mpr (by omega),H⟩,by simpa using hU⟩
    · have pos : 0 < v := by omega
      have pp : p.Prime := by
        by_contra nope
        exact (Nat.ne_of_gt pos) (Nat.factorization_eq_zero_of_not_prime n nope)
      have dp : p ∣ n := pp.dvd_iff_one_le_factorization hn |>.2 pos
      obtain ⟨t,ht,htv⟩ := sup p pp dp
      have tmem : (p,t) ∈ ps := (List.mem_cons.mp ht).resolve_left (fun eq => by
        have := congrArg Prod.snd eq
        change t=j at this
        exact pv (this ▸ htv))
      have rest : n ∈ products U ps := by
        apply ih hn hU
        intro r hr hd
        by_cases heq : r=p
        · subst r
          exact ⟨t,tmem,htv⟩
        obtain ⟨s,hs,hsv⟩ := sup r hr hd
        exact ⟨s,(List.mem_cons.mp hs).resolve_left (fun eq => heq (congrArg Prod.fst eq)),hsv⟩
      rw [products,List.mem_flatMap]
      refine ⟨n,rest,List.mem_filter.mpr ⟨List.mem_map.mpr ⟨0,by simp,by simp⟩,by simpa using hU⟩⟩

end Val257Smooth

open Finset
open Val257Core Val257Smooth

namespace Val257Small

private def candidates : List ℕ :=
  [3967,4111,7933,8191,8221,16381,16447,19423,32887,37633,63463,63487,126943,131071,
   155383,253951,262111,263071,263167,507901,524221,524287,528391,602143]

private def slots : List (ℕ × ℕ) :=
  [(2,19),(257,2),(31,1),(223,1),(607,1)] ++ candidates.map (fun q => (q,1))

private def factors : List ℕ := [5,7,11,13,17,19,29,41,53,59,107,181,419]

private def ok (n : ℕ) : Bool :=
  if n%2=0 ∧ 2222 < n-1 ∧ (n-1)%3=1 then
    candidates.contains (n-1) || factors.any (fun d => decide (1 < d ∧ d < n-1 ∧ d ∣ n-1))
  else true

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
private theorem all_ok : (products 1000001 slots).all ok = true := by decide +kernel

private theorem valuation_cap {r n j : ℕ} (hr : r.Prime) (hn : n ≠ 0)
    (h : n < r^(j+1)) : n.factorization r ≤ j := by
  by_contra! bad
  have hd := (hr.pow_dvd_iff_le_factorization hn).mpr bad
  exact (Nat.not_le_of_gt h) (Nat.le_of_dvd (by omega) hd)

theorem in_table {m e : ℕ} {Q : Finset ℕ} (hQ : ∀ p ∈ Q, p.Prime)
    (absent : ∀ r ∈ ({3,31,223,607} : Finset ℕ), r ∉ Q)
    (E : (2^m+1)*(1+257^e)*8388608*∏ q ∈ Q, (q+1) =
      2^(m+1)*257^e*4196191*∏ q ∈ Q, q)
    {p : ℕ} (hp : p ∈ Q) (bound : p ≤ 1000000) : p ∈ candidates := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    have pl := lower hQ E hp
    have pr := hQ p hp
    have pc := extra_residue hQ (absent 3 (by simp)) E hp
    obtain ⟨u,hu⟩ := pr.odd_of_ne_two (by omega)
    have hs : ∀ r : ℕ, r.Prime → r ∣ p+1 → ∃ j, (r,j) ∈ slots ∧ (p+1).factorization r ≤ j := by
      intro r hr hd
      rcases donor hQ E hr hp hd with rfl | rfl | rfl | rfl | rfl | hrQ
      · exact ⟨19,by simp [slots],valuation_cap hr (by omega) (by norm_num; omega)⟩
      · exact ⟨2,by simp [slots],valuation_cap hr (by omega) (by norm_num; omega)⟩
      · refine ⟨1,by simp [slots],(protected_exponent hQ E hp hr (by decide) (by decide)
            (absent 31 (by simp))).trans ?_⟩
        decide +kernel
      · refine ⟨1,by simp [slots],(protected_exponent hQ E hp hr (by decide) (by decide)
            (absent 223 (by simp))).trans ?_⟩
        decide +kernel
      · refine ⟨1,by simp [slots],(protected_exponent hQ E hp hr (by decide) (by decide)
            (absent 607 (by simp))).trans ?_⟩
        decide +kernel
      · have rl := lower hQ E hrQ
        obtain ⟨v,hv⟩ := hr.odd_of_ne_two (by omega)
        have le := Nat.le_of_dvd (by omega : 0<p+1) hd
        have ne : r ≠ p := fun h => hr.not_dvd_one (by simpa only [← h,Nat.dvd_add_self_left] using hd)
        have lt : r < p := by omega
        have mem := ih r lt hrQ (by omega)
        refine ⟨1, List.mem_append_right _ (List.mem_map.mpr ⟨r,mem,rfl⟩),
          valuation_cap hr (by omega) ?_⟩
        have prod := Nat.mul_le_mul rl rl
        rw [show (1+1:ℕ)=2 by decide, pow_two]
        nlinarith
    have mem := mem_products slots (n:=p+1) (U:=1000001)
      (by omega) (by omega) hs
    have step := List.all_eq_true.mp all_ok (p+1) mem
    have ev : (p+1)%2=0 := by omega
    simp only [ok,Nat.add_sub_cancel,if_pos (show (p+1)%2=0 ∧ 2222<p ∧ p%3=1 from ⟨ev,pl,pc⟩),
      Bool.or_eq_true,List.contains_iff_mem,List.any_eq_true,decide_eq_true_eq] at step
    rcases step with h | ⟨r,_,hr0,hrp,hd⟩
    · exact h
    · rcases (Nat.dvd_prime pr).mp hd with h | h <;> omega

end Val257Small

namespace Val257Bridge

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

private def support : List ℕ := [2,3,5,7,19,31,223,257,607] ++ Val257Small.candidates

theorem support_and_sources {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=257)
    (d₅ : 5 ∣ n) (d₁₉ : 19 ∣ n) (d₇ : 7 ∣ n) (d₃₁ : 31 ∣ n)
    (d₂₂₃ : 223 ∣ n) (d₆₀₇ : 607 ∣ n) :
    (∀ q : ℕ, q.Prime → q ∣ n → q ≤ 1000000 → q ∈ support) ∧
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 →
      (q ∣ 2^(padicValNat 2 n)+1 ∨ q ∣ 1+257^(n.factorization 257)) → q ∣ n) := by
  let B : Finset ℕ := {3,5,7,19,31,223,607}
  let P := (n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({257} : Finset ℕ))
  let Q := P \ B
  have nz := hn.2.ne'
  have hpz : Nat.Prime 257 := by norm_num
  obtain ⟨dz,hs⟩ := simple_of_unique_repeated nz hu
  have zmem : 257 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hpz,dz,nz⟩
  obtain ⟨hp,E⟩ := kernel_balance_one hn zmem (by decide) hs
  change ∀ p ∈ P, p.Prime ∧ p ≠ 2 at hp
  rw [Nat.factorization_def n Nat.prime_two] at E
  change (2^padicValNat 2 n+1)*(1+257^n.factorization 257)*(∏ p ∈ P,(p+1)) =
    2^(padicValNat 2 n+1)*257^n.factorization 257*(∏ p ∈ P,p) at E
  have core : ∀ c : ℕ, c.Prime → c ∣ 257^(n.factorization 257) → c ∈ ({257} : Finset ℕ) :=
    fun c cp cd => mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq cp hpz).mp (cp.dvd_of_dvd_pow cd))
  obtain ⟨child,seed,_,_,_,_,seed',_⟩ := facts hp core E
  have to_P {q : ℕ} (pr : q.Prime) (q₂ : q ≠ 2) (qz : q ≠ 257) (d : q ∣ n) : q ∈ P :=
    mem_filter.mpr ⟨mem_erase.mpr ⟨q₂,Nat.mem_primeFactors.mpr ⟨pr,d,nz⟩⟩,fun h => qz (mem_singleton.mp h)⟩
  have of_P {q : ℕ} (h : q ∈ P) : q ∣ n :=
    Nat.dvd_of_mem_primeFactors (mem_erase.mp (mem_filter.mp h).1).2
  have h₅ : 5 ∈ P := to_P (by decide) (by decide) (by decide) d₅
  have h₃ : 3 ∈ P := child 3 Nat.prime_three (by decide) (by decide) 5 h₅ (by decide)
  have subset : B ⊆ P := by
    intro p hp
    simp only [B,mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h₃
    · exact h₅
    · exact to_P (by decide) (by decide) (by decide) d₇
    · exact to_P (by decide) (by decide) (by decide) d₁₉
    · exact to_P (by decide) (by decide) (by decide) d₃₁
    · exact to_P (by norm_num) (by decide) (by decide) d₂₂₃
    · exact to_P (by norm_num) (by decide) (by decide) d₆₀₇
  have qs : ∀ q ∈ Q, Nat.Prime q := fun q h => (hp q (mem_sdiff.mp h).1).1
  have avoid : ∀ q ∈ ({3,31,223,607} : Finset ℕ), q ∉ Q := by
    intro q h hq
    apply (mem_sdiff.mp hq).2
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl <;> simp [B]
  have E' := Val257Core.stripped subset E
  constructor
  · intro q pr hd le
    by_cases h₂ : q=2
    · simp [support,h₂]
    by_cases hz : q=257
    · simp [support,hz]
    by_cases base : q ∈ B
    · simp only [B,mem_insert,mem_singleton] at base
      rcases base with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [support]
    exact List.mem_append_right _ (Val257Small.in_table qs avoid E' (mem_sdiff.mpr ⟨to_P pr h₂ hz hd,base⟩) le)
  · intro q pr h₂ hz d
    exact of_P (d.elim (seed q pr h₂ (by simpa using hz)) (seed' q pr h₂ (by simpa using hz)))

end Val257Bridge

namespace Val257Roots

/-- An odd prime dividing (b^{2^s t}+1) is 1 modulo (2^{s+1}). -/
theorem congruence {q b s t : ℕ} (hq : q.Prime) (h₂ : q ≠ 2)
    (hd : q ∣ b^(2^s*t)+1) : 2^(s+1) ∣ q-1 := by
  let : Fact q.Prime := ⟨hq⟩
  let u : ZMod q := (b : ZMod q)^t
  have H : u^(2^s) = -1 := by
    have hz := (ZMod.natCast_eq_zero_iff (b^(2^s*t)+1) q).mpr hd
    push_cast at hz
    simpa only [u,← pow_mul, Nat.mul_comm t] using eq_neg_of_add_eq_zero_left hz
  have n2 : (2 : ZMod q) ≠ 0 := fun h => h₂
    ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 q).mp (by exact_mod_cast h)))
  have not_one : u^(2^s) ≠ 1 := by
    rw [H]
    intro eq
    apply n2
    linear_combination -eq
  have exact_order : orderOf u = 2^(s+1) := by
    apply orderOf_eq_prime_pow not_one
    rw [pow_succ,pow_mul,H]
    norm_num
  have nz : u ≠ 0 := by
    rintro h
    rw [h,zero_pow (by positivity)] at H
    exact (neg_ne_zero.mpr (one_ne_zero : (1 : ZMod q) ≠ 0)) H.symm
  exact exact_order ▸ ZMod.orderOf_dvd_card_sub_one nz

/-- The exceptional prime 37633 also cannot occur in the power-of-two component. -/
theorem no_37633_two {m : ℕ} (hm : m%16=8) : ¬37633 ∣ 2^m+1 := by
  intro hd
  have hz := (ZMod.natCast_eq_zero_iff (2^m+1) 37633).mpr hd
  push_cast at hz
  have hneg : (2 : ZMod 37633)^m = -1 := eq_neg_of_add_eq_zero_left hz
  have cert : (2 : ZMod 37633)^(8*588) = -1 := by
    have e := (ZMod.natCast_eq_natCast_iff (2^(8*588)) 37632 37633).2 (by decide +kernel)
    simpa only [Nat.cast_pow,Nat.cast_ofNat,show (37632 : ZMod 37633) = -1 by decide] using e
  have oddm : Odd (m/8) := ⟨m/16,by omega⟩
  have hleft : ((2 : ZMod 37633)^m)^588 = 1 := by rw [hneg]; norm_num
  have hright : ((2 : ZMod 37633)^(8*588))^(m/8) = -1 := by
    rw [cert,oddm.neg_one_pow]
  have eq : m*588=(8*588)*(m/8) := by omega
  rw [← pow_mul,eq,pow_mul,hright] at hleft
  exact (by decide : (-1 : ZMod 37633) ≠ 1) hleft

/-- At an exponent divisible by 64 the other exceptional residue also disappears. -/
theorem no_37633_257 {e : ℕ} (he : 64 ∣ e) : ¬37633 ∣ 1+257^e := by
  rintro hd
  obtain ⟨k,rfl⟩ := he
  have hz := (ZMod.natCast_eq_zero_iff (1+257^(64*k)) 37633).mpr hd
  push_cast at hz
  have hneg : (257 : ZMod 37633)^(64*k) = -1 := eq_neg_of_add_eq_zero_right hz
  have cert : (257 : ZMod 37633)^(64*147) = 1 := by
    have z := (ZMod.natCast_eq_natCast_iff (257^(64*147)) 1 37633).2 (by decide +kernel)
    simpa only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] using z
  have hleft : ((257 : ZMod 37633)^(64*k))^147 = -1 := by rw [hneg]; norm_num
  rw [← pow_mul,show 64*k*147=64*147*k by ring,pow_mul,cert,one_pow] at hleft
  exact (by decide : (1 : ZMod 37633) ≠ -1) hleft

end Val257Roots

namespace Val257Sources

open Val257Bridge Val257Roots

private theorem filtered (q : ℕ) (hq : q ∈ support) (h : 16 ∣ q-1) : q=257 ∨ q=37633 := by
  have cert : support.all (fun p => decide (16 ∣ p-1 → p=257 ∨ p=37633)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp cert q hq) h

/-- The classified support excludes every ordinary source prime through one million. -/
theorem source_bound {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=257)
    (e64 : 64 ∣ n.factorization 257) (hm : padicValNat 2 n % 16 = 8)
    (d₅ : 5 ∣ n) (d₁₉ : 19 ∣ n) (d₇ : 7 ∣ n) (d₃₁ : 31 ∣ n)
    (d₂₂₃ : 223 ∣ n) (d₆₀₇ : 607 ∣ n) :
    ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 →
      (q ∣ 2^(padicValNat 2 n)+1 ∨ q ∣ 1+257^(n.factorization 257)) → 1000000 < q := by
  let m := padicValNat 2 n
  let e := n.factorization 257
  obtain ⟨sm,src⟩ := support_and_sources hn hu d₅ d₁₉ d₇ d₃₁ d₂₂₃ d₆₀₇
  intro q pr h₂ hz source
  by_contra! small
  have mem := sm q pr (src q pr h₂ hz source) small
  rcases source with d | d
  · have meq : m=2^3*(m/8) := by
      have mm : m%16=8 := hm
      clear * - mm
      omega
    change q ∣ 2^m+1 at d
    have h16 : 16 ∣ q-1 := congruence (b:=2) (s:=3) (t:=m/8) pr h₂ (by simpa only [←meq] using d)
    exact no_37633_two hm ((filtered q mem h16).resolve_left hz ▸ d)
  · change q ∣ 1+257^e at d
    obtain ⟨k,hk⟩ := (show 64 ∣ e from e64)
    have aux : q ∣ 257^(2^6*k)+1 := by
      rw [show (2:ℕ)^6=64 by decide,←hk,Nat.add_comm]
      exact d
    have h128 : 128 ∣ q-1 := congruence (b:=257) (s:=6) (t:=k) pr h₂ aux
    have h16 : 16 ∣ q-1 := dvd_trans (by decide : 16 ∣ 128) h128
    exact no_37633_257 e64 ((filtered q mem h16).resolve_left hz ▸ d)

end Val257Sources

namespace Val257Chains

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

/-- A non-source odd prime divisor with simple exponent must be supplied by a larger odd ordinary prime. -/
theorem greater_supplier {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=257)
    (pq : q.Prime) (q₂ : q ≠ 2) (dq : q ∣ n)
    (ns : ¬ (q ∣ 2^(padicValNat 2 n)+1 ∨ q ∣ 1+257^(n.factorization 257))) :
    ∃ r : ℕ, r.Prime ∧ r ∣ n ∧ q < r ∧ q ∣ r+1 := by
  have products : q ∣ ∏ r ∈ n.primeFactors,(1+r^n.factorization r) := by
    rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
    exact dvd_mul_of_dvd_right dq 2
  obtain ⟨r,hr,hd⟩ := (pq.prime.dvd_finsetProd_iff (fun r : ℕ => 1+r^n.factorization r)).mp products
  have rp := Nat.prime_of_mem_primeFactors hr
  by_cases hr₂ : r=2
  · subst r
    exact False.elim (ns (Or.inl (by simpa only [Nat.factorization_def n Nat.prime_two,Nat.add_comm] using hd)))
  by_cases hrz : r=257
  · subst r
    exact False.elim (ns (Or.inr hd))
  have one := (simple_of_unique_repeated hn.2.ne' hu).2 r hr hr₂ hrz
  rw [one,pow_one,Nat.add_comm] at hd
  have le := Nat.le_of_dvd (by omega : 0<r+1) hd
  have ne : q ≠ r := by
    rintro rfl
    exact pq.not_dvd_one (by simpa only [Nat.dvd_add_self_left] using hd)
  obtain ⟨u,hu'⟩ := pq.odd_of_ne_two q₂
  obtain ⟨v,hv⟩ := rp.odd_of_ne_two hr₂
  exact ⟨r,rp,Nat.dvd_of_mem_primeFactors hr,by omega,hd⟩

private def large (n q : ℕ) : Prop := ∃ r : ℕ, r.Prime ∧ r ∣ n ∧ 1000000 < r ∧ q ∣ r+1

/-- Every chain beginning at 3967 exits the table in at most three supplier edges. -/
theorem routes {n : ℕ} (seed : 3967 ∣ n)
    (advance : ∀ q : ℕ, q.Prime → q ∣ n → 2222 < q → q ≤ 1000000 →
      ∃ r : ℕ, r.Prime ∧ r ∣ n ∧ q < r ∧ q ∣ r+1)
    (small : ∀ r : ℕ, r.Prime → r ∣ n → 2222 < r → r ≤ 1000000 → r ∈ Val257Small.candidates) :
    large n 3967 ∨ (126943 ∣ n ∧ large n 126943) ∨
      (7933 ∣ n ∧ (large n 7933 ∨ (63463 ∣ n ∧ large n 63463))) := by
  have jump (q : ℕ) (l : List ℕ) (qc : ∀ r ∈ Val257Small.candidates, q ∣ r+1 → r ∈ l)
      (pr : q.Prime) (hd : q ∣ n) (lo : 2222 < q) (le : q ≤ 1000000) :
      large n q ∨ ∃ r ∈ l, r ∣ n := by
    obtain ⟨r,rp,rd,gt,d⟩ := advance q pr hd lo le
    by_cases h : r ≤ 1000000
    · exact Or.inr ⟨r,qc r (small r rp rd (by omega) h) d,rd⟩
    · exact Or.inl ⟨r,rp,rd,by omega,d⟩
  have cert (q : ℕ) (l : List ℕ)
      (h : Val257Small.candidates.all (fun r => decide (q ∣ r+1 → r ∈ l)) = true) :
      ∀ r ∈ Val257Small.candidates, q ∣ r+1 → r ∈ l :=
    fun r hr => of_decide_eq_true (List.all_eq_true.mp h r hr)
  have beyond (q : ℕ) (h : Val257Small.candidates.all (fun r => decide (q ∣ r+1 → r ∈ ([] : List ℕ))) = true)
      (pr : q.Prime) (hd : q ∣ n) (lo : 2222 < q) (le : q ≤ 1000000) : large n q := by
    rcases jump q [] (cert q [] h) pr hd lo le with ans|⟨r,hr,_⟩
    · exact ans
    · simp at hr
  rcases jump 3967 [7933,126943] (cert _ _ (by decide +kernel)) (by norm_num) seed
      (by decide) (by decide) with ans | ⟨r,mem,hd⟩
  · exact Or.inl ans
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · right; right
    refine ⟨hd,?_⟩
    rcases jump 7933 [63463] (cert _ _ (by decide +kernel)) (by norm_num) hd
      (by decide) (by decide) with ans | ⟨r,mem,hd'⟩
    · exact Or.inl ans
    have eq := List.mem_singleton.mp mem
    subst r
    exact Or.inr ⟨hd',beyond _ (by decide +kernel) (by norm_num) hd' (by decide) (by decide)⟩
  · exact Or.inr (Or.inl ⟨hd,beyond _ (by decide +kernel) (by norm_num) hd (by decide) (by decide)⟩)

end Val257Chains

namespace Val257OddPart

/-- A small composite witness is enough to exclude an odd divisor of the binary exponent. -/
theorem exclude {m s q : ℕ} (hm : m%16=8)
    (roots : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 257 → r ∣ 2^m+1 → 1000000 < r)
    (hq : 1 < q) (le : q ≤ 1000000) (h₂ : ¬2 ∣ q) (hz : ¬257 ∣ q)
    (cert : q ∣ 2^(8*s)+1) : ¬s ∣ m/8 := by
  rintro ⟨t,ht⟩
  have oddpart : Odd (m/8) := ⟨m/16,by omega⟩
  have oddt : Odd t := by
    rcases Nat.even_or_odd t with ⟨u,hu⟩ | answer
    · have evenpart : Even (m/8) := ⟨s*u,by rw [ht,hu]; ring⟩
      exact (Nat.not_even_iff_odd.mpr oddpart evenpart).elim
    · exact answer
  have meq : m=(8*s)*t := by
    calc m = 8*(m/8) := by omega
         _ = (8*s)*t := by rw [ht]; ring
  have lift : 2^(8*s)+1 ∣ 2^m+1 := by
    have d := Odd.nat_add_dvd_pow_add_pow (2^(8*s)) 1 oddt
    simpa only [one_pow,←pow_mul,←meq] using d
  let r := q.minFac
  have rp : r.Prime := Nat.minFac_prime (by omega)
  have rd : r ∣ q := Nat.minFac_dvd q
  have bound := roots r rp (fun x => h₂ (x ▸ rd)) (fun x => hz (x ▸ rd))
    (rd.trans (cert.trans lift))
  have := Nat.le_of_dvd (by omega : 0<q) rd
  omega

end Val257OddPart

namespace Val257Obstructions

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

private structure Rules (n : ℕ) : Prop where
  support : ∀ q : ℕ, q.Prime → q ∣ n → q ≤ 1000000 → q ∈ Val257Bridge.support
  source : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → q ∣ 2^(padicValNat 2 n)+1 → q ∣ n
  beyond : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → q ∣ 2^(padicValNat 2 n)+1 → 1000000 < q
  child : ∀ p q : ℕ, p.Prime → p ≠ 2 → p ≠ 257 → q.Prime → q ≠ 2 → q ≠ 257 →
    q ∣ n → p ∣ q+1 → p ∣ n
  residue : ∀ q : ℕ, q.Prime → q ∣ n → 1000000 < q → q%3 = 1

theorem rules {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=257) (d5 : 5 ∣ n)
    (sm : ∀ q : ℕ, q.Prime → q ∣ n → q ≤ 1000000 → q ∈ Val257Bridge.support)
    (bound : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → q ∣ 2^(padicValNat 2 n)+1 → 1000000 < q) :
    Rules n := by
  let P := (n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({257} : Finset ℕ))
  have hpz : Nat.Prime 257 := by norm_num
  obtain ⟨dz,hs⟩ := simple_of_unique_repeated hn.2.ne' hu
  have zmem : 257 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hpz,dz,hn.2.ne'⟩
  obtain ⟨hp,E⟩ := kernel_balance_one hn zmem (by decide) hs
  change ∀ p ∈ P, p.Prime ∧ p ≠ 2 at hp
  rw [Nat.factorization_def n Nat.prime_two] at E
  have core : ∀ c : ℕ, c.Prime → c ∣ 257^(n.factorization 257) → c ∈ ({257} : Finset ℕ) :=
    fun c cp cd => mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq cp hpz).mp (cp.dvd_of_dvd_pow cd))
  obtain ⟨child,seed,unique,_⟩ := facts hp core E
  have toP {q : ℕ} (pq : q.Prime) (h₂ : q≠2) (hz : q≠257) (d : q∣n) : q∈P :=
    mem_filter.mpr ⟨mem_erase.mpr ⟨h₂,Nat.mem_primeFactors.mpr ⟨pq,d,hn.2.ne'⟩⟩,fun h => hz (mem_singleton.mp h)⟩
  have ofP {q : ℕ} (h : q∈P) : q∣n :=
    Nat.dvd_of_mem_primeFactors (mem_erase.mp (mem_filter.mp h).1).2
  refine ⟨sm,fun q pq h₂ hz d => ofP (seed q pq h₂ (by simpa using hz) d),bound,?_,?_⟩
  · intro p q pp p₂ pz pq q₂ qz qn d
    exact ofP (child p pp p₂ (by simpa using pz) q (toP pq q₂ qz qn) d)
  · intro q pq qn lo
    have qP := toP pq (by omega) (by omega) qn
    have fiveP := toP (by decide : Nat.Prime 5) (by decide) (by decide) d5
    have nod : ¬ 3 ∣ q := fun d => (by omega : q≠3) (((Nat.prime_dvd_prime_iff_eq Nat.prime_three pq).mp d).symm)
    have noadd : ¬ 3 ∣ q+1 := fun d => (by omega : q≠5)
      (unique 3 Nat.prime_three (by decide) (by decide) q qP 5 fiveP d (by decide))
    omega

theorem odd_lift {m s : ℕ} (hm : m%16=8) (sd : s ∣ m/8) : 2^(8*s)+1 ∣ 2^m+1 := by
  obtain ⟨t,ht⟩ := sd
  have oddpart : Odd (m/8) := ⟨m/16,by omega⟩
  have oddt : Odd t := by
    rcases Nat.even_or_odd t with ⟨u,hu⟩ | answer
    · have evenpart : Even (m/8) := ⟨s*u,by rw [ht,hu]; ring⟩
      exact (Nat.not_even_iff_odd.mpr oddpart evenpart).elim
    · exact answer
  have meq : m=(8*s)*t := by
    calc m = 8*(m/8) := by omega
         _ = (8*s)*t := by rw [ht]; ring
  simpa only [one_pow,←pow_mul,←meq] using Odd.nat_add_dvd_pow_add_pow (2^(8*s)) 1 oddt

private theorem one_mod_three (N : ℕ) (nz : 0 < N) (h : ∀ p : ℕ, p.Prime → p ∣ N → p%3=1) :
    N%3=1 := by
  induction N using Nat.recOnMul with
  | zero => omega
  | one => decide
  | prime p hp => exact h p hp (dvd_refl p)
  | mul a b ha hb =>
    have ha' := ha (Nat.pos_of_mul_pos_right nz) (fun p hp d => h p hp (dvd_mul_of_dvd_left d b))
    have hb' := hb (Nat.pos_of_mul_pos_left nz) (fun p hp d => h p hp (dvd_mul_of_dvd_right d a))
    rw [Nat.mul_mod,ha',hb']

theorem bad_factor {n s D : ℕ} (o : Rules n) (hm : padicValNat 2 n%16=8)
    (nz : 0<D) (bad : D%3=2) (h₂ : ¬2∣D) (hz : ¬257∣D)
    (cert : D ∣ 2^(8*s)+1) : ¬s ∣ (padicValNat 2 n)/8 := by
  intro hs
  have d := cert.trans (odd_lift hm hs)
  have a := one_mod_three D nz <| by
    intro p pp pd
    have n₂ : p≠2 := fun e => h₂ (e ▸ pd)
    have nz' : p≠257 := fun e => hz (e ▸ pd)
    exact o.residue p pp (o.source p pp n₂ nz' (pd.trans d)) (o.beyond p pp n₂ nz' (pd.trans d))
  omega

end Val257Obstructions

namespace Val257SmallOdd

private def modPower (a n m : ℕ) : ℕ :=
  Nat.binaryRec (motive := fun _ => ℕ) (1 % m)
    (fun b _ t => (if b then a * (t * t) else t * t) % m) n

private theorem cast_modPower (a n m : ℕ) :
    (modPower a n m : ZMod m) = (a : ZMod m) ^ n := by
  induction n using Nat.binaryRec with
  | zero => simp [modPower, ZMod.natCast_mod]
  | bit b n ih =>
    unfold modPower
    rw [Nat.binaryRec_eq b n (Or.inl (by
      change ((1 % m) * (1 % m)) % m = 1 % m
      simpa only [one_mul] using (Nat.mul_mod 1 1 m).symm))]
    change (((if b then a * (modPower a n m * modPower a n m)
      else modPower a n m * modPower a n m) % m : ℕ) : ZMod m) =
      (a : ZMod m) ^ (n.bit b)
    rw [ZMod.natCast_mod]
    cases b
    · simp [Nat.bit, two_mul, pow_add, ih]
    · simp [Nat.bit, pow_add, ih, mul_comm, pow_mul, pow_two]

private theorem modPower_lt (a n m : ℕ) (hm : 0 < m) : modPower a n m < m := by
  induction n using Nat.binaryRec with
  | zero => exact Nat.mod_lt _ hm
  | bit b n _ =>
    unfold modPower
    rw [Nat.binaryRec_eq b n (Or.inl (by
      change ((1 % m) * (1 % m)) % m = 1 % m
      simpa only [one_mul] using (Nat.mul_mod 1 1 m).symm))]
    exact Nat.mod_lt _ hm

private theorem mem_prime_factors {q : ℕ} (hq : q.Prime) (factors : List ℕ)
    (hf : ∀ d ∈ factors, Nat.Prime d) (h : q ∣ factors.prod) : q ∈ factors := by
  induction factors with
  | nil => exact (hq.not_dvd_one h).elim
  | cons d ds ih =>
    rcases hq.dvd_mul.mp (show q ∣ d * ds.prod from h) with hd | hd
    · exact List.mem_cons.mpr (Or.inl
        ((Nat.prime_dvd_prime_iff_eq hq (hf d (by simp))).mp hd))
    · exact List.mem_cons.mpr (Or.inr (ih (fun x hx => hf x (by simp [hx])) hd))

private theorem prime_from_factors (N a : ℕ) (factors : List ℕ) (hN : 1 < N)
    (hprod : factors.prod = N - 1) (hf : ∀ d ∈ factors, Nat.Prime d)
    (hfirst : modPower a (N - 1) N = 1)
    (hrest : ∀ d ∈ factors, modPower a ((N - 1) / d) N ≠ 1) : N.Prime := by
  apply lucas_primality N (a : ZMod N)
  · simpa only [hfirst, Nat.cast_one] using (cast_modPower a (N - 1) N).symm
  · intro q hq hd hpow
    have hmem := mem_prime_factors hq factors hf (hprod.symm ▸ hd)
    have hcast : (modPower a ((N - 1) / q) N : ZMod N) = (1 : ℕ) := by
      rw [cast_modPower, Nat.cast_one, hpow]
    have hcong := (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
    have hlt : modPower a ((N - 1) / q) N < N := modPower_lt a _ N (by omega)
    exact hrest q hmem (by
      simpa only [Nat.ModEq, Nat.mod_eq_of_lt hlt,
        Nat.mod_eq_of_lt hN] using hcong)



private structure Certificate where
  p : ℕ
  generator : ℕ
  factors : List ℕ

private def valid (known : List ℕ) (c : Certificate) : Bool :=
  decide (1<c.p ∧ c.factors.prod=c.p-1 ∧ modPower c.generator (c.p-1) c.p=1 ∧
    c.factors.all (fun d => decide (d∈known ∧ modPower c.generator ((c.p-1)/d) c.p≠1))=true)

private def verify : List ℕ → List Certificate → Bool
  | _, [] => true
  | known, c::rest => valid known c && verify (c.p::known) rest

private theorem valid_prime {known : List ℕ} {c : Certificate}
    (pr : ∀ p∈known, Nat.Prime p) (v : valid known c=true) : c.p.Prime := by
  have h := of_decide_eq_true (show decide _ = true from v)
  have each := fun d hd => of_decide_eq_true (List.all_eq_true.mp h.2.2.2 d hd)
  exact prime_from_factors c.p c.generator c.factors h.1 h.2.1
    (fun d hd => pr d (each d hd).1) h.2.2.1 (fun d hd => (each d hd).2)

private theorem verify_sound {known : List ℕ} {l : List Certificate}
    (pr : ∀ p∈known, Nat.Prime p) (ok : verify known l=true) : ∀ c∈l, c.p.Prime := by
  induction l generalizing known with
  | nil => simp
  | cons c rest ih =>
    obtain ⟨v,next⟩ := Bool.and_eq_true_iff.mp (show (valid known c && verify (c.p::known) rest) = true from ok)
    have cp := valid_prime pr v
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hr
    · exact cp
    · apply ih (known:=c.p::known) _ next x hr
      intro y hy
      rcases List.mem_cons.mp hy with rfl|inSeed
      · exact cp
      · exact pr y inSeed

private def seed : List ℕ := [2, 3, 5, 7, 11, 13, 17, 29, 37, 43, 47, 71, 73, 79, 83, 97, 101, 107, 109, 113, 137, 139, 149, 151, 157, 167, 181, 193, 197, 229, 241, 257, 347, 653, 673, 683, 881, 907, 1381, 2687, 5483, 5791]

private def certificates : List Certificate :=
  [⟨20897,3,[2, 2, 2, 2, 2, 653]⟩,
   ⟨21341,2,[2, 2, 5, 11, 97]⟩,
   ⟨38219,2,[2, 97, 197]⟩,
   ⟨43441,11,[2, 2, 2, 2, 3, 5, 181]⟩,
   ⟨65537,3,[2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]⟩,
   ⟨92657,3,[2, 2, 2, 2, 5791]⟩,
   ⟨115903,3,[2, 3, 3, 47, 137]⟩,
   ⟨356299,2,[2, 3, 43, 1381]⟩,
   ⟨603131,2,[2, 5, 11, 5483]⟩,
   ⟨744721,33,[2, 2, 2, 2, 3, 5, 29, 107]⟩,
   ⟨1489441,11,[2, 2, 2, 2, 2, 3, 5, 29, 107]⟩,
   ⟨2607359,29,[2, 13, 17, 17, 347]⟩,
   ⟨4443181,10,[2, 2, 3, 5, 7, 71, 149]⟩,
   ⟨12062621,2,[2, 2, 5, 603131]⟩,
   ⟨15751691,2,[2, 5, 17, 92657]⟩,
   ⟨17504303,5,[2, 229, 38219]⟩,
   ⟨22253377,5,[2, 2, 2, 2, 2, 2, 3, 115903]⟩,
   ⟨286314449,3,[2, 2, 2, 2, 7, 7, 7, 7, 29, 257]⟩,
   ⟨2139127681,14,[2, 2, 2, 2, 2, 2, 2, 3, 5, 17, 65537]⟩,
   ⟨4278255361,23,[2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 17, 65537]⟩,
   ⟨33137243899,2,[2, 3, 11, 113, 4443181]⟩,
   ⟨286297736737,7,[2, 2, 2, 2, 2, 3, 11, 79, 79, 43441]⟩,
   ⟨934309676929,11,[2, 2, 2, 2, 2, 2, 2, 3, 139, 17504303]⟩,
   ⟨17599749180031,3,[2, 3, 3, 5, 683, 286314449]⟩,
   ⟨2024020769633129857,5,[2, 2, 2, 2, 2, 2, 2, 3, 83, 157, 907, 20897, 21341]⟩,
   ⟨3508428556083287152033,5,[2, 2, 2, 2, 2, 3, 71, 83, 151, 2607359, 15751691]⟩,
   ⟨127686990171183173306497,5,[2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 73, 149, 193, 17599749180031]⟩,
   ⟨255373980342366346612993,5,[2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 73, 149, 193, 17599749180031]⟩,
   ⟨9864985215783886392970452961,22,[2, 2, 2, 2, 2, 3, 3, 5, 7, 13, 17, 97, 193, 241, 673, 65537, 22253377]⟩,
   ⟨17547835073985096343806660481,11,[2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 109, 881, 2687, 356299, 33137243899]⟩,
   ⟨19729970431567772785940905921,22,[2, 2, 2, 2, 2, 2, 3, 3, 5, 7, 13, 17, 97, 193, 241, 673, 65537, 22253377]⟩,
   ⟨39459940863135545571881811841,23,[2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 7, 13, 17, 97, 193, 241, 673, 65537, 22253377]⟩,
   ⟨78919881726271091143763623681,47,[2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 7, 13, 17, 97, 193, 241, 673, 65537, 22253377]⟩]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private theorem verified : verify seed certificates=true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem number_prime (p : ℕ) (mem : p ∈ seed ++ certificates.map Certificate.p) : p.Prime := by
  have sp : seed.all (fun q => decide q.Prime)=true := by decide +kernel
  have primes : ∀ q ∈ seed, q.Prime := fun q h => of_decide_eq_true (List.all_eq_true.mp sp q h)
  rcases List.mem_append.mp mem with h|h
  · exact primes p h
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h
    exact verify_sound primes verified c hc

private def small : List (ℕ × ℕ) :=
  [(3,97), (7,5153), (11,229153), (17,383521), (19,27361), (29,929), (31,8929), (37,80513), (43,4129), (53,1697), (67,4289), (89,290497), (97,782209), (101,203617), (103,19777), (113,3617), (163,41729)]

private def bad : List (ℕ × ℕ) :=
  [(23,549675408461419937), (41,18093927039368350337), (47,3308801), (59,25342605037666235678081), (61,1035817877926014488587133818491976759389034764353), (71,80377573236449), (73,32871186029052837857), (127,131101681409), (131,1211489), (137,1188755858465841569), (151,201946428339028176403778430547534026202276951089975513820806356307878704961)]

private def chains : List ℕ := [5, 13, 79, 83, 107, 109, 139, 149, 157]

set_option maxRecDepth 8000 in
private theorem small_checked : small.all (fun w => decide (1<w.2 ∧ w.2≤1000000 ∧ ¬2∣w.2 ∧ ¬257∣w.2 ∧ w.2∣2^(8*w.1)+1))=true := by decide +kernel

set_option maxRecDepth 8000 in
private theorem bad_checked : bad.all (fun w => decide (0<w.2 ∧ w.2%3=2 ∧ ¬2∣w.2 ∧ ¬257∣w.2 ∧ w.2∣2^(8*w.1)+1))=true := by decide +kernel

private theorem chain_exclusions {n s : ℕ} (o : Val257Obstructions.Rules n)
    (hm : padicValNat 2 n%16=8) (mem : s∈chains) : ¬s ∣ (padicValNat 2 n)/8 := by
  intro sd
  have root := Val257Obstructions.odd_lift hm sd
  simp only [chains,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have d0 := o.source 4278255361 (number_prime 4278255361 (by decide +kernel)) (by decide) (by decide) ((by decide +kernel : 4278255361 ∣ 2^(8*5)+1).trans root)
    have d1 := o.child 2139127681 4278255361 (number_prime 2139127681 (by decide +kernel)) (by decide) (by decide) (number_prime 4278255361 (by decide +kernel)) (by decide) (by decide) d0 (by decide)
    have d2 := o.child 101 2139127681 (number_prime 101 (by decide +kernel)) (by decide) (by decide) (number_prime 2139127681 (by decide +kernel)) (by decide) (by decide) d1 (by decide)
    exact (by decide +kernel : 101 ∉ Val257Bridge.support) (o.support 101 (number_prime 101 (by decide +kernel)) d2 (by decide))
  · have d0 := o.source 78919881726271091143763623681 (number_prime 78919881726271091143763623681 (by decide +kernel)) (by decide) (by decide) ((by decide +kernel : 78919881726271091143763623681 ∣ 2^(8*13)+1).trans root)
    have d1 := o.child 39459940863135545571881811841 78919881726271091143763623681 (number_prime 39459940863135545571881811841 (by decide +kernel)) (by decide) (by decide) (number_prime 78919881726271091143763623681 (by decide +kernel)) (by decide) (by decide) d0 (by decide)
    have d2 := o.child 19729970431567772785940905921 39459940863135545571881811841 (number_prime 19729970431567772785940905921 (by decide +kernel)) (by decide) (by decide) (number_prime 39459940863135545571881811841 (by decide +kernel)) (by decide) (by decide) d1 (by decide)
    have d3 := o.child 9864985215783886392970452961 19729970431567772785940905921 (number_prime 9864985215783886392970452961 (by decide +kernel)) (by decide) (by decide) (number_prime 19729970431567772785940905921 (by decide +kernel)) (by decide) (by decide) d2 (by decide)
    have d4 := o.child 11 9864985215783886392970452961 (number_prime 11 (by decide +kernel)) (by decide) (by decide) (number_prime 9864985215783886392970452961 (by decide +kernel)) (by decide) (by decide) d3 (by decide)
    exact (by decide +kernel : 11 ∉ Val257Bridge.support) (o.support 11 (number_prime 11 (by decide +kernel)) d4 (by decide))
  · have d0 := o.source 286297736737 (number_prime 286297736737 (by decide +kernel)) (by decide) (by decide) ((by decide +kernel : 286297736737 ∣ 2^(8*79)+1).trans root)
    have d1 := o.child 13 286297736737 (number_prime 13 (by decide +kernel)) (by decide) (by decide) (number_prime 286297736737 (by decide +kernel)) (by decide) (by decide) d0 (by decide)
    exact (by decide +kernel : 13 ∉ Val257Bridge.support) (o.support 13 (number_prime 13 (by decide +kernel)) d1 (by decide))
  · have d0 := o.source 3508428556083287152033 (number_prime 3508428556083287152033 (by decide +kernel)) (by decide) (by decide) ((by decide +kernel : 3508428556083287152033 ∣ 2^(8*83)+1).trans root)
    have d1 := o.child 12062621 3508428556083287152033 (number_prime 12062621 (by decide +kernel)) (by decide) (by decide) (number_prime 3508428556083287152033 (by decide +kernel)) (by decide) (by decide) d0 (by decide)
    exact (by decide : ¬ 12062621%3=1) (o.residue 12062621 (number_prime 12062621 (by decide +kernel)) d1 (by decide))
  · have d0 := o.source 1489441 (number_prime 1489441 (by decide +kernel)) (by decide) (by decide) ((by decide +kernel : 1489441 ∣ 2^(8*107)+1).trans root)
    have d1 := o.child 744721 1489441 (number_prime 744721 (by decide +kernel)) (by decide) (by decide) (number_prime 1489441 (by decide +kernel)) (by decide) (by decide) d0 (by decide)
    exact (by decide +kernel : 744721 ∉ Val257Bridge.support) (o.support 744721 (number_prime 744721 (by decide +kernel)) d1 (by decide))
  · have d0 := o.source 17547835073985096343806660481 (number_prime 17547835073985096343806660481 (by decide +kernel)) (by decide) (by decide) ((by decide +kernel : 17547835073985096343806660481 ∣ 2^(8*109)+1).trans root)
    have d1 := o.child 11 17547835073985096343806660481 (number_prime 11 (by decide +kernel)) (by decide) (by decide) (number_prime 17547835073985096343806660481 (by decide +kernel)) (by decide) (by decide) d0 (by decide)
    exact (by decide +kernel : 11 ∉ Val257Bridge.support) (o.support 11 (number_prime 11 (by decide +kernel)) d1 (by decide))
  · have d0 := o.source 934309676929 (number_prime 934309676929 (by decide +kernel)) (by decide) (by decide) ((by decide +kernel : 934309676929 ∣ 2^(8*139)+1).trans root)
    have d1 := o.child 37 934309676929 (number_prime 37 (by decide +kernel)) (by decide) (by decide) (number_prime 934309676929 (by decide +kernel)) (by decide) (by decide) d0 (by decide)
    exact (by decide +kernel : 37 ∉ Val257Bridge.support) (o.support 37 (number_prime 37 (by decide +kernel)) d1 (by decide))
  · have d0 := o.source 255373980342366346612993 (number_prime 255373980342366346612993 (by decide +kernel)) (by decide) (by decide) ((by decide +kernel : 255373980342366346612993 ∣ 2^(8*149)+1).trans root)
    have d1 := o.child 127686990171183173306497 255373980342366346612993 (number_prime 127686990171183173306497 (by decide +kernel)) (by decide) (by decide) (number_prime 255373980342366346612993 (by decide +kernel)) (by decide) (by decide) d0 (by decide)
    have d2 := o.child 13 127686990171183173306497 (number_prime 13 (by decide +kernel)) (by decide) (by decide) (number_prime 127686990171183173306497 (by decide +kernel)) (by decide) (by decide) d1 (by decide)
    exact (by decide +kernel : 13 ∉ Val257Bridge.support) (o.support 13 (number_prime 13 (by decide +kernel)) d2 (by decide))
  · have d0 := o.source 2024020769633129857 (number_prime 2024020769633129857 (by decide +kernel)) (by decide) (by decide) ((by decide +kernel : 2024020769633129857 ∣ 2^(8*157)+1).trans root)
    have d1 := o.child 167 2024020769633129857 (number_prime 167 (by decide +kernel)) (by decide) (by decide) (number_prime 2024020769633129857 (by decide +kernel)) (by decide) (by decide) d0 (by decide)
    exact (by decide +kernel : 167 ∉ Val257Bridge.support) (o.support 167 (number_prime 167 (by decide +kernel)) d1 (by decide))

private theorem covering : (List.range 167).all (fun s => decide
    (s.Prime → s=2 ∨ s∈small.map Prod.fst ∨ s∈bad.map Prod.fst ∨ s∈chains))=true := by decide +kernel

theorem excluded {n s : ℕ} (o : Val257Obstructions.Rules n) (hm : padicValNat 2 n%16=8)
    (ps : s.Prime) (lt : s<167) : ¬s ∣ (padicValNat 2 n)/8 := by
  have h := of_decide_eq_true (List.all_eq_true.mp covering s (List.mem_range.mpr lt)) ps
  rcases h with rfl | h | h | h
  · omega
  · obtain ⟨⟨a,q⟩,mem,rfl⟩ := List.mem_map.mp h
    have c := of_decide_eq_true (List.all_eq_true.mp small_checked (a,q) mem)
    exact Val257OddPart.exclude hm o.beyond c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2
  · obtain ⟨⟨a,q⟩,mem,rfl⟩ := List.mem_map.mp h
    have c := of_decide_eq_true (List.all_eq_true.mp bad_checked (a,q) mem)
    exact Val257Obstructions.bad_factor o hm c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2
  · exact chain_exclusions o hm h

theorem exponent_lower {n : ℕ} (o : Val257Obstructions.Rules n)
    (hm : padicValNat 2 n%16=8) (lo : 24 ≤ padicValNat 2 n) : 1336 ≤ padicValNat 2 n := by
  let t := (padicValNat 2 n)/8
  have top : 1<t := by dsimp [t]; omega
  have hp := Nat.minFac_prime (by omega : t≠1)
  have dd := Nat.minFac_dvd t
  have lt : 167 ≤ t.minFac := by
    by_contra! h
    exact excluded o hm hp h dd
  have := Nat.le_of_dvd (by omega : 0<t) dd
  dsimp [t] at *
  omega

theorem div_of_modPower {q b e : ℕ} (hq : 1<q) (h : modPower b e q=q-1) : q∣b^e+1 := by
  have neg : (b:ZMod q)^e = -1 := by
    rw [← cast_modPower,h,Nat.cast_sub (by omega : 1≤q)]
    simp
  apply (ZMod.natCast_eq_zero_iff (b^e+1) q).mp
  simp only [Nat.cast_add,Nat.cast_pow,Nat.cast_one,neg,neg_add_cancel]

end Val257SmallOdd

namespace Val257OddTable

/-- Each pair records an exponent divisor and a small divisor of the corresponding binary component. -/
private def witnesses : List (ℕ × ℕ) :=
  [(163,41729), (173,166081), (191,6113), (193,37057), (211,94529), (223,784961), (227,50849), (229,43969),
   (233,7457), (239,7649), (263,58913), (277,17729), (317,40577), (331,275393), (353,33889), (359,11489),
   (373,23873), (383,122561), (389,149377), (397,38113), (409,261761), (419,80449), (443,14177), (449,129313),
   (457,131617), (463,118529), (479,15329), (487,451937), (503,16097), (523,686177), (571,164449), (587,131489),
   (613,39233), (673,64609), (701,22433), (739,47297), (751,720961), (757,72673), (769,590593), (827,79393),
   (863,27617), (881,422881), (907,58049), (941,30113), (953,30497), (991,348833), (1019,32609), (1091,34913),
   (1163,558241), (1193,38177), (1283,41057), (1303,875617), (1321,253633), (1427,593633), (1453,511457), (1483,379649),
   (1499,47969), (1511,48353), (1553,49697), (1559,498881), (1567,702017), (1571,50273), (1583,151969), (1621,414977),
   (1657,159073), (1667,160033), (1693,162529), (1721,55073), (1733,55457), (1759,112577), (1831,644513), (1933,185569),
   (1993,765313), (2029,324641), (2099,67169), (2207,211873), (2243,215329), (2281,364961), (2347,600833), (2381,457153),
   (2393,918913), (2411,77153), (2467,157889), (2539,731233), (2549,81569), (2551,244897), (2591,82913), (2621,83873),
   (2677,171329), (2683,944417), (2699,86369), (2729,349313), (2753,880961), (2791,446561), (2801,89633), (2917,186689),
   (2999,959681), (3011,96353), (3023,96737), (3083,591937), (3119,99809), (3167,304033), (3181,305377), (3187,509921),
   (3203,102497), (3251,104033), (3461,110753), (3517,225089), (3607,230849), (3617,810209), (3691,354337), (3727,357793),
   (3779,120929), (3797,364513), (3803,121697), (3821,122273), (3847,615521), (3989,127649), (4073,130337), (4133,132257),
   (4231,406177), (4513,288833), (4679,149729), (4801,768161), (4931,473377), (4999,319937), (5023,964417), (5081,162593),
   (5099,163169), (5167,330689), (5261,168353), (5273,168737), (5309,169889), (5347,513313), (5351,171233), (5407,865121),
   (5413,866081), (5507,528673), (5519,176609), (5623,899681), (5669,181409), (5741,183713), (5843,560929), (5857,562273),
   (6037,386369), (6073,388673), (6079,389057), (6247,599713), (6287,603553), (6311,201953), (6329,202529), (6389,817793),
   (6469,414017), (6569,210209), (6653,212897), (6761,865409), (6791,217313), (6823,436673), (6833,218657), (6841,656737),
   (7001,224033), (7043,676129), (7057,677473), (7121,227873), (7639,488897), (7789,498497), (7793,249377), (7873,755809),
   (8039,257249), (8123,259937), (8219,263009), (8291,265313), (8543,820129), (8563,822049), (8609,275489), (8663,277217),
   (8861,283553), (8933,857569), (8951,859297), (9029,288929), (9127,876193), (9133,876769), (9227,885793), (9293,297377),
   (9311,297953), (9419,301409), (9431,301793), (9491,303713), (9551,305633), (9629,308129), (9689,310049), (9719,311009),
   (9817,628289), (9901,950497), (10103,969889), (10139,324449), (10141,973537), (10163,325217), (10267,657089), (10391,332513),
   (10529,336929), (11003,352097), (11069,354209), (11369,363809), (11489,367649), (11519,368609), (11579,370529), (11801,377633),
   (11831,378593), (11981,383393), (12251,392033), (12413,397217), (12611,403553), (12923,413537), (13043,417377), (13103,419297),
   (13241,423713), (13451,430433), (13901,444833), (14173,907073), (14249,455969), (14303,457697), (14479,926657), (14489,463649),
   (14591,466913), (14723,471137), (15131,484193), (15193,972353), (15359,491489), (15551,497633), (16139,516449), (16529,528929),
   (16829,538529), (17033,545057), (17093,546977), (17159,549089), (17189,550049), (17489,559649), (17609,563489), (17789,569249),
   (17921,573473), (18143,580577), (18269,584609), (18353,587297), (18461,590753), (18719,599009), (19121,611873), (19211,614753),
   (19421,621473), (19553,625697), (19709,630689), (19793,633377), (19919,637409), (19973,639137), (19991,639713), (20129,644129),
   (20393,652577), (20693,662177), (21611,691553), (21821,698273), (21839,698849), (21893,700577), (22073,706337), (22091,706913),
   (22229,711329), (22409,717089), (22571,722273), (22613,723617), (22709,726689), (22901,732833), (22943,734177), (23801,761633),
   (23873,763937), (24329,778529), (24413,781217), (24473,783137), (24671,789473), (24809,793889), (24851,795233), (25031,800993),
   (25409,813089), (25643,820577), (26111,835553), (26309,841889), (26399,844769), (26573,850337), (26861,859553), (26891,860513),
   (27059,865889), (27239,871649), (27539,881249), (27581,882593), (27701,886433), (27773,888737), (27803,889697), (28211,902753),
   (28289,905249), (28349,907169), (28463,910817), (28493,911777), (28559,913889), (29009,928289), (29033,929057), (29231,935393),
   (29243,935777), (29423,941537), (29669,949409), (29753,952097), (30011,960353), (30293,969377), (30671,981473), (30971,991073),
   (31013,992417), (31019,992609), (31091,994913)]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem checked : witnesses.all (fun w =>
    decide (1 < w.2 ∧ w.2 ≤ 1000000 ∧ ¬2 ∣ w.2 ∧ ¬257 ∣ w.2 ∧ Val257SmallOdd.modPower 2 (8*w.1) w.2=w.2-1)) = true := by
  decide +kernel

theorem excluded {m : ℕ} (hm : m%16=8)
    (roots : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 257 → r ∣ 2^m+1 → 1000000 < r)
    (s q : ℕ) (mem : (s,q) ∈ witnesses) : ¬s ∣ m/8 := by
  have h := of_decide_eq_true (List.all_eq_true.mp checked (s,q) mem)
  exact Val257OddPart.exclude hm roots h.1 h.2.1 h.2.2.1 h.2.2.2.1 (Val257SmallOdd.div_of_modPower h.1 h.2.2.2.2)

end Val257OddTable

namespace Val257Packets

/-- Restrictions inherited from the 3967-positive case together with the prime-factor and exponent certificates. -/
private structure Conditions (n : ℕ) : Prop where
  perfect : Erdos1052.IsUnitaryPerfect n
  repeated : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=257
  exponent : n.factorization 257 % 1024 = 0
  forbidden : ∀ k ∈ ({11,12,13,14,15,16,17,18,20,21,24,28} : Finset ℕ),
    n.factorization 257 % (2*2^k) ≠ 2^k
  residue : padicValNat 2 n % 16 = 8
  lower : 1336 ≤ padicValNat 2 n
  five : 5 ∣ n
  nineteen : 19 ∣ n
  seven : 7 ∣ n
  thirtyone : 31 ∣ n
  twoTwentyThree : 223 ∣ n
  sixHundredSeven : 607 ∣ n
  first : 3967 ∣ n
  missing : ¬4111 ∣ n
  ordinary : ∀ q : ℕ, q.Prime → q ∣ n → q ≤ 1000000 → q ∈ Val257Bridge.support
  roots : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 →
    (q ∣ 2^(padicValNat 2 n)+1 ∨ q ∣ 1+257^(n.factorization 257)) → 1000000 < q
  excludedDivisors : ∀ s q : ℕ, (s,q) ∈ Val257OddTable.witnesses → ¬s ∣ (padicValNat 2 n)/8
  smallExponents : ∀ s : ℕ, s.Prime → s<167 → ¬s ∣ (padicValNat 2 n)/8

theorem packet_routes {n : ℕ} (c : Conditions n) :
    Val257Chains.large n 3967 ∨ (126943 ∣ n ∧ Val257Chains.large n 126943) ∨
      (7933 ∣ n ∧ (Val257Chains.large n 7933 ∨ (63463 ∣ n ∧ Val257Chains.large n 63463))) := by
  apply Val257Chains.routes c.first
  · intro q pq d lo hi
    apply Val257Chains.greater_supplier c.perfect c.repeated pq (by omega) d
    intro src
    exact Nat.not_lt_of_ge hi (c.roots q pq (by omega) (by omega) src)
  · intro q pq d lo hi
    rcases List.mem_append.mp (c.ordinary q pq d hi) with small|large
    · change q ∈ ([2,3,5,7,19,31,223,257,607] : List ℕ) at small
      simp only [List.mem_cons,List.not_mem_nil,or_false] at small
      omega
    · exact large

end Val257Packets

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1

/-- A prime above one million supplies 3967 directly. -/
def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
  (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=257) →
  n.factorization 257 % 1024=0 →
  (∀ k∈({11,12,13,14,15,16,17,18,20,21,24,28}:Finset ℕ), n.factorization 257%(2*2^k)≠2^k) →
  padicValNat 2 n % 16=8 → 1336≤padicValNat 2 n →
  5∣n → 19∣n → 7∣n → 31∣n → 223∣n → 607∣n → 3967∣n → (¬4111∣n) →
  (∀ q : ℕ, q.Prime → q∣n → q≤1000000 → q∈([2,3,5,7,19,31,223,257,607,
    3967,4111,7933,8191,8221,16381,16447,19423,32887,37633,63463,63487,126943,131071,
    155383,253951,262111,263071,263167,507901,524221,524287,528391,602143]:List ℕ)) →
  (∀ q : ℕ, q.Prime → q≠2 → q≠257 → (q∣2^(padicValNat 2 n)+1 ∨ q∣1+257^(n.factorization 257)) → 1000000<q) →
  (∀ s q : ℕ, 1<q → q≤1000000 → (¬2∣q) → (¬257∣q) → q∣2^(8*s)+1 → ¬s∣(padicValNat 2 n)/8) →
  (∀ s : ℕ, s.Prime → s<167 → ¬s∣(padicValNat 2 n)/8) →
  (∃ r : ℕ, r.Prime ∧ r∣n ∧ 1000000<r ∧ 3967∣r+1) → padicValNat 2 n ≤ A

/-- The first supplier is 126943 and a prime above one million supplies it. -/
def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
  (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=257) →
  n.factorization 257 % 1024=0 →
  (∀ k∈({11,12,13,14,15,16,17,18,20,21,24,28}:Finset ℕ), n.factorization 257%(2*2^k)≠2^k) →
  padicValNat 2 n % 16=8 → 1336≤padicValNat 2 n →
  5∣n → 19∣n → 7∣n → 31∣n → 223∣n → 607∣n → 3967∣n → (¬4111∣n) →
  (∀ q : ℕ, q.Prime → q∣n → q≤1000000 → q∈([2,3,5,7,19,31,223,257,607,
    3967,4111,7933,8191,8221,16381,16447,19423,32887,37633,63463,63487,126943,131071,
    155383,253951,262111,263071,263167,507901,524221,524287,528391,602143]:List ℕ)) →
  (∀ q : ℕ, q.Prime → q≠2 → q≠257 → (q∣2^(padicValNat 2 n)+1 ∨ q∣1+257^(n.factorization 257)) → 1000000<q) →
  (∀ s q : ℕ, 1<q → q≤1000000 → (¬2∣q) → (¬257∣q) → q∣2^(8*s)+1 → ¬s∣(padicValNat 2 n)/8) →
  (∀ s : ℕ, s.Prime → s<167 → ¬s∣(padicValNat 2 n)/8) →
  126943 ∣ n → (∃ r : ℕ, r.Prime ∧ r∣n ∧ 1000000<r ∧ 126943∣r+1) → padicValNat 2 n ≤ A

/-- The first supplier is 7933, with a possible intermediate step at 63463. -/
def H3 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
  (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=257) →
  n.factorization 257 % 1024=0 →
  (∀ k∈({11,12,13,14,15,16,17,18,20,21,24,28}:Finset ℕ), n.factorization 257%(2*2^k)≠2^k) →
  padicValNat 2 n % 16=8 → 1336≤padicValNat 2 n →
  5∣n → 19∣n → 7∣n → 31∣n → 223∣n → 607∣n → 3967∣n → (¬4111∣n) →
  (∀ q : ℕ, q.Prime → q∣n → q≤1000000 → q∈([2,3,5,7,19,31,223,257,607,
    3967,4111,7933,8191,8221,16381,16447,19423,32887,37633,63463,63487,126943,131071,
    155383,253951,262111,263071,263167,507901,524221,524287,528391,602143]:List ℕ)) →
  (∀ q : ℕ, q.Prime → q≠2 → q≠257 → (q∣2^(padicValNat 2 n)+1 ∨ q∣1+257^(n.factorization 257)) → 1000000<q) →
  (∀ s q : ℕ, 1<q → q≤1000000 → (¬2∣q) → (¬257∣q) → q∣2^(8*s)+1 → ¬s∣(padicValNat 2 n)/8) →
  (∀ s : ℕ, s.Prime → s<167 → ¬s∣(padicValNat 2 n)/8) →
  7933 ∣ n → ((∃ r : ℕ, r.Prime ∧ r∣n ∧ 1000000<r ∧ 7933∣r+1) ∨ (63463 ∣ n ∧ (∃ r : ℕ, r.Prime ∧ r∣n ∧ 1000000<r ∧ 63463∣r+1))) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩ ⟨C,hC⟩
  refine ⟨max A (max B C),?_⟩
  intro n hn hu he hf hm hl h5 h19 h7 h31 h223 h607 h3967 h4111 _
  have e64 : 64 ∣ n.factorization 257 :=
    dvd_trans (by decide : 64 ∣ 1024) (Nat.dvd_of_mod_eq_zero he)
  have small := (Val257Bridge.support_and_sources hn hu h5 h19 h7 h31 h223 h607).1
  have roots := Val257Sources.source_bound hn hu e64 hm h5 h19 h7 h31 h223 h607
  have o := Val257Obstructions.rules hn hu h5 small
    (fun r pr h₂ hz d => roots r pr h₂ hz (Or.inl d))
  have c : Val257Packets.Conditions n :=
    ⟨hn,hu,he,hf,hm,Val257SmallOdd.exponent_lower o hm hl,h5,h19,h7,h31,h223,h607,h3967,h4111,small,roots,
     Val257OddTable.excluded hm (fun r pr h₂ hz d => roots r pr h₂ hz (Or.inl d)),
     fun s hs lt => Val257SmallOdd.excluded (s:=s) o hm hs lt⟩
  have supply {X : Prop} (use : Erdos1052.IsUnitaryPerfect n →
      (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=257) →
      n.factorization 257 % 1024=0 →
      (∀ k∈({11,12,13,14,15,16,17,18,20,21,24,28}:Finset ℕ), n.factorization 257%(2*2^k)≠2^k) →
      padicValNat 2 n % 16=8 → 1336≤padicValNat 2 n →
      5∣n → 19∣n → 7∣n → 31∣n → 223∣n → 607∣n → 3967∣n → (¬4111∣n) →
      (∀ q : ℕ, q.Prime → q∣n → q≤1000000 → q∈([2,3,5,7,19,31,223,257,607,
        3967,4111,7933,8191,8221,16381,16447,19423,32887,37633,63463,63487,126943,131071,
        155383,253951,262111,263071,263167,507901,524221,524287,528391,602143]:List ℕ)) →
      (∀ q : ℕ, q.Prime → q≠2 → q≠257 → (q∣2^(padicValNat 2 n)+1 ∨ q∣1+257^(n.factorization 257)) → 1000000<q) →
      (∀ s q : ℕ, 1<q → q≤1000000 → (¬2∣q) → (¬257∣q) → q∣2^(8*s)+1 → ¬s∣(padicValNat 2 n)/8) →
      (∀ s : ℕ, s.Prime → s<167 → ¬s∣(padicValNat 2 n)/8) → X) : X :=
    use c.perfect c.repeated c.exponent c.forbidden c.residue c.lower c.five c.nineteen c.seven c.thirtyone
      c.twoTwentyThree c.sixHundredSeven c.first c.missing c.ordinary c.roots
      (fun _ _ hp le h₂ hz d => Val257OddPart.exclude c.residue (fun r pr h₂ hz d => c.roots r pr h₂ hz (Or.inl d)) hp le h₂ hz d)
      c.smallExponents
  rcases Val257Packets.packet_routes c with a | ⟨p,b⟩ | ⟨p,d⟩
  · exact (supply (hA n) a).trans (le_max_left _ _)
  · exact (supply (hB n) p b).trans ((le_max_left B C).trans (le_max_right _ _))
  · exact (supply (hC n) p d).trans ((le_max_right B C).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
