import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1
import Mathlib

/-! Short simple-prime chains above the Fermat prime 65537 in a unitary perfect number. The starting source and balance identity come from the upstream Fermat-prime reductions. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1_H2_R1
open Finset
open scoped BigOperators Classical
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2 (prod_eq_two_mul_up)

/-- The chain of possible doubling successors remembers the root modulo 65537. -/
lemma chain_residue {r : ℕ} (pos : 0<r) (hit : 65537 ∣ r+1) (j : ℕ) :
    2^j*(r-1)+1 + 2^(j+1) ≡ 1 [MOD 65537] := by
  have eq : 2^j*(r-1)+1+2^(j+1) = 2^j*(r+1)+1 := by
    obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    simp only [Nat.succ_sub_one, Nat.succ_eq_add_one, pow_succ]
    ring
  rw [eq]
  have h := (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hit (2^j))).add_right 1
  simpa only [zero_add] using h

/-- Different roots and different levels below the first obstruction give distinct primes. -/
lemma chain_decode {r s i j : ℕ} (rp : 0<r) (sp : 0<s)
    (rh : 65537 ∣ r+1) (sh : 65537 ∣ s+1) (hi : i<31) (hj : j<31)
    (eq : 2^i*(r-1)+1=2^j*(s-1)+1) : i=j ∧ r=s := by
  have h := (chain_residue rp rh i).trans (chain_residue sp sh j).symm
  rw [eq] at h
  have residue := Nat.ModEq.add_left_cancel' _ h
  have distinct : ∀ a b : Fin 31, 2^(a.val+1)%65537 = 2^(b.val+1)%65537 → a=b := by decide
  have dij := distinct ⟨i,hi⟩ ⟨j,hj⟩ residue
  have same : i=j := congrArg Fin.val dij
  subst j
  have m := Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^i) (Nat.add_right_cancel eq)
  exact ⟨rfl,by omega⟩

/-- The thirty-first successor is divisible by the starting Fermat prime. -/
lemma chain_barrier {r : ℕ} (large : 262147 ≤ r) (hit : 65537 ∣ r+1) :
    ¬ (2^31*(r-1)+1).Prime := by
  obtain ⟨m,hm⟩ := hit
  have dvd : 65537 ∣ 2^31*(r-1)+1 := by
    refine ⟨2^31*m-65535,?_⟩
    norm_num at *
    omega
  intro prime
  have h := (Nat.dvd_prime prime).mp dvd
  norm_num at h
  omega

/-- Stop at the first missing simple prime, with the entire preceding interval certified. -/
lemma first_exit {r : ℕ} (large : 262147 ≤ r) (hit : 65537 ∣ r+1)
    (P : ℕ → Prop) (root : P r) (prime : ∀ t, P t → t.Prime) :
    ∃ j : ℕ, j<31 ∧ (∀ i ≤ j, P (2^i*(r-1)+1)) ∧ ¬P (2^(j+1)*(r-1)+1) := by
  classical
  have miss : ∃ k : ℕ, ¬P (2^k*(r-1)+1) :=
    ⟨31,fun hk => chain_barrier large hit (prime _ hk)⟩
  let k := Nat.find miss
  have fail : ¬P (2^k*(r-1)+1) := Nat.find_spec miss
  have limit : k ≤ 31 := Nat.find_min' miss (fun hk => chain_barrier large hit (prime _ hk))
  have nz : k ≠ 0 := by
    intro zero
    have h := Nat.sub_add_cancel (by omega : 1≤r)
    apply fail
    simpa only [zero,pow_zero,one_mul,h] using root
  refine ⟨k-1,by omega,?_,?_⟩
  · intro i hi
    exact of_not_not (Nat.find_min miss (show i<k by omega))
  · simpa only [Nat.sub_add_cancel (by omega : 1≤k)] using fail

/-- Distinct roots ending in the same row consume pairwise coprime factors, even
when they exit at different levels. Each factor has a level-dependent minimum. -/
lemma shared_row_product (R : Finset ℕ) (height : ℕ → ℕ) {row : ℕ} (mp : 0 < row)
    (data : ∀ r∈R, 262147≤r ∧ 65537∣r+1 ∧ height r<31 ∧
      (2^(height r)*(r-1)+1).Prime ∧ 2^(height r)*(r-1)+1 ∣ row) :
    (∏ r ∈ R, (2^(height r)*(r-1)+1)) ∣ row ∧ (∏ r ∈ R, (2^(height r)*262146+1)) ≤ row := by
  let f := fun r : ℕ => 2^(height r)*(r-1)+1
  have parts : (∏ r∈R,f r) ∣ row := by
    apply Finset.prod_dvd_of_isRelPrime _ (fun r hr => (data r hr).2.2.2.2)
    intro a ha b hb ne
    obtain ⟨al,ah,ai,ap,_⟩ := data a ha
    obtain ⟨bl,bh,bi,bp,_⟩ := data b hb
    apply Nat.coprime_iff_isRelPrime.mp
    apply ap.coprime_iff_not_dvd.mpr
    intro d
    have same := ((Nat.dvd_prime bp).mp d).resolve_left ap.ne_one
    exact ne (chain_decode (by omega : 0<a) (by omega : 0<b) ah bh ai bi same).2
  refine ⟨parts,le_trans ?_ (Nat.le_of_dvd mp parts)⟩
  apply prod_le_prod' (fun r hr => ?_)
  have h := (data r hr).1
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega : 262146≤r-1)) 1

/-- A simple odd target has a unique supplying row, and its valuation in that row is one. -/
lemma unique_supplier {n t : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (tp : t.Prime) (t2 : t≠2) (one : n.factorization t=1) :
    ∃ z ∈ n.primeFactors, t ∣ 1+z^n.factorization z ∧ ¬t^2 ∣ 1+z^n.factorization z ∧
      ∀ u ∈ n.primeFactors, t ∣ 1+u^n.factorization u → u=z := by
  classical
  let w := fun u : ℕ => 1+u^n.factorization u
  have nz (u : ℕ) : w u ≠ 0 := by dsimp [w]; positivity
  have eq := congrArg (fun m : ℕ => m.factorization t) (prod_eq_two_mul_up hn)
  change (∏u∈n.primeFactors,w u).factorization t=(2*n).factorization t at eq
  rw [Nat.factorization_prod_apply (fun u _ => nz u),Nat.factorization_mul (by decide) hn.2.ne',
    Finsupp.add_apply,Nat.prime_two.factorization,Finsupp.single_apply,if_neg t2.symm,zero_add,one] at eq
  have someRow : ∃ z ∈ n.primeFactors, t ∣ w z := by
    by_contra! none
    have zero := sum_eq_zero (s:=n.primeFactors) (fun u hu => Nat.factorization_eq_zero_of_not_dvd (none u hu))
    rw [zero] at eq
    contradiction
  obtain ⟨z,zf,hit⟩ := someRow
  have others := sum_erase_add n.primeFactors (fun u => (w u).factorization t) zf
  have val := (tp.dvd_iff_one_le_factorization (nz z)).mp hit
  refine ⟨z,zf,hit,fun sq => ?_,?_⟩
  · have high := (tp.pow_dvd_iff_le_factorization (nz z)).mp sq
    omega
  · intro u uf du
    by_contra ne
    have er := mem_erase.mpr ⟨ne,uf⟩
    have low := single_le_sum (fun v (_ : v ∈ n.primeFactors.erase z) => Nat.zero_le ((w v).factorization t)) er
    have pos := (tp.dvd_iff_one_le_factorization (nz u)).mp du
    omega

/-- Any prime dividing one plus a prime power detects the full dyadic part of its exponent. -/
lemma donor_order {z e t : ℕ} (tp : t.Prime) (t2 : t≠2) (ep : 0<e) (hit : t ∣ 1+z^e) :
    2^(e.factorization 2+1) ∣ t-1 := by
  let : Fact t.Prime := ⟨tp⟩
  have two : (2:ZMod t)≠0 := by
    intro hz
    exact t2 ((Nat.prime_dvd_prime_iff_eq tp Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 t).mp (by simpa using hz)))
  have mod := (ZMod.natCast_eq_zero_iff _ t).mpr hit
  push_cast at mod
  have zn : (z : ZMod t) ≠ 0 := by
    intro zero
    simp [zero,zero_pow ep.ne'] at mod
  let b := e.factorization 2
  let h := e / 2^b
  have decomposition : 2^b*h=e := Nat.mul_div_cancel' (Nat.ordProj_dvd e 2)
  let g := (z:ZMod t)^h
  have minus : g^(2^b) = -1 := by
    dsimp [g]
    rw [←pow_mul,Nat.mul_comm h,decomposition]
    linear_combination mod
  have high : orderOf g ∣ 2^(b+1) := orderOf_dvd_of_pow_eq_one (by rw [pow_succ,pow_mul,minus]; norm_num)
  obtain ⟨i,le,ord⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp high
  have full : i=b+1 := by
    by_contra ne
    have dv : orderOf g ∣ 2^b := ord ▸ pow_dvd_pow 2 (show i≤b by omega)
    have eq := orderOf_dvd_iff_pow_eq_one.mp dv
    exact two (by linear_combination minus-eq)
  have hdiv := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one (pow_ne_zero h zn))
  change orderOf g ∣ t-1 at hdiv
  rwa [ord,full] at hdiv

/-- The congruence at the endpoint recovers divisibility of the initial shift. -/
lemma recover_root {s j : ℕ} (hit : 2^j*s+1+2^(j+1) ≡ 1 [MOD 65537]) :
    65537 ∣ (s+1)+1 := by
  have eq : 2^j*s+1+2^(j+1) = 2^j*((s+1)+1)+1 := by rw [pow_succ]; ring
  rw [eq] at hit
  have dv : 65537 ∣ 2^j*((s+1)+1) := Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel' 1 hit)
  exact ((by decide : Nat.Coprime 65537 2).pow_right j).dvd_of_dvd_mul_left dv

/-- At a first exit, the unique row is binary, repeated, or a simple donor with a
multiplier at least eight and congruent to two modulo six. -/
lemma classify_exit {n t : ℕ} (S : Finset ℕ) (hn : Erdos1052.IsUnitaryPerfect n)
    (members : ∀ p, p ∈ S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (residue : ∀ p ∈ n.primeFactors, p≠2 → p≠3 → p≠5 → p∉S → p%3=1)
    (phase : padicValNat 2 n % 32=16)
    (large : 262147 ≤ t) (tf : t∈n.primeFactors) (ts : t∉S) (te : n.factorization t=1)
    (stop : ¬ (2*t-1∈n.primeFactors ∧ 2*t-1∉S ∧ n.factorization (2*t-1)=1)) :
    (t∣1+2^padicValNat 2 n ∧ ¬t^2∣1+2^padicValNat 2 n ∧ 32∣t-1) ∨
    (∃ z ∈ S, t∣1+z^n.factorization z ∧ ¬t^2∣1+z^n.factorization z ∧
      2^((n.factorization z).factorization 2+1)∣t-1) ∨
    (∃ z ∈ n.primeFactors, z∉S ∧ n.factorization z=1 ∧ ∃ k : ℕ,
      z+1=k*t ∧ k%6=2 ∧ 8≤k ∧ ¬t∣k) := by
  have tp := Nat.prime_of_mem_primeFactors tf
  have t2 : t≠2 := by omega
  obtain ⟨z,zf,hit,single,_⟩ := unique_supplier hn tp t2 te
  have zp := Nat.prime_of_mem_primeFactors zf
  have ep := zp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors zf)
  have ord := donor_order tp t2 ep hit
  by_cases bin : z=2
  · subst z
    rw [Nat.factorization_def n Nat.prime_two] at hit single ord ep
    have dv : 2^4 ∣ padicValNat 2 n := by omega
    have low := (Nat.prime_two.pow_dvd_iff_le_factorization ep.ne').mp dv
    exact Or.inl ⟨hit,single,(pow_dvd_pow 2 (show 5 ≤ (padicValNat 2 n).factorization 2+1 by omega)).trans ord⟩
  by_cases zs : z∈S
  · exact Or.inr (Or.inl ⟨z,zs,hit,single,ord⟩)
  have ze : n.factorization z=1 := by
    by_contra h
    exact zs ((members z).mpr ⟨zp,bin,(zp.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩)
  rw [ze,pow_one,Nat.add_comm 1 z] at hit single
  obtain ⟨k,eq⟩ := hit
  rw [Nat.mul_comm t k] at eq
  have pos : 0<k := by by_contra! kz; simp [Nat.eq_zero_of_le_zero kz] at eq
  have zbig : t ≤ z+1 := Nat.le_of_dvd (Nat.succ_pos _) ⟨k,by simpa [Nat.mul_comm] using eq⟩
  have z3 := residue z zf bin (by omega) (by omega) zs
  have t3 := residue t tf t2 (by omega) (by omega) ts
  have r3 := congrArg (fun v : ℕ => v%3) eq
  change (z+1)%3=(k*t)%3 at r3
  rw [Nat.add_mod,Nat.mul_mod,z3,t3] at r3
  have r2 := congrArg (fun v : ℕ => v%2) eq
  change (z+1)%2=(k*t)%2 at r2
  rw [Nat.add_mod,Nat.mul_mod,(Nat.odd_iff.mp (zp.odd_of_ne_two bin)),
    (Nat.odd_iff.mp (tp.odd_of_ne_two t2))] at r2
  simp only [Nat.mul_one,Nat.mod_mod] at r3 r2
  have mod6 : k%6=2 := by omega
  have jump : k≠2 := by
    intro h
    rw [h] at eq
    have ez : 2*t-1=z := by omega
    exact stop (ez ▸ ⟨zf,zs,ze⟩)
  refine Or.inr (Or.inr ⟨z,zf,zs,ze,k,eq,mod6,by omega,?_⟩)
  intro kt
  apply single
  rw [eq,pow_two]
  exact Nat.mul_dvd_mul_right kt t

/-- Every starting supplier gives an endpoint at one of the thirty-one levels. -/
lemma exit_endpoint {n r : ℕ} (S : Finset ℕ) (hn : Erdos1052.IsUnitaryPerfect n)
    (members : ∀ p, p ∈ S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (mod3 : ∀ p ∈ n.primeFactors, p≠2 → p≠3 → p≠5 → p∉S → p%3=1)
    (phase : padicValNat 2 n % 32=16) (rf : r∈n.primeFactors) (rs : r∉S)
    (re : n.factorization r=1) (large : 262147≤r) (hit : 65537∣r+1) :
    ∃ (i : Fin 31) (t : ℕ),
    let s := (t - 1) / 2 ^ (i : ℕ)
    262147 ≤ s + 1 ∧ t = 2^(i:ℕ)*s+1 ∧ (t+2^(i.val+1) ≡ 1 [MOD 65537]) ∧
    (∀ k ≤ (i:ℕ), let u := 2^k*s+1
      u∈n.primeFactors ∧ u∉S ∧ n.factorization u=1) ∧
    ¬ (2*t-1∈n.primeFactors ∧ 2*t-1∉S ∧ n.factorization (2*t-1)=1) ∧
    ((t∣1+2^padicValNat 2 n ∧ ¬t^2∣1+2^padicValNat 2 n ∧ 32∣t-1) ∨
    (∃ z ∈ S, t∣1+z^n.factorization z ∧ ¬t^2∣1+z^n.factorization z ∧
      2^((n.factorization z).factorization 2+1)∣t-1) ∨
    (∃ z ∈ n.primeFactors, z∉S ∧ n.factorization z=1 ∧ ∃ k : ℕ,
      z+1=k*t ∧ k%6=2 ∧ 8≤k ∧ ¬t∣k)) := by
  let P := fun v : ℕ => v ∈ n.primeFactors ∧ v ∉ S ∧ n.factorization v=1
  obtain ⟨j,bound,path,absent⟩ := first_exit large hit P ⟨rf,rs,re⟩
    (fun _ h => Nat.prime_of_mem_primeFactors h.1)
  let i : Fin 31 := ⟨j,bound⟩
  let t := 2^j*(r-1)+1
  have prodpos : 1≤(2:ℕ)^j := Nat.succ_le_of_lt (pow_pos (by decide) _)
  have prodlo := Nat.mul_le_mul_right (r-1) prodpos
  have high : 262147≤t := by
    dsimp [t]
    simp only [one_mul] at prodlo
    omega
  have endpoint := path j le_rfl
  have next : 2^(j+1)*(r-1)+1=2*t-1 := by
    dsimp [t]
    rw [pow_succ]
    have eq : 2^j*2*(r-1)=2*(2^j*(r-1)) := by ring
    rw [eq]
    simp [Nat.mul_add]
  rw [next] at absent
  have exit := classify_exit S hn members mod3 phase high endpoint.1 endpoint.2.1 endpoint.2.2 absent
  have retrieve : (t-1)/2^(i:ℕ)=r-1 := by
    dsimp [t,i]
    simp
  have base : 262147≤r-1+1 := by omega
  have res := chain_residue (Nat.lt_of_lt_of_le (by decide : 0<262147) large) hit j
  refine ⟨i,t,?_⟩
  dsimp only
  rw [retrieve]
  exact ⟨base,rfl,res,path,absent,exit⟩

/-- At a fixed level, bound binary exponents when the binary row supplies the last prime. -/
def H1 : Prop :=
  ∀ j : Fin 31, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    16 ≤ padicValNat 2 n → padicValNat 2 n % 32 = 16 → 65537 ∈ S → 65537 ^ 2 ∣ n →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → ¬ 13 ∣ n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ∉ S → p % 3 = 1) →
    (∃ q ∈ n.primeFactors, q ∉ S ∧ n.factorization q = 1 ∧ 55 ≤ q ∧ q % 42 = 13 ∧ 7 ∣ 1 + q ∧
      ∀ r ∈ n.primeFactors.erase q, ¬ 7 ∣ 1 + r ^ n.factorization r) →
    (∃ p ∈ n.primeFactors, p ∉ S ∧ n.factorization p = 1 ∧ 37 ≤ p ∧ p % 114 = 37 ∧ 19 ∣ 1 + p ∧
      ∀ r ∈ n.primeFactors.erase p, ¬ 19 ∣ 1 + r ^ n.factorization r) →
    ¬ 65537 ^ 2 ∣ 2 ^ padicValNat 2 n + 1 →
    ∀ t : ℕ, let s := (t-1)/2^(j:ℕ)
    262147 ≤ s+1 → t=2^(j:ℕ)*s+1 → t+2^(j.val+1) ≡ 1 [MOD 65537] →
    (∀ i ≤ (j:ℕ), let u := 2^i*s+1
      u ∈ n.primeFactors ∧ u ∉ S ∧ n.factorization u=1) →
    ¬ (2*t-1 ∈ n.primeFactors ∧ 2*t-1 ∉ S ∧ n.factorization (2*t-1)=1) →
    (t ∣ 1+2^padicValNat 2 n ∧ ¬t^2 ∣ 1+2^padicValNat 2 n ∧ 32 ∣ t-1) → padicValNat 2 n ≤ A

/-- At a fixed level, bound binary exponents when a repeated row supplies the last prime. -/
def H2 : Prop :=
  ∀ j : Fin 31, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    16 ≤ padicValNat 2 n → padicValNat 2 n % 32 = 16 → 65537 ∈ S → 65537 ^ 2 ∣ n →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → ¬ 13 ∣ n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ∉ S → p % 3 = 1) →
    (∃ q ∈ n.primeFactors, q ∉ S ∧ n.factorization q = 1 ∧ 55 ≤ q ∧ q % 42 = 13 ∧ 7 ∣ 1 + q ∧
      ∀ r ∈ n.primeFactors.erase q, ¬ 7 ∣ 1 + r ^ n.factorization r) →
    (∃ p ∈ n.primeFactors, p ∉ S ∧ n.factorization p = 1 ∧ 37 ≤ p ∧ p % 114 = 37 ∧ 19 ∣ 1 + p ∧
      ∀ r ∈ n.primeFactors.erase p, ¬ 19 ∣ 1 + r ^ n.factorization r) →
    ¬ 65537 ^ 2 ∣ 2 ^ padicValNat 2 n + 1 →
    ∀ t : ℕ, let s := (t-1)/2^(j:ℕ)
    262147 ≤ s+1 → t=2^(j:ℕ)*s+1 → t+2^(j.val+1) ≡ 1 [MOD 65537] →
    (∀ i ≤ (j:ℕ), let u := 2^i*s+1
      u ∈ n.primeFactors ∧ u ∉ S ∧ n.factorization u=1) →
    ¬ (2*t-1 ∈ n.primeFactors ∧ 2*t-1 ∉ S ∧ n.factorization (2*t-1)=1) →
    (∃ z ∈ S, t ∣ 1+z^n.factorization z ∧ ¬t^2 ∣ 1+z^n.factorization z ∧
      2^((n.factorization z).factorization 2+1) ∣ t-1) → padicValNat 2 n ≤ A

/-- At a fixed level, bound binary exponents when a simple donor forces a larger multiplier. -/
def H3 : Prop :=
  ∀ j : Fin 31, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    16 ≤ padicValNat 2 n → padicValNat 2 n % 32 = 16 → 65537 ∈ S → 65537 ^ 2 ∣ n →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → ¬ 13 ∣ n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ∉ S → p % 3 = 1) →
    (∃ q ∈ n.primeFactors, q ∉ S ∧ n.factorization q = 1 ∧ 55 ≤ q ∧ q % 42 = 13 ∧ 7 ∣ 1 + q ∧
      ∀ r ∈ n.primeFactors.erase q, ¬ 7 ∣ 1 + r ^ n.factorization r) →
    (∃ p ∈ n.primeFactors, p ∉ S ∧ n.factorization p = 1 ∧ 37 ≤ p ∧ p % 114 = 37 ∧ 19 ∣ 1 + p ∧
      ∀ r ∈ n.primeFactors.erase p, ¬ 19 ∣ 1 + r ^ n.factorization r) →
    ¬ 65537 ^ 2 ∣ 2 ^ padicValNat 2 n + 1 →
    ∀ t : ℕ, let s := (t-1)/2^(j:ℕ)
    262147 ≤ s+1 → t=2^(j:ℕ)*s+1 → t+2^(j.val+1) ≡ 1 [MOD 65537] →
    (∀ i ≤ (j:ℕ), let u := 2^i*s+1
      u ∈ n.primeFactors ∧ u ∉ S ∧ n.factorization u=1) →
    ¬ (2*t-1 ∈ n.primeFactors ∧ 2*t-1 ∉ S ∧ n.factorization (2*t-1)=1) →
    (∃ z ∈ n.primeFactors, z ∉ S ∧ n.factorization z=1 ∧ ∃ k : ℕ,
      z+1=k*t ∧ k%6=2 ∧ 8≤k ∧ ¬t∣k) → padicValNat 2 n ≤ A

/-- The original bound implies each fixed-level estimate. The endpoint congruence
recovers the Fermat divisor of the initial shift. -/
theorem converse (parent : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1.H2) : H1 ∧ H2 ∧ H3 := by
  obtain ⟨A,bound⟩ := parent
  refine ⟨?_,?_,?_⟩ <;> intro j <;> refine ⟨A,?_⟩ <;>
    intro n hn odd S members sizes product low phase fermat sq three five seven nineteen no13 mod3
      sevenRow nineteenRow seed t s large form residue path _ _
  all_goals
    have initial := path 0 (Nat.zero_le j.val)
    simp only [pow_zero,one_mul] at initial
    obtain ⟨rf,rs,re⟩ := initial
    rw [form] at residue
    exact bound n hn odd S members sizes product low phase fermat sq three five seven nineteen no13 mod3
      sevenRow nineteenRow seed ⟨s+1,rf,rs,re,large,recover_root residue⟩

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1.H2 := by
  classical
  intro one two three
  choose A ha using one
  choose B hb using two
  choose C hc using three
  refine ⟨∑ i : Fin 31, (A i+B i+C i),?_⟩
  intro n hn odd S members sizes product low phase fermat sq d3 d5 d7 d19 no13 mod3 sevenRow nineteenRow seed witness
  obtain ⟨r,rf,rs,re,large,hit⟩ := witness
  obtain ⟨i,t,base,form,res,path,absent,exit⟩ :=
    exit_endpoint S hn members mod3 phase rf rs re large hit
  have cap := single_le_sum (s:=univ) (fun k (_ : k ∈ (univ : Finset (Fin 31))) => Nat.zero_le (A k+B k+C k)) (mem_univ i)
  have hA := ha i n hn odd S members sizes product low phase fermat sq d3 d5 d7 d19 no13 mod3 sevenRow nineteenRow seed t
  have hB := hb i n hn odd S members sizes product low phase fermat sq d3 d5 d7 d19 no13 mod3 sevenRow nineteenRow seed t
  have hC := hc i n hn odd S members sizes product low phase fermat sq d3 d5 d7 d19 no13 mod3 sevenRow nineteenRow seed t
  rcases exit with binary | repeated | jump
  · have h := hA base form res path absent binary
    exact ((h.trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)).trans cap
  · have h := hB base form res path absent repeated
    exact ((h.trans (Nat.le_add_left _ _)).trans (Nat.le_add_right _ _)).trans cap
  · have h := hC base form res path absent jump
    exact (h.trans (Nat.le_add_left _ _)).trans cap

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1_H2_R1
