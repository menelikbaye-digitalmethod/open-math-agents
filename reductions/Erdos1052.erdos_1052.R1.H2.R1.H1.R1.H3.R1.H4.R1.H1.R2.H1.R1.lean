import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R2

/-! Removing five from the possible endpoints of simple-prime paths. -/
namespace NoFiveSource
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open Finset

theorem impossible {m K K' z : ℕ} {P : Finset ℕ} (hm : 5 ≤ m)
    (hz : z.Prime) (zlarge : 41 ≤ z) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (no3 : 3 ∉ P) (no5 : ∀ p ∈ P, ¬5 ∣ p+1)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ ({5,z}:Finset ℕ)) (hK0 : 0<K)
    (ratio : (K':ℚ)/K ≤ (6/5)*(42/41))
    (E : (2^m+1)*K'*∏ p ∈ P,(p+1) = 2^(m+1)*K*∏ p ∈ P,p) : False := by
  classical
  let W := fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)
  let β := fun p : ℕ => if p=3 then (1:ℚ) else W p
  have wb {q : ℕ} (hq : q ∈ P) : β q = W q := by
    have ne : q≠3 := fun eq => no3 (eq ▸ hq)
    simp [β,ne]
  have w1 {q : ℕ} (hq : q ∈ P) : 1 ≤ W q := by
    have e := one_add_le_B (hP q hq).1.two_le
    have pos : (0:ℚ) ≤ 1/(q:ℚ) := by positivity
    dsimp [W]
    linarith
  have weights (p : ℕ) (hp : p∈P) : 1+1/(p:ℚ) ≤ β p ∧ β p ≤ ((p:ℚ)+1)/((p:ℚ)-1) := by
    rw [wb hp]
    exact ⟨one_add_le_B (hP p hp).1.two_le,le_rfl⟩
  obtain ⟨L,sub,leaves,bound⟩ := master_gen hP hK hK0 E β weights
    (fun _ _ c hc _ _ bad => False.elim (bad (wb hc)))
  let A := L.filter (fun q => ¬ z ∣ q+1)
  let B := L.filter (fun q => z ∣ q+1)
  have noFive {q : ℕ} (hq : q∈L) (c : ℕ) (pc : c.Prime) (ne : c≠2) (dv : c∣q+1) : c=z := by
    have v := leaves q hq c pc ne dv
    simp only [Finset.mem_insert,Finset.mem_singleton] at v
    rcases v with e | e
    · exact False.elim (no5 q (sub hq) (e ▸ dv))
    · exact e
  have pure (q : ℕ) (hq : q∈A) : ∃ k, q+1=2^k := by
    obtain ⟨inL,notZ⟩ := mem_filter.mp hq
    apply two_pow_of_no_odd_prime
    intro c pc nc dc
    exact notZ (noFive inL c pc nc dc ▸ dc)
  have am := mersenne_bound β A (fun q hq => (hP _ (sub (mem_filter.mp hq).1)).1) pure
    (fun q hq => by
      have a := sub (mem_filter.mp hq).1
      rw [wb a]
      exact ⟨lt_of_lt_of_le (by norm_num) (w1 a),le_rfl⟩)
    (by norm_num [β,W])
  have shape (q : ℕ) (hq : q ∈ B) : ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q+1=2^k*z^j := by
    obtain ⟨inL,zq⟩ := mem_filter.mp hq
    obtain ⟨k,j,eq⟩ := two_pow_mul_pow_of_odd_primes_eq (by omega : q+1≠0) (noFive inL)
    have oddz := hz.odd_of_ne_two (by omega)
    have oddq := (hP q (sub inL)).1.odd_of_ne_two (hP q (sub inL)).2
    have kpos : 1≤k := by
      by_contra! zero
      have kk : k=0 := by omega
      rw [kk,pow_zero,one_mul] at eq
      have even := oddq.add_one
      rw [eq] at even
      obtain ⟨u,hu⟩ := oddz.pow (n:=j)
      obtain ⟨v,hv⟩ := even
      omega
    have jpos : 1≤j := by
      by_contra! zero
      have jj : j=0 := by omega
      rw [eq,jj,pow_zero,mul_one] at zq
      have a := hz.dvd_of_dvd_pow zq
      have b := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp a
      omega
    exact ⟨k,j,kpos,jpos,eq⟩
  have bm := zleaf_bound (by omega : 4≤z) 1 (by decide) B shape
  simp only [pow_one] at bm
  have zrat : (41:ℚ)≤z := by exact_mod_cast zlarge
  have zb : (z:ℚ)/((z:ℚ)-3) ≤ 41/38 := by
    apply (div_le_iff₀ (by linarith : 0<(z:ℚ)-3)).mpr
    linarith
  have bβ : (∏ q ∈ B, β q) ≤ 41/38 := by
    have eq : (∏ q ∈ B, β q) = ∏ q ∈ B, W q := Finset.prod_congr rfl
      (fun q hq => wb (sub (mem_filter.mp hq).1))
    rw [eq]
    exact bm.trans zb
  have pa : (0:ℚ) ≤ ∏ q ∈ A, β q := Finset.prod_nonneg
    (fun q hq => by rw [wb (sub (mem_filter.mp hq).1)]; exact (zero_le_one.trans (w1 (sub (mem_filter.mp hq).1))))
  have split : (∏ q ∈ L, β q) = (∏ q ∈ B,β q) * (∏ q ∈ A,β q) :=
    (Finset.prod_filter_mul_prod_filter_not L (fun q => z∣q+1) β).symm
  have am' : (∏ q ∈ A,β q) ≤ 1*(4/3)*(16/15)*(64/63)*(2048/2047) := by
    norm_num [β,W] at am ⊢
    exact am
  have total := mul_le_mul bβ am' pa (by norm_num)
  have po : (32:ℚ) ≤ 2^m := by
    exact_mod_cast (show 32≤2^m from Nat.pow_le_pow_right (by decide : 0 < 2) hm)
  have bin : (1:ℚ)+1/2^m ≤ 33/32 := by
    have := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<32) po
    linarith
  rw [split] at bound
  have rat0 : (0:ℚ) ≤ K'/K := by positivity
  have left := mul_le_mul bin ratio rat0 (by norm_num)
  have bn : 0 ≤ (∏ q ∈ B,β q) * (∏ q ∈ A,β q) := by
    apply mul_nonneg _ pa
    apply Finset.prod_nonneg
    intro q hq
    rw [wb (sub (mem_filter.mp hq).1)]
    exact zero_le_one.trans (w1 (sub (mem_filter.mp hq).1))
  have final := mul_le_mul left total bn (by norm_num)
  exact (by norm_num : ¬ (2:ℚ) ≤ (33/32*((6/5)*(42/41))) *
    (41/38*(1*(4/3)*(16/15)*(64/63)*(2048/2047)))) (le_trans bound final)
end NoFiveSource

/-! Application to unitary perfect numbers with five and 41 as the only possible
repeated odd primes. -/
namespace NoFiveSource
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

theorem simple_supplier {n : ℕ} (up : Erdos1052.IsUnitaryPerfect n)
    (hm : 5 ≤ n.factorization 2) (h5 : 5 ∈ n.primeFactors) (h41 : 41 ∈ n.primeFactors)
    (n3 : ¬3∣n) (simple : ∀ p ∈ n.primeFactors, p≠2 → p≠5 → p≠41 → n.factorization p=1) :
    ∃ p ∈ n.primeFactors, n.factorization p=1 ∧ p≠2 ∧ p≠5 ∧ p≠41 ∧ 5 ∣ p+1 := by
  classical
  by_contra no
  let N : Finset ℕ := {5,41}
  let P := (n.primeFactors.erase 2).filter (fun r => r∉N)
  have base {p : ℕ} (h : p∈P) : p∈n.primeFactors ∧ p≠2 ∧ p≠5 ∧ p≠41 := by
    have a := Finset.mem_filter.mp h
    have b := Finset.mem_erase.mp a.1
    exact ⟨b.2,b.1,fun e => a.2 (e ▸ by decide),fun e => a.2 (e ▸ by decide)⟩
  have s : ∀ r ∈ n.primeFactors, r≠2 → r∉N → n.factorization r=1 := by
    intro r rr n2 ng
    exact simple r rr n2 (fun e => ng (e ▸ by decide)) (fun e => ng (e ▸ by decide))
  have eqN : (n.primeFactors.erase 2).filter (fun r => r∈N) = N := by
    ext p
    constructor
    · exact fun hp => (mem_filter.mp hp).2
    · intro hp
      apply mem_filter.mpr
      refine ⟨mem_erase.mpr ⟨?_,?_⟩,hp⟩
      · simp only [N,mem_insert,mem_singleton] at hp
        omega
      · simp only [N,mem_insert,mem_singleton] at hp
        rcases hp with rfl | rfl <;> assumption
  have E := kernel_balance up (two_dvd_of_isUnitaryPerfect up) s
  rw [eqN] at E
  let e := n.factorization 5
  let f := n.factorization 41
  let K := 5^e*41^f
  let K' := (1+5^e)*(1+41^f)
  have eq : (2^n.factorization 2+1)*K'*∏ p ∈ P,(p+1) =
      2^(n.factorization 2+1)*K*∏ p ∈ P,p := by
    simpa only [N,Finset.prod_insert (by decide : (5:ℕ)∉({41}:Finset ℕ)),
      Finset.prod_singleton] using E
  have pos5 : 0<e := (show Nat.Prime 5 by decide).factorization_pos_of_dvd up.2.ne' (Nat.dvd_of_mem_primeFactors h5)
  have pos41 : 0<f := (show Nat.Prime 41 by decide).factorization_pos_of_dvd up.2.ne' (Nat.dvd_of_mem_primeFactors h41)
  have qe : (5:ℚ)≤5^e := by
    exact_mod_cast (show 5≤5^e from Nat.pow_le_pow_right (by decide : 0<5) pos5)
  have qf : (41:ℚ)≤41^f := by
    exact_mod_cast (show 41≤41^f from Nat.pow_le_pow_right (by decide : 0<41) pos41)
  have re : 1+1/(5:ℚ)^e ≤ 6/5 := by
    have := one_div_le_one_div_of_le (by norm_num : 0<(5:ℚ)) qe
    linarith
  have rf : 1+1/(41:ℚ)^f ≤ 42/41 := by
    have := one_div_le_one_div_of_le (by norm_num : 0<(41:ℚ)) qf
    linarith
  have ratio : (K':ℚ)/K ≤ (6/5)*(42/41) := by
    have id : (K':ℚ)/K = (1+1/(5:ℚ)^e)*(1+1/(41:ℚ)^f) := by
      dsimp [K,K']
      push_cast
      field_simp
      ring
    rw [id]
    exact mul_le_mul re rf (by positivity) (by norm_num)
  apply impossible (z:=41) hm (by decide) (by decide) _ _ _ _ (by dsimp [K]; positivity) ratio eq
  · intro p hp
    exact ⟨Nat.prime_of_mem_primeFactors (base hp).1,(base hp).2.1⟩
  · exact fun hp => n3 (Nat.dvd_of_mem_primeFactors (base hp).1)
  · intro p hp hd
    obtain ⟨mem,n2,n5,n41⟩ := base hp
    exact no ⟨p,mem,simple p mem n2 n5 n41,n2,n5,n41,hd⟩
  · intro c pr dv
    rcases pr.dvd_mul.mp dv with a | a
    · have eq := (Nat.prime_dvd_prime_iff_eq pr (by decide : Nat.Prime 5)).mp (pr.dvd_of_dvd_pow a)
      simp [eq]
    · have eq := (Nat.prime_dvd_prime_iff_eq pr (by decide : Nat.Prime 41)).mp (pr.dvd_of_dvd_pow a)
      simp [eq]
end NoFiveSource

namespace NoFiveSource
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (prod_eq_two_mul two_dvd_of_isUnitaryPerfect one_add_pow_dvd_of_odd_mul)

private theorem order25 {a : ℕ} (h : 25 ∣ 1+2^a) : a%20=10 := by
  have decomp : 2^a = 2^(a%20)*(2^20)^(a/20) := by
    rw [← pow_mul,← pow_add,Nat.mod_add_div]
  have pr : 2^a ≡ 2^(a%20) [MOD 25] := calc
    2^a = 2^(a%20)*(2^20)^(a/20) := decomp
    _ ≡ 2^(a%20)*1^(a/20) [MOD 25] := (Nat.ModEq.refl _).mul
      ((by decide : 2^20 ≡ 1 [MOD 25]).pow _)
    _ = _ := by simp
  have d : 25 ∣ 1+2^(a%20) := ((pr.add_left 1).dvd_iff (dvd_refl 25)).mp h
  have lt := Nat.mod_lt a (by decide : 0<20)
  generalize a%20 = r at d lt ⊢
  interval_cases r <;> norm_num at *

theorem binary_if_no_source {n : ℕ} (up : Erdos1052.IsUnitaryPerfect n)
    (sq : 5^2 ∣ n)
    (empty : ∀ q ∈ n.primeFactors, q≠2 → ¬ 5 ∣ 1+q^n.factorization q) :
    n.factorization 2 % 20 = 10 ∧ 41 ∈ n.primeFactors := by
  classical
  let F := fun p : ℕ => 1+p^n.factorization p
  have E := prod_eq_two_mul up
  have two := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two_dvd_of_isUnitaryPerfect up,up.2.ne'⟩
  let R := ∏ p ∈ n.primeFactors.erase 2, F p
  have rest : Nat.Coprime 5 R := Nat.Coprime.prod_right (fun p hp =>
    (by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr
      (empty p (mem_erase.mp hp).2 (mem_erase.mp hp).1))
  have id : F 2*R=2*n := (Finset.mul_prod_erase n.primeFactors F two).trans E
  have d : 5^2 ∣ F 2*R := id ▸ sq.trans (dvd_mul_left n 2)
  have m := order25 ((rest.pow_left 2).dvd_of_dvd_mul_right d)
  have root : 41 ∣ F 2 := (by decide : 41 ∣ 1+2^(10:ℕ)).trans (one_add_pow_dvd_of_odd_mul m)
  have dn : 41 ∣ 2*n := id ▸ root.trans (dvd_mul_right _ _)
  have odd := Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 41 2) dn
  exact ⟨m,Nat.mem_primeFactors.mpr ⟨by decide,odd,up.2.ne'⟩⟩

theorem two_repeated_supply_five {n : ℕ} {S : Finset ℕ} (up : Erdos1052.IsUnitaryPerfect n)
    (spec : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (small : S.card≤2)
    (h5 : 5∈S) (n3 : ¬3∣n) (hm : 5≤n.factorization 2)
    (even : ∀ p∈n.primeFactors,p%3=2 → n.factorization p%2=0) :
    ∃ p ∈ n.primeFactors, p≠2 ∧ 5 ∣ 1+p^n.factorization p := by
  classical
  by_contra no
  have absent : ∀ p∈n.primeFactors,p≠2 → ¬5∣1+p^n.factorization p := fun p hp ne hd =>
    no ⟨p,hp,ne,hd⟩
  obtain ⟨_,h41⟩ := binary_if_no_source up ((spec 5).mp h5).2.2 absent
  have pr : Nat.Prime 41 := by decide
  have pos := pr.factorization_pos_of_dvd up.2.ne' (Nat.dvd_of_mem_primeFactors h41)
  have ev := even 41 h41 (by decide)
  have in41 := (spec 41).mpr ⟨pr,by decide,(pr.pow_dvd_iff_le_factorization up.2.ne').mpr (by omega)⟩
  have seteq : ({5,41}:Finset ℕ)=S := Finset.eq_of_subset_of_card_le
    (by intro p hp; simp only [mem_insert,mem_singleton] at hp; rcases hp with rfl|rfl <;> assumption)
    (by simpa using small)
  have in5 := Nat.mem_primeFactors.mpr ⟨(show Nat.Prime 5 by decide),
    (dvd_pow_self 5 (by decide : (2:ℕ)≠0)).trans ((spec 5).mp h5).2.2,up.2.ne'⟩
  have sim {p : ℕ} (hp : p∈n.primeFactors) (n2:p≠2) (n5:p≠5) (n41:p≠41) : n.factorization p=1 := by
    have pp := Nat.prime_of_mem_primeFactors hp
    have positive := pp.factorization_pos_of_dvd up.2.ne' (Nat.dvd_of_mem_primeFactors hp)
    have lower : ¬ 2 ≤ n.factorization p := by
      intro e
      have inside := (spec p).mpr ⟨pp,n2,(pp.pow_dvd_iff_le_factorization up.2.ne').mpr e⟩
      rw [← seteq] at inside
      simp [n5,n41] at inside
    omega
  obtain ⟨p,hp,e,n2,_,_,dv⟩ := simple_supplier up hm in5 h41 n3 (fun _ => sim)
  exact absent p hp n2 (by simpa [e,Nat.add_comm] using dv)

end NoFiveSource

/-! The exact five-adic budget when every odd component is coprime to five. -/
namespace NoFiveSource
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (prod_eq_two_mul two_dvd_of_isUnitaryPerfect one_add_pow_dvd_of_odd_mul)

theorem empty_budget {n : ℕ} (up : Erdos1052.IsUnitaryPerfect n)
    (m2 : n.factorization 2 % 4 = 2)
    (empty : ∀ p∈n.primeFactors,p≠2 → ¬5 ∣ 1+p^n.factorization p) :
    n.factorization 5 = 1+padicValNat 5 (n.factorization 2) := by
  classical
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let F := fun p : ℕ => 1+p^n.factorization p
  have E := prod_eq_two_mul up
  have two := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two_dvd_of_isUnitaryPerfect up,up.2.ne'⟩
  let R := ∏ p ∈ n.primeFactors.erase 2, F p
  have rest : Nat.Coprime 5 R := Nat.Coprime.prod_right (fun p hp =>
    (by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr
      (empty p (mem_erase.mp hp).2 (mem_erase.mp hp).1))
  have id : F 2*R=2*n := (Finset.mul_prod_erase n.primeFactors F two).trans E
  have rpos : R≠0 := by
    dsimp [R,F]
    exact Finset.prod_ne_zero_iff.mpr (fun _ _ => by positivity)
  have val := congrArg (padicValNat 5) id
  rw [padicValNat.mul (by dsimp [F]; positivity) rpos,padicValNat.mul (by decide) up.2.ne'] at val
  have vz := padicValNat.eq_zero_of_not_dvd ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mp rest)
  have vt : padicValNat 5 2=0 := padicValNat.eq_zero_of_not_dvd (by decide)
  rw [vz,vt,add_zero,zero_add] at val
  let a := n.factorization 2
  let u := 2*(a/4)+1
  have shape : a=2*u := by dsimp [u,a]; omega
  have odd : Odd u := ⟨a/4,rfl⟩
  have lte := padicValNat.pow_add_pow (p:=5) (x:=4) (y:=1)
    (by decide : Odd 5) (by decide) (by decide) odd
  have vfive : padicValNat 5 (4+1) = 1 := by norm_num
  simp only [one_pow,vfive] at lte
  have vp : padicValNat 5 a = padicValNat 5 u := by
    rw [shape,padicValNat.mul (by decide) odd.pos.ne',vt,zero_add]
  rw [Nat.factorization_def n (by decide : Nat.Prime 5),← val]
  change padicValNat 5 (1+2^a)=1+padicValNat 5 a
  rw [vp,shape,pow_mul]
  simpa only [Nat.add_comm 1 _,show (2:ℕ)^2=4 by decide] using lte

theorem large_five_forces_101 {n : ℕ} (up : Erdos1052.IsUnitaryPerfect n)
    (m2 : n.factorization 2%4=2)
    (empty : ∀ p∈n.primeFactors,p≠2 → ¬5 ∣ 1+p^n.factorization p)
    (large : 3≤n.factorization 5) : 101 ∈ n.primeFactors := by
  have eq := empty_budget up m2 empty
  have na : n.factorization 2 ≠ 0 := by omega
  have dv : 25 ∣ n.factorization 2 := (show Nat.Prime 5 by decide).pow_dvd_iff_le_factorization na |>.mpr
    (by rw [Nat.factorization_def _ (by decide : Nat.Prime 5)]; omega : 2≤(n.factorization 2).factorization 5)
  obtain ⟨w,hw⟩ := dv
  have rem : n.factorization 2 % 100=50 := by omega
  have root := (by decide : 101∣1+2^(50:ℕ)).trans (one_add_pow_dvd_of_odd_mul rem)
  have two := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two_dvd_of_isUnitaryPerfect up,up.2.ne'⟩
  let F := fun p : ℕ => 1+p^n.factorization p
  have comp : F 2 ∣ 2*n := by
    rw [← prod_eq_two_mul up]
    exact Finset.dvd_prod_of_mem F two
  exact Nat.mem_primeFactors.mpr ⟨by decide,
    Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 101 2) (root.trans comp),up.2.ne'⟩
end NoFiveSource

/-! Exact congruence conditions on every odd source of the factor five. -/
namespace NoFiveSource

private theorem reduce_period {p e : ℕ} (period : p^4 ≡ 1 [MOD 5]) :
    p^e ≡ p^(e%4) [MOD 5] := calc
  p^e = p^(e%4)*(p^4)^(e/4) := by rw [← pow_mul,← pow_add,Nat.mod_add_div]
  _ ≡ p^(e%4)*1^(e/4) [MOD 5] := (Nat.ModEq.refl _).mul (period.pow _)
  _ = _ := by simp

theorem source_residue {p e : ℕ} (h : 5 ∣ 1+p^e) :
    (p%5=4 ∧ e%2=1) ∨ ((p%5=2 ∨ p%5=3) ∧ e%4=2) := by
  have dvd : 5 ∣ 1+(p%5)^e :=
    ((((Nat.mod_modEq p 5).symm.pow e).add_left 1).dvd_iff (dvd_refl 5)).mp h
  have lt := Nat.mod_lt p (by decide : 0<5)
  generalize p%5=r at dvd lt ⊢
  by_cases hr : r=0
  · subst r
    cases e <;> simp at dvd
  have per : r^4 ≡ 1 [MOD 5] := by interval_cases r <;> first | contradiction | decide
  have d := (((reduce_period (e:=e) per).add_left 1).dvd_iff (dvd_refl 5)).mp dvd
  have ej := Nat.mod_lt e (by decide : 0<4)
  have parity : (e%4)%2=e%2 := Nat.mod_mod_of_dvd e (by decide : 2∣4)
  generalize eqj : e%4=j at d ej parity ⊢
  interval_cases r <;> interval_cases j <;> norm_num at d <;> norm_num <;> omega

theorem source_type {n p : ℕ} {S : Finset ℕ} (up : Erdos1052.IsUnitaryPerfect n)
    (spec : ∀ z, z∈S ↔ z.Prime ∧ z≠2 ∧ z^2∣n) (n3 : ¬3∣n)
    (even : ∀ z∈n.primeFactors,z%3=2 → n.factorization z%2=0)
    (hp : p∈n.primeFactors) (p2 : p≠2) (src : 5∣1+p^n.factorization p) :
    (p%30=19 ∧ n.factorization p%2=1) ∨
      (p∈S ∧ (p%5=2 ∨ p%5=3) ∧ n.factorization p%4=2) := by
  have pr := Nat.prime_of_mem_primeFactors hp
  have dv := Nat.dvd_of_mem_primeFactors hp
  obtain ⟨p5,od⟩ | ⟨p5,ex⟩ := source_residue src
  · have po := Nat.odd_iff.mp (pr.odd_of_ne_two p2)
    have n0 : p%3≠0 := fun e => n3 ((Nat.dvd_of_mod_eq_zero e).trans dv)
    have n2 : p%3≠2 := fun e => by have := even p hp e; omega
    exact Or.inl ⟨by omega,od⟩
  · exact Or.inr ⟨(spec p).mpr ⟨pr,p2,(pr.pow_dvd_iff_le_factorization up.2.ne').mpr (by omega)⟩,p5,ex⟩
end NoFiveSource

/-! A primitive companion of five with exact two-adic order is a quadratic
non-residue modulo five. This separates the companion from an odd supplier. -/
namespace NoFiveSource
theorem companion_mod_five {q t : ℕ} (prime : q.Prime) (ne : q≠2)
    (divisor : q ∣ 5^(2^t)+1) (div : 2^(t+1) ∣ q-1) (exact : ¬2^(t+2) ∣ q-1) :
    q%5=2 ∨ q%5=3 := by
  let : Fact q.Prime := ⟨prime⟩
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨u,hu⟩ := div
  have odd : Odd u := by
    apply Nat.odd_iff.mpr
    by_contra h
    have eu : 2 ∣ u := Nat.dvd_of_mod_eq_zero (by omega)
    obtain ⟨v,hv⟩ := eu
    apply exact
    refine ⟨v,?_⟩
    rw [hu,hv,show t+2=(t+1)+1 by omega,pow_succ]
    ring
  have eh : q/2=2^t*u := by
    rw [pow_succ] at hu
    have hq := prime.two_le
    have e : q-1 = 2*(2^t*u) := hu.trans (by ring)
    omega
  have zx : ((5^(2^t)+1 : ℕ) : ZMod q)=0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr divisor
  push_cast at zx
  have root : (5:ZMod q)^(2^t) = -1 := by linear_combination zx
  have euler : (legendreSym q 5 : ZMod q) = -1 := by
    rw [legendreSym.eq_pow,eh,pow_mul]
    push_cast
    rw [root,odd.neg_one_pow]
  have reciprocity := legendreSym.quadratic_reciprocity_one_mod_four (p:=5) (q:=q) (by decide) ne
  have modular := legendreSym.mod 5 (q:ℤ)
  have thechar : (legendreSym 5 ((q%5 : ℕ):ℤ) : ZMod q) = -1 := by
    have reciprocity5 : legendreSym q 5 = legendreSym 5 (q:ℤ) := by simpa using reciprocity
    rw [reciprocity5,modular] at euler
    simpa only [Int.natCast_mod,Nat.cast_ofNat] using euler
  have lt := Nat.mod_lt q (by decide : 0<5)
  have nonzero : q%5 ≠ 0 := by
    intro e
    have dv := Nat.dvd_of_mod_eq_zero e
    have eq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) prime).mp dv
    subst q
    have powdiv := dvd_pow_self 5 (by positivity : 2^t≠0)
    exact (by decide : ¬(5:ℕ)∣1) ((Nat.dvd_add_iff_right powdiv).mpr divisor)
  have one_ne : (1:ZMod q) ≠ -1 := by
    intro eq
    have zero : (2:ZMod q)=0 := by linear_combination eq
    have d : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using zero)
    exact ne ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp d)
  generalize q%5=r at thechar lt nonzero ⊢
  interval_cases r
  · contradiction
  · have eq : legendreSym 5 1=1 := by decide +kernel
    exact False.elim (one_ne (by simpa only [Nat.cast_one,eq,Int.cast_one] using thechar))
  · exact Or.inl rfl
  · exact Or.inr rfl
  · have eq : legendreSym 5 4=1 := by decide +kernel
    exact False.elim (one_ne (by norm_num [eq] at thechar ⊢; exact thechar))
end NoFiveSource

/-! The odd-exponent companion and the incoming five-adic sources are separated
by quadratic reciprocity. In the absence of an odd source a path-product bound
excludes the entire two-repeated-prime case. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R2_H1_R1
/-- A different odd prime supplies five, in one of two explicit residue classes. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → padicValNat 2 n % 2 = 0 → 125 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 4 = 2 → 5 ∈ S →
    (S.card = 2 → ∀ d ∈ ({8,10,34,116,154,158,194,224,254,286} : Finset ℕ),
      ¬ ∃ k : ℕ, n.factorization 5 = d*(2*k+1)) →
    ∀ t m q : ℕ, 1 ≤ t → Odd m → n.factorization 5 = 2^t*m →
    q ∈ n.primeFactors → q ∣ 5^(2^t)+1 →
    2^(t+1) ∣ q-1 → ¬ 2^(t+2) ∣ q-1 →
    Odd (n.factorization q) → q % 3 = 1 → (q+1)/2 ∣ n →
    (q%5=2 ∨ q%5=3) →
    (∃ p∈n.primeFactors, p≠2 ∧ p≠q ∧ 5∣1+p^n.factorization p ∧
      ((p%30=19 ∧ n.factorization p%2=1) ∨
       (p∈S ∧ (p%5=2 ∨ p%5=3) ∧ n.factorization p%4=2))) → padicValNat 2 n ≤ A

/-- Five is supplied exclusively by the binary component. At least three distinct
odd primes repeat; 41 always repeats, and 101 repeats unless q is pinned to 13. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → padicValNat 2 n % 2 = 0 → 125 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 4 = 2 → 5 ∈ S →
    (S.card = 2 → ∀ d ∈ ({8,10,34,116,154,158,194,224,254,286} : Finset ℕ),
      ¬ ∃ k : ℕ, n.factorization 5 = d*(2*k+1)) →
    ∀ t m q : ℕ, 1 ≤ t → Odd m → n.factorization 5 = 2^t*m →
    q ∈ n.primeFactors → q ∣ 5^(2^t)+1 →
    2^(t+1) ∣ q-1 → ¬ 2^(t+2) ∣ q-1 →
    Odd (n.factorization q) → q % 3 = 1 → (q+1)/2 ∣ n →
    (q%5=2 ∨ q%5=3) →
    (∀ p∈n.primeFactors,p≠2 → ¬5 ∣ 1+p^n.factorization p) →
    3≤S.card → n.factorization 2%20=10 → 41∈S →
    n.factorization 5=1+padicValNat 5 (n.factorization 2) →
    ((n.factorization 5=2 ∧ q=13 ∧ 7∣n) ∨ 101∈S) → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R2.H1 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max A B,?_⟩
  intro n up S spec card rough n3 meven mlarge simple even seed oddcard each m4 five sieve
    t m q tpos mo e5 qp qroot order strict qo qthree qhalf
  have hprime := Nat.prime_of_mem_primeFactors qp
  have q2 : q≠2 := by rintro rfl; norm_num at qthree
  have qr := NoFiveSource.companion_mod_five hprime q2 qroot order strict
  have mv := Nat.factorization_def n Nat.prime_two
  have big : 5 ≤ n.factorization 2 := by omega
  have m4' : n.factorization 2%4=2 := by omega
  by_cases src : ∃ p∈n.primeFactors, p≠2 ∧ 5 ∣ 1+p^n.factorization p
  · obtain ⟨p,pp,p2,ps⟩ := src
    have kind := NoFiveSource.source_type up spec n3 even pp p2 ps
    have nq : p≠q := by
      rintro rfl
      have o := Nat.odd_iff.mp qo
      rcases kind with ⟨res,_⟩ | ⟨_,_,res⟩ <;> omega
    exact (hA n up S spec card rough n3 meven mlarge simple even seed oddcard each m4 five sieve t m q tpos mo e5 qp qroot order strict qo qthree qhalf qr ⟨p,pp,p2,nq,ps,kind⟩).trans (le_max_left _ _)
  · have none : ∀ p∈n.primeFactors,p≠2 → ¬5 ∣ 1+p^n.factorization p :=
      fun p pp p2 ps => src ⟨p,pp,p2,ps⟩
    have sq := ((spec 5).mp five).2.2
    obtain ⟨win,p41⟩ := NoFiveSource.binary_if_no_source up sq none
    have repeated {p : ℕ} (hp : p∈n.primeFactors) (res : p%3=2) (ne : p≠2) : p∈S := by
      have pp := Nat.prime_of_mem_primeFactors hp
      have pos := pp.factorization_pos_of_dvd up.2.ne' (Nat.dvd_of_mem_primeFactors hp)
      have par := even p hp res
      exact (spec p).mpr ⟨pp,ne,(pp.pow_dvd_iff_le_factorization up.2.ne').mpr (by omega)⟩
    have sc : 3≤S.card := by
      by_contra! low
      exact src (NoFiveSource.two_repeated_supply_five up spec (by omega) five n3 big even)
    have balance := NoFiveSource.empty_budget up m4' none
    have alt : (n.factorization 5=2 ∧ q=13 ∧ 7∣n) ∨ 101∈S := by
      by_cases e : 3≤n.factorization 5
      · exact Or.inr (repeated (NoFiveSource.large_five_forces_101 up m4' none e) (by decide) (by decide))
      · have lower := ((show Nat.Prime 5 by decide).pow_dvd_iff_le_factorization up.2.ne').mp sq
        have two : n.factorization 5=2 := by omega
        have dv := qroot.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R2.odd_factor (5^(2^t)) m mo)
        rw [← pow_mul,← e5,two] at dv
        have f : q ∣ 2*13 := by simpa only [show (5:ℕ)^2+1=2*13 by decide] using dv
        rcases hprime.dvd_mul.mp f with u | u
        · exact False.elim (q2 ((Nat.prime_dvd_prime_iff_eq hprime Nat.prime_two).mp u))
        · have id := (Nat.prime_dvd_prime_iff_eq hprime (by decide : Nat.Prime 13)).mp u
          exact Or.inl ⟨two,id,by simpa only [id,show (13+1)/2=7 by decide] using qhalf⟩
    exact (hB n up S spec card rough n3 meven mlarge simple even seed oddcard each m4 five sieve t m q tpos mo e5 qp qroot order strict qo qthree qhalf qr none sc win (repeated p41 (by decide) (by decide)) balance alt).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R2_H1_R1
