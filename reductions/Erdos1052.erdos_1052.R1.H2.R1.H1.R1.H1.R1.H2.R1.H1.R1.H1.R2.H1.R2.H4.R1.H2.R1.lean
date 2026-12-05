import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R2_H4_R1
import Mathlib

/-!
# Residue-two prime factors of the remaining binary source

The fifth power of three in the residual equation pays for at least three
distinct smooth terminals. A terminal with exactly one factor of three in
its successor cannot also be a binary-source prime. These two facts leave
room for either zero or two residual source primes in class two modulo three.

The forest argument specializes Adam Carter's path bound and master_gen in
PR #1834. The stripped equation and the four binary-source residue classes
are from @sobrien032's PR #57479. Squarefreeness and the residue of the
remaining source modulo three exclude a single residue-two prime factor.
Both resulting uniform bounds on the binary exponent remain open.
-/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R2_H4_R1_H2_R1


/- Excludes source primes through 300 in the residue classes 11 and 17 modulo 24. -/

namespace FifthSourceBounds

private theorem residue_forces {q d m g : ℕ} (mpos : 0 < m)
    (cycle : 2^m ≡ 1 [MOD q]) (gm : g ∣ m)
    (blocked : ∀ j ∈ Finset.range m, q ∣ 2^j+1 → g ∣ j)
    (source : q ∣ 2^d+1) : g ∣ d := by
  have congr : 2^d ≡ 2^(d%m) [MOD q] := calc
    2^d = 2^(d%m)*(2^m)^(d/m) := by
      rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    _ ≡ 2^(d%m)*1^(d/m) [MOD q] := (cycle.pow (d/m)).mul_left _
    _ = _ := by simp
  have div := ((congr.add_right 1).dvd_iff (dvd_refl q)).mp source
  have small := blocked (d%m) (Finset.mem_range.mpr (Nat.mod_lt _ mpos)) div
  simpa only [Nat.mod_add_div] using dvd_add small (dvd_mul_of_dvd_left gm (d/m))

private theorem finite_cover {q : ℕ} (prime : q.Prime) (classQ : q%24=11 ∨ q%24=17)
    (small : q ≤ 300) : ∃ m g : ℕ, 0 < m ∧ g.Prime ∧ g % 3 ≠ 1 ∧ g ∣ m ∧
      (2^m ≡ 1 [MOD q]) ∧ ∀ j ∈ Finset.range m, q ∣ 2^j+1 → g ∣ j := by
  let data : List (ℕ × ℕ × ℕ) :=
    [(11,10,5),(17,8,2),(41,20,2),(59,58,29),(83,82,41),(89,11,11),
     (107,106,53),(113,28,2),(131,130,5),(137,68,2),(179,178,89),
     (227,226,113),(233,29,29),(251,50,5),(257,16,2),(281,70,5)]
  have data_cover : ∀ x ∈ Finset.range 301, x.Prime →
      (x%24=11 ∨ x%24=17) → ∃ t ∈ data, t.1=x := by
    dsimp only [data]
    decide +kernel

  have data_valid : ∀ t ∈ data, 0<t.2.1 ∧ t.2.2.Prime ∧ t.2.2%3≠1 ∧
      t.2.2∣t.2.1 ∧ (2^t.2.1 ≡ 1 [MOD t.1]) ∧
      ∀ j ∈ Finset.range t.2.1, t.1 ∣ 2^j+1 → t.2.2 ∣ j := by
    dsimp only [data]
    decide +kernel
  obtain ⟨t, mem, eq⟩ := data_cover q (Finset.mem_range.mpr (by omega)) prime classQ
  exact ⟨t.2.1,t.2.2,eq ▸ data_valid t mem⟩

theorem source_gt_300 {q d : ℕ} (prime : q.Prime) (classQ : q%24=11 ∨ q%24=17)
    (good : ∀ t : ℕ, t.Prime → t ∣ d → t%3=1) (source : q ∣ 2^d+1) : 300<q := by
  by_contra! small
  obtain ⟨m,g,pos,gp,mod3,gm,cycle,blocked⟩ := finite_cover prime classQ small
  exact mod3 (good _ gp (residue_forces pos cycle gm blocked source))

end FifthSourceBounds

/- Bounds on the gain of the residual prime support by the weights of its leaves. -/

namespace ResidualForest

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

theorem gain_identity {X M : ℕ} {U : Finset ℕ}
    (pos : ∀ z ∈ U, 0 < z) (bal : X * (∏ z ∈ U, (z+1)) = M * (∏ z ∈ U, z)) :
    (X : ℚ) * (∏ z ∈ U, (1 + 1/(z:ℚ))) = M := by
  have den : (∏ z ∈ U, (z:ℚ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun z hz => by exact_mod_cast (pos z hz).ne'
  have ratio : (∏ z ∈ U, (1 + 1/(z:ℚ))) =
      (∏ z ∈ U, ((z:ℚ)+1)) / (∏ z ∈ U, (z:ℚ)) := by
    rw [←Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro z hz
    have nz : (z:ℚ) ≠ 0 := by exact_mod_cast (pos z hz).ne'
    field_simp
  rw [ratio, ←mul_div_assoc]
  apply (div_eq_iff den).mpr
  have h := congrArg (Nat.cast : ℕ → ℚ) bal
  push_cast at h
  exact h

theorem weighted {X a b : ℕ} {U : Finset ℕ} (pr : ∀ z ∈ U, z.Prime ∧ 3 < z)
    (bal : X*(∏ z ∈ U,(z+1)) = 2^a*3^b*(∏ z ∈ U,z))
    (β : ℕ → ℚ) (weights : ∀ z ∈ U, 1+1/(z:ℚ) ≤ β z ∧ β z ≤ ((z:ℚ)+1)/(z-1:ℚ))
    (step : ∀ p ∈ U, ∀ c ∈ U, c ∣ p+1 →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → r ∣ p+1 → c ≤ r) →
      β c ≠ ((c:ℚ)+1)/(c-1:ℚ) → (1+1/(c:ℚ))*β p ≤ β c) :
    ∃ L ⊆ U, (∀ z ∈ L, ∃ i j : ℕ, z+1 = 2^i*3^j) ∧
      (∏ z ∈ U,(1+1/(z:ℚ))) ≤ ∏ z ∈ L,β z := by
  have primeTwo (p) (hp : p ∈ U) : p.Prime ∧ p ≠ 2 :=
    ⟨(pr p hp).1, by have := (pr p hp).2; omega⟩
  have support : ∀ r : ℕ, r.Prime → r ∣ 2^a*3^b → r ∈ ({2,3} : Finset ℕ) := by
    intro r hr hd
    rcases hr.dvd_mul.mp hd with h | h
    · exact Finset.mem_insert.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp
        (hr.dvd_of_dvd_pow h)))
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr
        ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp (hr.dvd_of_dvd_pow h))))
  have equation : (2^0+1)*X*(∏ z ∈ U,(z+1)) = 2^(0+1)*(2^a*3^b)*(∏ z ∈ U,z) := by
    calc _ = 2*(X*(∏ z ∈ U,(z+1))) := by ring
         _ = _ := by rw [bal]; ring
  obtain ⟨L, sub, leaves, bound⟩ := master_gen (m := 0) (K' := X) primeTwo support (by positivity)
    equation β weights (fun p hp c hc hd least => step p hp c hc hd
      (fun r hr h2 h3 dv => least r hr h2 (by simp [h2,h3]) dv))
  refine ⟨L,sub,?_,?_⟩
  · intro z hz
    apply two_pow_mul_pow_of_odd_primes_eq (z := 3) (Nat.succ_ne_zero z)
    intro r hr h2 dv
    have h := leaves z hz r hr h2 dv
    simpa [h2] using h
  · have pos (z) (hz : z ∈ U) := (pr z hz).1.pos
    have identity := gain_identity pos bal
    push_cast at identity
    have nz : X ≠ 0 := by
      rintro rfl
      simp only [zero_mul] at bal
      exact (Nat.ne_of_gt (Nat.mul_pos (by positivity) (Finset.prod_pos pos))) bal.symm
    have xp : (0:ℚ) < X := by exact_mod_cast Nat.pos_of_ne_zero nz
    have scaled : (2:ℚ)^a*3^b ≤ X * (∏ z ∈ L,β z) := by
      norm_num only [pow_zero, div_one, one_add_one_eq_two, Nat.cast_mul,
        Nat.cast_pow, Nat.cast_ofNat] at bound
      field_simp at bound
      linarith
    exact le_of_mul_le_mul_left (identity.le.trans scaled) xp

theorem ternary_ledger {X a b : ℕ} {U : Finset ℕ} (pr : ∀ z ∈ U, z.Prime ∧ 3 < z)
    (bal : X*(∏ z ∈ U,(z+1)) = 2^a*3^b*(∏ z ∈ U,z)) :
    X.factorization 3 + (∑ z ∈ U,(z+1).factorization 3) = b := by
  have nz : (∏ z ∈ U,z) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun z hz => (pr z hz).1.ne_zero
  have xnz : X ≠ 0 := by
    rintro rfl
    simp only [zero_mul] at bal
    exact (mul_ne_zero (by positivity) nz) bal.symm
  have sn : (∏ z ∈ U,(z+1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun z _ => Nat.succ_ne_zero z
  have off3 : ¬3 ∣ ∏ z ∈ U,z := by
    intro hd
    obtain ⟨z,hz,div⟩ := Nat.prime_three.prime.exists_mem_finset_dvd hd
    exact (pr z hz).2.ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (pr z hz).1).mp div)
  have off2 : ¬3 ∣ 2^a := fun h => (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)
  have ledger := congrArg (fun x : ℕ => x.factorization 3) bal
  rw [Nat.factorization_mul xnz sn, Finsupp.add_apply,
      Nat.factorization_prod_apply (fun z _ => Nat.succ_ne_zero z),
      Nat.factorization_mul (by positivity) nz, Finsupp.add_apply,
      Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd off3, Nat.factorization_eq_zero_of_not_dvd off2,
      Nat.factorization_pow_self Nat.prime_three] at ledger
  simpa using ledger

theorem two_subset_cost {α : Type*} {U A B : Finset α} (w : α → ℕ)
    (subA : A ⊆ U) (subB : B ⊆ U) (posA : ∀ z ∈ A, 1 ≤ w z)
    (posB : ∀ z ∈ B, 1 ≤ w z) (both : ∀ z ∈ A, z ∈ B → 2 ≤ w z) :
    A.card + B.card ≤ ∑ z ∈ U,w z := by
  classical
  have count (S : Finset α) (sub : S ⊆ U) :
      (∑ z ∈ U, if z ∈ S then 1 else 0) = S.card := by
    have set_eq : U.filter (fun z => z ∈ S) = S := by
      ext z
      exact ⟨fun hz => (Finset.mem_filter.mp hz).2, fun hz => Finset.mem_filter.mpr ⟨sub hz,hz⟩⟩
    rw [← Finset.sum_filter, set_eq]
    simp
  rw [← count A subA, ← count B subB, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro z _
  by_cases a : z ∈ A <;> by_cases b : z ∈ B <;> simp [a,b]
  · exact both z a b
  · exact posA z a
  · exact posB z b

theorem all_charged {U L : Finset ℕ} (sub : L ⊆ U)
    (shape : ∀ z ∈ L, ∃ i j : ℕ, z+1 = 2^i*3^j)
    (need : 3 ≤ (L.filter (fun z => 3 ∣ z+1)).card)
    (cap : ∀ {C : Finset ℕ}, C ⊆ U → (∀ z ∈ C, ∃ i j : ℕ, z+1 = 2^i*3^j) →
      (C.filter (fun z => 3 ∣ z+1)).card ≤ 3) :
    ∃ C : Finset ℕ, (∀ z, z ∈ C ↔ z ∈ U ∧ 3 ∣ z+1 ∧ ∃ i j : ℕ, z+1 = 2^i*3^j) ∧
      C.card = 3 := by
  classical
  let M := U.filter (fun z => ∃ i j : ℕ, z+1 = 2^i*3^j)
  let C := M.filter (fun z => 3 ∣ z+1)
  have mem (z : ℕ) : z ∈ C ↔ z ∈ U ∧ 3 ∣ z+1 ∧ ∃ i j : ℕ, z+1 = 2^i*3^j := by
    simp [C,M,and_left_comm,and_comm]
  have included : L.filter (fun z => 3 ∣ z+1) ⊆ C := by
    intro z hz
    obtain ⟨inside, charged⟩ := Finset.mem_filter.mp hz
    exact (mem z).mpr ⟨sub inside,charged,shape z inside⟩
  exact ⟨C,mem,le_antisymm (cap (Finset.filter_subset _ U) (fun z hz => (Finset.mem_filter.mp hz).2))
    (need.trans (Finset.card_le_card included))⟩

end ResidualForest

namespace FifthGain

open Finset

/-- A lower bound for the product of the ordinary prime gains after both
marked source primes have been removed. -/
theorem residual_gain_gt {d p q s v w : ℕ} {U : Finset ℕ}
    (hd : 32 ≤ d) (hp : 300 < p) (hq : 300 < q)
    (pos : ∀ z ∈ U, 0 < z)
    (src : 2^d+1 = 3*(p*q)*s) (left : p+1=12*v) (right : q+1=6*w)
    (bal : s*v*w*(∏ z ∈ U, (z+1)) = 2^(d-15)*3^5*(∏ z ∈ U,z)) :
    (159/100 : ℚ) < ∏ z ∈ U, (1+1/(z:ℚ)) := by
  let G : ℚ := ∏ z ∈ U,(1+1/(z:ℚ))
  have Gpos : 0 ≤ G := prod_nonneg fun z hz => by
    have : (0:ℚ) < z := by exact_mod_cast pos z hz
    positivity
  have g := ResidualForest.gain_identity pos bal
  push_cast at g
  change (s:ℚ)*v*w*G = (2:ℚ)^(d-15)*3^5 at g
  have seed : (2:ℚ)^d+1=3*((p:ℚ)*q)*s := by exact_mod_cast src
  have lp : (p:ℚ)+1 = 12*v := by exact_mod_cast left
  have rq : (q:ℚ)+1 = 6*w := by exact_mod_cast right
  have ap : (2:ℚ)^d=(2:ℚ)^(d-15)*32768 := by
    calc (2:ℚ)^d = (2:ℚ)^((d-15)+15) := by congr 1; omega
         _ = _ := by rw [pow_add]; norm_num
  have key : ((2:ℚ)^d+1)*((p:ℚ)+1)*((q:ℚ)+1)*G =
      (2:ℚ)^d*(6561/4096)*((p:ℚ)*q) := by
    calc _ = 216*((p:ℚ)*q)*((s:ℚ)*v*w*G) := by rw [seed,lp,rq]; ring
         _ = _ := by rw [g,ap]; ring
  have pp : (300:ℚ) < p := by exact_mod_cast hp
  have qp : (300:ℚ) < q := by exact_mod_cast hq
  have powlo : (4096:ℚ) ≤ 2^d := calc
    (4096:ℚ) = 2^12 := by norm_num
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  have pn : (p:ℚ) ≠ 0 := by linarith
  have qn : (q:ℚ) ≠ 0 := by linarith
  have powpos : 0 < (2:ℚ)^d := by positivity
  have amount : (1+1/(2:ℚ)^d)*(1+1/(p:ℚ))*(1+1/(q:ℚ))*G = 6561/4096 := by
    field_simp [pn,qn,powpos.ne']
    linarith only [key]
  have bp : 1+1/(p:ℚ) ≤ 301/300 := by
    have := (div_le_div_iff₀ (by linarith : (0:ℚ)<p) (by norm_num : (0:ℚ)<300)).2
      (show (1:ℚ)*300 ≤ 1*p by linarith)
    linarith
  have bq : 1+1/(q:ℚ) ≤ 301/300 := by
    have := (div_le_div_iff₀ (by linarith : (0:ℚ)<q) (by norm_num : (0:ℚ)<300)).2
      (show (1:ℚ)*300 ≤ 1*q by linarith)
    linarith
  have ba : 1+1/(2:ℚ)^d ≤ 4097/4096 := by
    have := (div_le_div_iff₀ powpos (by norm_num : (0:ℚ)<4096)).2
      (show (1:ℚ)*4096 ≤ 1*(2:ℚ)^d by linarith)
    linarith
  change (159/100 : ℚ) < G
  by_contra! low
  have ub : (1+1/(2:ℚ)^d)*(1+1/(p:ℚ))*(1+1/(q:ℚ))*G ≤
      (4097/4096)*(301/300)*(301/300)*(159/100) := by gcongr
  rw [amount] at ub
  norm_num at ub

end FifthGain

namespace FifthPrizes
open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

private theorem exists_weights :
    ∃ β : ℕ → ℚ,
      (∀ {c : ℕ}, 2 ≤ c → 1+1/(c:ℚ) ≤ β c ∧ β c ≤ ((c:ℚ)+1)/((c:ℚ)-1)) ∧
      (∀ {c p : ℕ}, p.Prime → c ∣ p+1 → β c ≠ ((c:ℚ)+1)/((c:ℚ)-1) →
        (1+1/(c:ℚ))*β p ≤ β c) ∧
      (∀ {z : ℕ}, z.Prime → 3 < z → 3 ∣ z+1 → z ≠ 5 → β z ≤ 9/8) ∧
      β 5 = (96/73)*(1022/1020) ∧ β 31 = (64/61)*(488/486) ∧ β 127 = 128/126 := by
  let B (c : ℕ) : ℚ := ((c:ℚ)+1)/((c:ℚ)-1)

  -- Each exceptional weight bounds the product along the next possible prime predecessors.
  -- For instance, the sequence starting at 5 can pass through 19, 37 and 73.
  let tight : Finset ℕ := {5,11,19,23,31,37,43,47,61,73}

  let exactCap : ℕ → ℚ := fun
    | 5 => (96/73)*(1022/1020)
    | 11 => 9/8
    | 19 => (80/73)*(1022/1020)
    | 23 => 18/17
    | 31 => (64/61)*(488/486)
    | 37 => (76/73)*(1022/1020)
    | 43 => (44/43)*(258/256)
    | 47 => 36/35
    | 61 => (62/61)*(488/486)
    | 73 => (74/73)*(1022/1020)
    | _ => 0

  let prize (c : ℕ) : ℚ := if c∈tight then exactCap c else B c

  have weights_cert : ∀ c∈tight, 1+1/(c:ℚ)≤prize c ∧ prize c≤B c := by
    dsimp only [prize, exactCap, tight, B]
    decide +kernel

  have weights {c : ℕ} (hc : 2≤c) : 1+1/(c:ℚ)≤prize c ∧ prize c≤B c := by
    by_cases mem : c∈tight
    · exact weights_cert c mem
    · simp only [prize, if_neg mem]
      exact ⟨one_add_le_B hc, le_rfl⟩

  -- Beyond the cutoff the ordinary decreasing weight already proves the induction step.
  let cutoff : ℕ → ℕ := fun
    | 5 => 29 | 11 => 65 | 19 => 75 | 23 => 137 | 31 => 123
    | 37 => 147 | 43 => 257 | 47 => 281 | 61 => 487 | 73 => 1021
    | _ => 2

  have low_steps : ∀ c∈tight, ∀ j∈Finset.range 16,
      (c*j-1).Prime → (1+1/(c:ℚ))*prize (c*j-1)≤prize c := by
    dsimp only [prize, exactCap, tight, B]
    decide +kernel

  have high_steps : ∀ c∈tight, 0<c ∧ 2≤cutoff c ∧ cutoff c≤15*c ∧
      (1+1/(c:ℚ))*B (cutoff c)≤prize c := by
    dsimp only [prize, exactCap, tight, cutoff, B]
    decide +kernel

  have step {c p : ℕ} (pr : p.Prime) (hc : c∣p+1) (special : prize c ≠ B c) :
      (1+1/(c:ℚ))*prize p≤prize c := by
    have mem : c∈tight := by
      by_contra no
      exact special (by simp [prize,no])
    obtain ⟨cpos,hcut,scale,upper⟩ := high_steps c mem
    by_cases low : p<cutoff c
    · obtain ⟨j,eq⟩ := hc
      have small : j<16 := by
        by_contra! large
        have mult := Nat.mul_le_mul_left c large
        omega
      have eqp : c*j-1=p := by omega
      have cert := low_steps c mem j (Finset.mem_range.mpr small)
      rw [eqp] at cert
      exact cert pr
    · have bp : prize p≤B (cutoff c) := (weights pr.two_le).2.trans (B_anti hcut (by omega))
      exact (mul_le_mul_of_nonneg_left bp (by positivity : 0≤1+1/(c:ℚ))).trans upper

  have small_charged {z : ℕ} (pr : z.Prime) (large : 3<z)
      (div : 3∣z+1) (ne : z≠5) : prize z≤9/8 := by
    by_cases lo : z<17
    · have : ∀ i∈Finset.range 17, i.Prime → 3 < i → 3∣i+1 → i≠5 → prize i≤9/8 := by
        dsimp only [prize, exactCap, tight, B]
        decide +kernel
      exact this z (Finset.mem_range.mpr lo) pr large div ne
    · exact (weights pr.two_le).2.trans (le_trans (B_anti (by decide : 2≤17) (by omega)) (by decide +kernel))

  refine ⟨prize, @weights, @step, @small_charged, ?_, ?_, ?_⟩ <;>
    dsimp only [prize, exactCap, tight, B] <;> decide +kernel

private theorem mersenne_exponent {z : ℕ}
    (leaf : ∃ i j:ℕ, z+1=2^i*3^j) (no : ¬3∣z+1) : ∃ i:ℕ, z+1=2^i := by
  obtain ⟨i,j,h⟩ := leaf
  cases j with
  | zero => exact ⟨i,by simpa using h⟩
  | succ j => exact False.elim (no (by rw [h,pow_succ]; exact dvd_mul_of_dvd_right (dvd_mul_left ..) _))

set_option maxRecDepth 16000 in
private theorem small_mersenne {z : ℕ} (pr : z.Prime) (lo : 3<z) (no7 : z≠7)
    (exp : ∃ i:ℕ,z+1=2^i) : z=31 ∨ z=127 ∨ 8191≤z := by
  by_cases high : 8191≤z
  · exact Or.inr (Or.inr high)
  obtain ⟨i,hi⟩ := exp
  have bound : i<13 := by
    by_contra! greater
    have h := Nat.pow_le_pow_right (by decide : 0<2) greater
    norm_num at h
    omega
  have cert : ∀ e∈Finset.range 13,
      (2^e-1).Prime → 3<2^e-1 → 2^e-1≠7 → 2^e-1=31 ∨ 2^e-1=127 := by decide +kernel
  have eq : 2^i-1=z := by omega
  have choice := cert i (Finset.mem_range.mpr bound)
  rw [eq] at choice
  rcases choice pr lo no7 with h|h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

theorem three_charged_leaves {X a b : ℕ} {U : Finset ℕ}
    (pr : ∀ z∈U,z.Prime ∧ 3<z ∧ z≠7)
    (balance : X*(∏ z∈U,(z+1))=2^a*3^b*(∏ z∈U,z))
    (gain : (159/100 : ℚ)<∏z∈U,(1+1/(z:ℚ))) :
    ∃ L ⊆ U, (∀ z∈L,∃ i j:ℕ,z+1=2^i*3^j) ∧ 3≤(L.filter (fun z=>3∣z+1)).card := by
  obtain ⟨prize, weights, step, small_charged, v5, v31, v127⟩ := exists_weights
  let B (c : ℕ) : ℚ := ((c:ℚ)+1)/((c:ℚ)-1)
  have charged_product (A : Finset ℕ) (cap : A.card≤2)
      (valid : ∀ z∈A, z.Prime ∧ 3<z ∧ 3∣z+1) :
      (∏ z∈A,prize z) ≤ prize 5 * (9/8) := by
    have except (W : Finset ℕ) (sub : W⊆A) (no : 5∉W) :
        (∏ z∈W,prize z) ≤ (9/8:ℚ)^W.card := by
      rw [← Finset.prod_const]
      apply Finset.prod_le_prod
      · intro z hz
        exact (show 0≤1+1/(z:ℚ) by positivity).trans (weights (valid z (sub hz)).1.two_le).1
      · intro z hz
        obtain ⟨pr, hi, div⟩ := valid z (sub hz)
        exact small_charged pr hi div (fun eq => no (eq ▸ hz))
    by_cases five : 5 ∈ A
    · have count : (A.erase 5).card≤1 := by
        rw [Finset.card_erase_of_mem five]; omega
      have up := except (A.erase 5) (Finset.erase_subset ..) (by simp)
      have one : (9/8:ℚ)^(A.erase 5).card≤9/8 := by
        simpa only [pow_one] using (pow_le_pow_right₀ (by norm_num : (1:ℚ)≤9/8) count)
      rw [← Finset.mul_prod_erase A _ five]
      exact mul_le_mul_of_nonneg_left (up.trans one) (by rw [v5]; norm_num)
    · exact (except A (fun _ h => h) five).trans
        ((pow_le_pow_right₀ (by norm_num : (1:ℚ)≤9/8) cap).trans (by rw [v5]; norm_num))

  have tail_product (T : Finset ℕ) (big : ∀ z∈T,8191≤z)
      (exp : ∀ z∈T,∃ i:ℕ,z+1=2^i) : (∏ z∈T,prize z)≤2048/2047 := by
    have spread (x : ℕ) (hx : x∈T) (y : ℕ) (hy : y∈T) (hxy : x<y) : 2*x+1≤y := by
      obtain ⟨i,hi⟩ := exp x hx
      obtain ⟨j,hj⟩ := exp y hy
      have lt : i<j := by
        by_contra! no
        have h := Nat.pow_le_pow_right (by decide : 0<2) no
        omega
      have h := Nat.pow_le_pow_right (by decide : 0<2) (show i+1≤j by omega)
      rw [pow_succ] at h
      omega
    have cap := tail_bound T.card T 8191 rfl (by decide) big spread
    have cmp : (∏ z∈T,prize z)≤∏ z∈T,B z := by
      apply Finset.prod_le_prod
      · intro z hz
        have low := big z hz
        exact (show 0≤1+1/(z:ℚ) by positivity).trans (weights (by omega : 2≤z)).1
      · intro z hz
        have low := big z hz
        exact (weights (by omega : 2≤z)).2
    exact cmp.trans (le_trans cap (by norm_num))

  have two_leaves_upper (L : Finset ℕ)
      (valid : ∀ z∈L,z.Prime ∧ 3<z ∧ z≠7)
      (leaf : ∀ z∈L,∃ i j:ℕ,z+1=2^i*3^j)
      (count : (L.filter (fun z=>3∣z+1)).card≤2) :
      (∏ z∈L,prize z) < 159/100 := by
    let A := L.filter (fun z=>3∣z+1)
    let M := L.filter (fun z=>¬3∣z+1)
    let T := M.filter (fun z=>8191≤z)
    let C := M.filter (fun z=>¬8191≤z)
    have a := charged_product A count (by
      intro z hz; obtain ⟨hL,hd⟩ := Finset.mem_filter.mp hz
      exact ⟨(valid z hL).1,(valid z hL).2.1,hd⟩)
    have exponent (z : ℕ) (hz : z∈M) := mersenne_exponent (leaf z (Finset.mem_filter.mp hz).1) (Finset.mem_filter.mp hz).2
    have t := tail_product T (fun z hz => (Finset.mem_filter.mp hz).2)
      (fun z hz => exponent z (Finset.mem_filter.mp hz).1)
    have csub : C⊆({31,127}:Finset ℕ) := by
      intro z hz
      obtain ⟨hm,hsmall⟩ := Finset.mem_filter.mp hz
      obtain ⟨prime,large,no7⟩ := valid z (Finset.mem_filter.mp hm).1
      rcases small_mersenne prime large no7 (exponent z hm) with rfl | rfl | h
      · decide
      · decide
      · exact False.elim (hsmall h)
    have c : (∏ z∈C,prize z) ≤ (∏ z∈({31,127}:Finset ℕ),prize z) := by
      apply Finset.prod_le_prod_of_subset_of_one_le csub
      · intro z hz
        have h := csub hz
        simp only [Finset.mem_insert,Finset.mem_singleton] at h
        rcases h with rfl|rfl <;> norm_num [v31,v127]
      · intro z hz _
        simp only [Finset.mem_insert,Finset.mem_singleton] at hz
        rcases hz with rfl|rfl <;> norm_num [v31,v127]
    have pos (I : Finset ℕ) (s : I⊆L) : 0≤∏ z∈I,prize z := by
      apply Finset.prod_nonneg
      intro z hz
      exact (show 0≤1+1/(z:ℚ) by positivity).trans (weights (valid z (s hz)).1.two_le).1
    have cm : (∏ z∈T,prize z)*(∏ z∈C,prize z)≤(2048/2047:ℚ)*(∏ z∈({31,127}:Finset ℕ),prize z) :=
      mul_le_mul t c (pos C (fun _ hz => (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).1)) (by norm_num)
    have am := mul_le_mul a cm (mul_nonneg (pos T (fun _ hz => (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).1))
      (pos C (fun _ hz => (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).1))) (by rw [v5]; norm_num)
    have splitM : (∏ z∈T,prize z)*(∏ z∈C,prize z)=∏z∈M,prize z :=
      Finset.prod_filter_mul_prod_filter_not M _ _
    have splitL : (∏ z∈A,prize z)*(∏ z∈M,prize z)=∏z∈L,prize z :=
      Finset.prod_filter_mul_prod_filter_not L _ _
    rw [splitM,splitL] at am
    exact lt_of_le_of_lt am (by norm_num [Finset.prod_insert,v5,v31,v127])
  obtain ⟨L, included, terms, bound⟩ :=
    ResidualForest.weighted (fun z hz => ⟨(pr z hz).1,(pr z hz).2.1⟩) balance
      prize (fun z hz => weights (pr z hz).1.two_le)
      (fun p hp _ _ hc _ special => step (pr p hp).1 hc special)
  refine ⟨L,included,terms,?_⟩
  by_contra! few
  have upper := two_leaves_upper L (fun z hz => pr z (included hz)) terms (by omega)
  exact (lt_irrefl (159/100 : ℚ)) ((gain.trans_le bound).trans upper)

end FifthPrizes

/- If a semiprime branch has no residual source prime in class two modulo
three, the two marked primes must share one cyclotomic block. -/

namespace SharedBlock

theorem one_residue_of_all_prime_factors {M n : ℕ} (hM : 1 < M) (hn : n ≠ 0)
    (h : ∀ r : ℕ, r.Prime → r ∣ n → r % M = 1) : n % M = 1 := by
  have prod (L : List ℕ) (hL : ∀ r ∈ L, r % M = 1) : L.prod % M = 1 := by
    induction L with
    | nil => exact Nat.mod_eq_of_lt hM
    | cons a L ih =>
      have ha := hL a (by simp)
      have htail := ih (fun r hr => hL r (by simp [hr]))
      rw [List.prod_cons, Nat.mul_mod, ha, htail, one_mul, Nat.mod_eq_of_lt hM]
  have hf := prod n.primeFactorsList (fun r hr =>
    h r (Nat.prime_of_mem_primeFactorsList hr) (Nat.dvd_of_mem_primeFactorsList hr))
  rwa [Nat.prod_primeFactorsList hn] at hf

theorem both_or_neither {K p q : ℕ} (hK : K % 24 = 19) (hpmod : p % 3 = 2)
    (hpp : ¬p ^ 2 ∣ K) (ordinary : ∀ r : ℕ, r.Prime → r ∣ K → r ≠ p → r ≠ q → r % 3 = 1)
    (hpK : p ∣ K) : q ∣ K := by
  by_contra hqK
  obtain ⟨m, hm⟩ := hpK
  have hmn : m ≠ 0 := by rintro rfl; simp_all
  have hpm : ¬p ∣ m := by
    intro h
    apply hpp
    rw [hm, pow_two]
    exact Nat.mul_dvd_mul_left _ h
  have hm3 := one_residue_of_all_prime_factors (by decide : 1 < 3) hmn (fun r hr hd => by
    have hrK : r ∣ K := hm ▸ dvd_mul_of_dvd_right hd p
    exact ordinary r hr hrK (fun eq => hpm (eq ▸ hd)) (fun eq => hqK (eq ▸ hrK)))
  have hK3 : K % 3 = 1 := by omega
  rw [hm, Nat.mul_mod, hpmod, hm3] at hK3
  norm_num at hK3

/-- The other blocks each have their own prime in residue class nineteen.
In the semiprime case the indexing family consists of the three blocks. -/
theorem shared_and_other_blocks {ι : Type*} {F : ι → ℕ} {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpmod : p % 3 = 2)
    (res : ∀ i, F i % 24 = 19) (sq : ∀ i, ¬p ^ 2 ∣ F i)
    (cop : ∀ i j, i ≠ j → (F i).Coprime (F j)) (occurs : ∃ i, p ∣ F i)
    (classes : ∀ i r, r.Prime → r ∣ F i → r % 24 = 1 ∨ r % 24 = 11 ∨ r % 24 = 17 ∨ r % 24 = 19)
    (ordinary : ∀ i r, r.Prime → r ∣ F i → r ≠ p → r ≠ q → r % 3 = 1) :
    ∃ i, p ∣ F i ∧ q ∣ F i ∧ ∀ j, j ≠ i → ∃ r : ℕ, r.Prime ∧ r ∣ F j ∧ r % 24 = 19 := by
  obtain ⟨i, hpi⟩ := occurs
  have hqi := both_or_neither (res i) hpmod (sq i) (ordinary i) hpi
  refine ⟨i, hpi, hqi, ?_⟩
  intro j hji
  have absent {r : ℕ} (hr : r.Prime) (hi : r ∣ F i) : ¬ r ∣ F j := by
    intro hj
    have h := Nat.dvd_gcd hj hi
    rw [show (F j).gcd (F i) = 1 from cop j i hji] at h
    exact hr.not_dvd_one h
  by_contra! none
  have h0 : F j ≠ 0 := by have := res j; rintro hz; simp_all
  have h1 := one_residue_of_all_prime_factors (by decide : 1 < 24) h0 (fun r hr hd => by
    have hrp : r ≠ p := fun eq => absent hp hpi (eq ▸ hd)
    have hrq : r ≠ q := fun eq => absent hq hqi (eq ▸ hd)
    have good := ordinary j r hr hd hrp hrq
    have cls := classes j r hr hd
    have no := none r hr hd
    omega)
  have := res j
  omega

/-- The normalized source itself supplies the four residue classes, the
pairwise coprimality of the blocks, and the occurrence of the first mark. -/
theorem from_normalized_source {ι : Type*} [Fintype ι] {F : ι → ℕ} {d p q s : ℕ}
    (hd : 13 ≤ d) (hod : Odd d) (support : ∀ a : ℕ, a.Prime → a ∣ d → a % 3 = 1)
    (hp : p.Prime) (hq : q.Prime) (hpmod : p % 24 = 11)
    (src : 2 ^ d + 1 = 3 * (p * q) * s) (total : ∏ i, F i = (2 ^ d + 1) / 3)
    (sf : Squarefree (p * q * s)) (res : ∀ i, F i % 24 = 19)
    (ordinary : ∀ r : ℕ, r.Prime → r ∣ s → r % 3 = 1) :
    ∃ i, p ∣ F i ∧ q ∣ F i ∧ ∀ j, j ≠ i → ∃ r : ℕ, r.Prime ∧ r ∣ F j ∧ r % 24 = 19 := by
  classical
  have normed : (2 ^ d + 1) / 3 = p * q * s := by rw [src, Nat.mul_assoc]; simp
  have product := total.trans normed
  have factors (i : ι) : F i ∣ p * q * s := by
    rw [← product]
    exact Finset.dvd_prod_of_mem F (Finset.mem_univ i)
  apply shared_and_other_blocks hp hq (by omega) res
  · intro i hsquare
    exact Nat.squarefree_iff_prime_squarefree.mp sf p hp
      ((by simpa only [pow_two] using hsquare : p * p ∣ F i).trans (factors i))
  · intro i j hne
    have hdiv := Finset.prod_dvd_prod_of_subset ({i, j} : Finset ι) Finset.univ F (Finset.subset_univ _)
    rw [Finset.prod_pair hne, product] at hdiv
    exact Nat.coprime_of_squarefree_mul (Squarefree.squarefree_of_dvd hdiv sf)
  · have hpD : p ∣ ∏ i, F i := product ▸ dvd_mul_of_dvd_left (dvd_mul_right p q) s
    obtain ⟨i, _, hi⟩ := (hp.prime.dvd_finsetProd_iff F).mp hpD
    exact ⟨i, hi⟩
  · intro i r hr hrF
    apply OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R2_H4_R1.BinarySource.source_classes hd hod support
    rw [normed]
    exact Nat.mem_primeFactors.mpr ⟨hr, hrF.trans (factors i), sf.ne_zero⟩
  · intro i r hr hrF hnep hneq
    rcases hr.dvd_mul.mp (hrF.trans (factors i)) with h | h
    · rcases hr.dvd_mul.mp h with h | h
      · exact False.elim (hnep ((Nat.prime_dvd_prime_iff_eq hr hp).mp h))
      · exact False.elim (hneq ((Nat.prime_dvd_prime_iff_eq hr hq).mp h))
    · exact ordinary r hr h

end SharedBlock

namespace FifthRootBudget
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R2_H4_R1

theorem source_support {s v w a b : ℕ} {U : Finset ℕ}
    (pr : ∀ z ∈ U, z.Prime ∧ 3 < z) (res : s%24=1)
    (bal : s*v*w*(∏ z ∈ U, (z+1)) = 2^a*3^b*(∏ z ∈ U,z)) :
    Squarefree s ∧ s.primeFactors ⊆ U := by
  have primeU (z) (hz : z∈U) : z.Prime ∧ z≠2 :=
    ⟨(pr z hz).1, by have := (pr z hz).2; omega⟩
  have base (r : ℕ) (hr : r.Prime) (h : r∣2^a*3^b) : r∈({2,3}:Finset ℕ) := by
    rcases hr.dvd_mul.mp h with h|h
    · simp [(Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h)]
    · simp [(Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp (hr.dvd_of_dvd_pow h)]
  have E : (2^0+1)*(s*v*w)*(∏ z ∈ U,(z+1)) =
      2^(0+1)*(2^a*3^b)*(∏ z ∈ U,z) := by linear_combination 2*bal
  have big {r : ℕ} (hp : r.Prime) (dv : r∣s) : 3<r := by
    have two := hp.two_le
    by_contra! small
    interval_cases r <;> omega
  have divides {x : ℕ} (dv : x∣s) : x∣(2^0+1)*(s*v*w)*(∏ z ∈ U,(z+1)) :=
    (((dv.mul_right v).mul_right w).mul_left _).mul_right _
  constructor
  · apply Nat.squarefree_iff_prime_squarefree.mpr
    intro r hr square
    have hi := big hr ((dvd_mul_right r r).trans square)
    exact S_sq primeU base E hr (by omega) (by simp; omega) (divides square)
  · intro r mem
    obtain ⟨hr,dv,_⟩ := Nat.mem_primeFactors.mp mem
    have hi := big hr dv
    exact S_mem primeU base E hr (by omega) (by simp; omega) (divides dv)

/-- A terminal prime that consumes exactly one factor of three cannot also
be a prime from the binary source. -/
theorem leaf_one_not_seed {d p q s z : ℕ}
    (hd : 32≤d) (odd : Odd d) (good : ∀ t : ℕ, t.Prime → t∣d → t%3=1)
    (seed : 2^d+1=3*(p*q)*s) (hm : z∈s.primeFactors)
    (shape : ∃ i j : ℕ, z+1=2^i*3^j)
    (cost : (z+1).factorization 3=1) : False := by
  have hp := Nat.prime_of_mem_primeFactors hm
  have dv := Nat.dvd_of_mem_primeFactors hm
  have normalized : (2^d+1)/3=(p*q)*s := by
    rw [seed,Nat.mul_assoc]; omega
  have mem : z∈((2^d+1)/3).primeFactors := by
    apply Nat.mem_primeFactors.mpr
    refine ⟨hp,normalized ▸ dv.mul_left _,?_⟩
    have := BinarySource.residue_source (by omega : 13≤d) odd good
    omega
  have classes := BinarySource.source_classes (by omega : 13≤d) odd good mem
  obtain ⟨i,j,h⟩ := shape
  have no3 : ¬ 3 ∣ 2^i := fun v => (by decide : ¬3∣2) (Nat.prime_three.dvd_of_dvd_pow v)
  rw [h,Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd no3,Nat.factorization_pow_self Nat.prime_three,
    zero_add] at cost
  subst j
  by_cases bound : i<3
  · interval_cases i <;> norm_num at h
    all_goals first | omega | skip
    have eq : z=11 := by omega
    subst z
    have src : 11 ∣ 2^d+1 := seed ▸ dv.mul_left _
    have := FifthSourceBounds.source_gt_300 hp (Or.inl (by decide)) good src
    omega
  · have bound' : 3 ≤ i := by omega
    have eight : (8:ℕ) ∣ 2^i := pow_dvd_pow (2:ℕ) bound'
    have div : 8∣z+1 := h ▸ (eight.trans (dvd_mul_right _ _))
    omega

private theorem residue_product (S : Finset ℕ) (unit : ∀ z∈S, z%3=1 ∨ z%3=2) :
    (∏ z∈S,z) ≡ 2^(S.filter (fun z => z%3=2)).card [MOD 3] := by
  induction S using Finset.induction_on with
  | empty => simp; rfl
  | @insert r S off ih =>
    have rest := ih (fun z hz => unit z (mem_insert_of_mem hz))
    have ex : r∉S.filter (fun z => z%3=2) := fun h => off (mem_filter.mp h).1
    rw [prod_insert off]
    rcases unit r (mem_insert_self ..) with a|a
    · have no : ¬r%3=2 := by omega
      simpa [filter_insert,no] using (show r ≡ 1 [MOD 3] from a).mul rest
    · simpa [filter_insert,a,ex,pow_succ,Nat.mul_comm] using
        (show r ≡ 2 [MOD 3] from a).mul rest

theorem bad_roots_card_ne_one {s : ℕ} (sf : Squarefree s) (res : s%24=1) :
    (s.primeFactors.filter (fun z => z%3=2)).card ≠ 1 := by
  have eq := residue_product s.primeFactors (fun r hr => by
    have dn := Nat.dvd_of_mem_primeFactors hr
    have no : ¬3∣r := fun h => by have := h.trans dn; omega
    omega)
  rw [Nat.prod_primeFactors_of_squarefree sf] at eq
  intro one
  rw [one,pow_one] at eq
  change s%3=2 at eq
  omega

/-- Each ternary terminal and each residue-two source prime needs a factor
of three. A vertex in both sets needs two separate factors. -/
theorem source_cost {d p q s v w : ℕ} {U L : Finset ℕ}
    (hd : 32≤d) (odd : Odd d) (good : ∀ t : ℕ, t.Prime → t∣d → t%3=1)
    (seed : 2^d+1=3*(p*q)*s) (left : p+1=12*v) (right : q+1=6*w)
    (sr : s%24=1) (pr : ∀ z∈U,z.Prime ∧ 3<z)
    (bal : s*v*w*(∏ z∈U,(z+1))=2^(d-15)*3^5*(∏ z∈U,z))
    (sub : L ⊆ U) (shape : ∀ z∈L, ∃ i j : ℕ, z+1=2^i*3^j) :
    v.factorization 3 + w.factorization 3 +
      (L.filter (fun z => 3∣z+1)).card +
      (s.primeFactors.filter (fun z => z%3=2)).card ≤ 5 := by
  let A := L.filter (fun z => 3∣z+1)
  let B := s.primeFactors.filter (fun z => z%3=2)
  have support := source_support pr sr bal
  have first (z) (h : z∈A) : 1≤(z+1).factorization 3 :=
    Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero _) (mem_filter.mp h).2
  have second (z) (h : z∈B) : 1≤(z+1).factorization 3 := by
    have := (mem_filter.mp h).2
    apply Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero _)
    omega
  have both (z) (a : z∈A) (b : z∈B) : 2≤(z+1).factorization 3 := by
    have low := first z a
    by_contra! hi
    exact leaf_one_not_seed hd odd good seed (mem_filter.mp b).1
      (shape z (mem_filter.mp a).1) (by omega)
  have cost := ResidualForest.two_subset_cost (fun z:ℕ => (z+1).factorization 3)
    ((filter_subset _ L).trans sub) ((filter_subset _ s.primeFactors).trans support.2)
    first second both
  change A.card+B.card ≤ ∑ z∈U,(z+1).factorization 3 at cost
  have ledger := ResidualForest.ternary_ledger pr bal
  have sn : s≠0 := by omega
  have vn : v≠0 := by omega
  have wn : w≠0 := by omega
  have no3 : ¬3∣s := by omega
  rw [Nat.factorization_mul (mul_ne_zero sn vn) wn,Finsupp.add_apply,
    Nat.factorization_mul sn vn,Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd no3] at ledger
  change v.factorization 3 + w.factorization 3 + A.card + B.card ≤ 5
  omega

theorem alternatives {d p q s v w : ℕ} {U : Finset ℕ}
    (hd : 32≤d) (odd : Odd d) (good : ∀ t : ℕ, t.Prime → t∣d → t%3=1)
    (pm : p%24=11) (qm : q%24=17) (diff : p≠q)
    (allow : ∀ z∈insert p (insert q U),z.Prime ∧ 3<z ∧ z∉({7,17,67,83,331,661}:Finset ℕ))
    (seed : 2^d+1=3*(p*q)*s) (left : p+1=12*v) (right : q+1=6*w)
    (sr : s%24=1) (bal : s*v*w*(∏ z∈U,(z+1))=2^(d-15)*3^5*(∏ z∈U,z)) :
    ((∀ r : ℕ, r.Prime → r∣s → r%3=1) ∧ v.factorization 3+w.factorization 3≤2 ∧
      (∃ C ⊆ U, (∀ z∈C, ∃ i j : ℕ, z+1=2^i*3^j) ∧ 3≤(C.filter (fun z=>3∣z+1)).card) ∧
      (∀ F : Fin 3 → ℕ, (∏ i,F i)=p*q*s → (∀ i,F i%24=19) →
        ∃ i, p∣F i ∧ q∣F i ∧ ∀ j, j≠i → ∃ r : ℕ, r.Prime ∧ r∣F j ∧ r%24=19)) ∨
    ((s.primeFactors.filter (fun z=>z%3=2)).card=2 ∧ ¬3∣v ∧ ¬3∣w ∧
      ∃ C : Finset ℕ, (∀ z, z∈C ↔ z∈U ∧ 3∣z+1 ∧ ∃ i j : ℕ, z+1=2^i*3^j) ∧ C.card=3) := by
  have pp := (allow p (mem_insert_self ..)).1
  have qp := (allow q (mem_insert_of_mem (mem_insert_self ..))).1
  have loc (z) (hz : z∈U) := allow z (mem_insert_of_mem (mem_insert_of_mem hz))
  have pr (z) (hz : z∈U) : z.Prime ∧ 3<z := ⟨(loc z hz).1,(loc z hz).2.1⟩
  have forLeaf (z) (hz : z∈U) : z.Prime ∧ 3<z ∧ z≠7 := by
    refine ⟨(pr z hz).1,(pr z hz).2,?_⟩
    rintro rfl
    exact (loc 7 hz).2.2 (by decide)
  have hpb := FifthSourceBounds.source_gt_300 pp (Or.inl pm) good
    (seed ▸ (((dvd_mul_right p q).mul_left 3).mul_right s))
  have hqb := FifthSourceBounds.source_gt_300 qp (Or.inr qm) good
    (seed ▸ (((dvd_mul_left q p).mul_left 3).mul_right s))
  have gain := FifthGain.residual_gain_gt hd hpb hqb (fun z hz => (pr z hz).1.pos)
    seed left right bal
  obtain ⟨L,sub,shape,need⟩ := FifthPrizes.three_charged_leaves forLeaf bal gain
  have budget := source_cost hd odd good seed left right sr pr bal sub shape
  have sf := (source_support pr sr bal).1
  let B := s.primeFactors.filter (fun z=>z%3=2)
  change _ + B.card ≤ 5 at budget
  by_cases none : B.card=0
  · have ordinary (r : ℕ) (hr : r.Prime) (h : r∣s) : r%3=1 := by
      have off : r∉B := by rw [card_eq_zero.mp none]; simp
      have mem : r∈s.primeFactors := Nat.mem_primeFactors.mpr ⟨hr,h,sf.ne_zero⟩
      have notTwo : r%3≠2 := fun two => off (mem_filter.mpr ⟨mem,two⟩)
      have notZero : ¬3∣r := fun div => by have := div.trans h; omega
      omega
    refine Or.inl ⟨ordinary,by omega,⟨L,sub,shape,need⟩,?_⟩
    intro F total res
    have pc : p.Coprime s := pp.coprime_iff_not_dvd.mpr (fun h => by have := ordinary p pp h; omega)
    have qc : q.Coprime s := qp.coprime_iff_not_dvd.mpr (fun h => by have := ordinary q qp h; omega)
    have square : Squarefree (p*q*s) :=
      (Nat.squarefree_mul (pc.mul_left qc)).mpr
        ⟨(Nat.squarefree_mul ((Nat.coprime_primes pp qp).mpr diff)).mpr
          ⟨pp.prime.squarefree,qp.prime.squarefree⟩,sf⟩
    apply SharedBlock.from_normalized_source (by omega : 13≤d) odd good pp qp pm seed _ square res ordinary
    exact total.trans (show (2^d+1)/3=p*q*s by rw [seed,Nat.mul_assoc]; simp).symm
  · have oddCount := bad_roots_card_ne_one sf sr
    change B.card≠1 at oddCount
    have two : B.card=2 := by omega
    have vn : v≠0 := by omega
    have wn : w≠0 := by omega
    refine Or.inr ⟨two,?_,?_,?_⟩
    · intro h
      have := Nat.prime_three.factorization_pos_of_dvd vn h
      omega
    · intro h
      have := Nat.prime_three.factorization_pos_of_dvd wn h
      omega
    · apply ResidualForest.all_charged sub shape need
      intro C csub cshape
      have cost := source_cost hd odd good seed left right sr pr bal csub cshape
      change (s.primeFactors.filter (fun z=>z%3=2)).card=2 at two
      omega

end FifthRootBudget

/-- Bound the exponent when every prime factor of the remaining binary source
is one modulo three. In a three-block factorization in class nineteen, the two
marked primes must occur together. -/
def H1 : Prop :=
  ∃ L : ℕ, ∀ d : ℕ, 32 ≤ d → Odd d → (∀ a : ℕ, a.Prime → a ∣ d → a%3=1) →
    ∀ (p q s v w : ℕ) (U : Finset ℕ),
    p%24=11 → q%24=17 → p≠q → p∉U → q∉U →
    (∀ z ∈ insert p (insert q U), z.Prime ∧ 3<z ∧ z∉({7,17,67,83,331,661}:Finset ℕ)) →
    2^d+1=3*(p*q)*s → p+1=12*v → q+1=6*w →
    s%24=1 → v%2=1 → w%4=3 →
    (s.primeFactors.filter (fun z => z%24≠1)).card +
      (s.primeFactors.filter (fun z => z%72∈({17,35,59,65}:Finset ℕ))).card≤5 →
    (∀ Q : Finset ℕ, (∀ l ∈ Q, l.Prime ∧ 3<l ∧ l∣s*v*w) →
      (∀ l ∈ Q, ¬(l%3=1 ∧ l%8≠3 ∧ ∃ u k : ℕ, l<2^u ∧ 2^u<2*l ∧ 29*2^u≤32*l ∧ k.Prime ∧ Odd k ∧
        5≤k ∧ 2^k-1∈U ∧ 2^u≤(2^u-l)*2^k ∧ (2^u-l)*2^k≤3*2^u)) → Q.card≤5) →
    s*v*w*(∏ z ∈ U,(z+1))=2^(d-15)*3^5*(∏ z ∈ U,z) →
    (∀ r : ℕ, r.Prime → r ∣ s → r % 3 = 1) →
    v.factorization 3 + w.factorization 3 ≤ 2 →
    (∃ C ⊆ U, (∀ z ∈ C, ∃ i j : ℕ, z+1 = 2^i*3^j) ∧
      3 ≤ (C.filter (fun z => 3 ∣ z+1)).card) →
    (∀ F : Fin 3 → ℕ, (∏ i, F i) = p*q*s → (∀ i, F i % 24 = 19) →
      ∃ i, p ∣ F i ∧ q ∣ F i ∧ ∀ j, j ≠ i → ∃ r : ℕ, r.Prime ∧ r ∣ F j ∧ r % 24 = 19) →
    d ≤ L

/-- Bound the exponent when exactly two prime factors of the remaining binary
source are two modulo three. Exactly three distinct smooth leaves then have
shifts divisible by three. -/
def H2 : Prop :=
  ∃ L : ℕ, ∀ d : ℕ, 32 ≤ d → Odd d → (∀ a : ℕ, a.Prime → a ∣ d → a%3=1) →
    ∀ (p q s v w : ℕ) (U : Finset ℕ),
    p%24=11 → q%24=17 → p≠q → p∉U → q∉U →
    (∀ z ∈ insert p (insert q U), z.Prime ∧ 3<z ∧ z∉({7,17,67,83,331,661}:Finset ℕ)) →
    2^d+1=3*(p*q)*s → p+1=12*v → q+1=6*w →
    s%24=1 → v%2=1 → w%4=3 →
    (s.primeFactors.filter (fun z => z%24≠1)).card +
      (s.primeFactors.filter (fun z => z%72∈({17,35,59,65}:Finset ℕ))).card≤5 →
    (∀ Q : Finset ℕ, (∀ l ∈ Q, l.Prime ∧ 3<l ∧ l∣s*v*w) →
      (∀ l ∈ Q, ¬(l%3=1 ∧ l%8≠3 ∧ ∃ u k : ℕ, l<2^u ∧ 2^u<2*l ∧ 29*2^u≤32*l ∧ k.Prime ∧ Odd k ∧
        5≤k ∧ 2^k-1∈U ∧ 2^u≤(2^u-l)*2^k ∧ (2^u-l)*2^k≤3*2^u)) → Q.card≤5) →
    s*v*w*(∏ z ∈ U,(z+1))=2^(d-15)*3^5*(∏ z ∈ U,z) →
    (s.primeFactors.filter (fun z => z % 3 = 2)).card = 2 →
    ¬3 ∣ v → ¬3 ∣ w →
    (∃ C : Finset ℕ, (∀ z, z ∈ C ↔ z ∈ U ∧ 3 ∣ z+1 ∧ ∃ i j : ℕ, z+1 = 2^i*3^j) ∧
      C.card = 3) →
    d ≤ L

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R2_H4_R1.H2 := by
  rintro ⟨B₁, first⟩ ⟨B₂, second⟩
  refine ⟨max B₁ B₂, ?_⟩
  intro d hd odd factors p q s v w U pmod qmod diff pmiss qmiss allow seed left right
    sres vres wres weights window bal
  rcases FifthRootBudget.alternatives hd odd factors pmod qmod diff allow seed left right sres bal with
    ⟨ordinary, cost, leaves, blocks⟩ | ⟨two, vfree, wfree, leaves⟩
  · exact (first d hd odd factors p q s v w U pmod qmod diff pmiss qmiss allow seed left right
      sres vres wres weights window bal ordinary cost leaves blocks).trans (le_max_left ..)
  · exact (second d hd odd factors p q s v w U pmod qmod diff pmiss qmiss allow seed left right
      sres vres wres weights window bal two vfree wfree leaves).trans (le_max_right ..)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R2_H4_R1_H2_R1
