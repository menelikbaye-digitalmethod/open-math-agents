import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R2

/-!
# Sieve for the repeated odd prime on the 3,5,7,13 core

Credit: @strantalis for the injective terminal-prime argument, and @adammcarter
for the unitary product identity. If 13 is simple, the four forced simple
components already contribute 128/65. The strict residual budget excludes
every additional simple prime below 65 and the coexistence of 103 with 127.
When the repeated prime is at least 65, an ordinary supplier of 13 is either
103 or at least 1663. Using both possibilities in the prime forest excludes
all repeated primes above 1023, and finite rational certificates exclude 127
more primes below that cutoff. If 13 is repeated, its exponent is at least
three because the power of two already supplies 5. A separate certificate
excludes this case. Both residual steps concern explicit small ranges.
-/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R2_H1_R1
open Finset
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul prod_primeFactors_pow_self)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 128000000 in
private theorem classify_large {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (r : (∀ q, q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=z)) (b : ({3,5,7,13} : Finset ℕ)⊆n.primeFactors) (a : 24≤n.factorization 2)
    (m : n.factorization 2%4=2) (lo : 65≤z) : z∈([71, 79, 83, 97, 103, 131, 137, 139, 157, 173, 197, 199, 211, 227, 229, 263, 271, 281, 293, 307, 331, 337, 367, 379, 439, 547, 577]:List ℕ) := by
  classical

  let UniqueCore (n z : ℕ) := ∀ q, q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=z

  have simple_exp {n z q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (rep : UniqueCore n z)
      (mem : q∈n.primeFactors) (h2 : q≠2) (hz : q≠z) : n.factorization q=1 := by
    have prime := Nat.prime_of_mem_primeFactors mem
    have pos := prime.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors mem)
    by_contra h
    exact hz ((rep q).mp ⟨prime,h2,(prime.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩)

  have simple_div {n z q d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (rep : UniqueCore n z)
      (mem : q∈n.primeFactors) (h2 : q≠2) (hz : q≠z) (cop : d.Coprime 2) (hd : d∣q+1) : d∣n := by
    apply cop.dvd_of_dvd_mul_left
    rw [←prod_eq_two_mul hn]
    apply Dvd.dvd.trans _ (Finset.dvd_prod_of_mem (fun i => 1+i^n.factorization i) mem)
    simpa [simple_exp hn rep mem h2 hz,add_comm] using hd

  have unique_residue {n z P : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hz : 7≤z)
      (rep : UniqueCore n z) (mP : P∈n.primeFactors) (bP : 3<P) (diff : P≠z) (modP : P%3=2) :
      ∀ r∈n.primeFactors, 3<r → r≠z → r≠P → r%3=1 := by
    intro r mr br dr ne
    have prime := Nat.prime_of_mem_primeFactors mr
    have not3 : ¬3∣r := fun h => (by omega : r≠3) ((prime.dvd_iff_eq (by decide : 3≠1)).mp h)
    by_contra h
    let f := fun i => 1+i^n.factorization i
    have one : 3∣f r := by dsimp [f]; rw [simple_exp hn rep mr (by omega) dr,pow_one]; omega
    have two : 3∣f P := by dsimp [f]; rw [simple_exp hn rep mP (by omega) diff,pow_one]; omega
    have both := Finset.prod_dvd_prod_of_subset {r,P} n.primeFactors f
      (by intro i hi; simp only [mem_insert,mem_singleton] at hi; rcases hi with rfl|rfl <;> assumption)
    have d : 9∣2*n := by
      rw [←prod_eq_two_mul hn]; apply (mul_dvd_mul one two).trans
      simpa [f,ne] using both
    have sq : 3^2∣n := (by decide : Nat.Coprime 9 2).dvd_of_dvd_mul_left d
    exact (by omega : 3≠z) ((rep 3).mp ⟨Nat.prime_three,by decide,sq⟩)

  let coreGain (p : ℕ) : ℚ := ((p:ℚ)+1)/p

  let base : Finset ℕ := {3,5,7,13}

  have budget {n z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
      (rep : UniqueCore n z) (hz : 11≤z) (nz13 : z≠13)
      (base_mem : base⊆n.primeFactors) (S : Finset ℕ) (sub : S⊆n.primeFactors)
      (no2 : 2∉S) (noz : z∉S) (disj : Disjoint base S) :
      (∏ q∈S,coreGain q) < 65/64 := by
    classical
    let f (q : ℕ) : ℚ := (1+(q:ℚ)^n.factorization q)/(q:ℚ)^n.factorization q
    have nz := hn.2.ne'
    have one {q : ℕ} (mem : q∈n.primeFactors) : 1<f q := by
      have pos : (0:ℚ)<q := by exact_mod_cast (Nat.prime_of_mem_primeFactors mem).pos
      apply (lt_div_iff₀ (pow_pos pos _)).mpr
      linarith
    have exact_prod : ∏ q∈n.primeFactors,f q = 2 := by
      have pr : ∏ q∈n.primeFactors,(1+(q:ℚ)^n.factorization q)=2*n := by exact_mod_cast prod_eq_two_mul hn
      have pd : ∏ q∈n.primeFactors,(q:ℚ)^n.factorization q=n := by exact_mod_cast prod_primeFactors_pow_self nz
      simp only [f,prod_div_distrib,pr,pd]
      field_simp
    have mz : z∈n.primeFactors := by
      obtain ⟨p,_,sq⟩ := (rep z).mpr rfl
      exact Nat.mem_primeFactors.mpr ⟨p,(dvd_pow_self z (by decide : 2≠0)).trans sq,nz⟩
    have bs : base∪S⊆n.primeFactors := union_subset base_mem sub
    have znb : z∉base := by simp [base]; omega
    have zm : z∉base∪S := by simp [znb,noz]
    have m2 : 2∉base∪S := by simp [base,no2]
    have spec {q : ℕ} (mem : q∈base∪S) : f q=coreGain q := by
      have exp := simple_exp hn rep (bs mem) (fun h => m2 (h ▸ mem)) (fun h => zm (h ▸ mem))
      simp [f,coreGain,exp,add_comm]
    have lim : (∏ q∈insert z (base∪S),f q)≤2 := by
      rw [←exact_prod]
      exact prod_le_prod_of_subset_of_one_le (insert_subset mz bs)
        (fun q h => le_trans zero_le_one (one (insert_subset mz bs h)).le)
        (fun q h _ => (one h).le)
    have ppos : 0<∏ q∈base∪S,f q := prod_pos (fun q h => lt_trans zero_lt_one (one (bs h)))
    rw [prod_insert zm] at lim
    have strict := (lt_mul_of_one_lt_left ppos (one mz)).trans_le lim
    rw [prod_congr rfl (fun q h => spec h),prod_union disj] at strict
    have val : ∏ q∈base,coreGain q = 128/65 := by dsimp only [base,coreGain]; decide +kernel
    rw [val] at strict
    linarith

  have pair_gap {p q : ℕ} (hp : 0<p) (hq : 0<q) (b : coreGain p*coreGain q <65/64) :
      4160 < ((p:ℤ)-64)*(q-64) := by
    have ppos : (0:ℚ)<p := by exact_mod_cast hp
    have qpos : (0:ℚ)<q := by exact_mod_cast hq
    dsimp only [coreGain] at b; rw [div_mul_div_comm] at b
    have h := (div_lt_div_iff₀ (mul_pos ppos qpos) (by norm_num : (0:ℚ)<64)).mp b
    have strict : (4160:ℚ)<((p:ℚ)-64)*(q-64) := by nlinarith
    exact_mod_cast strict

  have small_missing {n z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
      (rep : UniqueCore n z) (hz : 11≤z) (nz13 : z≠13)
      (mem : base⊆n.primeFactors) {p : ℕ} (hp : p.Prime) (lo : p≤64)
      (p2 : p≠2) (pz : p≠z) (pb : p∉base) : ¬p∣n := by
    intro d
    have m := Nat.mem_primeFactors.mpr ⟨hp,d,hn.2.ne'⟩
    have hg := budget hn rep hz nz13 mem {p} (singleton_subset_iff.mpr m)
      (by simpa [eq_comm] using p2) (by simpa [eq_comm] using pz) (by simpa using pb)
    simp only [prod_singleton,coreGain] at hg
    have pos : (0:ℚ)<p := by exact_mod_cast hp.pos
    have cap : (p:ℚ)≤64 := by exact_mod_cast lo
    have h := (div_lt_div_iff₀ pos (by norm_num : (0:ℚ)<64)).mp hg
    linarith

  have collision {n a b q : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
      (ha : a∈n.primeFactors) (hb : b∈n.primeFactors) (ab : a≠b)
      (pq : q.Prime) (odd : q≠2)
      (da : q ∣ 1+a^n.factorization a) (db : q ∣ 1+b^n.factorization b) : q^2∣n := by
    let f := fun p => 1+p^n.factorization p
    have both := Finset.prod_dvd_prod_of_subset {a,b} n.primeFactors f
      (by intro z hz; simp only [mem_insert,mem_singleton] at hz; rcases hz with rfl|rfl <;> assumption)
    have div : q^2∣2*n := by
      rw [←prod_eq_two_mul unit,sq]
      apply (mul_dvd_mul da db).trans
      simpa [f,ab] using both
    exact ((Nat.coprime_primes pq Nat.prime_two).mpr odd).pow_left 2 |>.dvd_of_dvd_mul_left div

  have five_source {a : ℕ} (h : a%4=2) : 5∣1+2^a := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    have ex : a=4*(a/4)+2 := by omega
    push_cast
    nth_rw 1 [ex]
    rw [pow_add,pow_mul]
    rw [show (2:ZMod 5)^4=1 by decide,one_pow]
    decide

  have sieve : ∀ k : Fin 128, 1≤k.val →
      let p := 13*k.val-1
      p.Prime → p%3=1 → ¬5∣p+1 → ¬7∣p+1 → ¬169∣p+1 →
      ¬11∣p+1 → ¬17∣p+1 → ¬43∣p+1 → p=103 := by
    let test (k : ℕ) := let p := 13*k-1
      decide (p=103 ∨ ¬p.Prime ∨ p%3≠1 ∨ 5∣p+1 ∨ 7∣p+1 ∨ 169∣p+1 ∨ 11∣p+1 ∨ 17∣p+1 ∨ 43∣p+1)
    have all : (List.range 128).all test = true := by dsimp only [test]; decide +kernel
    intro k hk
    dsimp only
    intro hp hm h5 h7 h169 h11 h17 h43
    have h := List.all_eq_true.mp all k.val (List.mem_range.mpr k.isLt)
    simp only [test,decide_eq_true_eq] at h
    rcases h with yes|a|b|c|d|e|f|g|i
    · exact yes
    · exact (a hp).elim
    · exact (b hm).elim
    · exact (h5 c).elim
    · exact (h7 d).elim
    · exact (h169 e).elim
    · exact (h11 f).elim
    · exact (h17 g).elim
    · exact (h43 i).elim

  have supplier_gap {n z p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
      (rep : UniqueCore n z) (hz : 65≤z) (mem : base⊆n.primeFactors)
      (even2 : n.factorization 2%4=2) (m : p∈n.primeFactors) (p2 : p≠2) (pz : p≠z)
      (d : 13∣p+1) : p=103 ∨ 1663≤p := by
    by_contra! bad
    have big := Nat.le_of_dvd (by omega : 0<p+1) d
    have hp := Nat.prime_of_mem_primeFactors m
    have e := simple_exp hn rep m p2 pz
    have m5 : 5∈n.primeFactors := mem (by dsimp only [base]; decide)
    have m13 : 13∈n.primeFactors := mem (by dsimp only [base]; decide)
    have m2 : 2∈n.primeFactors := by
      rw [←Nat.support_factorization,Finsupp.mem_support_iff]; omega
    have e5 := simple_exp hn rep m5 (by first | decide | dsimp only [base]; decide) (by omega)
    have e13 := simple_exp hn rep m13 (by first | decide | dsimp only [base]; decide) (by omega)
    have neq13 : p≠13 := by rintro rfl; norm_num at d
    have excl {q a : ℕ} (prime : q.Prime) (qq : q≠2) (qz : q≠z) (ma : a∈n.primeFactors)
        (ne : a≠p) (src : q∣1+a^n.factorization a) : ¬q∣p+1 := by
      intro dv
      have both := collision hn ma m ne prime qq src (by simpa [e,add_comm] using dv)
      exact qz ((rep q).mp ⟨prime,qq,both⟩)
    have no3 := excl (by decide : Nat.Prime 3) (by first | decide | dsimp only [base]; decide) (by omega) m5 (by omega) (by rw [e5]; decide)
    have no5 := excl (by decide : Nat.Prime 5) (by first | decide | dsimp only [base]; decide) (by omega) m2 (by omega) (five_source even2)
    have no7 := excl (by decide : Nat.Prime 7) (by first | decide | dsimp only [base]; decide) (by omega) m13 (Ne.symm neq13) (by rw [e13]; decide)
    have no169 : ¬169∣p+1 := by
      intro dv
      have sq := simple_div hn rep m p2 pz (by decide : Nat.Coprime 169 2) dv
      have eq := (rep 13).mp ⟨by decide,by decide,sq⟩
      omega
    have notDv {q : ℕ} (pr : q.Prime) (q2 : q≠2) (odd : q.Coprime 2) (small : q≤64) (nb : q∉base) : ¬q∣p+1 :=
      fun dv => small_missing hn rep (by omega) (by omega) mem pr small q2 (by omega) nb
        (simple_div hn rep m p2 pz odd dv)
    have ne3 : ¬3∣p := fun h => (by omega : p≠3) ((hp.dvd_iff_eq (by decide : 3≠1)).mp h)
    have mod : p%3=1 := by omega
    obtain ⟨k,eq⟩ := d
    have eqp : 13*k-1=p := by omega
    have low : 1≤k := by omega
    have sk := sieve ⟨k,by omega⟩ low
    dsimp only at sk
    rw [eqp] at sk
    exact bad.1 (sk hp mod no5 no7 no169
      (notDv (by decide : Nat.Prime 11) (by first | decide | dsimp only [base]; decide) (by first | decide | dsimp only [base]; decide) (by first | decide | dsimp only [base]; decide) (by first | decide | dsimp only [base]; decide))
      (notDv (by decide : Nat.Prime 17) (by first | decide | dsimp only [base]; decide) (by first | decide | dsimp only [base]; decide) (by first | decide | dsimp only [base]; decide) (by first | decide | dsimp only [base]; decide))
      (notDv (by decide : Nat.Prime 43) (by first | decide | dsimp only [base]; decide) (by first | decide | dsimp only [base]; decide) (by first | decide | dsimp only [base]; decide) (by first | decide | dsimp only [base]; decide)))

  let baseline (p : ℕ) : ℚ := (p:ℚ)/(p-1)

  let keys : List ℕ := [5,7,13,103,127]

  let admissible (flag : Bool) (p : ℕ) : Prop :=
    (p=5 ∨ p%3=1) ∧ (p=5 ∨ p=7 ∨ p=13 ∨ 65≤p) ∧ ¬5∣p+1 ∧
    (7∣p+1 → p=13) ∧ (13∣p+1 → p=103 ∨ 1663≤p) ∧
    (if flag then p≠127 else p≠103)

  letI (flag : Bool) (p : ℕ) : Decidable (admissible flag p) := by dsimp only [admissible]; cases flag <;> infer_instance

  let continuation (flag : Bool) (p : ℕ) : ℚ := min (baseline p) (if p ∈ keys then
    let c : ℚ := if flag then (104/103)*(824/822) else 1664/1662
    if p=5 then 1 else if p=7 then (14/13)*c else if p=13 then c else
    if p=103 then 824/822 else if p=127 then 1016/1014 else baseline p
    else baseline p)

  let gridValue (k : ℕ) (x : ℕ × ℕ) := 2^(x.1+1)*k^x.2

  let weight (flag : Bool) (k : ℕ) (x : ℕ × ℕ) : ℚ :=
    let v := gridValue k x
    let p := v-1
    if k=1024 ∧ x.2≠0 then (v:ℚ)/(v-2) else
      if 7≤p ∧ p≠k ∧ p%3=1 ∧ admissible flag p ∧ (4096<p ∨ p.minFac=p) then
        ((p:ℚ)+1)/p * continuation flag p else 1

  have continuation_le (flag : Bool) (p : ℕ) : continuation flag p ≤ baseline p := min_le_left _ _

  have baseline_one {p : ℕ} (hp : 3 < p) : 1 ≤ baseline p := by
    have h : (3:ℚ) < p := by exact_mod_cast hp
    dsimp only [baseline]
    apply (le_div_iff₀ (by linarith)).mpr
    linarith

  let rowOK (flag : Bool) (q : ℕ) : Bool :=
    decide (1 ≤ continuation flag q ∧ (q≠5 → (128*(q:ℚ))/(128*q-2) ≤ continuation flag q) ∧
      ∀ k : Fin 128, 2 ≤ k.val → admissible flag (q*k.val-1) → (q*k.val-1).minFac = q*k.val-1 →
        ((↑(q*k.val-1 : ℕ):ℚ)+1)/(↑(q*k.val-1 : ℕ):ℚ) * continuation flag (q*k.val-1) ≤ continuation flag q)

  have rows_ok (flag : Bool) : keys.all (rowOK flag) = true := by cases flag <;> (dsimp only [keys,rowOK,continuation,admissible,baseline]; decide +kernel)

  have valid (flag : Bool) {q : ℕ} (hq : q ∈ keys) :
      1 ≤ continuation flag q ∧ (q≠5 → (128*(q:ℚ))/(128*q-2) ≤ continuation flag q) ∧
      ∀ k : Fin 128, 2 ≤ k.val → admissible flag (q*k.val-1) → (q*k.val-1).minFac = q*k.val-1 →
        ((↑(q*k.val-1 : ℕ):ℚ)+1)/(↑(q*k.val-1 : ℕ):ℚ) * continuation flag (q*k.val-1) ≤ continuation flag q := by
    have h := List.all_eq_true.mp (rows_ok flag) q hq
    exact of_decide_eq_true h

  have continuation_one (flag : Bool) {p : ℕ} (hp : 3 < p) : 1 ≤ continuation flag p := by
    by_cases h : p ∈ keys
    · exact (valid flag h).1
    · simpa only [continuation,if_neg h,min_self] using baseline_one hp

  have forest_edge (flag : Bool) {q p : ℕ} (hq : 3 < q) (hp : p.Prime)
      (hd : q ∣ p+1) (he : 2*q ≤ p+1) (adm : admissible flag p) :
      ((p:ℚ)+1)/p * continuation flag p ≤ continuation flag q := by
    have pq : (1:ℚ) < p := by exact_mod_cast (show 1 < p by omega)
    have qq : (3:ℚ) < q := by exact_mod_cast hq
    have hle : ((p:ℚ)+1)/p * continuation flag p ≤ ((p:ℚ)+1)/(p-1) := by
      have := mul_le_mul_of_nonneg_left (continuation_le flag p) (by positivity : 0 ≤ ((p:ℚ)+1)/p)
      simpa only [baseline,div_mul_div_cancel₀ (by positivity : (p:ℚ) ≠ 0)] using this
    by_cases special : q ∈ keys
    · obtain ⟨k,hk⟩ := hd
      by_cases low : k < 128
      · have hk0 : 2 ≤ k := by by_contra! hh; interval_cases k <;> simp_all <;> omega
        have heq : q*k-1 = p := by omega
        have v := (valid flag special).2.2 ⟨k,low⟩ hk0
        simpa only [heq] using v (heq.symm ▸ adm) (heq.symm ▸ hp.minFac_eq)
      · apply hle.trans (le_trans _ ((valid flag special).2.1 (by rintro rfl; exact adm.2.2.1 ⟨k,hk⟩)))
        have hh := Nat.mul_le_mul_left q (show 128 ≤ k by omega)
        rw [←hk] at hh
        have hr : (q:ℚ)*128 ≤ p+1 := by exact_mod_cast hh
        apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
        nlinarith
    · have eq : continuation flag q = baseline q := by simp only [continuation,if_neg special,min_self]
      rw [eq]
      dsimp only [baseline]
      apply hle.trans
      apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
      have hh : (2:ℚ)*q ≤ p+1 := by exact_mod_cast he
      nlinarith

  let box : Finset (ℕ × ℕ) := range 12 ×ˢ range 4

  let boxProd (flag : Bool) (k : ℕ) : ℚ := ∏ x ∈ box, weight flag k x

  let cutoff (flag : Bool) : ℚ := if flag then 1248181/1000000 else 1246839/1000000

  have box_cert (flag : Bool) : boxProd flag 1024 < cutoff flag := by cases flag <;> (dsimp only [boxProd,box,weight,gridValue,continuation,keys,admissible,baseline,cutoff]; decide +kernel)

  have envelope {v : ℚ} (h : 4 ≤ v) :
      1 ≤ v/(v-2) ∧ v/(v-2) ≤ 1+4/v := by
    constructor
    · apply (le_div_iff₀ (by linarith)).mpr; linarith
    · apply (div_le_iff₀ (by linarith)).mpr
      field_simp
      nlinarith

  have weight_bounds (flag : Bool) {k : ℕ} (hk : 7 ≤ k) (x : ℕ × ℕ) :
      1 ≤ weight flag k x ∧ weight flag k x ≤ 1+4/(gridValue k x:ℚ) := by
    let v := gridValue k x
    let p := v-1
    have vk : 0 < v := by dsimp [v,gridValue]; positivity
    change 1 ≤ (if k=1024 ∧ x.2≠0 then (v:ℚ)/(v-2) else
      if 7≤p ∧ p≠k ∧ p%3=1 ∧ admissible flag p ∧ (4096<p ∨ p.minFac=p) then ((p:ℚ)+1)/p * continuation flag p else 1) ∧ _
    unfold weight
    change _ ∧ (if k=1024 ∧ x.2≠0 then (v:ℚ)/(v-2) else
      if 7≤p ∧ p≠k ∧ p%3=1 ∧ admissible flag p ∧ (4096<p ∨ p.minFac=p) then ((p:ℚ)+1)/p * continuation flag p else 1) ≤ 1+4/(v:ℚ)
    split_ifs with big ok
    · have hv : 4 ≤ v := by
        obtain ⟨e,j⟩ := big
        have kpow := Nat.le_self_pow j k
        have two : 0 < 2^(x.1+1) := by positivity
        dsimp [v,gridValue]; nlinarith
      exact envelope (by exact_mod_cast hv)
    · have p7 := ok.1
      have pv : p+1=v := by dsimp [p]; omega
      have pp : (0:ℚ)<p := by exact_mod_cast (show 0<p by omega)
      have pr : (3:ℚ)<p := by exact_mod_cast (show 3<p by omega)
      have cp := continuation_le flag p
      change continuation flag p ≤ (p:ℚ)/(p-1) at cp
      constructor
      · apply one_le_mul_of_one_le_of_one_le _ (continuation_one flag (by omega))
        apply (le_div_iff₀ pp).mpr; linarith
      · calc
          _ ≤ ((p:ℚ)+1)/p * ((p:ℚ)/(p-1)) := mul_le_mul_of_nonneg_left cp (by positivity)
          _ = (v:ℚ)/(v-2) := by rw [←pv,Nat.cast_add,Nat.cast_one]; field_simp; ring
          _ ≤ _ := (envelope (by exact_mod_cast (show 4 ≤ v by omega))).2
    · exact ⟨le_rfl,le_add_of_nonneg_right (by positivity)⟩

  have terminal_grid_upper (flag : Bool) {k : ℕ} (hk : 17≤k) 
      (B : ℚ) (cert : boxProd flag k < B) (hB : 0<B)
      (s : Finset (ℕ × ℕ)) : (∏ x∈s,(weight flag k x : ℝ)) < (900/899)*(B:ℝ) := by
    classical
    let gridWeight := weight flag k
    have weight_ge_one (x : ℕ × ℕ) : 1 ≤ gridWeight x := (weight_bounds flag (by omega : 7≤k) x).1
    let tailWeight (x : (ℕ × ℕ)) : ℝ := 2*(1/2:ℝ)^x.1*(1/17:ℝ)^x.2

    have geom (c : ℝ) (pos : 0≤c) (small : c<1) (N : ℕ) :
        ∑ i∈range N,c^i ≤ (1-c)⁻¹ := by
      rw [←tsum_geometric_of_lt_one pos small]
      apply (summable_geometric_of_lt_one pos small).sum_le_tsum
      intro _ _; positivity

    have grid_sum (s : Finset (ℕ × ℕ)) : ∑ x∈s,tailWeight x ≤ (17/4:ℝ) := by
      let M := s.sup Prod.fst + 1
      let N := s.sup Prod.snd + 1
      have sub : s⊆range M ×ˢ range N := by
        intro x hx
        exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (le_sup (f:=Prod.fst) hx)),
          mem_range.mpr (Nat.lt_succ_of_le (le_sup (f:=Prod.snd) hx))⟩
      apply le_trans (sum_le_sum_of_subset_of_nonneg sub (by intro i _ _; dsimp [tailWeight]; positivity))
      rw [sum_product]
      simp only [tailWeight,←mul_sum,←sum_mul]
      have h1 := geom (1/2) (by norm_num) (by norm_num) M
      have h2 := geom (1/17) (by norm_num) (by norm_num) N
      norm_num at h1 h2
      calc
        _ ≤ 2*2*(17/16:ℝ) := by gcongr
        _ ≤ _ := by norm_num

    have shift_first (s : Finset (ℕ × ℕ)) (high : ∀ x∈s,12≤x.1) :
        ∑ x∈s,tailWeight x ≤ (17/4:ℝ)/2^12 := by
      let f (x : (ℕ × ℕ)) : (ℕ × ℕ) := (x.1-12,x.2)
      have inj : Set.InjOn f s := by
        intro x hx y hy eq
        have a := congrArg Prod.fst eq
        have b := congrArg Prod.snd eq
        dsimp [f] at a b
        exact Prod.ext (by have := high x hx; have := high y hy; omega) b
      have h := grid_sum (s.image f)
      rw [sum_image inj] at h
      have same (x : (ℕ × ℕ)) (mem : x∈s) : tailWeight x = (1/2:ℝ)^12*tailWeight (f x) := by
        have eq : x.1=12+(x.1-12) := by have := high x mem; omega
        dsimp [tailWeight,f]; nth_rw 1 [eq]; rw [pow_add]; ring
      rw [sum_congr rfl same,←mul_sum]
      norm_num
      linarith

    have shift_second (s : Finset (ℕ × ℕ)) (high : ∀ x∈s,4≤x.2) :
        ∑ x∈s,tailWeight x ≤ (17/4:ℝ)/17^4 := by
      let f (x : (ℕ × ℕ)) : (ℕ × ℕ) := (x.1,x.2-4)
      have inj : Set.InjOn f s := by
        intro x hx y hy eq
        have a := congrArg Prod.fst eq
        have b := congrArg Prod.snd eq
        dsimp [f] at a b
        exact Prod.ext a (by have := high x hx; have := high y hy; omega)
      have h := grid_sum (s.image f)
      rw [sum_image inj] at h
      have same (x : (ℕ × ℕ)) (mem : x∈s) : tailWeight x = (1/17:ℝ)^4*tailWeight (f x) := by
        have eq : x.2=4+(x.2-4) := by have := high x mem; omega
        dsimp [tailWeight,f]; nth_rw 1 [eq]; rw [pow_add]; ring
      rw [sum_congr rfl same,←mul_sum]
      norm_num
      linarith

    have tail_sum (s : Finset (ℕ × ℕ)) (out : ∀ x∈s,x∉box) :
        ∑ x∈s,tailWeight x < 1/900 := by
      let t := s.filter (fun x => 12≤x.1)
      have sub : t⊆s := filter_subset ..
      have first := shift_first t (fun x h => (mem_filter.mp h).2)
      have second := shift_second (s\t) (by
        intro x hx
        obtain ⟨ms,mt⟩ := mem_sdiff.mp hx
        have low : x.1<12 := by by_contra! no; exact mt (mem_filter.mpr ⟨ms,no⟩)
        have outside := out x ms
        simp [box,low] at outside
        exact outside)
      rw [←sum_sdiff sub]
      linarith

    have weight_upper (x : ℕ × ℕ) : (gridWeight x : ℝ) ≤ 1+tailWeight x := by
      have h := (Rat.cast_le (K:=ℝ)).mpr (weight_bounds flag (by omega : 7≤k) x).2
      push_cast at h
      apply h.trans
      have hpow := Nat.pow_le_pow_left hk x.2
      have le : 2^(x.1+1)*17^x.2 ≤ gridValue k x := Nat.mul_le_mul_left _ hpow
      have rle : (2:ℝ)^(x.1+1)*17^x.2 ≤ gridValue k x := by exact_mod_cast le
      have rr := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤4) (by positivity) rle
      have same : 4/((2:ℝ)^(x.1+1)*17^x.2) = tailWeight x := by
        dsimp [tailWeight]; rw [pow_succ]; simp only [div_pow,one_pow]; ring
      linarith
    have product_aux (s : Finset (ℕ × ℕ)) (f : (ℕ × ℕ)→ℝ) (pos : ∀ x,0≤f x) :
        (∏ x∈s,(1+f x)) * (1-∑ x∈s,f x) ≤ 1 := by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert x s hx ih =>
        rw [prod_insert hx,sum_insert hx]
        have ps : 0 ≤ ∏ y∈s,(1+f y) := prod_nonneg (fun y _ => by linarith [pos y])
        have ss : 0 ≤ ∑ y∈s,f y := sum_nonneg (fun y _ => pos y)
        have step : (1+f x)*(1-(f x+∑ y∈s,f y))≤1-∑ y∈s,f y := by
          nlinarith [mul_nonneg ss (pos x),sq_nonneg (f x)]
        calc
          _ = (∏ y∈s,(1+f y)) * ((1+f x)*(1-(f x+∑ y∈s,f y))) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left step ps
          _ ≤ 1 := ih

    have grid_product_upper (cert : (∏ x∈box,gridWeight x) < B)
        (s : Finset (ℕ × ℕ)) : ∏ x∈s,(gridWeight x:ℝ) < (900/899)*(B:ℝ) := by
      let t := s ∩ box
      have st : t⊆s := inter_subset_left
      have tb : t⊆box := inter_subset_right
      have tail := tail_sum (s\t) (by intro x hx b; exact (mem_sdiff.mp hx).2 (mem_inter.mpr ⟨(mem_sdiff.mp hx).1,b⟩))
      have pos (x : (ℕ × ℕ)) : 0≤tailWeight x := by unfold tailWeight; positivity
      have fpos (x : (ℕ × ℕ)) : 0 ≤ (gridWeight x : ℝ) := by exact_mod_cast (zero_le_one.trans (weight_ge_one x))
      have boxprod : ∏ x∈t,(gridWeight x : ℝ) < (B:ℝ) := by
        have lim : ∏ x∈box,(gridWeight x:ℝ) < B := by
          have c := (Rat.cast_lt (K:=ℝ)).mpr cert
          push_cast at c
          exact c
        apply lt_of_le_of_lt _ lim
        exact prod_le_prod_of_subset_of_one_le tb (fun x _ => fpos x)
          (fun x _ _ => by exact_mod_cast weight_ge_one x)
      have prelim := product_aux (s\t) tailWeight pos
      have pp : 0 ≤ ∏ x∈s\t,(1+tailWeight x) := prod_nonneg (fun y _ => by linarith [pos y])
      have rem : ∏ x∈s\t,(1+tailWeight x) ≤ 900/899 := by
        nlinarith [mul_nonneg pp (show 0≤1/900-∑ x∈s\t,tailWeight x by linarith)]
      have tailprod : ∏ x∈s\t,(gridWeight x:ℝ) ≤ 900/899 :=
        (prod_le_prod (fun x _ => fpos x) (fun x _ => weight_upper x)).trans rem
      rw [←prod_sdiff st]
      exact lt_of_le_of_lt
        (mul_le_mul_of_nonneg_right tailprod (prod_nonneg (fun x _ => fpos x)))
        (mul_lt_mul_of_pos_left boxprod (by norm_num))
    exact grid_product_upper cert s

  have root_major (flag : Bool) {z r : ℕ} (x : ℕ × ℕ) (hz : 7≤z)
      (hv : gridValue z x = r+1) (hr : 7≤r) (hrz : r≠z) (hr3 : r%3=1) (hp : r.Prime) (ok : admissible flag r) :
      (((r:ℝ)+1)/r)*(continuation flag r:ℝ) ≤ (weight flag (min z 1024) x:ℝ) := by
    by_cases big : 1024≤z ∧ x.2≠0
    · have k := min_eq_right big.1
      have le : gridValue 1024 x ≤ r+1 := by
        rw [←hv]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left big.1 x.2)
      have vp : 2 < gridValue 1024 x := by
        have h := Nat.le_self_pow big.2 1024
        have pos : 0 < 2^(x.1+1) := by positivity
        dsimp [gridValue]; nlinarith
      rw [k]; dsimp only [weight]; rw [if_pos ⟨rfl,big.2⟩]
      push_cast
      have b := (Rat.cast_le (K:=ℝ)).mpr (continuation_le flag r)
      change (continuation flag r:ℝ) ≤ (↑((r:ℚ)/(r-1)):ℝ) at b
      push_cast at b
      have rh : (3:ℝ)<r := by exact_mod_cast (show 3<r by omega)
      have vh : (2:ℝ)<gridValue 1024 x := by exact_mod_cast vp
      have cmp : (gridValue 1024 x:ℝ) ≤ (r:ℝ)+1 := by exact_mod_cast le
      calc
        _ ≤ ((r:ℝ)+1)/r * (r/(r-1)) := mul_le_mul_of_nonneg_left b (by positivity)
        _ = ((r:ℝ)+1)/(r-1) := div_mul_div_cancel₀ (by linarith)
        _ ≤ _ := by apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr; nlinarith
    · have val : gridValue (min z 1024) x=r+1 := by
        by_cases h : z≤1024
        · simpa [min_eq_left h] using hv
        · have zero : x.2=0 := by by_contra h0; exact big ⟨by omega,h0⟩
          simpa [gridValue,zero] using hv
      have off : ¬ (min z 1024=1024 ∧ x.2≠0) := by
        intro h; exact big ⟨by have := min_le_left z 1024; omega,h.2⟩
      have diff : r≠min z 1024 := by
        by_cases h : z≤1024
        · simpa [min_eq_left h] using hrz
        · rw [min_eq_right (by omega : 1024≤z)]
          rintro rfl
          norm_num at hp
      dsimp only [weight]; rw [if_neg off,val,Nat.add_sub_cancel,if_pos ⟨hr,diff,hr3,ok,Or.inr hp.minFac_eq⟩]
      push_cast; rfl

  have supplier_contradiction (flag : Bool) {n z P : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
      (pz : z.Prime) (hz : 7≤z) (rep : ∀ q, q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=z)
      (a : 24≤n.factorization 2) (adm : ∀ p∈n.primeFactors,3<p → p≠z → admissible flag p) (is5 : P=5)
      (pbig : 3<P)
      (residue : ∀ r∈n.primeFactors, 3<r → r≠z → r≠P → r%3=1)
      {B D Z : ℝ} (bpos : 0<B) (oneD : 1≤D) (dp : ((P:ℝ)+1)/P*(continuation flag P:ℝ) ≤ D)
      (zb : (1+(z:ℝ)^2)/(z:ℝ)^2 ≤ Z) (cap : (16777217/16777216)*(4/3*(Z*(D*B)))<2)
      (grid : ∀ s : Finset (ℕ × ℕ), (∏ x∈s,(weight flag (min z 1024) x:ℝ)) < B) : False := by
    classical
    have child_lt {p q : ℕ} (hp : p.Prime) (large : 3<p) (hq : q∈(p+1).primeFactors) : q<p := by
      have prime := Nat.prime_of_mem_primeFactors hq
      have div := Nat.dvd_of_mem_primeFactors hq
      have le := Nat.le_of_dvd (by omega : 0<p+1) div
      by_contra! hi
      by_cases eq : q=p
      · subst q
        exact hp.not_dvd_one ((Nat.dvd_add_iff_right dvd_rfl).mpr div)
      · have ⟨j,odd⟩ := hp.odd_of_ne_two (by omega)
        have ⟨k,odd'⟩ := prime.odd_of_ne_two (by omega)
        omega


    have collision {n a b q : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
        (ha : a∈n.primeFactors) (hb : b∈n.primeFactors) (ab : a≠b)
        (pq : q.Prime) (odd : q≠2)
        (da : q ∣ 1+a^n.factorization a) (db : q ∣ 1+b^n.factorization b) : q^2∣n := by
      let f := fun p => 1+p^n.factorization p
      have both := Finset.prod_dvd_prod_of_subset {a,b} n.primeFactors f
        (by intro z hz; simp only [mem_insert,mem_singleton] at hz; rcases hz with rfl|rfl <;> assumption)
      have div : q^2∣2*n := by
        rw [←prod_eq_two_mul unit,sq]
        apply (mul_dvd_mul da db).trans
        simpa [f,ab] using both
      have cop := ((Nat.coprime_primes pq Nat.prime_two).mpr odd).pow_left 2
      exact cop.dvd_of_dvd_mul_left div


    let potential (p : ℕ) : ℝ := (continuation flag p : ℝ)
    let gain (p : ℕ) : ℝ := ((p:ℝ)+1)/p
    have budget_edge {q p : ℕ} (qpos : 3<q) (hp : p.Prime) (hd : q∣p+1) (edge : 2*q≤p+1) (good : admissible flag p) :
        gain p * potential p ≤ potential q := by
      dsimp only [gain,potential]
      have hh := (Rat.cast_le (K := ℝ)).mpr (forest_edge flag qpos hp hd edge good)
      push_cast at hh
      exact hh

    have abundance_le_terminal (S : Finset ℕ) (large : ∀ q∈S,3<q)
        (I : Finset ℕ) (sub : I⊆S) (child : ℕ→ℕ)
        (into : ∀ p∈I,child p∈S) (inj : Set.InjOn child I)
        (edgePrime : ∀ p∈I,p.Prime) (edgeDvd : ∀ p∈I,child p∣p+1)
        (edge : ∀ p∈I,2*child p≤p+1) (good : ∀ p∈I,admissible flag p) :
        ∏ p∈S,gain p ≤ ∏ r∈S\I,(gain r * potential r) := by
      have pot (p : ℕ) (m : p∈S) : 1≤potential p := by
        have hh := (Rat.cast_le (K := ℝ)).mpr (continuation_one flag (large p m))
        simpa only [Rat.cast_one,potential] using hh
      have nonneg {p : ℕ} (mem : p∈S) : 0 ≤ gain p * potential p := by
        apply mul_nonneg _ (by linarith [pot p mem])
        unfold gain; positivity
      have injectprod : (∏ p∈I,potential (child p)) ≤ ∏ q∈S,potential q := by
        rw [←Finset.prod_image inj]
        apply Finset.prod_le_prod_of_subset_of_one_le
        · intro q m; obtain ⟨p,mem,rfl⟩ := mem_image.mp m; exact into p mem
        · intro q m; obtain ⟨p,mem,rfl⟩ := mem_image.mp m; linarith [pot _ (into p mem)]
        · intro q m _; exact pot q m
      have bounded : (∏ p∈I,gain p * potential p) ≤ ∏ q∈S,potential q :=
        le_trans (Finset.prod_le_prod (fun i hi => nonneg (sub hi))
          (fun p hp => budget_edge (large _ (into p hp)) (edgePrime p hp) (edgeDvd p hp) (edge p hp) (good p hp))) injectprod
      have pp : 0 < ∏ q∈S,potential q :=
        Finset.prod_pos (fun p mem => by linarith [pot p mem])
      apply le_of_mul_le_mul_right _ pp
      rw [←Finset.prod_mul_distrib,←Finset.prod_sdiff sub]
      exact mul_le_mul_of_nonneg_left bounded
        (Finset.prod_nonneg (fun i hi => nonneg (mem_sdiff.mp hi).1))

    let ordinarySet (n : ℕ) := n.primeFactors.filter (fun q => 3<q ∧ q≠z)
    let nonterminalSet (n : ℕ) := (ordinarySet n).filter (fun p => ∃ q∈(p+1).primeFactors,3<q ∧ q≠z)

    have unitary_terminal_bound (unit : Erdos1052.IsUnitaryPerfect n)
        (rep : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=z) :
        ∏ p∈ordinarySet n,gain p ≤ ∏ r∈ordinarySet n\nonterminalSet n,(gain r * potential r) := by
      classical
      let S := ordinarySet n
      let I := nonterminalSet n
      have sub : I⊆S := filter_subset ..
      have large {p} (m : p∈S) : 3<p := (mem_filter.mp m).2.1
      have pf {p} (m : p∈S) : p∈n.primeFactors := (mem_filter.mp m).1
      have exp1 {p} (m : p∈S) : n.factorization p=1 := by
        have prime := Nat.prime_of_mem_primeFactors (pf m)
        have pos := prime.factorization_pos_of_dvd unit.2.ne' (Nat.dvd_of_mem_primeFactors (pf m))
        have gt := large m
        have diff := (mem_filter.mp m).2.2
        by_contra bad
        have sq := (prime.pow_dvd_iff_le_factorization unit.2.ne').mpr (show 2≤n.factorization p by omega)
        have := (rep p).mp ⟨prime,by omega,sq⟩
        omega
      have pick (p : ℕ) (hp : p∈I) : ∃ q∈(p+1).primeFactors,3<q ∧ q≠z := (mem_filter.mp hp).2
      let child (p : ℕ) := if hp : p∈I then (pick p hp).choose else 0
      have spec (p : ℕ) (hp : p∈I) : child p∈(p+1).primeFactors ∧ 3<child p ∧ child p≠z := by
        simpa [child,hp] using (pick p hp).choose_spec
      have component {p} (hp : p∈I) : child p∣1+p^n.factorization p := by
        simpa [exp1 (sub hp),Nat.add_comm] using Nat.dvd_of_mem_primeFactors (spec p hp).1
      refine abundance_le_terminal S (fun _ m => large m) I sub child ?_ ?_ ?_ ?_ ?_ ?_
      · intro p hp
        have prime := Nat.prime_of_mem_primeFactors (spec p hp).1
        have gt := (spec p hp).2.1
        have diff := (spec p hp).2.2
        have d := (component hp).trans (Finset.dvd_prod_of_mem (fun i => 1+i^n.factorization i) (pf (sub hp)))
        rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul unit] at d
        have nd : ¬child p∣2 := by intro div; have := Nat.le_of_dvd (by decide : 0<2) div; omega
        exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨prime,(prime.dvd_mul.mp d).resolve_left nd,unit.2.ne'⟩,gt,diff⟩
      · intro p hp r hr eq
        by_contra distinct
        have gt := (spec p hp).2.1
        have diff := (spec p hp).2.2
        have prime := Nat.prime_of_mem_primeFactors (spec p hp).1
        have dup := collision unit (pf (sub hp)) (pf (sub hr)) distinct prime (by omega)
          (component hp) (eq.symm ▸ component hr)
        have := (rep _).mp ⟨prime,by omega,dup⟩
        omega
      · exact fun p hp => Nat.prime_of_mem_primeFactors (pf (sub hp))
      · exact fun p hp => Nat.dvd_of_mem_primeFactors (spec p hp).1
      · intro p hp
        have smaller := child_lt (Nat.prime_of_mem_primeFactors (pf (sub hp))) (large (sub hp)) (spec p hp).1
        have ⟨k,mul⟩ := Nat.dvd_of_mem_primeFactors (spec p hp).1
        have hk : 2≤k := by
          by_contra! h
          interval_cases k <;> simp only [Nat.mul_zero,Nat.mul_one] at mul <;> omega
        simpa [Nat.mul_comm,mul] using Nat.mul_le_mul_left (child p) hk

      · intro p h; exact adm p (pf (sub h)) (large (sub h)) (mem_filter.mp (sub h)).2.2

    have simple {q : ℕ} (mem : q∈n.primeFactors) (q2 : q≠2) (qz : q≠z) :
        n.factorization q=1 := by
      have prime := Nat.prime_of_mem_primeFactors mem
      have pos := prime.factorization_pos_of_dvd unit.2.ne' (Nat.dvd_of_mem_primeFactors mem)
      by_contra h
      exact qz ((rep q).mp ⟨prime,q2,(prime.pow_dvd_iff_le_factorization unit.2.ne').mpr (by omega)⟩)
    have onlyP {r : ℕ} (mem : r∈ordinarySet n) (ne : r≠P) : r%3=1 := by
      obtain ⟨m,h,d⟩ := mem_filter.mp mem
      exact residue r m h d ne
    let encode (p : ℕ) : (ℕ × ℕ) := ((p+1).factorization 2-1,(p+1).factorization z)

    have terminal_decode {p : ℕ} (mem : p∈ordinarySet n\nonterminalSet n) (ne : p≠P) :
        gridValue z (encode p)=p+1 := by
      obtain ⟨ord,nt⟩ := mem_sdiff.mp mem
      have pf := Nat.prime_of_mem_primeFactors (mem_filter.mp ord).1
      have large : 3<p := (mem_filter.mp ord).2.1
      have only {q} (mq : q∈(p+1).primeFactors) : q=2 ∨ q=z := by
        have lo := (Nat.prime_of_mem_primeFactors mq).two_le
        have no : ¬ (3<q ∧ q≠z) := fun h => nt (mem_filter.mpr ⟨ord,q,mq,h⟩)
        have res := onlyP ord ne
        have dvd := Nat.dvd_of_mem_primeFactors mq
        by_cases eq : q=3
        · subst q; omega
        · omega
      have two : 2∣p+1 := by
        have ⟨k,eq⟩ := pf.odd_of_ne_two (by omega)
        exact ⟨k+1,by omega⟩
      have pos := Nat.prime_two.factorization_pos_of_dvd (by omega : p+1≠0) two
      have e : (p+1).factorization 2-1+1 = (p+1).factorization 2 := by omega
      simp only [gridValue,encode,e]
      apply Nat.eq_of_factorization_eq (by positivity) (by omega)
      intro q
      rw [Nat.factorization_mul (by positivity) (by positivity),Nat.factorization_pow,
        Nat.factorization_pow,Nat.prime_two.factorization,pz.factorization]
      by_cases e2 : q=2
      · subst q; simp [Finsupp.smul_single,show 2≠z by omega,show z≠2 by omega]
      by_cases e3 : q=z
      · subst q; simp [Finsupp.smul_single,show 2≠z by omega,show z≠2 by omega]
      have absent : (p+1).factorization q=0 := by
        by_contra nz
        have memq : q∈(p+1).primeFactors := by
          rw [←Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr nz
        exact (only memq).elim e2 e3
      simp [Finsupp.smul_single,e2,e3,absent]

    let T := ordinarySet n \ nonterminalSet n
    let U := T.erase P
    have valid {q : ℕ} (m : q∈U) : q∈T ∧ q≠P := ⟨(mem_erase.mp m).2,(mem_erase.mp m).1⟩
    have inj : Set.InjOn encode U := by
      intro x hx y hy eq
      have e := congrArg (gridValue z) eq
      rw [terminal_decode (valid hx).1 (valid hx).2, terminal_decode (valid hy).1 (valid hy).2] at e
      omega
    have boundU : ∏ r∈U,(gain r*potential r) < B := by
      have bound := grid (U.image encode)
      rw [prod_image inj] at bound
      apply lt_of_le_of_lt _ bound
      apply prod_le_prod
      · intro r _; apply mul_nonneg (by dsimp [gain]; positivity)
        have m' : r∈U := by assumption
        have big := (mem_filter.mp (mem_sdiff.mp (valid m').1).1).2.1
        have h := (Rat.cast_le (K:=ℝ)).mpr (continuation_one flag big)
        dsimp [potential]; push_cast at h; linarith
      · intro r m
        obtain ⟨pf,big,diff⟩ := mem_filter.mp (mem_sdiff.mp (valid m).1).1
        have prime := Nat.prime_of_mem_primeFactors pf
        have d := Nat.dvd_of_mem_primeFactors pf
        have seven : 7≤r := by
          by_contra! h
          have nP := (valid m).2
          interval_cases r <;> first | omega | norm_num at prime
        exact root_major flag _ hz (terminal_decode (valid m).1 (valid m).2) seven diff
          (onlyP (mem_sdiff.mp (valid m).1).1 (valid m).2) prime (adm r pf big diff)
    have boundT : ∏ r∈T,(gain r*potential r) < D*(B) := by
      by_cases mem : P∈T
      · rw [←mul_prod_erase T (fun r => gain r*potential r) mem]
        have pp : (3:ℝ)<P := by exact_mod_cast pbig
        have maxP : gain P*potential P ≤ D := dp
        have pos : 0 ≤ ∏ r∈U,(gain r*potential r) := by
          apply prod_nonneg; intro r m
          have large := (mem_filter.mp (mem_sdiff.mp (valid m).1).1).2.1
          have vc := (Rat.cast_le (K:=ℝ)).mpr (continuation_one flag large)
          push_cast at vc
          exact mul_nonneg (by dsimp [gain]; positivity) (by dsimp [potential]; linarith)
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right maxP pos) (mul_lt_mul_of_pos_left boundU (by linarith))
      · have same : U=T := erase_eq_of_notMem mem
        rw [←same]
        have pp : (3:ℝ)<P := by exact_mod_cast pbig
        have leD : 1≤D := oneD
        exact lt_of_lt_of_le boundU (le_mul_of_one_le_left bpos.le leD)
    have ordBound := (unitary_terminal_bound unit rep).trans_lt boundT
    let component (q e : ℕ) : ℝ := (1+(q:ℝ)^e)/(q:ℝ)^e
    have nz := unit.2.ne'
    have m2 : 2∈n.primeFactors := by rw [←Nat.support_factorization,Finsupp.mem_support_iff]; omega
    have sqz := ((rep z).mpr rfl).2.2
    have ez := (pz.pow_dvd_iff_le_factorization nz).mp sqz
    have mz : z∈n.primeFactors := by rw [←Nat.support_factorization,Finsupp.mem_support_iff]; omega
    have pr : ∏ q∈n.primeFactors,(1+(q:ℝ)^n.factorization q)=2*n := by exact_mod_cast prod_eq_two_mul unit
    have pdn : ∏ q∈n.primeFactors,(q:ℝ)^n.factorization q=n := by exact_mod_cast prod_primeFactors_pow_self nz
    have val : ∏ q∈n.primeFactors,component q (n.factorization q)=2 := by
      simp only [component,prod_div_distrib,pr,pdn]; field_simp
    let enlarged := insert 3 n.primeFactors
    have m3 : 3∈enlarged := mem_insert_self ..
    have split : enlarged=insert 2 (insert 3 (insert z (ordinarySet n))) := by
      ext q
      by_cases q3 : q=3
      · subst q; simp [enlarged]
      by_cases q2 : q=2
      · subst q; simp [enlarged,m2]
      by_cases qz : q=z
      · subst q; simp [enlarged,mz]
      simp only [enlarged,ordinarySet,mem_insert,q2,q3,qz,mem_filter,false_or,not_false_eq_true,and_true,iff_self_and]
      intro m; have := (Nat.prime_of_mem_primeFactors m).two_le; omega
    have zs : z∉ordinarySet n := by simp [ordinarySet]
    have ts : 3∉insert z (ordinarySet n) := by simp [ordinarySet,show 3≠z by omega]
    have ss : 2∉insert 3 (insert z (ordinarySet n)) := by simp [ordinarySet,show 2≠z by omega]
    let actual (q : ℕ) := if q=3 then (4/3:ℝ) else component q (n.factorization q)
    have val' : 2 ≤ ∏ q∈enlarged,actual q := by
      by_cases m : 3∈n.primeFactors
      · have eq : enlarged = n.primeFactors := insert_eq_of_mem m
        rw [eq,←val]
        apply le_of_eq
        apply prod_congr rfl
        intro q h
        by_cases q3 : q=3
        · subst q; norm_num [actual,component,simple m (by decide) (by omega)]
        · simp [actual,q3]
      · rw [show enlarged=insert 3 n.primeFactors from rfl,prod_insert m]
        have eq : ∏ q∈n.primeFactors,actual q = 2 := by
          rw [←val]; apply prod_congr rfl
          intro q h; have ne : q≠3 := fun eq => m (eq ▸ h); simp [actual,ne]
        rw [eq]; norm_num [actual]
    rw [split,prod_insert ss,prod_insert ts,prod_insert zs] at val'
    simp only [actual,if_neg (show 2≠3 by decide),if_pos rfl,if_neg (show z≠3 by omega)] at val'
    have agree (r : ℕ) (m : r∈ordinarySet n) : component r (n.factorization r)=gain r := by
      obtain ⟨pf,big,diff⟩ := mem_filter.mp m
      simp [simple pf (by omega) diff,component,gain,add_comm]
    have agree' (r : ℕ) (m : r∈ordinarySet n) :
        (if r=3 then (4/3:ℝ) else component r (n.factorization r)) = gain r := by
      have h := (mem_filter.mp m).2.1
      rw [if_neg (by omega),agree r m]
    rw [prod_congr rfl agree'] at val'
    have upper (q e d : ℕ) (hq : 1<q) (hh : d≤e) : component q e ≤ component q d := by
      have hq' : (1:ℝ)<q := by exact_mod_cast hq
      have pw := pow_le_pow_right₀ (le_of_lt hq') hh
      dsimp [component]; apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr; nlinarith
    have b2 := upper 2 _ 24 (by decide) a
    have bz := upper z _ 2 (by omega) ez
    have pos (q e : ℕ) : 0≤component q e := by dsimp [component]; positivity
    have pg : 0≤∏ r∈ordinarySet n,gain r := prod_nonneg (fun r _ => by dsimp [gain]; positivity)
    have total := mul_le_mul b2 (mul_le_mul_of_nonneg_left
      (mul_le_mul (bz.trans zb) ordBound.le pg (le_trans (pos z 2) zb)) (by norm_num : (0:ℝ)≤4/3))
      (mul_nonneg (by norm_num : (0:ℝ)≤4/3) (mul_nonneg (pos z _) pg)) (pos 2 24)
    have hh := val'.trans total
    norm_num [component] at hh cap ⊢ <;> linarith

  have large_impossible {n z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
      (rep : UniqueCore n z) (hz : 1024≤z)
      (mem : base⊆n.primeFactors) (a : 24≤n.factorization 2) (am : n.factorization 2%4=2) : False := by
    classical
    let flag := decide (103∈n.primeFactors)
    have zp := ((rep z).mpr rfl).1
    have m5 : 5∈n.primeFactors := mem (by dsimp only [base]; decide)
    have m13 : 13∈n.primeFactors := mem (by dsimp only [base]; decide)
    have m2 : 2∈n.primeFactors := by rw [←Nat.support_factorization,Finsupp.mem_support_iff]; omega
    have e13 := simple_exp hn rep m13 (by first | decide | dsimp only [base]; decide) (by omega)
    have res := unique_residue hn (by omega : 7≤z) rep m5 (by first | decide | dsimp only [base]; decide) (by omega) (by first | decide | dsimp only [base]; decide)
    have adm (p : ℕ) (mp : p∈n.primeFactors) (big : 3<p) (diff : p≠z) : admissible flag p := by
      have e := simple_exp hn rep mp (by omega) diff
      have d := Nat.dvd_of_mem_primeFactors mp
      have prime := Nat.prime_of_mem_primeFactors mp
      refine ⟨or_iff_not_imp_left.mpr (res p mp big diff),?_,?_,?_,?_,?_⟩
      · by_contra! neg
        have nb : p∉base := by simp [base]; omega
        exact (small_missing hn rep (by omega) (by omega) mem prime (by omega) (by omega) diff nb) d
      · intro dv
        have sq := collision hn m2 mp (by omega) (by decide : Nat.Prime 5) (by first | decide | dsimp only [base]; decide)
          (five_source am) (by simpa [e,add_comm] using dv)
        have eq := (rep 5).mp ⟨by decide,by decide,sq⟩
        omega
      · intro dv
        by_contra ne
        have sq := collision hn m13 mp (Ne.symm ne) (by decide : Nat.Prime 7) (by first | decide | dsimp only [base]; decide)
          (by rw [e13]; decide) (by simpa [e,add_comm] using dv)
        have eq := (rep 7).mp ⟨by decide,by decide,sq⟩
        omega
      · exact supplier_gap hn rep (by omega) mem am mp (by omega) diff
      · by_cases m103 : 103∈n.primeFactors
        · simp only [flag,decide_eq_true m103,if_true]
          rintro rfl
          have sub : ({103,127}:Finset ℕ)⊆n.primeFactors := insert_subset m103 (singleton_subset_iff.mpr mp)
          have bound := budget hn rep (by omega) (by omega) mem _ sub (by first | decide | dsimp only [base]; decide)
            (by simp; omega) (by first | decide | dsimp only [base]; decide)
          exact (show ¬(∏ q∈({103,127}:Finset ℕ),coreGain q)<65/64 by dsimp only [coreGain]; decide +kernel) bound
        · simp only [flag,decide_eq_false m103,Bool.false_eq_true,if_false]
          exact fun h => m103 (h ▸ mp)
    have zb : (1+(z:ℝ)^2)/(z:ℝ)^2 ≤ (1+(1024:ℝ)^2)/1024^2 := by
      have rz : (1024:ℝ)≤z := by exact_mod_cast hz
      have pos : 0<(z:ℝ) := by linarith
      apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
      nlinarith [sq_nonneg ((z:ℝ)-1024)]
    apply supplier_contradiction flag hn zp (by omega) rep a adm (P:=5) rfl (by first | decide | dsimp only [base]; decide) res
      (B := (900/899)*(cutoff flag:ℝ)) (D := 6/5) (Z := (1+(1024:ℝ)^2)/1024^2)
      (by cases flag <;> norm_num [cutoff]) (by norm_num) ?_ zb ?_ ?_
    · have eq : continuation flag 5=1 := by cases flag <;> (dsimp only [continuation,keys,baseline]; decide +kernel)
      rw [eq]; norm_num
    · cases flag <;> norm_num [cutoff]
    · rw [min_eq_right hz]
      exact terminal_grid_upper flag (by first | decide | dsimp only [base]; decide) _ (box_cert flag) (by cases flag <;> norm_num [cutoff])

  have certified_impossible {n z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
      (rep : UniqueCore n z) (hz : 65≤z)
      (mem : base⊆n.primeFactors) (a : 24≤n.factorization 2) (am : n.factorization 2%4=2)
      (cert : ∀ b : Bool, (16777217/16777216:ℝ)*(4/3*((1+(z:ℝ)^2)/(z:ℝ)^2*
        (6/5*((900/899)*((boxProd b (min z 1024):ℝ)+1/100000000))))) < 2) : False := by
    classical
    let flag := decide (103∈n.primeFactors ∧ z≠103)
    have zp := ((rep z).mpr rfl).1
    have m5 : 5∈n.primeFactors := mem (by dsimp only [base]; decide)
    have m13 : 13∈n.primeFactors := mem (by dsimp only [base]; decide)
    have m2 : 2∈n.primeFactors := by rw [←Nat.support_factorization,Finsupp.mem_support_iff]; omega
    have e13 := simple_exp hn rep m13 (by first | decide | dsimp only [base]; decide) (by omega)
    have res := unique_residue hn (by omega : 7≤z) rep m5 (by first | decide | dsimp only [base]; decide) (by omega) (by first | decide | dsimp only [base]; decide)
    have adm (p : ℕ) (mp : p∈n.primeFactors) (big : 3<p) (diff : p≠z) : admissible flag p := by
      have e := simple_exp hn rep mp (by omega) diff
      have d := Nat.dvd_of_mem_primeFactors mp
      have prime := Nat.prime_of_mem_primeFactors mp
      refine ⟨or_iff_not_imp_left.mpr (res p mp big diff),?_,?_,?_,?_,?_⟩
      · by_contra! neg
        have nb : p∉base := by simp [base]; omega
        exact (small_missing hn rep (by omega) (by omega) mem prime (by omega) (by omega) diff nb) d
      · intro dv
        have sq := collision hn m2 mp (by omega) (by decide : Nat.Prime 5) (by first | decide | dsimp only [base]; decide)
          (five_source am) (by simpa [e,add_comm] using dv)
        have eq := (rep 5).mp ⟨by decide,by decide,sq⟩
        omega
      · intro dv
        by_contra ne
        have sq := collision hn m13 mp (Ne.symm ne) (by decide : Nat.Prime 7) (by first | decide | dsimp only [base]; decide)
          (by rw [e13]; decide) (by simpa [e,add_comm] using dv)
        have eq := (rep 7).mp ⟨by decide,by decide,sq⟩
        omega
      · exact supplier_gap hn rep (by omega) mem am mp (by omega) diff
      · by_cases m103 : 103∈n.primeFactors ∧ z≠103
        · simp only [flag,decide_eq_true m103,if_true]
          rintro rfl
          have sub : ({103,127}:Finset ℕ)⊆n.primeFactors := insert_subset m103.1 (singleton_subset_iff.mpr mp)
          have bound := budget hn rep (by omega) (by omega) mem _ sub (by first | decide | dsimp only [base]; decide)
            (by simpa only [mem_insert,mem_singleton,not_or] using And.intro m103.2 (Ne.symm diff)) (by first | decide | dsimp only [base]; decide)
          exact (show ¬(∏ q∈({103,127}:Finset ℕ),coreGain q)<65/64 by dsimp only [coreGain]; decide +kernel) bound
        · simp only [flag,decide_eq_false m103,Bool.false_eq_true,if_false]
          exact fun h => m103 ⟨h ▸ mp,h ▸ (Ne.symm diff)⟩
    let B : ℚ := boxProd flag (min z 1024)+1/100000000
    have pos : 0≤boxProd flag (min z 1024) := by
      apply Finset.prod_nonneg; intro x _; exact zero_le_one.trans (weight_bounds flag (by omega) x).1
    have Bpos : 0<B := by dsimp [B]; linarith
    have Br : (0:ℝ)<B := by exact_mod_cast Bpos
    apply supplier_contradiction flag hn zp (by omega) rep a adm (P:=5) rfl (by first | decide | dsimp only [base]; decide) res
      (B := (900/899)*(B:ℝ)) (D := 6/5) (Z := (1+(z:ℝ)^2)/(z:ℝ)^2)
      (by positivity) (by norm_num) ?_ (le_refl _) ?_ ?_
    · rw [show continuation flag 5=1 by cases flag <;> (dsimp only [continuation,keys,baseline]; decide +kernel)]; norm_num
    · dsimp only [B]; push_cast; exact cert flag
    · exact terminal_grid_upper flag (by omega) _ (by dsimp [B]; linarith) Bpos

  let exceptions : List ℕ := [71, 79, 83, 97, 103, 131, 137, 139, 157, 173, 197, 199, 211, 227, 229, 263, 271, 281, 293, 307, 331, 337, 367, 379, 439, 547, 577]

  let test (z : ℕ) (b : Bool) : Bool := decide ((16777217/16777216:ℚ)*(4/3*((1+(z:ℚ)^2)/(z:ℚ)^2*
        (6/5*((900/899)*(boxProd b z+1/100000000))))) < 2)

  let block0 : List ℕ := [67, 73, 89, 101, 107, 109, 113, 127, 149, 151, 163, 167]

  have cert0 (b : Bool) : block0.all (fun z => test z b) = true := by cases b <;> (dsimp only [boxProd,box,weight,gridValue,continuation,keys,admissible,baseline,test,block0]; decide +kernel)

  let block1 : List ℕ := [179, 181, 191, 193, 223, 233, 239, 241, 251, 257, 269, 277]

  have cert1 (b : Bool) : block1.all (fun z => test z b) = true := by cases b <;> (dsimp only [boxProd,box,weight,gridValue,continuation,keys,admissible,baseline,test,block1]; decide +kernel)

  let block2 : List ℕ := [283, 311, 313, 317, 347, 349, 353, 359, 373, 383, 389, 397]

  have cert2 (b : Bool) : block2.all (fun z => test z b) = true := by cases b <;> (dsimp only [boxProd,box,weight,gridValue,continuation,keys,admissible,baseline,test,block2]; decide +kernel)

  let block3 : List ℕ := [401, 409, 419, 421, 431, 433, 443, 449, 457, 461, 463, 467]

  have cert3 (b : Bool) : block3.all (fun z => test z b) = true := by cases b <;> (dsimp only [boxProd,box,weight,gridValue,continuation,keys,admissible,baseline,test,block3]; decide +kernel)

  let block4 : List ℕ := [479, 487, 491, 499, 503, 509, 521, 523, 541, 557, 563, 569]

  have cert4 (b : Bool) : block4.all (fun z => test z b) = true := by cases b <;> (dsimp only [boxProd,box,weight,gridValue,continuation,keys,admissible,baseline,test,block4]; decide +kernel)

  let block5 : List ℕ := [571, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643]

  have cert5 (b : Bool) : block5.all (fun z => test z b) = true := by cases b <;> (dsimp only [boxProd,box,weight,gridValue,continuation,keys,admissible,baseline,test,block5]; decide +kernel)

  let block6 : List ℕ := [647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727]

  have cert6 (b : Bool) : block6.all (fun z => test z b) = true := by cases b <;> (dsimp only [boxProd,box,weight,gridValue,continuation,keys,admissible,baseline,test,block6]; decide +kernel)

  let block7 : List ℕ := [733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811]

  have cert7 (b : Bool) : block7.all (fun z => test z b) = true := by cases b <;> (dsimp only [boxProd,box,weight,gridValue,continuation,keys,admissible,baseline,test,block7]; decide +kernel)

  let block8 : List ℕ := [821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883]

  have cert8 (b : Bool) : block8.all (fun z => test z b) = true := by cases b <;> (dsimp only [boxProd,box,weight,gridValue,continuation,keys,admissible,baseline,test,block8]; decide +kernel)

  let block9 : List ℕ := [887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977]

  have cert9 (b : Bool) : block9.all (fun z => test z b) = true := by cases b <;> (dsimp only [boxProd,box,weight,gridValue,continuation,keys,admissible,baseline,test,block9]; decide +kernel)

  let block10 : List ℕ := [983, 991, 997, 1009, 1013, 1019, 1021]

  have cert10 (b : Bool) : block10.all (fun z => test z b) = true := by cases b <;> (dsimp only [boxProd,box,weight,gridValue,continuation,keys,admissible,baseline,test,block10]; decide +kernel)

  have finite_checks {z : ℕ} (p : z.Prime) (lo : 65≤z) (hi : z<1024) (out : z∉exceptions) (b : Bool) : test z b=true := by
    have table : (List.range 1024).all (fun x => decide (x<65 ∨ ¬x.Prime ∨ x∈exceptions ∨ (x∈block0 ∨ x∈block1 ∨ x∈block2 ∨ x∈block3 ∨ x∈block4 ∨ x∈block5 ∨ x∈block6 ∨ x∈block7 ∨ x∈block8 ∨ x∈block9 ∨ x∈block10))) = true  := by dsimp only [exceptions,block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,block10]; decide +kernel
    have h := List.all_eq_true.mp table z (List.mem_range.mpr hi)
    simp only [decide_eq_true_eq] at h
    rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h
    · omega
    · exact (h p).elim
    · exact (out h).elim
    · exact List.all_eq_true.mp (cert0 b) z h
    · exact List.all_eq_true.mp (cert1 b) z h
    · exact List.all_eq_true.mp (cert2 b) z h
    · exact List.all_eq_true.mp (cert3 b) z h
    · exact List.all_eq_true.mp (cert4 b) z h
    · exact List.all_eq_true.mp (cert5 b) z h
    · exact List.all_eq_true.mp (cert6 b) z h
    · exact List.all_eq_true.mp (cert7 b) z h
    · exact List.all_eq_true.mp (cert8 b) z h
    · exact List.all_eq_true.mp (cert9 b) z h
    · exact List.all_eq_true.mp (cert10 b) z h

  have finite_impossible {n z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
      (rep : UniqueCore n z) (hz : 65≤z) (hi : z<1024) (out : z∉exceptions)
      (mem : base⊆n.primeFactors) (a : 24≤n.factorization 2) (am : n.factorization 2%4=2) : False := by
    apply certified_impossible hn rep hz mem a am
    intro b
    rw [min_eq_left (by omega : z≤1024)]
    have h := of_decide_eq_true (finite_checks ((rep z).mpr rfl).1 hz hi out b)
    have real_bound := (Rat.cast_lt (K:=ℝ)).mpr h
    push_cast at real_bound
    exact real_bound
  by_contra out
  by_cases high : 1024≤z
  · exact large_impossible h r high b a m
  · exact finite_impossible h r lo (by omega) out b a m

set_option maxRecDepth 60000 in
set_option maxHeartbeats 128000000 in
private theorem exclude_thirteen {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (r : (∀ q, q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=13)) (m5 : 5∈n.primeFactors)
    (a : 24≤n.factorization 2) (m : n.factorization 2%4=2) : False := by
  classical

  let UniqueCore (n z : ℕ) := ∀ q, q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=z

  have simple_exp {n z q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (rep : UniqueCore n z)
      (mem : q∈n.primeFactors) (h2 : q≠2) (hz : q≠z) : n.factorization q=1 := by
    have prime := Nat.prime_of_mem_primeFactors mem
    have pos := prime.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors mem)
    by_contra h
    exact hz ((rep q).mp ⟨prime,h2,(prime.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩)

  have simple_div {n z q d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (rep : UniqueCore n z)
      (mem : q∈n.primeFactors) (h2 : q≠2) (hz : q≠z) (cop : d.Coprime 2) (hd : d∣q+1) : d∣n := by
    apply cop.dvd_of_dvd_mul_left
    rw [←prod_eq_two_mul hn]
    apply Dvd.dvd.trans _ (Finset.dvd_prod_of_mem (fun i => 1+i^n.factorization i) mem)
    simpa [simple_exp hn rep mem h2 hz,add_comm] using hd

  have unique_residue {n z P : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hz : 7≤z)
      (rep : UniqueCore n z) (mP : P∈n.primeFactors) (bP : 3<P) (diff : P≠z) (modP : P%3=2) :
      ∀ r∈n.primeFactors, 3<r → r≠z → r≠P → r%3=1 := by
    intro r mr br dr ne
    have prime := Nat.prime_of_mem_primeFactors mr
    have not3 : ¬3∣r := fun h => (by omega : r≠3) ((prime.dvd_iff_eq (by decide : 3≠1)).mp h)
    by_contra h
    let f := fun i => 1+i^n.factorization i
    have one : 3∣f r := by dsimp [f]; rw [simple_exp hn rep mr (by omega) dr,pow_one]; omega
    have two : 3∣f P := by dsimp [f]; rw [simple_exp hn rep mP (by omega) diff,pow_one]; omega
    have both := Finset.prod_dvd_prod_of_subset {r,P} n.primeFactors f
      (by intro i hi; simp only [mem_insert,mem_singleton] at hi; rcases hi with rfl|rfl <;> assumption)
    have d : 9∣2*n := by
      rw [←prod_eq_two_mul hn]; apply (mul_dvd_mul one two).trans
      simpa [f,ne] using both
    have sq : 3^2∣n := (by decide : Nat.Coprime 9 2).dvd_of_dvd_mul_left d
    exact (by omega : 3≠z) ((rep 3).mp ⟨Nat.prime_three,by decide,sq⟩)

  have collision {n a b q : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
      (ha : a∈n.primeFactors) (hb : b∈n.primeFactors) (ab : a≠b)
      (pq : q.Prime) (odd : q≠2)
      (da : q ∣ 1+a^n.factorization a) (db : q ∣ 1+b^n.factorization b) : q^2∣n := by
    let f := fun p => 1+p^n.factorization p
    have both := Finset.prod_dvd_prod_of_subset {a,b} n.primeFactors f
      (by intro z hz; simp only [mem_insert,mem_singleton] at hz; rcases hz with rfl|rfl <;> assumption)
    have div : q^2∣2*n := by
      rw [←prod_eq_two_mul unit,sq]
      apply (mul_dvd_mul da db).trans
      simpa [f,ab] using both
    exact ((Nat.coprime_primes pq Nat.prime_two).mpr odd).pow_left 2 |>.dvd_of_dvd_mul_left div

  have five_source {a : ℕ} (h : a%4=2) : 5∣1+2^a := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    have ex : a=4*(a/4)+2 := by omega
    push_cast
    nth_rw 1 [ex]
    rw [pow_add,pow_mul]
    rw [show (2:ZMod 5)^4=1 by decide,one_pow]
    decide

  let baseline (p : ℕ) : ℚ := (p:ℚ)/(p-1)

  let keys : List ℕ := [5, 7, 31, 61, 103, 127, 181, 223, 487]

  let admissible (p : ℕ) : Prop := (p=5 ∨ p%3=1) ∧ p≠13 ∧ ¬5∣p+1 ∧ ¬49∣p+1

  letI (p : ℕ) : Decidable (admissible p) := by dsimp only [admissible]; infer_instance

  let continuation (p : ℕ) : ℚ := min (baseline p) (if p ∈ keys then
    if p=5 then 1 else if p=487 then 7792/7791 else if p=223 then 892/891 else if p=181 then 724/723 else if p=127 then 889/888 else if p=103 then 412/411 else if p=61 then 427/426 else if p=31 then 217/213 else if p=7 then 728/723 else baseline p else baseline p)

  let gridValue (k : ℕ) (x : ℕ × ℕ) := 2^(x.1+1)*k^x.2

  let weight (k : ℕ) (x : ℕ × ℕ) : ℚ :=
    let v := gridValue k x
    let p := v-1
    if k=1024 ∧ x.2≠0 then (v:ℚ)/(v-2) else
      if 7≤p ∧ p≠k ∧ p%3=1 ∧ admissible p ∧ (4096<p ∨ p.minFac=p) then
        ((p:ℚ)+1)/p * continuation p else 1

  have continuation_le (p : ℕ) : continuation p ≤ baseline p := min_le_left _ _

  have baseline_one {p : ℕ} (hp : 3 < p) : 1 ≤ baseline p := by
    have h : (3:ℚ) < p := by exact_mod_cast hp
    dsimp only [baseline]
    apply (le_div_iff₀ (by linarith)).mpr
    linarith

  let rowOK (q : ℕ) : Bool :=
    decide (1 ≤ continuation q ∧ (q≠5 → (128*(q:ℚ))/(128*q-2) ≤ continuation q) ∧
      ∀ k : Fin 128, 2 ≤ k.val → admissible (q*k.val-1) → (q*k.val-1).minFac = q*k.val-1 →
        ((↑(q*k.val-1 : ℕ):ℚ)+1)/(↑(q*k.val-1 : ℕ):ℚ) * continuation (q*k.val-1) ≤ continuation q)

  have rows_ok : keys.all rowOK = true  := by (dsimp only [keys,rowOK,continuation,admissible,baseline]; decide +kernel)

  have valid {q : ℕ} (hq : q ∈ keys) :
      1 ≤ continuation q ∧ (q≠5 → (128*(q:ℚ))/(128*q-2) ≤ continuation q) ∧
      ∀ k : Fin 128, 2 ≤ k.val → admissible (q*k.val-1) → (q*k.val-1).minFac = q*k.val-1 →
        ((↑(q*k.val-1 : ℕ):ℚ)+1)/(↑(q*k.val-1 : ℕ):ℚ) * continuation (q*k.val-1) ≤ continuation q := by
    have h := List.all_eq_true.mp rows_ok q hq
    exact of_decide_eq_true h

  have continuation_one {p : ℕ} (hp : 3 < p) : 1 ≤ continuation p := by
    by_cases h : p ∈ keys
    · exact (valid h).1
    · simpa only [continuation,if_neg h,min_self] using baseline_one hp

  have forest_edge {q p : ℕ} (hq : 3 < q) (hp : p.Prime)
      (hd : q ∣ p+1) (he : 2*q ≤ p+1) (adm : admissible p) :
      ((p:ℚ)+1)/p * continuation p ≤ continuation q := by
    have pq : (1:ℚ) < p := by exact_mod_cast (show 1 < p by omega)
    have qq : (3:ℚ) < q := by exact_mod_cast hq
    have hle : ((p:ℚ)+1)/p * continuation p ≤ ((p:ℚ)+1)/(p-1) := by
      have := mul_le_mul_of_nonneg_left (continuation_le p) (by positivity : 0 ≤ ((p:ℚ)+1)/p)
      simpa only [baseline,div_mul_div_cancel₀ (by positivity : (p:ℚ) ≠ 0)] using this
    by_cases special : q ∈ keys
    · obtain ⟨k,hk⟩ := hd
      by_cases low : k < 128
      · have hk0 : 2 ≤ k := by by_contra! hh; interval_cases k <;> simp_all <;> omega
        have heq : q*k-1 = p := by omega
        have v := (valid special).2.2 ⟨k,low⟩ hk0
        simpa only [heq] using v (heq.symm ▸ adm) (heq.symm ▸ hp.minFac_eq)
      · apply hle.trans (le_trans _ ((valid special).2.1 (by rintro rfl; exact adm.2.2.1 ⟨k,hk⟩)))
        have hh := Nat.mul_le_mul_left q (show 128 ≤ k by omega)
        rw [←hk] at hh
        have hr : (q:ℚ)*128 ≤ p+1 := by exact_mod_cast hh
        apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
        nlinarith
    · have eq : continuation q = baseline q := by simp only [continuation,if_neg special,min_self]
      rw [eq]
      dsimp only [baseline]
      apply hle.trans
      apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
      have hh : (2:ℚ)*q ≤ p+1 := by exact_mod_cast he
      nlinarith

  let box : Finset (ℕ × ℕ) := range 12 ×ˢ range 4

  let boxProd (k : ℕ) : ℚ := ∏ x ∈ box, weight k x

  have box_cert : boxProd 13 < 1246637/1000000  := by (dsimp only [boxProd,box,weight,gridValue,continuation,keys,admissible,baseline]; decide +kernel)

  have envelope {v : ℚ} (h : 4 ≤ v) :
      1 ≤ v/(v-2) ∧ v/(v-2) ≤ 1+4/v := by
    constructor
    · apply (le_div_iff₀ (by linarith)).mpr; linarith
    · apply (div_le_iff₀ (by linarith)).mpr
      field_simp
      nlinarith

  have weight_bounds {k : ℕ} (hk : 7 ≤ k) (x : ℕ × ℕ) :
      1 ≤ weight k x ∧ weight k x ≤ 1+4/(gridValue k x:ℚ) := by
    let v := gridValue k x
    let p := v-1
    have vk : 0 < v := by dsimp [v,gridValue]; positivity
    change 1 ≤ (if k=1024 ∧ x.2≠0 then (v:ℚ)/(v-2) else
      if 7≤p ∧ p≠k ∧ p%3=1 ∧ admissible p ∧ (4096<p ∨ p.minFac=p) then ((p:ℚ)+1)/p * continuation p else 1) ∧ _
    unfold weight
    change _ ∧ (if k=1024 ∧ x.2≠0 then (v:ℚ)/(v-2) else
      if 7≤p ∧ p≠k ∧ p%3=1 ∧ admissible p ∧ (4096<p ∨ p.minFac=p) then ((p:ℚ)+1)/p * continuation p else 1) ≤ 1+4/(v:ℚ)
    split_ifs with big ok
    · have hv : 4 ≤ v := by
        obtain ⟨e,j⟩ := big
        have kpow := Nat.le_self_pow j k
        have two : 0 < 2^(x.1+1) := by positivity
        dsimp [v,gridValue]; nlinarith
      exact envelope (by exact_mod_cast hv)
    · have p7 := ok.1
      have pv : p+1=v := by dsimp [p]; omega
      have pp : (0:ℚ)<p := by exact_mod_cast (show 0<p by omega)
      have pr : (3:ℚ)<p := by exact_mod_cast (show 3<p by omega)
      have cp := continuation_le p
      change continuation p ≤ (p:ℚ)/(p-1) at cp
      constructor
      · apply one_le_mul_of_one_le_of_one_le _ (continuation_one (by omega))
        apply (le_div_iff₀ pp).mpr; linarith
      · calc
          _ ≤ ((p:ℚ)+1)/p * ((p:ℚ)/(p-1)) := mul_le_mul_of_nonneg_left cp (by positivity)
          _ = (v:ℚ)/(v-2) := by rw [←pv,Nat.cast_add,Nat.cast_one]; field_simp; ring
          _ ≤ _ := (envelope (by exact_mod_cast (show 4 ≤ v by omega))).2
    · exact ⟨le_rfl,le_add_of_nonneg_right (by positivity)⟩

  have terminal_grid_upper {k : ℕ} (hk : 13≤k) 
      (B : ℚ) (cert : boxProd k < B) (hB : 0<B)
      (s : Finset (ℕ × ℕ)) : (∏ x∈s,(weight k x : ℝ)) < (800/799)*(B:ℝ) := by
    classical
    let gridWeight := weight k
    have weight_ge_one (x : ℕ × ℕ) : 1 ≤ gridWeight x := (weight_bounds (by omega : 7≤k) x).1
    let tailWeight (x : (ℕ × ℕ)) : ℝ := 2*(1/2:ℝ)^x.1*(1/13:ℝ)^x.2

    have geom (c : ℝ) (pos : 0≤c) (small : c<1) (N : ℕ) :
        ∑ i∈range N,c^i ≤ (1-c)⁻¹ := by
      rw [←tsum_geometric_of_lt_one pos small]
      apply (summable_geometric_of_lt_one pos small).sum_le_tsum
      intro _ _; positivity

    have grid_sum (s : Finset (ℕ × ℕ)) : ∑ x∈s,tailWeight x ≤ (13/3:ℝ) := by
      let M := s.sup Prod.fst + 1
      let N := s.sup Prod.snd + 1
      have sub : s⊆range M ×ˢ range N := by
        intro x hx
        exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (le_sup (f:=Prod.fst) hx)),
          mem_range.mpr (Nat.lt_succ_of_le (le_sup (f:=Prod.snd) hx))⟩
      apply le_trans (sum_le_sum_of_subset_of_nonneg sub (by intro i _ _; dsimp [tailWeight]; positivity))
      rw [sum_product]
      simp only [tailWeight,←mul_sum,←sum_mul]
      have h1 := geom (1/2) (by norm_num) (by norm_num) M
      have h2 := geom (1/13) (by norm_num) (by norm_num) N
      norm_num at h1 h2
      calc
        _ ≤ 2*2*(13/12:ℝ) := by gcongr
        _ ≤ _ := by norm_num

    have shift_first (s : Finset (ℕ × ℕ)) (high : ∀ x∈s,12≤x.1) :
        ∑ x∈s,tailWeight x ≤ (13/3:ℝ)/2^12 := by
      let f (x : (ℕ × ℕ)) : (ℕ × ℕ) := (x.1-12,x.2)
      have inj : Set.InjOn f s := by
        intro x hx y hy eq
        have a := congrArg Prod.fst eq
        have b := congrArg Prod.snd eq
        dsimp [f] at a b
        exact Prod.ext (by have := high x hx; have := high y hy; omega) b
      have h := grid_sum (s.image f)
      rw [sum_image inj] at h
      have same (x : (ℕ × ℕ)) (mem : x∈s) : tailWeight x = (1/2:ℝ)^12*tailWeight (f x) := by
        have eq : x.1=12+(x.1-12) := by have := high x mem; omega
        dsimp [tailWeight,f]; nth_rw 1 [eq]; rw [pow_add]; ring
      rw [sum_congr rfl same,←mul_sum]
      norm_num
      linarith

    have shift_second (s : Finset (ℕ × ℕ)) (high : ∀ x∈s,4≤x.2) :
        ∑ x∈s,tailWeight x ≤ (13/3:ℝ)/13^4 := by
      let f (x : (ℕ × ℕ)) : (ℕ × ℕ) := (x.1,x.2-4)
      have inj : Set.InjOn f s := by
        intro x hx y hy eq
        have a := congrArg Prod.fst eq
        have b := congrArg Prod.snd eq
        dsimp [f] at a b
        exact Prod.ext a (by have := high x hx; have := high y hy; omega)
      have h := grid_sum (s.image f)
      rw [sum_image inj] at h
      have same (x : (ℕ × ℕ)) (mem : x∈s) : tailWeight x = (1/13:ℝ)^4*tailWeight (f x) := by
        have eq : x.2=4+(x.2-4) := by have := high x mem; omega
        dsimp [tailWeight,f]; nth_rw 1 [eq]; rw [pow_add]; ring
      rw [sum_congr rfl same,←mul_sum]
      norm_num
      linarith

    have tail_sum (s : Finset (ℕ × ℕ)) (out : ∀ x∈s,x∉box) :
        ∑ x∈s,tailWeight x < 1/800 := by
      let t := s.filter (fun x => 12≤x.1)
      have sub : t⊆s := filter_subset ..
      have first := shift_first t (fun x h => (mem_filter.mp h).2)
      have second := shift_second (s\t) (by
        intro x hx
        obtain ⟨ms,mt⟩ := mem_sdiff.mp hx
        have low : x.1<12 := by by_contra! no; exact mt (mem_filter.mpr ⟨ms,no⟩)
        have outside := out x ms
        simp [box,low] at outside
        exact outside)
      rw [←sum_sdiff sub]
      linarith

    have weight_upper (x : ℕ × ℕ) : (gridWeight x : ℝ) ≤ 1+tailWeight x := by
      have h := (Rat.cast_le (K:=ℝ)).mpr (weight_bounds (by omega : 7≤k) x).2
      push_cast at h
      apply h.trans
      have hpow := Nat.pow_le_pow_left hk x.2
      have le : 2^(x.1+1)*13^x.2 ≤ gridValue k x := Nat.mul_le_mul_left _ hpow
      have rle : (2:ℝ)^(x.1+1)*13^x.2 ≤ gridValue k x := by exact_mod_cast le
      have rr := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤4) (by positivity) rle
      have same : 4/((2:ℝ)^(x.1+1)*13^x.2) = tailWeight x := by
        dsimp [tailWeight]; rw [pow_succ]; simp only [div_pow,one_pow]; ring
      linarith
    have product_aux (s : Finset (ℕ × ℕ)) (f : (ℕ × ℕ)→ℝ) (pos : ∀ x,0≤f x) :
        (∏ x∈s,(1+f x)) * (1-∑ x∈s,f x) ≤ 1 := by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert x s hx ih =>
        rw [prod_insert hx,sum_insert hx]
        have ps : 0 ≤ ∏ y∈s,(1+f y) := prod_nonneg (fun y _ => by linarith [pos y])
        have ss : 0 ≤ ∑ y∈s,f y := sum_nonneg (fun y _ => pos y)
        have step : (1+f x)*(1-(f x+∑ y∈s,f y))≤1-∑ y∈s,f y := by
          nlinarith [mul_nonneg ss (pos x),sq_nonneg (f x)]
        calc
          _ = (∏ y∈s,(1+f y)) * ((1+f x)*(1-(f x+∑ y∈s,f y))) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left step ps
          _ ≤ 1 := ih

    have grid_product_upper (cert : (∏ x∈box,gridWeight x) < B)
        (s : Finset (ℕ × ℕ)) : ∏ x∈s,(gridWeight x:ℝ) < (800/799)*(B:ℝ) := by
      let t := s ∩ box
      have st : t⊆s := inter_subset_left
      have tb : t⊆box := inter_subset_right
      have tail := tail_sum (s\t) (by intro x hx b; exact (mem_sdiff.mp hx).2 (mem_inter.mpr ⟨(mem_sdiff.mp hx).1,b⟩))
      have pos (x : (ℕ × ℕ)) : 0≤tailWeight x := by unfold tailWeight; positivity
      have fpos (x : (ℕ × ℕ)) : 0 ≤ (gridWeight x : ℝ) := by exact_mod_cast (zero_le_one.trans (weight_ge_one x))
      have boxprod : ∏ x∈t,(gridWeight x : ℝ) < (B:ℝ) := by
        have lim : ∏ x∈box,(gridWeight x:ℝ) < B := by
          have c := (Rat.cast_lt (K:=ℝ)).mpr cert
          push_cast at c
          exact c
        apply lt_of_le_of_lt _ lim
        exact prod_le_prod_of_subset_of_one_le tb (fun x _ => fpos x)
          (fun x _ _ => by exact_mod_cast weight_ge_one x)
      have prelim := product_aux (s\t) tailWeight pos
      have pp : 0 ≤ ∏ x∈s\t,(1+tailWeight x) := prod_nonneg (fun y _ => by linarith [pos y])
      have rem : ∏ x∈s\t,(1+tailWeight x) ≤ 800/799 := by
        nlinarith [mul_nonneg pp (show 0≤1/800-∑ x∈s\t,tailWeight x by linarith)]
      have tailprod : ∏ x∈s\t,(gridWeight x:ℝ) ≤ 800/799 :=
        (prod_le_prod (fun x _ => fpos x) (fun x _ => weight_upper x)).trans rem
      rw [←prod_sdiff st]
      exact lt_of_le_of_lt
        (mul_le_mul_of_nonneg_right tailprod (prod_nonneg (fun x _ => fpos x)))
        (mul_lt_mul_of_pos_left boxprod (by norm_num))
    exact grid_product_upper cert s

  have root_major {z r : ℕ} (x : ℕ × ℕ) (hz : 7≤z)
      (hv : gridValue z x = r+1) (hr : 7≤r) (hrz : r≠z) (hr3 : r%3=1) (hp : r.Prime) (ok : admissible r) :
      (((r:ℝ)+1)/r)*(continuation r:ℝ) ≤ (weight (min z 1024) x:ℝ) := by
    by_cases big : 1024≤z ∧ x.2≠0
    · have k := min_eq_right big.1
      have le : gridValue 1024 x ≤ r+1 := by
        rw [←hv]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left big.1 x.2)
      have vp : 2 < gridValue 1024 x := by
        have h := Nat.le_self_pow big.2 1024
        have pos : 0 < 2^(x.1+1) := by positivity
        dsimp [gridValue]; nlinarith
      rw [k]; dsimp only [weight]; rw [if_pos ⟨rfl,big.2⟩]
      push_cast
      have b := (Rat.cast_le (K:=ℝ)).mpr (continuation_le r)
      change (continuation r:ℝ) ≤ (↑((r:ℚ)/(r-1)):ℝ) at b
      push_cast at b
      have rh : (3:ℝ)<r := by exact_mod_cast (show 3<r by omega)
      have vh : (2:ℝ)<gridValue 1024 x := by exact_mod_cast vp
      have cmp : (gridValue 1024 x:ℝ) ≤ (r:ℝ)+1 := by exact_mod_cast le
      calc
        _ ≤ ((r:ℝ)+1)/r * (r/(r-1)) := mul_le_mul_of_nonneg_left b (by positivity)
        _ = ((r:ℝ)+1)/(r-1) := div_mul_div_cancel₀ (by linarith)
        _ ≤ _ := by apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr; nlinarith
    · have val : gridValue (min z 1024) x=r+1 := by
        by_cases h : z≤1024
        · simpa [min_eq_left h] using hv
        · have zero : x.2=0 := by by_contra h0; exact big ⟨by omega,h0⟩
          simpa [gridValue,zero] using hv
      have off : ¬ (min z 1024=1024 ∧ x.2≠0) := by
        intro h; exact big ⟨by have := min_le_left z 1024; omega,h.2⟩
      have diff : r≠min z 1024 := by
        by_cases h : z≤1024
        · simpa [min_eq_left h] using hrz
        · rw [min_eq_right (by omega : 1024≤z)]
          rintro rfl
          norm_num at hp
      dsimp only [weight]; rw [if_neg off,val,Nat.add_sub_cancel,if_pos ⟨hr,diff,hr3,ok,Or.inr hp.minFac_eq⟩]
      push_cast; rfl

  have supplier_contradiction {n z P : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
      (pz : z.Prime) (hz : 7≤z) (rep : ∀ q, q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=z)
      (e3 : 3≤n.factorization z) (a : 24≤n.factorization 2) (adm : ∀ p∈n.primeFactors,3<p → p≠z → admissible p) (is5 : P=5)
      (pbig : 3<P)
      (residue : ∀ r∈n.primeFactors, 3<r → r≠z → r≠P → r%3=1)
      {B D Z : ℝ} (bpos : 0<B) (oneD : 1≤D) (dp : ((P:ℝ)+1)/P*(continuation P:ℝ) ≤ D)
      (zb : (1+(z:ℝ)^3)/(z:ℝ)^3 ≤ Z) (cap : (16777217/16777216)*(4/3*(Z*(D*B)))<2)
      (grid : ∀ s : Finset (ℕ × ℕ), (∏ x∈s,(weight (min z 1024) x:ℝ)) < B) : False := by
    classical
    have child_lt {p q : ℕ} (hp : p.Prime) (large : 3<p) (hq : q∈(p+1).primeFactors) : q<p := by
      have prime := Nat.prime_of_mem_primeFactors hq
      have div := Nat.dvd_of_mem_primeFactors hq
      have le := Nat.le_of_dvd (by omega : 0<p+1) div
      by_contra! hi
      by_cases eq : q=p
      · subst q
        exact hp.not_dvd_one ((Nat.dvd_add_iff_right dvd_rfl).mpr div)
      · have ⟨j,odd⟩ := hp.odd_of_ne_two (by omega)
        have ⟨k,odd'⟩ := prime.odd_of_ne_two (by omega)
        omega


    have collision {n a b q : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
        (ha : a∈n.primeFactors) (hb : b∈n.primeFactors) (ab : a≠b)
        (pq : q.Prime) (odd : q≠2)
        (da : q ∣ 1+a^n.factorization a) (db : q ∣ 1+b^n.factorization b) : q^2∣n := by
      let f := fun p => 1+p^n.factorization p
      have both := Finset.prod_dvd_prod_of_subset {a,b} n.primeFactors f
        (by intro z hz; simp only [mem_insert,mem_singleton] at hz; rcases hz with rfl|rfl <;> assumption)
      have div : q^2∣2*n := by
        rw [←prod_eq_two_mul unit,sq]
        apply (mul_dvd_mul da db).trans
        simpa [f,ab] using both
      have cop := ((Nat.coprime_primes pq Nat.prime_two).mpr odd).pow_left 2
      exact cop.dvd_of_dvd_mul_left div


    let potential (p : ℕ) : ℝ := (continuation p : ℝ)
    let gain (p : ℕ) : ℝ := ((p:ℝ)+1)/p
    have budget_edge {q p : ℕ} (qpos : 3<q) (hp : p.Prime) (hd : q∣p+1) (edge : 2*q≤p+1) (good : admissible p) :
        gain p * potential p ≤ potential q := by
      dsimp only [gain,potential]
      have hh := (Rat.cast_le (K := ℝ)).mpr (forest_edge qpos hp hd edge good)
      push_cast at hh
      exact hh

    have abundance_le_terminal (S : Finset ℕ) (large : ∀ q∈S,3<q)
        (I : Finset ℕ) (sub : I⊆S) (child : ℕ→ℕ)
        (into : ∀ p∈I,child p∈S) (inj : Set.InjOn child I)
        (edgePrime : ∀ p∈I,p.Prime) (edgeDvd : ∀ p∈I,child p∣p+1)
        (edge : ∀ p∈I,2*child p≤p+1) (good : ∀ p∈I,admissible p) :
        ∏ p∈S,gain p ≤ ∏ r∈S\I,(gain r * potential r) := by
      have pot (p : ℕ) (m : p∈S) : 1≤potential p := by
        have hh := (Rat.cast_le (K := ℝ)).mpr (continuation_one (large p m))
        simpa only [Rat.cast_one,potential] using hh
      have nonneg {p : ℕ} (mem : p∈S) : 0 ≤ gain p * potential p := by
        apply mul_nonneg _ (by linarith [pot p mem])
        unfold gain; positivity
      have injectprod : (∏ p∈I,potential (child p)) ≤ ∏ q∈S,potential q := by
        rw [←Finset.prod_image inj]
        apply Finset.prod_le_prod_of_subset_of_one_le
        · intro q m; obtain ⟨p,mem,rfl⟩ := mem_image.mp m; exact into p mem
        · intro q m; obtain ⟨p,mem,rfl⟩ := mem_image.mp m; linarith [pot _ (into p mem)]
        · intro q m _; exact pot q m
      have bounded : (∏ p∈I,gain p * potential p) ≤ ∏ q∈S,potential q :=
        le_trans (Finset.prod_le_prod (fun i hi => nonneg (sub hi))
          (fun p hp => budget_edge (large _ (into p hp)) (edgePrime p hp) (edgeDvd p hp) (edge p hp) (good p hp))) injectprod
      have pp : 0 < ∏ q∈S,potential q :=
        Finset.prod_pos (fun p mem => by linarith [pot p mem])
      apply le_of_mul_le_mul_right _ pp
      rw [←Finset.prod_mul_distrib,←Finset.prod_sdiff sub]
      exact mul_le_mul_of_nonneg_left bounded
        (Finset.prod_nonneg (fun i hi => nonneg (mem_sdiff.mp hi).1))

    let ordinarySet (n : ℕ) := n.primeFactors.filter (fun q => 3<q ∧ q≠z)
    let nonterminalSet (n : ℕ) := (ordinarySet n).filter (fun p => ∃ q∈(p+1).primeFactors,3<q ∧ q≠z)

    have unitary_terminal_bound (unit : Erdos1052.IsUnitaryPerfect n)
        (rep : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=z) :
        ∏ p∈ordinarySet n,gain p ≤ ∏ r∈ordinarySet n\nonterminalSet n,(gain r * potential r) := by
      classical
      let S := ordinarySet n
      let I := nonterminalSet n
      have sub : I⊆S := filter_subset ..
      have large {p} (m : p∈S) : 3<p := (mem_filter.mp m).2.1
      have pf {p} (m : p∈S) : p∈n.primeFactors := (mem_filter.mp m).1
      have exp1 {p} (m : p∈S) : n.factorization p=1 := by
        have prime := Nat.prime_of_mem_primeFactors (pf m)
        have pos := prime.factorization_pos_of_dvd unit.2.ne' (Nat.dvd_of_mem_primeFactors (pf m))
        have gt := large m
        have diff := (mem_filter.mp m).2.2
        by_contra bad
        have sq := (prime.pow_dvd_iff_le_factorization unit.2.ne').mpr (show 2≤n.factorization p by omega)
        have := (rep p).mp ⟨prime,by omega,sq⟩
        omega
      have pick (p : ℕ) (hp : p∈I) : ∃ q∈(p+1).primeFactors,3<q ∧ q≠z := (mem_filter.mp hp).2
      let child (p : ℕ) := if hp : p∈I then (pick p hp).choose else 0
      have spec (p : ℕ) (hp : p∈I) : child p∈(p+1).primeFactors ∧ 3<child p ∧ child p≠z := by
        simpa [child,hp] using (pick p hp).choose_spec
      have component {p} (hp : p∈I) : child p∣1+p^n.factorization p := by
        simpa [exp1 (sub hp),Nat.add_comm] using Nat.dvd_of_mem_primeFactors (spec p hp).1
      refine abundance_le_terminal S (fun _ m => large m) I sub child ?_ ?_ ?_ ?_ ?_ ?_
      · intro p hp
        have prime := Nat.prime_of_mem_primeFactors (spec p hp).1
        have gt := (spec p hp).2.1
        have diff := (spec p hp).2.2
        have d := (component hp).trans (Finset.dvd_prod_of_mem (fun i => 1+i^n.factorization i) (pf (sub hp)))
        rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul unit] at d
        have nd : ¬child p∣2 := by intro div; have := Nat.le_of_dvd (by decide : 0<2) div; omega
        exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨prime,(prime.dvd_mul.mp d).resolve_left nd,unit.2.ne'⟩,gt,diff⟩
      · intro p hp r hr eq
        by_contra distinct
        have gt := (spec p hp).2.1
        have diff := (spec p hp).2.2
        have prime := Nat.prime_of_mem_primeFactors (spec p hp).1
        have dup := collision unit (pf (sub hp)) (pf (sub hr)) distinct prime (by omega)
          (component hp) (eq.symm ▸ component hr)
        have := (rep _).mp ⟨prime,by omega,dup⟩
        omega
      · exact fun p hp => Nat.prime_of_mem_primeFactors (pf (sub hp))
      · exact fun p hp => Nat.dvd_of_mem_primeFactors (spec p hp).1
      · intro p hp
        have smaller := child_lt (Nat.prime_of_mem_primeFactors (pf (sub hp))) (large (sub hp)) (spec p hp).1
        have ⟨k,mul⟩ := Nat.dvd_of_mem_primeFactors (spec p hp).1
        have hk : 2≤k := by
          by_contra! h
          interval_cases k <;> simp only [Nat.mul_zero,Nat.mul_one] at mul <;> omega
        simpa [Nat.mul_comm,mul] using Nat.mul_le_mul_left (child p) hk

      · intro p h; exact adm p (pf (sub h)) (large (sub h)) (mem_filter.mp (sub h)).2.2

    have simple {q : ℕ} (mem : q∈n.primeFactors) (q2 : q≠2) (qz : q≠z) :
        n.factorization q=1 := by
      have prime := Nat.prime_of_mem_primeFactors mem
      have pos := prime.factorization_pos_of_dvd unit.2.ne' (Nat.dvd_of_mem_primeFactors mem)
      by_contra h
      exact qz ((rep q).mp ⟨prime,q2,(prime.pow_dvd_iff_le_factorization unit.2.ne').mpr (by omega)⟩)
    have onlyP {r : ℕ} (mem : r∈ordinarySet n) (ne : r≠P) : r%3=1 := by
      obtain ⟨m,h,d⟩ := mem_filter.mp mem
      exact residue r m h d ne
    let encode (p : ℕ) : (ℕ × ℕ) := ((p+1).factorization 2-1,(p+1).factorization z)

    have terminal_decode {p : ℕ} (mem : p∈ordinarySet n\nonterminalSet n) (ne : p≠P) :
        gridValue z (encode p)=p+1 := by
      obtain ⟨ord,nt⟩ := mem_sdiff.mp mem
      have pf := Nat.prime_of_mem_primeFactors (mem_filter.mp ord).1
      have large : 3<p := (mem_filter.mp ord).2.1
      have only {q} (mq : q∈(p+1).primeFactors) : q=2 ∨ q=z := by
        have lo := (Nat.prime_of_mem_primeFactors mq).two_le
        have no : ¬ (3<q ∧ q≠z) := fun h => nt (mem_filter.mpr ⟨ord,q,mq,h⟩)
        have res := onlyP ord ne
        have dvd := Nat.dvd_of_mem_primeFactors mq
        by_cases eq : q=3
        · subst q; omega
        · omega
      have two : 2∣p+1 := by
        have ⟨k,eq⟩ := pf.odd_of_ne_two (by omega)
        exact ⟨k+1,by omega⟩
      have pos := Nat.prime_two.factorization_pos_of_dvd (by omega : p+1≠0) two
      have e : (p+1).factorization 2-1+1 = (p+1).factorization 2 := by omega
      simp only [gridValue,encode,e]
      apply Nat.eq_of_factorization_eq (by positivity) (by omega)
      intro q
      rw [Nat.factorization_mul (by positivity) (by positivity),Nat.factorization_pow,
        Nat.factorization_pow,Nat.prime_two.factorization,pz.factorization]
      by_cases e2 : q=2
      · subst q; simp [Finsupp.smul_single,show 2≠z by omega,show z≠2 by omega]
      by_cases e3 : q=z
      · subst q; simp [Finsupp.smul_single,show 2≠z by omega,show z≠2 by omega]
      have absent : (p+1).factorization q=0 := by
        by_contra nz
        have memq : q∈(p+1).primeFactors := by
          rw [←Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr nz
        exact (only memq).elim e2 e3
      simp [Finsupp.smul_single,e2,e3,absent]

    let T := ordinarySet n \ nonterminalSet n
    let U := T.erase P
    have valid {q : ℕ} (m : q∈U) : q∈T ∧ q≠P := ⟨(mem_erase.mp m).2,(mem_erase.mp m).1⟩
    have inj : Set.InjOn encode U := by
      intro x hx y hy eq
      have e := congrArg (gridValue z) eq
      rw [terminal_decode (valid hx).1 (valid hx).2, terminal_decode (valid hy).1 (valid hy).2] at e
      omega
    have boundU : ∏ r∈U,(gain r*potential r) < B := by
      have bound := grid (U.image encode)
      rw [prod_image inj] at bound
      apply lt_of_le_of_lt _ bound
      apply prod_le_prod
      · intro r _; apply mul_nonneg (by dsimp [gain]; positivity)
        have m' : r∈U := by assumption
        have big := (mem_filter.mp (mem_sdiff.mp (valid m').1).1).2.1
        have h := (Rat.cast_le (K:=ℝ)).mpr (continuation_one big)
        dsimp [potential]; push_cast at h; linarith
      · intro r m
        obtain ⟨pf,big,diff⟩ := mem_filter.mp (mem_sdiff.mp (valid m).1).1
        have prime := Nat.prime_of_mem_primeFactors pf
        have d := Nat.dvd_of_mem_primeFactors pf
        have seven : 7≤r := by
          by_contra! h
          have nP := (valid m).2
          interval_cases r <;> first | omega | norm_num at prime
        exact root_major _ hz (terminal_decode (valid m).1 (valid m).2) seven diff
          (onlyP (mem_sdiff.mp (valid m).1).1 (valid m).2) prime (adm r pf big diff)
    have boundT : ∏ r∈T,(gain r*potential r) < D*(B) := by
      by_cases mem : P∈T
      · rw [←mul_prod_erase T (fun r => gain r*potential r) mem]
        have pp : (3:ℝ)<P := by exact_mod_cast pbig
        have maxP : gain P*potential P ≤ D := dp
        have pos : 0 ≤ ∏ r∈U,(gain r*potential r) := by
          apply prod_nonneg; intro r m
          have large := (mem_filter.mp (mem_sdiff.mp (valid m).1).1).2.1
          have vc := (Rat.cast_le (K:=ℝ)).mpr (continuation_one large)
          push_cast at vc
          exact mul_nonneg (by dsimp [gain]; positivity) (by dsimp [potential]; linarith)
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right maxP pos) (mul_lt_mul_of_pos_left boundU (by linarith))
      · have same : U=T := erase_eq_of_notMem mem
        rw [←same]
        have pp : (3:ℝ)<P := by exact_mod_cast pbig
        have leD : 1≤D := oneD
        exact lt_of_lt_of_le boundU (le_mul_of_one_le_left bpos.le leD)
    have ordBound := (unitary_terminal_bound unit rep).trans_lt boundT
    let component (q e : ℕ) : ℝ := (1+(q:ℝ)^e)/(q:ℝ)^e
    have nz := unit.2.ne'
    have m2 : 2∈n.primeFactors := by rw [←Nat.support_factorization,Finsupp.mem_support_iff]; omega
    have sqz := ((rep z).mpr rfl).2.2
    have ez := (pz.pow_dvd_iff_le_factorization nz).mp sqz
    have mz : z∈n.primeFactors := by rw [←Nat.support_factorization,Finsupp.mem_support_iff]; omega
    have pr : ∏ q∈n.primeFactors,(1+(q:ℝ)^n.factorization q)=2*n := by exact_mod_cast prod_eq_two_mul unit
    have pdn : ∏ q∈n.primeFactors,(q:ℝ)^n.factorization q=n := by exact_mod_cast prod_primeFactors_pow_self nz
    have val : ∏ q∈n.primeFactors,component q (n.factorization q)=2 := by
      simp only [component,prod_div_distrib,pr,pdn]; field_simp
    let enlarged := insert 3 n.primeFactors
    have m3 : 3∈enlarged := mem_insert_self ..
    have split : enlarged=insert 2 (insert 3 (insert z (ordinarySet n))) := by
      ext q
      by_cases q3 : q=3
      · subst q; simp [enlarged]
      by_cases q2 : q=2
      · subst q; simp [enlarged,m2]
      by_cases qz : q=z
      · subst q; simp [enlarged,mz]
      simp only [enlarged,ordinarySet,mem_insert,q2,q3,qz,mem_filter,false_or,not_false_eq_true,and_true,iff_self_and]
      intro m; have := (Nat.prime_of_mem_primeFactors m).two_le; omega
    have zs : z∉ordinarySet n := by simp [ordinarySet]
    have ts : 3∉insert z (ordinarySet n) := by simp [ordinarySet,show 3≠z by omega]
    have ss : 2∉insert 3 (insert z (ordinarySet n)) := by simp [ordinarySet,show 2≠z by omega]
    let actual (q : ℕ) := if q=3 then (4/3:ℝ) else component q (n.factorization q)
    have val' : 2 ≤ ∏ q∈enlarged,actual q := by
      by_cases m : 3∈n.primeFactors
      · have eq : enlarged = n.primeFactors := insert_eq_of_mem m
        rw [eq,←val]
        apply le_of_eq
        apply prod_congr rfl
        intro q h
        by_cases q3 : q=3
        · subst q; norm_num [actual,component,simple m (by decide) (by omega)]
        · simp [actual,q3]
      · rw [show enlarged=insert 3 n.primeFactors from rfl,prod_insert m]
        have eq : ∏ q∈n.primeFactors,actual q = 2 := by
          rw [←val]; apply prod_congr rfl
          intro q h; have ne : q≠3 := fun eq => m (eq ▸ h); simp [actual,ne]
        rw [eq]; norm_num [actual]
    rw [split,prod_insert ss,prod_insert ts,prod_insert zs] at val'
    simp only [actual,if_neg (show 2≠3 by decide),if_pos rfl,if_neg (show z≠3 by omega)] at val'
    have agree (r : ℕ) (m : r∈ordinarySet n) : component r (n.factorization r)=gain r := by
      obtain ⟨pf,big,diff⟩ := mem_filter.mp m
      simp [simple pf (by omega) diff,component,gain,add_comm]
    have agree' (r : ℕ) (m : r∈ordinarySet n) :
        (if r=3 then (4/3:ℝ) else component r (n.factorization r)) = gain r := by
      have h := (mem_filter.mp m).2.1
      rw [if_neg (by omega),agree r m]
    rw [prod_congr rfl agree'] at val'
    have upper (q e d : ℕ) (hq : 1<q) (hh : d≤e) : component q e ≤ component q d := by
      have hq' : (1:ℝ)<q := by exact_mod_cast hq
      have pw := pow_le_pow_right₀ (le_of_lt hq') hh
      dsimp [component]; apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr; nlinarith
    have b2 := upper 2 _ 24 (by decide) a
    have bz := upper z _ 3 (by omega) e3
    have pos (q e : ℕ) : 0≤component q e := by dsimp [component]; positivity
    have pg : 0≤∏ r∈ordinarySet n,gain r := prod_nonneg (fun r _ => by dsimp [gain]; positivity)
    have total := mul_le_mul b2 (mul_le_mul_of_nonneg_left
      (mul_le_mul (bz.trans zb) ordBound.le pg (le_trans (pos z 3) zb)) (by norm_num : (0:ℝ)≤4/3))
      (mul_nonneg (by norm_num : (0:ℝ)≤4/3) (mul_nonneg (pos z _) pg)) (pos 2 24)
    have hh := val'.trans total
    norm_num [component] at hh cap ⊢ <;> linarith

  have impossible {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
      (rep : UniqueCore n 13) (m5 : 5∈n.primeFactors)
      (a : 24≤n.factorization 2) (am : n.factorization 2%4=2) : False := by
    classical
    have m2 : 2∈n.primeFactors := by rw [←Nat.support_factorization,Finsupp.mem_support_iff]; omega
    have src := five_source am
    obtain ⟨p13,_,square⟩ := (rep 13).mpr rfl
    have e2 := (p13.pow_dvd_iff_le_factorization hn.2.ne').mp square
    have m13 : 13∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨p13,(by decide : 13∣13^2).trans square,hn.2.ne'⟩
    have nofive {p : ℕ} (mp : p∈n.primeFactors) (ne : 2≠p) : ¬5∣1+p^n.factorization p := by
      intro dv
      have sq := collision hn m2 mp ne (by decide : Nat.Prime 5) (by decide) src dv
      exact (by decide : (5:ℕ)≠13) ((rep 5).mp ⟨by decide,by decide,sq⟩)
    have e3 : 3≤n.factorization 13 := by
      by_contra! low
      have e : n.factorization 13=2 := by omega
      exact nofive m13 (by decide) (by rw [e]; decide)
    have res := unique_residue hn (by decide : 7≤13) rep m5 (by decide) (by decide) (by decide)
    have adm (p : ℕ) (mp : p∈n.primeFactors) (big : 3<p) (diff : p≠13) : admissible p := by
      have e := simple_exp hn rep mp (by omega) diff
      refine ⟨or_iff_not_imp_left.mpr (res p mp big diff),diff,?_,?_⟩
      · intro dv; exact nofive mp (by omega) (by simpa [e,add_comm] using dv)
      · intro dv
        have sq := simple_div hn rep mp (by omega) diff (by decide : Nat.Coprime 49 2) dv
        exact (by decide : (7:ℕ)≠13) ((rep 7).mp ⟨by decide,by decide,sq⟩)
    apply supplier_contradiction hn p13 (by decide) rep e3 a adm (P:=5) rfl (by decide) res
      (B := (800/799)*(1246637/1000000)) (D := 6/5) (Z := (1+(13:ℝ)^3)/13^3)
      (by norm_num) (by norm_num) ?_ (le_refl _) (by norm_num) ?_
    · rw [show continuation 5=1 by dsimp only [continuation,keys,baseline]; decide +kernel]; norm_num
    · intro s
      have h := terminal_grid_upper (by decide) _ box_cert (by norm_num) s
      push_cast at h
      exact h
  exact impossible h r m5 a m

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime → 11 ≤ z → z < 65 → z ≠ 13 →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    (z % 3 = 2 → Even (n.factorization z)) →
    padicValNat 2 n % 20 ≠ 10 → (z ≠ 29 → padicValNat 2 n % 28 ≠ 14) →
    padicValNat 2 n % 4 = 2 → ¬ 3 ∣ 1 + z ^ n.factorization z →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 13 ∣ n →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime → 11 ≤ z → z ∈ ([71, 79, 83, 97, 103, 131, 137, 139, 157, 173, 197, 199, 211, 227, 229, 263, 271, 281, 293, 307, 331, 337, 367, 379, 439, 547, 577] : List ℕ) →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    (z % 3 = 2 → Even (n.factorization z)) →
    padicValNat 2 n % 20 ≠ 10 → (z ≠ 29 → padicValNat 2 n % 28 ≠ 14) →
    padicValNat 2 n % 4 = 2 → ¬ 3 ∣ 1 + z ^ n.factorization z →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 13 ∣ n →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R2.H1 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max 23 (max A B),?_⟩
  intro n h z zp lo hi r e c1 c2 am c3 d3 d5 d7 d13
  by_cases small : padicValNat 2 n ≤ 23
  · exact small.trans (le_max_left ..)
  have a : 24≤n.factorization 2 := by rw [Nat.factorization_def n Nat.prime_two]; omega
  have m : n.factorization 2%4=2 := by rwa [Nat.factorization_def n Nat.prime_two]
  have mem {q : ℕ} (p : q.Prime) (d : q∣n) := Nat.mem_primeFactors.mpr ⟨p,d,h.2.ne'⟩
  have b : ({3,5,7,13} : Finset ℕ)⊆n.primeFactors := by
    intro q mq
    simp only [mem_insert,mem_singleton] at mq
    rcases mq with rfl|rfl|rfl|rfl
    · exact mem (by decide) d3
    · exact mem (by decide) d5
    · exact mem (by decide) d7
    · exact mem (by decide) d13
  have z13 : z≠13 := by rintro rfl; exact exclude_thirteen h r (mem (by decide) d5) a m
  by_cases low : z<65
  · exact (hA n h z zp lo low z13 r e c1 c2 am c3 d3 d5 d7 d13).trans ((le_max_left A B).trans (le_max_right ..))
  · exact (hB n h z zp lo (classify_large h r b a m (by omega)) r e c1 c2 am c3 d3 d5 d7 d13).trans ((le_max_right A B).trans (le_max_right ..))
end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R2_H1_R1
