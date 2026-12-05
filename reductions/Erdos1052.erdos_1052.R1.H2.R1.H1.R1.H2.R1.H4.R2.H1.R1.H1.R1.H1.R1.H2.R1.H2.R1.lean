import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1_H1_R1_H2_R1

/-! Every large prime divisor of the binary seed occurs exactly once on the
right of the pool balance. It belongs to the pool and cannot divide any
shifted pool prime as well. Explicit forbidden divisors then exclude fourteen
possible prime factors of the odd part of the binary exponent. The remaining
count is separated into binary-seed divisors and primes supplied by a strictly
larger member of the pool. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1

private theorem kernel_support {q c : ℕ} {W : Finset ℕ}
    (hq : q.Prime) (hc : ¬ q ∣ c) (hW : ∀ r ∈ W, r.Prime) :
    (q ∣ c * ∏ r ∈ W, r → q ∈ W) ∧ ¬ q^2 ∣ c * ∏ r ∈ W, r := by
  have hit {V : Finset ℕ} (hp : ∀ r ∈ V, r.Prime) (hd : q ∣ ∏ r ∈ V, r) : q ∈ V := by
    obtain ⟨r,hr,hd⟩ := (hq.prime.dvd_finsetProd_iff _).mp hd
    rwa [(Nat.prime_dvd_prime_iff_eq hq (hp r hr)).mp hd]
  have member (hd : q ∣ c * ∏ r ∈ W, r) : q ∈ W := hit hW ((hq.dvd_mul.mp hd).resolve_left hc)
  refine ⟨member, ?_⟩
  intro hsq
  have hqW := member ((dvd_pow_self q (by decide : 2 ≠ 0)).trans hsq)
  rw [← Finset.mul_prod_erase W (fun r : ℕ => r) hqW] at hsq
  have hsq' : q*q ∣ q*(c*∏ r ∈ W.erase q,r) := by simpa only [pow_two, Nat.mul_left_comm c q] using hsq
  have d := (Nat.dvd_of_mul_dvd_mul_left hq.pos hsq')
  have gone : q ∈ W.erase q := hit (fun r hr => hW r (Finset.mem_of_mem_erase hr)) ((hq.dvd_mul.mp d).resolve_left hc)
  exact (Finset.mem_erase.mp gone).1 rfl

private theorem constants_coprime {q i j v : ℕ} (b : Bool)
    (hp : q.Prime) (hbig : 1783 ≤ q) (hv : v ∣ 131347) :
    ¬ q ∣ 2^i*257^j*v*(if b then 991 else 1) := by
  have small {k : ℕ} (pos : 0<k) (lt : k < 1783) : ¬ q ∣ k :=
    fun h => (not_le_of_gt (lt_of_lt_of_le lt hbig)) (Nat.le_of_dvd pos h)
  have nv : ¬ q ∣ v := by
    intro h
    have hd := h.trans hv
    rw [show (131347 : ℕ) = 19*31*223 by decide] at hd
    rcases hp.dvd_mul.mp hd with h | h
    · rcases hp.dvd_mul.mp h with h | h
      · exact small (by decide) (by decide) h
      · exact small (by decide) (by decide) h
    · exact small (by decide) (by decide) h
  intro h
  rcases hp.dvd_mul.mp h with h | h
  · rcases (hp.dvd_mul.mp h).resolve_right nv |> hp.dvd_mul.mp with h | h
    · exact small (by decide) (by decide) (hp.dvd_of_dvd_pow h)
    · exact small (by decide) (by decide) (hp.dvd_of_dvd_pow h)
  · cases b <;> exact small (by decide) (by decide) h

private theorem ledger {a i j u v q : ℕ} {b : Bool} {W : Finset ℕ}
    (hw : ∀ r ∈ W, r.Prime) (hp : q.Prime) (hbig : 1783 ≤ q)
    (hv : v ∣ 131347) (eqn :
      (2^a+1)*2^u*(if b then 991+1 else 1)*(∏ r ∈ W,(r+1)) =
      2^i*257^j*v*(if b then 991 else 1)*(∏ r ∈ W,r)) :
    (q ∣ 2^a+1 → q ∈ W ∧ ¬q^2∣2^a+1 ∧ ∀ r ∈ W, ¬ q ∣ r+1) ∧
    (q ∈ W → q ∣ 2^a+1 ∨ ∃ r ∈ W, 2*q ≤ r+1 ∧ q ∣ r+1) := by
  let C := 2^i*257^j*v*(if b then 991 else 1)
  have hc := kernel_support hp (constants_coprime (i:=i) (j:=j) b hp hbig hv) hw
  have dseed : 2^a+1 ∣ C * ∏ r ∈ W,r := by
    rw [← eqn]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
  have disjoint (hs : q ∣ 2^a+1) (r : ℕ) (hr : r ∈ W) (hd : q ∣ r+1) : False := by
    have hq := Nat.mul_dvd_mul hs (hd.trans (Finset.dvd_prod_of_mem (fun x : ℕ => x+1) hr))
    have hdiv : (2^a+1)*(∏ r ∈ W,(r+1)) ∣ C * ∏ r ∈ W,r := by
      rw [← eqn]
      exact ⟨2^u*(if b then 991+1 else 1),by ring⟩
    exact hc.2 ((show q^2 ∣ _ by simpa only [pow_two] using hq).trans hdiv)
  refine ⟨fun h => ⟨hc.1 (h.trans dseed),(fun hq => hc.2 (hq.trans dseed)),disjoint h⟩, ?_⟩
  intro hqw
  have hR : q ∣ C * ∏ r ∈ W,r := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun r : ℕ => r) hqw) _
  rw [show C * ∏ r ∈ W,r = _ from eqn.symm] at hR
  have small {k : ℕ} (pos : 0<k) (lt : k < 1783) : ¬ q ∣ k :=
    fun h => (not_le_of_gt (lt_of_lt_of_le lt hbig)) (Nat.le_of_dvd pos h)
  rcases hp.dvd_mul.mp hR with h | h
  · rcases hp.dvd_mul.mp h with h | h
    · rcases hp.dvd_mul.mp h with h | h
      · exact Or.inl h
      · exact False.elim (small (by decide) (by decide) (hp.dvd_of_dvd_pow h))
    · cases b <;> exact False.elim (small (by decide) (by decide) h)
  · obtain ⟨r,hr,hd⟩ := (hp.prime.dvd_finsetProd_iff (fun r : ℕ => r+1)).mp h
    have hne : r+1 ≠ q := by
      intro e
      have ho := hp.odd_of_ne_two (by omega)
      have hro := (hw r hr).eq_two_or_odd
      rcases hro with hh | hh
      · omega
      · have qm := Nat.odd_iff.mp ho
        omega
    obtain ⟨k,hk⟩ := hd
    have hk2 : 2 ≤ k := by
      by_contra! h
      interval_cases k
      · simp at hk
      · exact hne (by simpa using hk)
    exact Or.inr ⟨r,hr,by rw [hk,mul_comm q]; gcongr, ⟨k,hk⟩⟩

private theorem forbid_factor {a d q : ℕ}
    (ha : a % 16 = 8)
    (hp : q.Prime) (hbig : 1783 ≤ q)
    (hres : (2 : ZMod q)^(8*d) = -1)
    (hbad : 3 ∣ q+1 ∨ 5 ∣ q+1 ∨ 7 ∣ q+1)
    (hadmit : ∀ p, p.Prime → 1783 ≤ p → p ∣ 2^a+1 →
      ¬3∣p+1 ∧ ¬5∣p+1 ∧ ¬7∣p+1) :
    ¬ d ∣ a/8 := by
  intro hdv
  obtain ⟨k,hk⟩ := hdv
  have ha8 : a = 8 * (a/8) := by omega
  have hm : Odd (a/8) := Nat.odd_iff.mpr (by omega)
  rw [hk, Nat.odd_mul] at hm
  have hq : q ∣ 2^(8*d)+1 := by
    apply (ZMod.natCast_eq_zero_iff _ q).mp
    push_cast
    rw [hres]
    exact neg_add_cancel 1
  have hc : 2^(8*d)+1 ∣ 2^a+1 := by
    have he : a = (8*d)*k := by calc a = 8*(a/8) := ha8
                                    _ = (8*d)*k := by rw [hk, Nat.mul_assoc]
    rw [he, pow_mul (2 : ℕ) (8*d) k]
    simpa only [one_pow] using hm.2.nat_add_dvd_pow_add_pow (2^(8*d)) 1
  obtain ⟨h3,h5,h7⟩ := hadmit q hp hbig (hq.trans hc)
  exact hbad.elim h3 (fun h => h.elim h5 h7)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem divisor_sieve {a : ℕ} (ha : a%16=8)
    (h : ∀ p, p.Prime → 1783 ≤ p → p ∣ 2^a+1 → ¬3∣p+1 ∧ ¬5∣p+1 ∧ ¬7∣p+1) :
    ∀ d ∈ ([67, 97, 113, 131, 163, 173, 191, 193, 211, 223, 227, 229, 233, 239] : List ℕ), ¬ d ∣ a/8 := by
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact forbid_factor (q := 4289) ha (by norm_num1) (by decide) (by reduce_mod_char) (by decide) h
  · exact forbid_factor (q := 782209) ha (by norm_num1) (by decide) (by reduce_mod_char) (by decide) h
  · exact forbid_factor (q := 3617) ha (by norm_num1) (by decide) (by reduce_mod_char) (by decide) h
  · exact forbid_factor (q := 1211489) ha (by norm_num1) (by decide) (by reduce_mod_char) (by decide) h
  · exact forbid_factor (q := 41729) ha (by norm_num1) (by decide) (by reduce_mod_char) (by decide) h
  · exact forbid_factor (q := 166081) ha (by norm_num1) (by decide) (by reduce_mod_char) (by decide) h
  · exact forbid_factor (q := 6113) ha (by norm_num1) (by decide) (by reduce_mod_char) (by decide) h
  · exact forbid_factor (q := 37057) ha (by norm_num1) (by decide) (by reduce_mod_char) (by decide) h
  · exact forbid_factor (q := 94529) ha (by norm_num1) (by decide) (by reduce_mod_char) (by decide) h
  · exact forbid_factor (q := 784961) ha (by norm_num1) (by decide) (by reduce_mod_char) (by decide) h
  · exact forbid_factor (q := 50849) ha (by norm_num1) (by decide) (by reduce_mod_char) (by decide) h
  · exact forbid_factor (q := 43969) ha (by norm_num1) (by decide) (by reduce_mod_char) (by decide) h
  · exact forbid_factor (q := 7457) ha (by norm_num1) (by decide) (by reduce_mod_char) (by decide) h
  · exact forbid_factor (q := 7649) ha (by norm_num1) (by decide) (by reduce_mod_char) (by decide) h

def H1 : Prop := ∃ C : ℕ, ∀ (a e i j : ℕ) (T W : Finset ℕ) (b : Bool),
    a%16=8 → W⊆T → 488≤a → ¬257∣a → (∀ k : ℕ, k.Prime → k∣a/8 → 61≤k) →
    0<e → 1024∣e → 8*j≤a → e=1+∑ r∈T,(r+1).factorization 257 → 178≤j →
    (∀ r∈T, 1783≤r ∧ r.Prime ∧ ¬3∣r+1 ∧ ¬5∣r+1 ∧ ¬7∣r+1) →
    (∀ r∈T, (∀ t∈T,r≤t) → r<8192 → r∈([1783,4111,7927,8191] : List ℕ)) →
    j=1+∑ r∈W,(r+1).factorization 257 →
    (2^a+1)*(257^e+1)*2^23*(∏ z ∈ T, (z+1)) = 2^(a+1)*257^e*4198867*(∏ z ∈ T, z) →
    (∃ u v : ℕ, (u,v)∈([(0,1),(5,19),(8,223),(5,31),(13,19*223),(10,19*31),(13,223*31),(18,131347)] : List (ℕ × ℕ)) ∧
      (2^a+1)*2^u*(if b then 991+1 else 1)*(∏ z ∈ W, (z+1)) =
        2^i*257^j*v*(if b then 991 else 1)*(∏ z ∈ W, z)) →
    (∀ q : ℕ, q.Prime → 1783≤q → q∣2^a+1 → q∈W ∧ ¬q^2∣2^a+1 ∧ ∀ r∈W, ¬q∣r+1) →
    (∀ d∈([67,97,113,131,163,173,191,193,211,223,227,229,233,239] : List ℕ), ¬ d∣a/8) →
    ((2^a+1).primeFactors.filter (fun q => 1783 ≤ q ∧ 257 ∣ q+1)).card ≤ C

def H2 : Prop := ∃ C : ℕ, ∀ (a e i j : ℕ) (T W : Finset ℕ) (b : Bool),
    a%16=8 → W⊆T → 488≤a → ¬257∣a → (∀ k : ℕ, k.Prime → k∣a/8 → 61≤k) →
    0<e → 1024∣e → 8*j≤a → e=1+∑ r∈T,(r+1).factorization 257 → 178≤j →
    (∀ r∈T, 1783≤r ∧ r.Prime ∧ ¬3∣r+1 ∧ ¬5∣r+1 ∧ ¬7∣r+1) →
    (∀ r∈T, (∀ t∈T,r≤t) → r<8192 → r∈([1783,4111,7927,8191] : List ℕ)) →
    j=1+∑ r∈W,(r+1).factorization 257 →
    (2^a+1)*(257^e+1)*2^23*(∏ z ∈ T, (z+1)) = 2^(a+1)*257^e*4198867*(∏ z ∈ T, z) →
    (∃ u v : ℕ, (u,v)∈([(0,1),(5,19),(8,223),(5,31),(13,19*223),(10,19*31),(13,223*31),(18,131347)] : List (ℕ × ℕ)) ∧
      (2^a+1)*2^u*(if b then 991+1 else 1)*(∏ z ∈ W, (z+1)) =
        2^i*257^j*v*(if b then 991 else 1)*(∏ z ∈ W, z)) →
    (∀ q : ℕ, q.Prime → 1783≤q → q∣2^a+1 → q∈W ∧ ¬q^2∣2^a+1 ∧ ∀ r∈W, ¬q∣r+1) →
    (∀ d∈([67,97,113,131,163,173,191,193,211,223,227,229,233,239] : List ℕ), ¬ d∣a/8) →
    (W.filter (fun q => 257∣q+1 ∧ ∃ r ∈ W, 2*q ≤ r+1 ∧ q ∣ r+1)).card ≤ C

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  classical
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨A+B, ?_⟩
  intro a e i j T W b ha hWT h488 hnt hprime he h1024 hj hval hjmin hT hmin hW ht hcut
  obtain ⟨u,v,hv,eqn⟩ := hcut
  have hav : v ∣ 131347 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hv
    rcases hv with h|h|h|h|h|h|h|h <;> rw [h.2] <;> decide
  have info (q : ℕ) (hq : q.Prime) (hbig : 1783 ≤ q) :=
    ledger (fun r hr => (hT r (hWT hr)).2.1) hq hbig hav eqn
  have good : (∀ q : ℕ, q.Prime → 1783≤q → q∣2^a+1 → q∈W ∧ ¬q^2∣2^a+1 ∧ ∀ r∈W, ¬q∣r+1) := fun q hq hbig => (info q hq hbig).1
  have forbidden := divisor_sieve ha (fun q hq hbig hd => (hT q (hWT (good q hq hbig hd).1)).2.2)
  have boundA := hA a e i j T W b ha hWT h488 hnt hprime he h1024 hj hval hjmin hT hmin hW ht ⟨u,v,hv,eqn⟩ good forbidden
  have boundB := hB a e i j T W b ha hWT h488 hnt hprime he h1024 hj hval hjmin hT hmin hW ht ⟨u,v,hv,eqn⟩ good forbidden
  let U := ((2^a+1).primeFactors.filter (fun q => 1783 ≤ q ∧ 257 ∣ q+1))
  let V := (W.filter (fun q => 257∣q+1 ∧ ∃ r ∈ W, 2*q ≤ r+1 ∧ q ∣ r+1))
  have sub : W.filter (fun r => 257∣r+1) ⊆ U ∪ V := by
    intro q hq
    obtain ⟨hqW,hd⟩ := Finset.mem_filter.mp hq
    have ⟨hbig,hp,_⟩ := hT q (hWT hqW)
    rcases (info q hp hbig).2 hqW with hseed | hidden
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hseed,by positivity⟩,hbig,hd⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hqW,hd,hidden⟩)
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add boundA boundB))

theorem necessary : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1_H1_R1_H2_R1.H2 → H1 ∧ H2 := by
  classical
  rintro ⟨C,h⟩
  constructor <;> refine ⟨C, ?_⟩
  · intro a e i j T W b ha hWT h488 hnt hprime he h1024 hj hval hjmin hT hmin hW ht hcut good _
    apply le_trans (Finset.card_le_card ?_) (h a e i j T W b ha hWT h488 hnt hprime he h1024 hj hval hjmin hT hmin hW ht hcut)
    intro q hq
    obtain ⟨hqP,hbig,hd⟩ := Finset.mem_filter.mp hq
    obtain ⟨hp,hs,_⟩ := Nat.mem_primeFactors.mp hqP
    exact Finset.mem_filter.mpr ⟨(good q hp hbig hs).1,hd⟩
  · intro a e i j T W b ha hWT h488 hnt hprime he h1024 hj hval hjmin hT hmin hW ht hcut _ _
    apply le_trans (Finset.card_le_card ?_) (h a e i j T W b ha hWT h488 hnt hprime he h1024 hj hval hjmin hT hmin hW ht hcut)
    intro q hq
    obtain ⟨hqW,hd,_⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨hqW,hd⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
