import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R2
import Mathlib

/-! When eleven divides n, odd multiples of 15 or 105 in the exponent of 17
force large powers of two in that exponent. Each excluded level has a short
chain of distinct ordinary prime-power contributions supplying a square. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R2_H2_R2
open Finset
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (one_add_pow_dvd_of_odd_mul)

private theorem powMod_eq (v : ℕ) : ∀ (f b e : ℕ), e < 16 ^ f → (@Nat.rec (fun _ => ℕ → ℕ) (fun _ => 1 % v) (fun _ ih₂ e₂ => ih₂ (e₂ / 16) ^ 16 * b ^ (e₂ % 16) % v) f e) = b ^ e % v
  | 0, b, e, h => by
    have he : e = 0 := by
      rw [pow_zero] at h
      omega
    rw [he, pow_zero]
    rfl
  | f + 1, b, e, h => by
    have hlt : e / 16 < 16 ^ f := by
      rw [pow_succ] at h
      omega
    show (@Nat.rec (fun _ => ℕ → ℕ) (fun _ => 1 % v) (fun _ ih₂ e₂ => ih₂ (e₂ / 16) ^ 16 * b ^ (e₂ % 16) % v) f (e / 16)) ^ 16 * b ^ (e % 16) % v = b ^ e % v
    rw [powMod_eq v f b (e / 16) hlt]
    conv_rhs => rw [← Nat.div_add_mod e 16, pow_add, pow_mul']
    rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]

private theorem residue_div (v f b e : ℕ) (hv : 1<v) (lt : e < 16^f)
    (cert : (@Nat.rec (fun _ => ℕ → ℕ) (fun _ => 1 % v) (fun _ ih₂ e₂ => ih₂ (e₂ / 16) ^ 16 * b ^ (e₂ % 16) % v) f e)=v-1) : v ∣ 1+b^e := by
  have h := (powMod_eq v f b e lt).symm.trans cert
  apply Nat.dvd_of_mod_eq_zero
  rw [Nat.add_mod,h,Nat.mod_eq_of_lt hv,show 1+(v-1)=v by omega,Nat.mod_self]

private theorem next_divisor {d e : ℕ} (pos : 0<d) (hd : d∣e) (h : e%(2*d)≠d) : 2*d∣e := by
  obtain ⟨u,hu⟩ := hd
  rcases Nat.even_or_odd u with ⟨k,hk⟩ | ⟨k,hk⟩
  · exact ⟨k,by rw [hu,hk]; ring⟩
  · exfalso
    apply h
    rw [show e=d+(2*d)*k by rw [hu,hk]; ring,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega)]

private lemma prime_divisor_in_list {p : ℕ} (hp : p.Prime) (fs : List (ℕ × ℕ))
    (hd : p ∣ (fs.map fun f => f.1 ^ f.2).prod) : ∃ f ∈ fs, p ∣ f.1 := by
  induction fs with
  | nil => exact (hp.not_dvd_one (by simpa using hd)).elim
  | cons f fs ih =>
    simp only [List.map_cons, List.prod_cons] at hd
    rcases hp.dvd_mul.mp hd with h | h
    · exact ⟨f, List.mem_cons_self, hp.dvd_of_dvd_pow h⟩
    · obtain ⟨g, hg, hpg⟩ := ih h
      exact ⟨g, List.mem_cons_of_mem _ hg, hpg⟩

private lemma certify_prime (p : ℕ) (a : ZMod p) (fs : List (ℕ × ℕ))
    (product : (fs.map fun f => f.1 ^ f.2).prod = p - 1)
    (verify : ∀ f ∈ fs, f.1.Prime ∧ a ^ ((p - 1) / f.1) ≠ 1)
    (full_power : a ^ (p - 1) = 1) : p.Prime := by
  refine lucas_primality p a full_power ?_
  intro q hq hdiv
  rw [← product] at hdiv
  obtain ⟨f, hfs, hqf⟩ := prime_divisor_in_list hq fs hdiv
  obtain ⟨hf, hpower⟩ := verify f hfs
  rw [(Nat.prime_dvd_prime_iff_eq hq hf).mp hqf]
  exact hpower

private theorem lucas_checked (p g f : ℕ) (fs : List (ℕ × ℕ))
    (hp : 1 < p) (lt : p < 16^f) (fac : (fs.map fun x => x.1 ^ x.2).prod = p-1)
    (pp : ∀ w ∈ fs, w.1.Prime)
    (checked : let value := fun e : ℕ => (@Nat.rec (fun _ => ℕ → ℕ) (fun _ => 1 % p) (fun _ ih₂ e₂ => ih₂ (e₂ / 16) ^ 16 * g ^ (e₂ % 16) % p) f e)
               value (p-1) = 1 ∧ ∀ w ∈ fs, value ((p-1)/w.1) ≠ 1) : p.Prime := by
  let value := fun e : ℕ => (@Nat.rec (fun _ => ℕ → ℕ) (fun _ => 1 % p) (fun _ ih₂ e₂ => ih₂ (e₂ / 16) ^ 16 * g ^ (e₂ % 16) % p) f e)
  change value (p-1) = 1 ∧ ∀ w ∈ fs, value ((p-1)/w.1) ≠ 1 at checked
  have power (e : ℕ) (he : e < 16^f) : ((g : ZMod p)^e = 1) ↔ value e = 1 := by
    rw [show value e = g ^ e % p from powMod_eq p f g e he]
    simpa only [Nat.cast_pow,Nat.cast_one,Nat.mod_eq_of_lt hp] using
      ZMod.natCast_eq_natCast_iff' (g^e) 1 p
  apply certify_prime p (g : ZMod p) fs fac
  · intro w hw
    exact ⟨pp w hw,fun bad => checked.2 w hw ((power _
      ((Nat.div_le_self _ _).trans_lt ((Nat.sub_le p 1).trans_lt lt))).mp bad)⟩
  · exact (power _ ((Nat.sub_le p 1).trans_lt lt)).mpr checked.1


set_option maxRecDepth 8192 in
private theorem primeCert4169729 : Nat.Prime 4169729 := by
  refine lucas_checked 4169729 3 6 [(2, 13), (509, 1)] (by decide) (by decide +kernel)
    (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 509)

set_option maxRecDepth 8192 in
private theorem primeCert163841 : Nat.Prime 163841 := by
  refine lucas_checked 163841 3 5 [(2, 15), (5, 1)] (by decide) (by decide +kernel)
    (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 5)

set_option maxRecDepth 8192 in
private theorem primeCert786433 : Nat.Prime 786433 := by
  refine lucas_checked 786433 10 5 [(2, 18), (3, 1)] (by decide) (by decide +kernel)
    (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)

set_option maxRecDepth 8192 in
private theorem primeCert14155777 : Nat.Prime 14155777 := by
  refine lucas_checked 14155777 7 6 [(2, 19), (3, 3)] (by decide) (by decide +kernel)
    (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)

set_option maxRecDepth 8192 in
private theorem primeCert8650753 : Nat.Prime 8650753 := by
  refine lucas_checked 8650753 10 6 [(2, 18), (3, 1), (11, 1)] (by decide) (by decide +kernel)
    (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 11)

set_option maxRecDepth 8192 in
private theorem primeCert32660520961 : Nat.Prime 32660520961 := by
  refine lucas_checked 32660520961 11 9 [(2, 19), (3, 1), (5, 1), (4153, 1)] (by decide) (by decide +kernel)
    (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 5)
  · exact (by norm_num : Nat.Prime 4153)

set_option maxRecDepth 8192 in
private theorem primeCert16330260481 : Nat.Prime 16330260481 := by
  refine lucas_checked 16330260481 11 9 [(2, 18), (3, 1), (5, 1), (4153, 1)] (by decide) (by decide +kernel)
    (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 5)
  · exact (by norm_num : Nat.Prime 4153)

set_option maxRecDepth 8192 in
private theorem primeCert410143 : Nat.Prime 410143 := by
  refine lucas_checked 410143 3 5 [(2, 1), (3, 1), (17, 1), (4021, 1)] (by decide) (by decide +kernel)
    (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 17)
  · exact (by norm_num : Nat.Prime 4021)

set_option maxRecDepth 8192 in
private theorem primeCert2460859 : Nat.Prime 2460859 := by
  refine lucas_checked 2460859 2 6 [(2, 1), (3, 1), (410143, 1)] (by decide) (by decide +kernel)
    (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact primeCert410143

set_option maxRecDepth 8192 in
private theorem primeCert103356079 : Nat.Prime 103356079 := by
  refine lucas_checked 103356079 6 7 [(2, 1), (3, 1), (7, 1), (2460859, 1)] (by decide) (by decide +kernel)
    (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 7)
  · exact primeCert2460859

set_option maxRecDepth 8192 in
private theorem primeCert7340033 : Nat.Prime 7340033 := by
  refine lucas_checked 7340033 3 6 [(2, 20), (7, 1)] (by decide) (by decide +kernel)
    (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 7)

set_option maxRecDepth 8192 in
private theorem primeCert639631361 : Nat.Prime 639631361 := by
  refine lucas_checked 639631361 6 8 [(2, 21), (5, 1), (61, 1)] (by decide) (by decide +kernel)
    (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 5)
  · exact (by norm_num : Nat.Prime 61)

set_option maxRecDepth 8192 in
private theorem primeCert666894337 : Nat.Prime 666894337 := by
  refine lucas_checked 666894337 5 8 [(2, 22), (3, 1), (53, 1)] (by decide) (by decide +kernel)
    (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 53)

set_option maxRecDepth 8192 in
private theorem primeCert1705236234241 : Nat.Prime 1705236234241 := by
  refine lucas_checked 1705236234241 13 11 [(2, 27), (3, 1), (5, 1), (7, 1), (11, 2)] (by decide) (by decide +kernel)
    (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 5)
  · exact (by norm_num : Nat.Prime 7)
  · exact (by norm_num : Nat.Prime 11)

set_option maxRecDepth 8192 in
private theorem primeCert348917 : Nat.Prime 348917 := by
  refine lucas_checked 348917 2 5 [(2, 2), (19, 1), (4591, 1)] (by decide) (by decide +kernel)
    (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 19)
  · exact (by norm_num : Nat.Prime 4591)

set_option maxRecDepth 8192 in
private theorem primeCert828710584321 : Nat.Prime 828710584321 := by
  refine lucas_checked 828710584321 23 10 [(2, 24), (3, 1), (5, 1), (37, 1), (89, 1)] (by decide) (by decide +kernel)
    (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 5)
  · exact (by norm_num : Nat.Prime 37)
  · exact (by norm_num : Nat.Prime 89)

set_option maxRecDepth 8192 in
private theorem primeCert167772161 : Nat.Prime 167772161 := by
  refine lucas_checked 167772161 3 7 [(2, 25), (5, 1)] (by decide) (by decide +kernel)
    (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 5)

set_option maxRecDepth 8192 in
private theorem primeCert1811939329 : Nat.Prime 1811939329 := by
  refine lucas_checked 1811939329 13 8 [(2, 26), (3, 3)] (by decide) (by decide +kernel)
    (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)

set_option maxRecDepth 8192 in
private theorem primeCert2131914391553 : Nat.Prime 2131914391553 := by
  refine lucas_checked 2131914391553 3 11 [(2, 29), (11, 1), (19, 2)] (by decide) (by decide +kernel)
    (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 11)
  · exact (by norm_num : Nat.Prime 19)

set_option maxRecDepth 8192 in
private theorem primeCert1739461754881 : Nat.Prime 1739461754881 := by
  refine lucas_checked 1739461754881 13 11 [(2, 32), (3, 4), (5, 1)] (by decide) (by decide +kernel)
    (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 5)

set_option maxRecDepth 8192 in
private theorem primeCert45775309339 : Nat.Prime 45775309339 := by
  refine lucas_checked 45775309339 11 9 [(2, 1), (3, 2), (11, 1), (1949, 1), (118619, 1)] (by decide) (by decide +kernel)
    (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 11)
  · exact (by norm_num : Nat.Prime 1949)
  · exact (by norm_num : Nat.Prime 118619)

set_option maxRecDepth 8192 in
private theorem primeCert3221225473 : Nat.Prime 3221225473 := by
  refine lucas_checked 3221225473 5 8 [(2, 30), (3, 1)] (by decide) (by decide +kernel)
    (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)

set_option maxRecDepth 8192 in
private theorem primeCert1105954078721 : Nat.Prime 1105954078721 := by
  refine lucas_checked 1105954078721 3 11 [(2, 31), (5, 1), (103, 1)] (by decide) (by decide +kernel)
    (by decide +kernel) ?_ (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 5)
  · exact (by norm_num : Nat.Prime 103)

private theorem simple_exp {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ r, r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n ↔ r = 17)
    (hp : p ∈ n.primeFactors) (ord : p ≠ 2 ∧ p ≠ 17) : n.factorization p = 1 := by
  obtain ⟨pp,divn,_⟩ := Nat.mem_primeFactors.mp hp
  have lo := (pp.dvd_iff_one_le_factorization hn.2.ne').mp divn
  have hi : ¬ 2 ≤ n.factorization p := fun he => ord.2 ((hs p).mp
    ⟨pp,ord.1,(pp.pow_dvd_iff_le_factorization hn.2.ne').mpr he⟩)
  omega

private theorem source_member {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) (hq : q.Prime) (h2 : q ≠ 2)
    (d : q ∣ 1+p^n.factorization p) : q ∈ n.primeFactors := by
  have hv := d.trans (Finset.dvd_prod_of_mem (fun t : ℕ => 1+t^n.factorization t) hp)
  rw [prod_eq_two_mul hn] at hv
  exact Nat.mem_primeFactors.mpr ⟨hq,((Nat.coprime_primes hq Nat.prime_two).mpr h2).dvd_of_dvd_mul_left hv,hn.2.ne'⟩

private theorem root_member {n q m : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ r, r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n ↔ r = 17)
    (pp : q.Prime) (oddq : q ≠ 2) (d : q ∣ 1+17^m)
    (hm : n.factorization 17 % (2*m) = m) : q ∈ n.primeFactors := by
  obtain ⟨hp,_,ds⟩ := (hs 17).mpr rfl
  have mem : 17 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hp,(dvd_pow_self 17 (by decide : 2 ≠ 0)).trans ds,hn.2.ne'⟩
  exact source_member hn mem pp oddq (d.trans (one_add_pow_dvd_of_odd_mul hm))

private theorem next_member {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ r, r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n ↔ r = 17)
    (hp : p ∈ n.primeFactors) (ord : p ≠ 2 ∧ p ≠ 17)
    (qq : q.Prime) (q2 : q ≠ 2) (d : q ∣ 1+p) : q ∈ n.primeFactors := by
  apply source_member hn hp qq q2
  simpa only [simple_exp hn hs hp ord,pow_one] using d

private theorem reject_square {n q : ℕ} (hs : ∀ r, r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n ↔ r = 17)
    (pp : q.Prime) (ord : q ≠ 2 ∧ q ≠ 17) (hd : q^2 ∣ 2*n) : False := by
  have cop := (Nat.coprime_primes pp Nat.prime_two).mpr ord.1
  exact ord.2 ((hs q).mp ⟨pp,ord.1,(cop.pow_left 2).dvd_of_dvd_mul_left hd⟩)

private theorem one_supplier {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ r, r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n ↔ r = 17)
    (hp : p ∈ n.primeFactors) (po : p ≠ 2 ∧ p ≠ 17) (qq : q.Prime)
    (qo : q ≠ 2 ∧ q ≠ 17) (d : q^2 ∣ 1+p) : False := by
  have dv := Finset.dvd_prod_of_mem (fun t : ℕ => 1+t^n.factorization t) hp
  rw [prod_eq_two_mul hn,simple_exp hn hs hp po,pow_one] at dv
  exact reject_square hs qq qo (d.trans dv)

private theorem two_suppliers {n x y q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ r, r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n ↔ r = 17)
    (hx : x ∈ n.primeFactors) (hy : y ∈ n.primeFactors) (hne : x ≠ y)
    (xo : x ≠ 2 ∧ x ≠ 17) (yo : y ≠ 2 ∧ y ≠ 17)
    (qq : q.Prime) (qo : q ≠ 2 ∧ q ≠ 17) (dx : q ∣ 1+x) (dy : q ∣ 1+y) : False := by
  have sub : ({x,y} : Finset ℕ) ⊆ n.primeFactors := by simp [Finset.insert_subset_iff,hx,hy]
  have hv := Finset.prod_dvd_prod_of_subset _ _ (fun t : ℕ => 1+t^n.factorization t) sub
  rw [Finset.prod_pair hne,prod_eq_two_mul hn,simple_exp hn hs hx xo,simple_exp hn hs hy yo,
    pow_one,pow_one] at hv
  apply reject_square hs qq qo
  simpa only [pow_two] using (mul_dvd_mul dx dy).trans hv

private theorem row8 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ r, r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n ↔ r = 17) (h11 : 11 ∈ n.primeFactors) :
    n.factorization 17 % (2*3840) ≠ 3840 := by
  intro hm
  have h7681 := root_member hn hs (by norm_num : Nat.Prime 7681) (by decide)
    (residue_div 7681 3 17 3840 (by decide) (by decide +kernel) (by decide +kernel)) hm
  have h23 := next_member hn hs h7681 (by decide) (by norm_num : Nat.Prime 23) (by decide) (by decide)
  exact two_suppliers hn hs h11 h23 (by decide) (by decide) (by decide) (by norm_num : Nat.Prime 3) (by decide) (by decide) (by decide)

private theorem row9 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ r, r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n ↔ r = 17) (h11 : 11 ∈ n.primeFactors) :
    n.factorization 17 % (2*7680) ≠ 7680 := by
  intro hm
  have h15361 := root_member hn hs (by norm_num : Nat.Prime 15361) (by decide)
    (residue_div 15361 4 17 7680 (by decide) (by decide +kernel) (by decide +kernel)) hm
  have h7681 := next_member hn hs h15361 (by decide) (by norm_num : Nat.Prime 7681) (by decide) (by decide)
  have h23 := next_member hn hs h7681 (by decide) (by norm_num : Nat.Prime 23) (by decide) (by decide)
  exact two_suppliers hn hs h11 h23 (by decide) (by decide) (by decide) (by norm_num : Nat.Prime 3) (by decide) (by decide) (by decide)

private theorem row10 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ r, r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n ↔ r = 17) (h11 : 11 ∈ n.primeFactors) :
    n.factorization 17 % (2*15360) ≠ 15360 := by
  intro hm
  have h12289 := root_member hn hs (by norm_num : Nat.Prime 12289) (by decide)
    (residue_div 12289 4 17 15360 (by decide) (by decide +kernel) (by decide +kernel)) hm
  have h5 := next_member hn hs h12289 (by decide) (by norm_num : Nat.Prime 5) (by decide) (by decide)
  exact two_suppliers hn hs h11 h5 (by decide) (by decide) (by decide) (by norm_num : Nat.Prime 3) (by decide) (by decide) (by decide)

private theorem row11 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ r, r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n ↔ r = 17) (h11 : 11 ∈ n.primeFactors) :
    n.factorization 17 % (2*30720) ≠ 30720 := by
  intro hm
  have h40961 := root_member hn hs (by norm_num : Nat.Prime 40961) (by decide)
    (residue_div 40961 4 17 30720 (by decide) (by decide +kernel) (by decide +kernel)) hm
  exact two_suppliers hn hs h40961 h11 (by decide) (by decide) (by decide) (by norm_num : Nat.Prime 3) (by decide) (by decide) (by decide)

private theorem row12 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ r, r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n ↔ r = 17) (h11 : 11 ∈ n.primeFactors) :
    n.factorization 17 % (2*61440) ≠ 61440 := by
  intro hm
  have h4169729 := root_member hn hs primeCert4169729 (by decide)
    (residue_div 4169729 4 17 61440 (by decide) (by decide +kernel) (by decide +kernel)) hm
  exact two_suppliers hn hs h4169729 h11 (by decide) (by decide) (by decide) (by norm_num : Nat.Prime 3) (by decide) (by decide) (by decide)

private theorem row13 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ r, r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n ↔ r = 17) (h11 : 11 ∈ n.primeFactors) :
    n.factorization 17 % (2*122880) ≠ 122880 := by
  intro hm
  have h65537 := root_member hn hs (by norm_num : Nat.Prime 65537) (by decide)
    (residue_div 65537 5 17 122880 (by decide) (by decide +kernel) (by decide +kernel)) hm
  exact one_supplier hn hs h65537 (by decide) (by norm_num : Nat.Prime 3) (by decide) (by decide)

private theorem row14 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ r, r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n ↔ r = 17) (h11 : 11 ∈ n.primeFactors) :
    n.factorization 17 % (2*245760) ≠ 245760 := by
  intro hm
  have h163841 := root_member hn hs primeCert163841 (by decide)
    (residue_div 163841 5 17 245760 (by decide) (by decide +kernel) (by decide +kernel)) hm
  exact two_suppliers hn hs h163841 h11 (by decide) (by decide) (by decide) (by norm_num : Nat.Prime 3) (by decide) (by decide) (by decide)

private theorem row15 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ r, r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n ↔ r = 17) (h11 : 11 ∈ n.primeFactors) :
    n.factorization 17 % (2*491520) ≠ 491520 := by
  intro hm
  have h786433 := root_member hn hs primeCert786433 (by decide)
    (residue_div 786433 5 17 491520 (by decide) (by decide +kernel) (by decide +kernel)) hm
  have h35747 := next_member hn hs h786433 (by decide) (by norm_num : Nat.Prime 35747) (by decide) (by decide)
  exact two_suppliers hn hs h11 h35747 (by decide) (by decide) (by decide) (by norm_num : Nat.Prime 3) (by decide) (by decide) (by decide)

private theorem row16 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ r, r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n ↔ r = 17) (h11 : 11 ∈ n.primeFactors) :
    n.factorization 17 % (2*983040) ≠ 983040 := by
  intro hm
  have h14155777 := root_member hn hs primeCert14155777 (by decide)
    (residue_div 14155777 5 17 983040 (by decide) (by decide +kernel) (by decide +kernel)) hm
  exact one_supplier hn hs h14155777 (by decide) (by norm_num : Nat.Prime 13) (by decide) (by decide)

private theorem row17 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ r, r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n ↔ r = 17) (h11 : 11 ∈ n.primeFactors) :
    n.factorization 17 % (2*1966080) ≠ 1966080 := by
  intro hm
  have h8650753 := root_member hn hs primeCert8650753 (by decide)
    (residue_div 8650753 6 17 1966080 (by decide) (by decide +kernel) (by decide +kernel)) hm
  exact one_supplier hn hs h8650753 (by decide) (by norm_num : Nat.Prime 7) (by decide) (by decide)

private theorem row18 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ r, r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n ↔ r = 17) (h11 : 11 ∈ n.primeFactors) :
    n.factorization 17 % (2*3932160) ≠ 3932160 := by
  intro hm
  have h32660520961 := root_member hn hs primeCert32660520961 (by decide)
    (residue_div 32660520961 6 17 3932160 (by decide) (by decide +kernel) (by decide +kernel)) hm
  have h16330260481 := next_member hn hs h32660520961 (by decide) primeCert16330260481 (by decide) (by decide)
  have h79 := next_member hn hs h16330260481 (by decide) (by norm_num : Nat.Prime 79) (by decide) (by decide)
  have h103356079 := next_member hn hs h16330260481 (by decide) primeCert103356079 (by decide) (by decide)
  exact two_suppliers hn hs h79 h103356079 (by decide) (by decide) (by decide) (by norm_num : Nat.Prime 5) (by decide) (by decide) (by decide)

private theorem row19 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ r, r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n ↔ r = 17) (h11 : 11 ∈ n.primeFactors) :
    n.factorization 17 % (2*55050240) ≠ 55050240 := by
  intro hm
  have h7340033 := root_member hn hs primeCert7340033 (by decide)
    (residue_div 7340033 7 17 55050240 (by decide) (by decide +kernel) (by decide +kernel)) hm
  exact two_suppliers hn hs h7340033 h11 (by decide) (by decide) (by decide) (by norm_num : Nat.Prime 3) (by decide) (by decide) (by decide)

private theorem row20 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ r, r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n ↔ r = 17) (h11 : 11 ∈ n.primeFactors) :
    n.factorization 17 % (2*15728640) ≠ 15728640 := by
  intro hm
  have h639631361 := root_member hn hs primeCert639631361 (by decide)
    (residue_div 639631361 6 17 15728640 (by decide) (by decide +kernel) (by decide +kernel)) hm
  exact two_suppliers hn hs h639631361 h11 (by decide) (by decide) (by decide) (by norm_num : Nat.Prime 3) (by decide) (by decide) (by decide)

private theorem row21 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ r, r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n ↔ r = 17) (h11 : 11 ∈ n.primeFactors) :
    n.factorization 17 % (2*31457280) ≠ 31457280 := by
  intro hm
  have h666894337 := root_member hn hs primeCert666894337 (by decide)
    (residue_div 666894337 7 17 31457280 (by decide) (by decide +kernel) (by decide +kernel)) hm
  have h23 := next_member hn hs h666894337 (by decide) (by norm_num : Nat.Prime 23) (by decide) (by decide)
  exact two_suppliers hn hs h11 h23 (by decide) (by decide) (by decide) (by norm_num : Nat.Prime 3) (by decide) (by decide) (by decide)

private theorem row22 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ r, r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n ↔ r = 17) (h11 : 11 ∈ n.primeFactors) :
    n.factorization 17 % (2*62914560) ≠ 62914560 := by
  intro hm
  have h1705236234241 := root_member hn hs primeCert1705236234241 (by decide)
    (residue_div 1705236234241 7 17 62914560 (by decide) (by decide +kernel) (by decide +kernel)) hm
  have h348917 := next_member hn hs h1705236234241 (by decide) primeCert348917 (by decide) (by decide)
  exact two_suppliers hn hs h11 h348917 (by decide) (by decide) (by decide) (by norm_num : Nat.Prime 3) (by decide) (by decide) (by decide)

private theorem row23 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ r, r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n ↔ r = 17) (h11 : 11 ∈ n.primeFactors) :
    n.factorization 17 % (2*125829120) ≠ 125829120 := by
  intro hm
  have h828710584321 := root_member hn hs primeCert828710584321 (by decide)
    (residue_div 828710584321 7 17 125829120 (by decide) (by decide +kernel) (by decide +kernel)) hm
  have h101287 := next_member hn hs h828710584321 (by decide) (by norm_num : Nat.Prime 101287) (by decide) (by decide)
  have h1151 := next_member hn hs h101287 (by decide) (by norm_num : Nat.Prime 1151) (by decide) (by decide)
  exact two_suppliers hn hs h11 h1151 (by decide) (by decide) (by decide) (by norm_num : Nat.Prime 3) (by decide) (by decide) (by decide)

private theorem row24 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ r, r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n ↔ r = 17) (h11 : 11 ∈ n.primeFactors) :
    n.factorization 17 % (2*251658240) ≠ 251658240 := by
  intro hm
  have h167772161 := root_member hn hs primeCert167772161 (by decide)
    (residue_div 167772161 7 17 251658240 (by decide) (by decide +kernel) (by decide +kernel)) hm
  exact two_suppliers hn hs h167772161 h11 (by decide) (by decide) (by decide) (by norm_num : Nat.Prime 3) (by decide) (by decide) (by decide)

private theorem row25 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ r, r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n ↔ r = 17) (h11 : 11 ∈ n.primeFactors) :
    n.factorization 17 % (2*503316480) ≠ 503316480 := by
  intro hm
  have h1811939329 := root_member hn hs primeCert1811939329 (by decide)
    (residue_div 1811939329 8 17 503316480 (by decide) (by decide +kernel) (by decide +kernel)) hm
  have h5 := next_member hn hs h1811939329 (by decide) (by norm_num : Nat.Prime 5) (by decide) (by decide)
  exact two_suppliers hn hs h11 h5 (by decide) (by decide) (by decide) (by norm_num : Nat.Prime 3) (by decide) (by decide) (by decide)

private theorem row26 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ r, r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n ↔ r = 17) (h11 : 11 ∈ n.primeFactors) :
    n.factorization 17 % (2*1006632960) ≠ 1006632960 := by
  intro hm
  have h2131914391553 := root_member hn hs primeCert2131914391553 (by decide)
    (residue_div 2131914391553 8 17 1006632960 (by decide) (by decide +kernel) (by decide +kernel)) hm
  exact two_suppliers hn hs h2131914391553 h11 (by decide) (by decide) (by decide) (by norm_num : Nat.Prime 3) (by decide) (by decide) (by decide)

private theorem row27 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ r, r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n ↔ r = 17) (h11 : 11 ∈ n.primeFactors) :
    n.factorization 17 % (2*2013265920) ≠ 2013265920 := by
  intro hm
  have h1739461754881 := root_member hn hs primeCert1739461754881 (by decide)
    (residue_div 1739461754881 8 17 2013265920 (by decide) (by decide +kernel) (by decide +kernel)) hm
  have h19 := next_member hn hs h1739461754881 (by decide) (by norm_num : Nat.Prime 19) (by decide) (by decide)
  have h45775309339 := next_member hn hs h1739461754881 (by decide) primeCert45775309339 (by decide) (by decide)
  exact two_suppliers hn hs h19 h45775309339 (by decide) (by decide) (by decide) (by norm_num : Nat.Prime 5) (by decide) (by decide) (by decide)

private theorem row29 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ r, r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n ↔ r = 17) (h11 : 11 ∈ n.primeFactors) :
    n.factorization 17 % (2*8053063680) ≠ 8053063680 := by
  intro hm
  have h3221225473 := root_member hn hs primeCert3221225473 (by decide)
    (residue_div 3221225473 9 17 8053063680 (by decide) (by decide +kernel) (by decide +kernel)) hm
  have h79 := next_member hn hs h3221225473 (by decide) (by norm_num : Nat.Prime 79) (by decide) (by decide)
  have h5 := next_member hn hs h79 (by decide) (by norm_num : Nat.Prime 5) (by decide) (by decide)
  exact two_suppliers hn hs h11 h5 (by decide) (by decide) (by decide) (by norm_num : Nat.Prime 3) (by decide) (by decide) (by decide)

private theorem row30 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ r, r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n ↔ r = 17) (h11 : 11 ∈ n.primeFactors) :
    n.factorization 17 % (2*16106127360) ≠ 16106127360 := by
  intro hm
  have h1105954078721 := root_member hn hs primeCert1105954078721 (by decide)
    (residue_div 1105954078721 9 17 16106127360 (by decide) (by decide +kernel) (by decide +kernel)) hm
  exact two_suppliers hn hs h1105954078721 h11 (by decide) (by decide) (by decide) (by norm_num : Nat.Prime 3) (by decide) (by decide) (by decide)

private theorem split_levels (e : ℕ) (base : 256 ∣ e) (ht : 15 ∣ e)
    (h8 : e % (2*3840) ≠ 3840)
    (h9 : e % (2*7680) ≠ 7680)
    (h10 : e % (2*15360) ≠ 15360)
    (h11 : e % (2*30720) ≠ 30720)
    (h12 : e % (2*61440) ≠ 61440)
    (h13 : e % (2*122880) ≠ 122880)
    (h14 : e % (2*245760) ≠ 245760)
    (h15 : e % (2*491520) ≠ 491520)
    (h16 : e % (2*983040) ≠ 983040)
    (h17 : e % (2*1966080) ≠ 1966080)
    (h18 : e % (2*3932160) ≠ 3932160)
    (h19 : e % (2*55050240) ≠ 55050240)
    (h20 : e % (2*15728640) ≠ 15728640)
    (h21 : e % (2*31457280) ≠ 31457280)
    (h22 : e % (2*62914560) ≠ 62914560)
    (h23 : e % (2*125829120) ≠ 125829120)
    (h24 : e % (2*251658240) ≠ 251658240)
    (h25 : e % (2*503316480) ≠ 503316480)
    (h26 : e % (2*1006632960) ≠ 1006632960)
    (h27 : e % (2*2013265920) ≠ 2013265920)
    (h29 : e % (2*8053063680) ≠ 8053063680)
    (h30 : e % (2*16106127360) ≠ 16106127360)
    : (e % 1048576 = 524288 ∧ ¬ 7 ∣ e) ∨ e % 536870912 = 268435456 ∨ 2147483648 ∣ e := by
  have b8 : 3840 ∣ e := (by decide : Nat.Coprime 15 256).mul_dvd_of_dvd_of_dvd ht base
  have b9 : 7680 ∣ e := next_divisor (by decide) b8 h8
  have b10 : 15360 ∣ e := next_divisor (by decide) b9 h9
  have b11 : 30720 ∣ e := next_divisor (by decide) b10 h10
  have b12 : 61440 ∣ e := next_divisor (by decide) b11 h11
  have b13 : 122880 ∣ e := next_divisor (by decide) b12 h12
  have b14 : 245760 ∣ e := next_divisor (by decide) b13 h13
  have b15 : 491520 ∣ e := next_divisor (by decide) b14 h14
  have b16 : 983040 ∣ e := next_divisor (by decide) b15 h15
  have b17 : 1966080 ∣ e := next_divisor (by decide) b16 h16
  have b18 : 3932160 ∣ e := next_divisor (by decide) b17 h17
  have b19 : 7864320 ∣ e := next_divisor (by decide) b18 h18
  have d19 : 524288 ∣ e := (by decide : 524288 ∣ 7864320).trans b19
  by_cases at19 : e % 1048576 = 524288
  · apply Or.inl
    refine ⟨at19,?_⟩
    intro seven
    have h105 : 105 ∣ e := (by decide : Nat.Coprime 15 7).mul_dvd_of_dvd_of_dvd ht seven
    have mix : 55050240 ∣ e := (by decide : Nat.Coprime 105 524288).mul_dvd_of_dvd_of_dvd h105 d19
    have up := next_divisor (by decide) mix h19
    have twoPow20Divides : 1048576 ∣ e := (by decide : 1048576 ∣ 2*55050240).trans up
    have zero := Nat.mod_eq_zero_of_dvd twoPow20Divides
    clear * - at19 zero
    omega
  have d20 : 1048576 ∣ e := next_divisor (by decide) d19 at19
  have b20 : 15728640 ∣ e := (by decide : Nat.Coprime 15 1048576).mul_dvd_of_dvd_of_dvd ht d20
  have b21 : 31457280 ∣ e := next_divisor (by decide) b20 h20
  have b22 : 62914560 ∣ e := next_divisor (by decide) b21 h21
  have b23 : 125829120 ∣ e := next_divisor (by decide) b22 h22
  have b24 : 251658240 ∣ e := next_divisor (by decide) b23 h23
  have b25 : 503316480 ∣ e := next_divisor (by decide) b24 h24
  have b26 : 1006632960 ∣ e := next_divisor (by decide) b25 h25
  have b27 : 2013265920 ∣ e := next_divisor (by decide) b26 h26
  have b28 : 4026531840 ∣ e := next_divisor (by decide) b27 h27
  have d28 : 268435456 ∣ e := (by decide : 268435456 ∣ 4026531840).trans b28
  by_cases at28 : e % 536870912 = 268435456
  · exact Or.inr (Or.inl at28)
  have d29 : 536870912 ∣ e := next_divisor (by decide) d28 at28
  have b29 : 8053063680 ∣ e := (by decide : Nat.Coprime 15 536870912).mul_dvd_of_dvd_of_dvd ht d29
  have b30 : 16106127360 ∣ e := next_divisor (by decide) b29 h29
  have b31 : 32212254720 ∣ e := next_divisor (by decide) b30 h30
  exact Or.inr (Or.inr ((by decide : 2147483648 ∣ 32212254720).trans b31))

def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    n.factorization 17 % 256 = 0 → padicValNat 2 n % 8 = 4 →
    ¬ 3 ∣ padicValNat 2 n → 11 ∣ n →
    ¬ 15 ∣ n.factorization 17 → padicValNat 2 n ≤ A

def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    n.factorization 17 % 256 = 0 → padicValNat 2 n % 8 = 4 →
    ¬ 3 ∣ padicValNat 2 n → 11 ∣ n →
    15 ∣ n.factorization 17 → n.factorization 17 % 1048576 = 524288 → ¬ 7 ∣ n.factorization 17 → padicValNat 2 n ≤ A

def H3 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    n.factorization 17 % 256 = 0 → padicValNat 2 n % 8 = 4 →
    ¬ 3 ∣ padicValNat 2 n → 11 ∣ n →
    15 ∣ n.factorization 17 → (n.factorization 17 % 536870912 = 268435456 ∨ 2147483648 ∣ n.factorization 17) → padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R2.H2 := by
  rintro ⟨A,f⟩ ⟨B,g⟩ ⟨C,h⟩
  refine ⟨max A (max B C),?_⟩
  intro n hn hs base mod8 no3 eleven
  by_cases ht : 15 ∣ n.factorization 17
  · have div : 256 ∣ n.factorization 17 := Nat.dvd_of_mod_eq_zero base
    have h11 : 11 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide,eleven,hn.2.ne'⟩
    have out := split_levels (n.factorization 17) div ht
      (row8 hn hs h11)
      (row9 hn hs h11)
      (row10 hn hs h11)
      (row11 hn hs h11)
      (row12 hn hs h11)
      (row13 hn hs h11)
      (row14 hn hs h11)
      (row15 hn hs h11)
      (row16 hn hs h11)
      (row17 hn hs h11)
      (row18 hn hs h11)
      (row19 hn hs h11)
      (row20 hn hs h11)
      (row21 hn hs h11)
      (row22 hn hs h11)
      (row23 hn hs h11)
      (row24 hn hs h11)
      (row25 hn hs h11)
      (row26 hn hs h11)
      (row27 hn hs h11)
      (row29 hn hs h11)
      (row30 hn hs h11)
    rcases out with ⟨v,n7⟩ | high
    · exact (g n hn hs base mod8 no3 eleven ht v n7).trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact (h n hn hs base mod8 no3 eleven ht high).trans ((le_max_right _ _).trans (le_max_right _ _))
  · exact (f n hn hs base mod8 no3 eleven ht).trans (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R2_H2_R2
