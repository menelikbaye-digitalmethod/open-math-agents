import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R3

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H1.R3.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H1.R3.H1
-- Credit: @npnelson

/-!
# Where the factors of 3967 enter the unitary divisor sum

In the sparse-support branch, neither the binary shift nor any repeated-prime
shift can supply 3967. The full 3967-adic valuation therefore comes from
shifts of simple odd primes. Either one shift absorbs the entire prime power,
or at least two distinct shifts contribute proper parts. In both cases an
even exponent at 3967 must be divisible by 512.
-/

/- # The odd simple primes supply the entire 3967-adic valuation -/
namespace OMA.E1052.Supplier3967
open Finset OMA.R_Erdos1052_erdos_1052_R1

private theorem nonsquare (x : ZMod 3967) : 1+x*x ≠ 0 := by
  have : Fact (Nat.Prime 3967) := ⟨by norm_num⟩
  intro h
  exact (ZMod.exists_sq_eq_neg_one_iff.mp ⟨x, by linear_combination -h⟩) (by decide)

theorem no_binary (a : ℕ) : ¬3967 ∣ 1+2^a := by
  intro h
  have eq := (ZMod.natCast_eq_zero_iff _ _).mpr h
  push_cast at eq
  rw [show (2:ZMod 3967) = 63*63 by decide, mul_pow] at eq
  exact nonsquare _ eq

theorem no_even (p e : ℕ) (he : Even e) : ¬3967 ∣ 1+p^e := by
  rintro h
  obtain ⟨t,rfl⟩ := he
  have eq := (ZMod.natCast_eq_zero_iff _ _).mpr h
  push_cast at eq
  rw [pow_add] at eq
  exact nonsquare _ eq

theorem precise {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) {S : Finset ℕ}
    (rep : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (card : (S.erase 3967).card ≤ 1)
    (other : ∃ r ∈ S, r%3 = 2 ∧ Even (n.factorization r)) :
    n.factorization 3967 = ∑ p ∈ n.primeFactors.filter
      (fun p => p ≠ 2 ∧ n.factorization p = 1), (1+p).factorization 3967 := by
  obtain ⟨r,hr,h3,he⟩ := other
  have hr' : r ∈ S.erase 3967 := mem_erase.mpr ⟨by rintro rfl; norm_num at h3, hr⟩
  have val := congrArg (fun m : ℕ => m.factorization 3967) (prod_eq_two_mul hn)
  change (∏ p ∈ n.primeFactors, (1+p^n.factorization p)).factorization 3967 =
    (2*n).factorization 3967 at val
  rw [Nat.factorization_prod_apply (g:=fun p : ℕ => 1+p^n.factorization p)
      (fun _ _ => by omega),
    Nat.factorization_mul (by decide : 2≠0) hn.2.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬3967 ∣ 2), zero_add] at val
  rw [← val, sum_filter]
  apply sum_congr rfl
  intro p hp
  split_ifs with h
  · rw [h.2, pow_one]
  · apply Nat.factorization_eq_zero_of_not_dvd
    by_cases h2 : p = 2
    · subst p
      exact no_binary _
    have ⟨pp,pn,_⟩ := Nat.mem_primeFactors.mp hp
    have pos := pp.factorization_pos_of_dvd hn.2.ne' pn
    have ps : p ∈ S := (rep p).mpr ⟨pp,h2,(pp.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩
    by_cases h3967 : p = 3967
    · subst p
      have d := dvd_pow_self 3967 pos.ne'
      exact fun hd => (by decide : ¬3967 ∣ 1) ((Nat.dvd_add_iff_left d).mpr hd)
    have eq := card_le_one_iff.mp card (mem_erase.mpr ⟨h3967,ps⟩) hr'
    exact no_even _ _ (eq ▸ he)

end OMA.E1052.Supplier3967

namespace OMA.E1052.Supplier3967
open Finset

theorem cases_of_budget {n : ℕ} (hn : n ≠ 0) (hd : 3967 ∣ n)
    (budget : n.factorization 3967 = ∑ p ∈ n.primeFactors.filter
      (fun p => p ≠ 2 ∧ n.factorization p = 1), (1+p).factorization 3967) :
    let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    (∃ p ∈ P, 3967 ^ n.factorization 3967 ∣ 1+p) ∨
      (2 ≤ n.factorization 3967 ∧
        (∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ 3967 ∣ 1+p ∧ 3967 ∣ 1+q) ∧
        ∀ p ∈ P, (1+p).factorization 3967 < n.factorization 3967) := by
  intro P
  let w := fun p : ℕ => (1+p).factorization 3967
  change n.factorization 3967 = ∑ p ∈ P, w p at budget
  have pr : Nat.Prime 3967 := by norm_num
  have pos := pr.factorization_pos_of_dvd hn hd
  by_cases one : ∃ p ∈ P, 3967 ^ n.factorization 3967 ∣ 1+p
  · exact Or.inl one
  have small (p) (hp : p ∈ P) : w p < n.factorization 3967 := by
    by_contra! h
    exact one ⟨p,hp,(pr.pow_dvd_iff_le_factorization (by omega : 1+p ≠ 0)).mpr h⟩
  obtain ⟨p,hp,wp⟩ := sum_pos_iff.mp (budget ▸ pos : 0 < ∑ p ∈ P, w p)
  have sp := small p hp
  have hs := sum_erase_add P w hp
  obtain ⟨q,hq,wq⟩ := sum_pos_iff.mp (by omega : 0 < ∑ q ∈ P.erase p, w q)
  have dvd (t) (ht : 0 < w t) : 3967 ∣ 1+t := (pr.dvd_iff_one_le_factorization
    (by omega : 1+t ≠ 0)).mpr ht
  exact Or.inr ⟨by omega, ⟨p,hp,q,(mem_erase.mp hq).2,(mem_erase.mp hq).1.symm,
    dvd p wp,dvd q wq⟩,small⟩

end OMA.E1052.Supplier3967

namespace OMA.E1052.Sparse3967
open Finset
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R3 (certify_prime odd_multiple_of_remainder)

-- The registered sparse-support reduction supplies the modular Lucas certificate.
private theorem prime_1573709 : Nat.Prime 1573709 := by norm_num

private theorem prime_61913992548481 : Nat.Prime 61913992548481 := by
  apply certify_prime (a := 11) [(2, 7), (3, 1), (5, 1), (31, 1), (661, 1), (1573709, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_1573709 | norm_num
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

private theorem prime_123827985096961 : Nat.Prime 123827985096961 := by
  apply certify_prime (a := 7) [(2, 8), (3, 1), (5, 1), (31, 1), (661, 1), (1573709, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_1573709 | norm_num
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

private theorem successor_factor {n p r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpn : p∣n) (hr : r.Prime) (hr2 : r≠2) (hdiv : r∣1+p^n.factorization p) :
    r∣n := by
  have hpf := Nat.mem_primeFactors.mpr ⟨hp,hpn,hn.2.ne'⟩
  have h := Finset.dvd_prod_of_mem (fun z => 1+z^n.factorization z) hpf
  rw [prod_eq_two_mul hn] at h
  exact (hr.dvd_mul.mp (hdiv.trans h)).resolve_left
    (fun h => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h))

private theorem simple_of_not_mem {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    {S : Finset ℕ} (rep : ∀ z, z∈S ↔ z.Prime ∧ z≠2 ∧ z^2∣n)
    (hp : p.Prime) (hp2 : p≠2) (hpn : p∣n) (hout : p∉S) : n.factorization p=1 := by
  have pos := hp.factorization_pos_of_dvd hn.2.ne' hpn
  by_contra hf
  exact hout ((rep p).mpr ⟨hp,hp2,(hp.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩)

private theorem odd_factor {k e q : ℕ} (hm : e%(2*k)=k) (hd : q ∣ 1+3967^k) :
    q ∣ 1+3967^e := by
  have he : e = k*(2*(e/(2*k))+1) := odd_multiple_of_remainder hm
  have hodd : Odd (2*(e/(2*k))+1) := ⟨_,rfl⟩
  have h := hodd.nat_add_dvd_pow_add_pow (x := 3967^k) (y := 1)
  have hh : 3967^k+1 ∣ 3967^e+1 := by simpa only [one_pow,←pow_mul,←he] using h
  exact hd.trans (by rwa [Nat.add_comm 1 (3967^k), Nat.add_comm 1 (3967^e)])

private theorem double_divisor {e u : ℕ} (hu : 0 < u) (hd : u ∣ e)
    (h : e % (2*u) ≠ u) : 2*u ∣ e := by
  obtain ⟨t, ht⟩ := hd
  rcases Nat.even_or_odd t with ⟨j, hj⟩ | ⟨j, hj⟩
  · exact ⟨j, by rw [ht, hj]; ring⟩
  · exfalso
    apply h
    have H : e = u + (2*u)*j := by rw [ht,hj]; ring
    rw [H, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

set_option maxHeartbeats 1500000 in
theorem even_exponent {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    {S : Finset ℕ} (rep : ∀ z, z∈S ↔ z.Prime ∧ z≠2 ∧ z^2∣n)
    (small : ∀ q : ℕ, q.Prime → q∣n → q<152 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31)
    (shape : S.erase 3967 = {65537} ∨ ∀ z ∈ S.erase 3967, 4194304 ∣ z-1)
    (h3967 : 3967∣n)
    (h1 : n.factorization 3967 % 4 ≠ 2)
    (h4 : n.factorization 3967 % 32 ≠ 16)
    (h5 : n.factorization 3967 % 64 ≠ 32) :
    Even (n.factorization 3967) → 512 ∣ n.factorization 3967 := by
  let e := n.factorization 3967
  have force {k q : ℕ} (hmod : e%(2*k)=k) (p : q.Prime) (odd : q≠2)
      (h : q∣1+3967^k) : q∣n := successor_factor hn (by norm_num) h3967 p odd (odd_factor hmod h)
  have absent (p : ℕ) (hp : p.Prime) (hs : p<152)
      (hx : p∉({2,3,5,7,19,31}:Finset ℕ)) : ¬p∣n := by
    intro h
    have := small p hp h hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    exact hx this
  have outside (p : ℕ) (h : p≠3967) (h' : p≠65537) (hr : ¬4194304 ∣ p-1) : p∉S := by
    intro hp
    have he : p∈S.erase 3967 := Finset.mem_erase.mpr ⟨h,hp⟩
    rcases shape with eq | all
    · rw [eq,Finset.mem_singleton] at he
      exact h' he
    · exact hr (all p he)
  have edge {p q : ℕ} (h : p∣n) (hp : p.Prime) (hq : q.Prime) (hq2 : q≠2)
      (p2 : p≠2) (pF : p≠3967) (pG : p≠65537) (hr : ¬4194304 ∣ p-1)
      (hd : q∣1+p) : q∣n := by
    have hs := simple_of_not_mem hn rep hp p2 h (outside p pF pG hr)
    exact successor_factor hn hp h hq hq2 (by simpa [hs] using hd)
  have blockNine {p : ℕ} (hp : p.Prime) (h : p∣n) (p2 : p≠2) (pF : p≠3967)
      (pG : p≠65537) (hr : ¬4194304 ∣ p-1) (hd : 9∣1+p) : False := by
    have hs := simple_of_not_mem hn rep hp p2 h (outside p pF pG hr)
    have hp' := Nat.mem_primeFactors.mpr ⟨hp,h,hn.2.ne'⟩
    have hv := dvd_prod_of_mem (fun z => 1+z^n.factorization z) hp'
    rw [prod_eq_two_mul hn] at hv
    have h9 := (show 9∣1+p^n.factorization p by simpa [hs] using hd).trans hv
    have h9n := (show Nat.Coprime 9 2 by decide).dvd_of_dvd_mul_left h9
    exact (outside 3 (by decide) (by decide) (by decide)) ((rep 3).mpr ⟨by decide,by decide,h9n⟩)
  have h2 : e % 8 ≠ 4 := by
    intro hm
    have t := force (k:=4) hm prime_123827985096961 (by decide) (by decide +kernel)
    have u := edge t prime_123827985096961 prime_61913992548481 (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide +kernel)
    have v := edge u prime_61913992548481 (by norm_num : Nat.Prime 5471) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide +kernel)
    exact blockNine (by norm_num) v (by decide) (by decide) (by decide) (by decide) (by decide)
  have h3 : e % 16 ≠ 8 := by
    intro hm
    exact absent 17 (by decide) (by decide) (by decide) (force (k:=8) hm (by decide) (by decide) (by decide +kernel))
  have h6 : e % 128 ≠ 64 := by
    intro hm
    have t := force (k:=64) hm (by norm_num : Nat.Prime 2689) (by decide) (by decide +kernel)
    have u := edge t (by norm_num) (by norm_num : Nat.Prime 269) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
    exact blockNine (by norm_num) u (by decide) (by decide) (by decide) (by decide) (by decide)
  have h7 : e % 256 ≠ 128 := by
    intro hm
    have t := force (k:=128) hm (by norm_num : Nat.Prime 257) (by decide) (by decide +kernel)
    exact absent 43 (by decide +kernel) (by decide) (by decide)
      (edge t (by norm_num) (by decide +kernel) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide))
  have h8 : e % 512 ≠ 256 := by
    intro hm
    have t := force (k:=256) hm (by norm_num : Nat.Prime 13313) (by decide) (by decide +kernel)
    have u := edge t (by norm_num) (by norm_num : Nat.Prime 317) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
    exact absent 53 (by decide +kernel) (by decide) (by decide)
      (edge u (by norm_num) (by decide +kernel) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide))
  intro he
  change 512 ∣ e
  change Even e at he
  change e % 4 ≠ 2 at h1
  change e % 32 ≠ 16 at h4
  change e % 64 ≠ 32 at h5
  have d2 : 2 ∣ e := Nat.dvd_of_mod_eq_zero (Nat.even_iff.mp he)
  have d4 : 4 ∣ e := double_divisor (u := 2) (by decide) d2 h1
  have d8 : 8 ∣ e := double_divisor (u := 4) (by decide) d4 h2
  have d16 : 16 ∣ e := double_divisor (u := 8) (by decide) d8 h3
  have d32 : 32 ∣ e := double_divisor (u := 16) (by decide) d16 h4
  have d64 : 64 ∣ e := double_divisor (u := 32) (by decide) d32 h5
  have d128 : 128 ∣ e := double_divisor (u := 64) (by decide) d64 h6
  have d256 : 256 ∣ e := double_divisor (u := 128) (by decide) d128 h7
  exact double_divisor (u := 256) (by decide) d256 h8

end OMA.E1052.Sparse3967

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R3_H1_R1

open Finset

/-- One simple prime shift absorbs the full power of 3967. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    607 ∣ n → 223 ∣ n → ¬ 433 ∣ n → ¬ 991 ∣ n → ¬ 1213 ∣ n → ¬ 1783 ∣ n →
    3967 ∣ n →
    n.factorization 3967 % 6 ≠ 3 → n.factorization 3967 % 4 ≠ 2 →
    n.factorization 3967 % 32 ≠ 16 → n.factorization 3967 % 64 ≠ 32 →
    n.factorization 3967 % 2048 ≠ 1024 →
    (S.erase 3967).card ≤ 1 →
    ((padicValNat 2 n % 32 = 16 ∧ S.erase 3967 = {65537}) ∨
      (1048576 ∣ padicValNat 2 n ∧ ∀ z ∈ S.erase 3967, 4194304 ∣ z-1)) →
    (Even (n.factorization 3967) → 512 ∣ n.factorization 3967) →
    (∃ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), 3967 ^ n.factorization 3967 ∣ 1 + p) →
    padicValNat 2 n ≤ A

/-- At least two distinct simple prime shifts contribute proper parts. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    607 ∣ n → 223 ∣ n → ¬ 433 ∣ n → ¬ 991 ∣ n → ¬ 1213 ∣ n → ¬ 1783 ∣ n →
    3967 ∣ n →
    n.factorization 3967 % 6 ≠ 3 → n.factorization 3967 % 4 ≠ 2 →
    n.factorization 3967 % 32 ≠ 16 → n.factorization 3967 % 64 ≠ 32 →
    n.factorization 3967 % 2048 ≠ 1024 →
    (S.erase 3967).card ≤ 1 →
    ((padicValNat 2 n % 32 = 16 ∧ S.erase 3967 = {65537}) ∨
      (1048576 ∣ padicValNat 2 n ∧ ∀ z ∈ S.erase 3967, 4194304 ∣ z-1)) →
    (Even (n.factorization 3967) → 512 ∣ n.factorization 3967) →
    (let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
     2 ≤ n.factorization 3967 ∧
       (∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ 3967 ∣ 1 + p ∧ 3967 ∣ 1 + q) ∧
       ∀ p ∈ P, (1+p).factorization 3967 < n.factorization 3967) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R3.H1 := by
  rintro ⟨A, single⟩ ⟨B, multiple⟩
  refine ⟨max A B, ?_⟩
  intro n hn hsq S hS hadm hprod h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall h607 h223
    no433 no991 no1213 no1783 h3967 h6 h4e h32e h64e h2048e hcard hbranches
  obtain ⟨⟨r, hr, _, hr3⟩, hEven⟩ := hN S (by rfl) (fun p hp =>
    ⟨((hS p).mp hp).1, hadm p hp⟩) hprod
  have budget := OMA.E1052.Supplier3967.precise hn hS hcard ⟨r, hr, hr3, hEven r hr hr3⟩
  have sparse := hbranches.imp And.right And.right
  have tier := OMA.E1052.Sparse3967.even_exponent hn hS hsmall sparse h3967 h4e h32e h64e
  rcases OMA.E1052.Supplier3967.cases_of_budget hn.2.ne' h3967 budget with h | h
  · exact (single n hn hsq S hS hadm hprod h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall h607 h223
      no433 no991 no1213 no1783 h3967 h6 h4e h32e h64e h2048e hcard hbranches tier h).trans
      (le_max_left _ _)
  · exact (multiple n hn hsq S hS hadm hprod h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall h607 h223
      no433 no991 no1213 no1783 h3967 h6 h4e h32e h64e h2048e hcard hbranches tier h).trans
      (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R3_H1_R1
