import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1

/-!
# Restrictions on the odd part of the exponent of 257

Let 257 be the sole repeated odd prime of a unitary perfect integer divisible
by 5. Both 5 and any other simple prime congruent to 2 modulo 3 would each
supply a factor 3, which occurs only once in the unitary divisor balance.
This rules out every odd divisor of the 257-shift congruent to 2 modulo 3
and coprime to 5 and 257. Repeated squaring supplies witnesses for specified
prime divisors of the odd part of the exponent at six different dyadic levels.
The witness itself need not be prime.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R2

/-- At level 19, the odd part avoids 13 prime factors. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
    padicValNat 2 n % 16 = 8 → Even (n.factorization 257) → 5 ∣ n →
    let e := n.factorization 257
    e % (2 * 2^19) = 2^19 →
    (∀ t ∈ ({13, 19, 41, 47, 59, 67, 73, 83, 109, 113, 131, 163, 193} : Finset ℕ), ¬ t ∣ e) → padicValNat 2 n ≤ A

/-- At level 22, the odd part avoids 8 prime factors. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
    padicValNat 2 n % 16 = 8 → Even (n.factorization 257) → 5 ∣ n →
    let e := n.factorization 257
    e % (2 * 2^22) = 2^22 →
    (∀ t ∈ ({5, 11, 71, 73, 89, 103, 107, 179} : Finset ℕ), ¬ t ∣ e) → padicValNat 2 n ≤ A

/-- Bound the other levels subject to the additional verified obstructions. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
    padicValNat 2 n % 16 = 8 → Even (n.factorization 257) → 5 ∣ n →
    let e := n.factorization 257
    e % (2 * 2^19) ≠ 2^19 → e % (2 * 2^22) ≠ 2^22 →
    (e % (2 * 2^23) = 2^23 → (∀ t ∈ ({7, 31, 97, 101, 127, 131, 151, 157} : Finset ℕ), ¬ t ∣ e)) →
    (e % (2 * 2^25) = 2^25 → (∀ t ∈ ({7, 17, 37, 41, 43, 53, 61, 67, 83, 101, 107, 113, 137, 151, 157} : Finset ℕ), ¬ t ∣ e)) →
    (e % (2 * 2^26) = 2^26 → (∀ t ∈ ({13, 59, 61, 71, 89, 113, 149} : Finset ℕ), ¬ t ∣ e)) →
    (e % (2 * 2^27) = 2^27 → (∀ t ∈ ({23, 67, 149, 151} : Finset ℕ), ¬ t ∣ e)) →
    (∀ k ∈ ({48, 52, 93} : Finset ℕ), e % (2*2^k) ≠ 2^k) → padicValNat 2 n ≤ A

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

private theorem modular_witness {b d k : ℕ}
    (h : (fun r : ℕ => r^2%d)^[k] (b%d)+1=d) : d ∣ b^(2^k)+1 := by
  have it (j : ℕ) : (fun r : ℕ => r^2%d)^[j] (b%d)=b^(2^j)%d := by
    induction j with
    | zero => simp
    | succ j ih => rw [Function.iterate_succ_apply',ih,←Nat.pow_mod,←pow_mul,←pow_succ]
  rw [it] at h
  have H := Nat.div_add_mod (b^(2^k)) d
  refine ⟨b^(2^k)/d+1,?_⟩
  rw [Nat.mul_add,Nat.mul_one]; omega



private theorem residue_obstruction {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (u : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) (hn5 : 5 ∣ n)
    (h2 : r.Coprime 2) (h5 : ¬5 ∣ r) (hz : ¬257 ∣ r) (h3 : r%3=2)
    (hd : r ∣ 257^(n.factorization 257)+1) : False := by
  obtain ⟨d257,hs⟩ := simple_of_unique_repeated hn.2.ne' u
  have balance := prod_eq_two_mul hn
  have mem {p : ℕ} (hp : p.Prime) (hd : p ∣ n) : p ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, hd, hn.2.ne'⟩
  have src : 1 + 257^(n.factorization 257) ∣ 2*n :=
    balance ▸ Finset.dvd_prod_of_mem _ (mem (by norm_num) d257)
  rw [add_comm] at src
  have hrn := h2.dvd_of_dvd_mul_left (hd.trans src)
  obtain ⟨p,hp,hpr,hpm⟩ := exists_prime_mod3 r h3
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact (Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2) hpr dvd_rfl) h2
  have hp5 : p ≠ 5 := fun h => h5 (h ▸ hpr)
  have hpz : p ≠ 257 := fun h => hz (h ▸ hpr)
  have pm := mem hp (hpr.trans hrn)
  have qm := mem (by decide : Nat.Prime 5) hn5
  have sub : ({p,5} : Finset ℕ) ⊆ n.primeFactors := by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact pm
    · rw [Finset.mem_singleton.mp ht]; exact qm
  have hx := Finset.prod_dvd_prod_of_subset _ _ (fun t => 1+t^n.factorization t) sub
  rw [Finset.prod_pair hp5,balance,hs p pm hp2 hpz,hs 5 qm (by decide) (by decide),pow_one,pow_one] at hx
  have h3p : 3 ∣ 1+p := Nat.dvd_of_mod_eq_zero (by omega)
  have h9 : 3^2 ∣ 2*n := (Nat.mul_dvd_mul h3p (by decide : 3 ∣ 1+5)).trans hx
  have h9n := (by decide : (3^2).Coprime 2).dvd_of_dvd_mul_left h9
  have hh := (u 3).mp ⟨Nat.prime_three,by decide,h9n⟩
  omega



/-- A modular witness for the d-th shift remains a witness at odd multiples,
so a prime factor of the odd part of the exponent can be excluded. -/
private theorem eliminate {n k t r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (u : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) (h5 : 5 ∣ n)
    (level : n.factorization 257 % (2 * 2^k) = 2^k)
    (cert : t.Coprime (2^k) ∧ r.Coprime 2 ∧ ¬ 5 ∣ r ∧ ¬ 257 ∣ r ∧ r%3=2 ∧
      (fun x : ℕ => x^2%r)^[k] ((257^t)%r) + 1 = r) : ¬ t ∣ n.factorization 257 := by
  intro ht
  let f := n.factorization 257
  let j := 2 * (f / (2 * 2^k)) + 1
  have hj : Odd j := ⟨_,rfl⟩
  have hmod := Nat.mod_add_div f (2 * 2^k)
  change f % (2 * 2^k) = 2^k at level
  rw [level] at hmod
  have hf : f=2^k*j := by
    calc f = 2^k + (2*2^k) * (f/(2*2^k)) := hmod.symm
         _ = 2^k*j := by dsimp [j]; ring
  change t ∣ f at ht
  obtain ⟨hcop,hr2,hr5,hr257,hr3,hseed⟩ := cert
  obtain ⟨b,hb⟩ := hcop.dvd_of_dvd_mul_left (hf ▸ ht : t ∣ 2^k*j)
  have hob : Odd b := (Nat.odd_mul.mp (hb ▸ hj)).2
  have hfb : f=(t*2^k)*b := by
    calc f = 2^k*(t*b) := by rw [hf,hb]
         _ = (t*2^k)*b := by ring
  apply residue_obstruction hn u h5 hr2 hr5 hr257 hr3
  change r ∣ 257^f+1
  rw [hfb,pow_mul]
  apply dvd_trans _ (by simpa using hob.nat_add_dvd_pow_add_pow (257^(t*2^k)) 1)
  rw [pow_mul]
  exact modular_witness hseed

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1.H1 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩ ⟨C,hC⟩
  refine ⟨max A (max B C), fun n hn u ha he h5 => ?_⟩
  let e := n.factorization 257
  have block19 (hk : e % (2 * 2^19) = 2^19) : (∀ t ∈ ({13, 19, 41, 47, 59, 67, 73, 83, 109, 113, 131, 163, 193} : Finset ℕ), ¬ t ∣ e) := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact eliminate (r := 13631489) hn u h5 hk (by decide +kernel)
    · exact eliminate (r := 166595657729) hn u h5 hk (by decide +kernel)
    · exact eliminate (r := 1451310972929) hn u h5 hk (by decide +kernel)
    · exact eliminate (r := 1133510657) hn u h5 hk (by decide +kernel)
    · exact eliminate (r := 447229198337) hn u h5 hk (by decide +kernel)
    · exact eliminate (r := 70254593) hn u h5 hk (by decide +kernel)
    · exact eliminate (r := 2710036283393) hn u h5 hk (by decide +kernel)
    · exact eliminate (r := 4351590401) hn u h5 hk (by decide +kernel)
    · exact eliminate (r := 61490593793) hn u h5 hk (by decide +kernel)
    · exact eliminate (r := 30096228353) hn u h5 hk (by decide +kernel)
    · exact eliminate (r := 2747269121) hn u h5 hk (by decide +kernel)
    · exact eliminate (r := 683671553) hn u h5 hk (by decide +kernel)
    · exact eliminate (r := 1046279618561) hn u h5 hk (by decide +kernel)
  have block22 (hk : e % (2 * 2^22) = 2^22) : (∀ t ∈ ({5, 11, 71, 73, 89, 103, 107, 179} : Finset ℕ), ¬ t ∣ e) := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact eliminate (r := 167772161) hn u h5 hk (by decide +kernel)
    · exact eliminate (r := 645922817) hn u h5 hk (by decide +kernel)
    · exact eliminate (r := 595591169) hn u h5 hk (by decide +kernel)
    · exact eliminate (r := 4785046552577) hn u h5 hk (by decide +kernel)
    · exact eliminate (r := 164248944641) hn u h5 hk (by decide +kernel)
    · exact eliminate (r := 7223262576641) hn u h5 hk (by decide +kernel)
    · exact eliminate (r := 897581057) hn u h5 hk (by decide +kernel)
    · exact eliminate (r := 150156083201) hn u h5 hk (by decide +kernel)
  have block23 (hk : e % (2 * 2^23) = 2^23) : (∀ t ∈ ({7, 31, 97, 101, 127, 131, 151, 157} : Finset ℕ), ¬ t ∣ e) := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact eliminate (r := 19847446529) hn u h5 hk (by decide +kernel)
    · exact eliminate (r := 378108116993) hn u h5 hk (by decide +kernel)
    · exact eliminate (r := 1617625612289) hn u h5 hk (by decide +kernel)
    · exact eliminate (r := 593074585601) hn u h5 hk (by decide +kernel)
    · exact eliminate (r := 2130706433) hn u h5 hk (by decide +kernel)
    · exact eliminate (r := 4395630593) hn u h5 hk (by decide +kernel)
    · exact eliminate (r := 2533359617) hn u h5 hk (by decide +kernel)
    · exact eliminate (r := 2634022913) hn u h5 hk (by decide +kernel)
  have block25 (hk : e % (2 * 2^25) = 2^25) : (∀ t ∈ ({7, 17, 37, 41, 43, 53, 61, 67, 83, 101, 107, 113, 137, 151, 157} : Finset ℕ), ¬ t ∣ e) := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact eliminate (r := 469762049) hn u h5 hk (by decide +kernel)
    · exact eliminate (r := 2281701377) hn u h5 hk (by decide +kernel)
    · exact eliminate (r := 2483027969) hn u h5 hk (by decide +kernel)
    · exact eliminate (r := 376950489089) hn u h5 hk (by decide +kernel)
    · exact eliminate (r := 2885681153) hn u h5 hk (by decide +kernel)
    · exact eliminate (r := 49794777089) hn u h5 hk (by decide +kernel)
    · exact eliminate (r := 12272734830593) hn u h5 hk (by decide +kernel)
    · exact eliminate (r := 7153603575809) hn u h5 hk (by decide +kernel)
    · exact eliminate (r := 11490983673857) hn u h5 hk (by decide +kernel)
    · exact eliminate (r := 13555990529) hn u h5 hk (by decide +kernel)
    · exact eliminate (r := 14361296897) hn u h5 hk (by decide +kernel)
    · exact eliminate (r := 106166222849) hn u h5 hk (by decide +kernel)
    · exact eliminate (r := 18387828737) hn u h5 hk (by decide +kernel)
    · exact eliminate (r := 8795824586753) hn u h5 hk (by decide +kernel)
    · exact eliminate (r := 27857426317313) hn u h5 hk (by decide +kernel)
  have block26 (hk : e % (2 * 2^26) = 2^26) : (∀ t ∈ ({13, 59, 61, 71, 89, 113, 149} : Finset ℕ), ¬ t ∣ e) := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact eliminate (r := 3489660929) hn u h5 hk (by decide +kernel)
    · exact eliminate (r := 7918845953) hn u h5 hk (by decide +kernel)
    · exact eliminate (r := 360240381953) hn u h5 hk (by decide +kernel)
    · exact eliminate (r := 9529458689) hn u h5 hk (by decide +kernel)
    · exact eliminate (r := 2735491514369) hn u h5 hk (by decide +kernel)
    · exact eliminate (r := 333665271809) hn u h5 hk (by decide +kernel)
    · exact eliminate (r := 19998441473) hn u h5 hk (by decide +kernel)
  have block27 (hk : e % (2 * 2^27) = 2^27) : (∀ t ∈ ({23, 67, 149, 151} : Finset ℕ), ¬ t ∣ e) := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact eliminate (r := 12348030977) hn u h5 hk (by decide +kernel)
    · exact eliminate (r := 1636650975233) hn u h5 hk (by decide +kernel)
    · exact eliminate (r := 1399890903041) hn u h5 hk (by decide +kernel)
    · exact eliminate (r := 2107755200513) hn u h5 hk (by decide +kernel)
  have high : ∀ k ∈ ({48, 52, 93} : Finset ℕ), e % (2*2^k) ≠ 2^k := by
    intro k hk hlevel
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl
    · exact eliminate (t := 1) (r := 31525197391593473) hn u h5 hlevel (by decide +kernel) (one_dvd _)
    · exact eliminate (t := 1) (r := 164552523184863182849) hn u h5 hlevel (by decide +kernel) (one_dvd _)
    · exact eliminate (t := 1) (r := 4892339035255822846401338933249) hn u h5 hlevel (by decide +kernel) (one_dvd _)
  by_cases h19 : e % (2 * 2^19) = 2^19
  · exact (hA n hn u ha he h5 h19 (block19 h19)).trans (le_max_left _ _)
  by_cases h22 : e % (2 * 2^22) = 2^22
  · exact (hB n hn u ha he h5 h22 (block22 h22)).trans (by omega)
  exact (hC n hn u ha he h5 h19 h22 block23 block25 block26 block27 high).trans (by omega)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R2
