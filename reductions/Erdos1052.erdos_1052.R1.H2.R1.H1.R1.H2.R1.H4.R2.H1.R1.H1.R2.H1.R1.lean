import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R2

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.H1.R1.H1.R2.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.H1.R1.H1.R2.H1
-- Credit: @jannces

/-!
# More obstructions at level 19 of the 257 branch

With 5 dividing n, the factor 1+5 = 6 consumes the only allowed factor 3 of 2n.
So no unitary component 1 + q^(v_q n) (q = 2 or q = 257) may have a divisor that is
2 modulo 3 and coprime to 2, 5, 257. Modular witnesses then exclude 15 further odd
primes from the exponent e of 257, and 26 odd primes from a = v2(n) (since a = 8 mod 16,
s dividing a gives 2^(8s)+1 dividing 2^a+1). The residue is split by whether 3 divides a.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R2_H1_R1

/-- Residue with extra exclusions, 3 does not divide v2(n). -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
    padicValNat 2 n % 16 = 8 → Even (n.factorization 257) → 5 ∣ n →
    let e := n.factorization 257
    e % (2 * 2^19) = 2^19 →
    (∀ t ∈ ({13, 19, 41, 47, 59, 67, 73, 83, 109, 113, 131, 163, 193, 227, 241, 251, 263, 281, 367, 461, 467, 491, 509, 563, 571, 577, 587, 599} : Finset ℕ), ¬ t ∣ e) →
    (∀ s ∈ ({7, 29, 37, 47, 53, 67, 89, 113, 131, 163, 179, 191, 211, 223, 227, 233, 239, 263, 277, 307, 317, 331, 359, 373, 383, 389} : Finset ℕ), ¬ s ∣ padicValNat 2 n) →
    ¬ 3 ∣ padicValNat 2 n → padicValNat 2 n ≤ A

/-- Residue with extra exclusions, 3 divides v2(n). -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
    padicValNat 2 n % 16 = 8 → Even (n.factorization 257) → 5 ∣ n →
    let e := n.factorization 257
    e % (2 * 2^19) = 2^19 →
    (∀ t ∈ ({13, 19, 41, 47, 59, 67, 73, 83, 109, 113, 131, 163, 193, 227, 241, 251, 263, 281, 367, 461, 467, 491, 509, 563, 571, 577, 587, 599} : Finset ℕ), ¬ t ∣ e) →
    (∀ s ∈ ({7, 29, 37, 47, 53, 67, 89, 113, 131, 163, 179, 191, 211, 223, 227, 233, 239, 263, 277, 307, 317, 331, 359, 373, 383, 389} : Finset ℕ), ¬ s ∣ padicValNat 2 n) →
    3 ∣ padicValNat 2 n → padicValNat 2 n ≤ A

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

theorem witness_dvd {b d k : ℕ}
    (h : (fun r : ℕ => r^2%d)^[k] (b%d)+1=d) : d ∣ b^(2^k)+1 := by
  have it (j : ℕ) : (fun r : ℕ => r^2%d)^[j] (b%d)=b^(2^j)%d := by
    induction j with
    | zero => simp
    | succ j ih => rw [Function.iterate_succ_apply',ih,←Nat.pow_mod,←pow_mul,←pow_succ]
  rw [it] at h
  have H := Nat.div_add_mod (b^(2^k)) d
  refine ⟨b^(2^k)/d+1,?_⟩
  rw [Nat.mul_add,Nat.mul_one]; omega

theorem obstruction {n q r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (u : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) (hn5 : 5 ∣ n)
    (hq : q ∈ n.primeFactors)
    (h2 : r.Coprime 2) (h5 : ¬5 ∣ r) (hz : ¬257 ∣ r) (h3 : r%3=2)
    (hd : r ∣ q^(n.factorization q)+1) : False := by
  obtain ⟨d257,hs⟩ := simple_of_unique_repeated hn.2.ne' u
  have balance := prod_eq_two_mul hn
  have mem {p : ℕ} (hp : p.Prime) (hd : p ∣ n) : p ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, hd, hn.2.ne'⟩
  have src : 1 + q^(n.factorization q) ∣ 2*n :=
    balance ▸ Finset.dvd_prod_of_mem (fun t => 1 + t^n.factorization t) hq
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

theorem elimE {n k t r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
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
  have hk : f ≠ 0 := by
    rw [hf]; exact Nat.mul_ne_zero (by positivity) (by rintro h; rw [h] at hj; exact absurd hj (by decide))
  have h257 : 257 ∈ n.primeFactors := Nat.support_factorization n ▸ (Finsupp.mem_support_iff.mpr hk)
  apply obstruction hn u h5 h257 hr2 hr5 hr257 hr3
  change r ∣ 257^f+1
  rw [hfb,pow_mul]
  apply dvd_trans _ (by simpa using hob.nat_add_dvd_pow_add_pow (257^(t*2^k)) 1)
  rw [pow_mul]
  exact witness_dvd hseed

theorem elimA {n s r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (u : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) (h5 : 5 ∣ n)
    (ha : padicValNat 2 n % 16 = 8)
    (cert : s.Coprime 8 ∧ r.Coprime 2 ∧ ¬ 5 ∣ r ∧ ¬ 257 ∣ r ∧ r%3=2 ∧
      (fun x : ℕ => x^2%r)^[3] ((2^s)%r) + 1 = r) : ¬ s ∣ padicValNat 2 n := by
  intro hs
  have hf2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  set a := padicValNat 2 n with ha_def
  let j := 2 * (a / 16) + 1
  have hj : Odd j := ⟨_,rfl⟩
  have haj : a = 8 * j := by have := Nat.mod_add_div a 16; dsimp [j]; omega
  obtain ⟨hcop,hr2,hr5,hr257,hr3,hseed⟩ := cert
  obtain ⟨b,hb⟩ := hcop.dvd_of_dvd_mul_left (haj ▸ hs : s ∣ 8*j)
  have hob : Odd b := (Nat.odd_mul.mp (hb ▸ hj)).2
  have hk : n.factorization 2 ≠ 0 := by rw [hf2]; omega
  have h2 : 2 ∈ n.primeFactors := Nat.support_factorization n ▸ (Finsupp.mem_support_iff.mpr hk)
  apply obstruction hn u h5 h2 hr2 hr5 hr257 hr3
  rw [hf2, haj, hb]
  have e1 : 2^(8*(s*b)) = ((2^s)^(2^3))^b := by rw [← pow_mul, ← pow_mul]; ring_nf
  rw [e1]
  have hx := hob.nat_add_dvd_pow_add_pow ((2^s)^(2^3)) 1
  rw [one_pow] at hx
  exact (witness_dvd hseed).trans hx

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R2.H1 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn u ha he h5 e hl ht
  have hE : ∀ t ∈ ({13, 19, 41, 47, 59, 67, 73, 83, 109, 113, 131, 163, 193, 227, 241, 251, 263, 281, 367, 461, 467, 491, 509, 563, 571, 577, 587, 599} : Finset ℕ), ¬ t ∣ e := by
    intro t ht'
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht'
    rcases ht' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ht _ (by simp)
    · exact ht _ (by simp)
    · exact ht _ (by simp)
    · exact ht _ (by simp)
    · exact ht _ (by simp)
    · exact ht _ (by simp)
    · exact ht _ (by simp)
    · exact ht _ (by simp)
    · exact ht _ (by simp)
    · exact ht _ (by simp)
    · exact ht _ (by simp)
    · exact ht _ (by simp)
    · exact ht _ (by simp)
    · exact elimE (r := 9045016577) hn u h5 hl (by decide +kernel)
    · exact elimE (r := 3285188609) hn u h5 hl (by decide +kernel)
    · exact elimE (r := 5286749274113) hn u h5 hl (by decide +kernel)
    · exact elimE (r := 25371344897) hn u h5 hl (by decide +kernel)
    · exact elimE (r := 73073164289) hn u h5 hl (by decide +kernel)
    · exact elimE (r := 1494284763137) hn u h5 hl (by decide +kernel)
    · exact elimE (r := 402666815489) hn u h5 hl (by decide +kernel)
    · exact elimE (r := 2448424961) hn u h5 hl (by decide +kernel)
    · exact elimE (r := 2073819086849) hn u h5 hl (by decide +kernel)
    · exact elimE (r := 532657733633) hn u h5 hl (by decide +kernel)
    · exact elimE (r := 9419597283329) hn u h5 hl (by decide +kernel)
    · exact elimE (r := 4135475740673) hn u h5 hl (by decide +kernel)
    · exact elimE (r := 605028353) hn u h5 hl (by decide +kernel)
    · exact elimE (r := 134182076417) hn u h5 hl (by decide +kernel)
    · exact elimE (r := 428990267393) hn u h5 hl (by decide +kernel)
  have hS : ∀ s ∈ ({7, 29, 37, 47, 53, 67, 89, 113, 131, 163, 179, 191, 211, 223, 227, 233, 239, 263, 277, 307, 317, 331, 359, 373, 383, 389} : Finset ℕ), ¬ s ∣ padicValNat 2 n := by
    intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact elimA (r := 5153) hn u h5 ha (by decide +kernel)
    · exact elimA (r := 929) hn u h5 ha (by decide +kernel)
    · exact elimA (r := 80513) hn u h5 ha (by decide +kernel)
    · exact elimA (r := 3308801) hn u h5 ha (by decide +kernel)
    · exact elimA (r := 1697) hn u h5 ha (by decide +kernel)
    · exact elimA (r := 4289) hn u h5 ha (by decide +kernel)
    · exact elimA (r := 59170049) hn u h5 ha (by decide +kernel)
    · exact elimA (r := 3617) hn u h5 ha (by decide +kernel)
    · exact elimA (r := 1211489) hn u h5 ha (by decide +kernel)
    · exact elimA (r := 41729) hn u h5 ha (by decide +kernel)
    · exact elimA (r := 493203713) hn u h5 ha (by decide +kernel)
    · exact elimA (r := 6113) hn u h5 ha (by decide +kernel)
    · exact elimA (r := 94529) hn u h5 ha (by decide +kernel)
    · exact elimA (r := 784961) hn u h5 ha (by decide +kernel)
    · exact elimA (r := 50849) hn u h5 ha (by decide +kernel)
    · exact elimA (r := 7457) hn u h5 ha (by decide +kernel)
    · exact elimA (r := 7649) hn u h5 ha (by decide +kernel)
    · exact elimA (r := 58913) hn u h5 ha (by decide +kernel)
    · exact elimA (r := 17729) hn u h5 ha (by decide +kernel)
    · exact elimA (r := 95096321) hn u h5 ha (by decide +kernel)
    · exact elimA (r := 40577) hn u h5 ha (by decide +kernel)
    · exact elimA (r := 275393) hn u h5 ha (by decide +kernel)
    · exact elimA (r := 11489) hn u h5 ha (by decide +kernel)
    · exact elimA (r := 23873) hn u h5 ha (by decide +kernel)
    · exact elimA (r := 122561) hn u h5 ha (by decide +kernel)
    · exact elimA (r := 51995297) hn u h5 ha (by decide +kernel)
  by_cases h3 : 3 ∣ padicValNat 2 n
  · exact le_max_of_le_right (hB n hn u ha he h5 hl hE hS h3)
  · exact le_max_of_le_left (hA n hn u ha he h5 hl hE hS h3)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R2_H1_R1
