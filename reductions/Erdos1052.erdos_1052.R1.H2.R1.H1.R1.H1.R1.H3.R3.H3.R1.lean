import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R3

/-! A chain of simple odd prime factors is cut at exceptional successors whose shifted value either contains four or at least three distinct primes. On all remaining stretches the predecessor is doubled and one subtracted; the valuation of p-1 rises by one each step. Four consecutive primes in such a stretch are all 1 modulo 15. The two hypotheses are local counts of exceptional suppliers and a dyadic bound on endpoints of a four-term stretch. -/


open Finset
namespace OMA.DyadicChain

-- Pure stretches multiply p-1 by powers of 2.
lemma pure_shift {c : ℕ → ℕ} {s l : ℕ}
    (hp : 1 ≤ c s)
    (hd : ∀ j<l, c (s+j+1)+1=2*c (s+j)) :
    c (s+l)-1=2^l*(c s-1) := by
  induction l with
  | zero => simp
  | succ l ih =>
    have he := hd l (by omega)
    have hprev := ih (fun j hj => hd j (by omega))
    have hc : 1≤c (s+l) := by
      by_contra h
      have : c (s+l)=0 := by omega
      rw [this] at he
      omega
    have hstep : c (s+l+1)-1=2*(c (s+l)-1) := by omega
    rw [show s+(l+1)=s+l+1 by omega,hstep,hprev,pow_succ]
    ring

-- An all-doubling path of length at least three necessarily lies in residue 1 mod 15.
lemma pure_mod15 {c : ℕ → ℕ} {s l : ℕ}
    (hp : ∀ j≤l, (c (s+j)).Prime ∧ 5≤c (s+j))
    (hd : ∀ j<l, c (s+j+1)+1=2*c (s+j))
    (hl : 3≤l) : c (s+l)%15=1 := by
  have hp0 := hp 0 (by omega)
  simp only [Nat.add_zero] at hp0
  have hp1 := hp 1 (by omega)
  have hp2 := hp 2 (by omega)
  have hp3 := hp 3 (by omega)
  have e0 := hd 0 (by omega)
  have e1 := hd 1 (by omega)
  have e2 := hd 2 (by omega)
  simp only [Nat.add_zero] at e0
  have hidx2 : s+1+1=s+2 := by omega
  have hidx3 : s+2+1=s+3 := by omega
  rw [hidx2] at e1
  rw [hidx3] at e2
  have ne0 : c s % 5 ≠ 0 := by
    intro hz
    have he := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 5) hp0.1).mp (Nat.dvd_of_mod_eq_zero hz)
    have e : c s=5 := he.symm
    have h : c (s+1)=9 := by omega
    rw [h] at hp1
    exact (by decide : ¬ Nat.Prime 9) hp1.1
  have hgt1 : 5<c (s+1) := by omega
  have hgt2 : 5<c (s+2) := by omega
  have hgt3 : 5<c (s+3) := by omega
  have hn1 : c (s+1)%5≠0 := by
    intro hz
    have he := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 5) hp1.1).mp (Nat.dvd_of_mod_eq_zero hz)
    omega
  have hn2 : c (s+2)%5≠0 := by
    intro hz
    have he := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 5) hp2.1).mp (Nat.dvd_of_mod_eq_zero hz)
    omega
  have hn3 : c (s+3)%5≠0 := by
    intro hz
    have he := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 5) hp3.1).mp (Nat.dvd_of_mod_eq_zero hz)
    omega
  have h5 : c s%5=1 := by
    have hr : c s % 5 < 5 := Nat.mod_lt _ (by decide)
    interval_cases he : c s % 5 <;> omega
  have hn03 : c s%3≠0 := by
    intro hz
    have he := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 3) hp0.1).mp (Nat.dvd_of_mod_eq_zero hz)
    omega
  have hn13 : c (s+1)%3≠0 := by
    intro hz
    have he := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 3) hp1.1).mp (Nat.dvd_of_mod_eq_zero hz)
    omega
  have h3 : c s%3=1 := by omega
  have h15 : c s%15=1 := by omega
  have prop : ∀ j≤l, c (s+j)%15=1 := by
    intro j
    induction j with
    | zero => simpa using h15
    | succ j ih =>
      intro hj
      have h := hd j (by omega)
      have hprev := ih (by omega)
      rw [show s+(j+1)=s+j+1 by omega]
      omega
  exact prop l le_rfl

lemma pure_val_bound {c : ℕ → ℕ} {s l B : ℕ}
    (hp : ∀ j≤l, (c (s+j)).Prime ∧ 5≤c (s+j))
    (hd : ∀ j<l, c (s+j+1)+1=2*c (s+j))
    (hbound : c (s+l)%15=1 → ¬ 2^(B+1) ∣ c (s+l)-1) :
    l ≤ max 2 B := by
  by_contra hh
  push_neg at hh
  have h3 : 3≤l := by have := le_max_left 2 B; omega
  have hB : B+1≤l := by have := le_max_right 2 B; omega
  have h := pure_mod15 hp hd h3
  have e := pure_shift (c:=c) (s:=s) (l:=l) (by have := (hp 0 (by omega)).2; simpa using this.trans' (by decide : 1≤5)) hd
  apply hbound h
  rw [e]
  exact (pow_dvd_pow 2 hB).trans (dvd_mul_right _ _)

end OMA.DyadicChain

open Finset
namespace OMA.DyadicChain

lemma jump_succ {c : ℕ → ℕ} (i : ℕ) :
    ((range (i+1)).filter (fun j => c (j+1)+1 ≠ 2*c j)).card =
    ((range i).filter (fun j => c (j+1)+1 ≠ 2*c j)).card +
      if c (i+1)+1=2*c i then 0 else 1 := by
  classical
  by_cases h : c (i+1)+1=2*c i
  · simp [range_add_one,filter_insert,h]
  · simp [range_add_one,filter_insert,h]

lemma count_bound {c : ℕ → ℕ} {k B : ℕ}
    (hB : ∀ s l, s+l≤k →
      (∀ j<l, c (s+j+1)+1=2*c (s+j)) → l≤B) :
    k ≤ (B+1)*(((range k).filter (fun j => c (j+1)+1 ≠ 2*c j)).card+1) := by
  classical
  let J : ℕ → ℕ := fun t => ((range t).filter (fun j => c (j+1)+1 ≠ 2*c j)).card
  have hJ (i : ℕ) := jump_succ (c:=c) i
  have main : ∀ t≤k, ∃ s≤t,
      (∀ j<t-s, c (s+j+1)+1=2*c (s+j)) ∧
      t≤(B+1)*J t+(t-s) := by
    intro t
    induction t with
    | zero =>
      intro _
      exact ⟨0,le_rfl,fun j hj => by omega,by omega⟩
    | succ t ih =>
      intro ht
      obtain ⟨s,hs,hpure,hcount⟩ := ih (by omega)
      have hcap := hB s (t-s) (by omega) hpure
      have hJs : J (t+1)=J t + if c (t+1)+1=2*c t then 0 else 1 := hJ t
      by_cases he : c (t+1)+1=2*c t
      · refine ⟨s,by omega,?_,?_⟩
        · intro j hj
          by_cases hj' : j<t-s
          · exact hpure j hj'
          · have eq : s+j=t := by omega
            rw [eq]
            exact he
        · have hj0 : J (t+1)=J t := by simpa only [if_pos he,Nat.add_zero] using hJs
          rw [hj0]
          omega
      · refine ⟨t+1,le_rfl,fun j hj => by omega,?_⟩
        rw [hJs,if_neg he,Nat.mul_succ]
        omega
  obtain ⟨s,hs,hpure,hcount⟩ := main k le_rfl
  have hc := hB s (k-s) (by omega) hpure
  change k ≤ (B+1)*(J k+1)
  rw [Nat.mul_succ]
  omega

lemma dyadic_height {c : ℕ → ℕ} {k B J : ℕ}
    (hp : ∀ i≤k, (c i).Prime ∧ 5≤c i)
    (hj : ((range k).filter (fun i => c (i+1)+1 ≠ 2*c i)).card≤J)
    (hv : ∀ i≤k, c i%15=1 → ¬ 2^(B+1)∣c i-1) :
    k ≤ (max 2 B+1)*(J+1) := by
  have hb : ∀ s l, s+l≤k →
      (∀ j<l, c (s+j+1)+1=2*c (s+j)) → l ≤ max 2 B := by
    intro s l hsl hd
    exact pure_val_bound (fun j hj => hp (s+j) (by omega)) hd (hv (s+l) hsl)
  exact (count_bound hb).trans (Nat.mul_le_mul_left _ (by omega))

end OMA.DyadicChain

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 main
namespace OMA.DyadicChain

lemma edge_exception {p q : ℕ} (hp : p.Prime) (hp2 : p≠2) (hq : q.Prime) (hq2 : q≠2)
    (hd : p∣q+1) (hsq : ¬ p*p∣q+1)
    (hne : q+1≠2*p) : 4∣q+1 ∨ 3≤(q+1).primeFactors.card := by
  by_contra! hh
  have h2 : 2∣q+1 := by
    obtain ⟨t,ht⟩ := hq.odd_of_ne_two hq2
    exact ⟨t+1,by omega⟩
  have h2m : 2∈(q+1).primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,h2,by omega⟩
  have hpm : p∈(q+1).primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩
  have hsub : ({2,p}:Finset ℕ)⊆(q+1).primeFactors := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl <;> assumption
  have hcard : ({2,p}:Finset ℕ).card=2 := card_pair (Ne.symm hp2)
  have hset : ({2,p}:Finset ℕ)=(q+1).primeFactors :=
    eq_of_subset_of_card_le hsub (by rw [hcard]; omega)
  obtain ⟨a,b,E⟩ := two_pow_mul_pow_of_odd_primes_eq (M:=q+1) (z:=p) (by omega)
    (fun r hr hr2 hrd => by
      have hm : r∈(q+1).primeFactors := Nat.mem_primeFactors.mpr ⟨hr,hrd,by omega⟩
      rw [← hset] at hm
      simp only [mem_insert,mem_singleton] at hm
      exact hm.resolve_left hr2)
  have ha : a≠0 := by
    intro haz
    rw [haz,pow_zero,one_mul] at E
    have hodd := hp.odd_of_ne_two hp2
    have hr : Odd (p^b) := hodd.pow
    rw [← E] at hr
    obtain ⟨t,ht⟩ := hr
    obtain ⟨u,hu⟩ := h2
    omega
  have hb : b≠0 := by
    intro hbz
    rw [hbz,pow_zero,mul_one] at E
    rw [E] at hd
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hd))
  have ha1 : a=1 := by
    by_contra he
    apply hh.1
    rw [E]
    have he' : 2≤a := by omega
    exact (show 4∣2^a from pow_dvd_pow 2 he').trans (dvd_mul_right _ _)
  have hb1 : b=1 := by
    by_contra he
    apply hsq
    rw [E,← pow_two]
    exact (pow_dvd_pow p (by omega : 2≤b)).trans (dvd_mul_left _ _)
  exact hne (by simpa [ha1,hb1] using E)

lemma square_exclusion {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h3 : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3)
    {p q : ℕ} (hp : p.Prime) (hp2 : p≠2) (hp3 : p≠3)
    (hq : q.Prime) (hq2 : q≠2) (hq3 : q≠3) (hqn : q∣n) :
    ¬ p*p∣q+1 := by
  have hn0 := hn.2.ne'
  have hpq : q∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq,hqn,hn0⟩
  have hqpos := hq.factorization_pos_of_dvd hn0 hqn
  have hqnot : ¬2≤n.factorization q := fun he =>
    hq3 ((h3 q).mp ⟨hq,hq2,(hq.pow_dvd_iff_le_factorization hn0).mpr he⟩)
  have he : n.factorization q=1 := by omega
  intro hd
  have hprod := prod_eq_two_mul hn
  have hdiv : p*p∣(∏ r∈n.primeFactors, (1+r^n.factorization r)) := by
    apply dvd_trans _ (Finset.dvd_prod_of_mem (fun r => 1+r^n.factorization r) hpq)
    rwa [he,pow_one,add_comm]
  rw [hprod,← pow_two] at hdiv
  have hcop : Nat.Coprime (p^2) 2 := Nat.Coprime.pow_left _ ((Nat.coprime_primes hp Nat.prime_two).mpr hp2)
  exact hp3 ((h3 p).mp ⟨hp,hp2,hcop.dvd_of_dvd_mul_left hdiv⟩)

lemma chain_lt {c : ℕ → ℕ} {k : ℕ} (hed : ∀ i<k, c i<c (i+1)) :
    ∀ j≤k, ∀ i<j, c i<c j := by
  intro j
  induction j with
  | zero => omega
  | succ j ih =>
    intro hj i hi
    by_cases he : i=j
    · subst i
      exact hed j (by omega)
    · exact (ih (by omega) i (by omega)).trans (hed j (by omega))

lemma exceptional_count {P : Finset ℕ} {c : ℕ → ℕ} {k : ℕ}
    (hm : ∀ i≤k, c i∈P)
    (hed : ∀ i<k, c i<c (i+1) ∧ c i∣c (i+1)+1)
    (hp : ∀ p∈P,p.Prime ∧ p≠2)
    (hsq : ∀ p∈P, ∀ q∈P, ¬ p*p∣q+1) :
    ((range k).filter (fun i => c (i+1)+1 ≠ 2*c i)).card ≤
      (P.filter (fun q => (∃ p∈P,p∣q+1) ∧ (4∣q+1 ∨ 3≤(q+1).primeFactors.card))).card := by
  classical
  let D := (range k).filter (fun i => c (i+1)+1 ≠ 2*c i)
  let E := P.filter (fun q => (∃ p∈P,p∣q+1) ∧ (4∣q+1 ∨ 3≤(q+1).primeFactors.card))
  have hsub : D.image (fun i => c (i+1)) ⊆ E := by
    intro q hq
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
    obtain ⟨hi1,hi2⟩ := mem_filter.mp hi
    have hik := mem_range.mp hi1
    have h1 := hm i (by omega)
    have h2 := hm (i+1) (by omega)
    have h := hed i hik
    exact mem_filter.mpr ⟨h2,⟨c i,h1,h.2⟩,
      edge_exception (hp _ h1).1 (hp _ h1).2 (hp _ h2).1 (hp _ h2).2 h.2 (hsq _ h1 _ h2) hi2⟩
  have hlt := chain_lt (fun i hi => (hed i hi).1)
  have hinj : Set.InjOn (fun i => c (i+1)) D := by
    intro i hi j hj he
    have hik := mem_range.mp (mem_filter.mp hi).1
    have hjk := mem_range.mp (mem_filter.mp hj).1
    rcases lt_trichotomy i j with h|h|h
    · exact False.elim ((hlt (j+1) (by omega) (i+1) (by omega)).ne he)
    · exact h
    · exact False.elim ((hlt (i+1) (by omega) (j+1) (by omega)).ne he.symm)
  have hc := card_le_card hsub
  rwa [card_image_iff.mpr hinj] at hc

end OMA.DyadicChain

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R3_H3_R1
open Finset OMA.DyadicChain

def H1 : Prop :=
  ∃ J : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    200 < n.factorization 3 →
    (∀ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37,
        38, 39, 41, 43, 44, 46, 47, 49, 52, 53, 55, 57, 58, 59, 61, 62, 64, 65, 67, 68, 71, 73,
        74, 76, 77, 79, 82, 83, 86, 89, 91, 92, 94, 95, 97, 101, 103, 106, 107, 109, 113, 116,
        118, 121, 122, 124, 127, 128, 131, 133, 134, 137, 139, 142, 143, 146, 148, 149, 151, 157,
        158, 163, 164, 166, 167, 169, 172, 173, 178, 179, 181, 188, 191, 193, 194, 197, 199} : Finset ℕ),
      n.factorization 3 % (2 * d) ≠ d) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    35∣n →
    let P := (n.primeFactors.erase 2).filter (fun r => r≠3)
    (P.filter (fun q => (∃ p∈P,p∣q+1) ∧
      (4∣q+1 ∨ 3≤(q+1).primeFactors.card))).card ≤ J

def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    200 < n.factorization 3 →
    (∀ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37,
        38, 39, 41, 43, 44, 46, 47, 49, 52, 53, 55, 57, 58, 59, 61, 62, 64, 65, 67, 68, 71, 73,
        74, 76, 77, 79, 82, 83, 86, 89, 91, 92, 94, 95, 97, 101, 103, 106, 107, 109, 113, 116,
        118, 121, 122, 124, 127, 128, 131, 133, 134, 137, 139, 142, 143, 146, 148, 149, 151, 157,
        158, 163, 164, 166, 167, 169, 172, 173, 178, 179, 181, 188, 191, 193, 194, 197, 199} : Finset ℕ),
      n.factorization 3 % (2 * d) ≠ d) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    35∣n →
    let P := (n.primeFactors.erase 2).filter (fun r => r≠3)
    ∀ x y z p : ℕ, x∈P → y∈P → z∈P → p∈P →
      y+1=2*x → z+1=2*y → p+1=2*z → p%15=1 → ¬ 2^(B+1) ∣ p-1

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R3.H3 := by
  rintro ⟨J,hJ⟩ ⟨B,hB⟩
  refine ⟨(max 2 B+1)*(J+1), ?_⟩
  intro n hn h3 he hes has h35
  let P := (n.primeFactors.erase 2).filter (fun r => r≠3)
  change ∀ (k : ℕ) (c : ℕ → ℕ), (∀ i≤k,c i∈P) →
    (∀ i<k,c i<c (i+1) ∧ c i∣c (i+1)+1) →
    (c 0+1).primeFactors ⊆ ({2,3}:Finset ℕ) →
    k ≤ (max 2 B+1)*(J+1)
  intro k c hm hed hleaf
  have hp (p : ℕ) (hpP : p∈P) : p.Prime ∧ p≠2 ∧ p≠3 ∧ p∣n := by
    obtain ⟨hpE,hp3⟩ := Finset.mem_filter.mp hpP
    obtain ⟨hp2,hpF⟩ := Finset.mem_erase.mp hpE
    exact ⟨Nat.prime_of_mem_primeFactors hpF,hp2,hp3,Nat.dvd_of_mem_primeFactors hpF⟩
  have hp5 (i : ℕ) (hi : i≤k) : (c i).Prime ∧ 5≤c i := by
    have hh := hp (c i) (hm i hi)
    have h2 := hh.1.two_le
    have h4 : c i ≠ 4 := by
      intro h
      exact (by decide : ¬ Nat.Prime 4) (h ▸ hh.1)
    exact ⟨hh.1,by omega⟩
  have hsq : ∀ p∈P, ∀ q∈P, ¬ p*p∣q+1 := by
    intro p hpP q hqP
    obtain ⟨hpP,hp2,hp3,hpd⟩ := hp p hpP
    obtain ⟨hqP,hq2,hq3,hqd⟩ := hp q hqP
    exact square_exclusion hn h3 hpP hp2 hp3 hqP hq2 hq3 hqd
  have hcount := exceptional_count hm hed (fun p hpP => ⟨(hp p hpP).1,(hp p hpP).2.1⟩) hsq
  have hJ' := hJ n hn h3 he hes has h35
  have hj : ((range k).filter (fun i => c (i+1)+1 ≠ 2*c i)).card≤J := hcount.trans hJ'
  have hv := hB n hn h3 he hes has h35
  have hrun : ∀ s l, s+l≤k → (∀ j<l,c (s+j+1)+1=2*c (s+j)) → l ≤ max 2 B := by
    intro s l hsl hd
    by_contra! hh
    have h3l : 3≤l := by have := le_max_left 2 B; omega
    have hBl : B+1≤l := by have := le_max_right 2 B; omega
    have hpr : ∀ j≤l,(c (s+j)).Prime ∧ 5≤c (s+j) := fun j hj => hp5 (s+j) (by omega)
    have hmod := pure_mod15 hpr hd h3l
    have h1e : c (s+(l-2))+1=2*c (s+(l-3)) := by
      have h := hd (l-3) (by omega)
      rwa [show s+(l-3)+1=s+(l-2) by omega] at h
    have h2e : c (s+(l-1))+1=2*c (s+(l-2)) := by
      have h := hd (l-2) (by omega)
      rwa [show s+(l-2)+1=s+(l-1) by omega] at h
    have h3e : c (s+l)+1=2*c (s+(l-1)) := by
      have h := hd (l-1) (by omega)
      rwa [show s+(l-1)+1=s+l by omega] at h
    have hdv := hv (c (s+(l-3))) (c (s+(l-2))) (c (s+(l-1))) (c (s+l))
      (hm _ (by omega)) (hm _ (by omega)) (hm _ (by omega)) (hm _ hsl)
      h1e h2e h3e hmod
    apply hdv
    rw [pure_shift (c:=c) (s:=s) (l:=l) (by have := (hp5 s (by omega)).2; omega) hd]
    exact (pow_dvd_pow 2 hBl).trans (dvd_mul_right _ _)
  exact (count_bound hrun).trans (Nat.mul_le_mul_left _ (by omega))
end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R3_H3_R1
