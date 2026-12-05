import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic

/-! The seed and the denominator determine the entire finite prime tail.
Start with the odd seed primes outside the denominator and repeatedly adjoin
the eligible factors of one plus each reached prime. A missed prime after t
rounds would require a chain of t larger suppliers, forcing
(p - 1) * 2^t ≤ 2^a. Thus a rounds suffice.

This makes both remaining finiteness problems tests of the exponent alone.
For coprime seeds the seed must be squarefree. For seeds meeting the
denominator all square prime factors must divide the denominator. Both
branches exclude the progression twelve modulo twenty-four by independent
collisions at the primes 17 and 241.

The descending closure algorithm was described in team note #216797.
The bounded depth proof and progression obstruction are supplied here. -/

-- uses note #216797
-- uses note #216458
namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R2

def H1 : Prop :=
  ∀ d k : ℕ, Odd d → 1 < d → d < 2 ^ k → 2 ^ k < 2 * d →
    d.primeFactors.card = 1 →
    (¬ ∃ A : Finset ℕ, A ⊆ d.primeFactors ∧
      2 ^ k * (∏ q ∈ A, q) = d * (∏ q ∈ A, (q + 1))) →
    {a : ℕ | let u := 2^a+1
      let P := fun x : ℕ => x.primeFactors.filter (fun q => q ≠ 2 ∧ ¬q ∣ d)
      let step := fun F : Finset ℕ => F ∪ F.biUnion (fun z => P (1+z))
      let T := step^[a] (P u)
      max 5 k ≤ a ∧ a%24 ≠ 12 ∧ u.Coprime d ∧ Squarefree u ∧
      u*(∏ z ∈ T, (1+z)) = 2^(a+1-k)*d*(∏ z ∈ T, z)}.Finite

def H2 : Prop :=
  ∀ d k : ℕ, Odd d → 1 < d → d < 2 ^ k → 2 ^ k < 2 * d →
    d.primeFactors.card = 1 →
    (¬ ∃ A : Finset ℕ, A ⊆ d.primeFactors ∧
      2 ^ k * (∏ q ∈ A, q) = d * (∏ q ∈ A, (q + 1))) →
    {a : ℕ | let u := 2^a+1
      let P := fun x : ℕ => x.primeFactors.filter (fun q => q ≠ 2 ∧ ¬q ∣ d)
      let step := fun F : Finset ℕ => F ∪ F.biUnion (fun z => P (1+z))
      let T := step^[a] (P u)
      max 5 k ≤ a ∧ a%24 ≠ 12 ∧ ¬u.Coprime d ∧ (∀ p, p.Prime → p^2 ∣ u → p ∣ d) ∧
      u*(∏ z ∈ T, (1+z)) = 2^(a+1-k)*d*(∏ z ∈ T, z)}.Finite



lemma flow {u h d : ℕ} {T : Finset ℕ}
    (ht : ∀ p ∈ T, p.Prime ∧ p ≠ 2)
    (bal : u * (∏ p ∈ T, (1+p)) = 2^h*d*(∏ p ∈ T, p))
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hpd : ¬ p ∣ d) :
    p ∈ T ↔ p ∣ u ∨ ∃ z ∈ T, p < z ∧ p ∣ 1+z := by
  have h2 : ¬ p ∣ 2^h := fun hh => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hh))
  constructor
  · intro hm
    have hprod : p ∣ ∏ q ∈ T, q := Finset.dvd_prod_of_mem (fun q : ℕ => q) hm
    have hd := dvd_mul_of_dvd_right hprod (2^h*d)
    rw [← bal] at hd
    rcases hp.dvd_mul.mp hd with hh | hh
    · exact Or.inl hh
    obtain ⟨z,hz,hdiv⟩ := (hp.prime.dvd_finsetProd_iff _).mp hh
    have hle := Nat.le_of_dvd (by omega : 0 < 1+z) hdiv
    have hne : p ≠ z := by
      rintro rfl
      exact hp.not_dvd_one ((Nat.dvd_add_left (dvd_refl p)).mp hdiv)
    obtain ⟨i,hi⟩ := hp.odd_of_ne_two hp2
    obtain ⟨j,hj⟩ := (ht z hz).1.odd_of_ne_two (ht z hz).2
    exact Or.inr ⟨z,hz,by omega,hdiv⟩
  · intro hh
    have hd : p ∣ u * ∏ q ∈ T, (1+q) := by
      rcases hh with hu | ⟨z,hz,_,hzp⟩
      · exact dvd_mul_of_dvd_left hu _
      · exact dvd_mul_of_dvd_right (hzp.trans (Finset.dvd_prod_of_mem (fun q : ℕ => 1+q) hz)) _
    rw [bal] at hd
    rcases hp.dvd_mul.mp hd with hh | hh
    · exact False.elim ((hp.dvd_mul.mp hh).elim h2 hpd)
    obtain ⟨z,hz,hdiv⟩ := (hp.prime.dvd_finsetProd_iff _).mp hh
    exact ((Nat.prime_dvd_prime_iff_eq hp (ht z hz).1).mp hdiv).symm ▸ hz

lemma canonical {a h d : ℕ} {T : Finset ℕ}
    (ht : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ ¬p ∣ d)
    (bal : (2^a+1)*(∏ z ∈ T, (1+z)) = 2^h*d*(∏ z ∈ T, z)) :
    let P := fun x : ℕ => x.primeFactors.filter (fun q => q ≠ 2 ∧ ¬q ∣ d)
    let step := fun F : Finset ℕ => F ∪ F.biUnion (fun z => P (1+z))
    step^[a] (P (2^a+1)) = T := by
  classical
  let P := fun x : ℕ => x.primeFactors.filter (fun q => q ≠ 2 ∧ ¬q ∣ d)
  let step := fun F : Finset ℕ => F ∪ F.biUnion (fun z => P (1+z))
  let F := fun t : ℕ => step^[t] (P (2^a+1))
  change F a = T
  have hstep (t : ℕ) : F (t+1) = F t ∪ (F t).biUnion (fun z => P (1+z)) :=
    Function.iterate_succ_apply' _ _ _
  have root (t : ℕ) : P (2^a+1) ⊆ F t := by
    induction t with
    | zero => exact Finset.Subset.refl _
    | succ t ih => rw [hstep]; exact ih.trans Finset.subset_union_left
  have fl := fun {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hpd : ¬p ∣ d) =>
    flow (fun z hz => ⟨(ht z hz).1,(ht z hz).2.1⟩) bal hp hp2 hpd
  have subset (t : ℕ) : F t ⊆ T := by
    induction t with
    | zero =>
      intro p hp
      obtain ⟨hpf,hp2,hpd⟩ := Finset.mem_filter.mp (show p ∈ P (2^a+1) from hp)
      exact (fl (Nat.prime_of_mem_primeFactors hpf) hp2 hpd).mpr (Or.inl (Nat.dvd_of_mem_primeFactors hpf))
    | succ t ih =>
      intro p hp
      rw [hstep] at hp
      rcases Finset.mem_union.mp hp with hp | hp
      · exact ih hp
      obtain ⟨z,hz,hpz⟩ := Finset.mem_biUnion.mp hp
      obtain ⟨hpf,hp2,hpd⟩ := Finset.mem_filter.mp hpz
      have pp := Nat.prime_of_mem_primeFactors hpf
      have hd := Nat.dvd_of_mem_primeFactors hpf
      have hzT := ih hz
      have hle := Nat.le_of_dvd (by omega : 0 < 1+z) hd
      have hne : p ≠ z := by rintro rfl; exact pp.not_dvd_one ((Nat.dvd_add_left (dvd_refl p)).mp hd)
      obtain ⟨i,hi⟩ := pp.odd_of_ne_two hp2
      obtain ⟨j,hj⟩ := (ht z hzT).1.odd_of_ne_two (ht z hzT).2.1
      exact (fl pp hp2 hpd).mpr (Or.inr ⟨z,hzT,by omega,hd⟩)
  have hb (p : ℕ) (hp : p ∈ T) : p ≤ 2^a+1 := by
    have hn : T.Nonempty := ⟨p,hp⟩
    let m := T.max' hn
    have hm := Finset.max'_mem T hn
    obtain ⟨pp,hm2,hmd⟩ := ht m hm
    rcases (fl pp hm2 hmd).mp hm with hd | ⟨z,hz,hlt,_⟩
    · exact (Finset.le_max' _ _ hp).trans (Nat.le_of_dvd (by positivity) hd)
    · exact False.elim ((not_lt_of_ge (Finset.le_max' T z hz)) hlt)
  have cost (t p : ℕ) (hp : p ∈ T) (hm : p ∉ F t) : (p-1)*2^t ≤ 2^a := by
    induction t generalizing p with
    | zero => simpa using (Nat.sub_le_sub_right (hb p hp) 1)
    | succ t ih =>
      obtain ⟨pp,hp2,hpd⟩ := ht p hp
      rcases (fl pp hp2 hpd).mp hp with hseed | ⟨z,hz,hlt,hd⟩
      · exact False.elim (hm (root (t+1) (Finset.mem_filter.mpr
          ⟨Nat.mem_primeFactors.mpr ⟨pp,hseed,by positivity⟩, hp2,hpd⟩)))
      have hprev : z ∉ F t := by
        intro hzF
        apply hm
        rw [hstep]
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨z,hzF,Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pp,hd,by positivity⟩,hp2,hpd⟩⟩)
      have hsize := ih z hz hprev
      obtain ⟨k,hk⟩ := hd
      have hk2 : 2 ≤ k := by
        by_contra hh
        have : k=0 ∨ k=1 := by omega
        rcases this with hh | hh
        · simp [hh] at hk
        · simp [hh] at hk; omega
      have hl := Nat.mul_le_mul_left p hk2
      have hhalf : (p-1)*2 ≤ z-1 := by omega
      calc
        (p-1)*2^(t+1) = ((p-1)*2)*2^t := by rw [pow_succ]; ring
        _ ≤ (z-1)*2^t := Nat.mul_le_mul_right _ hhalf
        _ ≤ 2^a := hsize
  apply Finset.Subset.antisymm (subset a)
  intro p hp
  by_contra hm
  have hh := cost a p hp hm
  have hlow : 2 ≤ p-1 := by have := (ht p hp).1.two_le; have := (ht p hp).2.1; omega
  have hj := Nat.mul_le_mul_right (2^a) hlow
  have hpos : 0 < (2:ℕ)^a := by positivity
  omega

lemma square_obstruction {u h d p : ℕ} {T : Finset ℕ}
    (ht : ∀ x ∈ T, x.Prime) (hp : p.Prime) (hp2 : p ≠ 2)
    (bal : u*(∏ z ∈ T, (1+z)) = 2^h*d*(∏ z ∈ T, z))
    (hsq : p^2 ∣ u*(∏ z ∈ T, (1+z))) : p ∣ d := by
  by_contra hpd
  have hc2 := (hp.coprime_iff_not_dvd.mpr (fun hh => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hh))).pow_right h
  have hc := (hc2.mul_right (hp.coprime_iff_not_dvd.mpr hpd)).pow_left 2
  rw [bal] at hsq
  have hdiv := hc.dvd_of_dvd_mul_left hsq
  have hpdiv := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hdiv
  obtain ⟨q,hq,hpq⟩ := (hp.prime.dvd_finsetProd_iff _).mp hpdiv
  have heq := (Nat.prime_dvd_prime_iff_eq hp (ht q hq)).mp hpq
  subst q
  rw [← Finset.mul_prod_erase T (fun x : ℕ => x) hq,pow_two] at hdiv
  have herase := Nat.dvd_of_mul_dvd_mul_left hp.pos hdiv
  obtain ⟨q,hq,hpq⟩ := (hp.prime.dvd_finsetProd_iff _).mp herase
  exact (Finset.ne_of_mem_erase hq) ((Nat.prime_dvd_prime_iff_eq hp (ht q (Finset.mem_of_mem_erase hq))).mp hpq).symm

lemma forced_pair {u h d s p : ℕ} {T : Finset ℕ}
    (ht : ∀ x ∈ T, x.Prime ∧ x ≠ 2)
    (bal : u*(∏ z ∈ T, (1+z)) = 2^h*d*(∏ z ∈ T, z))
    (hs : s.Prime) (hs2 : s ≠ 2) (hsu : s ∣ u)
    (hp : p.Prime) (hp2 : p ≠ 2) (hpair : p^2 ∣ 1+s) : s ∣ d ∨ p ∣ d := by
  by_cases hsd : s ∣ d
  · exact Or.inl hsd
  have hm := (flow ht bal hs hs2 hsd).mpr (Or.inl hsu)
  exact Or.inr (square_obstruction (fun x hx => (ht x hx).1) hp hp2 bal
    (dvd_mul_of_dvd_right (hpair.trans (Finset.dvd_prod_of_mem (fun z : ℕ => 1+z) hm)) u))

set_option maxRecDepth 10000 in
theorem twelve_mod_twentyfour {a h d : ℕ} {T : Finset ℕ}
    (ht : ∀ x ∈ T, x.Prime ∧ x ≠ 2) (hd : d ≠ 0) (hone : d.primeFactors.card = 1)
    (bal : (2^a+1)*(∏ z ∈ T, (1+z)) = 2^h*d*(∏ z ∈ T, z)) : a % 24 ≠ 12 := by
  intro hm
  have he : a = 12*(2*(a/24)+1) := by omega
  have ho : Odd (2*(a/24)+1) := ⟨a/24,rfl⟩
  have hseed : 2^12+1 ∣ 2^a+1 := by
    rw [he,pow_mul]
    simpa only [one_pow] using ho.nat_add_dvd_pow_add_pow (2^12) 1
  have hA := forced_pair ht bal (by norm_num : Nat.Prime 17) (by decide)
    ((by decide : 17 ∣ 2^12+1).trans hseed) (by norm_num : Nat.Prime 3) (by decide) (by decide)
  have hB := forced_pair ht bal (by norm_num : Nat.Prime 241) (by decide)
    ((by decide : 241 ∣ 2^12+1).trans hseed) (by norm_num : Nat.Prime 11) (by decide) (by decide)
  obtain ⟨r,hr⟩ := Finset.card_eq_one.mp hone
  have oneprime (p : ℕ) (hp : p.Prime) (h : p ∣ d) : p = r := by
    have hh := Nat.mem_primeFactors.mpr ⟨hp,h,hd⟩
    simpa [hr] using hh
  have hAr : 17 = r ∨ 3 = r := hA.imp (oneprime 17 (by decide)) (oneprime 3 (by decide))
  have hBr : 241 = r ∨ 11 = r := hB.imp (oneprime 241 (by decide)) (oneprime 11 (by decide))
  omega


theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1.H1 := by
  intro hc hs d k hd hgt hlt h2d hcard hres
  apply ((hc d k hd hgt hlt h2d hcard hres).union (hs d k hd hgt hlt h2d hcard hres)).subset
  rintro a ⟨ha,T,ht,bal⟩
  let u : ℕ := 2^a+1
  let P := fun x : ℕ => x.primeFactors.filter (fun q => q ≠ 2 ∧ ¬q ∣ d)
  let step := fun F : Finset ℕ => F ∪ F.biUnion (fun z => P (1+z))
  let F := step^[a] (P u)
  have hcanon : F = T := canonical ht bal
  have hbal : u*(∏ z ∈ F, (1+z)) = 2^(a+1-k)*d*(∏ z ∈ F, z) := by rwa [hcanon]
  have hresidue := twelve_mod_twentyfour (fun p hp => ⟨(ht p hp).1,(ht p hp).2.1⟩)
    (by omega : d ≠ 0) hcard bal
  have ha0 : a ≠ 0 := by have := (le_max_left 5 k).trans ha; omega
  have hodd : Odd u := by
    exact (Even.pow_of_ne_zero (even_two : Even (2:ℕ)) ha0).add_one
  have hscope (p : ℕ) (hp : p.Prime) (h : p^2 ∣ u) : p ∣ d := by
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact hodd.not_two_dvd_nat ((dvd_pow_self 2 (by decide : 2 ≠ 0)).trans h)
    exact square_obstruction (fun z hz => (ht z hz).1) hp hp2 bal (dvd_mul_of_dvd_left h _)
  by_cases hcop : u.Coprime d
  · left
    refine ⟨ha,hresidue,hcop,Nat.squarefree_iff_prime_squarefree.mpr ?_,hbal⟩
    intro p hp hmul
    have hsq : p^2 ∣ u := by simpa only [pow_two] using hmul
    have hgu := Nat.dvd_gcd ((dvd_pow_self p (by decide : 2 ≠ 0)).trans hsq) (hscope p hp hsq)
    rw [hcop.gcd_eq_one] at hgu
    exact hp.not_dvd_one hgu
  · right
    exact ⟨ha,hresidue,hcop,hscope,hbal⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R2
