import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3
import Mathlib

/-! Linear versus nonlinear collision sources. LTE excludes the seed prime from the binary exponent; nonlinear source orders impose a common divisor. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3_H2_R3

private theorem prod_eq_two_mul {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1+p^n.factorization p) = 2*n := by
  obtain ⟨hpos,h⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hpos.ne'] at h
  exact h
theorem no_self_exponent {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : p ∣ 2^a+1) (hs : (2^a+1 : ℕ).factorization p = 1) : ¬ p ∣ a := by
  let : Fact p.Prime := ⟨hp⟩
  rintro ⟨u,hu⟩
  rw [hu,Nat.mul_comm p u,pow_mul] at hd hs
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hz
  rw [ZMod.pow_card] at hz
  have hy : p ∣ 2^u+1 := (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; exact hz)
  have hy0 : ¬ p ∣ 2^u := fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h))
  have ho := hp.odd_of_ne_two hp2
  have ht := padicValNat.pow_add_pow ho hy hy0 ho
  rw [one_pow,padicValNat.self hp.one_lt] at ht
  have hpos := (dvd_iff_padicValNat_ne_zero (p := p) (Nat.succ_ne_zero (2^u))).mp hy
  have hh : 2 ≤ padicValNat p ((2^u)^p+1) := by
    rw [ht]
    exact Nat.succ_le_succ (Nat.one_le_iff_ne_zero.mpr hpos)
  rw [← Nat.factorization_def _ hp] at hh
  omega

theorem nonlin_gcd {p r e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (he : e ≠ 0)
    (hd : p ∣ 1+r^e) (hnl : ¬ p ∣ 1+r) : 1 < Nat.gcd e (p-1) := by
  let : Fact p.Prime := ⟨hp⟩
  let x : ZMod p := r
  have hz : (1 : ZMod p)+x^e=0 := by
    simpa [x] using (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have hx : x^e = -1 := by linear_combination hz
  have hx0 : x ≠ 0 := by
    intro h
    rw [h,zero_pow he] at hx
    exact neg_ne_zero.mpr one_ne_zero hx.symm
  have hne : (-1 : ZMod p) ≠ 1 := by
    intro h
    have hcast : ((2:ℕ):ZMod p)=0 := by push_cast; linear_combination -h
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff _ _).mp hcast))
  have hx2 : (x^2)^e = 1 := by rw [← pow_mul,Nat.mul_comm,pow_mul,hx]; norm_num
  have hdiv := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hx2)
    (ZMod.orderOf_dvd_card_sub_one (pow_ne_zero 2 hx0))
  by_contra! h
  have hg : 0 < Nat.gcd e (p-1) := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero he)
  rw [show Nat.gcd e (p-1) = 1 by omega,Nat.dvd_one] at hdiv
  rcases sq_eq_one_iff.mp (orderOf_eq_one_iff.mp hdiv) with h1|h1
  · rw [h1,one_pow] at hx
    exact hne hx.symm
  · apply hnl
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    change 1+x=0
    rw [h1]; ring

theorem linear_lt {p r : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hr : r.Prime) (hr2 : r ≠ 2) (hd : p ∣ 1+r) : p < r := by
  have h2 : 2 ∣ 1+r := by
    have ho := hr.odd_of_ne_two hr2
    simpa [Nat.add_comm] using even_iff_two_dvd.mp ho.add_one
  have h := (Nat.coprime_primes hp Nat.prime_two).mpr hp2
  have hd2 := h.mul_dvd_of_dvd_of_dvd hd h2
  have hle := Nat.le_of_dvd (by omega : 0 < 1+r) hd2
  have := hp.two_le
  omega

theorem active_seed {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (ha : 0 < n.factorization 2)
    (hp : p ∈ (2^n.factorization 2+1).primeFactors)
    (hs : (2^n.factorization 2+1 : ℕ).factorization p = 1)
    (hQ : p ∣ ∏ q ∈ n.primeFactors.erase 2, (1+q^n.factorization q)) :
    p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ n.factorization 2 ∧ p^2 ∣ n ∧
    ∃ r ∈ n.primeFactors.erase 2, r ≠ p ∧ p ∣ 1+r^n.factorization r := by
  have pp := Nat.prime_of_mem_primeFactors hp
  have hd := Nat.dvd_of_mem_primeFactors hp
  have hp2 : p ≠ 2 := by
    rintro rfl
    have h2 := dvd_pow_self 2 ha.ne'
    omega
  have hpa := no_self_exponent pp hp2 hd hs
  have hbal : (2^n.factorization 2+1)*(∏ q ∈ n.primeFactors.erase 2, (1+q^n.factorization q)) = 2*n := by
    have hmem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
      ⟨Nat.prime_two,Nat.dvd_of_factorization_pos ha.ne',hn.2.ne'⟩
    rw [Nat.add_comm,Finset.mul_prod_erase _ (fun q => 1+q^n.factorization q) hmem,prod_eq_two_mul hn]
  have hdiv : p^2 ∣ 2*n := by
    rw [← hbal,pow_two]
    exact Nat.mul_dvd_mul hd hQ
  have hpn := ((Nat.coprime_primes pp Nat.prime_two).mpr hp2).pow_left 2 |>.dvd_of_dvd_mul_left hdiv
  obtain ⟨r,hr,hrd⟩ := (Nat.Prime.prime pp).dvd_finsetProd_iff _ |>.mp hQ
  refine ⟨pp,hp2,hpa,hpn,r,hr,?_,hrd⟩
  intro heq; subst r
  have hpow : p ∣ p^n.factorization p := dvd_pow_self p (by have h := (pp.pow_dvd_iff_le_factorization hn.2.ne').mp hpn; omega)
  have h1 := Nat.dvd_sub hrd hpow
  rw [Nat.add_sub_cancel] at h1
  exact pp.not_dvd_one h1

def H1 : Prop := by
  classical
  exact
    ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
      let a := n.factorization 2
      let z := 2^a+1
      let Q := ∏ q ∈ n.primeFactors.erase 2, (1+q^n.factorization q)
      let U := z.primeFactors.filter (fun p => z.factorization p = 1 ∧ p ∣ Q)
      let L := fun p : ℕ => ∃ r ∈ n.primeFactors.erase 2, p ∣ 1+r^n.factorization r ∧ p ∣ 1+r
      4 ≤ S.card → 0 < a →
      (∀ p ∈ U, ¬ p ∣ a ∧ p^2 ∣ n) →
      (∀ p ∈ U.filter L, ∃ r ∈ n.primeFactors.erase 2,
        p < r ∧ p ∣ 1+r^n.factorization r ∧ p ∣ 1+r) →
      (∏ p ∈ U.filter L, p) ≤ B

def H2 : Prop := by
  classical
  exact
    ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
      let a := n.factorization 2
      let z := 2^a+1
      let Q := ∏ q ∈ n.primeFactors.erase 2, (1+q^n.factorization q)
      let U := z.primeFactors.filter (fun p => z.factorization p = 1 ∧ p ∣ Q)
      let L := fun p : ℕ => ∃ r ∈ n.primeFactors.erase 2, p ∣ 1+r^n.factorization r ∧ p ∣ 1+r
      4 ≤ S.card → 0 < a →
      (∀ p ∈ U, ¬ p ∣ a ∧ p^2 ∣ n) →
      (∀ p ∈ U.filter (fun p => ¬ L p), ∃ r ∈ n.primeFactors.erase 2,
        r ≠ p ∧ 2 ≤ n.factorization r ∧ p ∣ 1+r^n.factorization r ∧
        ¬ p ∣ 1+r ∧ 1 < Nat.gcd (n.factorization r) (p-1)) →
      (∏ p ∈ U.filter (fun p => ¬ L p), p) ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3.H2 := by
  classical
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max 2 (A*B),?_⟩
  intro n hn
  dsimp only
  intro hS
  let a := n.factorization 2
  let z := 2^a+1
  let Q := ∏ q ∈ n.primeFactors.erase 2, (1+q^n.factorization q)
  let U := z.primeFactors.filter (fun p => z.factorization p = 1 ∧ p ∣ Q)
  let L := fun p : ℕ => ∃ r ∈ n.primeFactors.erase 2, p ∣ 1+r^n.factorization r ∧ p ∣ 1+r
  change (∏ p ∈ U,p) ≤ _
  by_cases ha : a = 0
  · have hz : z = 2 := by simp [z,ha]
    have hsub : U ⊆ ({2} : Finset ℕ) := by
      dsimp [U]
      rw [hz,Nat.prime_two.primeFactors]
      exact Finset.filter_subset _ _
    have hle := Finset.prod_le_prod_of_subset_of_one_le' (f := id) hsub (by simp)
    exact (show (∏ p ∈ U,p) ≤ 2 by simpa using hle).trans (le_max_left _ _)
  have ha0 : 0 < a := Nat.pos_of_ne_zero ha
  have hactive : ∀ p ∈ U, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ a ∧ p^2 ∣ n ∧
      ∃ r ∈ n.primeFactors.erase 2, r ≠ p ∧ p ∣ 1+r^n.factorization r := by
    intro p hp
    obtain ⟨hm,hs,hQ⟩ := Finset.mem_filter.mp hp
    exact active_seed hn ha0 hm hs hQ
  have hcore : ∀ p ∈ U, ¬ p ∣ a ∧ p^2 ∣ n :=
    fun p hp => ⟨(hactive p hp).2.2.1,(hactive p hp).2.2.2.1⟩
  have hlin : ∀ p ∈ U.filter L, ∃ r ∈ n.primeFactors.erase 2,
      p < r ∧ p ∣ 1+r^n.factorization r ∧ p ∣ 1+r := by
    intro p hp
    obtain ⟨hm,r,hr,hd,hl⟩ := Finset.mem_filter.mp hp
    obtain ⟨rp,r2⟩ := Finset.mem_erase.mp hr
    obtain ⟨pp,p2,_⟩ := hactive p hm
    exact ⟨r,hr,linear_lt pp p2 (Nat.prime_of_mem_primeFactors r2) rp hl,hd,hl⟩
  have hnon : ∀ p ∈ U.filter (fun p => ¬ L p), ∃ r ∈ n.primeFactors.erase 2,
      r ≠ p ∧ 2 ≤ n.factorization r ∧ p ∣ 1+r^n.factorization r ∧
      ¬ p ∣ 1+r ∧ 1 < Nat.gcd (n.factorization r) (p-1) := by
    intro p hp
    obtain ⟨hm,hnl⟩ := Finset.mem_filter.mp hp
    obtain ⟨pp,p2,_,_,r,hr,hrp,hd⟩ := hactive p hm
    have hnot : ¬ p ∣ 1+r := fun h => hnl ⟨r,hr,hd,h⟩
    have hrm := (Finset.mem_erase.mp hr).2
    have hpos := (Nat.prime_of_mem_primeFactors hrm).factorization_pos_of_dvd hn.2.ne'
      (Nat.dvd_of_mem_primeFactors hrm)
    have he : 2 ≤ n.factorization r := by
      by_contra! h
      have he1 : n.factorization r = 1 := by omega
      apply hnot
      simpa [he1] using hd
    exact ⟨r,hr,hrp,he,hd,hnot,nonlin_gcd pp p2 (by omega) hd hnot⟩
  have hA' : (∏ p ∈ U.filter L,p) ≤ A := hA n hn hS ha0 hcore hlin
  have hB' : (∏ p ∈ U.filter (fun p => ¬ L p),p) ≤ B := hB n hn hS ha0 hcore hnon
  have hsplit := Finset.prod_filter_mul_prod_filter_not U L (fun p : ℕ => p)
  rw [← hsplit]
  exact (Nat.mul_le_mul hA' hB').trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3_H2_R3
