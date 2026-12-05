import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R2_H1_R1
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Algebra.BigOperators.Associated

/-! Every ordinary square source with an exact donor forces a distinct companion in the support. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R2_H1_R1_H2_R1

open Classical in
/-- Sources of exponent at least three. -/
def H1 : Prop := ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 9 ∣ n →
    (∃ z : ℕ, z.Prime ∧ z ≠ 2 ∧ z ≠ 3 ∧ z ^ 2 ∣ n) →
    (n.primeFactors.filter (fun r => r ≠ 2 ∧ r % 3 = 2 ∧ Odd (n.factorization r) ∧
      (∀ q ∈ n.primeFactors, Odd (n.factorization q) → ¬ r ∣ 1 + q) ∧
      ∃ p ∈ n.primeFactors, 3 ≤ n.factorization p ∧
        ∃ d k : ℕ, 2 ≤ d ∧ ¬ 3 ∣ d ∧ Odd k ∧
        ordCompl[3] (n.factorization p) = d * k ∧ 2 * d ∣ r - 1 ∧
        orderOf (p : ZMod r) = 2 * d)).card ≤ B

open Classical in
/-- A repeated square divisor in the source shift and in the perfect number. -/
def H2 : Prop := ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 9 ∣ n →
    (∃ z : ℕ, z.Prime ∧ z ≠ 2 ∧ z ≠ 3 ∧ z ^ 2 ∣ n) →
    (n.primeFactors.filter (fun r => r ≠ 2 ∧ r % 3 = 2 ∧ Odd (n.factorization r) ∧
      (∀ q ∈ n.primeFactors, Odd (n.factorization q) → ¬ r ∣ 1 + q) ∧
      r % 12 = 5 ∧ r^2 ∣ n ∧ ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ 3 ∧ n.factorization p = 2 ∧ r^2 ∣ 1+p^2)).card ≤ B

open Classical in
/-- Two distinct primes 5 modulo 12 in the same square shift, both in the perfect number. -/
def H3 : Prop := ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 9 ∣ n →
    (∃ z : ℕ, z.Prime ∧ z ≠ 2 ∧ z ≠ 3 ∧ z ^ 2 ∣ n) →
    (n.primeFactors.filter (fun r => r ≠ 2 ∧ r % 3 = 2 ∧ Odd (n.factorization r) ∧
      (∀ q ∈ n.primeFactors, Odd (n.factorization q) → ¬ r ∣ 1 + q) ∧
      r % 12 = 5 ∧ ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ 3 ∧ n.factorization p = 2 ∧ r ∣ 1+p^2 ∧ ¬ r^2 ∣ 1+p^2 ∧
        ∃ s ∈ n.primeFactors, s ≠ r ∧ s % 12 = 5 ∧ s ∣ 1+p^2)).card ≤ B



/-- An odd collection of exact order-four factors in the 5 mod 12 class forces another. -/
theorem extra_prime {p : ℕ} (ho : Odd p) (h3 : ¬ 3 ∣ p) (T : Finset ℕ)
    (ht : Odd T.card)
    (hf : ∀ r ∈ T, r.Prime ∧ r % 12 = 5 ∧ r ∣ 1+p^2 ∧ ¬ r^2 ∣ 1+p^2) :
    ∃ s, s.Prime ∧ s % 12 = 5 ∧ s ∉ T ∧ s ∣ 1+p^2 := by
  let K := (1+p^2)/2
  have hm : (1+p^2)%12 = 2 := by
    rw [Nat.add_mod, Nat.pow_mod]
    have hb : p%12 < 12 := Nat.mod_lt _ (by decide)
    have hor : p % 2 = 1 := Nat.odd_iff.mp ho
    have hthr : p % 3 ≠ 0 := fun h => h3 (Nat.dvd_of_mod_eq_zero h)
    generalize hx : p % 12 = x at *
    interval_cases x <;> norm_num <;> omega
  have hK : 1+p^2 = 2*K := by dsimp [K]; omega
  have hK3 : K%3 = 1 := by omega
  have hK2 : ¬ 2 ∣ K := by omega
  let D := ∏ r ∈ T, r
  have hD : D ∣ K := by
    apply Finset.prod_primes_dvd K (fun r hr => Nat.prime_iff.mp (hf r hr).1)
    intro r hr
    obtain ⟨pr,hm,hd,_⟩ := hf r hr
    rw [hK] at hd
    exact (pr.dvd_mul.mp hd).resolve_left (by intro h; have := Nat.le_of_dvd (by decide : 0 < 2) h; omega)
  obtain ⟨C,hC⟩ := hD
  have hprod : D ≡ 2^T.card [MOD 3] := by
    have hh : ∀ r ∈ T, r ≡ 2 [MOD 3] := by
      intro r hr; have := (hf r hr).2.1; change r % 3 = 2; omega
    simpa [D] using Nat.ModEq.prod hh
  have hpow : 2^T.card ≡ 2 [MOD 3] := by
    obtain ⟨t,ht⟩ := ht
    rw [show T.card = 2*t+1 by omega, pow_succ, pow_mul]
    exact ((show 2^2 ≡ 1 [MOD 3] by decide).pow t).mul_right 2 |>.trans (by simpa using (Nat.ModEq.refl 2 : 2 ≡ 2 [MOD 3]))
  have hD3 : D%3 = 2 := hprod.trans hpow
  have hC3 : C%3 = 2 := by
    rw [hC,Nat.mul_mod,hD3] at hK3
    have : C%3 < 3 := Nat.mod_lt _ (by decide)
    omega
  obtain ⟨s,ps,hs,hsm⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3 C hC3
  have hsK : s ∣ K := hC ▸ dvd_mul_of_dvd_right hs D
  have hs2 : s ≠ 2 := fun he => hK2 (he ▸ hsK)
  have hsN : s ∣ 1+p^2 := hK ▸ dvd_mul_of_dvd_right hsK 2
  have hs4 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.mod_four_of_dvd_one_add_pow_even
    ps hs2 (by decide : Even 2) hsN
  refine ⟨s,ps,by omega,?_,hsN⟩
  intro hin
  apply (hf s hin).2.2.2
  have hA : s ∣ D := Finset.dvd_prod_of_mem id hin
  have hB : s^2 ∣ K := by rw [hC,pow_two]; exact Nat.mul_dvd_mul hA hs
  exact hK ▸ dvd_mul_of_dvd_right hB 2

theorem extra_prime_in_support {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) (he : n.factorization p = 2)
    (ho : Odd p) (h3 : ¬ 3 ∣ p) (T : Finset ℕ) (ht : Odd T.card)
    (hf : ∀ r ∈ T, r.Prime ∧ r % 12 = 5 ∧ r ∣ 1+p^2 ∧ ¬ r^2 ∣ 1+p^2) :
    ∃ s ∈ n.primeFactors, s.Prime ∧ s % 12 = 5 ∧ s ∉ T ∧ s ∣ 1+p^2 := by
  obtain ⟨s,ps,h12,hout,hd⟩ := extra_prime ho h3 T ht hf
  have hs : s ∣ 2*n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
    apply Dvd.dvd.trans _ (Finset.dvd_prod_of_mem (fun q => 1+q^n.factorization q) hp)
    simpa [he] using hd
  have hnz := (Nat.mem_primeFactors.mp hp).2.2
  have hsn := (ps.dvd_mul.mp hs).resolve_left (by intro h; have := Nat.le_of_dvd (by decide : 0 < 2) h; omega)
  exact ⟨s,Nat.mem_primeFactors.mpr ⟨ps,hsn,hnz⟩,ps,h12,hout,hd⟩


lemma square_shift {p r d k : ℕ} (pr : r.Prime) (hr : r ≠ 2)
    (hd : 2 ≤ d) (hk : Odd k) (hc : ordCompl[3] 2 = d*k)
    (hor : orderOf (p : ZMod r) = 2*d) : r ∣ 1+p^2 := by
  have hpos : 1 ≤ k := by obtain ⟨v,hv⟩ := hk; omega
  have he : ordCompl[3] 2 = 2 :=
    (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_three).mpr (Or.inr (by decide))
  have hd2 : d = 2 := by rw [he] at hc; nlinarith
  subst d
  let : Fact r.Prime := ⟨pr⟩
  have hpow : orderOf ((p : ZMod r)^2) = 2 := by
    rw [orderOf_pow' _ (by decide : 2 ≠ 0),hor]; decide
  have hz := (CharP.orderOf_eq_two_iff r hr).mp hpow
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  linear_combination hz

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R2_H1_R1.H2 := by
  classical
  rintro ⟨A,hA⟩ ⟨B,hB⟩ ⟨C,hC⟩
  refine ⟨A+B+C+1,?_⟩
  intro n hn h9 hz
  let U := (n.primeFactors.filter (fun r => r ≠ 2 ∧ r % 3 = 2 ∧ Odd (n.factorization r) ∧
      (∀ q ∈ n.primeFactors, Odd (n.factorization q) → ¬ r ∣ 1 + q) ∧
      ∃ p ∈ n.primeFactors, 3 ≤ n.factorization p ∧
        ∃ d k : ℕ, 2 ≤ d ∧ ¬ 3 ∣ d ∧ Odd k ∧
        ordCompl[3] (n.factorization p) = d * k ∧ 2 * d ∣ r - 1 ∧
        orderOf (p : ZMod r) = 2 * d))
  let V := (n.primeFactors.filter (fun r => r ≠ 2 ∧ r % 3 = 2 ∧ Odd (n.factorization r) ∧
      (∀ q ∈ n.primeFactors, Odd (n.factorization q) → ¬ r ∣ 1 + q) ∧
      r % 12 = 5 ∧ r^2 ∣ n ∧ ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ 3 ∧ n.factorization p = 2 ∧ r^2 ∣ 1+p^2))
  let W := (n.primeFactors.filter (fun r => r ≠ 2 ∧ r % 3 = 2 ∧ Odd (n.factorization r) ∧
      (∀ q ∈ n.primeFactors, Odd (n.factorization q) → ¬ r ∣ 1 + q) ∧
      r % 12 = 5 ∧ ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ 3 ∧ n.factorization p = 2 ∧ r ∣ 1+p^2 ∧ ¬ r^2 ∣ 1+p^2 ∧
        ∃ s ∈ n.primeFactors, s ≠ r ∧ s % 12 = 5 ∧ s ∣ 1+p^2))
  have hu : U.card ≤ A := hA n hn h9 hz
  have hv : V.card ≤ B := hB n hn h9 hz
  have hw : W.card ≤ C := hC n hn h9 hz
  apply le_trans (Finset.card_le_card (t := ((U ∪ V) ∪ W) ∪ {5}) ?_)
  · have h1 := Finset.card_union_le U V
    have h2 := Finset.card_union_le (U ∪ V) W
    have h3 := Finset.card_union_le ((U ∪ V) ∪ W) {5}
    simp only [Finset.card_singleton] at h3
    omega
  · intro r h
    obtain ⟨hr,hr2,hr3,ho,hlin,p,hp,d,k,hd,h3,hk,hdk,hdiv,hord⟩ := Finset.mem_filter.mp h
    have pr := (Nat.mem_primeFactors.mp hr).1
    have pp := (Nat.mem_primeFactors.mp hp).1
    by_cases hhi : 3 ≤ n.factorization p
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨hr,hr2,hr3,ho,hlin,p,hp,hhi,d,k,hd,h3,hk,hdk,hdiv,hord⟩ : r ∈ U)))
    have hkpos : 1 ≤ k := by obtain ⟨v,hv'⟩ := hk; omega
    have hle := Nat.ordCompl_le (n.factorization p) 3
    have hfloor := Nat.mul_le_mul_left d hkpos
    have he : n.factorization p = 2 := by omega
    rw [he] at hdk
    have hs := square_shift pr hr2 hd hk hdk hord
    have hspecial (h : p = 2 ∨ p = 3) : r = 5 := by
      rcases h with h | h <;> subst p
      · norm_num at hs
        exact (Nat.prime_dvd_prime_iff_eq pr (by decide : Nat.Prime 5)).mp hs
      · have hh : r ∣ 2*5 := hs
        rcases pr.dvd_mul.mp hh with h2 | h5
        · exact (hr2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp h2)).elim
        · exact (Nat.prime_dvd_prime_iff_eq pr (by decide : Nat.Prime 5)).mp h5
    by_cases hsp : p = 2 ∨ p = 3
    · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr (hspecial hsp))
    have hp2 : p ≠ 2 := fun h => hsp (Or.inl h)
    have hp3 : p ≠ 3 := fun h => hsp (Or.inr h)
    have h4 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.mod_four_of_dvd_one_add_pow_even pr hr2 (by decide : Even 2) hs
    have h12 : r % 12 = 5 := by omega
    by_cases hsq : r^2 ∣ 1+p^2
    · have htwo : r^2 ∣ 2*n := by
        rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
        apply Dvd.dvd.trans _ (Finset.dvd_prod_of_mem (fun q => 1+q^n.factorization q) hp)
        simpa [he] using hsq
      have hcop : (r^2).Coprime 2 := (Nat.coprime_primes pr Nat.prime_two |>.mpr hr2).pow_left _
      have hsn := hcop.dvd_of_dvd_mul_left htwo
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hr,hr2,hr3,ho,hlin,h12,hsn,p,hp,hp2,hp3,he,hsq⟩ : r ∈ V)))
    · have hnd : ¬ 3 ∣ p := fun h => hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp h).symm
      obtain ⟨s,hsn,_,hs12,hout,hds⟩ := extra_prime_in_support hn hp he (pp.odd_of_ne_two hp2) hnd
        {r} (by simp) (by simpa using And.intro pr ⟨h12,hs,hsq⟩)
      have hne : s ≠ r := by simpa using hout
      exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hr,hr2,hr3,ho,hlin,h12,p,hp,hp2,hp3,he,hs,hsq,s,hsn,hne,hs12,hds⟩ : r ∈ W))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R2_H1_R1_H2_R1
