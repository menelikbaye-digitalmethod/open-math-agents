import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H2_R3

/-! # Medium Fermat divisors in the seven-unit successor product

The higher Fermat indices have only two candidates below 2^70, both
incompatible with squarefreeness. For the other indices, cancel the
powers of two in the divisibility quotient. Any failure of the ratio
bound produces an odd integer in a short explicit interval. -/
-- Credit: @Aranduil
open Finset
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H2_R3_H3_R1

private lemma forced_prime {P : Finset ℕ} {a p u : ℕ} (hP : ∀ z ∈ P, z.Prime)
    (ledger : (∏ z ∈ P, (z+1)) ∣ 2^a * 3^7 * ∏ z ∈ P.erase 547, z)
    (hu : u ∈ P) (hp : p.Prime) (hl : 3 < p) (hdiv : p ∣ u+1) : p ∈ P := by
  have hd := hdiv.trans ((Finset.dvd_prod_of_mem (fun z : ℕ => z+1) hu).trans ledger)
  rcases hp.dvd_mul.mp hd with h | h
  · rcases hp.dvd_mul.mp h with h | h
    · have hsmall := Nat.le_of_dvd (by decide : 0 < 2) (hp.dvd_of_dvd_pow h)
      omega
    · have hsmall := Nat.le_of_dvd (by decide : 0 < 3) (hp.dvd_of_dvd_pow h)
      omega
  · obtain ⟨z,hz,hpd⟩ := (hp.prime.dvd_finsetProd_iff _).mp h
    have hzP := Finset.mem_of_mem_erase hz
    exact (Nat.prime_dvd_prime_iff_eq hp (hP z hzP)).mp hpd ▸ hzP

private lemma no_square {P : Finset ℕ} {a p : ℕ} (hP : ∀ z ∈ P, z.Prime)
    (ledger : (∏ z ∈ P, (z+1)) ∣ 2^a * 3^7 * ∏ z ∈ P.erase 547, z)
    (hp : p.Prime) (c2 : Nat.Coprime (p*p) 2) (c3 : Nat.Coprime (p*p) 3)
    {S : Finset ℕ} (hs : S ⊆ P) (hd : p*p ∣ ∏ z ∈ S, (z+1)) : False := by
  have h := hd.trans ((Finset.prod_dvd_prod_of_subset _ _ (fun z => z+1) hs).trans ledger)
  have hc := (c2.pow_right a).mul_right (c3.pow_right 7)
  have hsq : Squarefree (∏ z ∈ P.erase 547, z) := by
    apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro u hu v hv hne
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hP u (Finset.mem_of_mem_erase hu))
        (hP v (Finset.mem_of_mem_erase hv))).mpr hne)
    · exact fun z hz => (hP z (Finset.mem_of_mem_erase hz)).squarefree
  exact Nat.squarefree_iff_prime_squarefree.mp hsq p hp (hc.dvd_of_dvd_mul_left h)

private lemma exclusions {P : Finset ℕ} {a q : ℕ} (hP : ∀ z ∈ P, z.Prime)
    (ledger : (∏ z ∈ P, (z+1)) ∣ 2^a * 3^7 * ∏ z ∈ P.erase 547, z)
    (hq : q ∈ P) (cases : q=4179340454199820289 ∨ q=219055085875300925441) : False := by
  rcases cases with rfl | rfl
  · have h : 11299 ∈ P := forced_prime hP ledger hq (by norm_num1) (by decide) (by decide)
    exact no_square hP ledger (p := 5) (S := {11299}) (by decide) (by decide) (by decide)
      (Finset.singleton_subset_iff.mpr h) (by decide)
  · have h : 1667 ∈ P := forced_prime hP ledger hq (by norm_num1) (by decide) (by decide)
    have hh : ({1667,219055085875300925441} : Finset ℕ) ⊆ P := by
      simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using And.intro h hq
    exact no_square hP ledger (p := 139) (by decide) (by decide) (by decide) hh (by decide)

/-- Cancel the powers of two in the quotient of the divisibility condition. -/
private lemma normalize {X Y a w : ℕ} (hy : Odd Y) (h : 2^a*Y=X*w) :
    ∃ e d : ℕ, Odd d ∧ 2^e*Y=X*d := by
  induction a generalizing w with
  | zero =>
    have he : Y=X*w := by simpa using h
    exact ⟨0,w,(Nat.odd_mul.mp (he ▸ hy)).2,h⟩
  | succ a ih =>
    rcases Nat.even_or_odd w with ⟨u,hu⟩ | ho
    · apply ih (w := u)
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0<2)
      calc
        2*(2^a*Y) = 2^(a+1)*Y := by ring
        _ = X*w := h
        _ = 2*(X*u) := by rw [hu]; ring
    · exact ⟨a+1,w,ho,h⟩

/-- After normalization, an integral gap of one suffices below exponent 255. -/
private lemma odd_gap {L Y e d : ℕ} (hL : 0<L) (h : 2^e*Y=L*d) (old : 2*L<Y)
    (bad : ¬ (2^256+1)*(2*L)<2^256*Y) :
    255≤e ∧ 2^(e+1)<d ∧ 2^256*(d-2^(e+1))≤2^(e+1) := by
  have up : L*2^(e+1) < L*d := calc
    _ = 2^e*(2*L) := by ring
    _ < 2^e*Y := Nat.mul_lt_mul_of_pos_left old (by positivity)
    _ = _ := h
  have large := Nat.lt_of_mul_lt_mul_left up
  have down : L*(2^256*d) ≤ L*((2^256+1)*2^(e+1)) := calc
    _ = 2^256*(L*d) := by ring
    _ = 2^e*(2^256*Y) := by rw [← h]; ring
    _ ≤ 2^e*((2^256+1)*(2*L)) := Nat.mul_le_mul_left _ (Nat.le_of_not_gt bad)
    _ = _ := by ring
  have near := Nat.le_of_mul_le_mul_left down hL
  have gap : 2^256*(d-2^(e+1))≤2^(e+1) := by omega
  refine ⟨?_,large,gap⟩
  by_contra! hsmall
  have hp := Nat.pow_lt_pow_right (by decide : 1<(2:ℕ)) (show e+1<256 by omega)
  omega

/-- The two exact divisor/index pairs, including the converse for each integer. -/
def H1 : Prop := ∀ q t : ℕ, q%3=2 → q<2^70 → 48≤t → t≤68 →
    (q ∣ 2^(2^t)+1 ↔ (t=55 ∧ q=4179340454199820289) ∨ (t=58 ∧ q=219055085875300925441))

/-- No remaining seed admits an odd quotient in this short interval above a power of two. -/
def H2 : Prop := ∀ (P : Finset ℕ) (e d q t : ℕ),
    (∀ p ∈ P, p.Prime ∧ 3 < p) → ({5,7,23,137,547} : Finset ℕ) ⊆ P →
    2^e * (3^7 * ∏ p ∈ P.erase 547, p) = (∏ p ∈ P, (p+1))*d →
    q ∈ P → 2^38 < q → q < 2^70 → q%3=2 → q%2097152=1 →
    20 ≤ t → t < 48 → q ∣ 2^(2^t)+1 →
    Odd d → 255 ≤ e → 2^(e+1) < d → 2^256*(d-2^(e+1)) ≤ 2^(e+1) → False

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H2_R3.H3 := by
  intro hi lo P a q t pr core ledger qP qlow qcap qph qph' tmin tmax hd old
  by_cases high : 48≤t
  · exact (exclusions (fun z hz => (pr z hz).1) ledger qP (((hi q t qph qcap high tmax).mp hd).imp And.right And.right)).elim
  let L := ∏ z ∈ P, (z+1)
  let U := ∏ z ∈ P.erase 547, z
  have h547 := core (show 547 ∈ ({5,7,23,137,547} : Finset ℕ) by decide)
  have split : (∏ z ∈ P, z) = 547*U := (Finset.mul_prod_erase P (fun z : ℕ => z) h547).symm
  have positive : 0<L := Finset.prod_pos fun z _ => Nat.succ_pos z
  have oddU : Odd U := Finset.prod_induction (s := P.erase 547) (fun x : ℕ => x) (fun x : ℕ => Odd x) (fun _ _ => Odd.mul) (by decide)
    (fun z hz => (pr z (Finset.mem_of_mem_erase hz)).1.odd_of_ne_two (by have := (pr z (Finset.mem_of_mem_erase hz)).2; omega))
  obtain ⟨w,hw⟩ := ledger
  have balance : 2^a*(3^7*U)=L*w := by simpa only [←Nat.mul_assoc] using hw
  obtain ⟨e,d,od,bal⟩ := normalize ((by decide : Odd (3^7:ℕ)).mul oddU) balance
  rw [split] at old ⊢
  change 2188*L < 4374*(547*U) at old
  change (2^256+1)*2188*L < 2^256*4374*(547*U)
  by_contra bad
  have o : 2*L<3^7*U := by omega
  have neg : ¬ (2^256+1)*(2*L)<2^256*(3^7*U) := by omega
  obtain ⟨he,hlarge,hgap⟩ := odd_gap positive bal o neg
  exact lo P e d q t pr core bal qP qlow qcap qph qph' tmin (by omega) hd od he hlarge hgap

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H2_R3_H3_R1
