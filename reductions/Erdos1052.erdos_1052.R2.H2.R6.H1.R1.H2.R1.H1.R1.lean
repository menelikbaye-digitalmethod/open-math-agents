import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R6_H1_R1_H2_R1
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Tactic.Linarith

/-! Count distinct clean odd parts of shifted primes containing a Mersenne divisor. Shifts meeting an exceptional prime cost a unit of a fixed valuation budget. -/
namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H1_R1_H2_R1_H1_R1
open Finset
open scoped Classical

-- Same-supplier uniqueness from RobVanProd PR 98881; the prime residue lemma comes from the merged Erdos1052.erdos_1052.R2.H2.R3.H2.R1.H2.R1.H1.R1.H2.R1 reduction.
private theorem same_predecessor (S : Finset ℕ) (b u r x y : ℕ)
    (hSp : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ b)
    (hbal : u * (∏ p ∈ S, (1 + p)) = 2 * b * ∏ p ∈ S, p)
    (hr : r ∈ S) (hr3 : 3 ≤ r) (hx : x ∈ S) (hy : y ∈ S)
    (hrx : r ∣ 1 + x) (hry : r ∣ 1 + y) : x = y := by
  classical
  by_contra hxy
  have hp := (hSp r hr).1
  have hb : b ≠ 0 := fun hz => (hSp r hr).2 (hz ▸ dvd_zero r)
  have hpos : ∀ p ∈ S, p ≠ 0 := fun p h => (hSp p h).1.ne_zero
  have htwo : ¬ r ∣ 2 := fun hd => by have := Nat.le_of_dvd (by decide : 0 < 2) hd; omega
  have hnot : ¬ r ∣ 2*b := fun hd => (hp.dvd_mul.mp hd).elim htwo (hSp r hr).2
  have hprod : (∏ p ∈ S, p).factorization r = 1 := by
    rw [Nat.factorization_prod_apply hpos, Finset.sum_eq_single_of_mem r hr]
    · exact hp.factorization_self
    · intro q hq hqr
      exact Nat.factorization_eq_zero_of_not_dvd (fun hd =>
        hqr (((Nat.prime_dvd_prime_iff_eq hp (hSp q hq).1).mp hd).symm))
  have hright : (2*b*(∏ p ∈ S,p)).factorization r = 1 := by
    rw [Nat.factorization_mul (Nat.mul_ne_zero (by decide) hb) (Finset.prod_ne_zero_iff.mpr hpos)]
    simp [Nat.factorization_eq_zero_of_not_dvd hnot, hprod]
  have hd : (∏ p ∈ S, (1+p)) ∣ 2*b*(∏ p ∈ S,p) := hbal ▸ dvd_mul_left _ _
  have hn : ∀ p ∈ S, 1+p ≠ 0 := fun p _ => by omega
  have hm := (Nat.factorization_le_iff_dvd (Finset.prod_ne_zero_iff.mpr hn)
    (Nat.mul_ne_zero (Nat.mul_ne_zero (by decide) hb) (Finset.prod_ne_zero_iff.mpr hpos))).2 hd r
  rw [Nat.factorization_prod_apply hn, hright] at hm
  have hsub : ({x,y} : Finset ℕ) ⊆ S := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hx
    · simpa only [Finset.mem_singleton.mp hz] using hy
  have hsum := Finset.sum_le_sum_of_subset hsub (f := fun z : ℕ => (1+z).factorization r)
  rw [Finset.sum_pair hxy] at hsum
  have hxpos := hp.factorization_pos_of_dvd (hn x hx) hrx
  have hypos := hp.factorization_pos_of_dvd (hn y hy) hry
  omega


private theorem exists_prime_mod3 : ∀ N : ℕ, N % 3 = 2 → ∃ p, p.Prime ∧ p ∣ N ∧ p % 3 = 2 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro hN
    have hN1 : N ≠ 1 := by omega
    have hq := Nat.minFac_prime hN1
    have hqd := Nat.minFac_dvd N
    have h3 : N.minFac % 3 ≠ 0 := by
      intro h
      have : 3 ∣ N := (Nat.dvd_of_mod_eq_zero h).trans hqd
      omega
    by_cases h2 : N.minFac % 3 = 2
    · exact ⟨_, hq, hqd, h2⟩
    · have h1 : N.minFac % 3 = 1 := by omega
      obtain ⟨k, hk⟩ := hqd
      have hk2 : k % 3 = 2 := by
        have : (N.minFac * k) % 3 = 2 := by rw [← hk]; exact hN
        rw [Nat.mul_mod, h1] at this
        omega
      have hklt : k < N := by
        have := hq.two_le
        have hk0 : 0 < k := by omega
        calc k < N.minFac * k := by nlinarith
          _ = N := hk.symm
      obtain ⟨p, hp, hpd, hp2⟩ := ih k hklt hk2
      exact ⟨p, hp, hpd.trans (Dvd.intro_left _ hk.symm), hp2⟩


private theorem clean_parity {p : ℕ} (hmod : p%3=1)
    (hclean : ∀ r ∈ (ordCompl[2] (1+p)).primeFactors, r%3=1) :
    Odd ((1+p).factorization 2) := by
  let w := ordCompl[2] (1+p)
  have hw : w%3 = 1 := by
    have h0 : w%3 ≠ 0 := by
      intro hh
      have hd := (Nat.dvd_of_mod_eq_zero hh).trans (Nat.ordCompl_dvd (1+p) 2)
      omega
    have hn : w%3 ≠ 2 := by
      intro hh
      obtain ⟨r,hr,hd,hm⟩ := exists_prime_mod3 w hh
      have h := hclean r (Nat.mem_primeFactors.mpr ⟨hr,hd,(Nat.ordCompl_pos 2 (by omega : 1+p≠0)).ne'⟩)
      omega
    omega
  by_contra h
  have he : Even ((1+p).factorization 2) := Nat.not_odd_iff_even.mp h
  obtain ⟨k,hk⟩ := he
  have hp : 2^((1+p).factorization 2)*w = 1+p := Nat.ordProj_mul_ordCompl_eq_self (1+p) 2
  have hpow : (2:ℕ)^((1+p).factorization 2)%3=1 := by
    rw [hk,← two_mul, pow_mul, Nat.pow_mod]
    norm_num
  have hm : (1+p)%3=1 := by
    rw [←hp,Nat.mul_mod,hpow,hw]
  omega

def H1 : Prop := ∀ (c a u : ℕ) (S : Finset ℕ), c ≠ 0 →
    (∀ q ∈ S, q.Prime ∧ ¬ q ∣ 2^a*c) →
    u * (∏ q ∈ S, (1+q)) = 2*(2^a*c)*(∏ q ∈ S,q) →
    (S.filter (fun p => p%3=1 ∧ ∃ r ∈ (ordCompl[2] (1+p)).primeFactors,
      r ∉ S ∨ r%3 ≠ 1)).card ≤ (∑ r ∈ c.primeFactors, c.factorization r) + c.factorization 3 + 1

def H2 : Prop := ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    let U := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)
    3 ∣ U → 1 / 100 < (∑ d ∈ c.divisors.filter (fun d => 1 < d), 1 / (d : ℚ)) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ, 5 ≤ a → 4 ≤ S.card →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c) →
      ((2 ^ a + 1) * U) * (∏ p ∈ S, (1 + p)) = 2 * (2 ^ a * c) * ∏ p ∈ S, p →
      ((S.filter (fun p =>
        Odd ((1+p).factorization 2) ∧
        (∀ r ∈ (ordCompl[2] (1+p)).primeFactors, r ∈ S ∧ r%3=1) ∧
        ∃ r ∈ (ordCompl[2] (1+p)).primeFactors, r+1 = 2^(r+1).log2)).image
      (fun p => ordCompl[2] (1+p))).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H1_R1_H2_R1.H1 := by
  classical
  intro hbad hgood c hc hc2
  dsimp only
  intro h3 hu
  obtain ⟨K,hK⟩ := hgood c hc hc2 h3 hu
  refine ⟨((∑ r ∈ c.primeFactors, c.factorization r) + c.factorization 3 + 1) + K,?_⟩
  intro a S ha hs hS hb
  let w := fun p : ℕ => ordCompl[2] (1+p)
  let clean := fun p : ℕ => ∀ r ∈ (w p).primeFactors, r ∈ S ∧ r%3=1
  let P := S.filter (fun p => p%3=1 ∧ ∃ r ∈ S, r%3=1 ∧ r+1=2^(r+1).log2 ∧ r ∣ p+1)
  let B := S.filter (fun p => p%3=1 ∧ ∃ r ∈ (w p).primeFactors, r∉S ∨ r%3≠1)
  let G := P.filter clean
  let A := S.filter (fun p => Odd ((1+p).factorization 2) ∧ clean p ∧
    ∃ r ∈ (w p).primeFactors, r+1=2^(r+1).log2)
  have hbnd : B.card ≤ _ := hbad c a _ S hc.pos.ne' hS hb
  have hA : (A.image w).card ≤ K := by
    apply le_trans _ (hK a S ha hs hS hb)
    apply card_le_card
    intro y hy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
    refine mem_image.mpr ⟨p, ?_, rfl⟩
    dsimp only [A] at hp
    simp only [mem_filter] at hp ⊢
    exact hp
  have data {p : ℕ} (hp : p ∈ P) :
      ∃ r ∈ S, 3 ≤ r ∧ r ∈ (w p).primeFactors ∧ r+1=2^(r+1).log2 := by
    obtain ⟨_,_,r,rs,rm,he,hd⟩ := mem_filter.mp hp
    have prime := (hS r rs).1
    have hge := prime.two_le
    have h2 : ¬ 2 ∣ r := fun h => by
      have hh := (Nat.prime_dvd_prime_iff_eq Nat.prime_two prime).mp h
      omega
    have hdiv : r ∣ w p := Nat.dvd_ordCompl_of_dvd_not_dvd (by simpa [Nat.add_comm] using hd) h2
    exact ⟨r,rs,by omega,Nat.mem_primeFactors.mpr ⟨prime,hdiv,(Nat.ordCompl_pos 2 (by omega : 1+p≠0)).ne'⟩,he⟩
  have hG : G.card ≤ (A.image w).card := by
    apply card_le_card_of_injOn w
    · intro p hp
      obtain ⟨hP,hc'⟩ := mem_filter.mp hp
      obtain ⟨ps,pm,_⟩ := mem_filter.mp hP
      obtain ⟨r,_,_,hw,hM⟩ := data hP
      exact mem_image.mpr ⟨p,mem_filter.mpr ⟨ps,clean_parity pm (fun r hr => (hc' r hr).2),hc',r,hw,hM⟩,rfl⟩
    · intro p hp q hq he
      have pp := (mem_filter.mp hp).1
      have qp := (mem_filter.mp hq).1
      obtain ⟨r,rs,r3,hw,_⟩ := data pp
      have hd := Nat.dvd_of_mem_primeFactors hw
      have hd' : r ∣ w q := he ▸ hd
      exact same_predecessor S _ _ r p q hS hb rs r3 (mem_filter.mp pp).1 (mem_filter.mp qp).1
        (hd.trans (Nat.ordCompl_dvd (1+p) 2)) (hd'.trans (Nat.ordCompl_dvd (1+q) 2))
  have cover : P ⊆ B ∪ G := by
    intro p hp
    by_cases h : clean p
    · exact mem_union_right _ (mem_filter.mpr ⟨hp,h⟩)
    · change ¬∀ r ∈ (w p).primeFactors, r ∈ S ∧ r%3=1 at h
      push Not at h
      obtain ⟨r,hr,hn⟩ := h
      have hbad' : r∉S ∨ r%3≠1 := by
        by_cases hrs : r ∈ S
        · exact Or.inr (hn hrs)
        · exact Or.inl hrs
      exact mem_union_left _ (mem_filter.mpr ⟨(mem_filter.mp hp).1,(mem_filter.mp hp).2.1,r,hr,hbad'⟩)
  exact (card_le_card cover).trans ((card_union_le B G).trans (Nat.add_le_add hbnd (hG.trans hA)))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H1_R1_H2_R1_H1_R1
