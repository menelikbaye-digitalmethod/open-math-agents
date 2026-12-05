import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3

/-! Every terminal simple prime has a power-of-two successor or a successor divisible by a repeated odd prime. Counting the two types gives a bound uniform in the integer. -/

-- uses note #221198
-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H1.R1.H1.R3.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H1.R1.H1.R3.H2
-- Credit: @cbastean

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H2_R1

open Classical

-- H1 counts simple Mersenne primes supplied by odd prime-power components.
def H1 : Prop := ∀ q B : ℕ, ∃ M : ℕ,
    ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ S : Finset ℕ,
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 3 ∈ S → q ∈ S → q ≠ 3 →
    (∃ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ),
      n.factorization 3 % (2 * d) = d) → S.card ≤ B →
    let O := (n.primeFactors.erase 2).biUnion (fun r => (1 + r ^ n.factorization r).primeFactors)
    (O.filter (fun p => n.factorization p = 1 ∧ ∃ k : ℕ, Odd k ∧ p + 1 = 2 ^ k)).card ≤ M

-- H2 counts the possible cofactors of p + 1 at each repeated odd prime.
def H2 : Prop := ∀ q B : ℕ, ∃ L : ℕ,
    ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ S : Finset ℕ,
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 3 ∈ S → q ∈ S → q ≠ 3 →
    (∃ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ),
      n.factorization 3 % (2 * d) = d) → S.card ≤ B →
    let P := (n.primeFactors.erase 2).filter (fun p => p ∉ S)
    ∀ r ∈ S, (n.divisors.filter (fun d => d.primeFactors ⊆ insert 2 S ∧ 2*r*d - 1 ∈ P)).card ≤ L

namespace DyadicSupply

theorem mersenne_excludes_seed {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    (hk : p+1 = 2^k) : Odd k ∧ ∀ a : ℕ, ¬p ∣ 1 + 2^a := by
  have hpge := hp.two_le
  have hk1 : k ≠ 1 := by rintro rfl; simp at hk; omega
  have hk2 : k ≠ 2 := by rintro rfl; norm_num at hk; omega
  have hkp := (Nat.prime_of_pow_sub_one_prime (a := 2) hk1
    (show (2^k - 1).Prime from (show 2^k - 1 = p by omega) ▸ hp)).2
  have ho := hkp.odd_of_ne_two hk2
  refine ⟨ho, ?_⟩
  intro a hd
  have hp0 : (p : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff p p).mpr dvd_rfl
  have hkmod : (2 : ZMod p)^k = 1 := by
    have h := congrArg (fun x : ℕ => (x : ZMod p)) hk
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat, hp0, zero_add] using h.symm
  have hzero := (ZMod.natCast_eq_zero_iff (1+2^a) p).mpr hd
  push_cast at hzero
  have hamod : (2 : ZMod p)^a = -1 := eq_neg_of_add_eq_zero_right hzero
  have hneg : (-1 : ZMod p) = 1 := calc
    _ = (-1 : ZMod p)^k := ho.neg_one_pow.symm
    _ = ((2 : ZMod p)^a)^k := by rw [hamod]
    _ = ((2 : ZMod p)^k)^a := by rw [← pow_mul, Nat.mul_comm a k, pow_mul]
    _ = 1 := by rw [hkmod, one_pow]
  have htwo : ((2 : ℕ) : ZMod p) = 0 := by
    push_cast
    linear_combination -hneg
  have hle := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff 2 p).mp htwo)
  omega

theorem odd_supplier {n p k : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hk : p+1 = 2^k) :
    Odd k ∧ p ∈ (n.primeFactors.erase 2).biUnion
      (fun r => (1 + r ^ n.factorization r).primeFactors) := by
  have hpr := Nat.prime_of_mem_primeFactors hp
  obtain ⟨ho, hno⟩ := mersenne_excludes_seed hpr hp2 hp3 hk
  have hbal : (∏ r ∈ n.primeFactors, (1 + r ^ n.factorization r)) = 2*n :=
    (OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_prod hn.2.ne').symm.trans
      (OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect hn).2
  have hdiv : p ∣ ∏ r ∈ n.primeFactors, (1 + r ^ n.factorization r) :=
    hbal ▸ dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hp) 2
  obtain ⟨r, hr, hdr⟩ := (hpr.prime.dvd_finsetProd_iff _).mp hdiv
  refine ⟨ho, Finset.mem_biUnion.mpr ⟨r, Finset.mem_erase.mpr ⟨?_, hr⟩, ?_⟩⟩
  · rintro rfl
    exact hno _ hdr
  · exact Nat.mem_primeFactors.mpr ⟨hpr, hdr, by omega⟩

end DyadicSupply

namespace TerminalCover

open Classical
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1

-- The terminal prime-support argument adapts @lukezirngibl's team note #221198.
theorem prime_support {n p : ℕ} {S : Finset ℕ}
    (hshift : p + 1 ∣ 2*n) (hn0 : n ≠ 0)
    (ht : ∀ c ∈ (n.primeFactors.erase 2).filter (fun c => c ∉ S), ¬ c ∣ p + 1) :
    (p + 1).primeFactors ⊆ insert 2 S := by
  intro r hr
  have hrp := Nat.prime_of_mem_primeFactors hr
  have hrd := Nat.dvd_of_mem_primeFactors hr
  by_cases hr2 : r = 2
  · simp [hr2]
  have hdn : r ∣ n := (hrp.dvd_mul.mp (hrd.trans hshift)).resolve_left
    (fun h => hr2 ((Nat.prime_dvd_prime_iff_eq hrp Nat.prime_two).mp h))
  have hrn := Nat.mem_primeFactors.mpr ⟨hrp, hdn, hn0⟩
  by_contra hnot
  have hrS : r ∉ S := fun hrs => hnot (Finset.mem_insert_of_mem hrs)
  exact ht r (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hr2, hrn⟩, hrS⟩) hrd

theorem terminal_cases {n p : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n) (h3 : 3 ∈ S)
    (hp : p ∈ (n.primeFactors.erase 2).filter (fun c => c ∉ S))
    (ht : ∀ c ∈ (n.primeFactors.erase 2).filter (fun c => c ∉ S), ¬ c ∣ p + 1) :
    let P := (n.primeFactors.erase 2).filter (fun c => c ∉ S)
    let O := (n.primeFactors.erase 2).biUnion (fun r => (1 + r ^ n.factorization r).primeFactors)
    p ∈ O.filter (fun x => n.factorization x = 1 ∧ ∃ k : ℕ, Odd k ∧ x + 1 = 2^k) ∨
    p ∈ S.biUnion (fun r =>
      (n.divisors.filter (fun d => d.primeFactors ⊆ insert 2 S ∧ 2*r*d - 1 ∈ P)).image
        (fun d => 2*r*d - 1)) := by
  obtain ⟨hper, hpS⟩ := Finset.mem_filter.mp hp
  obtain ⟨hp2, hpn⟩ := Finset.mem_erase.mp hper
  have hpr := Nat.prime_of_mem_primeFactors hpn
  have he : n.factorization p = 1 := by
    have hpos := fact_pos hpn
    by_contra hne
    exact hpS ((hS p).mpr ⟨hpr, hp2,
      (hpr.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩)
  have hshift : p + 1 ∣ 2*n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prod_eq_two_mul hn]
    simpa only [he, pow_one, Nat.add_comm 1 p] using
      (Finset.dvd_prod_of_mem (fun r => 1 + r ^ n.factorization r) hpn)
  have hs := prime_support hshift hn.2.ne' ht
  have hodd := hpr.odd_of_ne_two hp2
  have htwo : 2 ∣ p + 1 := by
    obtain ⟨a, ha⟩ := hodd
    exact ⟨a+1, by omega⟩
  by_cases hmix : ∃ r ∈ (p + 1).primeFactors, r ≠ 2
  · right
    obtain ⟨r, hr, hr2⟩ := hmix
    have hrS := (Finset.mem_insert.mp (hs hr)).resolve_left hr2
    have hcop := (Nat.coprime_primes Nat.prime_two (Nat.prime_of_mem_primeFactors hr)).mpr hr2.symm
    obtain ⟨d, hfac⟩ := hcop.mul_dvd_of_dvd_of_dvd htwo (Nat.dvd_of_mem_primeFactors hr)
    have hdshift : d ∣ p + 1 := hfac ▸ dvd_mul_left d (2*r)
    have hmul : 2*(r*d) ∣ 2*n := by simpa only [hfac, Nat.mul_assoc] using hshift
    have hrd := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hmul
    have hdn : d ∣ n := (dvd_mul_left d r).trans hrd
    have hds : d.primeFactors ⊆ insert 2 S :=
      (Nat.primeFactors_mono hdshift (Nat.succ_ne_zero p)).trans hs
    have hid : 2*r*d - 1 = p := by omega
    exact Finset.mem_biUnion.mpr ⟨r, hrS, Finset.mem_image.mpr ⟨d,
      Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdn, hn.2.ne'⟩, hds, hid ▸ hp⟩, hid⟩⟩
  · left
    have hsingle : (p+1).primeFactors = {2} := by
      apply Finset.Subset.antisymm
      · intro r hr
        exact Finset.mem_singleton.mpr (by by_contra h; exact hmix ⟨r, hr, h⟩)
      · exact Finset.singleton_subset_iff.mpr
          (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, htwo, Nat.succ_ne_zero p⟩)
    have hk : p+1 = 2^(p+1).factorization 2 := by
      calc
        p+1 = _ := Nat.prod_primeFactors_pow_factorization (Nat.succ_ne_zero p)
        _ = _ := by rw [hsingle, Finset.prod_singleton]
    obtain ⟨ho, hsup⟩ := DyadicSupply.odd_supplier hn hpn hp2 (fun h => hpS (h ▸ h3)) hk
    exact Finset.mem_filter.mpr ⟨hsup, he, _, ho, hk⟩

end TerminalCover


namespace ReverseCover

open Classical

theorem counts_le_terminal {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (S : Finset ℕ)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => p ∉ S)
    let T := P.filter (fun p => ∀ c ∈ P, ¬ c ∣ p+1)
    let O := (n.primeFactors.erase 2).biUnion (fun r => (1+r^n.factorization r).primeFactors)
    (O.filter (fun p => n.factorization p = 1 ∧ ∃ k : ℕ, Odd k ∧ p+1=2^k)).card ≤ T.card ∧
    ∀ r ∈ S, (n.divisors.filter (fun d => d.primeFactors ⊆ insert 2 S ∧ 2*r*d-1 ∈ P)).card
      ≤ T.card := by
  classical
  let P := (n.primeFactors.erase 2).filter (fun p => p ∉ S)
  let T := P.filter (fun p => ∀ c ∈ P, ¬ c ∣ p+1)
  let O := (n.primeFactors.erase 2).biUnion (fun r => (1+r^n.factorization r).primeFactors)
  let D := O.filter (fun p => n.factorization p = 1 ∧ ∃ k : ℕ, Odd k ∧ p+1=2^k)
  let C (r : ℕ) := n.divisors.filter (fun d => d.primeFactors ⊆ insert 2 S ∧ 2*r*d-1 ∈ P)
  have hP {p : ℕ} (hp : p ∈ P) : p.Prime ∧ p ≠ 2 ∧ p ∉ S := by
    obtain ⟨h, hs⟩ := Finset.mem_filter.mp hp
    exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase h), Finset.ne_of_mem_erase h, hs⟩
  change D.card ≤ T.card ∧ ∀ r ∈ S, (C r).card ≤ T.card
  constructor
  · apply Finset.card_le_card
    intro p hp
    obtain ⟨ho, he, k, _, hpow⟩ := Finset.mem_filter.mp hp
    obtain ⟨_, _, hrs⟩ := Finset.mem_biUnion.mp ho
    have hpr := Nat.prime_of_mem_primeFactors hrs
    have hpf : p ∈ n.primeFactors :=
      Finsupp.mem_support_iff.mpr (show n.factorization p ≠ 0 by omega)
    have hne : p ≠ 2 := by
      rintro rfl
      cases k with
      | zero => norm_num at hpow
      | succ k => rw [pow_succ] at hpow; omega
    have hns : p ∉ S := by
      intro hs
      have hd := (hpr.pow_dvd_iff_le_factorization hn.2.ne').mp ((hS p).mp hs).2.2
      omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne,hpf⟩,hns⟩, ?_⟩
    intro c hc hd
    rw [hpow] at hd
    exact (hP hc).2.1 ((Nat.prime_dvd_prime_iff_eq (hP hc).1 Nat.prime_two).mp
      ((hP hc).1.dvd_of_dvd_pow hd))
  · intro r hr
    have hrp := ((hS r).mp hr).1
    have hr2 : 0 < 2*r := Nat.mul_pos (by decide) hrp.pos
    have hpos {d : ℕ} (hd : d ∈ C r) : 0 < 2*r*d := by
      have h := (hP (Finset.mem_filter.mp hd).2.2).1.two_le
      omega
    apply Finset.card_le_card_of_injOn (fun d => 2*r*d-1)
    · intro d hd
      obtain ⟨_, hs, hp⟩ := Finset.mem_filter.mp hd
      refine Finset.mem_filter.mpr ⟨hp, ?_⟩
      intro c hc hdiv
      have hcp := (hP hc).1
      have hm := hpos hd
      have heq : 2*r*d - 1 + 1 = 2*r*d := by omega
      rw [heq] at hdiv
      rcases hcp.dvd_mul.mp hdiv with h2r | hcd
      · rcases hcp.dvd_mul.mp h2r with hc2 | hcr
        · exact (hP hc).2.1 ((Nat.prime_dvd_prime_iff_eq hcp Nat.prime_two).mp hc2)
        · exact (hP hc).2.2 (((Nat.prime_dvd_prime_iff_eq hcp hrp).mp hcr).symm ▸ hr)
      · have hdne : d ≠ 0 := by rintro rfl; simp at hm
        exact (Finset.mem_insert.mp (hs (Nat.mem_primeFactors.mpr ⟨hcp,hcd,hdne⟩))).elim
          (hP hc).2.1 (hP hc).2.2
    · intro d hd e he hsame
      change 2*r*d-1 = 2*r*e-1 at hsame
      have hdp := hpos hd
      have hep := hpos he
      exact Nat.eq_of_mul_eq_mul_left hr2 (by omega)

end ReverseCover

-- The original bound works for each child separately.
theorem parent_implies_both (h : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3.H2) :
    H1 ∧ H2 := by
  constructor
  · intro q B
    obtain ⟨W, hW⟩ := h q B
    refine ⟨W, ?_⟩
    intro n hn S hS h3 hq hq3 hr hk
    exact (ReverseCover.counts_le_terminal hn S hS).1.trans (hW n hn S hS h3 hq hq3 hr hk)
  · intro q B
    obtain ⟨W, hW⟩ := h q B
    refine ⟨W, ?_⟩
    intro n hn S hS h3 hq hq3 hr hk
    dsimp only
    intro r hmem
    exact ((ReverseCover.counts_le_terminal hn S hS).2 r hmem).trans (hW n hn S hS h3 hq hq3 hr hk)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3.H2 := by
  classical
  intro h₁ h₂ q B
  obtain ⟨M, hM⟩ := h₁ q B
  obtain ⟨L, hL⟩ := h₂ q B
  refine ⟨M + B * L, ?_⟩
  intro n hn S hS h3 hq hq3 hactive hcard
  let P := (n.primeFactors.erase 2).filter (fun p => p ∉ S)
  let T := P.filter (fun p => ∀ c ∈ P, ¬ c ∣ p + 1)
  let O := (n.primeFactors.erase 2).biUnion (fun r => (1 + r ^ n.factorization r).primeFactors)
  let D := O.filter (fun p => n.factorization p = 1 ∧ ∃ k : ℕ, Odd k ∧ p + 1 = 2 ^ k)
  let C (r : ℕ) := n.divisors.filter (fun d => d.primeFactors ⊆ insert 2 S ∧ 2*r*d - 1 ∈ P)
  let U := S.biUnion (fun r => (C r).image (fun d => 2*r*d - 1))
  have hD : D.card ≤ M := hM n hn S hS h3 hq hq3 hactive hcard
  have hC : ∀ r ∈ S, (C r).card ≤ L := hL n hn S hS h3 hq hq3 hactive hcard
  have hU : U.card ≤ B * L := calc
    U.card ≤ ∑ r ∈ S, ((C r).image (fun d => 2*r*d - 1)).card := Finset.card_biUnion_le
    _ ≤ ∑ _r ∈ S, L := Finset.sum_le_sum (fun r hr => Finset.card_image_le.trans (hC r hr))
    _ = S.card * L := by simp
    _ ≤ B * L := Nat.mul_le_mul_right L hcard
  have hcover : T ⊆ D ∪ U := by
    intro p hp
    obtain ⟨hpP, ht⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_union.mpr (TerminalCover.terminal_cases hn hS h3 hpP ht)
  exact (Finset.card_le_card hcover).trans ((Finset.card_union_le D U).trans (Nat.add_le_add hD hU))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H2_R1
