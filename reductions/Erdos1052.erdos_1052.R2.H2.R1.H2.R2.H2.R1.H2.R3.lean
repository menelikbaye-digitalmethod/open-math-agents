import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R1
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Data.Nat.GCD.BigOperators

-- Reduction Erdos1052.erdos_1052.R2.H2.R1.H2.R2.H2.R1.H2.R3
-- Credit: @endrehj
namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R1_H2_R3

-- At a source of an increasing prime chain the odd part of 1+p divides c.
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    c.primeFactors.card = 1 → c ≠ 9 → 25 ≤ c →
    ∀ d ∈ c.divisors, ∃ V : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      S.card + (1+c).factorization 2 ≤ a+1 →
      ∀ p ∈ S, ∀ t ∈ S, ∀ j : ℕ, 3 ≤ j → 1 + p = 2 ^ j * d →
        p < t → p ∣ 1 + t →
        (1 + t).factorization 2 < j → j ≤ V

-- At an interior vertex there are simple primes on both sides.
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    c.primeFactors.card = 1 → c ≠ 9 → 25 ≤ c →
    ∃ V : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      S.card + (1+c).factorization 2 ≤ a+1 →
      ∀ r ∈ S, ∀ p ∈ S, ∀ t ∈ S, r < p → p < t →
        r ∣ 1 + p → p ∣ 1 + t → p % 8 = 7 →
        (1 + t).factorization 2 < (1 + p).factorization 2 →
        (1 + p).factorization 2 ≤ V

/-- A prime dividing a binary power plus one cannot be seven modulo eight. -/
theorem binary_seed_mod_eight {a p : ℕ} (hp : p.Prime) (h : p ∣ 2 ^ a + 1) :
    p % 8 ≠ 7 := by
  intro hseven
  let : Fact p.Prime := ⟨hp⟩
  have ht : IsSquare (2 : ZMod p) :=
    (ZMod.exists_sq_eq_two_iff (by omega : p ≠ 2)).2 (Or.inr hseven)
  have hz := (ZMod.natCast_eq_zero_iff _ _).2 h
  push_cast at hz
  have he : (2 : ZMod p) ^ a = -1 := eq_neg_of_add_eq_zero_left hz
  have hs : IsSquare (-1 : ZMod p) := he ▸ ht.pow a
  exact ZMod.exists_sq_eq_neg_one_iff.mp hs (by omega)

lemma split_seed (a c : ℕ) (ha5 : 5 ≤ a) (hc_odd : Odd c) :
    (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) =
      (1 + 2 ^ a) * ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) := by
  have hc_ne0 : c ≠ 0 := by
    rintro rfl
    simp at hc_odd
  have h2_not_dvd_c : ¬ 2 ∣ c := by
    intro hdvd
    obtain ⟨k, hk⟩ := hc_odd
    omega
  have h2_not_mem_c : 2 ∉ c.primeFactors := by
    intro hmem
    exact h2_not_dvd_c (Nat.dvd_of_mem_primeFactors hmem)
  have hc_fac2 : c.factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd h2_not_dvd_c
  set b := 2 ^ a * c
  set u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
  have h2a_ne0 : (2 : ℕ) ^ a ≠ 0 := pow_ne_zero a (by decide)

  have ha_ne0 : a ≠ 0 := by omega
  have hb_pf : b.primeFactors = insert 2 c.primeFactors := by
    dsimp only [b]
    rw [Nat.primeFactors_mul h2a_ne0 hc_ne0, Nat.primeFactors_pow 2 ha_ne0,
      Nat.Prime.primeFactors Nat.prime_two, Finset.singleton_union]
  have hb_fac2 : b.factorization 2 = a := by
    dsimp only [b]
    rw [Nat.factorization_mul h2a_ne0 hc_ne0, Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same, hc_fac2, add_zero]
  have hb_fac_odd : ∀ q ∈ c.primeFactors, b.factorization q = c.factorization q := by
    intro q hq
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hq_ne2 : q ≠ 2 := fun h => h2_not_mem_c (h ▸ hq)
    have hq_not_dvd_2a : ¬ q ∣ 2 ^ a := by
      intro hdvd
      have hq_dvd_2 : q ∣ 2 := hq_prime.dvd_of_dvd_pow hdvd
      rcases (Nat.dvd_prime Nat.prime_two).mp hq_dvd_2 with hq1 | hq2
      · exact hq_prime.ne_one hq1
      · exact hq_ne2 hq2
    dsimp only [b]
    rw [Nat.factorization_mul h2a_ne0 hc_ne0, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hq_not_dvd_2a, zero_add]
  have hu_eq : u = (1 + 2 ^ a) * ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) := by
    dsimp only [u]
    rw [hb_pf, Finset.prod_insert h2_not_mem_c, hb_fac2]
    congr 1
    apply Finset.prod_congr rfl
    intro q hq
    rw [hb_fac_odd q hq]
  exact hu_eq

lemma strict_shift {p t : ℕ} (hp : p.Prime) (hop : Odd p) (hot : Odd t)
    (hd : p ∣ 1 + t) : p < t := by
  have hle := Nat.le_of_dvd (by omega : 0 < 1+t) hd
  have hne : p ≠ t := by
    rintro rfl
    exact hp.not_dvd_one ((Nat.dvd_add_left (dvd_refl p)).mp hd)
  obtain ⟨i, hi⟩ := hop
  obtain ⟨j, hj⟩ := hot
  omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R1.H2 := by
  classical
  intro hs hi c hc hk hcard hnine hc25
  let bound (d : ℕ) : ℕ := if hd : d ∈ c.divisors then
    Classical.choose (hs c hc hk hcard hnine hc25 d hd) else 0
  let V := c.divisors.sup bound
  obtain ⟨W, hW⟩ := hi c hc hk hcard hnine hc25
  let C := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
  refine ⟨max (max V W) (max 2 C), ?_⟩
  intro a S
  dsimp only
  intro ha hsize hsub hprime heq hbudget z hz _ _
  let b := 2 ^ a * c
  let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
  let jump := fun p : ℕ => (1 + p).factorization 2
  change jump z ≤ _
  let high := S.filter (fun p => jump z ≤ jump p)
  have hzHigh : z ∈ high := Finset.mem_filter.mpr ⟨hz, le_rfl⟩
  let p := high.max' ⟨z, hzHigh⟩
  have hmem : p ∈ high := Finset.max'_mem _ _
  obtain ⟨hpS, hzp⟩ := Finset.mem_filter.mp hmem
  apply le_trans hzp
  by_cases hsmall : jump p ≤ 2
  · omega
  have h8 : 8 ∣ 1 + p :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 1+p ≠ 0)).2
      (by change 3 ≤ jump p; omega)
  have hres : p % 8 = 7 := by omega
  have hp := (hprime p hpS).1
  have hodd : ∀ s ∈ S, Odd s := by
    intro s h
    exact (hprime s h).1.odd_of_ne_two (by have := (Finset.mem_Icc.mp (hsub h)).1; omega)
  have hfixed : u = (1 + 2 ^ a) * C := split_seed a c ha hc
  by_cases hcore : p ∣ C
  · have hC : C ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun _ _ => by positivity)
    have hpc := Nat.le_of_dvd (Nat.pos_of_ne_zero hC) hcore
    have hj : jump p < 1 + p := Nat.factorization_lt 2 (by omega)
    omega
  have hseed : ¬ p ∣ u := by
    rw [hfixed]
    intro hd
    rcases hp.dvd_mul.mp hd with hm | hc'
    · exact binary_seed_mod_eight hp (by simpa [Nat.add_comm] using hm) hres
    · exact hcore hc'
  have hprod : p ∣ ∏ s ∈ S, s := Finset.dvd_prod_of_mem _ hpS
  have hleft : p ∣ u * ∏ s ∈ S, (1 + s) := by
    rw [show u * _ = _ from heq]
    exact dvd_mul_of_dvd_right hprod _
  obtain ⟨t, ht, hpt⟩ := (hp.prime.dvd_finsetProd_iff _).mp
    ((hp.dvd_mul.mp hleft).resolve_left hseed)
  have hlt := strict_shift hp (hodd p hpS) (hodd t ht) hpt
  have hdrop : jump t < jump p := by
    by_contra! h
    have htHigh : t ∈ high := Finset.mem_filter.mpr ⟨ht, hzp.trans h⟩
    exact (not_le.mpr hlt) (Finset.le_max' high t htHigh)
  by_cases hpred : ∃ r ∈ S, r ∣ 1 + p
  · obtain ⟨r, hr, hrp⟩ := hpred
    have hrlt := strict_shift (hprime r hr).1 (hodd r hr) (hodd p hpS) hrp
    have hj := hW a S ha hsize hsub hprime heq hbudget r hr p hpS t ht hrlt hlt hrp hpt hres hdrop
    exact le_trans hj ((le_max_right V W).trans (le_max_left _ _))
  · have hcop : (1 + p).Coprime (∏ s ∈ S, s) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro r hr
      exact ((hprime r hr).1.coprime_iff_not_dvd.mpr (fun hd => hpred ⟨r, hr, hd⟩)).symm
    have hd : 1 + p ∣ (2 * b) * ∏ s ∈ S, s := by
      rw [← show u * _ = (2 * b) * ∏ s ∈ S, s from heq]
      exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun s => 1 + s) hpS) _
    have hleaf : 1 + p ∣ 2 * b := hcop.dvd_of_dvd_mul_right hd
    let d := (1 + p) / 2 ^ jump p
    have hn2 : ¬ 2 ∣ c := by obtain ⟨x, hx⟩ := hc; omega
    have hdc : d ∣ c := by
      have hleaf' : 1 + p ∣ 2 ^ (a + 1) * c := by
        simpa [b, pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hleaf
      have hd := Nat.ordCompl_dvd_ordCompl_of_dvd hleaf' 2
      rw [Nat.ordCompl_pow_mul_of_not_dvd _ Nat.prime_two hn2] at hd
      exact hd
    have hdm : d ∈ c.divisors := Nat.mem_divisors.mpr ⟨hdc, by
      obtain ⟨x,hx⟩ := hc; omega⟩
    have hrep : 1 + p = 2 ^ jump p * d := (Nat.ordProj_mul_ordCompl_eq_self (1+p) 2).symm
    have hjd : jump p ≤ bound d := by
      simp only [bound, dif_pos hdm]
      exact Classical.choose_spec (hs c hc hk hcard hnine hc25 d hdm) a S ha hsize hsub hprime heq hbudget
        p hpS t ht (jump p) (by omega) hrep hlt hpt hdrop
    have hj : jump p ≤ V := hjd.trans (Finset.le_sup hdm)
    exact le_trans hj ((le_max_left V W).trans (le_max_left _ _))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R1_H2_R3


