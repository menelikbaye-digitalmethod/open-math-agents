import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H2_R1
/-!
The factors of 17^8+1 force at least three repeated odd primes. In the
three-prime case with odd exponent at 184417, arithmetic forces the repeated
support to be {7,17,173} and the unique simple prime congruent to 2 modulo 3
to be 41. In the simple-prime chain inequality the only possible child of 3
is 41, giving 3 the improved weight (4/3)(42/40)=7/5. An exact finite Euler
product certificate then bounds the abundancy strictly below 2 for v₂(n)≥10.

The remaining cases are the two explicit supports with even exponent at
184417, and at least four repeated odd primes.
-/

/-! Lower bounds on repeated odd prime factors from two forced divisors of 17^8+1. -/

namespace OMA.RepeatedSupport17
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1

set_option maxRecDepth 8000 in
set_option maxHeartbeats 600000 in
private lemma member {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (h : p ∣ n) : p ∈ n.primeFactors :=
  Nat.mem_primeFactors.mpr ⟨hp, h, hn.2.ne'⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 600000 in
private lemma single {n p : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hp : p.Prime) (hp2 : p ≠ 2) (h : p ∣ n) (hpS : p ∉ S) : n.factorization p = 1 := by
  have hpos := hp.factorization_pos_of_dvd hn.2.ne' h
  have hlt : ¬ 2 ≤ n.factorization p := fun hle =>
    hpS ((hS p).mpr ⟨hp, hp2, (hp.pow_dvd_iff_le_factorization hn.2.ne').mpr hle⟩)
  omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 600000 in
private lemma odd_source {n p b : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hd : p ∣ n) (ho : n.factorization p % 2 = 1)
    (hb : b.Coprime 2) (hbp : b ∣ 1 + p) : b ∣ n := by
  have h := one_add_pow_dvd_of_odd_mul (z := p) (e0 := 1) (e := n.factorization p) (by omega)
  rw [pow_one] at h
  exact dvd_of_dvd_two_mul hb (dvd_two_mul_of_src hn (member hn hp hd) (hbp.trans h))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 600000 in
private lemma repeat_except {n p q : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hu : ∀ r ∈ n.primeFactors, r % 3 = 2 → n.factorization r % 2 = 1 → r = q)
    (hp : p.Prime) (hp2 : p ≠ 2) (hr : p % 3 = 2) (hd : p ∣ n) (hne : p ≠ q) :
    p ∈ S := by
  by_contra habs
  have he := single hn hS hp hp2 hd habs
  exact hne (hu p (member hn hp hd) hr (by omega))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 600000 in
theorem support_choices {n q : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hq : n.factorization q = 1)
    (hu : ∀ r ∈ n.primeFactors, r % 3 = 2 → n.factorization r % 2 = 1 → r = q)
    (ha : 18913 ∣ n) (hb : 184417 ∣ n) :
    (7 ∈ S ∨ 18913 ∈ S) ∧
    ((n.factorization 184417 % 2 = 0 ∧ 184417 ∈ S) ∨
      (41 ∈ S ∧ 173 ∈ S) ∨ (q = 173 ∧ 41 ∈ S ∧ 29 ∈ S) ∨
      (q = 41 ∧ 173 ∈ S ∧ (13 ∈ S ∨ 7 ∈ S))) := by
  constructor
  · by_cases h : 18913 ∈ S
    · exact Or.inr h
    · have he := single hn hS (by norm_num) (by decide) ha h
      exact Or.inl ((hS 7).mpr ⟨by decide, by decide,
        odd_source hn (by norm_num) ha (by rw [he]) (by decide) (by decide)⟩)
  · by_cases he : n.factorization 184417 % 2 = 0
    · left
      refine ⟨he, ?_⟩
      by_contra h
      have hs := single hn hS (by norm_num) (by decide) hb h
      omega
    · have ho : n.factorization 184417 % 2 = 1 := by omega
      have d13 : 13 ∣ n := odd_source hn (by norm_num) hb ho (by decide) (by decide)
      have d41 : 41 ∣ n := odd_source hn (by norm_num) hb ho (by decide) (by decide)
      have d173 : 173 ∣ n := odd_source hn (by norm_num) hb ho (by decide) (by decide)
      right
      by_cases h41 : q = 41
      · subst q
        right; right
        refine ⟨rfl, repeat_except hn hS hu (by norm_num) (by decide) (by decide) d173 (by decide), ?_⟩
        by_cases h13 : 13 ∈ S
        · exact Or.inl h13
        · have hs13 := single hn hS (by decide) (by decide) d13 h13
          have hsq := two_src hn (member hn (by decide) d13) (member hn (by decide) d41)
            (by decide) (c := 7) (by rw [hs13]; decide) (by rw [hq]; decide)
          exact Or.inr ((hS 7).mpr ⟨by decide, by decide,
            dvd_of_dvd_two_mul (by decide) (by simpa [sq] using hsq)⟩)
      · have s41 := repeat_except hn hS hu (by norm_num : Nat.Prime 41) (by decide) (by decide) d41 (Ne.symm h41)
        by_cases h173 : q = 173
        · subst q
          have d29 : 29 ∣ n := odd_source hn (by norm_num : Nat.Prime 173) d173
            (by rw [hq]) (by decide) (by decide)
          exact Or.inr (Or.inl ⟨rfl, s41,
            repeat_except hn hS hu (by decide) (by decide) (by decide) d29 (by decide)⟩)
        · exact Or.inl ⟨s41,
            repeat_except hn hS hu (by norm_num) (by decide) (by decide) d173 (Ne.symm h173)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 600000 in
theorem three_support_alternatives {n q : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hq : n.factorization q = 1)
    (hu : ∀ r ∈ n.primeFactors, r % 3 = 2 → n.factorization r % 2 = 1 → r = q)
    (h17 : 17 ∈ S) (ha : 18913 ∣ n) (hb : 184417 ∣ n) :
    3 ≤ S.card ∧ (S.card ≤ 3 → n.factorization 184417 % 2 = 0 ∨
      (q = 41 ∧ S = {7,17,173})) := by
  obtain ⟨hfirst,hcases⟩ := support_choices hn hS hq hu ha hb
  have three {x y z : ℕ} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
      (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : 3 ≤ S.card := by
    have hsub : ({x,y,z} : Finset ℕ) ⊆ S := by
      simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using And.intro hx (And.intro hy hz)
    simpa [hxy,hxz,hyz] using Finset.card_le_card hsub
  have four {w x y z : ℕ} (hw : w ∈ S) (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
      (hwx : w ≠ x) (hwy : w ≠ y) (hwz : w ≠ z)
      (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : 4 ≤ S.card := by
    have hsub : ({w,x,y,z} : Finset ℕ) ⊆ S := by
      simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using And.intro hw (And.intro hx (And.intro hy hz))
    simpa [hwx,hwy,hwz,hxy,hxz,hyz] using Finset.card_le_card hsub
  obtain ⟨a, haS, hat⟩ : ∃ a ∈ S, a = 7 ∨ a = 18913 := by
    rcases hfirst with h | h
    · exact ⟨7,h,Or.inl rfl⟩
    · exact ⟨18913,h,Or.inr rfl⟩
  rcases hcases with ⟨he,hbS⟩ | ⟨h41,h173⟩ | ⟨_,h41,h29⟩ | ⟨eq,h173,h13or7⟩
  · refine ⟨three h17 haS hbS (by omega) (by decide) (by omega), fun _ => Or.inl he⟩
  · have h := four h17 haS h41 h173 (by omega) (by decide) (by decide) (by omega) (by omega) (by decide)
    exact ⟨by omega, fun hc => by omega⟩
  · have h := four h17 haS h41 h29 (by omega) (by decide) (by decide) (by omega) (by omega) (by decide)
    exact ⟨by omega, fun hc => by omega⟩
  · refine ⟨three h17 haS h173 (by omega) (by decide) (by omega), fun hc => Or.inr ⟨eq, ?_⟩⟩
    have h7 : 7 ∈ S := by
      rcases h13or7 with h13 | h7
      · have h := four h17 haS h173 h13 (by omega) (by decide) (by decide) (by omega) (by omega) (by decide)
        omega
      · exact h7
    symm
    apply Finset.eq_of_subset_of_card_le
    · simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using And.intro h7 (And.intro h17 h173)
    · simpa using hc

end OMA.RepeatedSupport17



-- The Euler-product tail, finite cover, and kernel-balance setup are adapted
-- from the following merged five-repeated-prime reduction:
-- Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H2.R1.H1.R1.H3.R1.
namespace OMA.RepeatedSupport17
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance master_gen one_add_le_B)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 600000 in
theorem bounds_with_exception {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) (ha : 10 ≤ padicValNat 2 n)
    (h3 : 3 ∉ S)
    (hu : ∀ p ∈ n.primeFactors, p % 3 = 2 → n.factorization p % 2 = 1 → p = 41) :
    ∃ L : Finset ℕ, (∀ q ∈ L, q.Prime ∧ q ≠ 2 ∧ q % 3 = 1 ∧ q ∉ S ∧
        (q + 1).primeFactors ⊆ insert 2 S) ∧
      (2 : ℚ) ≤ ((7 / 5) * (1025 / 1024) * (∏ z ∈ S, (1 + 1 / (z : ℚ) ^ 2))) *
        ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) := by
  have hn0 := hn.2.ne'
  have hm : 10 ≤ n.factorization 2 := by rwa [Nat.factorization_def n Nat.prime_two]
  have h2 : 2 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have hs : ∀ p ∈ n.primeFactors, p ≠ 2 → p ∉ S → n.factorization p = 1 := by
    intro p hp hp2 hps
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpos := hpp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp)
    have hlt : ¬ 2 ≤ n.factorization p := fun h => hps ((hS p).2 ⟨hpp, hp2, (hpp.pow_dvd_iff_le_factorization hn0).2 h⟩)
    omega
  have E := kernel_balance hn h2 hs
  have hfilter : (n.primeFactors.erase 2).filter (fun p => p ∈ S) = S := by
    ext p
    constructor
    · exact fun h => (Finset.mem_filter.mp h).2
    · intro h
      obtain ⟨hp, hp2, hsq⟩ := (hS p).1 h
      exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr
        ⟨hp, (dvd_pow_self p (by decide : 2 ≠ 0)).trans hsq, hn0⟩⟩, h⟩
  rw [hfilter] at E
  let P := (n.primeFactors.erase 2).filter (fun p => p ∉ S)
  have hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 := by
    intro p hp
    have he := (Finset.mem_filter.mp hp).1
    exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase he), Finset.ne_of_mem_erase he⟩
  have hK : ∀ r : ℕ, r.Prime → r ∣ ∏ z ∈ S, z ^ n.factorization z → r ∈ S := by
    intro r hr hd
    obtain ⟨p, hp, hpow⟩ := (Prime.dvd_finsetProd_iff hr.prime _).mp hd
    rwa [(Nat.prime_dvd_prime_iff_eq hr ((hS p).1 hp).1).mp (hr.dvd_of_dvd_pow hpow)]
  have hKpos : 0 < ∏ p ∈ S, p ^ n.factorization p :=
    Finset.prod_pos fun p hp => pow_pos ((hS p).1 hp).1.pos _
  let B (p : ℕ) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)
  let β (p : ℕ) : ℚ := if p = 3 then 7/5 else B p
  have simple (p : ℕ) (hp : p ∈ P) : n.factorization p = 1 := by
    obtain ⟨h, hs'⟩ := Finset.mem_filter.mp hp
    exact hs p (Finset.mem_of_mem_erase h) (Finset.ne_of_mem_erase h) hs'
  have pf (p : ℕ) (hp : p ∈ P) : p ∈ n.primeFactors :=
    Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1
  have exotic (p : ℕ) (hp : p ∈ P) (hres : p % 3 = 2) : p = 41 :=
    hu p (pf p hp) hres (by rw [simple p hp])
  have hB (p : ℕ) (hp : p ∈ P) : 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ B p := by
    by_cases h : p = 3
    · subst p; norm_num [β,B]
    · simpa [β,h,B] using And.intro (one_add_le_B (hP p hp).1.two_le)
        (le_rfl : B p ≤ B p)
  obtain ⟨L, hLP, hleaf, hineq⟩ := master_gen hP hK hKpos E β hB (by
    intro p hp c hc hd _ hne
    by_cases h : c = 3
    · subst c
      have := exotic p hp (by omega)
      subst p
      norm_num [β, B]
    · exact False.elim (hne (by simp [β,B,h])))
  have hratio : ((∏ p ∈ S, (1 + p ^ n.factorization p) : ℕ) : ℚ) /
      (∏ p ∈ S, p ^ n.factorization p : ℕ) ≤ ∏ p ∈ S, (1 + 1 / (p : ℚ) ^ 2) := by
    push_cast
    rw [← Finset.prod_div_distrib]
    apply Finset.prod_le_prod (fun p _ => by positivity)
    intro p hp
    obtain ⟨hpp, _, hsq⟩ := (hS p).1 hp
    have he := (hpp.pow_dvd_iff_le_factorization hn0).1 hsq
    have hp1 : (1 : ℚ) ≤ p := by exact_mod_cast hpp.one_lt.le
    have hpow : (p : ℚ) ^ 2 ≤ (p : ℚ) ^ n.factorization p := pow_le_pow_right₀ hp1 he
    have hpositive : (0 : ℚ) < p := by linarith
    have hpos : (0 : ℚ) < (p : ℚ) ^ n.factorization p := pow_pos hpositive _
    rw [add_div, div_self hpos.ne']
    linarith [one_div_le_one_div_of_le (pow_pos hpositive 2) hpow]
  have hbinary : 1 + 1 / (2 : ℚ) ^ n.factorization 2 ≤ 1025 / 1024 := by
    have hp := pow_le_pow_right₀ (show (1 : ℚ) ≤ 2 by norm_num) hm
    norm_num at hp
    linarith [one_div_le_one_div_of_le (show (0 : ℚ) < 1024 by norm_num) hp]
  let M := L.erase 3
  have hrem : ∀ p ∈ M, p.Prime ∧ p ≠ 2 ∧ p % 3 = 1 ∧ p ∉ S ∧
      (p+1).primeFactors ⊆ insert 2 S := by
    intro p hp
    obtain ⟨hne,hL⟩ := Finset.mem_erase.mp hp
    have hpp := (hP p (hLP hL)).1
    have hres : p % 3 = 1 := by
      have hzero : p % 3 ≠ 0 := fun h =>
        hne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hpp).mp (Nat.dvd_of_mod_eq_zero h)).symm
      have htwo : p % 3 ≠ 2 := by
        intro e
        have eqp := exotic p (hLP hL) e
        apply h3
        exact hleaf p hL 3 Nat.prime_three (by decide) (by rw [eqp]; decide)
      omega
    refine ⟨hpp, (hP p (hLP hL)).2, hres, (Finset.mem_filter.mp (hLP hL)).2, ?_⟩
    intro c hc
    by_cases ce : c=2
    · simp [ce]
    · exact Finset.mem_insert_of_mem (hleaf p hL c (Nat.prime_of_mem_primeFactors hc) ce
        (Nat.dvd_of_mem_primeFactors hc))
  have prodpos : 0 ≤ ∏ p ∈ M, B p := Finset.prod_nonneg fun p hp => by
    have h : (2 : ℚ) ≤ p := by exact_mod_cast (hrem p hp).1.two_le
    exact div_nonneg (by linarith) (by linarith)
  have hβM : ∏ p ∈ M, β p = ∏ p ∈ M, B p :=
    Finset.prod_congr rfl fun p hp => by simp [β, (Finset.mem_erase.mp hp).1]
  have prods : ∏ p ∈ L, β p ≤ (7/5) * ∏ p ∈ M, B p := by
    by_cases h : 3 ∈ L
    · have eqn := Finset.mul_prod_erase L β h
      change β 3 * (∏ p ∈ M, β p) = _ at eqn
      rw [← eqn, hβM]
      simp [β]
    · have heq : M = L := Finset.erase_eq_of_notMem h
      rw [← heq, hβM]
      linarith
  refine ⟨M, hrem, hineq.trans ?_⟩
  have pl : 0 ≤ ∏ p ∈ L, β p := Finset.prod_nonneg fun p hp =>
    (show 0 ≤ 1 + 1 / (p : ℚ) by positivity).trans (hB p (hLP hp)).1
  have pre := mul_le_mul hbinary hratio (by positivity) (by norm_num)
  have out := mul_le_mul (le_of_eq rfl) prods pl
    (show 0 ≤ (1025 / 1024 : ℚ) * ∏ z ∈ S, (1 + 1 / (z : ℚ) ^ 2) by positivity)
  exact (mul_le_mul_of_nonneg_right pre pl).trans (out.trans_eq (by ring))
end OMA.RepeatedSupport17
namespace OMA.RepeatedSupport17.Tail

-- The following three lemmas are from Erdos1052C7 in reduction
-- Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.
set_option maxRecDepth 8000 in
set_option maxHeartbeats 600000 in
theorem one_sub_sum_mul_prod_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (x : ι → ℚ)
    (hx : ∀ i ∈ s, 0 ≤ x i) : (1 - ∑ i ∈ s, x i) * ∏ i ∈ s, (1 + x i) ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hxa := hx a (Finset.mem_insert_self a s)
    have ih' := ih (fun i hi => hx i (Finset.mem_insert_of_mem hi))
    have hP : 0 ≤ ∏ i ∈ s, (1 + x i) := Finset.prod_nonneg fun i hi => by
      linarith [hx i (Finset.mem_insert_of_mem hi)]
    have hσ : 0 ≤ ∑ i ∈ s, x i := Finset.sum_nonneg fun i hi => hx i (Finset.mem_insert_of_mem hi)
    nlinarith [mul_nonneg (mul_nonneg hxa (add_nonneg hσ hxa)) hP]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 600000 in
theorem geom_inv_le {z : ℕ} (hz : 2 ≤ z) (J : Finset ℕ) :
    ∑ j ∈ J, (1 / (z : ℚ)) ^ j ≤ (z : ℚ) / ((z : ℚ) - 1) := by
  have hzq : (2 : ℚ) ≤ z := by exact_mod_cast hz
  have hx0 : (0 : ℚ) ≤ 1 / (z : ℚ) := by positivity
  have hx1 : 1 / (z : ℚ) < 1 := by rw [div_lt_one (by linarith)]; linarith
  obtain ⟨M, hM⟩ : ∃ M, J ⊆ Finset.range M :=
    ⟨J.sup id + 1, fun j hj => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj))⟩
  calc ∑ j ∈ J, (1 / (z : ℚ)) ^ j ≤ ∑ j ∈ Finset.range M, (1 / (z : ℚ)) ^ j :=
        Finset.sum_le_sum_of_subset_of_nonneg hM (fun j _ _ => pow_nonneg hx0 j)
    _ ≤ (1 / (z : ℚ)) ^ 0 / (1 - 1 / (z : ℚ)) := by
        rw [Finset.range_eq_Ico]; exact geom_sum_Ico_le_of_lt_one hx0 hx1
    _ = (z : ℚ) / ((z : ℚ) - 1) := by
        have hz0 : (z : ℚ) ≠ 0 := by linarith
        have hz1 : (z : ℚ) - 1 ≠ 0 := by linarith
        field_simp

-- The sum of 1/u over a finite set of positive numbers all of whose primes lie in N.
set_option maxRecDepth 8000 in
set_option maxHeartbeats 600000 in
theorem smooth_recip : ∀ (N : Finset ℕ), (∀ z ∈ N, z.Prime) →
    ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) →
    ∑ u ∈ U, 1 / (u : ℚ) ≤ ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 1)) := by
  intro N
  induction N using Finset.induction_on with
  | empty =>
    intro _ U hU
    have hsub : U ⊆ {1} := fun u hu => by
      obtain ⟨h0, hr⟩ := hU u hu
      by_contra h1
      have h1' : u ≠ 1 := fun e => h1 (Finset.mem_singleton.mpr e)
      exact absurd (hr _ (Nat.minFac_prime h1') (Nat.minFac_dvd u)) (Finset.notMem_empty _)
    calc ∑ u ∈ U, 1 / (u : ℚ) ≤ ∑ u ∈ ({1} : Finset ℕ), 1 / (u : ℚ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = ∏ z ∈ (∅ : Finset ℕ), ((z : ℚ) / ((z : ℚ) - 1)) := by simp
  | insert z N0 hzN0 ih =>
    intro hN U hU
    have hzp := hN z (Finset.mem_insert_self z N0)
    have hN0 : ∀ z' ∈ N0, z'.Prime := fun z' h' => hN z' (Finset.mem_insert_of_mem h')
    have hφ : ∀ u ∈ U, u / z ^ u.factorization z ≠ 0 ∧
        ∀ r : ℕ, r.Prime → r ∣ u / z ^ u.factorization z → r ∈ N0 := fun u hu => by
      obtain ⟨h0, hr⟩ := hU u hu
      refine ⟨(Nat.ordCompl_pos z h0).ne', fun r hrp hrd => ?_⟩
      rcases Finset.mem_insert.mp (hr r hrp (hrd.trans (Nat.ordCompl_dvd u z))) with rfl | h
      · exact absurd hrd (Nat.not_dvd_ordCompl hrp h0)
      · exact h
    have hmul : ∀ u : ℕ, z ^ u.factorization z * (u / z ^ u.factorization z) = u := fun u =>
      Nat.ordProj_mul_ordCompl_eq_self u z
    obtain ⟨V, hV⟩ : ∃ V : Finset ℕ, V = U.image (fun u => u / z ^ u.factorization z) := ⟨_, rfl⟩
    have hmaps : ∀ u ∈ U, u / z ^ u.factorization z ∈ V := fun u hu => by
      rw [hV]
      exact Finset.mem_image_of_mem _ hu
    have hz2 : (2 : ℚ) ≤ z := by exact_mod_cast hzp.two_le
    have hzq0 : (0 : ℚ) ≤ (z : ℚ) / ((z : ℚ) - 1) := div_nonneg (by linarith) (by linarith)
    have hfib : ∀ v ∈ V, ∑ u ∈ U.filter (fun u => u / z ^ u.factorization z = v), 1 / (u : ℚ) ≤
        (z : ℚ) / ((z : ℚ) - 1) * (1 / (v : ℚ)) := by
      intro v hv
      have hinj : ∀ u1 ∈ U.filter (fun u => u / z ^ u.factorization z = v),
          ∀ u2 ∈ U.filter (fun u => u / z ^ u.factorization z = v),
          u1.factorization z = u2.factorization z → u1 = u2 := fun u1 h1 u2 h2 he => by
        have e1 := hmul u1
        have e2 := hmul u2
        rw [(Finset.mem_filter.mp h1).2] at e1
        rw [(Finset.mem_filter.mp h2).2, ← he] at e2
        exact e1.symm.trans e2
      have hrew : ∑ u ∈ U.filter (fun u => u / z ^ u.factorization z = v), 1 / (u : ℚ) =
          ∑ j ∈ (U.filter (fun u => u / z ^ u.factorization z = v)).image
              (fun u => u.factorization z), 1 / (v : ℚ) * (1 / (z : ℚ)) ^ j := by
        rw [Finset.sum_image hinj]
        refine Finset.sum_congr rfl fun u hu => ?_
        have e1 := hmul u
        rw [(Finset.mem_filter.mp hu).2] at e1
        have e2 : (u : ℚ) = (z : ℚ) ^ u.factorization z * (v : ℚ) := by
          have := congrArg (Nat.cast : ℕ → ℚ) e1
          push_cast at this
          rw [← this]
        rw [e2, one_div_pow, one_div_mul_one_div, mul_comm]
      rw [hrew, ← Finset.mul_sum]
      have hg := geom_inv_le hzp.two_le ((U.filter (fun u => u / z ^ u.factorization z = v)).image
        (fun u => u.factorization z))
      have hv0 : (0 : ℚ) ≤ 1 / (v : ℚ) := by positivity
      calc 1 / (v : ℚ) * ∑ j ∈ (U.filter (fun u => u / z ^ u.factorization z = v)).image
              (fun u => u.factorization z), (1 / (z : ℚ)) ^ j
          ≤ 1 / (v : ℚ) * ((z : ℚ) / ((z : ℚ) - 1)) := mul_le_mul_of_nonneg_left hg hv0
        _ = (z : ℚ) / ((z : ℚ) - 1) * (1 / (v : ℚ)) := by ring
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun u => u / z ^ u.factorization z) (t := V) hmaps]
    refine (Finset.sum_le_sum hfib).trans ?_
    rw [← Finset.mul_sum, Finset.prod_insert hzN0]
    have hV' : ∀ v ∈ V, v ≠ 0 ∧ ∀ r : ℕ, r.Prime → r ∣ v → r ∈ N0 := fun v hv => by
      rw [hV] at hv
      obtain ⟨u0, hu0, rfl⟩ := Finset.mem_image.mp hv
      exact hφ u0 hu0
    exact mul_le_mul_of_nonneg_left (ih hN0 V hV') hzq0


set_option maxRecDepth 8000 in
set_option maxHeartbeats 600000 in
theorem product_le_disjoint (L S C : Finset ℕ) (B : ℕ) (δ : ℚ)
    (hS : ∀ z ∈ S, z.Prime) (hB : 2 ≤ B)
    (hL : ∀ q ∈ L, B < q ∧ 2 ∣ q + 1 ∧ (q + 1).primeFactors ⊆ S)
    (hC : ∀ t ∈ C, 0 < t ∧ t.primeFactors ⊆ S)
    (hsep : ∀ q ∈ L, (q + 1) / 2 ∉ C)
    (hδ : (((B : ℚ) + 2) / B) *
      ((∏ z ∈ S, (z : ℚ) / (z - 1 : ℚ)) - ∑ t ∈ C, 1 / (t : ℚ)) ≤ δ)
    (hδ1 : δ < 1) :
    ∏ q ∈ L, ((q : ℚ) + 1) / ((q : ℚ) - 1) ≤ 1 / (1 - δ) := by
  let half (q : ℕ) := (q + 1) / 2
  have hx (q : ℕ) (hq : q ∈ L) : 2 * half q = q + 1 := by
    obtain ⟨_, heven, _⟩ := hL q hq
    exact Nat.mul_div_cancel' heven
  have hinj : ∀ u ∈ L, ∀ v ∈ L, half u = half v → u = v := by
    intro u hu v hv eq
    have hu' := hx u hu
    have hv' := hx v hv
    rw [eq] at hu'
    omega
  have disj : Disjoint C (L.image half) := by
    rw [Finset.disjoint_left]
    intro t ht ht'
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp ht'
    exact hsep q hq ht
  have hs := smooth_recip S hS (C ∪ L.image half) (by
    intro t ht
    rcases Finset.mem_union.mp ht with hc | hl
    · obtain ⟨hpos, hsupp⟩ := hC t hc
      exact ⟨hpos.ne', fun r hr hd => hsupp (Nat.mem_primeFactors.mpr ⟨hr, hd, hpos.ne'⟩)⟩
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hl
      have he := hx q hq
      refine ⟨by omega, fun r hr hd => (hL q hq).2.2 ?_⟩
      apply Nat.mem_primeFactors.mpr
      refine ⟨hr, ?_, by omega⟩
      rw [← he]
      exact hd.trans (dvd_mul_left _ _))
  rw [Finset.sum_union disj, Finset.sum_image hinj] at hs
  let c : ℚ := ((B : ℚ) + 2) / B
  have hBq : (2 : ℚ) ≤ B := by exact_mod_cast hB
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hpoint (q : ℕ) (hq : q ∈ L) :
      2 / ((q : ℚ) - 1) ≤ c * (1 / (half q : ℚ)) := by
    have hqℕ : B + 1 ≤ q := (hL q hq).1
    have hqℚ : (B : ℚ) + 1 ≤ q := by exact_mod_cast hqℕ
    have he : 2 * (half q : ℚ) = (q : ℚ) + 1 := by exact_mod_cast hx q hq
    have ht : 0 < (half q : ℚ) := by linarith
    dsimp [c]
    rw [div_mul_div_comm, div_le_div_iff₀ (by linarith) (mul_pos (by linarith) ht)]
    nlinarith [congrArg (fun x : ℚ => (B : ℚ) * x) he]
  have hsum : (∑ q ∈ L, 2 / ((q : ℚ) - 1)) ≤ δ := by
    calc
      _ ≤ ∑ q ∈ L, c * (1 / (half q : ℚ)) := Finset.sum_le_sum hpoint
      _ = c * ∑ q ∈ L, 1 / (half q : ℚ) := (Finset.mul_sum ..).symm
      _ ≤ c * ((∏ z ∈ S, (z : ℚ) / (z - 1 : ℚ)) - ∑ t ∈ C, 1 / (t : ℚ)) :=
        mul_le_mul_of_nonneg_left (by linarith) hc
      _ ≤ δ := hδ
  have hp (q : ℕ) (hq : q ∈ L) : (0 : ℚ) < (q : ℚ) - 1 := by
    have ht := (hL q hq).1
    have hq' : (1 : ℚ) < q := by exact_mod_cast (show 1 < q by omega)
    linarith
  have heq : (∏ q ∈ L, ((q : ℚ) + 1) / ((q : ℚ) - 1)) =
      ∏ q ∈ L, (1 + 2 / ((q : ℚ) - 1)) := by
    apply Finset.prod_congr rfl
    intro q hq
    field_simp [(hp q hq).ne']
    ring
  rw [heq, le_div_iff₀ (by linarith)]
  have hprod : 0 ≤ ∏ q ∈ L, (1 + 2 / ((q : ℚ) - 1)) :=
    Finset.prod_nonneg fun q hq => by have := hp q hq; positivity
  have hbig := one_sub_sum_mul_prod_le L (fun q => 2 / ((q : ℚ) - 1))
    (fun q hq => by have := hp q hq; positivity)
  calc
    _ = (1 - δ) * ∏ q ∈ L, (1 + 2 / ((q : ℚ) - 1)) := mul_comm _ _
    _ ≤ (1 - ∑ q ∈ L, 2 / ((q : ℚ) - 1)) * ∏ q ∈ L, (1 + 2 / ((q : ℚ) - 1)) :=
      mul_le_mul_of_nonneg_right (by linarith) hprod
    _ ≤ 1 := hbig

set_option maxRecDepth 8000 in
set_option maxHeartbeats 600000 in
theorem excluded (S C Q : Finset ℕ) (B : ℕ) (δ K : ℚ)
    (hS : ∀ z ∈ S, z.Prime) (hB : 2 ≤ B)
    (hC : ∀ t ∈ C, 0 < t ∧ t.primeFactors ⊆ insert 2 S)
    (hQ : ∀ q ∈ Q, 1 < q)
    (hcover : ∀ q : ℕ, q.Prime → q ≠ 2 → q % 3 = 1 → q ∉ S →
      (q + 1).primeFactors ⊆ insert 2 S → q ∉ Q → B < q ∧ (q + 1) / 2 ∉ C)
    (hδ : (((B : ℚ) + 2) / B) *
      ((∏ z ∈ insert 2 S, (z : ℚ) / (z - 1 : ℚ)) - ∑ t ∈ C, 1 / (t : ℚ)) ≤ δ)
    (hδ1 : δ < 1) (hK : 0 ≤ K)
    (hnum : K * (∏ q ∈ Q, ((q : ℚ) + 1) / ((q : ℚ) - 1)) * (1 / (1 - δ)) < 2)
    (hwit : ∃ L : Finset ℕ, (∀ q ∈ L, q.Prime ∧ q ≠ 2 ∧ q % 3 = 1 ∧ q ∉ S ∧
        (q + 1).primeFactors ⊆ insert 2 S) ∧
      (2 : ℚ) ≤ K * ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1))) : False := by
  obtain ⟨L, hroot, htwo⟩ := hwit
  let β : ℕ → ℚ := fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1)
  have hβ {q : ℕ} (hq : 1 < q) : 1 ≤ β q := by
    have hq' : (1 : ℚ) < q := by exact_mod_cast hq
    unfold β
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hsplit := Finset.prod_filter_mul_prod_filter_not L (fun q => q ∈ Q) β
  have hsmall : L.filter (fun q => q ∈ Q) ⊆ Q := fun q hq => (Finset.mem_filter.mp hq).2
  have hsmall_le := Finset.prod_le_prod_of_subset_of_one_le (f := β) hsmall
    (fun q hq => (zero_le_one.trans (hβ (hQ q (hsmall hq)))))
    (fun q hq _ => hβ (hQ q hq))
  have htail (q : ℕ) (hq : q ∈ L.filter (fun q => q ∉ Q)) :
      B < q ∧ 2 ∣ q + 1 ∧ (q + 1).primeFactors ⊆ insert 2 S ∧ (q + 1) / 2 ∉ C := by
    obtain ⟨hqL, hqQ⟩ := Finset.mem_filter.mp hq
    obtain ⟨hp, hne, hm, hns, hsupp⟩ := hroot q hqL
    obtain ⟨hlt, hnc⟩ := hcover q hp hne hm hns hsupp hqQ
    obtain ⟨k, hk⟩ := hp.odd_of_ne_two hne
    exact ⟨hlt, by omega, hsupp, hnc⟩
  have htail_le := product_le_disjoint (L.filter (fun q => q ∉ Q)) (insert 2 S) C B δ
    (fun p hp => by rcases Finset.mem_insert.mp hp with rfl | hm
                    · exact Nat.prime_two
                    · exact hS _ hm) hB
    (fun q hq => ⟨(htail q hq).1, (htail q hq).2.1, (htail q hq).2.2.1⟩)
    hC (fun q hq => (htail q hq).2.2.2) hδ hδ1
  change (2 : ℚ) ≤ K * ∏ q ∈ L, β q at htwo
  rw [← hsplit] at htwo
  have htail0 : 0 ≤ ∏ q ∈ L.filter (fun q => q ∉ Q), β q := by
    apply Finset.prod_nonneg
    intro q hq
    exact zero_le_one.trans (hβ (hroot q (Finset.mem_filter.mp hq).1).1.one_lt)
  have hQ0 : 0 ≤ ∏ q ∈ Q, β q :=
    Finset.prod_nonneg fun q hq => zero_le_one.trans (hβ (hQ q hq))
  have hab := mul_le_mul hsmall_le htail_le htail0 hQ0
  have hh := htwo.trans (mul_le_mul_of_nonneg_left hab hK)
  exact (not_lt_of_ge hh) (mul_assoc K _ _ ▸ hnum)



end OMA.RepeatedSupport17.Tail

namespace OMA.RepeatedSupport17.Numerics

set_option maxRecDepth 8000 in
set_option maxHeartbeats 600000 in
private theorem finite_root_cover {F S C Q : Finset ℕ} {B d : ℕ}
    (hf : F ⊆ S) (hs : ∀ p ∈ S, p ∈ F ∨ d ≤ p)
    (small : ∀ i : Fin (B+1), let q := i.val; q.Prime → q ≠ 2 → q % 3 = 1 → q ∉ F →
       (∀ p ∈ (q+1).primeFactors, p ∈ insert 2 F ∨ d ≤ p) → q ∈ Q)
    (half : ∀ t ∈ C, let q := 2*t-1; q.Prime → q % 3 = 1 → q ∉ F → q ∈ Q)
    (q : ℕ) (hq : q.Prime) (h2 : q ≠ 2) (hm : q % 3 = 1) (hF : q ∉ S)
    (hpf : (q+1).primeFactors ⊆ insert 2 S) (nout : q ∉ Q) : B < q ∧ (q+1)/2 ∉ C := by
  have noF : q ∉ F := fun h => hF (hf h)
  constructor
  · by_contra! hb
    apply nout
    apply small ⟨q, by omega⟩ hq h2 hm noF
    intro p hp
    rcases Finset.mem_insert.mp (hpf hp) with rfl | hp'
    · exact Or.inl (Finset.mem_insert_self _ _)
    · exact (hs p hp').imp_left (fun ht => Finset.mem_insert_of_mem ht)
  · intro hi
    have odd := (hq.odd_of_ne_two h2)
    obtain ⟨k,hk⟩ := odd
    have he : 2*((q+1)/2)-1=q := by omega
    have hh := half _ hi
    dsimp only at hh
    rw [he] at hh
    exact nout (hh hq hm noF)


set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem fixed_support_impossible {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ ({7, 17, 173} : Finset ℕ) ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (ha : 10 ≤ padicValNat 2 n)
    (hu : ∀ p ∈ n.primeFactors, p % 3 = 2 → n.factorization p % 2 = 1 → p = 41) : False := by
  have w := OMA.RepeatedSupport17.bounds_with_exception hn hS ha (by decide) hu
  apply OMA.RepeatedSupport17.Tail.excluded ({7, 17, 173} : Finset ℕ) ({1, 2, 4, 7, 8, 14, 16, 17, 28, 32, 34, 49, 56, 64, 68, 98, 112, 119, 128, 136, 173, 196, 224, 238, 256, 272, 289, 343, 346, 392, 448, 476, 512, 544, 578, 686, 692, 784, 833, 896, 952, 1024, 1088, 1156, 1211, 1372, 1384, 1568, 1666, 1792, 1904} : Finset ℕ) ({13, 31, 67, 97, 127, 223, 271, 577, 691, 1087, 1567, 2311, 2767, 3331, 3583} : Finset ℕ) 31 (1/80)
    ((7/5)*(1025/1024)*(∏ z ∈ ({7, 17, 173} : Finset ℕ), (1+1/(z:ℚ)^2))) (by decide +kernel) (by decide)
  · decide +kernel
  · decide +kernel
  · apply finite_root_cover (F := ({7, 17, 173} : Finset ℕ)) (d := 5000) (Finset.Subset.rfl) (fun _ h => Or.inl h)
    · decide +kernel
    · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact w
end OMA.RepeatedSupport17.Numerics

namespace OMA.RepeatedSupport17
set_option maxRecDepth 8000 in
set_option maxHeartbeats 600000 in
theorem three_forces_even {n q : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hq : n.factorization q = 1)
    (hu : ∀ r ∈ n.primeFactors, r % 3 = 2 → n.factorization r % 2 = 1 → r = q)
    (h17 : 17 ∈ S) (ha : 18913 ∣ n) (hb : 184417 ∣ n)
    (hbig : 10 ≤ padicValNat 2 n) (hcount : S.card ≤ 3) : n.factorization 184417 % 2 = 0 := by
  obtain h | ⟨rfl,rfl⟩ := (three_support_alternatives hn hS hq hu h17 ha hb).2 hcount
  · exact h
  · exact (OMA.RepeatedSupport17.Numerics.fixed_support_impossible hn hS hbig hu).elim
end OMA.RepeatedSupport17

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H2_R1_H3_R1

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    n.factorization 3 = 1 → padicValNat 2 n % 8 = 4 →
    17 ∈ S → n.factorization 17 % 16 = 8 → 18913 ∣ n → 184417 ∣ n →
    (∃ q ∈ n.primeFactors, q % 3 = 2 ∧ q % 9 ≠ 8 ∧ n.factorization q = 1 ∧
      (∀ r ∈ n.primeFactors, r % 3 = 2 → n.factorization r % 2 = 1 → r = q)) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    (3 ∣ padicValNat 2 n → 241 ∣ n ∧ (241 ∈ S ∨ 11 ∈ S)) →
    (S = {7,17,184417} ∨ S = {17,18913,184417}) →
    n.factorization 184417 % 2 = 0 → padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    n.factorization 3 = 1 → padicValNat 2 n % 8 = 4 →
    17 ∈ S → n.factorization 17 % 16 = 8 → 18913 ∣ n → 184417 ∣ n →
    (∃ q ∈ n.primeFactors, q % 3 = 2 ∧ q % 9 ≠ 8 ∧ n.factorization q = 1 ∧
      (∀ r ∈ n.primeFactors, r % 3 = 2 → n.factorization r % 2 = 1 → r = q)) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    (3 ∣ padicValNat 2 n → 241 ∣ n ∧ (241 ∈ S ∨ 11 ∈ S)) →
    4 ≤ S.card → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H2_R1.H3 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max 9 (max A B), ?_⟩
  intro n hn S hS hc hbad h3 h2 hqall hs hqr h72 h8 h17 hev h241 h16 ha hb
  obtain ⟨q, hp, hmod3, hmod9, hqe, hu, _⟩ := hqall
  have witness : ∃ q ∈ n.primeFactors, q % 3 = 2 ∧ q % 9 ≠ 8 ∧ n.factorization q = 1 ∧
      (∀ r ∈ n.primeFactors, r % 3 = 2 → n.factorization r % 2 = 1 → r = q) :=
    ⟨q,hp,hmod3,hmod9,hqe,hu⟩
  by_cases small : padicValNat 2 n ≤ 9
  · exact small.trans (Nat.le_max_left ..)
  by_cases many : 4 ≤ S.card
  · exact (hB n hn S hS h3 h8 h17 h16 ha hb witness hs h241 many).trans
      ((Nat.le_max_right A B).trans (Nat.le_max_right ..))
  have hrem := OMA.RepeatedSupport17.three_forces_even hn hS hqe hu h17 ha hb (by omega) (by omega)
  have h184 : 184417 ∈ S := by
    have hp : Nat.Prime 184417 := by norm_num
    have hpos := hp.factorization_pos_of_dvd hn.2.ne' hb
    exact (hS 184417).mpr ⟨hp, by decide, (hp.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩
  have halts := (OMA.RepeatedSupport17.support_choices hn hS hqe hu ha hb).1
  have hset : S = {7,17,184417} ∨ S = {17,18913,184417} := by
    rcases halts with h7 | h189
    · left; symm; apply Finset.eq_of_subset_of_card_le
      · simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using And.intro h7 (And.intro h17 h184)
      · have hcard : ({7,17,184417} : Finset ℕ).card = 3 := by decide
        omega
    · right; symm; apply Finset.eq_of_subset_of_card_le
      · simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using And.intro h17 (And.intro h189 h184)
      · have hcard : ({17,18913,184417} : Finset ℕ).card = 3 := by decide
        omega
  exact (hA n hn S hS h3 h8 h17 h16 ha hb witness hs h241 hset hrem).trans
    ((Nat.le_max_left A B).trans (Nat.le_max_right ..))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H2_R1_H3_R1
