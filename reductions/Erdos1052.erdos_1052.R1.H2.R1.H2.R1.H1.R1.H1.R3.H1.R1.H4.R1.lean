import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H1_R1
import Mathlib.NumberTheory.Multiplicity

/-! Support and divisibility cuts for the large 65537 exponent branch. -/

namespace Erdos1052H4Closure

open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H1_R1

lemma no_square_below_kernel {n p : ℕ} {S : Finset ℕ}
    (hS : ∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n)
    (hsize : ∀ r ∈ S, S.card+3 ≤ r)
    (hbudget : (∏ z ∈ S, (((z : ℚ)+1)/((z : ℚ)-2-(S.card : ℚ)))) ≤ 2101/2097)
    (hp : p.Prime) (hp2 : p ≠ 2) (hpl : p < 2100) : ¬ p^2 ∣ n := by
  intro h
  exact (not_le_of_gt hpl) (lower_kernel hsize hbudget ((hS p).mpr ⟨hp,hp2,h⟩))

lemma exponent_one_of_present_small {n p : ℕ} (hn : n ≠ 0)
    (hp : p.Prime) (hpn : p ∣ n) (hsq : ¬ p^2 ∣ n) : n.factorization p = 1 := by
  have hpos := hp.factorization_pos_of_dvd hn hpn
  have hhi : ¬ 2 ≤ n.factorization p := fun h => hsq ((hp.pow_dvd_iff_le_factorization hn).mpr h)
  omega

lemma absent_if_squarefree_succ_forbidden {n p d : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n) (hp : p.Prime) (hq : Nat.Coprime d 2)
    (hsq : ¬ p^2 ∣ n) (hpd : d ∣ p+1) (hdn : ¬ d∣n) : ¬ p∣n := by
  intro hpn
  have he := exponent_one_of_present_small h.2.ne' hp hpn hsq
  exact hdn (component h hp hpn hq (by simpa [he, Nat.add_comm] using hpd))

lemma from_repeated_component {n p q k : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n)
    (hp : p ∈ S) (hq : Nat.Coprime q 2) (hfk : q ∣ p^k+1)
    (hm : n.factorization p % (2*k) = k) : q∣n := by
  obtain ⟨hpp, _, hsq⟩ := (hS p).mp hp
  have hpn : p∣n := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hsq
  exact component h hpp hpn hq (by
    simpa only [Nat.add_comm 1] using lift_residue hfk hm)

lemma repeated_even_of_three {n p : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n)
    (hsize : ∀ r ∈ S, S.card+3 ≤ r)
    (hbudget : (∏ z ∈ S, (((z : ℚ)+1)/((z : ℚ)-2-(S.card : ℚ)))) ≤ 2101/2097)
    (h5 : 5∣n) (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    (hpn : p∣n) (h3p : 3 ∣ p+1) : p ∈ S ∧ Even (n.factorization p) := by
  have nosq3 : ¬ (3 : ℕ)^2∣n :=
    no_square_below_kernel hS hsize hbudget (by norm_num) (by decide) (by decide)
  have nosq5 : ¬ (5 : ℕ)^2∣n :=
    no_square_below_kernel hS hsize hbudget (by norm_num) (by decide) (by decide)
  have h5e := exponent_one_of_present_small h.2.ne' (by norm_num : Nat.Prime 5) h5 nosq5
  have h5m : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num,h5,h.2.ne'⟩
  have hfrom : 3 ∣ 5 ^ n.factorization 5 + 1 := by rw [h5e]; decide
  have he := even_of_collision h hp hpn (by decide : Odd 3) nosq3 h5m hfrom hp5 h3p
  exact ⟨(hS p).mpr ⟨hp,hp2,square_of_positive_even h hp hpn he⟩,he⟩

lemma forbid_70657_auxiliary_residues {n : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n)
    (hsize : ∀ r ∈ S, S.card+3 ≤ r)
    (hbudget : (∏ z ∈ S, (((z : ℚ)+1)/((z : ℚ)-2-(S.card : ℚ)))) ≤ 2101/2097)
    (hlow : ∀ q : ℕ, q.Prime → q∣n → q<152 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31)
    (h70 : 70657∈S) (he : Even (n.factorization 70657)) :
    n.factorization 70657 % 64 = 32 ∨ 128∣n.factorization 70657 := by
  have absent (q : ℕ) (hq : q.Prime) (hqsmall : q<152)
      (hb : ¬ (q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31)) : ¬ q∣n :=
    fun hn => hb (hlow q hq hn hqsmall)
  have no17 := absent 17 (by norm_num) (by decide) (by decide)
  have no41 := absent 41 (by norm_num) (by decide) (by decide)
  have no43 := absent 43 (by norm_num) (by decide) (by decide)
  have no49 : ¬ (49 : ℕ)∣n :=
    no_square_below_kernel hS hsize hbudget (by norm_num : Nat.Prime 7)
      (by decide) (by decide)
  have no1861 : ¬ (1861 : ℕ)∣n := absent_if_squarefree_succ_forbidden
    h (by norm_num) (by decide) (no_square_below_kernel hS hsize hbudget
      (by norm_num : Nat.Prime 1861) (by decide) (by decide)) (by decide) no49
  have no577 : ¬ (577 : ℕ)∣n := absent_if_squarefree_succ_forbidden
    h (by norm_num) (by decide) (no_square_below_kernel hS hsize hbudget
      (by norm_num : Nat.Prime 577) (by decide) (by decide)) (by decide) no17
  have no257 : ¬ (257 : ℕ)∣n := absent_if_squarefree_succ_forbidden
    h (by norm_num) (by decide) (no_square_below_kernel hS hsize hbudget
      (by norm_num : Nat.Prime 257) (by decide) (by decide)) (by decide) no43
  have exclude {q k : ℕ} (hc : Nat.Coprime q 2) (hf : q∣70657^k+1)
      (hn : ¬ q∣n) : n.factorization 70657 % (2*k) ≠ k :=
    fun hh => hn (from_repeated_component h hS h70 hc hf hh)
  have h2 := exclude (q := 1861) (k := 2) (by decide) (modfactor (by reduce_mod_char)) no1861
  have h4 := exclude (q := 41) (k := 4) (by decide) (modfactor (by reduce_mod_char)) no41
  have h8 := exclude (q := 17) (k := 8) (by decide) (modfactor (by reduce_mod_char)) no17
  have h16 := exclude (q := 577) (k := 16) (by decide) (modfactor (by reduce_mod_char)) no577
  have h64 := exclude (q := 257) (k := 64) (by decide) (modfactor (by reduce_mod_char)) no257
  rw [Nat.even_iff] at he
  clear h hS hsize hbudget hlow h70 absent exclude no17 no41 no43 no49 no1861 no577 no257
  omega

lemma force_member_by_missing_succ {n p d k : ℕ} {S : Finset ℕ}
    (hforce : ∀ p d : ℕ, p.Prime → p ≠ 2 → p ∣ 65537^n.factorization 65537+1 →
      Nat.Coprime d 2 → d ∣ p+1 → ¬ d∣n → p∈S ∧ Even (n.factorization p))
    (he : n.factorization 65537 % (2*k) = k)
    (hp : p.Prime) (hp2 : p≠2) (hf : p ∣ 65537^k+1)
    (hc : Nat.Coprime d 2) (hsucc : d ∣ p+1) (hn : ¬ d∣n) :
    p∈S ∧ Even (n.factorization p) :=
  hforce p d hp hp2 (lift_residue hf he) hc hsucc hn

lemma absent_in_low_list {n q : ℕ}
    (hlist : ∀ p : ℕ, p.Prime → p∣n → p<152 →
      p=2 ∨ p=3 ∨ p=5 ∨ p=7 ∨ p=19 ∨ p=31)
    (hq : q.Prime) (hl : q<152)
    (hn : ¬ (q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31)) : ¬ q∣n :=
  fun h => hn (hlist q hq h hl)

lemma forced_70657 {n : ℕ} {S : Finset ℕ}
    (hforce : ∀ p d : ℕ, p.Prime → p ≠ 2 → p ∣ 65537^n.factorization 65537+1 →
      Nat.Coprime d 2 → d ∣ p+1 → ¬ d∣n → p∈S ∧ Even (n.factorization p))
    (hlist : ∀ p : ℕ, p.Prime → p∣n → p<152 →
      p=2 ∨ p=3 ∨ p=5 ∨ p=7 ∨ p=19 ∨ p=31)
    (he : n.factorization 65537 % 1024 = 512) :
    70657∈S ∧ Even (n.factorization 70657) :=
  force_member_by_missing_succ (k := 512) (d := 103) hforce he
    (by norm_num) (by decide) (modfactor (by reduce_mod_char)) (by decide) (by decide)
    (absent_in_low_list hlist (by norm_num) (by decide) (by decide))

lemma forced_4513793 {n : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n)
    (hsize : ∀ r ∈ S, S.card+3 ≤ r)
    (hbudget : (∏ z ∈ S, (((z : ℚ)+1)/((z : ℚ)-2-(S.card : ℚ)))) ≤ 2101/2097)
    (h5 : 5∣n) (hF : 65537∈S) (he : n.factorization 65537 % 8192 = 4096) :
    4513793∈S := by
  have hpd : (4513793 : ℕ)∣n := from_repeated_component (k := 4096) h hS hF
    (by decide) (modfactor (by reduce_mod_char)) he
  exact (repeated_even_of_three h hS hsize hbudget h5 (by norm_num) (by decide)
    (by decide) hpd (by decide)).1

lemma forced_3604481 {n : ℕ} {S : Finset ℕ}
    (hS : ∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n)
    (hsize : ∀ r ∈ S, S.card+3 ≤ r)
    (hbudget : (∏ z ∈ S, (((z : ℚ)+1)/((z : ℚ)-2-(S.card : ℚ)))) ≤ 2101/2097)
    (hforce : ∀ p d : ℕ, p.Prime → p ≠ 2 → p ∣ 65537^n.factorization 65537+1 →
      Nat.Coprime d 2 → d ∣ p+1 → ¬ d∣n → p∈S ∧ Even (n.factorization p))
    (he : n.factorization 65537 % 65536 = 32768) :
    3604481∈S := by
  have h9 : ¬ (9 : ℕ)∣n := no_square_below_kernel hS hsize hbudget
    (by norm_num : Nat.Prime 3) (by decide) (by decide)
  exact (force_member_by_missing_succ (k := 32768) (d := 9) hforce he
    (by norm_num) (by decide) (modfactor (by reduce_mod_char)) (by decide) (by decide) h9).1

lemma forced_786433 {n : ℕ} {S : Finset ℕ}
    (hforce : ∀ p d : ℕ, p.Prime → p ≠ 2 → p ∣ 65537^n.factorization 65537+1 →
      Nat.Coprime d 2 → d ∣ p+1 → ¬ d∣n → p∈S ∧ Even (n.factorization p))
    (hlist : ∀ p : ℕ, p.Prime → p∣n → p<152 →
      p=2 ∨ p=3 ∨ p=5 ∨ p=7 ∨ p=19 ∨ p=31)
    (he : n.factorization 65537 % 262144 = 131072) :
    786433∈S := by
  exact (force_member_by_missing_succ (k := 131072) (d := 11) hforce he
    (by norm_num) (by decide) (modfactor (by reduce_mod_char)) (by decide) (by decide)
    (absent_in_low_list hlist (by norm_num) (by decide) (by decide))).1

lemma forced_13313_279553 {n : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n)
    (hsize : ∀ r ∈ S, S.card+3 ≤ r)
    (hbudget : (∏ z ∈ S, (((z : ℚ)+1)/((z : ℚ)-2-(S.card : ℚ)))) ≤ 2101/2097)
    (h5 : 5∣n) (hF : 65537∈S)
    (hforce : ∀ p d : ℕ, p.Prime → p ≠ 2 → p ∣ 65537^n.factorization 65537+1 →
      Nat.Coprime d 2 → d ∣ p+1 → ¬ d∣n → p∈S ∧ Even (n.factorization p))
    (hlist : ∀ p : ℕ, p.Prime → p∣n → p<152 →
      p=2 ∨ p=3 ∨ p=5 ∨ p=7 ∨ p=19 ∨ p=31)
    (he : n.factorization 65537 % 13312 = 6656) :
    13313∈S ∧ 279553∈S := by
  have hp13 : (13313 : ℕ)∣n := from_repeated_component (k := 6656) h hS hF
    (by decide) (modfactor (by reduce_mod_char)) he
  refine ⟨(repeated_even_of_three h hS hsize hbudget h5 (by norm_num)
    (by decide) (by decide) hp13 (by decide)).1, ?_⟩
  exact (force_member_by_missing_succ (k := 6656) (d := 11) hforce he
    (by norm_num) (by decide) (modfactor (by reduce_mod_char)) (by decide) (by decide)
    (absent_in_low_list hlist (by norm_num) (by decide) (by decide))).1


end Erdos1052H4Closure

namespace Erdos1052H4Cardinal

/-- A subset can use weights evaluated at any lower bound on the full cardinality. -/
theorem subprod_budget_at {T S : Finset ℕ} {c : ℕ} (hTS : T ⊆ S) (hc : c ≤ S.card)
    (hdom : ∀ p ∈ S, S.card + 3 ≤ p)
    (hcap : (∏ p ∈ S, ((p : ℚ) + 1) / ((p : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) :
    (∏ p ∈ T, ((p : ℚ) + 1) / ((p : ℚ) - 2 - (c : ℚ))) ≤ 2101 / 2097 := by
  let wt := fun p : ℕ => ((p : ℚ) + 1) / ((p : ℚ) - 2 - (c : ℚ))
  let ws := fun p : ℕ => ((p : ℚ) + 1) / ((p : ℚ) - 2 - (S.card : ℚ))
  have hcq : (c : ℚ) ≤ S.card := by exact_mod_cast hc
  have hden {p : ℕ} (hp : p ∈ S) : 0 < (p : ℚ) - 2 - (S.card : ℚ) := by
    have hle : (S.card : ℚ) + 3 ≤ p := by exact_mod_cast hdom p hp
    linarith only [hle]
  have hmono : ∀ p ∈ T, wt p ≤ ws p := by
    intro p hp
    exact div_le_div_of_nonneg_left (by positivity) (hden (hTS hp)) (by linarith only [hcq])
  have hone : ∀ p ∈ S, 1 ≤ ws p := by
    intro p hp
    apply (le_div_iff₀ (hden hp)).2
    have hz : (0 : ℚ) ≤ (S.card : ℚ) := by positivity
    linarith only [hz]
  calc
    ∏ p ∈ T, wt p ≤ ∏ p ∈ T, ws p := Finset.prod_le_prod (fun p hp => by
      have hh := hden (hTS hp)
      exact div_nonneg (by positivity) (by linarith only [hh, hcq])) hmono
    _ ≤ ∏ p ∈ S, ws p := Finset.prod_le_prod_of_subset_of_one_le hTS
      (fun p hp => zero_le_one.trans (hone p (hTS hp))) (fun p hp _ => hone p hp)
    _ ≤ _ := hcap

/-- Cleared-denominator version of the budget at a single member. -/
theorem cardinal_linear_at_member {S : Finset ℕ} {p : ℕ} (hp : p ∈ S)
    (hdom : ∀ p ∈ S, S.card + 3 ≤ p)
    (hcap : (∏ p ∈ S, ((p : ℚ) + 1) / ((p : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) :
    2101 * S.card + 6299 ≤ 4 * p := by
  have h := subprod_budget_at (Finset.singleton_subset_iff.mpr hp) le_rfl hdom hcap
  rw [Finset.prod_singleton] at h
  have hpq : (S.card : ℚ) + 3 ≤ p := by exact_mod_cast hdom p hp
  have hm := (div_le_iff₀ (by linarith only [hpq] : 0 < (p : ℚ) - 2 - (S.card : ℚ))).1 h
  have hl : 2101 * (S.card : ℚ) + 6299 ≤ 4 * (p : ℚ) := by linarith only [hm]
  exact_mod_cast hl

theorem cardinal_le_121 {S : Finset ℕ} (hF : 65537 ∈ S)
    (hdom : ∀ p ∈ S, S.card + 3 ≤ p)
    (hcap : (∏ p ∈ S, ((p : ℚ) + 1) / ((p : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) :
    S.card ≤ 121 := by
  have h := cardinal_linear_at_member hF hdom hcap
  omega

/-- A pair whose cutoff weights exceed the budget bounds the full cardinality. -/
theorem cardinal_lt_of_pair {S : Finset ℕ} {p q c : ℕ}
    (hp : p ∈ S) (hq : q ∈ S) (hne : p ≠ q)
    (hdom : ∀ p ∈ S, S.card + 3 ≤ p)
    (hcap : (∏ p ∈ S, ((p : ℚ) + 1) / ((p : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hgap : (2101 : ℚ) / 2097 <
      (((p : ℚ) + 1) / ((p : ℚ) - 2 - (c : ℚ))) *
      (((q : ℚ) + 1) / ((q : ℚ) - 2 - (c : ℚ)))) :
    S.card < c := by
  by_contra! hc
  have hpair : ({p, q} : Finset ℕ) ⊆ S :=
    Finset.insert_subset hp (Finset.singleton_subset_iff.mpr hq)
  have h := subprod_budget_at hpair hc hdom hcap
  rw [Finset.prod_pair hne] at h
  exact (not_le_of_gt hgap) h

theorem cardinal_le_61 {S : Finset ℕ} (hF : 65537 ∈ S) (h70657 : 70657 ∈ S)
    (hdom : ∀ p ∈ S, S.card + 3 ≤ p)
    (hcap : (∏ p ∈ S, ((p : ℚ) + 1) / ((p : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) :
    S.card ≤ 61 := by
  have h := cardinal_lt_of_pair (c := 62) hF h70657 (by decide) hdom hcap (by norm_num)
  omega

end Erdos1052H4Cardinal

namespace Erdos1052H4Cardinal

theorem cardinal_le_119_of_4513793 {S : Finset ℕ}
    (hF : 65537 ∈ S) (h4513793 : 4513793 ∈ S)
    (hdom : ∀ p ∈ S, S.card + 3 ≤ p)
    (hcap : (∏ p ∈ S, ((p : ℚ) + 1) / ((p : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) :
    S.card ≤ 119 := by
  have h := cardinal_lt_of_pair (c := 120) hF h4513793 (by decide) hdom hcap (by norm_num)
  omega

theorem cardinal_le_119_of_3604481 {S : Finset ℕ}
    (hF : 65537 ∈ S) (h3604481 : 3604481 ∈ S)
    (hdom : ∀ p ∈ S, S.card + 3 ≤ p)
    (hcap : (∏ p ∈ S, ((p : ℚ) + 1) / ((p : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) :
    S.card ≤ 119 := by
  have h := cardinal_lt_of_pair (c := 120) hF h3604481 (by decide) hdom hcap (by norm_num)
  omega

theorem cardinal_le_112_of_786433 {S : Finset ℕ}
    (hF : 65537 ∈ S) (h786433 : 786433 ∈ S)
    (hdom : ∀ p ∈ S, S.card + 3 ≤ p)
    (hcap : (∏ p ∈ S, ((p : ℚ) + 1) / ((p : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) :
    S.card ≤ 112 := by
  have h := cardinal_lt_of_pair (c := 113) hF h786433 (by decide) hdom hcap (by norm_num)
  omega

theorem cardinal_le_14_of_70657_13313_279553 {S : Finset ℕ}
    (hF : 65537 ∈ S) (h70657 : 70657 ∈ S) (h13313 : 13313 ∈ S) (h279553 : 279553 ∈ S)
    (hdom : ∀ p ∈ S, S.card + 3 ≤ p)
    (hcap : (∏ p ∈ S, ((p : ℚ) + 1) / ((p : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) :
    S.card ≤ 14 := by
  by_contra! hc
  have hsub : ({65537, 70657, 13313, 279553} : Finset ℕ) ⊆ S := by
    simp [Finset.insert_subset_iff, hF, h70657, h13313, h279553]
  have h := subprod_budget_at hsub (show 15 ≤ S.card by omega) hdom hcap
  norm_num [Finset.prod_insert] at h

end Erdos1052H4Cardinal



namespace Erdos1052H4Seeds

open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H1_R1
open Erdos1052H4Closure Erdos1052H4Cardinal

lemma seed_divisor {n d : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (ha : 0 < padicValNat 2 n) (hcop : Nat.Coprime d 2)
    (hd : d ∣ 2^padicValNat 2 n+1) : d∣n := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2n : 2∣n := by
    simpa using (padicValNat_dvd_iff_le h.2.ne').mpr (show 1≤padicValNat 2 n by omega)
  exact component h Nat.prime_two h2n hcop (by
    rw [Nat.factorization_def n Nat.prime_two, Nat.add_comm 1]; exact hd)

lemma no_seed_3_7 {n : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (hsize : ∀ z ∈ S, S.card+3≤z)
    (hbudget : (∏ z ∈ S, (((z : ℚ)+1)/((z : ℚ)-2-(S.card : ℚ)))) ≤ 2101/2097)
    (hlist : ∀ p : ℕ, p.Prime → p∣n → p<152 → p=2 ∨ p=3 ∨ p=5 ∨ p=7 ∨ p=19 ∨ p=31)
    (ha32 : padicValNat 2 n%32=16) :
    (¬ 3∣padicValNat 2 n) ∧ (¬ 7∣padicValNat 2 n) := by
  have no97 := absent_in_low_list hlist (by norm_num : Nat.Prime 97) (by decide) (by decide)
  have no193 : ¬ (193 : ℕ)∣n := absent_if_squarefree_succ_forbidden
    h (by norm_num) (by decide) (no_square_below_kernel hS hsize hbudget
      (by norm_num : Nat.Prime 193) (by decide) (by decide)) (by decide) no97
  have no9 : ¬ (9 : ℕ)∣n := no_square_below_kernel hS hsize hbudget
    (by norm_num : Nat.Prime 3) (by decide) (by decide)
  have no449 : ¬ (449 : ℕ)∣n := absent_if_squarefree_succ_forbidden
    h (by norm_num) (by decide) (no_square_below_kernel hS hsize hbudget
      (by norm_num : Nat.Prime 449) (by decide) (by decide)) (by decide) no9
  constructor
  · intro ha3
    have hr : padicValNat 2 n%96=48 := by omega
    exact no193 (seed_divisor h (by omega) (by decide)
      (lift_residue (d:=48) (modfactor (by reduce_mod_char)) hr))
  · intro ha7
    have hr : padicValNat 2 n%224=112 := by omega
    exact no449 (seed_divisor h (by omega) (by decide)
      (lift_residue (d:=112) (modfactor (by reduce_mod_char)) hr))

lemma prime_mod_three_two (D : ℕ) (h : D%3=2) :
    ∃ p, p.Prime ∧ p∣D ∧ p%3=2 := by
  revert h
  refine Nat.recOnMul (motive := fun x => x%3=2 → ∃ p, p.Prime ∧ p∣x ∧ p%3=2)
    (by intro h; omega) (by intro h; omega) ?_ ?_ D
  · intro p hp hr
    exact ⟨p,hp,dvd_rfl,hr⟩
  · intro x y hx hy hr
    by_cases he : x%3=2
    · obtain ⟨p,hp,hpd,hpm⟩ := hx he
      exact ⟨p,hp,dvd_mul_of_dvd_left hpd y,hpm⟩
    · by_cases hf : y%3=2
      · obtain ⟨p,hp,hpd,hpm⟩ := hy hf
        exact ⟨p,hp,dvd_mul_of_dvd_right hpd x,hpm⟩
      · have hxm : x%3=0 ∨ x%3=1 := by omega
        have hym : y%3=0 ∨ y%3=1 := by omega
        rw [Nat.mul_mod x y 3] at hr
        rcases hxm with hxm|hxm <;> rcases hym with hym|hym <;> simp [hxm,hym] at hr

lemma seed_mod_eq_two {a m k : ℕ} (h : 2^k ≡ 1 [MOD m]) (hk : k∣a) :
    2^a+1 ≡ 2 [MOD m] := by
  obtain ⟨b,rfl⟩ := hk
  rw [pow_mul]
  have hp : (2^k)^b ≡ 1 [MOD m] := by simpa using h.pow b
  exact hp.add_right 1

lemma seed_square_absent {p a k : ℕ} (hp : p.Prime) (hpo : Odd p)
    (hbase : p∣2^k+1) (hbase2 : ¬ p^2∣2^k+1) (hr : a%(2*k)=k)
    (hna : ¬p∣a) : ¬ p^2∣2^a+1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  let b := a/(2*k)
  have hdiv := Nat.mod_add_div a (2*k)
  rw [hr] at hdiv
  have heq : a=k*(2*b+1) := by
    dsimp [b]
    nlinarith only [hdiv]
  have hbo : Odd (2*b+1) := ⟨b,rfl⟩
  have hbnd : ¬p∣(2*b+1) := fun hd => hna (heq ▸ dvd_mul_of_dvd_right hd k)
  have hnd : ¬p∣2^k := by
    intro h
    apply hp.ne_one
    exact Nat.dvd_one.mp (by simpa using Nat.dvd_sub hbase h)
  have hB0 : 2^k+1≠0 := by positivity
  have hv1 : 1≤padicValNat p (2^k+1) :=
    (padicValNat_dvd_iff_le hB0).mp (by simpa using hbase)
  have hv2 : ¬2≤padicValNat p (2^k+1) := fun h =>
    hbase2 ((padicValNat_dvd_iff_le hB0).mpr h)
  have hval : padicValNat p (2^k+1)=1 := by omega
  have hb0 : 2*b+1≠0 := by omega
  have hnval : padicValNat p (2*b+1)=0 := by
    have hnot : ¬ 1≤padicValNat p (2*b+1) := fun h =>
      hbnd (by simpa using (padicValNat_dvd_iff_le hb0).mpr h)
    omega
  have hlte := padicValNat.pow_add_pow hpo (x := 2^k) (y := 1) hbase hnd hbo
  rw [one_pow, hval, hnval, Nat.add_zero] at hlte
  intro hsq
  rw [heq, pow_mul] at hsq
  have hpos : (2^k)^(2*b+1)+1≠0 := by positivity
  have hhi := (padicValNat_dvd_iff_le hpos).mp hsq
  omega

lemma seed_repeat_if_missing_succ {n p d : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ z, z∈S ↔ z.Prime ∧ z≠2 ∧ z^2∣n)
    (ha : 0 < padicValNat 2 n) (hp : p.Prime) (hp2 : p≠2)
    (hc : Nat.Coprime p 2) (hf : p∣2^padicValNat 2 n+1)
    (hdc : Nat.Coprime d 2) (hds : d∣p+1) (hdn : ¬d∣n) : p∈S := by
  have hpn := seed_divisor h ha hc hf
  have he := even_of_missing h hp hpn hdc hds hdn
  exact (hS p).mpr ⟨hp,hp2,square_of_positive_even h hp hpn he⟩

lemma seed_mod_three_impossible {n D : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (hsize : ∀ z ∈ S, S.card+3≤z)
    (hbudget : (∏ z ∈ S, (((z : ℚ)+1)/((z : ℚ)-2-(S.card : ℚ)))) ≤ 2101/2097)
    (h5 : 5∣n) (hS2 : S={65537,2753}) (hDn : D∣n) (hD3 : D%3=2)
    (hD2 : ¬2∣D) (hD5 : ¬5∣D) (hDF : ¬65537∣D) (hD27 : ¬2753∣D) : False := by
  obtain ⟨p,hp,hpd,hpm⟩ := prime_mod_three_two D hD3
  have hp2 : p≠2 := fun hp0 => hD2 (hp0 ▸ hpd)
  have hp5 : p≠5 := fun hp0 => hD5 (hp0 ▸ hpd)
  have hpS := (repeated_even_of_three h hS hsize hbudget h5 hp hp2 hp5 (hpd.trans hDn)
    (by omega)).1
  rw [hS2] at hpS
  simp only [mem_insert,mem_singleton] at hpS
  exact hpS.elim (fun e => hDF (e ▸ hpd)) (fun e => hD27 (e ▸ hpd))

lemma prime_seed_aux : Nat.Prime 2044886627599 := by
  apply prime_of_cert _ 6 [2,3,211,1103,1464401] (by decide)
  intro p hp
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl <;> norm_num

lemma prime_seed_big : Nat.Prime 654471389407226137454356677313 := by
  apply lucas_primality _ (11 : ZMod 654471389407226137454356677313)
  · reduce_mod_char
  · intro q hq hd
    have hf : (654471389407226137454356677313 : ℕ)-1=2^6*3*331*1499*51263*65537*2044886627599 := by decide
    rw [hf] at hd
    simp only [hq.dvd_mul] at hd
    obtain ((((((hd|hd)|hd)|hd)|hd)|hd)|hd) := hd
    · have he := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hd)
      subst q
      reduce_mod_char
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp hd
      subst q
      reduce_mod_char
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 331)).mp hd
      subst q
      reduce_mod_char
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 1499)).mp hd
      subst q
      reduce_mod_char
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 51263)).mp hd
      subst q
      reduce_mod_char
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 65537)).mp hd
      subst q
      reduce_mod_char
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hq prime_seed_aux).mp hd
      subst q
      reduce_mod_char
      decide

lemma seed_2753_not_sq : ¬ (2753 : ℕ)^2∣2^688+1 := by
  intro h
  change (7579009 : ℕ)∣2^688+1 at h
  have hz : ((2^688+1 : ℕ) : ZMod 7579009)=0 := by
    rw [ZMod.natCast_eq_zero_iff]
    exact h
  push_cast at hz
  have hn : (2 : ZMod 7579009)^688+1≠0 := by
    reduce_mod_char
    decide
  exact hn hz

lemma seed_residue_65537 {a : ℕ} (ha : a%32=16) (hd : 65537∣a) :
    a%2097184=1048592 := by
  obtain ⟨b,rfl⟩ := hd
  rw [Nat.mul_mod] at ha
  have hb : b%32=16 := by norm_num at ha; simpa using ha
  rw [show (2097184 : ℕ)=65537*32 by decide,Nat.mul_mod_mul_left,hb]

set_option maxHeartbeats 1000000 in
lemma no_seed_43 {n : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (hsize : ∀ z ∈ S, S.card+3≤z)
    (hbudget : (∏ z ∈ S, (((z : ℚ)+1)/((z : ℚ)-2-(S.card : ℚ)))) ≤ 2101/2097)
    (hlist : ∀ p : ℕ, p.Prime → p∣n → p<152 → p=2 ∨ p=3 ∨ p=5 ∨ p=7 ∨ p=19 ∨ p=31)
    (h5 : 5∣n) (hF : 65537∈S) (ha32 : padicValNat 2 n%32=16) :
    ¬ 43∣padicValNat 2 n := by
  intro h43
  let a := padicValNat 2 n
  have ha0 : 0<a := by omega
  have ha4 : 4∣a := by omega
  have ha2 : 2∣a := by omega
  have hr43 : a%1376=688 := by omega
  have no17 := absent_in_low_list hlist (by norm_num : Nat.Prime 17) (by decide) (by decide)
  have no11 := absent_in_low_list hlist (by norm_num : Nat.Prime 11) (by decide) (by decide)
  have h27base : (2753 : ℕ)∣2^688+1 := modfactor (by reduce_mod_char)
  have h27div : (2753 : ℕ)∣2^a+1 := lift_residue h27base hr43
  have h27 : 2753∈S := seed_repeat_if_missing_succ (d:=17) h hS ha0
    (by norm_num) (by decide) (by decide) h27div (by decide) (by decide) no17
  have hcard := cardinal_lt_of_pair (c:=3) hF h27 (by decide) hsize hbudget (by norm_num)
  have hsub : ({65537,2753}:Finset ℕ) ⊆ S :=
    insert_subset hF (singleton_subset_iff.mpr h27)
  have hS2 : S={65537,2753} :=
    (eq_of_subset_of_card_le hsub (show S.card≤({65537,2753}:Finset ℕ).card by
      have hc : ({65537,2753}:Finset ℕ).card=2 := by decide
      omega)).symm
  have hn27 : ¬ 2753∣a := by
    intro h27a
    have hr : a%88096=44048 := by omega
    have hbase : (59522238593 : ℕ)∣2^44048+1 := modfactor (by reduce_mod_char)
    have hd := seed_divisor h ha0 (by decide : Nat.Coprime 59522238593 2) (lift_residue hbase hr)
    exact seed_mod_three_impossible h hS hsize hbudget h5 hS2 hd
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hnF : ¬ 65537∣a := by
    intro hFa
    have hr := seed_residue_65537 ha32 hFa
    have hbase : (654471389407226137454356677313 : ℕ)∣2^1048592+1 :=
      modfactor (by reduce_mod_char)
    have hbig := seed_repeat_if_missing_succ (d:=11) h hS ha0
      prime_seed_big (by decide) (by decide) (lift_residue hbase hr)
      (by decide) (by decide) no11
    rw [hS2] at hbig
    norm_num at hbig
  have hFsq : ¬ (65537 : ℕ)^2∣2^a+1 := seed_square_absent
    (by norm_num) (by decide) (k:=16) (by decide) (by decide) ha32 hnF
  have h27sq : ¬ (2753 : ℕ)^2∣2^a+1 := seed_square_absent
    (by norm_num) (by decide) h27base seed_2753_not_sq hr43 hn27
  have hFdiv : (65537 : ℕ)∣2^a+1 := lift_residue (d:=16) (by decide) ha32
  have hpair : (65537*2753 : ℕ)∣2^a+1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) hFdiv h27div
  obtain ⟨D,hD⟩ := hpair
  have hDseed : D∣2^a+1 := ⟨65537*2753,by rw [hD,Nat.mul_comm]⟩
  have hseed2 : ¬2∣2^a+1 := by
    intro hT
    have h1 := Nat.dvd_sub hT (dvd_pow_self 2 ha0.ne')
    exact (by decide : ¬(2:ℕ)∣1) (by simpa using h1)
  have hD2 : ¬2∣D := fun h => hseed2 (h.trans hDseed)
  have hDc : D.Coprime 2 := Nat.coprime_two_right.mpr
    (Nat.not_even_iff_odd.mp (fun he => hD2 (even_iff_two_dvd.mp he)))
  have hDn := seed_divisor h ha0 hDc hDseed
  have hm5 := seed_mod_eq_two (m:=5) (k:=4) (by decide) ha4
  have hD5 : ¬5∣D := by
    intro hd
    have h0 := Nat.mod_eq_zero_of_dvd (hd.trans hDseed)
    change (2^a+1)%5=2%5 at hm5
    rw [h0] at hm5
    norm_num at hm5
  have hm3 := seed_mod_eq_two (m:=3) (k:=2) (by decide) ha2
  change (2^a+1)%3=2%3 at hm3
  rw [hD,Nat.mul_mod] at hm3
  have hD3 : D%3=2 := by norm_num at hm3; exact hm3
  have hDF : ¬65537∣D := by
    intro hd
    apply hFsq
    rw [hD,Nat.mul_assoc,pow_two]
    exact Nat.mul_dvd_mul dvd_rfl (dvd_mul_of_dvd_right hd 2753)
  have hD27 : ¬2753∣D := by
    intro hd
    apply h27sq
    rw [hD,Nat.mul_comm (65537:ℕ) 2753,Nat.mul_assoc,pow_two]
    exact Nat.mul_dvd_mul dvd_rfl (dvd_mul_of_dvd_right hd 65537)
  exact seed_mod_three_impossible h hS hsize hbudget h5 hS2 hDn hD3 hD2 hD5 hDF hD27


end Erdos1052H4Seeds

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H1_R1_H4_R1

open Erdos1052H4Closure Erdos1052H4Cardinal Erdos1052H4Seeds

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    223 ∣ n → padicValNat 2 n % 32 = 16 → 65537 ∈ S →
    512 ∣ n.factorization 65537 →
    (∀ p d : ℕ, p.Prime → p ≠ 2 → p ∣ 65537 ^ n.factorization 65537 + 1 →
      Nat.Coprime d 2 → d ∣ p+1 → ¬ d ∣ n → p ∈ S ∧ Even (n.factorization p)) →
    (¬ 3∣padicValNat 2 n) → (¬ 7∣padicValNat 2 n) → (¬ 43∣padicValNat 2 n) →
    n.factorization 65537%1024=512 → 70657∈S → S.card≤61 →
    (n.factorization 70657%64=32 ∨ 128∣n.factorization 70657) →
    (n.factorization 65537%13312=6656 → 13313∈S ∧ 279553∈S ∧ S.card≤14) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    223 ∣ n → padicValNat 2 n % 32 = 16 → 65537 ∈ S →
    512 ∣ n.factorization 65537 →
    (∀ p d : ℕ, p.Prime → p ≠ 2 → p ∣ 65537 ^ n.factorization 65537 + 1 →
      Nat.Coprime d 2 → d ∣ p+1 → ¬ d ∣ n → p ∈ S ∧ Even (n.factorization p)) →
    (¬ 3∣padicValNat 2 n) → (¬ 7∣padicValNat 2 n) → (¬ 43∣padicValNat 2 n) →
    1024∣n.factorization 65537 → S.card≤121 →
    (n.factorization 65537%8192=4096 → 4513793∈S ∧ S.card≤119) →
    (n.factorization 65537%65536=32768 → 3604481∈S ∧ S.card≤119) →
    (n.factorization 65537%262144=131072 → 786433∈S ∧ S.card≤112) →
    padicValNat 2 n ≤ A

lemma lift_divisibility (e : ℕ) (he : 512∣e) (hr : e%1024≠512) : 1024∣e := by
  omega

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H1_R1.H4 := by
  intro h₁ h₂
  obtain ⟨A,h₁⟩ := h₁
  obtain ⟨B,h₂⟩ := h₂
  refine ⟨max A B, ?_⟩
  intro n h hn S hS hsize hbudget ha4 h3 h5 h7 h19 hN ha16 ha64 h31 hlist h223 ha32 hF he hforce
  have hden : ∀ z ∈ S, S.card+3≤z := fun z hz => (hsize z hz).2
  obtain ⟨hna3,hna7⟩ := no_seed_3_7 h hS hden hbudget hlist ha32
  have hna43 := no_seed_43 h hS hden hbudget hlist h5 hF ha32
  by_cases hr : n.factorization 65537%1024=512
  · obtain ⟨h70,h70even⟩ := forced_70657 hforce hlist hr
    have h61 := cardinal_le_61 hF h70 hden hbudget
    have h70r := forbid_70657_auxiliary_residues h hS hden hbudget hlist h70 h70even
    have h13 (hre : n.factorization 65537%13312=6656) :
        13313∈S ∧ 279553∈S ∧ S.card≤14 := by
      obtain ⟨h13,h279⟩ := forced_13313_279553 h hS hden hbudget h5 hF hforce hlist hre
      exact ⟨h13,h279,cardinal_le_14_of_70657_13313_279553 hF h70 h13 h279 hden hbudget⟩
    exact (h₁ n h hn S hS hsize hbudget ha4 h3 h5 h7 h19 hN ha16 ha64 h31 hlist h223
      ha32 hF he hforce hna3 hna7 hna43 hr h70 h61 h70r h13).trans (le_max_left _ _)
  · have h10 := lift_divisibility _ he hr
    have h12 (hre : n.factorization 65537%8192=4096) : 4513793∈S ∧ S.card≤119 := by
      have h45 := forced_4513793 h hS hden hbudget h5 hF hre
      exact ⟨h45,cardinal_le_119_of_4513793 hF h45 hden hbudget⟩
    have h15 (hre : n.factorization 65537%65536=32768) : 3604481∈S ∧ S.card≤119 := by
      have h36 := forced_3604481 hS hden hbudget hforce hre
      exact ⟨h36,cardinal_le_119_of_3604481 hF h36 hden hbudget⟩
    have h17 (hre : n.factorization 65537%262144=131072) : 786433∈S ∧ S.card≤112 := by
      have h78 := forced_786433 hforce hlist hre
      exact ⟨h78,cardinal_le_112_of_786433 hF h78 hden hbudget⟩
    exact (h₂ n h hn S hS hsize hbudget ha4 h3 h5 h7 h19 hN ha16 ha64 h31 hlist h223
      ha32 hF he hforce hna3 hna7 hna43 h10 (cardinal_le_121 hF hden hbudget)
      h12 h15 h17).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H1_R1_H4_R1
