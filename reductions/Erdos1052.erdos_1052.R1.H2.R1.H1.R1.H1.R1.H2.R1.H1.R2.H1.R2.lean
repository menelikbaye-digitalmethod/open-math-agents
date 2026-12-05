import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2

/-! STATUS: PARTIAL. Alternative reduction of the odd, nonsmooth residual H1 of PR 35627.
Credits to @studer for the parent and the multiset counting theorem, @adammcarter for the balance,
PR 41797 for the seed residue classes, @futurum-dev for the reserve-set ledger, and @ssupt and
@sturdy4days for prior unweighted bounds and the signed factor cover. The simultaneous valuation
budget yields a sparse prime support for high exponent multiplicity. Both bounds on a remain open. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R2
open Finset
private theorem seed_reduce {p t m : ℕ} (ht : (2 : ZMod p)^t = 1)
    (h : p ∣ 2^m + 1) : (2 : ZMod p)^(m%t) + 1 = 0 := by
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr h
  push_cast at hz
  have hpow : (2 : ZMod p)^m = (2 : ZMod p)^(m%t) := calc
    _ = (2 : ZMod p)^(m%t + t*(m/t)) := congrArg _ (Nat.mod_add_div m t).symm
    _ = _ := by rw [pow_add,pow_mul,ht,one_pow,mul_one]
  rwa [hpow] at hz

theorem no_five_seed {m : ℕ} (hm : m%2=1) : ¬5∣2^m+1 := by
  intro hd
  have h := seed_reduce (t:=4) (by decide +kernel) hd
  have hr : m%4=1 ∨ m%4=3 := by omega
  rcases hr with hh|hh <;> rw [hh] at h <;> revert h <;> decide

theorem no_eleven_seed {m : ℕ} (hm : ¬5∣m) : ¬11∣2^m+1 := by
  intro hd
  have h := seed_reduce (t:=10) (by decide +kernel) hd
  have tab : ∀ i : Fin 10, (2 : ZMod 11)^i.val+1=0 → i.val=5 := by decide +kernel
  have h5 := tab ⟨m%10,by omega⟩ h
  change m%10=5 at h5
  omega

theorem no_residue_seed {q m : ℕ} (hq : q.Prime)
    (hr : q % 24 = 5 ∨ q % 24 = 23) (hm : m % 2 = 1) : ¬ q ∣ 2^m+1 := by
  let _ : Fact q.Prime := ⟨hq⟩
  intro h
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr h
  push_cast at hz
  have he : (2 : ZMod q)^m = -1 := eq_neg_of_add_eq_zero_left hz
  have hp2 : q ≠ 2 := by omega
  rcases hr with h5 | h7
  · have hns : ¬IsSquare (2 : ZMod q) := fun hs => by
      have := (ZMod.exists_sq_eq_two_iff hp2).mp hs
      omega
    have hms : IsSquare (-1 : ZMod q) := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
    have hχ := (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr (one_ne_zero : (1 : ZMod q) ≠ 0))).mpr hms
    rw [← he, map_pow, quadraticChar_neg_one_iff_not_isSquare.mpr hns, (Nat.odd_iff.mpr hm).neg_one_pow] at hχ
    omega
  · have hs : IsSquare (2 : ZMod q) := (ZMod.exists_sq_eq_two_iff hp2).mpr (by omega)
    have ht := hs.pow m
    rw [he] at ht
    have := ZMod.exists_sq_eq_neg_one_iff.mp ht
    omega
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 hiding H1 H2 H3 main
theorem support_budget {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hm : m % 2 = 1) (h5 : 5 ∈ P) (Y : Finset ℕ)
    (hYP : Y ⊆ P) (hY : ∀ q ∈ Y, q ≠ 5 ∧ (q%24=5 ∨ q%24=23)) :
    (m.primeFactorsList.filter (fun p => p%3=0)).length + (m.primeFactorsList.filter (fun p => p%3=2)).length + (if 11 ∈ P ∧ ¬5∣m then 1 else 0) +
      (∑ q ∈ Y, (q+1).factorization 3) ≤ 6 := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 67 g67 (by norm_num)
  have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
  have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
  have hn17 : ¬17∣2^m+1 := fun hd =>
    S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) hd 67 g67 (by norm_num)
  have hn83 : ¬83∣2^m+1 := fun hd =>
    S4 83 (by norm_num) (by norm_num) (hnz (by norm_num)) hd 331 g331 (by norm_num)
  let C : Finset ℕ := if 11 ∈ P ∧ ¬5∣m then {5,11,17,83} else {5,17,83}
  have hCP : C ⊆ P := by
    intro q hq
    by_cases hc : 11 ∈ P ∧ ¬5∣m <;> simp [C,hc] at hq <;> rcases hq with h|h|h <;> grind
  have hCseed : ∀ q ∈ C, ¬q∣2^m+1 := by
    intro q hq
    have hn5 := no_five_seed hm
    by_cases hc : 11 ∈ P ∧ ¬5∣m
    · have hn11 := no_eleven_seed hc.2
      simp [C,hc] at hq; rcases hq with rfl|rfl|rfl|rfl <;> assumption
    · simp [C,hc] at hq; rcases hq with rfl|rfl|rfl <;> assumption
  have hdis : Disjoint C Y := by
    apply disjoint_left.mpr
    intro q hqc hqy
    obtain ⟨hne,hres⟩ := hY q hqy
    by_cases hc : 11 ∈ P ∧ ¬5∣m <;> simp [C,hc] at hqc <;> omega
  have hc3 : 3 ^ (4 + (if 11 ∈ P ∧ ¬5∣m then 1 else 0)) ∣ ∏ q ∈ C, (q+1) := by
    by_cases hc : 11 ∈ P ∧ ¬5∣m <;> norm_num [C,hc,prod_insert]
  have hy3 : 3 ^ (∑ q ∈ Y, (q+1).factorization 3) ∣ ∏ q ∈ Y, (q+1) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    exact prod_dvd_prod_of_dvd _ _ (fun q _ => Nat.ordProj_dvd _ _)
  have hxy := mul_dvd_mul hc3 hy3
  rw [← pow_add, ← prod_union hdis] at hxy
  have hno : ∀ q ∈ C ∪ Y, ¬q∣2^m+1 := by
    intro q hq
    rcases mem_union.mp hq with hc|hy
    · exact hCseed q hc
    · exact no_residue_seed (hP q (hYP hy)).1 (hY q hy).2 hm
  have not_two : ¬2 ∣ 2^m+1 := by
    have hd : 2∣2^m := dvd_pow_self _ (by omega : m≠0)
    omega
  have hh := E1052Multiplicity.count_from_sources m 11 _ P (C∪Y) hm
    (fun q pr res hd => S5 q pr (by rintro rfl; exact not_two ((dvd_mul_right 2 2).trans hd))
      (hnz (by omega)) hd)
    (fun q pr d res => S2 q pr (by rintro rfl; exact not_two d) (hnz (by omega)) d)
    (union_subset hCP hYP) hno hxy (fun _ hS hd => budget_kernel3 hP h3P E hS hd)
  omega

theorem exponent_eleven_weighted {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) (he : n.factorization 3=11)
    (hm : padicValNat 2 n % 2 = 1) (h5 : 5 ∣ n) :
    let a := padicValNat 2 n
    (a.primeFactorsList.filter (fun p => p%3=0)).length + (a.primeFactorsList.filter (fun p => p%3=2)).length + (if 11 ∣ n ∧ ¬ 5 ∣ a then 1 else 0) +
      (∑ q ∈ n.primeFactors.filter (fun q => q ≠ 5 ∧ (q%24=5 ∨ q%24=23)), (q+1).factorization 3) ≤ 6 := by
  have hn0 : n ≠ 0 := h.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  have ha : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  obtain ⟨hP, E⟩ := kernel_balance_one h h3pf (by norm_num) hs
  have h3P : 3 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) := by simp
  rw [he] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))
  have memP {q : ℕ} (hq : q.Prime) (h2 : q ≠ 2) (h3 : q ≠ 3) (hqn : q ∣ n) : q ∈ P :=
    mem_filter.mpr ⟨mem_erase.mpr ⟨h2,Nat.mem_primeFactors.mpr ⟨hq,hqn,hn0⟩⟩,
      by simpa using h3⟩
  have h11 : 11 ∈ P ↔ 11∣n := ⟨fun hq => Nat.dvd_of_mem_primeFactors (mem_erase.mp (mem_filter.mp hq).1).2, memP (by norm_num) (by decide) (by decide)⟩
  let Y := n.primeFactors.filter (fun q => q ≠ 5 ∧ (q%24=5 ∨ q%24=23))
  dsimp only
  simp only [← h11]
  apply support_budget hP h3P E hm
    (memP (by norm_num) (by decide) (by decide) h5)
    Y
  · intro q hq
    obtain ⟨hqn,_,hr⟩ := mem_filter.mp hq
    exact memP (Nat.prime_of_mem_primeFactors hqn) (by omega) (by omega) (Nat.dvd_of_mem_primeFactors hqn)
  · exact fun _ hq => (mem_filter.mp hq).2

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ,
    let a := padicValNat 2 n
    let w := (a.primeFactorsList.filter (fun p => p%3=0)).length + (a.primeFactorsList.filter (fun p => p%3=2)).length
    let S := n.primeFactors.filter (fun q => q ≠ 5 ∧ (q%24=5 ∨ q%24=23))
    Erdos1052.IsUnitaryPerfect n → (∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) →
    n.factorization 3=11 →
    (∀ d∈({10,12,14,18,20,22,24,25,26,27,28,29,32,33,34,35,37,38,39,45,46,48,51,52,55,56,57,59,62,63,64,65,67,68,69,74,76,77,80,82,83,85,86,91,94,95,97,106,112,115,116,118,119,121,122,123,124,131,133,134,141,142,143,146,147,149,152,155,157} : Finset ℕ), a%(2*d)≠d) →
    (∀ d∈({4,16} : Finset ℕ), a%(2*d)≠d) →
    (∀ d∈({6,15,17,19,21,41,107,113,159,166,173,178,194,200,202,206,213,214,218,226,227,232,233,237,239,241,248,253,254,263,267,274,278,279,283,293,296,298,299,301,305,309,326,327,329,331,337,341,344,365,367,373,381,382,386,394,395,397,398} : Finset ℕ), a%(2*d)≠d) →
    (∀ d∈({419,421,446,454,458,461,466,499,502,509,526,536,538,541,542,554,557,562,569,577,586,607,614,617,622,626,641,659,661,662,674,683,698,712,718,727,746,751,758,766,769,773,776,778,787,794,797,807,808,809,813,818,821,823,824,838,856,862,866,877,878,881,883,887,898,904,911,914,922,933,934,937,941,947,967,971,974,977,997,998} : Finset ℕ), a%(2*d)≠d) →
    5∣n → 1000^6<a → a%2=1 →
    (¬∀p∈a.primeFactors, p≤1000 ∧ p%3≠1) →
    w + (if 11∣n ∧ ¬5∣a then 1 else 0) + (∑ q ∈ S, (q+1).factorization 3) ≤ 6 →
    w≤4 → a≤A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ,
    let a := padicValNat 2 n
    let w := (a.primeFactorsList.filter (fun p => p%3=0)).length + (a.primeFactorsList.filter (fun p => p%3=2)).length
    let S := n.primeFactors.filter (fun q => q ≠ 5 ∧ (q%24=5 ∨ q%24=23))
    Erdos1052.IsUnitaryPerfect n → (∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) →
    n.factorization 3=11 →
    (∀ d∈({10,12,14,18,20,22,24,25,26,27,28,29,32,33,34,35,37,38,39,45,46,48,51,52,55,56,57,59,62,63,64,65,67,68,69,74,76,77,80,82,83,85,86,91,94,95,97,106,112,115,116,118,119,121,122,123,124,131,133,134,141,142,143,146,147,149,152,155,157} : Finset ℕ), a%(2*d)≠d) →
    (∀ d∈({4,16} : Finset ℕ), a%(2*d)≠d) →
    (∀ d∈({6,15,17,19,21,41,107,113,159,166,173,178,194,200,202,206,213,214,218,226,227,232,233,237,239,241,248,253,254,263,267,274,278,279,283,293,296,298,299,301,305,309,326,327,329,331,337,341,344,365,367,373,381,382,386,394,395,397,398} : Finset ℕ), a%(2*d)≠d) →
    (∀ d∈({419,421,446,454,458,461,466,499,502,509,526,536,538,541,542,554,557,562,569,577,586,607,614,617,622,626,641,659,661,662,674,683,698,712,718,727,746,751,758,766,769,773,776,778,787,794,797,807,808,809,813,818,821,823,824,838,856,862,866,877,878,881,883,887,898,904,911,914,922,933,934,937,941,947,967,971,974,977,997,998} : Finset ℕ), a%(2*d)≠d) →
    5∣n → 1000^6<a → a%2=1 →
    (¬∀p∈a.primeFactors, p≤1000 ∧ p%3≠1) →
    w + (if 11∣n ∧ ¬5∣a then 1 else 0) + (∑ q ∈ S, (q+1).factorization 3) ≤ 6 →
    5≤w → S.card≤1 → (∀q∈S, ¬9∣q+1) → a≤A



theorem cost_at_most_one (S : Finset ℕ)
    (hS : ∀ q ∈ S, q % 24 = 5 ∨ q % 24 = 23)
    (h : (∑ q ∈ S, (q + 1).factorization 3) ≤ 1) :
    S.card ≤ 1 ∧ ∀ q ∈ S, ¬ 9 ∣ q + 1 := by
  have each : ∀ q ∈ S, 1 ≤ (q + 1).factorization 3 := by
    intro q hq
    apply (Nat.prime_three.dvd_iff_one_le_factorization (Nat.succ_ne_zero q)).1
    rcases hS q hq with hx | hx <;> omega
  constructor
  · calc
      S.card = ∑ _q ∈ S, (1 : ℕ) := by simp
      _ ≤ ∑ q ∈ S, (q + 1).factorization 3 := Finset.sum_le_sum each
      _ ≤ 1 := h
  · intro q hq hnine
    have htwo : 2 ≤ (q + 1).factorization 3 :=
      (Nat.prime_three.pow_dvd_iff_le_factorization (Nat.succ_ne_zero q)).1 hnine
    have hsum : (q + 1).factorization 3 ≤ ∑ i ∈ S, (i + 1).factorization 3 :=
      Finset.single_le_sum (f := fun i : ℕ => (i + 1).factorization 3)
        (fun i _ => Nat.zero_le _) hq
    omega


theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2.H1 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max A B, ?_⟩
  intro n h hu e s₁ s₂ s₃ hn ha s₄ odd hw residual
  have joint := exponent_eleven_weighted h hu e odd hn
  let a := padicValNat 2 n
  let w := (a.primeFactorsList.filter (fun p => p%3=0)).length + (a.primeFactorsList.filter (fun p => p%3=2)).length
  let S := n.primeFactors.filter (fun q => q ≠ 5 ∧ (q%24=5 ∨ q%24=23))
  change w + (if 11∣n ∧ ¬5∣a then 1 else 0) + (∑ q ∈ S, (q+1).factorization 3) ≤ 6 at joint
  by_cases lo : w ≤ 4
  · exact (hA n h hu e s₁ s₂ s₃ s₄ hn ha odd residual joint lo).trans (le_max_left _ _)
  · have hi : 5≤w := by omega
    have cost : (∑ q ∈ S, (q+1).factorization 3) ≤ 1 := by omega
    have ⟨hc,hnine⟩ := cost_at_most_one S (fun q hq => (mem_filter.mp hq).2.2) cost
    exact (hB n h hu e s₁ s₂ s₃ s₄ hn ha odd residual joint hi hc hnine).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R2
