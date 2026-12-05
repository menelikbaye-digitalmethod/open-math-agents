import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3

/-!
# A gap from the starts of prime chains

Write P for the odd primes of exponent one. Joining r to q when q+1 = 2r
partitions P into chains. A chain starts at q exactly when (q+1)/2 lies
outside P. Every occurrence of a simple prime in the product of the q+1 uses
its entire exponent in 2n. Every occurrence of a retained repeated prime uses
part of its exponent in the fixed prefix c.

For large omitted components two counts remain. H1 counts q for which 4 divides
q+1 and its odd part is one or a single member of P. H2 counts q with an omitted
odd prime dividing q+1, no retained repeated prime dividing it, and at most one
simple prime factor counted with multiplicity. Bounds on these counts control
the entire prefix product even when their lengths vary. The telescoping and
bounded-product lemmas also appear in yuka30240’s reduction in PR #46195.
-/

-- Credit: @yuka30240

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2

/-- Bound the contributions from q+1 = 2^k or 2^k r with k ≥ 2 and r simple,
once every omitted prime power exceeds the cutoff. -/
def H1 : Prop :=
  ∀ c : ℕ, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let P := n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)
    let R := n.primeFactors.filter (fun r => r ≠ 2 ∧ n.factorization r ≠ 1)
    4 ≤ P.card → ∀ U : Finset ℕ, U ⊆ R → (∏ r ∈ U, r ^ n.factorization r) = c →
      (∀ i ∈ U, ∀ j ∈ R \ U, i ^ n.factorization i ≤ j ^ n.factorization j) →
      (R \ U).Nonempty → (∀ r ∈ R \ U, A < r ^ n.factorization r) →
      (P.filter (fun q => 4 ∣ q+1 ∧
        (ordCompl[2] (q+1) = 1 ∨ ordCompl[2] (q+1) ∈ P))).card ≤ A

/-- With the dyadic count bounded, count simple q reached by an omitted
repeated prime in q+1, after accounting for retained and simple divisors. -/
def H2 : Prop :=
  ∀ c A : ℕ, ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let P := n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)
    let R := n.primeFactors.filter (fun r => r ≠ 2 ∧ n.factorization r ≠ 1)
    4 ≤ P.card → ∀ U : Finset ℕ, U ⊆ R → (∏ r ∈ U, r ^ n.factorization r) = c →
      (∀ i ∈ U, ∀ j ∈ R \ U, i ^ n.factorization i ≤ j ^ n.factorization j) →
      (R \ U).Nonempty → (∀ r ∈ R \ U, B < r ^ n.factorization r) →
      (P.filter (fun q => 4 ∣ q+1 ∧
        (ordCompl[2] (q+1) = 1 ∨ ordCompl[2] (q+1) ∈ P))).card ≤ A →
      (P.filter (fun q => (∑ r ∈ P, (q+1).factorization r) ≤ 1 ∧
        (∀ r ∈ U, ¬ r ∣ q+1) ∧ ∃ r ∈ R \ U, r ∣ q+1)).card ≤ B

/-- For an odd prime r, all the simple factors q+1 together consume at
most the exponent of r in n. -/
theorem valuation_budget {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    {P : Finset ℕ} (hP : ∀ q ∈ P, q ∈ n.primeFactors ∧ n.factorization q = 1)
    {r : ℕ} (hodd : r ≠ 2) :
    ∑ q ∈ P, (q+1).factorization r ≤ n.factorization r := by
  obtain ⟨hpos, hb⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hpos.ne'] at hb
  have hsub : P ⊆ n.primeFactors := fun q hq => (hP q hq).1
  calc
    ∑ q ∈ P, (q+1).factorization r =
        ∑ q ∈ P, (1+q^n.factorization q).factorization r := by
          exact Finset.sum_congr rfl fun q hq => by rw [(hP q hq).2, pow_one, add_comm]
    _ ≤ ∑ q ∈ n.primeFactors, (1+q^n.factorization q).factorization r :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros; exact Nat.zero_le _)
    _ = (2*n).factorization r := by
      rw [← Nat.factorization_prod_apply (by intros; omega), hb]
    _ = n.factorization r := by
      rw [Nat.factorization_mul (by decide) hpos.ne', Finsupp.add_apply,
        Nat.prime_two.factorization, Finsupp.single_apply]
      simp [Ne.symm hodd]

/-- Each q for which (q+1)/2 has two simple prime factors uses two places
from the total of at most |P|. Outside the two displayed exceptional sets
and the rows using a retained repeated prime, the remaining rows use one
place and continue a chain. Summing the row inequalities bounds its starts. -/
theorem count_starts {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (U : Finset ℕ)
    (hU : U ⊆ n.primeFactors.filter (fun r => r ≠ 2 ∧ n.factorization r ≠ 1)) :
    let P := n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)
    let R := n.primeFactors.filter (fun r => r ≠ 2 ∧ n.factorization r ≠ 1)
    (P.filter (fun q => ∀ r ∈ P, q+1 ≠ 2*r)).card ≤
      2 * ((P.filter (fun q => 4 ∣ q+1 ∧
          (ordCompl[2] (q+1) = 1 ∨ ordCompl[2] (q+1) ∈ P))).card +
        (P.filter (fun q => (∑ r ∈ P, (q+1).factorization r) ≤ 1 ∧
          (∀ r ∈ U, ¬ r ∣ q+1) ∧ ∃ r ∈ R \ U, r ∣ q+1)).card +
        ∑ r ∈ U, n.factorization r) := by
  classical
  let P := n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)
  let R := n.primeFactors.filter (fun r => r ≠ 2 ∧ n.factorization r ≠ 1)
  let start (q : ℕ) := ∀ r ∈ P, q+1 ≠ 2*r
  let four (q : ℕ) := 4 ∣ q+1 ∧ (ordCompl[2] (q+1) = 1 ∨ ordCompl[2] (q+1) ∈ P)
  let hit (q : ℕ) := (∑ r ∈ P, (q+1).factorization r) ≤ 1 ∧
    (∀ r ∈ U, ¬ r ∣ q+1) ∧ ∃ r ∈ R \ U, r ∣ q+1
  let v (q r : ℕ) := (q+1).factorization r
  have hP (q : ℕ) (hq : q ∈ P) : q ∈ n.primeFactors ∧ n.factorization q = 1 :=
    ⟨(Finset.mem_filter.mp hq).1, (Finset.mem_filter.mp hq).2.2⟩
  have budget (r : ℕ) (ho : r ≠ 2) : ∑ q ∈ P, v q r ≤ n.factorization r :=
    valuation_budget hn hP ho
  have row (q : ℕ) (hq : q ∈ P) :
      1 + (if start q then 1 else 0) ≤ (∑ r ∈ P, v q r) +
        2 * ((if four q then 1 else 0) + (if hit q then 1 else 0) + ∑ r ∈ U, v q r) := by
    by_cases crowded : 2 ≤ ∑ r ∈ P, v q r
    · split_ifs <;> omega
    by_cases used : 0 < ∑ r ∈ U, v q r
    · split_ifs <;> omega
    have avoid (r : ℕ) (hr : r ∈ U) : ¬ r ∣ q+1 := by
      intro hd
      have prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (hU hr)).1
      have hval := prime.factorization_pos_of_dvd (by omega : q+1 ≠ 0) hd
      exact used (lt_of_lt_of_le hval (Finset.single_le_sum (f := v q) (fun _ _ => Nat.zero_le _) hr))
    by_cases missing : ∃ r ∈ R \ U, r ∣ q+1
    · have hh : hit q := ⟨by change (∑ r ∈ P, v q r) ≤ 1; omega, avoid, missing⟩
      simp only [if_pos hh]
      split_ifs <;> omega
    -- Every odd prime dividing q+1 now lies in P.
    let m := ordCompl[2] (q+1)
    have hm : 0 < m := Nat.ordCompl_pos 2 (by omega)
    have hd : m ∣ q+1 := Nat.ordCompl_dvd _ _
    have odd : ¬ 2 ∣ m := Nat.not_dvd_ordCompl Nat.prime_two (by omega)
    have hsub : m.primeFactors ⊆ P := by
      intro r hr
      have hpr := Nat.prime_of_mem_primeFactors hr
      have hd' := Nat.dvd_of_mem_primeFactors hr
      have ho : r ≠ 2 := fun e => odd (e ▸ hd')
      have hdq := hd'.trans hd
      have hv := hpr.factorization_pos_of_dvd (by omega : q+1 ≠ 0) hdq
      have hle : v q r ≤ ∑ t ∈ P, v t r :=
        Finset.single_le_sum (f := fun t => v t r) (fun _ _ => Nat.zero_le _) hq
      have hnval : 0 < n.factorization r := lt_of_lt_of_le hv (hle.trans (budget r ho))
      have hrn : r ∈ n.primeFactors := Nat.support_factorization n ▸ Finsupp.mem_support_iff.mpr hnval.ne'
      refine Finset.mem_filter.mpr ⟨hrn, ho, ?_⟩
      by_contra he
      have hrR : r ∈ R := Finset.mem_filter.mpr ⟨hrn, ho, he⟩
      by_cases hrU : r ∈ U
      · exact avoid r hrU hdq
      · exact missing ⟨r, Finset.mem_sdiff.mpr ⟨hrR, hrU⟩, hdq⟩
    have length : ArithmeticFunction.cardFactors m ≤ ∑ r ∈ P, v q r := by
      rw [ArithmeticFunction.cardFactors_eq_sum_factorization]
      change ∑ r ∈ m.primeFactors, m.factorization r ≤ _
      apply le_trans (Finset.sum_le_sum_of_subset (f := fun r => m.factorization r) hsub)
      exact Finset.sum_le_sum fun r _ =>
        (Nat.factorization_le_iff_dvd hm.ne' (by omega : q+1 ≠ 0)).mpr hd r
    have shapes : m = 1 ∨ m ∈ P := by
      by_cases he : m = 1
      · exact Or.inl he
      · have pos := ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr (by omega : 1 < m)
        have hp := ArithmeticFunction.cardFactors_eq_one_iff_prime.mp (by omega : ArithmeticFunction.cardFactors m = 1)
        exact Or.inr (hsub (Nat.mem_primeFactors.mpr ⟨hp, dvd_refl _, hm.ne'⟩))
    by_cases h4 : 4 ∣ q+1
    · have hf : four q := ⟨h4, shapes⟩
      simp only [if_pos hf]
      split_ifs <;> omega
    · have hp := Nat.prime_of_mem_primeFactors (hP q hq).1
      have hn2 := (Finset.mem_filter.mp hq).2.1
      obtain ⟨j,hj⟩ := hp.odd_of_ne_two hn2
      have h2 : 2 ∣ q+1 := ⟨j+1, by omega⟩
      have hpos := Nat.prime_two.factorization_pos_of_dvd (by omega : q+1 ≠ 0) h2
      have hlt : ¬ 2 ≤ (q+1).factorization 2 := fun h =>
        h4 ((Nat.prime_two.pow_dvd_iff_le_factorization (by omega : q+1 ≠ 0)).mpr h)
      have double : q+1 = 2*m := by
        calc q+1 = ordProj[2] (q+1) * m := (Nat.ordProj_mul_ordCompl_eq_self _ _).symm
             _ = 2*m := by rw [show (q+1).factorization 2 = 1 by omega, pow_one]
      rcases shapes with he | hr
      · have := hp.two_le
        omega
      · have hs : ¬ start q := fun h => h m hr double
        have hmpos := (Nat.prime_of_mem_primeFactors (hP m hr).1).factorization_pos_of_dvd
          (by omega : q+1 ≠ 0) hd
        have le : v q m ≤ ∑ r ∈ P, v q r :=
          Finset.single_le_sum (f := v q) (fun _ _ => Nat.zero_le _) hr
        have pos : 0 < ∑ r ∈ P, v q r := lt_of_lt_of_le hmpos le
        simp only [if_neg hs]
        omega
  have total := Finset.sum_le_sum row
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul,
    mul_one] at total
  have cols (T : Finset ℕ) (hT : ∀ r ∈ T, r ≠ 2) :
      ∑ q ∈ P, ∑ r ∈ T, v q r ≤ ∑ r ∈ T, n.factorization r := by
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun r hr => budget r (hT r hr)
  have hsimple := cols P (fun _ hr => (Finset.mem_filter.mp hr).2.1)
  have hsimple' : ∑ q ∈ P, ∑ r ∈ P, v q r ≤ P.card := by
    simpa only [Finset.sum_congr rfl (fun r hr => (hP r hr).2), Finset.sum_const,
      smul_eq_mul, mul_one] using hsimple
  have hret := cols U (fun _ hr => (Finset.mem_filter.mp (hU hr)).2.1)
  change (P.filter start).card ≤ 2 * ((P.filter four).card + (P.filter hit).card + ∑ r ∈ U, n.factorization r)
  simp only [Finset.card_filter]
  omega

/-- The product over a consecutive chain p, 2p-1, 4p-3, ... telescopes. -/
theorem chain_product (u j : ℕ) (hu : 2 ≤ u) :
    ∏ i ∈ Finset.range (j+1), (1 + (((2^i*(u-1)+1 : ℕ) : ℚ))⁻¹) =
      (2:ℚ)^j * (u+1) / ((2:ℚ)^j * ((u:ℚ)-1) + 1) := by
  have huq : (2:ℚ) ≤ u := by exact_mod_cast hu
  have hpos : 0 < (u:ℚ)-1 := by linarith
  have positive (i : ℕ) : 0 < (2:ℚ)^i * ((u:ℚ)-1) + 1 := by positivity
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ u),
    Nat.cast_ofNat, Nat.cast_one]
  induction j with
  | zero => simp; field_simp
  | succ j ih =>
    rw [Finset.prod_range_succ, ih]
    field_simp [(positive j).ne', (positive (j+1)).ne']
    ring

/-- Every finite set of odd primes splits into maximal consecutive chains.
Fermat's little theorem forces the first composite term by index p-1 in a
chain starting at p. -/
theorem prime_blocks (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) :
    ∃ T : Multiset ℚ,
      T.card ≤ (P.filter (fun q => ∀ r ∈ P, q+1 ≠ 2*r)).card ∧
      (∀ x ∈ T, ∃ u j : ℕ, 2 ≤ u ∧ j ≤ u ∧ x =
        (2:ℚ)^j * (u+1) / ((2:ℚ)^j * ((u:ℚ)-1)+1)) ∧
      T.prod = ∏ q ∈ P, (1 + (q:ℚ)⁻¹) := by
  classical
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    rcases P.eq_empty_or_nonempty with h | h
    · subst P
      exact ⟨0, by simp, by simp, by simp⟩
    let p := P.min' h
    have hpP : p ∈ P := P.min'_mem h
    obtain ⟨hpp,hp2⟩ := hP p hpP
    have hp : 2 < p := lt_of_le_of_ne hpp.two_le (Ne.symm hp2)
    let c (i : ℕ) := 2^i*(p-1)+1
    have hzero : c 0 = p := by dsimp [c]; omega
    have hsucc (i : ℕ) : c (i+1)+1 = 2*c i := by dsimp [c]; rw [pow_succ]; ring
    have hmono : StrictMono c := strictMono_nat_of_lt_succ (fun i => by
      have h1 : 1 < c i := by
        dsimp [c]; have := Nat.one_le_two_pow (n := i)
        have h := Nat.le_mul_of_pos_left (p-1) (by omega : 0 < 2^i)
        omega
      have := hsucc i
      omega)
    have hfermat := Nat.ModEq.pow_card_sub_one_eq_one hpp
      ((Nat.coprime_primes Nat.prime_two hpp).mpr (Ne.symm hp2))
    have hmod : c (p-1) ≡ p [MOD p] := by
      simpa [c,Nat.sub_add_cancel (by omega : 1 ≤ p)] using (hfermat.mul_right (p-1)).add_right 1
    have hd : p ∣ c (p-1) := Nat.modEq_zero_iff_dvd.mp
      (hmod.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl p)))
    have hmiss : c (p-1) ∉ P := by
      intro hx
      have hlt : p < c (p-1) := by simpa only [hzero] using hmono (by omega : 0 < p-1)
      rcases (Nat.dvd_prime (hP _ hx).1).mp hd with h | h <;> omega
    have ex : ∃ i, c i ∉ P := ⟨p-1,hmiss⟩
    let m := Nat.find ex
    have hm : c m ∉ P := Nat.find_spec ex
    have hmpos : 0 < m := by
      by_contra! h0
      exact hm (by simpa [show m=0 by omega,hzero] using hpP)
    let j := m-1
    have hmj : m = j+1 := by dsimp [j]; omega
    have hjp : j ≤ p := by
      have hmle : m ≤ p-1 := Nat.find_min' ex hmiss
      omega
    have hin (i : ℕ) (hi : i < j+1) : c i ∈ P := by
      by_contra hout
      have hmle : m ≤ i := Nat.find_min' ex hout
      omega
    let C := (Finset.range (j+1)).image c
    have hC : C ⊆ P := by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
      exact hin i (Finset.mem_range.mp hi)
    have hpc : p ∈ C := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), hzero⟩
    let R := P \ C
    have hRP : R ⊂ P := Finset.ssubset_iff_of_subset (show R ⊆ P from Finset.sdiff_subset) |>.mpr
      ⟨p, hpP, fun hx => (Finset.mem_sdiff.mp hx).2 hpc⟩
    obtain ⟨T,hcard,hvalues,hprod⟩ := ih R hRP (fun q hq => hP q (Finset.mem_sdiff.mp hq).1)
    let B := P.filter (fun q => ∀ r ∈ P, q+1 ≠ 2*r)
    have hpB : p ∈ B := Finset.mem_filter.mpr ⟨hpP, by
      intro r hr
      have hle : p ≤ r := Finset.min'_le P r hr
      omega⟩
    have hsub : R.filter (fun q => ∀ r ∈ R, q+1 ≠ 2*r) ⊆ B.erase p := by
      intro q hq
      obtain ⟨hqR,hnone⟩ := Finset.mem_filter.mp hq
      obtain ⟨hqP,hqC⟩ := Finset.mem_sdiff.mp hqR
      refine Finset.mem_erase.mpr ⟨fun he => hqC (he ▸ hpc), Finset.mem_filter.mpr ⟨hqP, ?_⟩⟩
      intro r hrP hrq
      by_cases hrC : r ∈ C
      · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hrC
        have hi' := Finset.mem_range.mp hi
        have hq' : q = c (i+1) := by have := hsucc i; omega
        by_cases hh : i+1 < j+1
        · exact hqC (Finset.mem_image.mpr ⟨i+1, Finset.mem_range.mpr hh, hq'.symm⟩)
        · exact hm (by simpa only [show m=i+1 by omega, ← hq'] using hqP)
      · exact hnone r (Finset.mem_sdiff.mpr ⟨hrP,hrC⟩) hrq
    let w := (2:ℚ)^j * (p+1) / ((2:ℚ)^j * ((p:ℚ)-1)+1)
    refine ⟨w ::ₘ T, ?_, ?_, ?_⟩
    · have hb := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hpB] at hb
      change (w ::ₘ T).card ≤ B.card
      rw [Multiset.card_cons]
      have := Finset.card_pos.mpr ⟨p,hpB⟩
      omega
    · intro x hx
      rcases Multiset.mem_cons.mp hx with rfl | hx
      · exact ⟨p,j,hpp.two_le,hjp,rfl⟩
      · exact hvalues x hx
    · have hpr : ∏ q ∈ C, (1 + (q:ℚ)⁻¹) = w := by
        rw [Finset.prod_image (fun a _ b _ hh => hmono.injective hh)]
        exact chain_product p j hpp.two_le
      rw [Multiset.prod_cons,hprod,← hpr,mul_comm]
      exact Finset.prod_sdiff hC

open Filter

/-- Bounded products from a family that is finite above every threshold greater than one
have a uniform gap below any given rational value. -/
theorem family_gap (V : ℚ → Prop)
    (finiteAbove : ∀ c : ℚ, 1 < c → ∃ W : Finset ℚ, ∀ x, V x → c ≤ x → x ∈ W)
    (k : ℕ) (r : ℚ) :
    ∃ b < r, ∀ T : Multiset ℚ, T.card ≤ k → (∀ x ∈ T, V x ∧ 1 ≤ x) →
      T.prod < r → T.prod ≤ b := by
  classical
  have prod_bounds (T : Multiset ℚ) (c : ℚ) (h : ∀ x ∈ T, 1 ≤ x ∧ x ≤ c) :
      1 ≤ T.prod ∧ T.prod ≤ c^T.card := by
    induction T using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      have ha := h a (Multiset.mem_cons_self _ _)
      obtain ⟨hl,hu⟩ := ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))
      rw [Multiset.prod_cons, Multiset.card_cons, pow_succ']
      exact ⟨one_le_mul_of_one_le_of_one_le ha.1 hl,
        mul_le_mul ha.2 hu (by linarith) (by linarith [ha.1,ha.2])⟩
  have prod_one (T : Multiset ℚ) (h : ∀ x ∈ T, 1 ≤ x) : 1 ≤ T.prod := by
    induction T using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.prod_cons]
      exact one_le_mul_of_one_le_of_one_le (h a (Multiset.mem_cons_self _ _))
        (ih (fun x hx => h x (Multiset.mem_cons_of_mem hx)))
  induction k generalizing r with
  | zero =>
    refine ⟨if 1 < r then 1 else r-1, by split <;> linarith, ?_⟩
    intro T h _ hp
    have := Multiset.card_eq_zero.mp (by omega : T.card = 0)
    subst T
    simpa using (show (1:ℚ) ≤ (if 1 < r then 1 else r-1) by simp_all)
  | succ k ih =>
    by_cases hr : 1 < r
    · have hlim : Tendsto (fun m : ℕ => (1 + (m : ℚ)⁻¹)^(k+1)) atTop (nhds (1:ℚ)) := by
        simpa using ((tendsto_const_nhds (x := (1:ℚ))).add
          (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℚ))).pow (k+1)
      obtain ⟨N,hN⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hr))
      let c := 1 + ((max N 1 : ℕ) : ℚ)⁻¹
      have hc : 1 < c := by
        have : (0:ℚ) < ((max N 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < max N 1)
        dsimp [c]; linarith [inv_pos.mpr this]
      have hcr : c^(k+1) < r := hN _ (le_max_left _ _)
      obtain ⟨W,hW⟩ := finiteAbove c hc
      choose b hb hbound using fun x : ℚ => ih (r/x)
      let bounds := insert (c^(k+1)) ((W.filter (c ≤ ·)).image (fun x => b x * x))
      have hbase : c^(k+1) ∈ bounds := Finset.mem_insert_self _ _
      have hn : bounds.Nonempty := ⟨_,hbase⟩
      refine ⟨bounds.max' hn, ?_, ?_⟩
      · rcases Finset.mem_insert.mp (bounds.max'_mem hn) with he | he
        · rwa [he]
        · obtain ⟨x,hx,he⟩ := Finset.mem_image.mp he
          have hcx := (Finset.mem_filter.mp hx).2
          rw [← he]
          exact (lt_div_iff₀ (by linarith)).mp (hb x)
      · intro T hcard hV hp
        by_cases h : ∃ x ∈ T, c ≤ x
        · obtain ⟨x,hx,hcx⟩ := h
          have hx0 : 0 < x := by linarith
          have ht := Multiset.cons_erase hx
          have he : (T.erase x).prod * x = T.prod := by
            rw [mul_comm, ← Multiset.prod_cons, ht]
          have hlo : (T.erase x).prod < r/x := (lt_div_iff₀ hx0).mpr (he ▸ hp)
          have h' := hbound x (T.erase x) (by rw [Multiset.card_erase_of_mem hx, Nat.pred_eq_sub_one]; omega)
            (fun y hy => hV y (Multiset.mem_of_mem_erase hy)) hlo
          have hmem : b x * x ∈ bounds := Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
            (Finset.mem_filter.mpr ⟨hW x (hV x hx).1 hcx,hcx⟩))
          exact he ▸ (mul_le_mul_of_nonneg_right h' hx0.le).trans (Finset.le_max' _ _ hmem)
        · have hh := (prod_bounds T c (fun x hx =>
            ⟨(hV x hx).2, le_of_not_ge (fun hcx => h ⟨x,hx,hcx⟩)⟩)).2
          exact (hh.trans (pow_le_pow_right₀ hc.le hcard)).trans (Finset.le_max' _ _ hbase)
    · refine ⟨r-1, by linarith, ?_⟩
      intro T _ hV hp
      have h1 := prod_one T (fun x hx => (hV x hx).2)
      linarith

/-- A chain starting at u and ending after j doublings contributes this telescoping ratio. -/
theorem block_bounds (u j : ℕ) (hu : 2 ≤ u) :
    let x := (2:ℚ)^j * (u+1) / ((2:ℚ)^j * ((u:ℚ)-1) + 1)
    1 ≤ x ∧ x ≤ 1 + 2/((u:ℚ)-1) := by
  have h : (2:ℚ) ≤ u := by exact_mod_cast hu
  have hpow : 1 ≤ (2:ℚ)^j := one_le_pow₀ (by norm_num)
  have hsub : 0 < (u:ℚ)-1 := by linarith
  have hden : 0 < (2:ℚ)^j * ((u:ℚ)-1) + 1 := by positivity
  dsimp only
  constructor
  · rw [le_div_iff₀ hden]
    nlinarith
  · rw [div_le_iff₀ hden, add_mul, div_mul_eq_mul_div, ← sub_le_iff_le_add',
        le_div_iff₀ (by linarith)]
    ring_nf
    linarith

theorem block_gap (k : ℕ) (r : ℚ) : ∃ b < r, ∀ T : Multiset ℚ, T.card ≤ k →
    (∀ x ∈ T, ∃ u j : ℕ, 2 ≤ u ∧ j ≤ u ∧
      x = (2:ℚ)^j * (u+1) / ((2:ℚ)^j * ((u:ℚ)-1) + 1)) →
    T.prod < r → T.prod ≤ b := by
  classical
  let V := fun x : ℚ => ∃ u j : ℕ, 2 ≤ u ∧ j ≤ u ∧
    x = (2:ℚ)^j * (u+1) / ((2:ℚ)^j * ((u:ℚ)-1)+1)
  have finiteAbove (c : ℚ) (hc : 1 < c) : ∃ W : Finset ℚ, ∀ x, V x → c ≤ x → x ∈ W := by
    obtain ⟨N,hN⟩ := exists_nat_gt (1 + 2/(c-1))
    let I := Finset.range N
    refine ⟨(I ×ˢ I).image (fun v : ℕ × ℕ => (2:ℚ)^v.2 * (v.1+1) /
      ((2:ℚ)^v.2 * ((v.1:ℚ)-1)+1)), ?_⟩
    rintro x ⟨u,j,hu,hj,rfl⟩ hx
    have hb := hx.trans (block_bounds u j hu).2
    have huq : (2:ℚ) ≤ u := by exact_mod_cast hu
    have hprod : (c-1) * ((u:ℚ)-1) ≤ 2 := (le_div_iff₀ (by linarith)).mp (by linarith)
    have hle : (u:ℚ)-1 ≤ 2/(c-1) := (le_div_iff₀ (by linarith)).mpr (by linarith only [hprod])
    have huN : u < N := by exact_mod_cast (by linarith : (u:ℚ) < N)
    exact Finset.mem_image.mpr ⟨(u,j), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr huN, Finset.mem_range.mpr (by omega)⟩, rfl⟩
  obtain ⟨b,hb,h⟩ := family_gap V finiteAbove k r
  refine ⟨b,hb,fun T hcard hV => h T hcard (fun x hx => ⟨hV x hx, ?_⟩)⟩
  obtain ⟨u,j,hu,_,rfl⟩ := hV x hx
  exact (block_bounds u j hu).1

/-- Each component outside the simple odd primes is a chain of length one. The
number of such components plus the number of chain starts controls the gap. -/
theorem bounded_prefix_gap (K : ℕ) : ∃ D : ℕ, ∀ (P C : Finset ℕ) (f : ℕ → ℕ),
    (∀ p ∈ P, p.Prime ∧ p ≠ 2) → (∀ r ∈ C, 2 ≤ f r) →
    (P.filter (fun q => ∀ r ∈ P, q+1 ≠ 2*r)).card + C.card ≤ K →
    let w := (∏ p ∈ P, (1 + (p : ℚ)⁻¹)) * ∏ r ∈ C, (1 + ((f r : ℕ) : ℚ)⁻¹)
    w < 2 → w * (1 + 1 / ((D : ℚ) + 1)) ≤ 2 := by
  classical
  obtain ⟨b, hb, gap⟩ := block_gap K 2
  obtain ⟨D, hD⟩ := exists_nat_gt (b / (2 - b))
  refine ⟨D, ?_⟩
  intro P C f hp hc hcount
  dsimp only
  intro below
  obtain ⟨T, ht, values, prod⟩ := prime_blocks P hp
  let W := C.val.map (fun r => 1 + ((f r : ℕ) : ℚ)⁻¹)
  have hW : W.prod = ∏ r ∈ C, (1 + ((f r : ℕ) : ℚ)⁻¹) :=
    (Finset.prod_eq_multiset_prod C _).symm
  have hw : (T+W).prod = (∏ p ∈ P, (1 + (p : ℚ)⁻¹)) * ∏ r ∈ C, (1 + ((f r : ℕ) : ℚ)⁻¹) := by
    rw [Multiset.prod_add, prod, hW]
  have hsize : (T+W).card ≤ K := by
    rw [Multiset.card_add, show W.card = C.card from Multiset.card_map _ _]
    omega
  have hvals : ∀ x ∈ T+W, ∃ u j : ℕ, 2 ≤ u ∧ j ≤ u ∧
      x = (2:ℚ)^j * (u+1) / ((2:ℚ)^j * ((u:ℚ)-1)+1) := by
    intro x hx
    rcases Multiset.mem_add.mp hx with h | h
    · exact values x h
    · obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp h
      have hrC : r ∈ C := hr
      have pos : 0 < (f r : ℚ) := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) (hc r hrC)
      refine ⟨f r, 0, hc r hrC, Nat.zero_le _, ?_⟩
      simp only [pow_zero, one_mul, sub_add_cancel]
      field_simp
  have upper := gap (T+W) hsize hvals (hw ▸ below)
  rw [hw] at upper
  refine (mul_le_mul_of_nonneg_right upper (by positivity)).trans ?_
  have hD' := (div_lt_iff₀ (sub_pos.mpr hb)).mp hD
  have bd : b / ((D : ℚ)+1) ≤ 2-b := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  rw [mul_add, mul_one, mul_one_div]
  linarith

set_option maxHeartbeats 600000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R3.H2 := by
  classical
  intro hdyadic hrepeated c
  obtain ⟨A, hA⟩ := hdyadic c
  obtain ⟨B, hB⟩ := hrepeated c A
  let L := max A B
  let k := ArithmeticFunction.cardFactors c
  obtain ⟨G, gap⟩ := bounded_prefix_gap (2 * (A+B+k) + k + 1)
  let D := max L G
  refine ⟨D, ?_⟩
  intro n hn hfour
  dsimp only
  intro U hU core hprefix below
  let P := n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)
  let R := n.primeFactors.filter (fun r => r ≠ 2 ∧ n.factorization r ≠ 1)
  let T := R \ U
  let S := n.primeFactors \ T
  let C := S \ P
  let f (p : ℕ) := p ^ n.factorization p
  let g (p : ℕ) := 1 + ((f p : ℕ) : ℚ)⁻¹
  let w := ∏ p ∈ S, g p
  have hw : w < 2 := by simpa only [w, S, T, R, g, f, Nat.cast_pow, one_div] using below
  suffices result : w * (1 + 1 / ((D : ℚ) + 1)) ≤ 2 by
    simpa only [w, S, T, R, g, f, Nat.cast_pow, one_div] using result
  have hprime (p : ℕ) (hp : p ∈ n.primeFactors) := Nat.prime_of_mem_primeFactors hp
  have hval (p : ℕ) (hp : p ∈ n.primeFactors) : 0 < n.factorization p :=
    (hprime p hp).factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hp)
  have component (p : ℕ) (hp : p ∈ n.primeFactors) : 2 ≤ f p :=
    (hprime p hp).two_le.trans (le_self_pow₀ (hprime p hp).one_lt.le (hval p hp).ne')
  have hT : T ⊆ n.primeFactors := Finset.sdiff_subset.trans (Finset.filter_subset _ _)
  have one (p : ℕ) : 1 ≤ g p := by dsimp [g]; linarith [show 0 ≤ ((f p : ℕ) : ℚ)⁻¹ by positivity]
  have wpos : 0 ≤ w := Finset.prod_nonneg fun p _ => (zero_le_one.trans (one p))
  have balance : w * (∏ p ∈ T, g p) = 2 := by
    change (∏ p ∈ n.primeFactors \ T, g p) * (∏ p ∈ T, g p) = 2
    rw [Finset.prod_sdiff hT]
    simpa only [g, f, Nat.cast_pow, one_div] using OMA.R_Erdos1052_erdos_1052_R2_H1_R3.balance_weight hn
  have ne : T.Nonempty := by
    by_contra! empty
    rw [empty, Finset.prod_empty, mul_one] at balance
    exact hw.ne balance
  by_cases small : ∃ p ∈ T, f p ≤ L
  · obtain ⟨p, hp, hb⟩ := small
    have hp0 : (0 : ℚ) < f p := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) (component p (hT hp))
    have big : (f p : ℚ) ≤ (D : ℚ)+1 := by exact_mod_cast Nat.le_succ_of_le (hb.trans (le_max_left L G))
    have next : 1 + 1 / ((D : ℚ)+1) ≤ g p := by
      simpa only [g, one_div] using add_le_add_right (one_div_le_one_div_of_le hp0 big) (1 : ℚ)
    have rest : 1 ≤ ∏ q ∈ T.erase p, g q := Finset.one_le_prod fun q _ => one q
    rw [← balance, ← Finset.mul_prod_erase T g hp]
    exact mul_le_mul_of_nonneg_left (next.trans (le_mul_of_one_le_right (zero_le_one.trans (one p)) rest)) wpos
  · have large (r : ℕ) (hr : r ∈ T) : L < f r := lt_of_not_ge fun h => small ⟨r, hr, h⟩
    have a := hA n hn hfour U hU core hprefix ne (fun r hr => (le_max_left A B).trans_lt (large r hr))
    have b := hB n hn hfour U hU core hprefix ne (fun r hr => (le_max_right A B).trans_lt (large r hr)) a
    have hUn : U ⊆ n.primeFactors := hU.trans (Finset.filter_subset _ _)
    have cost : ∑ r ∈ U, n.factorization r = k := by
      dsimp only [k]
      rw [ArithmeticFunction.cardFactors_eq_sum_factorization]
      change _ = ∑ r ∈ c.primeFactors, c.factorization r
      rw [← core, OMA.R_Erdos1052_erdos_1052_R2.primeFactors_ppart hUn]
      exact Finset.sum_congr rfl fun r hr => by
        rw [OMA.R_Erdos1052_erdos_1052_R2.factorization_ppart hUn, if_pos hr]
    have hcard : U.card ≤ k := by
      calc U.card = ∑ _r ∈ U, (1 : ℕ) := by simp
           _ ≤ ∑ r ∈ U, n.factorization r := Finset.sum_le_sum fun r hr => hval r (hUn hr)
           _ = k := cost
    have count := count_starts hn U hU
    dsimp only at count
    rw [cost] at count
    have starts : (P.filter (fun q => ∀ r ∈ P, q+1 ≠ 2*r)).card ≤ 2*(A+B+k) :=
      count.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add a b) k))
    have hPS : P ⊆ S := by
      intro p hp
      obtain ⟨hp', _, he⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_sdiff.mpr ⟨hp', fun h =>
        (Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1).2.2 he⟩
    have hC : C ⊆ insert 2 U := by
      intro p hp
      obtain ⟨hpS, hpP⟩ := Finset.mem_sdiff.mp hp
      obtain ⟨hpn, hpT⟩ := Finset.mem_sdiff.mp hpS
      by_cases hp2 : p = 2
      · exact Finset.mem_insert.mpr (.inl hp2)
      · have he : n.factorization p ≠ 1 := fun h => hpP (Finset.mem_filter.mpr ⟨hpn, hp2, h⟩)
        have hpR : p ∈ R := Finset.mem_filter.mpr ⟨hpn, hp2, he⟩
        exact Finset.mem_insert_of_mem (by_contra fun h => hpT (Finset.mem_sdiff.mpr ⟨hpR, h⟩))
    have hCcard := (Finset.card_le_card hC).trans (Finset.card_insert_le 2 U)
    have hsplit : (∏ p ∈ P, (1 + (p : ℚ)⁻¹)) * ∏ p ∈ C, g p = w := by
      have simple : (∏ p ∈ P, (1 + (p : ℚ)⁻¹)) = ∏ p ∈ P, g p :=
        Finset.prod_congr rfl fun p hp => by simp only [g, f, (Finset.mem_filter.mp hp).2.2, pow_one]
      rw [simple, mul_comm, Finset.prod_sdiff hPS]
    have gapped := gap P C f (fun p hp => ⟨hprime p (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2.1⟩)
      (fun p hp => component p (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hp).1).1)
      (by omega) (hsplit ▸ hw)
    rw [hsplit] at gapped
    have hGD : (G : ℚ) ≤ (D : ℚ) := by exact_mod_cast (le_max_right L G)
    have hfrac : 1 / ((D : ℚ) + 1) ≤ 1 / ((G : ℚ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith only [hGD])
    exact (mul_le_mul_of_nonneg_left (add_le_add_right hfrac 1) wpos).trans gapped

end OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2
