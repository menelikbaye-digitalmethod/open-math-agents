import OMAStatements.S_mo_507228
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# The least possible sum and an interval of consecutive sums

Every product of k consecutive positive integers is divisible by k!. For each
prime divisor of k!, its full prime power must divide at least one summand.
Combining coprime factors in one summand can only increase the sum required.
The bound is attained by putting the prime powers in separate slots and
filling the remaining slots with ones.

Those remaining slots can also hold powers of two dividing k!. This gives
a full interval above the minimum with the least common multiple fixed at k!.
The minimum formula and the idea of transferring a factor of two were recorded
in project note 514696. The transfer gives the explicit bound 2n ≥ k² + 2
for k ≥ 4. Factorizations and four boundary witnesses give the exact product
thresholds for k from 4 through 9.

The periodic LCM constructions below prove complete coverage for k from
3 through 7. Every feasible LCM sum, for any positive k, also lies on an
infinite arithmetic progression of feasible sums.
-/

namespace OMA.R_mo_507228_R1

open Finset OMA.S_mo_507228

private lemma sum_cost_le_product {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ s, 0 < f i) : (∑ i ∈ s, (f i - 1)) + 1 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h := ih (fun i hi => hf i (mem_insert_of_mem hi))
    have hpos := hf a (mem_insert_self _ _)
    rw [sum_insert ha, prod_insert ha]
    obtain ⟨u, hu⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
    rw [hu]
    simp only [Nat.succ_sub_one]
    rw [Nat.succ_mul]
    have hmul := Nat.mul_le_mul_left u (show 1 ≤ ∏ i ∈ s, f i by omega)
    simp only [Nat.mul_one] at hmul
    omega

private lemma single_cost (s : Finset ℕ) (x : ℕ)
    (hx : 0 < x) (hp : ∀ p ∈ s, Nat.Prime p) :
    (∑ p ∈ s, (p ^ x.factorization p - 1)) + 1 ≤ x := by
  classical
  apply (sum_cost_le_product s _ (fun p h => pow_pos (hp p h).pos _)).trans
  let t := s ∪ x.primeFactors
  have sub : x.primeFactors ⊆ t := subset_union_right
  have hprod : ∏ p ∈ t, p ^ x.factorization p = x := by
    calc
      _ = ∏ p ∈ x.primeFactors, p ^ x.factorization p := by
        apply (Finset.prod_subset sub _).symm
        intro p _ hout
        have hz : x.factorization p = 0 := Finsupp.notMem_support_iff.mp hout
        simp [hz]
      _ = x := (Nat.prod_primeFactors_pow_factorization hx.ne').symm
  apply Nat.le_of_dvd hx
  exact (Finset.prod_dvd_prod_of_subset s t (fun p => p ^ x.factorization p) subset_union_left).trans hprod.dvd

private lemma prime_cost_lcm {ι : Type*} (s : Finset ι) (x : ι → ℕ)
    (hx : ∀ i, 0 < x i) (p : ℕ) :
    p ^ (s.lcm x).factorization p - 1 ≤ ∑ i ∈ s, (p ^ (x i).factorization p - 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi, lcm_insert]
    change p ^ ((x i).lcm (s.lcm x)).factorization p - 1 ≤ _
    rw [Nat.factorization_lcm (hx i).ne' (Finset.lcm_ne_zero_iff.mpr (fun j _ => (hx j).ne'))]
    simp only [Finsupp.sup_apply]
    rcases le_total ((x i).factorization p) ((s.lcm x).factorization p) with h | h
    · rw [sup_eq_right.mpr h]
      omega
    · rw [sup_eq_left.mpr h]
      omega

/-- Any feasible sum has to pay for every prime-power factor of k!. -/
theorem lower_bound {k n : ℕ} (h : sumWithLcm k n) :
    k + ∑ p ∈ k.factorial.primeFactors, (p ^ k.factorial.factorization p - 1) ≤ n := by
  classical
  obtain ⟨r, hr, x, hx, hsum, heq⟩ := h
  have dvdL : k.factorial ∣ univ.lcm x := by
    rw [heq, Fin.prod_univ_eq_prod_range (fun i => r + i), ← Nat.ascFactorial_eq_prod_range]
    exact r.factorial_dvd_ascFactorial k
  have hnz : univ.lcm x ≠ 0 := lcm_ne_zero_iff.mpr (fun i _ => (hx i).ne')
  have h1 : (∑ p ∈ k.factorial.primeFactors, (p ^ k.factorial.factorization p - 1)) ≤
      ∑ i, ∑ p ∈ k.factorial.primeFactors, (p ^ (x i).factorization p - 1) := by
    rw [sum_comm]
    apply sum_le_sum
    intro p hp
    have hpow := Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos
      ((Nat.factorization_le_iff_dvd k.factorial_ne_zero hnz).mpr dvdL p)
    exact (Nat.sub_le_sub_right hpow 1).trans (prime_cost_lcm univ x hx p)
  have h2 := Finset.sum_le_sum (s := (univ : Finset (Fin k))) (fun i _ =>
    single_cost k.factorial.primeFactors (x i) (hx i) (fun _ h => Nat.prime_of_mem_primeFactors h))
  rw [sum_add_distrib, hsum] at h2
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h2
  omega

private lemma binary_fill (s d : ℕ) (h : d < 2 ^ s) :
    ∃ g : Fin s → ℕ, (∀ i, g i ≤ s) ∧ (∑ i, (2 : ℕ) ^ g i) = s + d := by
  induction s generalizing d with
  | zero =>
    have hd : d = 0 := by simpa using h
    subst d
    exact ⟨Fin.elim0, (fun i => i.elim0), by simp⟩
  | succ s ih =>
    have hp : 0 < (2 : ℕ) ^ s := pow_pos (by decide) _
    rw [pow_succ] at h
    have step : ∃ j e : ℕ, j ≤ s+1 ∧ e < 2^s ∧ 2^j + e = d+1 := by
      by_cases hlow : d < 2^s
      · exact ⟨0, d, by omega, hlow, by simp [Nat.add_comm]⟩
      by_cases hlast : d+1 = 2^s * 2
      · exact ⟨s+1, 0, by omega, hp, by rw [pow_succ]; omega⟩
      · exact ⟨s, d+1-2^s, by omega, by omega, by omega⟩
    obtain ⟨j,e,hj,he,hde⟩ := step
    obtain ⟨g,hg,hgSum⟩ := ih e he
    refine ⟨Fin.cons j g, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · simpa using hj
      · simpa using (hg i).trans (Nat.le_succ s)
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, hgSum]
      omega

private lemma primes_fit (k : ℕ) : k.factorial.primeFactors.card ≤ k := by
  have sub : k.factorial.primeFactors ⊆ Icc 1 k := by
    intro p hp
    have pp := Nat.prime_of_mem_primeFactors hp
    exact mem_Icc.mpr ⟨pp.one_le, pp.dvd_factorial.mp (Nat.dvd_of_mem_primeFactors hp)⟩
  simpa [Nat.card_Icc] using card_le_card sub

/-- A construction with k! as the common multiple. Each unused slot may hold any divisor of k!. -/
private lemma assemble (k : ℕ) (u : Fin (k - k.factorial.primeFactors.card) → ℕ)
    (hu : ∀ i, u i ∣ k.factorial) :
    sumWithLcm k ((∑ p ∈ k.factorial.primeFactors, p ^ k.factorial.factorization p) + ∑ i, u i) := by
  classical
  let P := k.factorial.primeFactors
  let I := (↥P) ⊕ Fin (k-P.card)
  let f : I → ℕ := Sum.elim (fun p : ↥P => (p : ℕ) ^ k.factorial.factorization p) u
  have cardI : Fintype.card I = k := by
    simp [I, P, Nat.add_sub_of_le (primes_fit k)]
  let e : Fin k ≃ I := Fintype.equivOfCardEq (by simpa using cardI.symm)
  have hf : ∀ i, f i ∣ k.factorial := by
    intro i
    cases i with
    | inl p => exact Nat.ordProj_dvd _ _
    | inr j => exact hu j
  refine ⟨1, by decide, fun i => f (e i), fun i => Nat.pos_of_dvd_of_pos (hf _) k.factorial_pos, ?_, ?_⟩
  · change (∑ i, f (e i)) = _
    rw [e.sum_comp]
    change (∑ i : (↥P ⊕ Fin (k-P.card)), f i) = _
    rw [Fintype.sum_sum_type]
    simp [f, P]
  · rw [Fin.prod_univ_eq_prod_range (fun i => 1+i), ← Nat.ascFactorial_eq_prod_range, Nat.one_ascFactorial]
    apply Nat.dvd_antisymm (Finset.lcm_dvd (fun i _ => hf (e i)))
    have hnz : (univ.lcm (fun i => f (e i))) ≠ 0 := Finset.lcm_ne_zero_iff.mpr
      (fun i _ => (Nat.pos_of_dvd_of_pos (hf (e i)) k.factorial_pos).ne')
    apply (Nat.factorization_le_iff_dvd k.factorial_ne_zero hnz).mp
    intro p
    by_cases hp : p ∈ P
    · apply ((Nat.prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization hnz).mp
      let j : I := Sum.inl ⟨p,hp⟩
      have hd := Finset.dvd_lcm (s := (univ : Finset (Fin k))) (f := fun i => f (e i)) (mem_univ (e.symm j))
      simpa [j,f] using hd
    · have hz : k.factorial.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
      simp [hz]

private lemma fill_slots {s t d : ℕ} (ht : t ≤ s) (hd : d < 2^t) :
    ∃ g : Fin s → ℕ, (∀ i, g i ≤ t) ∧ (∑ i, (2 : ℕ)^g i) = s+d := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ht
  induction m with
  | zero => simpa using binary_fill t d hd
  | succ m ih =>
    obtain ⟨g,hg,hs⟩ := ih (by omega)
    refine ⟨Fin.cons 0 g, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · simpa using hg j
    · change (∑ i : Fin ((t+m)+1), (2:ℕ) ^ (Fin.cons 0 g i)) = _
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, pow_zero, hs]
      omega

/-- The smallest value and each of the next 2^t - 1 values occur, with
t bounded by the number of free slots and by the exponent of 2 in k!. -/
theorem lcm_interval (k d : ℕ)
    (hd : d < 2 ^ min (k - k.factorial.primeFactors.card) (k.factorial.factorization 2)) :
    sumWithLcm k (k + (∑ p ∈ k.factorial.primeFactors, (p^k.factorial.factorization p-1)) + d) := by
  let P := k.factorial.primeFactors
  let s := k-P.card
  let t := min s (k.factorial.factorization 2)
  obtain ⟨g, hg, hsum⟩ := fill_slots (s := s) (t := t) (d := d) (min_le_left _ _) hd
  have hdiv (i : Fin s) : 2^(g i) ∣ k.factorial :=
    (Nat.pow_dvd_pow 2 ((hg i).trans (min_le_right _ _))).trans (Nat.ordProj_dvd _ _)
  have h := assemble k (fun i => 2^g i) hdiv
  have hpow : (∑ p ∈ P, p^k.factorial.factorization p) =
      (∑ p ∈ P, (p^k.factorial.factorization p - 1)) + P.card := by
    calc
      _ = ∑ p ∈ P, ((p^k.factorial.factorization p - 1)+1) := by
        apply sum_congr rfl
        intro p hp
        have hp' := pow_pos (Nat.prime_of_mem_primeFactors hp).pos (k.factorial.factorization p)
        omega
      _ = _ := by simp [sum_add_distrib]
  change sumWithLcm k ((∑ p ∈ P, p^k.factorial.factorization p) + ∑ i, 2^g i) at h
  rw [hsum, hpow] at h
  have hcard : P.card + s = k := Nat.add_sub_of_le (primes_fit k)
  convert h using 1
  dsimp only [P] at *
  omega

theorem least_lcm_sum (k : ℕ) :
    IsLeast {n | sumWithLcm k n}
      (k + ∑ p ∈ k.factorial.primeFactors, (p^k.factorial.factorization p-1)) :=
  ⟨by simpa using lcm_interval k 0 (pow_pos (by decide) _), fun _ h => lower_bound h⟩


private lemma odd_le_three_pow (m : ℕ) : 2*m+1 ≤ 3^m := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [pow_succ]
    omega

private lemma odd_prime_power_bound {p k : ℕ} (pp : p.Prime) (h : p ≠ 2) :
    p ^ k.factorial.factorization p ≤ 3^(k/2) := by
  obtain ⟨u, hu⟩ := pp.odd_of_ne_two h
  let e := k.factorial.factorization p
  have hval := Nat.sub_one_mul_factorization_factorial (n := k) pp
  have h₀ : (p-1)*e ≤ k := by dsimp [e]; omega
  have h₁ : p-1 = 2*u := by omega
  rw [h₁, Nat.mul_assoc] at h₀
  calc
    p ^ e ≤ (3^u)^e := Nat.pow_le_pow_left (by have := odd_le_three_pow u; omega) _
    _ = 3^(u*e) := (pow_mul _ _ _).symm
    _ ≤ 3^(k/2) := Nat.pow_le_pow_right (by decide) (by omega)

private lemma exponential_bound (m : ℕ) (hm : 20 ≤ m) :
    (2*m+4)*3^m ≤ 2^(2*m-1) := by
  induction m, hm using Nat.le_induction with
  | base => decide +kernel
  | succ m hm ih =>
    have ht : 2*(m+1)-1 = (2*m-1)+2 := by omega
    rw [pow_succ (3:ℕ), ht, pow_add]
    have hc : (2*(m+1)+4)*3 ≤ 4*(2*m+4) := by omega
    calc
      _ = ((2*(m+1)+4)*3)*3^m := by ring
      _ ≤ (4*(2*m+4))*3^m := Nat.mul_le_mul_right _ hc
      _ = 4*((2*m+4)*3^m) := by ring
      _ ≤ 4*2^(2*m-1) := Nat.mul_le_mul_left _ ih
      _ = _ := by ring

/-- The least feasible sum never exceeds the proposed exponential threshold. -/
theorem minimum_le_threshold (k : ℕ) (hk : 2 < k) :
    k + ∑ p ∈ k.factorial.primeFactors, (p^k.factorial.factorization p-1) ≤ 2^k-2 := by
  classical
  by_cases hsmall : k < 40
  · have table : ∀ j : Fin 40, 2 < j.val →
        j.val + ∑ p ∈ j.val.factorial.primeFactors, (p^j.val.factorial.factorization p-1) ≤ 2^j.val-2 := by
      decide +kernel
    exact table ⟨k,hsmall⟩ hk
  let m := k/2
  have hm : 20 ≤ m := by dsimp [m]; omega
  have hkm : 2*m ≤ k ∧ k ≤ 2*m+1 := by dsimp [m]; omega
  have binpos : 0 < ((2:ℕ).digits k).sum := by
    have hn : k ≠ 0 := by omega
    have hn' : (2:ℕ).digits k ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hn
    exact (Nat.pos_of_ne_zero (Nat.getLast_digit_ne_zero 2 hn)).trans_le
      (List.le_sum_of_mem (List.getLast_mem (l := (2:ℕ).digits k) (h := hn')))
  have twoExp := Nat.sub_one_mul_factorization_factorial (n := k) Nat.prime_two
  simp only [Nat.reduceSub, one_mul] at twoExp
  have twoBound := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
    (show k.factorial.factorization 2 ≤ k-1 by omega)
  have inP : 2 ∈ k.factorial.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two,Nat.prime_two.dvd_factorial.mpr (by omega),k.factorial_ne_zero⟩
  let S := k.factorial.primeFactors.erase 2
  have oddSum : (∑ p ∈ S, (p^k.factorial.factorization p-1)) ≤ k * 3^m := by
    calc
      _ ≤ ∑ _p ∈ S, 3^m := by
        apply sum_le_sum
        intro p hp
        have h := odd_prime_power_bound (k := k) (Nat.prime_of_mem_primeFactors (mem_of_mem_erase hp))
          (ne_of_mem_erase hp)
        dsimp only [m]
        omega
      _ = S.card * 3^m := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ ((show S.card ≤ k.factorial.primeFactors.card from card_erase_le).trans (primes_fit k))
  have full := add_sum_erase k.factorial.primeFactors (fun p => p^k.factorial.factorization p-1) inP
  change _ + (∑ p ∈ S, (p^k.factorial.factorization p-1)) = _ at full
  have hm3 := odd_le_three_pow m
  have h₀ : k + 2 ≤ 2*3^m := by omega
  have h₁ := Nat.mul_le_mul_right (3^m) (show k ≤ 2*m+2 by omega)
  have h₂ : k+k*3^m+2 ≤ (2*m+4)*3^m := by nlinarith only [h₀,h₁]
  have h₃ := (h₂.trans (exponential_bound m hm)).trans
    (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 2*m-1 ≤ k-1 by omega))
  have endpow : (2:ℕ)^k = 2^(k-1)*2 := by
    conv_lhs => rw [show k=k-1+1 by omega, pow_succ]
  omega


/-- The offsets from doubling one factor and halving a different one cover
all residues modulo 2k+1, as soon as four positions are available. -/
private lemma offsets (k u : ℕ) (hk : 4 ≤ k) (hu : u < 2*k+1) :
    ∃ a b : Fin k, a ≠ b ∧ 2 * a.val + (k-1) = u + b.val := by
  by_cases h : u < k-1
  · exact ⟨⟨0, by omega⟩, ⟨k-1-u, by omega⟩, (by intro he; have := congrArg Fin.val he; dsimp at this; omega), by dsimp; omega⟩
  let c := u - (k-1)
  have hc : c + (k-1) = u := by dsimp [c]; omega
  have hc' : c ≤ k+1 := by omega
  by_cases hz : c = 0
  · exact ⟨⟨1, by omega⟩, ⟨2, by omega⟩, by intro he; have := congrArg Fin.val he; simp at this, by dsimp; omega⟩
  by_cases ho : c = 1
  · exact ⟨⟨2, by omega⟩, ⟨3, by omega⟩, by intro he; have := congrArg Fin.val he; simp at this, by dsimp; omega⟩
  let v := (c+1)/2
  let w := 2*v-c
  have hb : v < k ∧ w < k ∧ v ≠ w ∧ 2*v = c+w := by dsimp [v,w]; omega
  exact ⟨⟨v,hb.1⟩, ⟨w,hb.2.1⟩, fun e => hb.2.2.1 (congrArg Fin.val e), by dsimp; omega⟩

/-- Double the factor at a and halve the factor at b. The product is
preserved, and the offset identity makes the new sum exactly n. -/
private lemma transfer {k r n : ℕ} (hr : 0 < r) (a b : Fin k) (hab : a ≠ b)
    (hrel : 2*n + b.val = 2*(k*r) + r + 2*(∑ i : Fin k, i.val) + 2*a.val) :
    sumWithProduct k n := by
  classical
  let f (i : Fin k) := r + i.val
  let x (i : Fin k) := if i = a then 2*f a else if i = b then f b / 2 else f i
  let s := (univ.erase a).erase b
  have hin : b ∈ (univ : Finset (Fin k)).erase a := by simp [hab.symm]
  have sum_split (g : Fin k → ℕ) : ∑ i, g i = g a + (g b + ∑ i ∈ s, g i) := by
    have h₁ := add_sum_erase univ g (mem_univ a)
    have h₂ := add_sum_erase (univ.erase a) g hin
    dsimp [s]
    omega
  have prod_split (g : Fin k → ℕ) : ∏ i, g i = g a * (g b * ∏ i ∈ s, g i) := by
    dsimp [s]
    rw [mul_prod_erase (univ.erase a) g hin, mul_prod_erase univ g (mem_univ a)]
  have rest : ∀ i ∈ s, x i = f i := by
    intro i hi
    have h₁ := ne_of_mem_erase (mem_of_mem_erase hi)
    have h₂ := ne_of_mem_erase hi
    simp [x, h₁, h₂]
  have ha : x a = 2*f a := by simp [x]
  have hb : x b = f b / 2 := by simp [x,hab.symm]
  have hbase : ∑ i, f i = k*r + ∑ i : Fin k, i.val := by simp [f,sum_add_distrib]
  have heven : 2*(f b/2) = f b := by dsimp [f]; omega
  refine ⟨r, hr, x, ?_, ?_, ?_⟩
  · intro i
    by_cases h₁ : i = a
    · subst i; rw [ha]; dsimp [f]; omega
    by_cases h₂ : i = b
    · subst i; rw [hb]; dsimp [f] at *; omega
    · simp [x,h₁,h₂,f]; omega
  · rw [sum_split x, ha, hb, sum_congr rfl rest]
    rw [sum_split f] at hbase
    dsimp [f] at *
    omega
  · change (∏ i, x i) = ∏ i, f i
    rw [prod_split x, prod_split f, ha, hb, prod_congr rfl rest]
    calc
      2 * f a * (f b / 2 * ∏ i ∈ s, f i) = f a * ((2 * (f b / 2)) * ∏ i ∈ s, f i) := by ring
      _ = _ := by rw [heven]

/-- All n satisfying 2n ≥ k²+2 have a product representation, for k ≥ 4. -/
theorem product_tail (k n : ℕ) (hk : 4 ≤ k) (hn : k*k+2 ≤ 2*n) :
    sumWithProduct k n := by
  let T := ∑ i : Fin k, i.val
  have triangle (j : ℕ) : 2 * (∑ i : Fin j, i.val) + j = j*j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      nlinarith only [ih]
  have ht : 2*T+k = k*k := triangle k
  let v := 2*n+(k-1)-2*T
  let r := v/(2*k+1)
  let u := v%(2*k+1)
  have hv : 2*k+1 ≤ v := by dsimp [v]; omega
  have hr : 0 < r := Nat.div_pos hv (by omega)
  have hu : u < 2*k+1 := Nat.mod_lt _ (by omega)
  obtain ⟨a,b,hab,hab'⟩ := offsets k u hk hu
  have hv' : u + (2*k+1)*r = v := Nat.mod_add_div _ _
  have hmul : (2*k+1)*r = 2*(k*r)+r := by ring
  apply transfer hr a b hab
  change 2*n+b.val = 2*(k*r)+r+2*T+2*a.val
  dsimp only [v] at hv'
  omega

/-- We can rule out a short total by charging each mandatory prime factor
to the summand that supplies it. A second choice of weights handles k = 9. -/
private lemma product_exclusion (k M L A B C D : ℕ) (hM : M ≤ 39)
    (cost : ∀ j : Fin 39, 0 < j.val →
      A*j.val.factorization 2+B*j.val.factorization 3+
      C*j.val.factorization 5+D*j.val.factorization 7 ≤ j.val+L)
    (target : M+k*L ≤ A*k.factorial.factorization 2+B*k.factorial.factorization 3+
      C*k.factorial.factorization 5+D*k.factorial.factorization 7)
    {n : ℕ} (hn : n < M) : ¬ sumWithProduct k n := by
  rintro ⟨r,hr,x,hx,hs,hprod⟩
  have hd : k.factorial ∣ ∏ i, x i := by
    rw [hprod, Fin.prod_univ_eq_prod_range (fun i => r+i), ← Nat.ascFactorial_eq_prod_range]
    exact r.factorial_dvd_ascFactorial k
  have nz : ∏ i, x i ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => (hx i).ne')
  have factors (p : ℕ) : k.factorial.factorization p ≤ ∑ i, (x i).factorization p := by
    have h := (Nat.factorization_le_iff_dvd k.factorial_ne_zero nz).mpr hd p
    rw [Nat.factorization_prod (fun i _ => (hx i).ne'), Finsupp.finsetSum_apply] at h
    exact h
  have bound (i : Fin k) : x i ≤ n := by
    rw [← hs]
    exact Finset.single_le_sum (fun j _ => Nat.zero_le (x j)) (mem_univ i)
  have h := Finset.sum_le_sum (s := (univ : Finset (Fin k))) (fun i _ =>
    cost ⟨x i, by have := bound i; omega⟩ (hx i))
  dsimp only at h
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hs, Finset.sum_const,
    card_univ, Fintype.card_fin, smul_eq_mul] at h
  have h₂ := Nat.mul_le_mul_left A (factors 2)
  have h₃ := Nat.mul_le_mul_left B (factors 3)
  have h₅ := Nat.mul_le_mul_left C (factors 5)
  have h₇ := Nat.mul_le_mul_left D (factors 7)
  omega

private lemma small_cost : ∀ j : Fin 39, 0 < j.val →
    2*j.val.factorization 2+3*j.val.factorization 3+
    5*j.val.factorization 5+7*j.val.factorization 7 ≤ j.val+0 := by decide +kernel

private lemma nine_cost : ∀ j : Fin 39, 0 < j.val →
    3*j.val.factorization 2+5*j.val.factorization 3+
    7*j.val.factorization 5+9*j.val.factorization 7 ≤ j.val+2 := by decide +kernel

/-- These six thresholds in Sun's question hold exactly, for all totals n. -/
theorem product_thresholds (k M : ℕ)
    (h : (k,M) ∈ ([(4,9),(5,14),(6,19),(7,26),(8,32),(9,39)] : List (ℕ × ℕ))) (n : ℕ) :
    sumWithProduct k n ↔ M ≤ n := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  constructor
  · intro hp
    by_contra! hn
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    all_goals first
      | exact product_exclusion _ _ 0 2 3 5 7 (by decide) small_cost (by decide +kernel) hn hp
      | exact product_exclusion _ _ 2 3 5 7 9 (by decide) nine_cost (by decide +kernel) hn hp
  · intro hn
    have hk : 4 ≤ k := by rcases h with h|h|h|h|h|h <;> omega
    by_cases hlarge : k*k+2 ≤ 2*n
    · exact product_tail k n hk hlarge
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    all_goals try omega
    · have he : n = 32 := by omega
      subst n
      exact ⟨1, by decide, ![2,3,3,4,4,4,5,7], by decide +kernel, by decide +kernel, by decide +kernel⟩
    · have he : n = 39 ∨ n = 40 ∨ n = 41 := by omega
      rcases he with rfl|rfl|rfl
      · exact ⟨1, by decide, ![3,3,3,4,4,4,5,6,7], by decide +kernel, by decide +kernel, by decide +kernel⟩
      · exact ⟨1, by decide, ![2,3,3,4,4,5,6,6,7], by decide +kernel, by decide +kernel, by decide +kernel⟩
      · exact ⟨1, by decide, ![2,2,3,4,5,6,6,6,7], by decide +kernel, by decide +kernel, by decide +kernel⟩


private lemma gcd_lcm_nat {a b c : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    a.gcd (b.lcm c) = (a.gcd b).lcm (a.gcd c) := by
  have ab : a.gcd b ≠ 0 := Nat.gcd_ne_zero_left ha
  have ac : a.gcd c ≠ 0 := Nat.gcd_ne_zero_left ha
  have bc := Nat.lcm_ne_zero hb hc
  apply Nat.eq_of_factorization_eq' (Nat.gcd_ne_zero_left ha) (Nat.lcm_ne_zero ab ac)
  rw [Nat.factorization_gcd ha bc, Nat.factorization_lcm hb hc,
    Nat.factorization_lcm ab ac, Nat.factorization_gcd ha hb, Nat.factorization_gcd ha hc]
  ext p
  simp only [Finsupp.inf_apply, Finsupp.sup_apply]
  exact inf_sup_left (a.factorization p) (b.factorization p) (c.factorization p)

private lemma gcd_fin_lcm {ι : Type*} (s : Finset ι) (x : ι → ℕ)
    (a : ℕ) (ha : a ≠ 0) (hx : ∀ i, x i ≠ 0) :
    a.gcd (s.lcm x) = s.lcm (fun i => a.gcd (x i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [lcm_insert,lcm_insert]
    change a.gcd ((x j).lcm (s.lcm x)) = (a.gcd (x j)).lcm _
    rw [gcd_lcm_nat ha (hx j) (lcm_ne_zero_iff.mpr (fun i _ => hx i)),ih]

/-- The quotient of a product by its LCM is determined by the pairwise gcds. -/
private lemma cross_lcm {ι : Type*} (s : Finset ι) (x y : ι → ℕ)
    (hx : ∀ i, x i ≠ 0) (hy : ∀ i, y i ≠ 0)
    (pairs : ∀ i j, i ≠ j → (x i).gcd (x j) = (y i).gcd (y j)) :
    (∏ i ∈ s, x i) * s.lcm y = (∏ i ∈ s, y i) * s.lcm x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    have hcommon : (x j).gcd (s.lcm x) = (y j).gcd (s.lcm y) := by
      rw [gcd_fin_lcm s x _ (hx j) hx, gcd_fin_lcm s y _ (hy j) hy]
      apply Finset.lcm_congr rfl
      intro i hi
      exact pairs j i (fun h => hj (h ▸ hi))
    let g := (x j).gcd (s.lcm x)
    have xmul : g * (x j).lcm (s.lcm x) = x j * s.lcm x := Nat.gcd_mul_lcm _ _
    have ymul : g * (y j).lcm (s.lcm y) = y j * s.lcm y := by
      dsimp [g]; rw [hcommon,Nat.gcd_mul_lcm]
    rw [prod_insert hj,prod_insert hj,lcm_insert,lcm_insert]
    change x j * (∏ i ∈ s, x i) * (y j).lcm (s.lcm y) =
      y j * (∏ i ∈ s, y i) * (x j).lcm (s.lcm x)
    apply Nat.mul_left_cancel (show 0 < g from Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero (hx j)))
    calc
      _ = x j * (∏ i ∈ s, x i) * (g * (y j).lcm (s.lcm y)) := by ring
      _ = x j * y j * ((∏ i ∈ s, x i) * s.lcm y) := by rw [ymul]; ring
      _ = x j * y j * ((∏ i ∈ s, y i) * s.lcm x) := by rw [ih]
      _ = y j * (∏ i ∈ s, y i) * (g * (x j).lcm (s.lcm x)) := by rw [xmul]; ring
      _ = _ := by ring

/-- A common factor of two scaled entries divides the determinant of their
two linear polynomials. -/
private lemma gcd_scaled_bound (a b r i j : ℕ) (h : i ≤ j) :
    (a*(r+i)).gcd (b*(r+j)) ∣ a*b*(j-i) := by
  let g := (a*(r+i)).gcd (b*(r+j))
  have hi : g ∣ b*(a*(r+i)) := dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _
  have hj : g ∣ a*(b*(r+j)) := dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _
  have eqn : a*(b*(r+j)) = b*(a*(r+i))+a*b*(j-i) := by
    have eqj : r+j = (r+i)+(j-i) := by omega
    rw [eqj]; ring
  rw [eqn] at hj
  exact (Nat.dvd_add_right hi).mp hj

private lemma gcd_mod_stable {x y x' y' C : ℕ}
    (h : x ≡ x' [MOD C]) (h' : y ≡ y' [MOD C])
    (g : x.gcd y ∣ C) (g' : Nat.gcd x' y' ∣ C) : x.gcd y = Nat.gcd x' y' := by
  have part {a b c d : ℕ} (u : a ≡ c [MOD C]) (v : b ≡ d [MOD C]) (e : a.gcd b ∣ C) :
      a.gcd b ∣ c.gcd d := by
    apply Nat.dvd_gcd
    · apply Nat.modEq_zero_iff_dvd.mp
      exact ((u.of_dvd e).symm.trans (Nat.modEq_zero_iff_dvd.mpr (Nat.gcd_dvd_left a b)))
    · apply Nat.modEq_zero_iff_dvd.mp
      exact ((v.of_dvd e).symm.trans (Nat.modEq_zero_iff_dvd.mpr (Nat.gcd_dvd_right a b)))
  exact Nat.dvd_antisymm (part h h' g) (part h.symm h'.symm g')

private lemma periodic_pair (a b r d t i j : ℕ) (hij : i ≤ j)
    (had : a*(j-i) ∣ d) (hbd : b*(j-i) ∣ d) :
    (a*(r+i)).gcd (b*(r+j)) = (a*(r+d*t+i)).gcd (b*(r+d*t+j)) := by
  let C := a*b*(j-i)
  have ha : C ∣ a*d*t := by
    have h := Nat.mul_dvd_mul_left a hbd
    exact dvd_mul_of_dvd_left (by simpa [C,Nat.mul_assoc] using h) _
  have hb : C ∣ b*d*t := by
    have h := Nat.mul_dvd_mul_left b had
    exact dvd_mul_of_dvd_left (by simpa [C,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using h) _
  have move (v z : ℕ) (hd : C ∣ v*d*t) :
      v*(r+z) ≡ v*(r+d*t+z) [MOD C] := by
    have h := (Nat.ModEq.refl (v*(r+z))).add (Nat.modEq_zero_iff_dvd.mpr hd).symm
    convert h using 1 <;> ring
  exact gcd_mod_stable (move a i ha) (move b j hb)
    (gcd_scaled_bound a b r i j hij) (gcd_scaled_bound a b (r+d*t) i j hij)

/-- A certified pattern at one starting point gives an infinite progression
of LCM representations. The shift only needs to clear the weighted distances
between positions. -/
private lemma scaled_progression {k : ℕ} (a : Fin k → ℕ) {r d : ℕ}
    (apos : ∀ i, 0 < a i) (rpos : 0 < r)
    (step : ∀ i j : Fin k, i < j →
      a i * (j.val-i.val) ∣ d ∧ a j * (j.val-i.val) ∣ d)
    (base : univ.lcm (fun i => a i*(r+i.val)) = ∏ i : Fin k, (r+i.val))
    (t : ℕ) :
    sumWithLcm k ((∑ i, a i*(r+i.val)) + ((∑ i, a i)*d)*t) := by
  classical
  let x (i : Fin k) := a i*(r+i.val)
  let R := r+d*t
  let y (i : Fin k) := a i*(R+i.val)
  have xpos (i : Fin k) : 0 < x i := Nat.mul_pos (apos i) (by omega)
  have ypos (i : Fin k) : 0 < y i := Nat.mul_pos (apos i) (by dsimp [R]; omega)
  have pair (i j : Fin k) (h : i < j) : (x i).gcd (x j) = (y i).gcd (y j) :=
    periodic_pair (a i) (a j) r d t i j h.le (step i j h).1 (step i j h).2
  have pairs (i j : Fin k) (h : i ≠ j) : (x i).gcd (x j) = (y i).gcd (y j) := by
    rcases lt_or_gt_of_ne h with hlt | hgt
    · exact pair i j hlt
    · simpa only [Nat.gcd_comm] using pair j i hgt
  have h := cross_lcm univ x y (fun i => (xpos i).ne') (fun i => (ypos i).ne') pairs
  have ex : (∏ i, x i) = (∏ i, a i)*(∏ i : Fin k, (r+i.val)) := Finset.prod_mul_distrib
  have ey : (∏ i, y i) = (∏ i, a i)*(∏ i : Fin k, (R+i.val)) := Finset.prod_mul_distrib
  change univ.lcm x = _ at base
  rw [ex,ey,base] at h
  refine ⟨R,by dsimp [R]; omega,y,ypos,?_,?_⟩
  · have eqn (i : Fin k) : y i = a i*(r+i.val) + a i*(d*t) := by dsimp [y,R]; ring
    simp_rw [eqn,Finset.sum_add_distrib,← Finset.sum_mul]
    ring
  · have pos : 0 < ∏ i, x i := Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr (fun i _ => (xpos i).ne'))
    rw [ex] at pos
    apply Nat.mul_left_cancel pos
    calc
      _ = _ := h
      _ = _ := by ring

/-- A mask records good starting positions modulo e. Test those positions
over a full safe shift d, then use the same mask for arbitrarily large sums. -/
private lemma masked_pattern {k M s b d e bits R₀ : ℕ} (a : Fin k → ℕ)
    (hs : s = ∑ i, a i) (hb : b = ∑ i : Fin k, a i*i.val)
    (dpos : 0 < d) (ed : e ∣ d) (seM : s*e ∣ M)
    (apos : ∀ i, 0 < a i)
    (dist : ∀ i j : Fin k, i < j →
      a i*(j.val-i.val) ∣ d ∧ a j*(j.val-i.val) ∣ d)
    (base : ∀ j : Fin d, bits.testBit ((j.val+1)%e) = true →
      univ.lcm (fun i : Fin k => a i*(j.val+1+i.val)) = ∏ i : Fin k, (j.val+1+i.val))
    (hR : 0 < R₀) (hit : bits.testBit (R₀%e) = true) (q : ℕ) :
    sumWithLcm k (s*R₀+b+M*q) := by
  obtain ⟨v, hv⟩ := seM
  let R := R₀+e*(v*q)
  have rp : 0 < R := by dsimp [R]; omega
  let j : Fin d := ⟨(R-1)%d,Nat.mod_lt _ dpos⟩
  let r := j.val+1
  let t := (R-1)/d
  have eqR : R=r+d*t := by
    have := Nat.mod_add_div (R-1) d
    dsimp [r,j,t]
    omega
  have modR : R ≡ R₀ [MOD e] := by simp [R,Nat.ModEq]
  have modr : R ≡ r [MOD e] := by
    rw [eqR]
    simpa using (Nat.ModEq.refl r).add (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left ed t))
  have congr : r%e=R₀%e := modr.symm.trans modR
  have got := scaled_progression a (r := r) apos (by dsimp [r]; omega) dist
    (base j (congr ▸ hit)) t
  have first : (∑ i : Fin k, a i*(r+i.val)) = s*r+b := by
    simp [Nat.mul_add,Finset.sum_add_distrib,Finset.sum_mul,hs,hb]
  rw [first,← hs] at got
  convert got using 1
  calc
    s*R₀+b+M*q = s*R+b := by dsimp [R]; rw [hv]; ring
    _ = s*r+b+s*d*t := by rw [eqR]; ring

private lemma check_by_classes {d e bits : ℕ} (he : 0 < e) (ed : e ∣ d) (P : ℕ → Prop)
    (check : ∀ u : Fin e, bits.testBit ((u.val+1)%e) = true →
      ∀ z : Fin (d/e), P (u.val+1+e*z.val)) :
    ∀ j : Fin d, bits.testBit ((j.val+1)%e) = true → P (j.val+1) := by
  intro j good
  let u : Fin e := ⟨j.val%e,Nat.mod_lt _ he⟩
  let z : Fin (d/e) := ⟨j.val/e,(Nat.div_lt_iff_lt_mul he).mpr (by rw [Nat.div_mul_cancel ed]; exact j.isLt)⟩
  have split : u.val+1+e*z.val = j.val+1 := by
    have := Nat.mod_add_div j.val e
    dsimp [u,z]
    omega
  have rem : (u.val+1)%e = (j.val+1)%e := by
    change (j.val%e+1)%e = (j.val+1)%e
    exact Nat.mod_add_mod _ _ _
  exact split ▸ check u (rem ▸ good) z

/-- A row consists of slope, intercept, safe shift, mask period, mask,
and the individual multipliers. Its two finite checks validate the
arithmetic identity and cover a common period of possible sums. -/
private lemma certified_patterns (k M B H C : ℕ)
    (rows : Array (ℕ × ℕ × ℕ × ℕ × ℕ × (Fin k → ℕ))) (pick : ℕ → ℕ)
    (hM : 0 < M) (hH : 0 < H) (divides : H ∣ M)
    (rowCheck : ∀ idx : Fin rows.size, (fun ⟨s,b,d,e,bits,a⟩ =>
      decide (s = ∑ i, a i) && decide (b = ∑ i : Fin k, a i*i.val) &&
      decide (0 < d ∧ 0 < e ∧ e ∣ d ∧ s*e ∣ M ∧
        (∀ i, 0 < a i) ∧
        (∀ i j : Fin k, i < j → a i*(j.val-i.val) ∣ d ∧ a j*(j.val-i.val) ∣ d) ∧
        (∀ u : Fin e, bits.testBit ((u.val+1)%e) = true → ∀ z : Fin (d/e),
          let r := u.val+1+e*z.val
          univ.lcm (fun i : Fin k => a i*(r+i.val)) = ∏ i : Fin k, (r+i.val)))) rows[idx.val] = true)
    (coverage : ∀ j : Fin (M/H), (if h : pick j.val < rows.size then
      (fun ⟨s,b,_,e,bits,_⟩ =>
        let n := B+C+H*j.val
        let r := (n-b)/s
        decide (0 < r ∧ s*r+b=n) && bits.testBit (r%e)) rows[pick j.val]
      else false) = true)
    (n : ℕ) (hn : B ≤ n) (inClass : (n-B)%H=C) : sumWithLcm k n := by
  let z : Fin M := ⟨(n-B)%M,Nat.mod_lt _ hM⟩
  let j : Fin (M/H) := ⟨z.val/H,(Nat.div_lt_iff_lt_mul hH).mpr
    (by rw [Nat.div_mul_cancel divides]; exact z.isLt)⟩
  have zrem : z.val%H=C := by
    change ((n-B)%M)%H=C
    rwa [Nat.mod_mod_of_dvd _ divides]
  have split : z.val=C+H*j.val := by
    have := Nat.mod_add_div z.val H
    dsimp only [j]
    omega
  let q := (n-B)/M
  have whole : n = (B+C+H*j.val)+M*q := by
    have := Nat.mod_add_div (n-B) M
    change (n-B)%M = C+H*j.val at split
    dsimp only [q]
    omega
  have hit := coverage j
  by_cases key : pick j.val < rows.size
  swap
  · simp [key] at hit
  rw [dif_pos key] at hit
  have check := rowCheck ⟨pick j.val,key⟩
  dsimp only at check
  generalize hrow : rows[pick j.val] = row at hit check
  rcases row with ⟨s,b,d,e,bits,a⟩
  simp only [Bool.and_eq_true,decide_eq_true_eq] at check hit
  obtain ⟨⟨hs,hb⟩,dpos,epos,ed,seM,apos,dist,base⟩ := check
  obtain ⟨⟨hR,hrsum⟩,hbit⟩ := hit
  rw [whole,← hrsum]
  have checked := check_by_classes epos ed
    (fun r => univ.lcm (fun i : Fin k => a i*(r+i.val)) = ∏ i : Fin k, (r+i.val)) base
  exact masked_pattern a hs hb dpos ed seM apos dist checked hR hbit q

/-- The first consecutive-product witnesses fill the finite interval
between the proved minimum and the start of the periodic cover. -/
private lemma finite_lcm_table {k N : ℕ}
    (rows : List (ℕ × (Fin k → ℕ)))
    (check : ∀ j : Fin rows.length, let z := rows[j.val]
      0 < z.1 ∧ (∀ i, 0 < z.2 i) ∧ (∑ i, z.2 i) = N+j.val ∧
      univ.lcm z.2 = ∏ i : Fin k, (z.1+i.val))
    {n : ℕ} (lo : N ≤ n) (hi : n < N+rows.length) : sumWithLcm k n := by
  let j : Fin rows.length := ⟨n-N,by omega⟩
  obtain ⟨hr,hpos,hs,hl⟩ := check j
  exact ⟨_,hr,_,hpos,hs.trans (by dsimp [j]; omega),hl⟩


/-- Every feasible LCM sum lies on an infinite arithmetic progression of
feasible sums. Strip the old consecutive factor from each new one. The
resulting quotients are pairwise coprime and are all coprime to the old LCM. -/
theorem extend_lcm_witness {k n : ℕ} (hk : 0 < k) (hn : sumWithLcm k n) :
    ∃ step : ℕ, 0 < step ∧ ∀ t : ℕ, sumWithLcm k (n+step*t) := by
  classical
  obtain ⟨r,hr,x,hx,sumOld,lcmOld⟩ := hn
  let D := ∏ i : Fin k, (r+i.val)
  have posD : 0 < D := Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr
    (fun i _ => (show r+i.val ≠ 0 by omega)))
  have divides (i : Fin k) : r+i.val ∣ D := Finset.dvd_prod_of_mem _ (mem_univ i)
  have xdiv (i : Fin k) : x i ∣ D :=
    (Finset.dvd_lcm (s := univ) (f := x) (mem_univ i)).trans lcmOld.dvd
  have fact : k.factorial ∣ D := by
    dsimp [D]
    rw [Fin.prod_univ_eq_prod_range (fun i => r+i),← Nat.ascFactorial_eq_prod_range]
    exact r.factorial_dvd_ascFactorial k
  let c (i : Fin k) := D*(D/(r+i.val))
  let step := ∑ i, x i*c i
  have cpos (i : Fin k) : 0 < c i := Nat.mul_pos posD
    (Nat.div_pos (Nat.le_of_dvd posD (divides i)) (by omega))
  let i₀ : Fin k := ⟨0,hk⟩
  have posStep : 0 < step := (Nat.mul_pos (hx i₀) (cpos i₀)).trans_le
    (Finset.single_le_sum (fun j _ => Nat.zero_le (x j*c j)) (mem_univ i₀))
  refine ⟨step,posStep,?_⟩
  intro t
  let R := r+D*D*t
  let y (i : Fin k) := 1+c i*t
  have ypos (i : Fin k) : 0 < y i := by dsimp [y]; omega
  have eqn (i : Fin k) : (r+i.val)*y i=R+i.val := by
    have hi := Nat.mul_div_cancel' (divides i)
    dsimp [R,y,c]
    calc
      _ = r+i.val+D*((r+i.val)*(D/(r+i.val)))*t := by ring
      _ = _ := by rw [hi]; ring
  have yD (i : Fin k) : (y i).Coprime D := by
    have he : y i = 1+((D/(r+i.val))*t)*D := by dsimp [y,c]; ring
    rw [he,Nat.coprime_add_mul_right_left]
    exact Nat.coprime_one_left _
  have pbetween (i j : Fin k) (h : i < j) : (y i).Coprime (y j) := by
    apply Nat.coprime_of_dvd
    intro p pp hi hj
    have di : p ∣ R+i.val := eqn i ▸ (hi.trans (dvd_mul_left _ _))
    have dj : p ∣ R+j.val := eqn j ▸ (hj.trans (dvd_mul_left _ _))
    have gap : p ∣ j.val-i.val := by
      have add : R+i.val+(j.val-i.val) = R+j.val := by omega
      apply (Nat.dvd_add_right di).mp
      rwa [add]
    have bound := Nat.le_of_dvd (show 0 < j.val-i.val by omega) gap
    have pD := (pp.dvd_factorial.mpr (show p ≤ k by omega)).trans fact
    exact (Nat.not_coprime_of_dvd_of_dvd pp.one_lt hi pD) (yD i)
  have yp (i j : Fin k) (h : i ≠ j) : (y i).Coprime (y j) := by
    rcases lt_or_gt_of_ne h with lt|gt
    · exact pbetween i j lt
    · exact (pbetween j i gt).symm
  have common (i j : Fin k) (ne : i ≠ j) :
      (x i).gcd (x j) = (x i*y i).gcd (x j*y j) := by
    have hc : (y i).Coprime (x j*y j) := Nat.coprime_mul_iff_right.mpr
      ⟨(yD i).coprime_dvd_right (xdiv j),yp i j ne⟩
    rw [Nat.Coprime.gcd_mul_right_cancel _ hc, Nat.gcd_comm (x i) (x j*y j),
      Nat.Coprime.gcd_mul_right_cancel _ ((yD j).coprime_dvd_right (xdiv i)), Nat.gcd_comm]
  have he := cross_lcm univ x (fun i => x i*y i) (fun i => (hx i).ne')
    (fun i => (Nat.mul_pos (hx i) (ypos i)).ne') common
  have nx : 0 < ∏ i, x i := Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr (fun i _ => (hx i).ne'))
  have newLCM : univ.lcm (fun i => x i*y i) = D * ∏ i, y i := by
    apply Nat.mul_left_cancel nx
    rw [he,Finset.prod_mul_distrib,lcmOld]
    change _ * _ * D = _ * (D * _)
    ring
  refine ⟨R,by dsimp [R]; omega,fun i => x i*y i,fun i => Nat.mul_pos (hx i) (ypos i),?_,?_⟩
  · have split (i : Fin k) : x i*y i = x i+x i*c i*t := by dsimp [y]; ring
    simp_rw [split,Finset.sum_add_distrib,← Finset.sum_mul,sumOld]
    rfl
  · rw [newLCM]
    dsimp only [D]
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun i _ => eqn i)

/-- One progression through a represented total gives a uniform bound on
the size of every later gap, including for numbers of summands outside
the finite threshold table. -/
theorem lcm_bounded_gaps {k n₀ : ℕ} (hk : 0 < k) (start : sumWithLcm k n₀) :
    ∃ B : ℕ, 0 < B ∧ ∀ n : ℕ, n₀ ≤ n →
      ∃ m : ℕ, n ≤ m ∧ m < n+B ∧ sumWithLcm k m := by
  obtain ⟨B,hB,progression⟩ := extend_lcm_witness hk start
  refine ⟨B,hB,?_⟩
  intro n hn
  let q := (n-n₀)/B
  let m := n₀+B*q
  have around : m ≤ n ∧ n < m+B := by
    have h₁ := Nat.mod_add_div (n-n₀) B
    have h₂ := Nat.mod_lt (n-n₀) hB
    dsimp [m,q]
    omega
  by_cases eqn : m = n
  · exact ⟨m,eqn.ge,by omega,progression q⟩
  · refine ⟨m+B,by omega,by omega,?_⟩
    have next := progression (q+1)
    simpa only [Nat.mul_add,Nat.mul_one,Nat.add_assoc,m] using next




set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private lemma lcm_3_class_0 (n : ℕ) (hn : 15 ≤ n) (hc : (n-15)%1 = 0) :
    sumWithLcm 3 n := by
  let rows : Array (ℕ × ℕ × ℕ × ℕ × ℕ × (Fin 3 → ℕ)) :=
    #[(5,5,4,1,0x1,![2,1,2]),
     (5,6,4,4,0x4,![1,2,2]),
     (4,5,4,4,0xe,![1,1,2]),
     (3,3,2,2,0x2,![1,1,1]),
     (4,3,4,4,0xb,![2,1,1]),
     (6,3,8,8,0x8,![4,1,1]),
     (5,7,6,6,0x28,![1,1,3]),
     (10,6,12,6,0x14,![6,2,2]),
     (6,9,8,8,0x8,![1,1,4]),
     (5,3,6,6,0x22,![3,1,1]),
     (10,14,12,6,0x5,![2,2,6]),
     (8,13,12,12,0xa28,![1,1,6]),
     (8,3,12,12,0x8a2,![6,1,1]),
     (5,4,4,4,0x1,![2,2,1])]
  let packed : Array ℕ := #[0x70dc32049b30a2640298703465043210,0x3210a234059430d4620c92103b640234,0x23c70d43b049230a26c029470346204,0x620c3210ab34029430d8620495103264,0x3268023470d432049230a2640b947034,
     0x703c62043b10a234029c30d46b049210,0x921032640b3470d432089230a5640294,0x298703465043210a23c029430d46204,0x620c92103b64023470dc32049b30a264,0xa26c0294703462043210a234059430d4,
     0x30d8620495103264023c70d43b049230,0x9230a2640b947034620c3210ab340294,0x29c30d46b0492103268023470d43204,0x32089230a5640294703c62043b10a234,0xa23c029430d46204921032640b3470d4]
  let pick (j : ℕ) := ((packed[j/32]?.getD 0) >>> (4*(j%32))) % 16
  exact certified_patterns 3 480 15 1 0 rows pick (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) n hn hc

/-- Every total at or above the minimum is represented for 3 summands. -/
theorem lcm_3_above (n : ℕ) (hn : 6 ≤ n) : sumWithLcm 3 n := by
  by_cases low : n < 15
  · let small : List (ℕ × (Fin 3 → ℕ)) :=
      [(1,![1,2,3]),
       (1,![2,2,3]),
       (1,![1,1,6]),
       (1,![1,2,6]),
       (1,![1,3,6]),
       (1,![2,3,6]),
       (1,![3,3,6]),
       (1,![1,6,6]),
       (1,![2,6,6])]
    exact finite_lcm_table (N := 6) small (by decide +kernel) hn (by change n < 6+9; omega)
  exact lcm_3_class_0 n (by omega) (Nat.mod_one _)


set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private lemma lcm_4_class_0 (n : ℕ) (hn : 14 ≤ n) (hc : (n-14)%3 = 0) :
    sumWithLcm 4 n := by
  let rows : Array (ℕ × ℕ × ℕ × ℕ × ℕ × (Fin 4 → ℕ)) :=
    #[(5,9,12,12,0x2,![1,1,1,2]),
     (6,11,12,12,0x426,![1,1,2,2]),
     (6,8,12,6,0x14,![2,1,2,1]),
     (10,16,24,12,0x92,![2,2,4,2]),
     (10,9,24,24,0x4,![4,4,1,1]),
     (10,15,36,4,0xc,![3,2,2,3]),
     (15,23,36,4,0x7,![6,1,2,6]),
     (12,20,12,3,0x4,![2,2,6,2]),
     (12,23,36,4,0x6,![3,1,2,6]),
     (12,14,36,18,0x228a,![3,6,1,2]),
     (10,9,36,36,0x20120020,![6,1,1,2]),
     (5,7,12,12,0x800,![1,2,1,1]),
     (12,17,36,36,0x90098098,![2,6,1,3]),
     (10,7,36,36,0x80080090,![6,2,1,1]),
     (10,21,36,36,0x100120100,![2,1,1,6]),
     (12,11,36,36,0x100101101,![6,2,3,1]),
     (10,10,24,12,0x400,![4,3,2,1]),
     (10,19,24,24,0x400,![1,3,2,4]),
     (10,17,36,36,0x1000,![2,2,3,3]),
     (12,17,36,36,0x8800800,![3,2,6,1]),
     (15,26,48,48,0x20000,![1,4,8,2]),
     (9,11,12,12,0x80,![1,6,1,1]),
     (9,14,24,12,0x2,![1,4,2,2]),
     (9,14,12,12,0x920,![2,2,3,2]),
     (10,15,72,72,0x100000020000000000,![2,4,1,3]),
     (9,20,60,60,0x4000000000400,![1,1,2,5]),
     (12,23,36,36,0x808000,![1,2,6,3])]
  let packed : Array ℕ := #[0x789c90882341da00898b508c941c262888308820,0x309a071c2b508c90882629e6308a40408ab89c30,0x50cd508a862888331c20788ab0883041dc608943,0x289830882041cab088d0b09c941c23409a00882b,0xb88ab41c30409c90882331da008b0b508d769c26,
     0x79dc608943409a071c2b508c90882629c8308980,0x309a00882b50cd9089862898341c20408ab08830,0x508c941c262888308820d1cab088d0409c9c1c23,0x29ee308a40408ab89c30789c90882341da00898b,0x788ab0883041dc608943309a071c2b508c908826,
     0xd09c641c23409a00882b50cd908a862888331c20,0x31da008b0b508c969c26289830882041cab088d0,0x508c90882629c8308980b08ab41c30409c908823,0x2898341c20408ab0883079dc608943409a071c2b,0x79cab088d0409c9c1c23309a00882b50cd508986,
     0x789c90882341da00898b508d741c262888308820,0x309a071c2b508c90882629e6308a40408ab89c30,0x50cd908a862888331c20788ab0883041dc608943,0x289830882041cab088d0b89c941c23409a00882b,0xd08ab41c30409c90882331da008b0b508c969c26,
     0xd1dc608943409a071c2b508c90882629ee308980,0x309a00882b50cd90898628a6341c20408ab08830,0x79cab088d0409c6c1c23]
  let pick (j : ℕ) := ((packed[j/32]?.getD 0) >>> (5*(j%32))) % 32
  exact certified_patterns 4 2160 14 3 0 rows pick (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) n hn hc

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private lemma lcm_4_class_1 (n : ℕ) (hn : 14 ≤ n) (hc : (n-14)%3 = 1) :
    sumWithLcm 4 n := by
  let rows : Array (ℕ × ℕ × ℕ × ℕ × ℕ × (Fin 4 → ℕ)) :=
    #[(6,9,12,12,0x132,![2,1,1,2]),
     (5,8,12,12,0x4,![1,1,2,1]),
     (6,9,12,12,0xc84,![1,2,2,1]),
     (10,14,24,12,0x412,![2,4,2,2]),
     (10,17,24,24,0x2012,![1,3,4,2]),
     (9,12,60,60,0x400004,![1,5,2,1]),
     (12,24,36,9,0x1fe,![2,2,2,6]),
     (5,7,12,12,0x80,![1,2,1,1]),
     (10,15,36,4,0xc,![3,2,2,3]),
     (10,13,24,24,0x20,![4,1,3,2]),
     (10,16,24,12,0x920,![2,2,4,2]),
     (10,11,12,12,0x90,![2,6,1,1]),
     (15,30,48,24,0x110114,![2,4,1,8]),
     (10,9,36,36,0x201,![6,1,1,2]),
     (10,7,36,36,0x100800,![6,2,1,1]),
     (9,15,24,12,0x2,![2,1,4,2]),
     (10,15,72,72,0x201000000001000,![2,4,1,3]),
     (10,23,36,36,0x402000,![1,1,2,6]),
     (10,19,12,12,0x24,![1,1,6,2]),
     (15,30,72,72,0x3000002000002000,![1,4,4,6]),
     (10,21,36,36,0x201000000,![2,1,1,6]),
     (10,13,24,24,0x120100,![2,4,3,1]),
     (15,15,72,72,0x2000000,![6,4,4,1]),
     (10,17,24,24,0x10000,![2,3,1,4])]
  let packed : Array ℕ := #[0x300ed3098032c223094930062320e0300a418820,0x30022349403006b308e034582308307814233860,0x31062308f23018235020301517886034ce2308ae,0x302c4308203354230874780e2355803002830940,0x3014233860300ed5098032c223095530062320e0,
     0x340e2308ae78022349403006b308e03458230830,0x300287894035c62308f230182350203015130860,0x60062320e0300a4308203354230874300e235580,0x34582308303014233860300ed3098032c2230949,0x301513086034ce230a6e30022349403006b788e0,
     0x300e235580300283094031062308f27818235020,0x32c223095530062320e0300a4188203354230874,0x3006b308e034582308307814233860300ed30980,0x30182350203015178860340e2308ae3002234940,0x3354230874780e235580300283094035c62308f2,
     0x300ed5098032c223094930062320e0302c430820,0x78022349403006b308e034582308303014233860,0x31062308f23018235020301513086034ce2308ae,0x300a4308203354230874300e2355803002878940,0x3014233860300ed3098032c223095560062320e0,
     0x340e230a6e30022349403006b788e03458230830,0x300283094035c62308f278182350203015130860,0x3354230874300e235580]
  let pick (j : ℕ) := ((packed[j/32]?.getD 0) >>> (5*(j%32))) % 32
  exact certified_patterns 4 2160 14 3 1 rows pick (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) n hn hc

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private lemma lcm_4_class_2 (n : ℕ) (hn : 14 ≤ n) (hc : (n-14)%3 = 2) :
    sumWithLcm 4 n := by
  let rows : Array (ℕ × ℕ × ℕ × ℕ × ℕ × (Fin 4 → ℕ)) :=
    #[(6,10,12,6,0x22,![1,2,1,2]),
     (10,9,36,36,0x2012002,![6,1,1,2]),
     (9,13,12,12,0x402,![2,3,2,2]),
     (9,16,24,24,0x8a28a2,![1,2,4,2]),
     (12,16,12,3,0x2,![2,6,2,2]),
     (6,7,12,12,0x990,![2,2,1,1]),
     (10,14,24,12,0x124,![2,4,2,2]),
     (10,7,36,36,0x9,![6,2,1,1]),
     (10,23,36,36,0x4004004,![1,1,2,6]),
     (5,6,12,12,0x100,![2,1,1,1]),
     (5,8,12,12,0x400,![1,1,2,1]),
     (15,22,36,4,0x9,![6,2,1,6]),
     (9,7,60,60,0x800000000080,![5,2,1,1]),
     (10,15,36,4,0xc,![3,2,2,3]),
     (12,19,36,36,0x40400440,![1,6,2,3]),
     (12,13,36,4,0x9,![6,2,1,3]),
     (10,20,24,12,0x800,![1,2,3,4]),
     (10,21,36,36,0x10012010,![2,1,1,6]),
     (12,22,36,18,0x5144,![2,1,6,3]),
     (12,25,36,36,0x221020020,![2,1,3,6]),
     (10,21,24,24,0x80000,![1,1,4,4]),
     (12,25,36,36,0x2002002,![1,3,2,6]),
     (10,13,36,36,0x200000,![3,3,2,2]),
     (9,16,12,12,0x4,![1,1,6,1]),
     (12,19,36,36,0x20040004,![3,1,6,2]),
     (10,15,72,72,0x10000000010000000,![2,4,1,3]),
     (15,19,48,48,0x10000000,![2,8,4,1])]
  let packed : Array ℕ := #[0x7a4a4799c06ac602b1661a8a02a500398a418820,0x6aca02c8608a8a41a50079a202ac241c0a02a9a0,0x8a8602a504198a02c8207c0a41a9a09a46029844,0x798a41c8209c0e02a9a41a4a0298606aca49c960,0x1c0a02a9a0aa4a419a806ac602b0468a8a02a460,
     0x7a6c0299c4688a02c8608a8a40a500998602ac24,0x6aca4189608a8602a444798a02c860ac0a41a9a0,0x1a8a02a460398a49c8207c0602a9a41a4a029a80,0x798602ac249c0a02a9a07a4a4199c06af002dd66,0x7c0a47a9a09a46029a846aca02c9608a8a41a500,
     0x7a4a0298606aca41c9608ab202a504198a02c860,0x6ac602b1661a8a02a500798a4188209c0602a9a4,0x8a8a41a50099a202ac241c0a02a9a0aa4a499a80,0x198a02c820ac0a41a9a07a460298446aca02c860,0x7c0e02a9a41a4a0298606aca47c9608a8602a504,
     0x7a4a419b006ac602b0468a8a02a460398a41c820,0x688a02c8608a8a40a500798602ac241c0a02a9a0,0x8a8602a444998a02c8607c0a41a9a09a70029a84,0x798a47c8209c0602a9a41a4a029b006aca418960,0x7c0a02a9a0aa4a419a806af402dd661a8a02a460,
     0x7a460299c46aca02c9608a8a41a500998602ac24,0x6aca41c9608ab202a504198a02c860ac0a49a9a0,0x7c0602a9a49a4a029860]
  let pick (j : ℕ) := ((packed[j/32]?.getD 0) >>> (5*(j%32))) % 32
  exact certified_patterns 4 2160 14 3 2 rows pick (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) n hn hc

/-- Every total at or above the minimum is represented for 4 summands. -/
theorem lcm_4_above (n : ℕ) (hn : 13 ≤ n) : sumWithLcm 4 n := by
  by_cases low : n < 14
  · let small : List (ℕ × (Fin 4 → ℕ)) :=
      [(1,![1,1,3,8])]
    exact finite_lcm_table (N := 13) small (by decide +kernel) hn (by change n < 13+1; omega)
  have bound := Nat.mod_lt (n-14) (by decide : 0 < 3)
  generalize hj : (n-14)%3 = j at bound
  interval_cases j
  · exact lcm_4_class_0 n (by omega) hj
  · exact lcm_4_class_1 n (by omega) hj
  · exact lcm_4_class_2 n (by omega) hj


set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private lemma lcm_5_class_0 (n : ℕ) (hn : 22 ≤ n) (hc : (n-22)%6 = 0) :
    sumWithLcm 5 n := by
  let rows : Array (ℕ × ℕ × ℕ × ℕ × ℕ × (Fin 5 → ℕ)) :=
    #[(9,13,48,12,0x2,![4,1,1,2,1]),
     (10,18,72,18,0x2082,![3,2,1,2,2]),
     (10,24,36,18,0x2082,![1,2,2,2,3]),
     (15,25,144,36,0x22022002,![4,3,4,2,2]),
     (10,16,36,18,0x208,![3,2,2,2,1]),
     (15,37,36,36,0x222222022,![1,3,2,6,3]),
     (15,28,72,36,0x444440444,![3,3,4,3,2]),
     (15,34,72,36,0x400404404,![2,2,4,4,3]),
     (15,40,72,36,0x400404404,![1,2,4,2,6]),
     (15,31,72,36,0x88888888,![3,2,4,3,3]),
     (15,37,72,36,0x8008008,![3,2,1,3,6]),
     (12,16,60,30,0x82080,![5,2,2,2,1]),
     (15,34,144,12,0x40,![3,1,4,3,4]),
     (15,25,144,72,0x88280080088080280,![3,2,8,1,1]),
     (15,37,72,36,0x80880880,![2,2,4,1,6]),
     (15,31,72,12,0x200,![3,1,4,6,1]),
     (15,25,72,12,0x200,![6,1,1,6,1]),
     (12,28,36,18,0x8008,![1,2,2,6,1]),
     (15,31,36,36,0x800000000,![1,6,2,3,3])]
  let packed : Array ℕ := #[0xb9283996f6882e4b586291620a928398a418820,0x1882e4a0e62be020b92d618a41882a4a0e029062,0x2906208248398af8082e4b586290620a92d898a4,0x380a41882e4a0e68be020b92d618a48882a4a0e6,0x4b566290620b928398af6882e4b586290620a928,
     0xa928398a418820920e62be020b92d618a41882a,0x1882a4a0e0290620b9283996f6882e4b58629162,0x290620a92d898a41882e4a0e62be020b92d618a4,0x618a48882a4a0e62906208248398af8082e4b586,0x4b586290620a928380a41882e4a0e68be020b92d,
     0xb92d618a41882a4b566290620b928398af6882e,0x920e62be02]
  let pick (j : ℕ) := ((packed[j/32]?.getD 0) >>> (5*(j%32))) % 32
  exact certified_patterns 5 2160 22 6 0 rows pick (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) n hn hc

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private lemma lcm_5_class_1 (n : ℕ) (hn : 22 ≤ n) (hc : (n-22)%6 = 1) :
    sumWithLcm 5 n := by
  let rows : Array (ℕ × ℕ × ℕ × ℕ × ℕ × (Fin 5 → ℕ)) :=
    #[(10,13,72,72,0x2000002,![3,4,1,1,1]),
     (10,19,72,36,0x2002002,![3,1,2,2,2]),
     (12,23,36,36,0x22222222,![3,3,1,2,3]),
     (15,26,72,36,0x2202202,![3,4,4,2,2]),
     (10,17,36,12,0x8,![3,2,1,3,1]),
     (10,23,72,36,0x8,![1,2,2,3,2]),
     (15,29,72,36,0x444444404,![3,3,4,2,3]),
     (15,35,72,24,0x404404,![1,3,4,4,3]),
     (10,21,36,36,0x20000020,![3,1,1,2,3]),
     (15,32,72,6,0xa,![3,2,2,6,2]),
     (10,19,36,36,0x80080080,![3,2,1,1,3]),
     (10,25,36,36,0x80080080,![1,2,1,3,3]),
     (12,17,180,180,0x80000000000000080000000000000080,![5,2,1,3,1]),
     (12,23,36,12,0x880,![1,6,1,1,3]),
     (15,38,36,18,0x8828,![1,2,3,6,3]),
     (10,19,24,12,0x400,![2,1,4,2,1]),
     (6,11,12,12,0x80,![1,2,1,1,1]),
     (10,21,72,36,0x800800,![2,2,2,1,3]),
     (15,38,48,24,0x80,![1,2,2,8,2]),
     (15,23,72,36,0x440440400,![6,1,4,2,2]),
     (15,26,144,72,0x20000000800020800,![2,3,8,1,1]),
     (15,38,72,36,0x2000,![1,4,2,2,6]),
     (20,37,36,36,0x800000800,![1,6,9,3,1]),
     (10,15,36,36,0x20000000,![3,3,1,2,1]),
     (12,29,180,180,0x2000020020000002000000020000002020020000000,![1,1,5,2,3]),
     (12,17,180,180,0x2000000000000002000000000000002000000000,![3,5,1,2,1]),
     (12,29,36,36,0x808808,![1,2,3,3,3]),
     (10,25,36,36,0x2000000,![1,1,1,6,1]),
     (10,21,72,36,0x20000,![1,3,2,2,2]),
     (15,32,72,12,0x800,![1,6,1,4,3]),
     (20,43,36,36,0x20020000,![1,3,9,6,1]),
     (12,23,36,36,0x8000000,![3,2,3,1,3]),
     (12,29,36,36,0x200000000,![1,1,3,6,1])]
  let packed : Array ℕ := #[0x28e4141c64c40cd05225140f38d30b2822481c61440c2040,0xcd04e6021c64c90cb2822485c64c450204e5911c65420cb,0x68d0cb2824141c64c46020526914064c264b28d2481c6144,0x1c61440c204e68d1c64c20cb28d2485c238469b04e6111c6,0x5911c66020cb28e41c1c64c40cd0522514064cd30b282248,
     0x28d2481c61440cd05e7421c64c940b2822485c64c4502040,0x51b04e6111c654d0cb28e4141c64c40c205225140f38264b,0x4cd30b2822481c61440c204e68d1c64c20cb28d2485c64c4,0x5cd38481b04e5911c66020cb29f4141c64c468d052251406,0x6914064c264b28d2481c61440cd04e6021c64c90cb282248,
     0x28d2485c64c451b05e6111c668d0cb28241c1c64c40c2052,0x58d1c64c940b]
  let pick (j : ℕ) := ((packed[j/32]?.getD 0) >>> (6*(j%32))) % 64
  exact certified_patterns 5 2160 22 6 1 rows pick (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) n hn hc

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private lemma lcm_5_class_2 (n : ℕ) (hn : 22 ≤ n) (hc : (n-22)%6 = 2) :
    sumWithLcm 5 n := by
  let rows : Array (ℕ × ℕ × ℕ × ℕ × ℕ × (Fin 5 → ℕ)) :=
    #[(9,15,24,24,0x2,![1,4,2,1,1]),
     (10,20,24,12,0x482,![1,2,4,2,1]),
     (12,24,36,18,0x2aaa,![3,2,2,2,3]),
     (15,27,72,72,0x20202020002000202,![3,4,4,1,3]),
     (10,18,72,18,0x208,![3,2,1,2,2]),
     (15,24,72,36,0x404400404,![2,6,4,2,1]),
     (15,21,72,36,0x8080008,![3,6,4,1,1]),
     (10,22,72,18,0x820,![2,2,1,2,3]),
     (15,33,72,72,0x80800080008080808,![3,1,4,4,3]),
     (20,36,36,18,0x8,![3,6,6,2,3]),
     (15,27,144,12,0x20,![4,3,3,2,3]),
     (15,39,72,36,0x20002020,![1,1,4,6,3]),
     (15,36,72,36,0x440400440,![1,2,4,6,2]),
     (15,33,144,36,0x880088888,![1,6,1,3,4]),
     (15,39,72,36,0x80888888,![2,2,2,3,6]),
     (15,33,72,12,0x200,![3,1,3,6,2]),
     (15,27,72,36,0x800000800,![1,6,4,3,1]),
     (15,21,72,36,0x22222202,![6,3,2,2,2]),
     (15,27,144,36,0x222222002,![4,3,1,6,1]),
     (15,36,72,36,0x4000,![3,1,4,1,6]),
     (15,39,144,36,0x20000,![1,3,1,6,4]),
     (15,33,144,72,0x800000,![1,2,8,1,3]),
     (15,45,72,36,0x2000020,![1,1,1,6,6]),
     (15,39,72,72,0x8000000,![3,1,1,4,6]),
     (15,33,72,36,0x200200000,![1,3,4,6,1]),
     (15,21,72,72,0x20000000000,![6,4,1,1,3]),
     (15,27,144,72,0x200000000000,![3,1,8,2,1]),
     (15,42,72,36,0x400000,![1,1,4,3,6]),
     (15,33,144,12,0x8,![3,2,3,3,4]),
     (20,44,36,18,0x800,![3,2,6,6,3]),
     (9,21,24,24,0x80000,![1,1,2,4,1])]
  let packed : Array ℕ := #[0xb910608af1882e689815894908907308a418820,0x1882ea898128a510890730a849082e68a6159251,0x28a51089b0608b89082e6898158a510dd07358a4,0x989641882e6898128b5108907659641e42e688c1,0xe08c128a510891b608b81c42e69cc1a0a51089a7,
     0x8907308a4188206c1812e25e08907609641883d,0x9082e68a61592510b910608af1882e6898158949,0x58a510dd07358a41882ea898128a510890730a84,0x659641e42e688c128a51089b0608b89082e68981,0x69cc1a0a51089a7989641882e6898128b5108907,
     0x8907609641883de08c128a510891b608b81c42e,0x6c1812e25e]
  let pick (j : ℕ) := ((packed[j/32]?.getD 0) >>> (5*(j%32))) % 32
  exact certified_patterns 5 2160 22 6 2 rows pick (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) n hn hc

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private lemma lcm_5_class_3 (n : ℕ) (hn : 22 ≤ n) (hc : (n-22)%6 = 3) :
    sumWithLcm 5 n := by
  let rows : Array (ℕ × ℕ × ℕ × ℕ × ℕ × (Fin 5 → ℕ)) :=
    #[(9,16,24,6,0x2,![2,2,2,2,1]),
     (10,21,36,36,0x2002002,![3,1,1,2,3]),
     (15,22,144,18,0x22882,![4,6,1,2,2]),
     (15,28,72,12,0x202,![3,4,1,6,1]),
     (10,19,36,36,0x8000008,![3,2,1,1,3]),
     (15,40,72,36,0xa28828a2,![1,2,4,2,6]),
     (15,31,72,36,0x440444444,![3,2,4,3,3]),
     (15,37,72,36,0x400404404,![2,2,4,1,6]),
     (10,23,36,12,0x20,![1,3,1,2,3]),
     (10,15,36,36,0x80,![1,6,1,1,1]),
     (10,21,72,36,0x80080080,![2,2,2,1,3]),
     (20,37,36,36,0x8008,![1,6,9,3,1]),
     (15,28,72,6,0x20,![2,6,2,2,3]),
     (10,19,72,36,0x200200,![3,1,2,2,2]),
     (15,34,72,36,0x80880880,![2,2,4,4,3]),
     (12,25,36,36,0x80888888,![3,2,1,3,3]),
     (10,19,72,36,0x8000,![2,2,2,3,1]),
     (15,25,144,36,0x400400400,![4,3,4,2,2]),
     (12,31,180,180,0x80000000000000080000,![1,2,1,5,3]),
     (10,15,36,36,0x2000000,![3,3,1,2,1]),
     (15,22,36,18,0x208,![3,6,3,2,1]),
     (12,25,36,12,0x202,![3,1,1,6,1]),
     (12,19,36,36,0x800000800,![1,6,3,1,1]),
     (12,25,36,36,0x20,![3,1,3,2,3]),
     (12,19,36,36,0x20020200,![3,3,3,2,1]),
     (10,21,24,12,0x400,![1,2,4,1,2]),
     (12,31,180,180,0x2000000000000002000020000000000000000000000,![1,3,1,2,5]),
     (10,27,72,72,0x80000080000000000,![1,1,1,4,3]),
     (12,19,180,180,0x8000000000000000000000000000000000,![3,2,5,1,1]),
     (6,13,12,12,0x2,![1,1,1,2,1])]
  let packed : Array ℕ := #[0x515c839a301bc25700462b58b52408398a418820,0x825730e688074515c8118046083393ce62b462,0x2b4625030839a301dc2573c462b582526c8a54a4,0x398a41882573ce68d474515c8118a463c33054e6,0x93e992b402515c839a201d025754460358252708,
     0x53c08398a418820d30e68bc6b515c8118a460833,0x60833d54e62b462515c839a301d025700462b59b,0x2b58252708a3ca40082573ce688074515c811804,0x118a46543303ce62b4625038839a301bc2575446,0x73c460358253ec8398a418825730e68bc74515c8,
     0x515c8118a460833d56992b402515c839a201d025,0xeb0e68d47b]
  let pick (j : ℕ) := ((packed[j/32]?.getD 0) >>> (5*(j%32))) % 32
  exact certified_patterns 5 2160 22 6 3 rows pick (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) n hn hc

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private lemma lcm_5_class_4 (n : ℕ) (hn : 22 ≤ n) (hc : (n-22)%6 = 4) :
    sumWithLcm 5 n := by
  let rows : Array (ℕ × ℕ × ℕ × ℕ × ℕ × (Fin 5 → ℕ)) :=
    #[(10,16,36,18,0x2082,![3,2,2,2,1]),
     (10,22,72,18,0x2082,![2,2,1,2,3]),
     (15,23,72,36,0x2202202,![6,1,4,2,2]),
     (15,29,72,36,0x22222222,![3,3,4,2,3]),
     (15,35,36,36,0x222202222,![3,1,2,6,3]),
     (15,26,144,12,0x4,![4,3,4,1,3]),
     (15,32,72,36,0x444404444,![2,3,4,3,3]),
     (15,23,36,36,0x888088888,![3,6,2,3,1]),
     (10,24,36,18,0x820,![1,2,2,2,3]),
     (15,35,36,36,0x808808,![1,2,6,3,3]),
     (15,23,72,36,0x20020020,![6,3,1,2,3]),
     (12,32,60,30,0x82080,![1,2,2,2,5]),
     (15,35,72,12,0x880,![1,6,1,1,6]),
     (15,26,72,36,0x440440400,![3,4,4,2,2]),
     (15,29,72,12,0x800,![1,6,4,1,3]),
     (15,35,72,24,0x80800,![1,3,4,4,3]),
     (9,11,48,12,0x80,![4,2,1,1,1]),
     (9,23,48,12,0x80,![1,2,1,1,4]),
     (12,20,36,18,0x20800,![1,6,2,2,1]),
     (15,29,36,36,0x200000000,![3,3,2,6,1])]
  let packed : Array ℕ := #[0x81ee399a418820620e65906a08128398a418820,0x188204ba4669062081e83c5b01a8204a0e629062,0x29062081ee399a49c420620e66906a08248398a4,0x398a4188204b8e669062081e839a441a8204a0e6,0x5a0e629062081ee599a418820620f16c06a08128,
     0x8128398a418820638e669271081e8399a41a820,0x1a8204a0e629062081ee399a418820620e65906a,0x6906a08248398a4188204ba4669062081e83c5b0,0x39a441a8204a0e629062081ee399a49c420620e6,0x620f16c06a08128398a4188204b8e669062081e8,
     0x81e8399a41a8205a0e629062081ee599a418820,0x638e669271]
  let pick (j : ℕ) := ((packed[j/32]?.getD 0) >>> (5*(j%32))) % 32
  exact certified_patterns 5 2160 22 6 4 rows pick (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) n hn hc

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private lemma lcm_5_class_5 (n : ℕ) (hn : 22 ≤ n) (hc : (n-22)%6 = 5) :
    sumWithLcm 5 n := by
  let rows : Array (ℕ × ℕ × ℕ × ℕ × ℕ × (Fin 5 → ℕ)) :=
    #[(10,17,72,36,0x2002002,![2,3,2,2,1]),
     (10,23,36,12,0x2,![1,3,1,2,3]),
     (15,24,72,36,0x8a20a2882,![2,6,4,2,1]),
     (15,30,36,18,0x2a88a,![1,6,1,6,1]),
     (15,36,72,36,0x28228a08a,![1,2,4,6,2]),
     (15,27,72,72,0x440444404440444404,![3,4,4,1,3]),
     (15,33,72,72,0x440444404440444404,![3,1,4,4,3]),
     (15,24,72,18,0x228,![6,2,2,2,3]),
     (10,17,36,12,0x80,![3,2,1,3,1]),
     (10,23,72,36,0x80080080,![1,2,2,3,2]),
     (10,15,36,36,0x200,![3,3,1,2,1]),
     (10,21,36,36,0x200,![3,1,1,2,3]),
     (15,27,72,36,0x4000040,![1,6,4,3,1]),
     (15,33,72,36,0x4000040,![1,3,4,6,1]),
     (15,30,36,6,0x8,![3,2,3,6,1]),
     (15,36,72,18,0xa20,![3,2,2,2,6]),
     (10,19,36,36,0x800000,![3,2,1,1,3]),
     (15,21,72,36,0x40000,![3,6,4,1,1]),
     (15,30,36,6,0x20,![1,6,3,2,3]),
     (12,27,36,12,0x20,![1,3,3,2,3]),
     (12,21,180,180,0x200000000000,![3,1,5,2,1]),
     (15,39,72,36,0x4000,![1,1,4,6,3]),
     (10,25,36,36,0x800000,![1,2,1,3,3]),
     (30,69,72,12,0x200,![3,3,12,6,6]),
     (30,51,72,12,0x800,![6,6,12,3,3]),
     (12,27,180,180,0x800000000000000000000000000000000,![1,2,5,1,3]),
     (12,21,36,12,0x8,![3,2,3,3,1])]
  let packed : Array ℕ := #[0x4a1e3118af71c2020c4d62d474a083398a418820,0x188207c8e6290674a083118b11882020e0629062,0x290624a283118a41cc2020c462ac624a1ee3b584,0xa98a41882078c462bdc74a0831358f91c2020e06,0x7da0d610624a1f2398a419c2020c462ac624a083,
     0x4a083398a418820c0c46290774a083118af18820,0x1882020e06290624a1e3118af71c2020c4d62d47,0x2ac624a1ee3b584188207c8e6290674a083118b1,0x1358f91c2020e06290624a343118a41e42020c46,0x20c462ac624a083a98a41882078c462bdc74a083,
     0x4a083118af188207da0d610624a1f2398a419c20,0xc0c4629077]
  let pick (j : ℕ) := ((packed[j/32]?.getD 0) >>> (5*(j%32))) % 32
  exact certified_patterns 5 2160 22 6 5 rows pick (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) n hn hc

/-- Every total at or above the minimum is represented for 5 summands. -/
theorem lcm_5_above (n : ℕ) (hn : 18 ≤ n) : sumWithLcm 5 n := by
  by_cases low : n < 22
  · let small : List (ℕ × (Fin 5 → ℕ)) :=
      [(1,![1,1,3,5,8]),
       (1,![1,2,3,5,8]),
       (1,![1,3,3,5,8]),
       (1,![1,1,5,6,8])]
    exact finite_lcm_table (N := 18) small (by decide +kernel) hn (by change n < 18+4; omega)
  have bound := Nat.mod_lt (n-22) (by decide : 0 < 6)
  generalize hj : (n-22)%6 = j at bound
  interval_cases j
  · exact lcm_5_class_0 n (by omega) hj
  · exact lcm_5_class_1 n (by omega) hj
  · exact lcm_5_class_2 n (by omega) hj
  · exact lcm_5_class_3 n (by omega) hj
  · exact lcm_5_class_4 n (by omega) hj
  · exact lcm_5_class_5 n (by omega) hj


set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private lemma lcm_6_class_0 (n : ℕ) (hn : 44 ≤ n) (hc : (n-44)%12 = 0) :
    sumWithLcm 6 n := by
  let rows : Array (ℕ × ℕ × ℕ × ℕ × ℕ × (Fin 6 → ℕ)) :=
    #[(14,30,360,180,0x2000000002000002002000002002000002000000002,![2,3,3,4,1,1]),
     (14,42,360,60,0x2002000002002,![1,1,3,4,2,3]),
     (21,47,360,180,0x2000020002000022000020022002000022020000002,![1,6,6,4,3,1]),
     (18,44,360,60,0x4004004004,![1,6,4,1,3,3]),
     (21,71,360,180,0x20020020020002020020020020000020020020020002,![1,3,1,4,6,6]),
     (21,83,720,180,0x2002000000002000000002000000002,![1,1,1,4,2,12]),
     (14,32,360,180,0x40000000040000040040000040040000040000000040,![2,2,4,3,2,1]),
     (42,86,360,180,0x200000000020200200020000000202200000000000202,![6,6,15,12,1,2]),
     (18,32,360,60,0x40040000040040,![3,6,4,3,1,1]),
     (35,117,3600,36,0x2,![5,1,3,4,12,10]),
     (21,38,360,180,0x40000000000040040000000000040040000004000040,![6,3,4,6,1,1]),
     (21,50,360,180,0x400004004000000004404000044400000004400040,![2,6,4,3,3,3]),
     (21,62,360,180,0x4000000040000000040040000040000000040,![1,2,4,6,6,2]),
     (42,116,360,180,0x40000400400000040000400404000000000400400004,![1,6,12,12,5,6]),
     (42,128,1080,180,0x4000000000400000004000000004000000004,![1,1,12,18,1,9]),
     (14,40,360,180,0x4004000004000000004000000000004000004000,![1,1,4,3,3,2]),
     (21,59,360,180,0x2000000002000002002000002002002000000002200,![3,1,6,4,1,6]),
     (21,71,1440,360,0x200,![3,1,1,4,4,8]),
     (14,34,360,60,0x20020020020000,![2,3,1,4,3,1]),
     (14,32,360,180,0x40000000040000000000000000040000000040000,![3,1,4,2,3,1]),
     (18,56,360,60,0x4004004004,![1,3,4,1,3,6]),
     (21,47,720,180,0x200000002000000200000000002000000202000,![3,4,6,4,1,3]),
     (18,38,720,60,0x20020020020000,![4,3,3,4,3,1]),
     (18,44,360,60,0x40040000040000,![3,1,4,6,3,1]),
     (21,44,1440,360,0x100000000000000000000000000000000000000010000,![8,1,3,1,6,2]),
     (14,28,360,180,0x4000000000000000000000000000004000000,![3,3,4,1,1,2]),
     (21,26,720,180,0x40040000040000000040000000000040000000040000,![12,1,4,1,1,2]),
     (21,59,360,60,0x20020020000,![1,3,5,4,6,2]),
     (35,102,1800,36,0x400,![5,1,12,1,6,10]),
     (21,35,360,180,0x200000000200000200200000200000000200000,![3,10,2,4,1,1]),
     (21,59,360,180,0x200000000200000200200000000200000,![1,1,4,12,1,2]),
     (21,62,360,180,0x400004000000000400000,![1,3,4,4,6,3]),
     (21,74,1440,360,0x400000000000000000000000000000000000000000000000000400000000400000,![1,1,4,1,8,6]),
     (18,50,360,60,0x20000000,![1,3,4,4,3,3]),
     (21,65,1440,360,0x80000080000000000000008000000000000080008000000000000000008080000000000000008000000,![3,2,3,3,2,8]),
     (42,98,360,180,0x2000020000000000200000000000000000022000,![1,15,6,12,5,3]),
     (42,104,360,180,0x400000000044000000400000004000000400400004000,![2,6,12,15,6,1]),
     (18,38,360,60,0x2002000002002,![6,1,3,4,1,3]),
     (18,50,720,60,0x2002000002002,![3,1,3,4,4,3]),
     (21,38,720,180,0x400000400400000400400000400000000000400000000,![4,2,12,1,1,1]),
     (21,50,360,180,0x400000400400000400400000400000000400400000000,![1,1,12,4,2,1]),
     (21,38,360,180,0x4004000004000000004000000000004000000004,![2,10,4,1,3,1]),
     (21,71,360,180,0x2000000000002000000002000002002000002000,![1,1,4,4,5,6]),
     (21,74,1800,180,0x4004000000000000000004000000004000000004,![2,1,4,1,3,10]),
     (35,93,1800,36,0x2000000,![5,3,12,4,1,10]),
     (42,98,360,180,0x2000000000200000000000000200000,![6,10,5,12,3,6]),
     (42,104,360,180,0x400000000000000000000000000400000000400000,![1,10,12,12,1,6]),
     (21,62,360,180,0x40040000040000000040000000000040000000040000,![3,1,4,1,10,2]),
     (21,32,1440,360,0x100000000000000000000000000010000000000000100000000000000,![8,6,2,1,1,3]),
     (21,65,1440,120,0x800000000000800000000000800,![1,6,2,1,3,8]),
     (21,35,1440,360,0x2000000000000000002000000000002000000000000000002000000000000000,![4,8,3,4,1,1]),
     (42,86,720,180,0x200000000,![3,12,12,12,1,2]),
     (42,98,10800,36,0x200000000,![5,9,8,12,3,5]),
     (42,68,1440,180,0x400000000000000000400000000,![1,24,12,1,3,1]),
     (42,134,720,180,0x200000000,![1,2,8,12,15,4]),
     (42,110,360,180,0x200000000220000000020000020000000020000000000,![1,5,15,12,6,3]),
     (42,116,360,180,0x400400004000000400400004000000400400000000000,![1,5,12,15,3,6]),
     (21,44,1440,360,0x1000000000000000000010000000000000000000000000000000000000001000000000000000000000000,![8,1,1,6,2,3]),
     (21,53,1440,360,0x8000000000000000000000000,![6,4,1,1,1,8]),
     (21,35,720,180,0x20000000000000000020000000000000000000000000,![2,12,1,4,1,1]),
     (21,38,1440,120,0x400000000000000000000000000,![8,1,6,2,1,3]),
     (42,98,720,180,0x20020000000000000020000000000020000000000000,![1,15,1,20,4,1]),
     (42,98,1080,180,0x2000000000000000,![2,9,12,12,6,1]),
     (21,50,1080,180,0x40000000000000000000000000000000,![3,2,4,9,2,1]),
     (42,104,720,180,0x400000000000000000004000000000000000,![1,12,12,1,15,1]),
     (21,71,1080,180,0x200000000000000000000000000000000,![1,2,4,4,1,9]),
     (42,110,360,180,0x20000000200000000000000200000000000000000,![1,6,15,12,2,6]),
     (42,146,3600,180,0x200000000000000000,![1,2,5,12,12,10]),
     (42,116,5400,180,0x400000000000000000,![5,1,12,10,9,5]),
     (21,71,1440,360,0x2000000000000000000000000000000000000000000,![1,1,6,2,3,8]),
     (21,41,1440,360,0x800000000000000000000000000000000000000000000000,![2,8,5,2,3,1]),
     (35,86,5400,108,0x40000,![5,2,12,9,2,5]),
     (21,71,1440,360,0x200000000000000000000000000000000000000000000000000000000000000,![1,1,4,6,1,8]),
     (21,77,1440,360,0x80800000000000000000000000000000000000000000000000000000000000000000000000000,![1,1,3,2,6,8]),
     (35,100,7200,72,0x100000000000,![5,3,2,12,8,5])]
  let packed : Array ℕ := #[0x3668c982e20b102a50193244480f023868c16284880e182840608080,0x2e4c9284e500a64a9021b048d106242c521020101f1678a9d0e70904,0x8281a64a1892a20540801ab8b882cb56061811282020158554a4123,0x2006a46c79ab4661890b1424080067c59004c98a0242cf0f3a2182f,0x2410d820200b8816a5b94064cfa84e3c08e383021b0484b062450182,
     0x4f589324a1e0f02992af086cd3b44e890b2e3cb39709059e4a75106,0x2d01f8a06f83860a114950201c2e2e20b1d0e1890414080806015510,0x523c080890d42784d039c2410b1a32501a61640132624c9413c3c0a1,0x5819784366808056215296e5019324a139502386a4086c1082c1890b,0x8a413262849284e3c19870bc20a34ed1062514b82020069416992ad,
     0x220b2f086cd264a1892a20540801b18b902c8d106242c5090201585,0x245018f4a39c24509dab48e189043608080069858a6ef43933e2cf0f,0x4a74386241051a02006a12c40a94064c928783c0ac603021b0420b2b,0x561551004c8b932520f0f029928c16284ad4418f8b2e08080705059e,0x3c540882c9021b0499286242d48f020101f502211d0e509044a08cb9,
     0x2c1891406080801b014276ed16065e84b1a02001a41641ba30e4c90b,0x6792c9441893f14240802e202292b258a624a138f3a39c0c0828108,0x20158c16a613d2e4cb284e3c0a64abc21b348e506242c8020200694,0x242de0f0220b2f086c1a64aac92a523ccb970b94212c751062410d82,0x1c24509dbb40e1890414680801a9929004f5893]
  let pick (j : ℕ) := ((packed[j/32]?.getD 0) >>> (7*(j%32))) % 128
  exact certified_patterns 6 7560 44 12 0 rows pick (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) n hn hc

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private lemma lcm_6_class_1 (n : ℕ) (hn : 44 ≤ n) (hc : (n-44)%12 = 1) :
    sumWithLcm 6 n := by
  let rows : Array (ℕ × ℕ × ℕ × ℕ × ℕ × (Fin 6 → ℕ)) :=
    #[(14,31,720,180,0x2000000002000002002000002002000002000000002,![1,4,3,4,1,1]),
     (21,36,360,180,0x22000000002200202020200002002200000020200002,![6,3,6,4,1,1]),
     (21,48,360,60,0x2000002002,![2,5,6,4,1,3]),
     (18,45,360,60,0x4004004004,![2,3,4,4,3,2]),
     (21,72,360,180,0x20000002002000000000000002000000000002,![1,2,2,4,6,6]),
     (21,63,360,180,0x40000404000000400044000404044000440000400004,![1,3,4,6,1,6]),
     (14,33,360,180,0x40,![1,3,4,3,2,1]),
     (42,87,720,180,0x2000000202000000000000200002000000000002,![4,12,10,12,1,3]),
     (18,33,360,60,0x40,![6,2,4,3,1,2]),
     (42,111,360,20,0x20202,![3,3,15,12,3,6]),
     (21,39,720,60,0x40040000040040,![6,4,4,3,2,2]),
     (21,51,360,60,0x40004004044040,![3,3,4,6,3,2]),
     (54,135,720,20,0x2202,![3,12,12,12,12,3]),
     (42,117,360,20,0x40044,![3,3,12,12,6,6]),
     (30,63,1800,36,0x2000020,![10,2,6,4,3,5]),
     (14,43,360,180,0x2000000002000000002000002002,![1,2,1,4,3,3]),
     (14,41,360,180,0x4000000004000000004000000000000000004000,![1,1,4,1,6,1]),
     (21,60,1440,120,0x200,![6,1,1,3,2,8]),
     (30,81,1800,36,0x4000040,![5,6,4,3,2,10]),
     (14,35,360,180,0x20000000000000000020000000020000000020000,![1,3,3,4,1,2]),
     (18,51,720,60,0x2002000002002,![2,2,3,4,4,3]),
     (21,78,1440,360,0x800000000000000000000000000000000000000000000000000000000000000000000000800,![1,1,2,3,6,8]),
     (21,60,360,60,0x2002000002000,![2,1,6,4,5,3]),
     (18,51,360,60,0x20020020020000,![2,3,1,4,6,2]),
     (18,45,360,60,0x40040000040000,![3,1,4,6,2,2]),
     (21,45,1440,120,0x10000,![8,2,3,1,1,6]),
     (14,29,360,180,0x4004000000004000000004000000004000000,![2,3,4,3,1,1]),
     (21,48,360,60,0x20020020000,![2,6,4,4,3,2]),
     (27,63,360,20,0x44044,![3,3,12,3,3,3]),
     (14,47,720,180,0x20000000020000000020000000000020000000,![1,1,1,4,3,4]),
     (21,66,1440,360,0x80000000000000000000000000000000000000000000000000000000000000000000000000000080000,![3,1,3,5,1,8]),
     (21,60,360,180,0x200000000200000000000220000200200000220200000,![1,3,1,12,1,3]),
     (21,33,1440,360,0x1000000000000000000000000000000000000000000000000000000000000000000000001000000,![8,4,1,6,1,1]),
     (18,39,360,60,0x20020020000,![2,6,2,4,3,1]),
     (21,39,360,180,0x404000000400400000400000000000004000000,![3,3,12,1,1,1]),
     (14,35,360,180,0x20020000020000000020000000020000000000,![2,2,2,4,3,1]),
     (21,66,1440,120,0x8000008000000,![3,1,4,3,2,8]),
     (14,37,360,180,0x400400000000000000400000000000400000000000,![1,3,4,1,2,3]),
     (21,42,1440,120,0x80000000,![2,8,6,1,1,3]),
     (42,159,720,180,0x20000000000200022000200002200002000200002000,![1,1,1,12,15,12]),
     (21,48,1800,180,0x200000000,![5,1,1,12,1,1]),
     (21,51,360,60,0x400400400400000,![1,2,12,2,1,3]),
     (14,33,360,180,0x40040000040040000040000000040040000000040000,![3,1,4,2,2,2]),
     (35,94,1800,36,0x2000000,![10,2,3,4,6,10]),
     (21,48,720,180,0x2000000000000002000000000000,![4,1,8,4,1,3]),
     (35,118,1800,36,0x2,![5,1,1,12,1,15]),
     (42,87,1440,180,0x200000000000000000000200000000200000200000000,![2,10,16,12,1,1]),
     (42,99,360,180,0x20000000020002000020200000000,![1,10,12,12,6,1]),
     (42,111,360,180,0x20000000000000000000000000000000000200000000,![1,6,12,12,10,1]),
     (42,105,1080,180,0x400000400400000400400000400000000400400000000,![9,1,12,1,18,1]),
     (42,129,1440,180,0x4004000000004000000000,![3,1,12,1,24,1]),
     (42,45,1080,180,0x400000000400400000000000000400000000000,![18,9,12,1,1,1]),
     (21,48,720,180,0x200000200000000200000000000000000000000,![3,2,8,4,2,2]),
     (21,66,1440,120,0x800000000000800000000000000,![1,6,1,2,3,8]),
     (21,36,1440,120,0x20000000000000000000000000000,![8,3,2,4,3,1]),
     (21,63,360,180,0x4000000000000000000000000000000,![3,1,4,4,3,6]),
     (42,87,720,180,0x2000000000000000002000000002000000000000000,![1,12,15,12,1,1]),
     (42,147,3600,180,0x200000000000000000,![1,1,6,12,12,10]),
     (21,60,360,180,0x20000000000000000000000000000000000000,![3,1,4,4,6,3]),
     (21,72,1440,360,0x2000000000000000000000000000000000000000000,![1,1,6,1,4,8]),
     (42,99,360,180,0x200020000020000000020000000000000000000000000,![2,15,5,12,2,6]),
     (21,39,1440,120,0x400000000000000000000000000,![8,1,6,1,2,3])]
  let packed : Array ℕ := #[0x29b6996172d60950d44d24503ce34c2ca2481c61440c2040,0x62a8697e80d49e695f6c190c8cb8978408050df24179d70b,0x2ca0d491d8c472c3c034561725caea15429b6803522cc08e,0x409f171fc2fbaa60b86d6800d495208170e4e97d004835c,0x8d27db6806172dc26f0d416989073234c2ca6d785d14b0c2,
     0xb01d484e98900d49c594a6c11dd14b60269c371a54d01cea,0x85c2ca0efe06dc47023c0345622841baa0cb292d8070e94c,0x8943c09f9a5f24c1dd60b85b6990d42d608172a4cc450057,0xaea70e29b6803482dc0af0d44e98b47329e697a6d791c14b,0x94c081d578697d00f23452ca70191d8fb6170403710d4252,
     0x61735c2ca6d4e1d8cb5823c09ce61785cbaa0cb2ad680705,0x8cb0c2692371a5fa0ccea8c87db6800d42e227c72a1697d0,0x241cea70b28cd809d795cb2f0ea4e9f5072b9c594a6d785d,0x3452d608162a4dc7d03d43452ca2521c614e6020403710d4,0x7f461786695f0d49128cb70e3c09c5a6225c1dd0cb29b699,
     0x85d8c40d4040371a6224caea15785b6800c52d60bc72a4e9,0xd4d01cea70b2ad68063795c095d544e989005234c2ca617,0x6803452e227c62a8697d00d43522ca6ce1dd8cb588040831,0x4e9f5061785c94a0d4e1d8cb70268c345a6285c7aa0c4e9b,0x371a5f27cbaa60b29c0409d4956c01d6a]
  let pick (j : ℕ) := ((packed[j/32]?.getD 0) >>> (6*(j%32))) % 64
  exact certified_patterns 6 7560 44 12 1 rows pick (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) n hn hc

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private lemma lcm_6_class_2 (n : ℕ) (hn : 44 ≤ n) (hc : (n-44)%12 = 2) :
    sumWithLcm 6 n := by
  let rows : Array (ℕ × ℕ × ℕ × ℕ × ℕ × (Fin 6 → ℕ)) :=
    #[(14,32,360,180,0x2000000002000002002000002002000002000000002,![3,1,3,4,2,1]),
     (18,40,720,60,0x2002000002002,![4,3,3,4,1,3]),
     (14,42,360,180,0x4004000000000000004000000000004000004004,![1,1,4,2,3,3]),
     (21,61,360,180,0x200000000200000200000000000000002,![1,1,3,12,2,2]),
     (21,73,360,180,0x22002000022002002022000002002002022000002002,![1,1,3,4,6,6]),
     (21,64,360,180,0x4004000004000000004,![1,3,4,1,10,2]),
     (14,34,360,180,0x40000000040000000040000000040,![1,3,4,3,1,2]),
     (21,67,1440,120,0x8000000000008000008000008,![3,1,2,6,1,8]),
     (42,100,360,180,0x200000000200000200022000020000000022000200002,![3,5,15,12,6,1]),
     (14,28,360,180,0x200000000200000000200000000200200,![3,3,2,4,1,1]),
     (21,40,360,180,0x40000000040000040040000040000000040,![1,10,4,3,2,1]),
     (42,94,360,180,0x4,![6,5,12,12,6,1]),
     (21,64,720,180,0x4000000000000000000000000000040,![1,3,4,3,6,4]),
     (42,118,360,180,0x440000400400000040000000004000000004400000004,![1,6,12,6,15,2]),
     (21,25,720,180,0x200000200200000200200000200000000200200,![12,2,1,4,1,1]),
     (14,44,360,180,0x2000000000002000000000000002000000002000,![1,1,2,4,3,3]),
     (21,61,720,180,0x20020020000000020000020000000020000020020200,![3,3,1,4,6,4]),
     (35,87,1800,36,0x20020,![5,6,4,12,3,5]),
     (18,34,360,60,0x4004004004,![3,6,4,1,3,1]),
     (18,46,360,60,0x4004004004,![1,3,4,6,3,1]),
     (21,58,1440,360,0x1000000000000000000000000000001000000000000000000000001000,![6,1,1,1,8,4]),
     (21,61,360,60,0x2002000002000,![1,2,6,4,5,3]),
     (18,40,360,60,0x20020020020000,![3,3,4,4,3,1]),
     (21,64,360,180,0x404004000000000000004000000000400000004000,![1,2,4,5,6,3]),
     (18,46,360,60,0x40040000040040,![3,1,4,6,1,3]),
     (21,46,1440,360,0x10000000000000000000000000000010000,![8,1,3,1,4,4]),
     (14,30,360,180,0x4004000000004000004004000004004000004,![2,3,4,2,2,1]),
     (21,49,360,180,0x22020000022000002020020000000022000020022000,![1,6,6,4,1,3]),
     (21,52,360,180,0x40004000040000000004000040040000004040000,![3,3,4,4,6,1]),
     (14,36,360,60,0x20020020020000,![1,3,2,4,3,1]),
     (21,55,1440,360,0x80000000000000000000000000000000000000008000000000000000000080000,![6,2,3,1,1,8]),
     (21,37,360,180,0x20000000000200220020000200000020020020200000,![6,6,1,4,3,1]),
     (21,49,720,180,0x200000000200000000000200000200000000200200000,![4,2,1,12,1,1]),
     (21,52,360,60,0x400400400400000,![1,2,12,1,2,3]),
     (21,64,720,180,0x40000000000000000000400000040000000400000,![3,1,4,3,4,6]),
     (21,76,720,180,0x400400000000400000400400000400400000400000,![2,1,4,1,1,12]),
     (21,40,360,180,0x4000044000000004000000000000004000000,![6,3,4,4,3,1]),
     (21,43,1440,360,0x80000080000000000080000000000000000080000000000000000000000080000000,![2,8,5,2,1,3]),
     (21,40,720,180,0x400000400400000000400000000000000000400000000,![2,4,12,1,1,1]),
     (14,34,360,180,0x40040000040040000040000000040040000000040000,![3,1,4,2,1,3]),
     (21,37,360,180,0x2000000002000002002000002000000002,![2,10,3,4,1,1]),
     (21,76,2160,180,0x40000004040000000000000004000000004000000004,![1,1,4,2,4,9]),
     (21,49,360,180,0x220000000000000000220000000020000000000,![3,3,6,4,3,2]),
     (21,64,360,180,0x40000000000000040040000040000000040000000000,![1,2,4,3,10,1]),
     (42,88,360,180,0x200000000220000000020000000000000000000200000,![1,15,10,12,3,1]),
     (21,40,360,180,0x400000000000400000000400000400400000400000,![2,10,4,1,1,3]),
     (14,38,360,180,0x400000000400000000000000000000,![1,2,4,3,1,3]),
     (21,34,1440,360,0x100000000000000000100000001000000000000000000000000000000000100000000000000,![8,3,2,6,1,1]),
     (21,67,1440,360,0x800000000000800000000000000000000000000000800080000000800000000000000000800000000000000,![2,3,3,2,3,8]),
     (30,82,1800,36,0x40,![5,1,4,12,3,5]),
     (21,28,1440,360,0x40000000000000000000000000000000000000000000000000000000000040000000000000000,![6,8,4,1,1,1]),
     (42,88,1080,60,0x200000200,![6,9,9,12,5,1]),
     (42,100,360,180,0x200002000000000200000000,![1,10,12,12,5,2]),
     (42,106,360,180,0x40000400400000040000000000000040000400000000,![6,1,12,12,10,1]),
     (35,65,7200,72,0x80000000000000,![10,8,6,4,2,5]),
     (42,106,360,180,0x400400000000000400400000000000400400000000000,![1,10,12,10,3,6]),
     (21,46,1440,360,0x1000000000000000000000100000000000000000000000000000000000001000000000000000000000000,![8,1,1,3,6,2]),
     (21,34,1440,360,0x10000000000000000000000000000,![8,4,4,1,1,3]),
     (42,100,1440,180,0x200000000000000000,![1,8,15,12,4,2]),
     (35,71,10800,108,0x2000000000000000000000,![10,4,9,4,3,5]),
     (42,118,1800,180,0x400000000400000000000000000,![5,2,12,10,3,10]),
     (21,43,1440,360,0x800000000080000000000000000000000000000000000000,![1,8,6,2,3,1]),
     (21,55,1440,360,0x800000000000000000000000000000000000000000000,![4,6,1,1,1,8]),
     (21,28,1440,360,0x40000000000000000000000000000000000000000000000,![8,6,2,3,1,1]),
     (42,88,5400,180,0x200000000000000000000000000,![10,5,9,12,1,5]),
     (21,46,1440,360,0x100000000000000000000010000000100000000000000000000000000000000000000000000000000000000,![8,3,1,1,2,6]),
     (42,100,360,180,0x22000000002000000000000000000000000000000,![1,15,5,12,6,3]),
     (42,70,1440,180,0x400000000000000000000000000000000000,![1,24,12,1,1,3]),
     (21,79,1440,360,0x800000000000800000000000000000000000000000000000000000000000000000000000000000000000000,![1,1,1,4,6,8]),
     (35,102,7200,72,0x100000000000,![5,6,4,2,8,10]),
     (21,76,1440,360,0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000,![1,1,4,1,6,8])]
  let packed : Array ℕ := #[0x206cd19305cb15125099202448021e3868c16284880e182840608080,0x309cb214c807920294890367c3863a712022c011a2424901f1c78e9c,0x5c409920218e842a6cd00465d0ad2c2162756100aa3e0148508544a8,0x1e006b5220d034669cc1c2cc8d0026480b112a18233a8568230397a2,0x3a4481b3400c172c9048826480a15aa8f8e1aad70a5420b060a10992,
     0x3650c273a853021e480ab0828d9f0e78e843008b3846dd08302d8727,0x2c94e241248386181120234011b742b4b1f1c9d59202c4f8072d4215,0x480808078ed0a640e99a93010b1b346499202544a8609ce91060878e,0x609d11c206cd00305c2151220992028532a1e386bd22415342c18b9c,0x80c4a860f8b214c0899252ad710367c3863a10c1b2c0119742480b1,
     0x3e38b255c40d880218b842a6c7805ef4c102cd072726480bf3401485,0xa1098202c5e374299036809cc11206cf802648e24122162744856a0,0x220727447081b3e006b52c54d942648ba15a087c15eac20a547cb29,0x521421512a0c272c441821ee00a538284c20e182843008b0046dd092,0x68078e2c9489026480862e7120234011a242b551f1c7959202a8d41,
     0x2c18e8426480801ad50a686216275610b1b3e0099208544a8589cea1,0x264809f1c9ce9c48c8d003030b24131182302856823e397ab5c40c1f,0x340149738904c2309cb214c8099202c570a370a2863a10c1b1e006b5,0x2e856821f04b2238409920318b842a08d3846dd0a62cd8727264882a,0x6b74299008589d5842c6cf801ad40953711827]
  let pick (j : ℕ) := ((packed[j/32]?.getD 0) >>> (7*(j%32))) % 128
  exact certified_patterns 6 7560 44 12 2 rows pick (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) n hn hc

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private lemma lcm_6_class_3 (n : ℕ) (hn : 44 ≤ n) (hc : (n-44)%12 = 3) :
    sumWithLcm 6 n := by
  let rows : Array (ℕ × ℕ × ℕ × ℕ × ℕ × (Fin 6 → ℕ)) :=
    #[(14,33,360,180,0x2000000002000002002000002002000002000000002,![3,1,3,4,1,2]),
     (14,31,360,60,0x4004004004,![2,3,4,1,3,1]),
     (18,53,360,60,0x2002000002002,![3,1,3,4,1,6]),
     (18,47,360,60,0x4004004004,![2,3,4,3,3,3]),
     (21,53,360,180,0x4004000004000000004000004000000004004004,![1,6,4,4,3,3]),
     (21,65,360,180,0x4004000004000000000004004000004000000004,![1,3,4,4,3,6]),
     (14,35,360,180,0x40000000040000040040000040040000040000000040,![2,1,4,3,3,1]),
     (42,89,360,180,0x2000000000000002000000000002002,![3,15,12,4,2,6]),
     (42,101,360,180,0x200000020200000000020000220202000020000200002,![6,1,15,12,6,2]),
     (35,85,3600,12,0x4,![5,12,4,1,3,10]),
     (21,41,360,180,0x4000040004000044004000040004000040,![3,6,4,6,1,1]),
     (21,53,360,180,0x400400400400000400400400400000400400400400040,![1,1,12,3,1,3]),
     (21,65,360,180,0x400000000000040000000040040000440000000040,![2,1,4,6,2,6]),
     (21,35,1440,360,0x100000000000000000100000000000000000000000000000000000000000100000000000100,![8,3,2,5,2,1]),
     (21,26,720,180,0x200000200000000200200000000000000200200,![12,1,2,4,1,1]),
     (21,50,360,180,0x220020200200200200020220200200220000220200200,![3,3,1,12,1,1]),
     (21,62,1440,360,0x200,![3,2,5,2,1,8]),
     (35,88,1800,36,0x20000020,![5,3,12,4,6,5]),
     (18,41,720,60,0x2002000002002,![3,4,3,4,1,3]),
     (14,35,360,180,0x40000000000000000000000000000000000040000,![3,1,4,1,2,3]),
     (21,38,1080,180,0x2000000002000,![9,1,3,4,1,3]),
     (21,50,360,180,0x2000000002000000000000000002000000002000,![3,3,6,4,2,3]),
     (21,62,360,180,0x2000000000200002000200000200202000000202000,![1,1,3,12,1,3]),
     (14,39,360,180,0x400000000400000000400000400400000400000,![2,1,4,1,3,3]),
     (18,53,360,60,0x20020020020000,![1,3,2,4,6,2]),
     (18,47,360,60,0x40040000040000,![3,1,4,3,6,1]),
     (35,68,1800,12,0x200,![15,1,1,12,1,5]),
     (35,57,1800,36,0x400,![15,1,12,1,1,5]),
     (21,41,360,180,0x440040400440040400440000400040040000400040000,![3,2,12,2,1,1]),
     (21,53,360,180,0x40000000000000040040000000040000,![3,1,4,10,1,2]),
     (21,65,360,180,0x40040400040000400040400400000440000000440000,![3,1,4,2,5,6]),
     (42,77,720,180,0x200000000000000200000000000000200,![6,12,10,12,1,1]),
     (21,38,360,180,0x20000200020000220020200200000200000000200000,![6,5,2,4,3,1]),
     (21,77,720,180,0x400400000000000000400400000400400000400000,![1,2,4,1,1,12]),
     (14,37,360,180,0x20000000020000000020000000020000000000,![3,1,1,4,3,2]),
     (21,38,360,180,0x200000000000000000020000020000200,![6,6,1,4,2,2]),
     (21,62,360,180,0x20000000000000020000000000000020000000,![1,3,4,4,6,3]),
     (42,107,720,180,0x4000000400000004004000000000004000,![1,12,12,1,12,4]),
     (18,41,360,60,0x20020020020000,![1,6,3,4,3,1]),
     (21,38,720,180,0x2000000002000002002000002000000002,![4,5,6,4,1,1]),
     (21,50,360,180,0x2000000002000002002000002002000002000000002,![1,1,12,4,2,1]),
     (21,41,360,180,0x4004000004000000004000000000004000000004,![1,10,4,2,3,1]),
     (21,77,1800,180,0x4004000000000000000004000000004000000004,![1,1,4,2,3,10]),
     (21,50,1440,360,0x20000000000000000000000000000000000000000000000000000020000000000000000020000000000,![1,8,3,3,3,3]),
     (35,96,1800,36,0x2000000,![5,2,12,4,2,10]),
     (21,68,1440,120,0x800000000000800000000000800,![1,3,5,1,3,8]),
     (42,47,1440,180,0x400000000000000000400000000,![24,1,12,1,1,3]),
     (42,101,360,180,0x20020000000002000000000000000020000200000000,![1,15,6,12,2,6]),
     (42,149,1080,180,0x200000000220000000000000000200000000200000000,![1,1,9,12,1,18]),
     (42,119,1800,36,0x400000000,![5,1,12,12,2,10]),
     (21,74,1440,360,0x2000000000000000000000002000000000000000000000000000002000002000000000000000000,![1,2,3,2,5,8]),
     (42,119,360,180,0x400000000000000400004000400004000000000,![6,6,4,5,15,6]),
     (21,74,1440,120,0x20000000000020000000000,![1,3,2,1,6,8]),
     (14,37,360,180,0x20000020000000020000000000000000000020000,![1,3,2,4,2,2]),
     (21,56,1440,360,0x8000000000000000000000000,![6,1,4,1,1,8]),
     (21,68,1440,360,0x8000000000000000008000000000000000000000000,![3,1,4,1,4,8]),
     (21,44,1440,360,0x8000000000000000000000000000,![2,8,2,6,1,2]),
     (21,35,1440,120,0x10000000000000000000000000000,![8,4,3,2,1,3]),
     (42,89,720,180,0x200000000000000000,![3,12,10,12,4,1]),
     (21,35,1440,360,0x100000000000000000000000000000000000000000000,![8,2,5,2,3,1]),
     (21,44,1440,360,0x800000000000000000000000000000800000000000000000000000000000000000000000000000,![2,8,2,5,3,1]),
     (42,89,360,180,0x20000000000000000000000000,![1,15,10,12,2,2]),
     (35,101,10800,108,0x40000,![5,4,4,9,3,10]),
     (21,41,1440,120,0x400000000000000000000000000,![8,1,3,5,1,3])]
  let packed : Array ℕ := #[0x71b05a6585d65540d349140f04e34c2ca2481c61440c2040,0x65898b70f0c24a55e43e31c688429804085e0d63e039f79d,0x5dc3c248689159504084c658988b063024ab040a855e9a27,0x9c0c704563efb866589890400c510aa27b6178b58f05a35e,0xd7490f0406581292480c248b70f04eccc5ca6d89861720e8,
     0xa2fb53d4b70904249e5dc3e0df68b265805a85e2c23e0386,0x9a575c0c81c6144a55040cde6583e06860c24ab800e78456,0xa42040c702dc3c8e9f65899b05a0c25caa27b53d5158f058,0xb067b470f040a855e95480c248b70f80ece55e4658986144,0x129a27b5898b70f05aede5dc3e0dc689165804084c0c2488,
     0x5899e5dc6c2486884595500cfc6583e33860c2489040a85,0x1720c205ac652dc3feb86d7490f0400c210a248f6178b58f,0x3e068679d70f8c0e589965540d3d4bfc906c34c5ca6589aa,0xa855caa2765399158f04248c75c26f1c614465804085e0c2,0x58f6589a55e43c2486884a4904085e2dc3e039f0c249b05a,
     0x9868910c2040c702dc248b0679898f0400f05caa276a178b,0xc23e3386d5d709040645129548b4248b70f05a34c5ca658,0x40a8512926f65898b70f04249e5dc6e06868b22a89c0cfc,0xd4bfc905899e5dc3c24aa144a5505a85e2d83e03860f492b,0xc702dc3c868665898f800e42496a2fb53]
  let pick (j : ℕ) := ((packed[j/32]?.getD 0) >>> (6*(j%32))) % 64
  exact certified_patterns 6 7560 44 12 3 rows pick (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) n hn hc

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private lemma lcm_6_class_4 (n : ℕ) (hn : 44 ≤ n) (hc : (n-44)%12 = 4) :
    sumWithLcm 6 n := by
  let rows : Array (ℕ × ℕ × ℕ × ℕ × ℕ × (Fin 6 → ℕ)) :=
    #[(14,34,360,180,0x2000000002000002002000002002000002000000002,![1,1,6,4,1,1]),
     (14,32,360,180,0x4004000000004000004004000004004000004,![1,3,4,4,1,1]),
     (14,44,720,180,0x4004000000000000000000000000004000000004,![1,1,4,1,3,4]),
     (18,48,360,60,0x4004004004,![2,3,4,1,6,2]),
     (21,54,360,60,0x4004004004,![1,6,4,2,6,2]),
     (21,66,360,180,0x4000000000400000000000000400004,![1,1,4,6,6,3]),
     (14,36,360,180,0x40000000040000040040000040040000040000000040,![1,1,4,6,1,1]),
     (21,69,1440,120,0x8000000000008000008000008,![3,1,1,6,2,8]),
     (18,36,360,60,0x40,![3,5,4,3,1,2]),
     (14,30,360,180,0x200000000200000000200000000000200,![3,1,4,4,1,1]),
     (21,42,360,60,0x40040000040040,![6,2,4,6,1,2]),
     (21,54,720,60,0x40000000040,![3,2,4,6,4,2]),
     (42,108,360,20,0x44044,![3,6,12,12,3,6]),
     (21,36,1440,120,0x100000000000100,![8,3,2,4,3,1]),
     (14,34,720,180,0x2000000002000000000000000002000000002000,![4,1,1,4,1,3]),
     (14,32,360,180,0x4000000004000000004000000000000000004000,![3,1,4,2,3,1]),
     (21,51,360,60,0x200000200200200,![3,2,2,12,1,1]),
     (21,63,360,180,0x200,![3,1,4,4,3,6]),
     (14,26,720,180,0x20000000020000000000000000000000000020020000,![4,3,1,4,1,1]),
     (14,38,360,180,0x20000000000000000020000000020000000020000,![1,3,2,4,1,3]),
     (14,36,720,180,0x40000000040000000000000000040000000040000,![3,1,4,1,1,4]),
     (21,39,360,180,0x20000200000000000000000002000020000000002000,![6,6,1,4,1,3]),
     (21,51,720,60,0x2000000002000,![2,4,6,4,2,3]),
     (42,84,360,180,0x440000000040000000040000040000000040,![1,15,12,12,1,1]),
     (18,48,360,60,0x40040000040000,![3,1,4,3,5,2]),
     (21,48,1440,120,0x10000,![8,1,3,1,2,6]),
     (21,51,360,60,0x20020020020000,![2,6,2,4,6,1]),
     (14,38,360,180,0x20000020020000020020000020000000020020000000,![1,1,4,4,3,1]),
     (21,57,1440,360,0x80000000000000000000000000000000000000000000000000000000000080000,![4,4,3,1,1,8]),
     (21,69,1440,360,0x800000000000800000000080000000000000000000000000000000800000000000000000800000000080000,![1,2,6,1,3,8]),
     (42,102,360,20,0x22202,![6,3,12,12,6,3]),
     (21,63,360,180,0x200000020200200000000200000200200000200200000,![1,1,2,12,3,2]),
     (21,54,360,60,0x400400400400000,![1,1,12,2,2,3]),
     (21,36,1440,360,0x1000000000000000001000000000100000000000000000000000000000000000000000001000001000000,![8,3,1,6,2,1]),
     (21,42,1440,120,0x4000000000004000000,![8,3,1,1,6,2]),
     (21,63,360,180,0x2000000002000000020000000002002020000002,![1,3,5,4,2,6]),
     (14,40,360,180,0x400000000000400000000400000000400000000000,![1,1,4,4,1,3]),
     (42,120,360,60,0x400004400004000,![1,6,12,5,15,3]),
     (42,120,360,180,0x40000000040000,![3,1,12,10,15,1]),
     (21,66,1440,120,0x40000000000000040000000000,![3,1,4,3,2,8]),
     (42,90,360,180,0x200002000220000000020000000000200000000200000,![1,15,10,12,1,3]),
     (18,42,360,60,0x20020020020000,![2,6,1,4,3,2]),
     (21,42,360,180,0x400404000000400000000404004000400000000000,![6,3,4,4,1,3]),
     (35,89,5400,108,0x20000000,![5,2,9,12,2,5]),
     (18,42,360,60,0x2002,![2,5,3,4,1,3]),
     (28,64,1440,90,0x100000000000,![8,3,4,2,8,3]),
     (21,66,720,180,0x4000000000000000,![1,3,4,3,4,6]),
     (21,30,1440,360,0x40000000000000000000000000000040000000000000000,![8,4,4,3,1,1]),
     (42,90,720,180,0x2020000200020000200000000,![2,12,12,12,2,2]),
     (42,96,1080,180,0x400000000,![1,9,12,18,1,1]),
     (21,48,1440,360,0x100000100000000000000000100000000000100000100000000000000000100000000000000000000000,![4,6,1,1,8,1]),
     (35,67,7200,72,0x80000000000000,![10,8,3,8,1,5]),
     (42,120,1080,180,0x400000000400000400000000400000000000,![1,1,12,18,9,1]),
     (21,48,1440,360,0x1000000000000000000000000000000000000000000000000000000000001000000000000000000000000,![8,1,1,3,4,4]),
     (21,57,1440,120,0x8000000000000000000000000,![6,2,1,3,1,8]),
     (21,42,1440,360,0x400000000000000000000000000,![8,1,3,2,6,1]),
     (42,84,720,60,0x40000000000000,![12,1,12,12,2,3]),
     (21,39,720,180,0x20000000000000000000000000000,![6,4,3,4,3,1]),
     (21,39,360,180,0x2000000000000000000000000000000000,![3,6,6,4,1,1]),
     (30,66,3600,36,0x2000000,![10,1,6,4,4,5]),
     (42,150,720,180,0x200000000000000000,![1,4,1,12,12,12]),
     (42,162,3600,180,0x200000000000000000,![1,1,1,12,12,15]),
     (42,120,360,180,0x40000000000000040000000040000000000000000000,![2,1,12,15,10,2]),
     (21,75,1440,360,0x2000000000000000000000000000002000000000000000000000000000000000000000000,![1,1,3,4,4,8]),
     (42,132,1440,180,0x4000000000400004000000000000000000000,![2,2,12,6,12,8]),
     (21,36,1440,120,0x10000010000000000010000,![8,2,6,1,1,3]),
     (42,48,3600,180,0x400000000000000000000000000,![15,12,12,1,1,1]),
     (42,114,1080,180,0x200000000000000000000000000000000000,![1,1,18,12,9,1]),
     (42,114,1440,180,0x80000000000000000000000000000000000000,![1,8,12,10,3,8])]
  let packed : Array ℕ := #[0x146809930302172c5419426488901e3868c16284880e182840608080,0x30509a03e4018e4a31223347838636111020201085407c81e3a70d92,0x4828d155818dab4658080423102a52794064e2c51a020130c088c49e,0x2a0128c627c81e6018d8b52bc08006b822a1278ead2680f901e2068c,0x364919a0200c0c085c49e06502a0544078e4a3120a34794863611516,
     0x2c798082681b821e396271628d1e0ed8d8430080b5683101f20cd906,0x523058a12783860a11182020128c40a881e50181925869c804c31238,0x54080807af101f207983b364949a026418c085cb3a3a509923e4078e,0x641938b14680807c20223127819426815102a3928c487cd1e5218d84,0x88c49e60b49a03e407c01a3120a345438636fcc160201a0c40a961e,
     0x1e3928c4828d1e6018d844458a804a30c112079906062c52f0202085,0x36101820301a0c407c8338418d884668080063021712794140a80f90,0x2079906364851a2a01f0c48e0b1e06509a0540878e429c58a34794b6,0x823022a2c54c142648f901e3868c162849e0e1970454080804a3101f,0x3e40c0e4a3122334796063611102020108540a881e3a701925868099,
     0x5218dbf0658080683101786794064e2d49a020018c085c49e50509a0,0x67c81e6418d8b151008030142231278ead26815101f0068c4828d39,0x20208c08a849e30514a03e4078e4a3120a34794063611108740128c,0x26815021e394a71628d1e0ed8d8446080b5423102a20559060648f9a,0x128c407c81e5018d925268a807c312382c78e94]
  let pick (j : ℕ) := ((packed[j/32]?.getD 0) >>> (7*(j%32))) % 128
  exact certified_patterns 6 7560 44 12 4 rows pick (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) n hn hc

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private lemma lcm_6_class_5 (n : ℕ) (hn : 44 ≤ n) (hc : (n-44)%12 = 5) :
    sumWithLcm 6 n := by
  let rows : Array (ℕ × ℕ × ℕ × ℕ × ℕ × (Fin 6 → ℕ)) :=
    #[(14,35,360,180,0x2000000002000002002000002002000002000000002,![1,3,3,4,1,2]),
     (18,43,360,60,0x2002000002002,![1,6,3,4,1,3]),
     (18,37,360,60,0x4004004004,![2,6,4,2,3,1]),
     (18,49,360,60,0x4004004004,![1,3,4,3,6,1]),
     (21,55,360,180,0x400400404400004400400404404000400400400404004,![1,1,12,1,3,3]),
     (21,67,360,180,0x400000000400000400404004400004000400004,![1,3,4,2,5,6]),
     (14,37,360,180,0x40000000040000040040000040040000040000000040,![1,2,4,3,2,2]),
     (21,70,1440,120,0x8,![3,1,2,3,4,8]),
     (18,37,360,60,0x40040000040040,![6,1,4,3,1,3]),
     (18,49,720,60,0x40040000040040,![3,1,4,3,4,3]),
     (21,43,360,180,0x40400000040400400000400040000400000000040,![3,1,12,3,1,1]),
     (21,55,360,180,0x40000000040000040040000040040000040000000040,![1,2,4,12,1,1]),
     (21,67,1080,180,0x40000000040000040000000040000040000000040,![3,1,4,3,1,9]),
     (42,121,360,180,0x40000400000000000000004000040000000000004,![6,1,12,2,15,6]),
     (14,35,360,180,0x2000000000000000000000000000000000002000,![3,2,1,4,1,3]),
     (21,40,360,180,0x2000000002200002000000000002000000000000200,![6,2,6,4,1,2]),
     (21,52,360,180,0x202000200200200200000200200200200000200200200,![3,1,3,12,1,1]),
     (21,64,1440,120,0x200,![3,1,5,3,1,8]),
     (35,90,3600,12,0x20,![10,3,1,4,12,5]),
     (14,39,360,60,0x20020020020000,![1,3,1,4,3,2]),
     (21,40,360,180,0x2200000002200000200202000200002000202002,![6,5,2,4,1,3]),
     (14,31,360,180,0x200000000200000000200000000200000,![3,3,1,4,1,2]),
     (21,64,360,180,0x200002000200002002000200002200202002200202002,![1,1,2,12,2,3]),
     (21,28,1800,180,0x20000000020000000020000000000000000020020000,![10,3,2,4,1,1]),
     (21,40,360,180,0x20000000000000020020000000000020000020020000,![6,3,4,4,3,1]),
     (21,52,360,180,0x20020020020000020020020020000020020020020000,![3,3,4,4,6,1]),
     (21,64,360,180,0x20000000020000000000020000000020000020020000,![1,3,2,4,10,1]),
     (21,55,360,180,0x40000000040000000000000000040000000040000,![3,2,4,6,3,3]),
     (35,107,1800,12,0x400,![5,1,12,1,1,15]),
     (21,28,720,180,0x200000200200000200200000000000000200200,![12,1,1,4,2,1]),
     (21,79,720,180,0x400400000000000000400400000000400000400000,![1,1,4,2,1,12]),
     (18,43,360,60,0x20020020020000,![3,3,3,4,3,2]),
     (21,31,1440,120,0x4000000000004000000,![8,6,1,2,3,1]),
     (21,43,360,180,0x4000000000000004000000000000004000000,![3,6,4,4,3,1]),
     (21,55,1440,360,0x4000000000000000004000000000000000000000000000000000000000000000000000004000000,![3,3,3,3,8,1]),
     (42,109,360,180,0x440004404004000040404004004000000004404004000,![1,6,12,15,6,2]),
     (35,118,1800,36,0x200000,![5,1,1,12,1,15]),
     (14,33,360,180,0x4000000004000000004000000004000000,![2,3,4,1,1,3]),
     (42,91,360,180,0x20000200020000200000000000000200000,![6,15,5,4,6,6]),
     (42,103,360,180,0x200022000220002000020000000000000022000200000,![1,15,5,12,3,6]),
     (21,67,360,180,0x400004000004000000000000000000400000000000,![2,2,4,1,6,6]),
     (14,33,360,180,0x4000000000000000000004000000004000004000,![2,2,4,2,3,1]),
     (21,52,360,180,0x2000000002002000000000000002000000000000,![2,1,10,4,1,3]),
     (21,37,1440,120,0x100000000000100000000000000,![8,3,1,5,3,1]),
     (21,70,1440,360,0x800000000000000000000000000000000000000000000000000000800000000000000000800000000000000,![1,2,5,2,3,8]),
     (21,64,360,180,0x2000020002000020022000020002000020000000000,![1,1,6,4,6,3]),
     (35,87,1800,36,0x4000004,![5,6,4,12,3,5]),
     (42,91,1800,36,0x200000000,![10,2,12,12,1,5]),
     (42,103,720,180,0x20000000000200000000200000000,![1,12,8,12,6,3]),
     (35,79,1800,36,0x40,![10,2,4,12,2,5]),
     (42,133,720,180,0x400000000000000400000000000000400000000000,![1,1,12,10,12,6]),
     (42,151,720,180,0x200000000000200000200020000000000000,![1,3,2,12,12,12]),
     (42,163,1440,180,0x200000000000000000,![3,1,1,12,1,24]),
     (21,61,1440,360,0x100000000000000000000000000000000000000000,![1,3,5,2,8,2]),
     (21,70,1440,360,0x800000000000000000000000000000800000000000000000000000000000000000000000000,![1,3,2,5,2,8]),
     (21,37,1440,360,0x10000000000000000010000000000000000000000000000000000000000000000,![8,2,5,2,1,3]),
     (35,68,21600,216,0x80000000000000000000000000000000,![10,8,2,9,1,5]),
     (42,121,720,180,0x400000000000000000000000000,![1,4,12,10,12,3]),
     (42,121,360,180,0x40000000000000040000000000000000000000000000,![1,2,12,15,10,2]),
     (21,49,1440,360,0x10000000000000000000000000000000000000000000000000000000000000000,![8,1,1,4,1,6]),
     (21,43,1440,360,0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000,![8,1,2,5,2,3])]
  let packed : Array ℕ := #[0x6996172481165540c24d24503ce34c2ca2481c61440c2040,0x2484c45900c206349a6585c64e28607c078510241475c4db,0x6da6580464d25aaa407a81087e798630b059940705916554,0x500c63496430bc64c87ee9400c206d54fb1c4c4590248ae3,0x4d26999402481215670c204429051d7232ed6677c64c40c2,
     0xa8f2484c42ae0ce04c2ed6585dc4e42487f2785116054746,0x7cc6ca0c21c6a045aa5007051087d47464c2059600373496,0x860040d33116430bdc4c87d99570c206d54fb314d24503ce,0x98631b2999402489165540c24c429051d3634ad6487c64c4,0x116554d9c4c45900c2ae32da6585c64d22487c07a8102075,
     0x2487e36da6580464c45a0500c732487cf7464c206e940dc5,0x4e40c2072e63116438bc64c86996000c206156799e144590,0x549864db699600ea37d6ab00c24c42aea4eacc2ed6487dc,0xdc51165542484d2590a4e04c2caba71c61622487c0705102,0x5902487e349a6420464c4860a4078510841475c4c205997b,
     0x7c64d20c204037310aba7bc630b7d96000c292d56799e4c4,0xc204f7464db2ae940248116554d9c4c429051dae32ed658,0x9403681215672487c45900c20632da6675c64e22483c0c63,0x4c4f2e24e7cc6ca64205c4e45aa53278510a7d47464c2b59,0x723116427bc64c87d9600ea306d40fb1e]
  let pick (j : ℕ) := ((packed[j/32]?.getD 0) >>> (6*(j%32))) % 64
  exact certified_patterns 6 7560 44 12 5 rows pick (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) n hn hc

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private lemma lcm_6_class_6 (n : ℕ) (hn : 44 ≤ n) (hc : (n-44)%12 = 6) :
    sumWithLcm 6 n := by
  let rows : Array (ℕ × ℕ × ℕ × ℕ × ℕ × (Fin 6 → ℕ)) :=
    #[(14,36,360,180,0x2000000002002000000002000002002000002002,![3,1,2,4,1,3]),
     (18,44,360,60,0x2002000002002,![3,1,6,4,1,3]),
     (21,32,360,180,0x40040000044040040040000044040040044000040044,![6,6,4,3,1,1]),
     (18,50,360,60,0x4004004004,![1,3,4,4,3,3]),
     (21,56,360,180,0x44004000044000000004004040000044000004044,![3,1,4,6,6,1]),
     (21,68,360,180,0x404404004004400000400404004400400004400004,![1,3,4,1,6,6]),
     (14,38,360,180,0x40000000040000040040000040040000040000000040,![1,2,4,3,1,3]),
     (42,92,360,180,0x220000000220000000020000000002000000200200002,![2,15,6,12,6,1]),
     (42,104,360,180,0x220000000220002020020000220000000020200200002,![6,10,2,12,6,6]),
     (18,50,720,60,0x40040000040040,![3,1,4,3,3,4]),
     (21,44,360,60,0x40000040040,![3,5,4,6,2,1]),
     (42,152,720,180,0x2000000200002000000000000202000000000000002,![1,2,3,12,12,12]),
     (21,38,1440,360,0x100000000000000000100000001000100000000000000000000000000000100000000000100,![8,3,2,3,3,2]),
     (21,41,360,180,0x20000000200200000020200000200000020220200,![3,6,5,4,2,1]),
     (21,53,360,60,0x200000200200200,![3,2,1,12,2,1]),
     (21,65,1440,360,0x200,![3,2,3,3,2,8]),
     (14,28,360,180,0x20020000020000000000020000000000000020020000,![3,3,2,4,1,1]),
     (14,26,360,180,0x40000000000000000000000040000000000040000,![3,3,4,2,1,1]),
     (21,59,1440,360,0x800000008000000000000000000000800,![6,2,1,1,3,8]),
     (21,41,720,180,0x200000000000000200000000000000000002000,![6,4,3,4,1,3]),
     (21,53,360,180,0x2020000002002000020000000002000020002000,![1,6,4,4,3,3]),
     (21,44,720,180,0x4004000000000000004000000000000000004000,![4,4,4,5,3,1]),
     (18,44,360,60,0x20020020020000,![1,3,6,4,3,1]),
     (18,56,360,60,0x20020020020000,![1,3,1,4,6,3]),
     (42,134,720,180,0x400000000000000400000000040000400000000040,![1,1,12,15,1,12]),
     (14,40,360,180,0x20000020020000020020000020000000020020000000,![1,2,2,4,3,2]),
     (21,59,1440,360,0x80000000000000000000000000000000000000800000000000000000000080000,![2,6,3,1,1,8]),
     (21,29,720,180,0x200000200200000200200000200000000200200,![12,1,1,4,1,2]),
     (21,44,360,180,0x400000000000400000000400000400400000400000,![1,10,4,1,2,3]),
     (21,80,720,180,0x400400000000400000400400000400400000400000,![1,1,4,1,2,12]),
     (21,44,360,180,0x400000000000400000000004000000004000004,![2,3,12,1,1,2]),
     (21,56,360,180,0x4000000004400000000000000004400000,![1,6,4,1,6,3]),
     (21,50,1440,360,0x10000000000000000010000000000000000010000000000000000000000000000000000010000000,![4,4,3,1,8,1]),
     (21,65,360,180,0x20000020000002000000020000000022000020000000,![1,3,4,4,3,6]),
     (14,42,360,180,0x400400000000400000000400000000400000000000,![1,1,4,2,3,3]),
     (42,110,360,180,0x440000400044000000004000004000040000400044000,![3,6,12,5,15,1]),
     (21,65,720,180,0x200000000200200000000200000200000000200000000,![1,1,1,12,4,2]),
     (21,56,720,180,0x400000400400000000400000400000000000400000000,![1,1,12,1,2,4]),
     (30,68,1800,36,0x2000000,![5,3,12,4,1,5]),
     (14,32,360,180,0x200000000200000000000000,![3,1,3,4,2,1]),
     (21,65,720,180,0x2000000002000002002000002000000002000000000,![1,1,6,4,5,4]),
     (35,73,7200,72,0x800000,![10,8,2,4,6,5]),
     (14,36,360,180,0x2000000002000000002000000002000000000000000,![2,1,3,4,3,1]),
     (14,34,360,60,0x4004004004,![1,3,4,2,3,1]),
     (21,77,1440,360,0x2000000000000000000000000000000000000000000000000000000000002000000000000,![1,1,1,4,8,6]),
     (21,41,720,180,0x2000000000000002000020000000000002,![4,6,3,4,3,1]),
     (21,68,1440,360,0x40000000000000,![3,1,4,1,4,8]),
     (21,71,1440,360,0x800000000000000000000000000000000080000000800000000000000000800000000000000,![1,1,6,2,3,8]),
     (42,104,720,180,0x20000000000000000000200000000020000000,![12,1,1,12,15,1]),
     (42,98,1080,180,0x400000000,![2,9,12,12,6,1]),
     (42,122,360,180,0x400000400000000000000000004000000004400000000,![1,3,12,10,15,1]),
     (21,68,360,180,0x40000000040000040040000040000000040000000000,![1,1,4,3,10,2]),
     (35,88,1800,36,0x4004000,![5,3,12,4,6,5]),
     (21,71,1440,360,0x8000000000000000000000000,![3,1,1,4,4,8]),
     (21,41,360,180,0x20000000020000020020000000000000000000000000,![2,10,1,4,3,1]),
     (21,62,1440,360,0x1000000000000000000000000000000000000000000000000000001000000000000000000000000000,![3,1,2,5,8,2]),
     (21,38,1440,120,0x10000010000010000000000010000,![8,1,6,2,1,3]),
     (42,104,360,180,0x2000000000000000,![1,10,12,12,1,6]),
     (42,92,1800,180,0x200020000200000000000000000,![10,3,10,12,2,5]),
     (42,122,5400,180,0x400000000000000000,![5,1,12,9,5,10]),
     (21,77,1440,360,0x2000000000000000000000000000000000000000000,![1,1,3,2,6,8]),
     (21,50,1440,360,0x100000000000000000000000000000000000000000000,![8,1,1,1,6,4]),
     (35,104,10800,108,0x40000,![5,3,4,9,4,10]),
     (42,110,1440,180,0x400000000000000000000000000,![1,6,12,16,3,4]),
     (42,122,1080,60,0x400000400000,![1,5,12,9,9,6]),
     (21,59,1440,360,0x8000000000000000000000000000008000000000000000000000000000000000000000000000000000000,![4,4,1,3,1,8]),
     (21,50,1440,360,0x10000000000000000000000000000000000000000000000000000000000000000,![8,1,1,3,2,6]),
     (42,116,360,180,0x20000000000000000000000000000000000000000000,![1,6,12,12,5,6])]
  let packed : Array ℕ := #[0x1408698125cb15284c192224078e1a0060b08284880e182840608080,0x125cb254838180028d12128350060a7cf172c00e85067070d3668c90,0x44841ad0218cac42515803a144972c20386221008256a94a308a13a6,0x5a0192362907080e184972c095aa061409e4ec179d0a40e0e1a6c62e,0x32410941aa84972c55a0806742a5383868064cd10a045cb060a10182,
     0x28dc49a2240f3406000b344281366a48c9f125cb183a14fa41c4cd86,0x2c2c20a06e43860a110945600e85125c70d36181900209b2a708d128,0x2ad0080762d2a41cc1d261240b026c601853ea012d5e488904838697,0x5e1888414086aa12142154e2019d0a94f0e26019234484a172c18284,0x8793ad745cb1048381bd18cd12104d900632f04972c00e850670088,
     0x1a5cb23442810d0218c842a5098018984971c34d86061008256a9c05,0x3210182026203f4a9073e741849042506aa0614f9e682039d0a7ce0e,0x1c34d8632410825aa9c174484a08067489038d158018cd10a125cb41,0x701422804b4497224120e560008b082810840182a63c5cb003a1419c,0x48389972c8d12106340863210ab45600e85127070d366819002095c2,
     0x2c18cac0650080802d29e6820386225cb026ca81a33ea13880e7429f,0x69070d3618c8414095aa125cb214ec179d0a40e0e1a6c6334498497,0x56a9c050855a37125cb25483818002cd10a04d90060a7c4825a01923,0x2240e34125cb0b442818d03042842a515983a152971c4cd860641094,0x19234a907080e184904209b2a708d128862039d]
  let pick (j : ℕ) := ((packed[j/32]?.getD 0) >>> (7*(j%32))) % 128
  exact certified_patterns 6 7560 44 12 6 rows pick (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) n hn hc

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private lemma lcm_6_class_7 (n : ℕ) (hn : 44 ≤ n) (hc : (n-44)%12 = 7) :
    sumWithLcm 6 n := by
  let rows : Array (ℕ × ℕ × ℕ × ℕ × ℕ × (Fin 6 → ℕ)) :=
    #[(14,37,360,180,0x2000000002002000000002000002002000002002,![2,2,2,4,1,3]),
     (18,45,360,60,0x2002000002002,![2,2,6,4,1,3]),
     (21,54,360,60,0x2022020020002,![2,3,6,4,3,3]),
     (18,51,360,60,0x4004004004,![1,3,4,2,6,2]),
     (27,72,360,20,0x22202,![3,3,3,12,3,3]),
     (21,69,360,180,0x40000404000000440000000404040400400000000044,![1,1,4,6,3,6]),
     (14,39,720,180,0x40000000040000040040000040040000040000000040,![1,1,4,3,4,1]),
     (42,51,720,180,0x40000400040000440000400044000400000000004,![12,15,12,1,1,1]),
     (18,39,720,60,0x40040000040040,![3,4,4,3,2,2]),
     (14,33,360,180,0x200000000000200000000000000200200,![3,2,1,4,3,1]),
     (21,45,360,60,0x40000040040,![3,5,4,6,1,2]),
     (42,99,360,180,0x400000000000000000000000000000000004,![1,10,12,12,6,1]),
     (21,39,1440,360,0x1000100,![8,3,1,3,5,1]),
     (14,35,360,180,0x4000000004000000004000000000000000004000,![2,1,4,3,3,1]),
     (21,54,360,60,0x200000200200200,![3,1,2,12,2,1]),
     (21,66,1440,360,0x2000000000000000000000000000000000000000200,![3,1,3,5,1,8]),
     (14,29,360,180,0x20000000000000000020000000020000000020000,![1,6,1,4,1,1]),
     (18,39,360,60,0x4004004004,![2,6,4,1,3,2]),
     (21,45,360,180,0x400004404400004400400004400000000000400004000,![3,1,12,1,3,1]),
     (18,45,360,60,0x20020020020000,![2,3,4,4,3,2]),
     (42,123,720,180,0x40000000040000000000000000040,![1,1,12,15,12,1]),
     (14,23,720,180,0x4000000000004000000004000000004000000,![4,3,4,1,1,1]),
     (14,35,360,180,0x4000000004000000004000004004000000,![1,3,4,2,2,2]),
     (21,57,360,60,0x40040000040000,![3,1,4,6,5,2]),
     (14,41,360,180,0x20000000000000000000000000000020000000,![1,1,3,4,3,2]),
     (54,135,720,20,0x4040,![3,12,12,12,12,3]),
     (42,93,360,20,0x22200,![6,6,12,12,3,3]),
     (21,42,360,180,0x20000200002200022020200022002200000020200002,![6,1,6,4,3,1]),
     (21,66,360,180,0x20000200000000200000200202000020200000,![1,1,1,12,3,3]),
     (21,33,360,180,0x40000000000040000000000000040040000004000000,![6,6,4,2,2,1]),
     (21,45,360,180,0x4000000004000000004000000004000000,![3,6,4,4,1,3]),
     (21,57,360,60,0x4004004000,![2,3,4,4,6,2]),
     (14,27,720,180,0x40000000040000040040000040040000040000000040,![4,1,4,3,1,1]),
     (42,99,360,20,0x44040,![6,3,12,15,3,3]),
     (21,48,1440,120,0x80000080000000000080000000,![1,8,3,5,1,3]),
     (30,69,1800,36,0x2000020,![10,2,3,4,6,5]),
     (14,31,720,180,0x400000000000000000400000000400000000400000,![4,1,4,1,1,3]),
     (30,87,1800,36,0x4000040,![5,3,4,6,2,10]),
     (42,123,720,180,0x40000000000040000000000000000040000000040000,![3,1,12,10,12,4]),
     (18,57,360,60,0x2000000000000,![2,1,3,4,2,6]),
     (21,72,1440,360,0x80000000000000000000000000000000000000000000000000000000000000000000000080000000000,![1,1,6,1,4,8]),
     (42,105,1080,180,0x200000000200200000000200000200200000200200000,![1,18,1,12,1,9]),
     (21,57,1800,180,0x400000000000000400000000400000000000,![1,1,12,1,1,5]),
     (42,123,720,60,0x400000000400000,![1,5,12,8,10,6]),
     (35,57,1800,36,0x40000000,![15,1,12,1,1,5]),
     (21,42,360,180,0x20000000000000,![6,3,4,4,1,3]),
     (42,111,720,180,0x400000000000000040400000000000000000004000000,![1,6,12,15,4,4]),
     (42,123,720,60,0x400004000000,![1,6,12,5,12,6]),
     (35,81,1800,36,0x40,![10,6,4,3,2,10]),
     (21,63,1440,120,0x1000000000000000000000,![3,1,1,6,8,2]),
     (21,39,1440,120,0x10000010000000000000000,![8,1,6,1,2,3]),
     (21,60,1440,120,0x8000000000000000000000000,![6,1,1,3,2,8]),
     (14,27,360,180,0x40000000000000000000000000000000000000000,![3,3,4,1,2,1]),
     (14,37,360,180,0x2000000000000000000000000000000000000000000,![1,2,3,4,3,1]),
     (21,57,720,180,0x40000000000000040000000000000000,![3,1,4,8,1,4]),
     (42,111,360,180,0x400000000000000000004000000000000000,![1,6,12,12,10,1]),
     (42,165,1080,180,0x200000000000000200000000000000000,![1,1,1,12,9,18]),
     (42,81,1440,180,0x20000000020020000000000000000000000,![1,24,1,12,1,3]),
     (21,33,1440,360,0x40000000000000000000000000000000000000000000000,![8,4,1,6,1,1]),
     (21,78,1440,360,0x200000000000000000000000000000000000000000000000000,![1,1,2,3,6,8]),
     (35,70,21600,216,0x80000000000000000000000000000000,![10,8,1,9,2,5]),
     (21,45,1440,120,0x400000000000000000000000000,![8,2,3,1,1,6])]
  let packed : Array ℕ := #[0x1025955084d22440d10503ce3403052ca2481c61440c2040,0x6884d048e0c006285c09b68681f79d4c03040dc39b699617,0x5c40ed04682c702100ac5a884e9a068270425959a57e40a3,0x6c0c1985c3a96861484dd5950d105e09b6a315070e348bee,0x8251025a3c884d22710d106a48e3401225ca09b4c615f0d1,
     0x9b688d104840c00625ca09b6b361f7824d5bc485c05b1c6,0x4f7d840d11c6819482100ac58484e96861570656f59a3864,0x4a7040e19a923a96a36174c25950d17de25b1f011070e340,0x1c68172825955087d20840d105048e6c012285c0884c615f,0x12409b6b94d048e0d1bc55d925b10682c3c24c0ac40d1065,
     0x3484e25c40a704681f4a5100c238484e968615107a595c85,0x61f0c2055bee8523bc1c68087026c40d17de2711f913b70e,0x5b68681711db7552e4dc0840d1150f593401225ca0884f3,0x9857e425b1c84d070e367045d992651068237824c0ac50dc,0x70e6c84e284409104681f4a3580e05a883a96846170426d5,
     0x4c682c0c2040af72d21291c68174c26d50d17de0996b9110,0xdc05b68683611d595c884d20846a705048e365bc55e3248,0x599c857d22711c84ea48e0c00625ca0a368681f7886c0c04,0xd10f633484e25ca09107361f482115bc58524dba060d1702,0xaee8523a96861574dd6f59a70640996a5]
  let pick (j : ℕ) := ((packed[j/32]?.getD 0) >>> (6*(j%32))) % 64
  exact certified_patterns 6 7560 44 12 7 rows pick (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) n hn hc

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private lemma lcm_6_class_8 (n : ℕ) (hn : 44 ≤ n) (hc : (n-44)%12 = 8) :
    sumWithLcm 6 n := by
  let rows : Array (ℕ × ℕ × ℕ × ℕ × ℕ × (Fin 6 → ℕ)) :=
    #[(14,38,360,180,0x2000000002000002002000002002000002000000002,![1,2,3,4,2,2]),
     (14,36,360,60,0x4004004004,![1,3,4,1,3,2]),
     (21,34,360,180,0x40004004004004000004004004004040004004004004,![6,6,4,1,3,1]),
     (21,46,360,180,0x4404000004400400004404000000404000004004,![2,2,12,1,3,1]),
     (21,79,720,180,0x2000000002000000000002000000002000002002,![2,1,1,4,1,12]),
     (14,28,360,60,0x40040000040040,![3,2,4,3,1,1]),
     (14,40,360,180,0x40000000040000040040000040040000040000000040,![1,1,4,3,3,2]),
     (42,94,360,180,0x20000200200000000020200200002000000200200002,![6,5,12,12,6,1]),
     (18,40,720,60,0x40040000040040,![3,4,4,3,1,3]),
     (18,52,360,60,0x40040000040040,![3,1,4,3,1,6]),
     (21,46,360,180,0x440000000040000000000000040000000004000040,![3,6,4,3,2,3]),
     (21,58,360,180,0x40000004044000040044004040044000040004000040,![1,3,4,6,6,1]),
     (42,112,360,180,0x4000000004000000000400000000004000400004,![1,10,12,1,15,3]),
     (21,40,1440,120,0x100000000000100000000000100,![8,3,1,2,6,1]),
     (14,38,360,180,0x2000000002000000000000000002000000002000,![1,3,2,4,1,3]),
     (21,55,360,180,0x2000220000000222000020220000000020020000200,![3,3,3,4,6,2]),
     (21,67,1440,120,0x200,![3,1,2,6,1,8]),
     (14,30,360,180,0x20000000000000000020000000020000000020000,![2,3,3,4,1,1]),
     (18,58,360,60,0x2002000002002,![1,1,3,4,6,3]),
     (18,52,720,60,0x4004004004,![1,3,4,3,3,4]),
     (21,43,360,180,0x2000000002000000000002000000002000002002,![2,10,1,4,1,3]),
     (18,34,360,60,0x20020020020000,![6,3,1,4,3,1]),
     (18,46,360,60,0x20020020020000,![3,3,1,4,6,1]),
     (21,31,1800,180,0x20000000020000000020000000000000000020020000,![10,3,1,4,1,2]),
     (21,34,360,180,0x40000040040000040000000040000000000040000,![6,5,4,4,1,1]),
     (21,67,360,180,0x20000000020000000000020000000020000020020000,![1,3,1,4,10,2]),
     (21,58,720,180,0x40400000040000000000400000040000000440000,![3,1,4,6,4,3]),
     (14,42,360,180,0x20000000000000000000000000000020000000,![2,1,1,4,3,3]),
     (21,61,1440,360,0x80000000000000000000000000000000000000008000000000000000000080000,![3,2,6,1,1,8]),
     (42,94,360,180,0x200000000020200200000020000200200000020000200,![6,3,15,12,5,1]),
     (42,106,360,180,0x200000000200000000000000000000000000200,![6,1,12,12,10,1]),
     (21,55,360,180,0x200000000200200000000200000200200000200200000,![1,2,4,12,1,1]),
     (18,40,360,60,0x4000000,![3,3,4,4,3,1]),
     (21,70,360,180,0x400000000400000400400000400000000400000,![1,1,4,2,10,3]),
     (21,40,1440,360,0x10000000000000001010000000000000000010000000000000000010000000000000000000001000000,![8,2,3,3,2,3]),
     (21,43,360,180,0x2000000002000002002000000002000000020000000,![2,6,6,4,2,1]),
     (35,93,1800,36,0x20020000,![5,3,12,4,1,10]),
     (42,112,720,180,0x404000000000000004004000000000004004000,![2,6,12,8,12,2]),
     (18,46,360,60,0x2000002002,![1,3,6,4,1,3]),
     (21,67,720,180,0x200000000200000000000200000200200000200200000,![1,1,1,12,2,4]),
     (21,70,720,180,0x4000000000000000004000000004000000004,![1,1,4,1,12,2]),
     (35,75,7200,72,0x800000,![5,8,12,2,3,5]),
     (21,67,360,180,0x2000020002000022022000020002002020000000000,![1,1,6,4,3,6]),
     (42,124,1440,60,0x400000,![1,2,12,16,5,6]),
     (21,55,1080,180,0x2000000000000,![1,2,9,4,2,3]),
     (42,82,1080,180,0x20000000020000000020000000200000000020000000,![9,1,18,12,1,1]),
     (42,106,720,180,0x20000000000000000000200000000,![1,15,1,12,12,1]),
     (42,100,360,180,0x400000000000000400400000000,![6,2,12,15,6,1]),
     (42,112,10800,36,0x400000000,![5,3,12,8,9,5]),
     (42,124,360,180,0x440400400000000440400400004000400404400000000,![2,1,12,15,6,6]),
     (42,106,360,180,0x20000200200000020000000200000022000000000,![1,6,15,12,6,2]),
     (21,31,1440,360,0x200000000200000000000000000000000000000000000000000000000000200000000000000000000000,![6,8,1,4,1,1]),
     (21,43,360,180,0x200000000020000200000000000000000000000,![3,6,4,4,3,1]),
     (21,22,720,180,0x40000000040000000040000000040040000000000000,![12,2,4,1,1,1]),
     (21,49,1440,360,0x8000000000000000000000000000008080000000000000000000000000,![1,8,2,6,1,3]),
     (21,34,1440,360,0x400000000000000000000000000,![8,1,6,4,1,1]),
     (21,61,1440,360,0x800000000000000000000000000000000,![4,4,1,1,3,8]),
     (21,73,1440,360,0x800000000000008000000000000000000000000000800000000000000000000000000000000,![3,1,1,2,6,8]),
     (42,142,1440,180,0x200000000000000000,![1,3,1,12,24,1]),
     (35,89,5400,108,0x2000000000000000000000,![5,2,9,12,2,5]),
     (21,64,1440,360,0x100000000000000000000000000000000000000000,![1,3,2,5,8,2]),
     (21,61,1440,360,0x8000000000000000000000000000000000000000800000000000000000000000000000000000000000000,![2,6,1,3,1,8]),
     (21,34,1440,360,0x40000000000000000000000000000000000000000000000,![8,3,2,6,1,1]),
     (21,28,1440,360,0x100000001000000000000000000000000000000000000000000000000,![8,6,2,3,1,1]),
     (42,94,5400,180,0x200000000000000000000000000,![5,9,10,12,1,5]),
     (42,106,1800,180,0x200000000000000000200000000000000000000000000,![5,5,10,12,5,5]),
     (42,136,1440,180,0x400000000000000400000000000000000000000000,![2,2,12,6,8,12]),
     (21,34,1440,360,0x400000000000000000000000000000400000000000000000000000000000000000000000000000000000000,![8,4,4,1,1,3]),
     (21,52,1440,360,0x10000000000000000000000000000000000000000000000000000000000000000,![8,1,1,1,4,6]),
     (42,118,1440,180,0x200000000000000000000000000000000000,![1,4,15,12,2,8]),
     (42,100,360,180,0x400000000400000000000000000000000000000000000,![1,10,12,12,5,2])]
  let packed : Array ℕ := #[0x32600971220b1504509920a4480f023868c16284880e182840608080,0x12202914e7c98e4c952191e8cb860a2c50202551212680f9e3a70d9a,0x34641124c182a454b008056304832c543860a2d50f02014a8080c114,0x28018b05e9cfae0e1828b145408026485aa048cead424539f02206a5,0xa90c8f02004881654132264829a063c08e62305aa1ec8b060a101a0,
     0x1e8c4880a441b7023933616a8c352e70d8b120809562857923ed1986,0x2c54d0a26803860a1018202018a1120c7953a1828b4c3da0044d922a,0x60808076c1d273ec8ead122cb15025c99216a812372e0291207c08e,0xe1829a1460080122020304509920a4418f68398a548a87882c1828b,0x80c1143af4b114e7c0a01a9459904d4b860a9048f025558c262933c,
     0x238b153464c122e182840608a0062fc4881e543860a2c53e0201128,0x501018203098b05e9cfc18018288323c080264858a04c83ad0a6939f,0x4c78e860a68c826a018b62c5562e2680291070c08e1afc5aa1e20b15,0x44a020304504880a4481f023868c1628c35721828b12080956284992,0x4e7da0e2c552191e493060a2c1820201121120c7b23a7098b4c3c0c4,
     0x2c182a4263c08056c23038ac83860a2cb1502009a016a81233ab4291,0x264931e0e1829a14600801220b150451c92424418f02cc6a516a87b4,0x201128160c13212202954e7c08e4c3059930d4b860a2c48246018a5,0xa445430238b1534289924cf4d8406080c26284d031ed19860a8150f,0x18b08c9cfc13a1828b2c55a80624922a1e8c3ad]
  let pick (j : ℕ) := ((packed[j/32]?.getD 0) >>> (7*(j%32))) % 128
  exact certified_patterns 6 7560 44 12 8 rows pick (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) n hn hc

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private lemma lcm_6_class_9 (n : ℕ) (hn : 44 ≤ n) (hc : (n-44)%12 = 9) :
    sumWithLcm 6 n := by
  let rows : Array (ℕ × ℕ × ℕ × ℕ × ℕ × (Fin 6 → ℕ)) :=
    #[(14,39,360,60,0x2002000002002,![1,2,3,4,1,3]),
     (18,47,360,60,0x2002000002002,![3,2,3,4,3,3]),
     (18,41,720,60,0x4004004004,![4,3,4,1,3,3]),
     (18,53,360,60,0x4004004004,![1,3,4,1,6,3]),
     (21,80,720,180,0x2000000002000000000002000000002000002002,![1,2,1,4,1,12]),
     (14,29,360,180,0x40,![2,3,4,3,1,1]),
     (14,41,360,180,0x40000000040000040040000040040000040000000040,![1,1,4,3,2,3]),
     (18,29,360,60,0x40000000000040,![6,3,4,3,1,1]),
     (18,41,360,60,0x40,![3,2,4,6,2,1]),
     (21,35,360,60,0x40000040040,![6,5,4,3,2,1]),
     (42,89,360,180,0x4,![3,15,12,4,2,6]),
     (21,59,360,180,0x40000000040000040040000040040000040000000040,![1,1,4,12,1,2]),
     (42,113,360,180,0x440004400404004000004000404004000004400004004,![2,6,12,6,15,1]),
     (42,167,1440,180,0x200000002000000000200000000000000002,![1,1,3,12,1,24]),
     (21,44,360,180,0x2200000202000000200000000202000000202200,![6,1,6,4,1,3]),
     (21,56,360,180,0x220000000220000000200000000000000000200,![3,1,1,12,3,1]),
     (21,68,1440,360,0x200,![3,1,4,1,4,8]),
     (14,31,360,180,0x20000020000000000020000000020000000020000,![3,3,1,4,1,2]),
     (14,35,360,180,0x200000000200000000200000000200000,![3,2,1,4,1,3]),
     (21,47,360,180,0x4004004004000004004000004000000004004000,![1,3,12,1,3,1]),
     (18,47,360,60,0x20020020000,![1,3,5,4,3,2]),
     (18,59,360,60,0x20020020020000,![1,3,1,4,3,6]),
     (21,41,1440,120,0x10000010000000000010000,![8,1,3,5,1,3]),
     (42,137,720,180,0x400000000000000000000000000000400000000040,![1,1,12,12,4,12]),
     (14,37,360,180,0x4000000004000000004000000004000000,![1,3,4,1,2,3]),
     (21,47,360,180,0x400440400400040400400400400040440400400440000,![3,1,12,1,1,3]),
     (21,59,720,180,0x40000000040000000000000000040000000040000,![3,1,4,6,3,4]),
     (14,43,360,180,0x20000000020000000020000000020020000000,![1,2,1,4,3,3]),
     (42,83,1440,180,0x20200000000000000200000000000000200,![6,6,16,12,1,1]),
     (21,74,1440,360,0x80000000000080000000000000000080000000000000000000000000000000000000000080000,![1,2,3,2,5,8]),
     (21,56,360,180,0x220000000200200000000220000200220000220200000,![1,3,2,12,2,1]),
     (21,71,360,180,0x400000000400000400400000400000000400000,![1,1,4,4,5,6]),
     (21,41,1440,360,0x1000000000000000000000001000000000000000000000000000001000001000000,![8,1,2,6,2,2]),
     (21,59,360,180,0x404004000400004004400004000400004400000,![1,6,4,1,3,6]),
     (21,32,1080,180,0x20000000020000000000000002020000000,![9,1,5,4,1,1]),
     (21,44,360,180,0x22000000002000002000000002000020000020000000,![2,6,6,4,1,2]),
     (14,33,360,180,0x400400000000400000400400000400400000400000,![2,3,4,1,1,3]),
     (21,80,1080,180,0x200000000000000020000000,![1,1,1,4,5,9]),
     (42,107,360,180,0x200002000020200000002020000200202000020020000,![1,6,15,12,5,3]),
     (21,71,1080,180,0x40000004000000000040000004000000004000000004,![1,2,4,4,1,9]),
     (21,62,4320,360,0x8000000000000000008000000000,![1,8,1,1,1,9]),
     (14,29,360,180,0x40040000040000000040000000040000000000040000,![3,2,4,2,2,1]),
     (42,95,360,180,0x200000000220000200000000200000200000000200000,![3,10,10,12,6,1]),
     (42,107,360,180,0x20000200002000020000000000000020200200000,![2,15,1,12,6,6]),
     (21,50,1440,360,0x80000000000000000000000000000000000000000000000000000000008000000000000000800000000000,![1,8,3,3,3,3]),
     (21,56,360,180,0x2000000002002000000000000002000000000000,![1,1,10,4,2,3]),
     (21,68,720,180,0x2000000000000,![1,2,4,4,4,6]),
     (35,94,1800,36,0x20000000,![10,2,3,4,6,10]),
     (42,113,360,180,0x4000000000400400000000000000004000000,![1,6,12,15,2,6]),
     (21,62,1440,120,0x800000800000800000000000800,![4,3,2,1,3,8]),
     (21,74,1440,120,0x800000800000800000000000800,![1,3,2,1,6,8]),
     (42,95,720,180,0x200000000200000000,![1,12,12,12,2,3]),
     (21,68,1800,180,0x200000000000000200000000000000000,![1,1,1,12,1,5]),
     (42,101,720,180,0x4000000000400004000000000400000000,![4,6,12,12,5,3]),
     (42,125,360,180,0x440400404000000440400404044000400404400000000,![1,2,12,15,6,6]),
     (14,37,360,180,0x4000000004000000004000000000004000004000,![2,1,4,2,3,2]),
     (21,68,1440,120,0x20000000000000000000000,![1,3,5,1,3,8]),
     (21,53,1440,360,0x100000000000000000000000000000000000000000000000000000000000100000000000000000000000,![2,6,2,2,8,1]),
     (21,62,1440,360,0x8000000000000000000000000000008000000000000000000000000,![3,2,5,2,1,8]),
     (21,35,1440,120,0x400000000000000000000000000,![8,4,3,2,1,3]),
     (21,44,1440,360,0x20000000000000000000000000000,![2,8,2,5,3,1]),
     (42,95,360,180,0x2000000000000002000000000000000,![1,10,15,12,1,3]),
     (42,143,2160,180,0x200000000000000000,![1,2,6,12,12,9]),
     (42,113,7200,180,0x400000000000000000,![5,2,12,10,8,5]),
     (21,35,1440,360,0x4000000000000000000000000000000000000,![8,3,2,5,2,1]),
     (21,65,1440,360,0x100000000000000000000000000000000000000000,![1,3,1,6,8,2]),
     (21,68,1440,360,0x2000000000000000000000000000000000000000000,![1,2,6,2,2,8]),
     (21,53,1440,360,0x10000000000000000000000000000000000000000000,![4,1,6,1,8,1]),
     (21,35,1440,360,0x4000000000000000004000000000000000000000000000000000000000000000000,![8,2,5,2,3,1]),
     (35,95,5400,108,0x40000,![5,6,4,9,1,10]),
     (63,233,1440,120,0x100000000000000000,![1,12,1,1,24,24]),
     (42,101,720,180,0x400000000400000000400000000000000000000000000,![1,10,12,12,4,3]),
     (21,71,1440,360,0x40000000000000000000000000000000000000000000000000000000,![1,1,4,6,1,8]),
     (21,32,1440,360,0x200000000020000000000000000000000000000000000000000000000000000000000000000,![6,8,2,1,3,1]),
     (42,119,360,180,0x20000000200000000000000000000000000000000000,![1,5,12,12,6,6]),
     (21,59,1440,360,0x400000000000000000000000000000000000000000000000000000000000000000000000000000000,![1,4,3,4,8,1]),
     (42,83,1080,180,0x2000000000000000000000000000000000000000000,![6,9,12,12,1,2])]
  let packed : Array ℕ := #[0x3224c172c54a132438182024480f1c0068c16284880e182840608080,0x4454a11327818002312a43c8d1063684995280101f0608f0e3a70d9a,0x34641820218daf5cb470040b10990ead506522c08930014270890926,0x4601b0c6ad0f2b661948b3224c00060809324999313e44c9e1c203b0,0x5245c1e3000b15424c92b06080a1323db806c305a41254a063610182,
     0x5a8d9080e44cbb06000a716904a644e8da126543976c7d2990239c86,0x2830d190609e860a109ad1c01b1f42647a6541818b023de0050b17a4,0x27000801afdf193c9999c362ca093088182024c92364c54916878700,0x541949a3224c006c2039324381820244c8f1c01b0c6a907950e18da1,0x89092664c4a1132781826c9c5a43c8e18636be115460100c06080c1,
     0x1c0038c34644a60218d8427107006cc1a951e38e86062c0893000b27,0x36101820289b308e64f468a194910e78c00060809324ad9313e84c9e,0x2395065268c9e4601b15289168e060949132edb801b205a41254a3a,0x2c9c224248d9310e45a1e6e0008c16644ab7a182a12654a006c7c182,0x32787002831aa4060808636849c46e0101f42203a63a7018b0224c49,
     0x2818daf06080801a3239994ad506522ca093000182424c9265470f91,0x60808e3a1949a3224c002c5439324399310244c8f6f25b301690795,0x3000b27424c92b64c4a4b327818002305a4129910636849880e01b0c,0x5244cbb6e00a2c34641820330d8426b47176c7d0991e39c860645c0f,0x1b0c8e64f26541948b0e791806c300a4948d931]
  let pick (j : ℕ) := ((packed[j/32]?.getD 0) >>> (7*(j%32))) % 128
  exact certified_patterns 6 7560 44 12 9 rows pick (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) n hn hc

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private lemma lcm_6_class_10 (n : ℕ) (hn : 44 ≤ n) (hc : (n-44)%12 = 10) :
    sumWithLcm 6 n := by
  let rows : Array (ℕ × ℕ × ℕ × ℕ × ℕ × (Fin 6 → ℕ)) :=
    #[(14,40,720,180,0x2000000002000002002000002002000002000000002,![1,1,3,4,4,1]),
     (18,48,360,60,0x2002000002002,![2,1,6,4,2,3]),
     (18,42,360,60,0x4004004004,![1,6,4,2,3,2]),
     (21,48,360,60,0x4004004004,![2,6,4,4,3,2]),
     (21,60,720,180,0x40000400044000440004000044000400004,![1,3,4,6,4,3]),
     (21,72,360,180,0x400004000000000040000000040400040000400004,![1,1,4,3,6,6]),
     (14,42,720,180,0x40000000040000040040000040040000040000000040,![1,1,4,3,1,4]),
     (42,96,360,20,0x20202,![6,3,15,12,3,3]),
     (18,42,360,60,0x40040000040040,![3,2,4,6,1,2]),
     (14,36,360,180,0x200000000200000000200000000000200,![3,1,2,4,1,3]),
     (21,48,720,60,0x40000000040,![3,4,4,6,2,2]),
     (42,102,360,20,0x4044,![6,3,12,12,6,3]),
     (36,90,1440,30,0x8,![6,8,1,12,1,8]),
     (42,126,720,60,0x404004004004,![1,6,12,8,3,12]),
     (14,40,360,180,0x2000000002000000000000000000000000002000,![1,1,4,4,1,3]),
     (14,38,360,180,0x4000000004000000004000000000000000004000,![1,1,4,4,3,1]),
     (21,57,360,60,0x200000200200200,![3,1,1,12,2,2]),
     (21,69,1440,120,0x200,![3,1,1,6,2,8]),
     (14,32,360,180,0x20000000000000000000000000020000000020000,![1,3,4,4,1,1]),
     (14,30,360,180,0x40000000000000000000000000040000000040000,![3,1,4,4,1,1]),
     (18,54,1800,60,0x4000004000,![1,3,4,2,3,5]),
     (21,45,360,180,0x20000000002000,![3,6,4,4,1,3]),
     (21,57,720,60,0x2000000002000,![2,2,6,4,4,3]),
     (18,48,360,60,0x20020020020000,![2,3,2,4,6,1]),
     (21,42,1440,360,0x10000,![8,1,3,2,6,1]),
     (14,26,360,180,0x4000000000000000000000000000004000000,![3,3,4,2,1,1]),
     (14,38,720,180,0x4004000000004000004004000004004000004,![1,3,4,1,1,4]),
     (21,57,360,60,0x20020020020000,![2,3,4,4,6,2]),
     (21,69,360,180,0x20000000020000020020000,![1,3,2,4,5,6]),
     (21,60,360,180,0x44000000004000000000000000000000000040000,![3,1,4,4,6,3]),
     (14,44,360,180,0x20000000000000000000000000000020000000,![1,1,2,4,3,3]),
     (42,84,720,60,0x2000000000200,![12,1,12,12,2,3]),
     (42,108,360,20,0x22202,![3,6,12,12,3,6]),
     (21,48,360,60,0x400400400400000,![2,2,12,1,1,3]),
     (14,28,720,180,0x2000000002000002002000002002000002000000002,![4,1,3,4,1,1]),
     (18,36,1800,60,0x20020020000,![5,3,2,4,3,1]),
     (21,36,1440,360,0x40000000000000000000000000000000000000004000000,![8,3,1,6,2,1]),
     (14,32,720,180,0x20000000020000020020000020000000020000000000,![4,1,1,4,3,1]),
     (14,30,720,180,0x40000000040000040000000040040000040000000040,![1,4,4,3,1,1]),
     (42,96,360,20,0x2000,![3,15,3,12,6,3]),
     (14,34,360,180,0x400000000000400000000400000000400000000000,![3,1,4,2,1,3]),
     (42,114,360,20,0x44040,![3,3,12,15,3,6]),
     (42,156,1080,180,0x200200000000000000200000000000200000,![1,1,1,12,18,9]),
     (36,90,1440,30,0x10400000,![8,1,12,1,8,6]),
     (21,63,1440,120,0x800000000000800,![2,6,1,1,3,8]),
     (42,90,720,180,0x400000000,![2,12,12,12,2,2]),
     (21,33,360,180,0x20000200002000200000200002000000000000000000,![6,6,3,4,1,1]),
     (21,45,720,180,0x20000000002000020000200002000000000000000000,![3,4,6,4,3,1]),
     (21,36,1440,120,0x400000000000000000000000000,![8,2,6,1,1,3]),
     (21,36,360,180,0x4004000044000000004000000000000000000000,![6,5,4,2,3,1]),
     (21,69,1440,360,0x20000000000000000000000000000000000000002000000000000000000000000000000000000000000,![1,2,6,1,3,8]),
     (42,84,360,180,0x20000000020000000020000000000000000000000000,![1,15,12,12,1,1]),
     (35,96,21600,216,0x40000000000000000000000000000000,![5,4,4,9,8,5]),
     (21,42,1440,120,0x100000000000000000000000000,![8,3,1,1,6,2]),
     (42,78,1080,180,0x400000000000000000000000000000000000,![1,18,12,9,1,1])]
  let packed : Array ℕ := #[0x71b6996085c35955024d24503ce34c2ca2481c61440c2040,0x1c84d28505020692e86e09c69a50e45e38851214201df79d,0x2e86d50469a5ad66808aa2e15e01c614405b6808a9103260,0xbee8a92ed4209c61485e36808820432601ec14c8503c8369,0x9a571b6808885c32601c20448503ce3691286e05c69a50c2,
     0x5a09c84d28703ce04510a6e01df7840c85d93692e142fb86,0x5e32ca2421c699d0f16808a9121420b8698205bbc08a92e8,0xf10408aaae14201df7885db6995020435afbac4d24503ce,0x1c699d29b6808887432601c24d2850aee3692e86c85c6165,0x1032601ec5e38503c23692e86efb869a5c885e38852e1060,
     0x3ce5e97686e00469a50d65408a92c84209c6502064680885,0x7840c20593692e140cd0698871b6808820432601f3144850,0x4201c69a571b5408a95e85a09c24d28703ced4510a6c85df,0xae92c35afb884d24503ce0452ca2601c69840c85e38a9521,0x850bc85e92e86c20469a50f16808aa1214201df78205b699,
     0x5c69a55020408aa2e1da01c61445db6808821032601f34d2,0x2c24209c6ae52b16808887432601ec0448503ee3692e86c8,0x6808852c32601c85e38503ce0691286e01c69a50c8bee8a9,0x4d28703ce5e374a6c205f79d0f16993692e1423b86982c9b,0x8a9ae14201c69885dbbee8a90685a09f3]
  let pick (j : ℕ) := ((packed[j/32]?.getD 0) >>> (6*(j%32))) % 64
  exact certified_patterns 6 7560 44 12 10 rows pick (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) n hn hc

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private lemma lcm_6_class_11 (n : ℕ) (hn : 44 ≤ n) (hc : (n-44)%12 = 11) :
    sumWithLcm 6 n := by
  let rows : Array (ℕ × ℕ × ℕ × ℕ × ℕ × (Fin 6 → ℕ)) :=
    #[(14,41,360,180,0x2000000000002000000002000000002000002002,![1,2,2,4,2,3]),
     (14,39,360,180,0x4004000004000000004004000000004000004004,![2,1,4,1,3,3]),
     (18,61,360,60,0x2000000000002,![1,1,3,4,3,6]),
     (21,49,360,180,0x400000404400004400400004400000000400400000004,![1,2,12,2,3,1]),
     (21,61,720,180,0x4000000000000000000000000000004,![1,3,4,6,3,4]),
     (14,31,360,60,0x40040000040040,![3,1,4,3,2,1]),
     (42,85,360,180,0x200000000220200200022020200202200000020200202,![6,6,15,12,2,1]),
     (42,97,360,180,0x20020000200000020020200020002020020200200002,![1,15,6,12,6,2]),
     (18,43,360,60,0x40040000040040,![3,3,4,3,2,3]),
     (35,93,1800,36,0x4000004,![5,3,12,4,1,10]),
     (42,91,360,180,0x400000004,![6,6,12,12,5,1]),
     (21,61,360,180,0x440000000040000040000400040040440000440040,![3,1,4,6,1,6]),
     (42,115,720,180,0x400000400000000400000400000400400000400004,![1,10,12,1,12,6]),
     (21,43,1440,120,0x100000000000100000100000100,![8,3,1,2,3,4]),
     (21,58,360,180,0x2200000002200000000200000002000000002200,![3,1,1,12,1,3]),
     (21,70,1440,120,0x200,![3,1,2,3,4,8]),
     (14,33,360,180,0x20000020000000000020000000020000000020000,![2,3,2,4,1,2]),
     (18,43,360,60,0x4004004000,![2,3,4,5,3,1]),
     (21,76,1440,360,0x800000000000000000000000000000000000000000000000000000000000000000000000800,![1,1,4,1,6,8]),
     (21,46,1440,360,0x2000000000000000002000000002000000002000000000000000000000000000000000002000,![8,1,1,4,4,3]),
     (18,37,360,60,0x20020020020000,![3,6,1,4,3,1]),
     (21,61,360,180,0x4004000000000000000004000000004000004000,![1,1,4,10,3,2]),
     (21,43,1440,360,0x10000,![8,1,3,3,3,3]),
     (14,27,360,180,0x4004000000004000000004000000004000000,![3,3,4,1,2,1]),
     (21,25,720,180,0x40040000040000000040000000000040000000040000,![12,1,4,1,2,1]),
     (21,58,360,180,0x20020000000020000020020000020020020020000,![1,3,1,12,3,1]),
     (21,49,360,180,0x40000000000000040040000000040000,![3,2,4,10,1,1]),
     (35,101,10800,108,0x400,![5,4,4,9,3,10]),
     (21,34,360,180,0x200000000200000200200000200000000200000,![6,5,4,4,1,1]),
     (21,46,360,180,0x2000220002200022002220022002200020020200000,![3,6,3,4,3,2]),
     (21,58,360,180,0x202000000202200002002200002202200002200200002,![1,2,3,12,1,2]),
     (21,49,360,180,0x400000000000000000400000004400000004400000,![1,3,12,1,1,3]),
     (21,31,1440,360,0x1000000000000000001000000000000000000000000000000000000000001000000,![8,3,5,3,1,1]),
     (14,29,360,180,0x2000000002000002002000002002000002000000000,![3,2,3,4,1,1]),
     (21,37,1440,120,0x4000000,![8,3,1,5,3,1]),
     (14,33,360,180,0x20000000020000000020000000020000000000,![3,2,1,4,3,1]),
     (21,64,1440,120,0x8000000000008000008000000,![3,1,5,3,1,8]),
     (21,34,1080,180,0x20000000020000000020000002000000000020000000,![9,3,1,4,3,1]),
     (14,35,360,180,0x400000000400000000400000000400000000000,![3,1,4,1,2,3]),
     (42,103,360,180,0x400444000000000000004000040000400004000,![6,6,12,1,15,2]),
     (21,31,1440,120,0x100000100000000,![8,6,1,2,3,1]),
     (18,49,360,60,0x2002000002002,![1,2,6,4,2,3]),
     (21,46,1440,360,0x200000000,![1,8,3,6,1,2]),
     (42,97,360,180,0x200000000020000002000020000200000000020020000,![3,6,15,12,5,1]),
     (21,25,1080,180,0x4000000000000000400000000004000000004,![9,5,4,1,1,1]),
     (21,70,360,60,0x2002000002000,![1,2,3,4,5,6]),
     (21,73,1080,180,0x4040000000000000004040000004000000000,![1,1,4,5,1,9]),
     (18,49,720,60,0x20020020000000,![3,3,1,4,3,4]),
     (21,73,1440,360,0x4000000000400000000000000,![1,3,1,2,8,6]),
     (35,81,1800,36,0x4,![10,6,4,3,2,10]),
     (42,43,1440,180,0x40000000000000000400000000040000000400000000,![24,1,12,3,1,1]),
     (42,109,720,180,0x200000000200000000020000200000000020200000000,![3,5,12,12,6,4]),
     (42,115,360,180,0x400000400000000440000000000000040000400000000,![3,1,12,15,10,1]),
     (42,103,360,180,0x400404004000000400400004000000400404000000000,![1,10,12,10,6,3]),
     (21,73,1800,180,0x40000040000000040000000000,![1,2,4,3,1,10]),
     (42,127,1440,180,0x4000000000,![1,1,12,16,6,6]),
     (14,37,360,180,0x200000200200000000200000000000000000000,![3,1,1,4,3,2]),
     (21,70,1440,360,0x20000000000020000000000000000020000000000000000000000,![1,3,2,5,2,8]),
     (21,64,1440,360,0x80000080000000000000000000000000000080000000000000000000000080000000000000000000000,![2,2,6,2,1,8]),
     (42,127,720,60,0x400400000000000,![1,5,12,10,2,12]),
     (14,41,360,180,0x2000000000000000000000000000000000000000000,![1,1,3,4,3,2]),
     (21,34,1440,360,0x2000000000000000000000000000000000,![8,1,6,4,1,1]),
     (21,43,1440,360,0x10000000000000000000000000000010000000000000000000000000000000000,![8,1,2,5,2,3]),
     (30,97,12600,252,0x2000000000000000000000000,![5,1,3,4,7,10]),
     (42,145,1440,180,0x200000200000000000000000,![1,1,8,12,8,12]),
     (35,80,5400,108,0x2000000000000000000000,![10,1,9,4,6,5]),
     (21,55,1440,360,0x100000000000000010000000000000000000100000000000000000000000000000000000000000,![3,3,3,3,8,1]),
     (21,73,1440,360,0x4000000000000000000000000000000000000004000000000000000000000000000000000000000000000,![1,1,4,4,3,8]),
     (42,97,7200,180,0x200000000000000000000000000,![5,8,10,12,2,5]),
     (35,74,7200,72,0x80000000000000,![5,8,12,3,2,5]),
     (21,61,1440,360,0x4000000000000000000000000000000000000000000000000000000000000,![1,3,5,2,8,2]),
     (21,43,4320,360,0x10000000000000000010000000000000000000000000000000000000000000000000000000000000,![9,1,1,1,8,1]),
     (21,70,1440,360,0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000,![1,2,5,2,3,8])]
  let packed : Array ℕ := #[0x3464c172c20a941c4c9110a4078e020068c16284880e182840608080,0x5620294067951152a13a632752a40a8cfa202510a0167cf1d3818d8b,0x1698c8252902a35a3808042305885e503860a094993a5d0ae2ab4f2c,0x3a010b44e28f330ec82883451897424549f3c755866040f9e02206a8,0xa41c993a5d0885e51c330e4428b063809c6ed9aa632757940a55691,
     0x3c743880a4018902094b61699c184a918235a200947631a825274e3a,0x5e5059a12443860a1018e0201d8c6a2071438182915264ebc42d13ad,0x60808043060033cfd5865c21794305df1152b4f1d7ac82901e78080,0x841828b7264c174220aad1c4c3820a4018e3a706a84e98c885e50295,0x80cf2c561979406780911aa1aa670612a40a8d688025108c167d4b3,
     0x2217941698c8252182955a3898042820085e503ba0a2d489625d0c3,0x5c55691025dd8c6a0cf4588c82887264e97420949f70cc3860a2cf9e,0x5274e060a2cd1930f10b45e507130e4428b06240801ad85a63221594,0x7cb8aad3c752880a5079e02094ae16684b1851c2c63e2009476d1a9f,0x3e78e881a513a632754a40a8c1a202010a0162072c3819b025264e97,
     0x5e502a35a44080423138312cc3860a2d794305d0914eb4f1d5618290,0x4e0949d84e828b342589742217941c4c902524018e02706a86a98c88,0x3a5d0ae2a0dc2c0e20294067809152b9aa670612c70a8d6883a010b4,0xa2cf8902217941698c9152921955a380977631a835e74e3a0a46419,0x1db46a0cf3356182885e50c3c42094ad3c743b2]
  let pick (j : ℕ) := ((packed[j/32]?.getD 0) >>> (7*(j%32))) % 128
  exact certified_patterns 6 7560 44 12 11 rows pick (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) n hn hc

/-- Every total at or above the minimum is represented for 6 summands. -/
theorem lcm_6_above (n : ℕ) (hn : 33 ≤ n) : sumWithLcm 6 n := by
  by_cases low : n < 44
  · let small : List (ℕ × (Fin 6 → ℕ)) :=
      [(1,![1,1,1,5,9,16]),
       (1,![1,1,2,5,9,16]),
       (1,![1,1,3,5,9,16]),
       (1,![1,1,4,5,9,16]),
       (1,![1,1,5,5,9,16]),
       (1,![1,1,1,9,10,16]),
       (1,![1,1,2,9,10,16]),
       (1,![1,1,3,9,10,16]),
       (1,![1,1,4,9,10,16]),
       (1,![1,1,1,5,16,18]),
       (1,![1,1,1,9,15,16])]
    exact finite_lcm_table (N := 33) small (by decide +kernel) hn (by change n < 33+11; omega)
  have bound := Nat.mod_lt (n-44) (by decide : 0 < 12)
  generalize hj : (n-44)%12 = j at bound
  interval_cases j
  · exact lcm_6_class_0 n (by omega) hj
  · exact lcm_6_class_1 n (by omega) hj
  · exact lcm_6_class_2 n (by omega) hj
  · exact lcm_6_class_3 n (by omega) hj
  · exact lcm_6_class_4 n (by omega) hj
  · exact lcm_6_class_5 n (by omega) hj
  · exact lcm_6_class_6 n (by omega) hj
  · exact lcm_6_class_7 n (by omega) hj
  · exact lcm_6_class_8 n (by omega) hj
  · exact lcm_6_class_9 n (by omega) hj
  · exact lcm_6_class_10 n (by omega) hj
  · exact lcm_6_class_11 n (by omega) hj


set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private lemma lcm_7_class_0 (n : ℕ) (hn : 52 ≤ n) (hc : (n-52)%24 = 0) :
    sumWithLcm 7 n := by
  let rows : Array (ℕ × ℕ × ℕ × ℕ × ℕ × (Fin 7 → ℕ)) :=
    #[(12,40,360,180,0x2000000002000000000000000000002000000002,![1,1,1,4,1,3,1]),
     (18,58,360,60,0x2000002002,![1,3,3,4,1,3,3]),
     (21,79,360,180,0x2000002000000022000002002000022000002002,![1,1,3,4,3,6,3]),
     (28,96,360,60,0x2000002002,![1,2,3,12,1,6,3]),
     (36,112,360,60,0x2002,![1,1,6,20,3,3,2]),
     (42,130,720,180,0x2002000000000002002000000000002002,![1,1,12,12,12,3,1]),
     (42,154,720,180,0x2000000000000002,![1,1,6,20,1,1,12]),
     (63,157,1080,60,0x2000002002,![1,18,3,36,1,3,1]),
     (28,48,1440,120,0x80000080,![8,8,6,1,1,3,1]),
     (28,72,1440,360,0x80000000000000000000000000000000000080,![1,8,6,3,8,1,1]),
     (21,43,1440,180,0x2000000002000000000002000000002000002002,![8,2,2,4,1,3,1]),
     (21,67,360,60,0x2000002002,![1,2,6,4,2,3,3]),
     (18,58,360,60,0x20020000020000,![1,3,1,4,6,1,2]),
     (24,76,360,180,0x2000002000000002000002000000002000002000,![1,1,3,12,3,3,1]),
     (21,55,360,60,0x20020000020000,![2,6,1,4,6,1,1]),
     (21,79,720,180,0x20000000000000000000000000020000000020000,![1,3,1,4,2,6,4]),
     (36,112,1440,120,0x800000000000000000800,![1,3,12,5,6,8,1]),
     (28,56,720,180,0x20000000000000020000000000020000000020000,![2,12,6,4,1,2,1]),
     (14,38,360,180,0x2000000002000002002000002000000002,![2,1,3,4,2,1,1]),
     (42,142,1440,180,0x800000000000000000000000000800800,![1,8,2,8,12,8,3]),
     (42,82,720,180,0x20002000022000000022000002000000002000002002,![12,6,12,4,1,6,1]),
     (42,106,720,180,0x20000000000002000020000000002020002000002002,![2,12,12,4,4,6,2]),
     (42,154,720,60,0x2000002000,![1,2,6,12,5,12,4]),
     (36,136,1080,60,0x20000000020000,![1,3,2,12,3,9,6]),
     (42,58,1440,120,0x20000000000000000000000020000,![8,24,4,1,3,1,1]),
     (42,154,360,60,0x20000000020000,![1,3,1,4,30,1,2]),
     (21,85,1440,360,0x80000000000000000000000000000080000080000000000000000080000000000080000000000,![1,1,3,2,2,8,4]),
     (24,52,1080,180,0x200000000000000000000000000020000000000,![9,1,2,4,6,1,1]),
     (42,118,1440,90,0x20000800000,![2,8,8,12,3,8,1]),
     (28,72,720,180,0x2000000002000000002000002000000002,![1,4,12,4,4,2,1]),
     (21,67,360,180,0x20020000020000020020000020000020020000020000,![1,3,3,4,6,2,2]),
     (28,56,1440,360,0x800000000000000000000000000000000000020000000000,![6,8,5,1,6,1,1]),
     (28,80,360,180,0x20020000000000000020000000000020020000000000,![1,3,6,12,3,1,2]),
     (28,104,360,180,0x20000020000000020000000020000000000,![1,1,2,12,3,3,6]),
     (28,128,1800,180,0x20000020000000020000000020000000000,![1,2,1,4,3,2,15]),
     (63,229,2880,120,0x20000020000,![1,6,1,4,48,1,2]),
     (21,43,720,180,0x20000000022000000022000000002000000000000000,![4,6,3,4,2,1,1]),
     (36,88,1080,60,0x2000000002,![1,9,15,4,1,3,3]),
     (36,136,1800,60,0x2000000000,![1,1,3,12,3,15,1]),
     (63,130,2880,120,0x400000000000000000000000400000,![3,6,48,1,1,3,1]),
     (24,100,1080,180,0x20000020000000020002000000000000000,![1,1,3,4,3,3,9]),
     (36,112,360,60,0x20020000000000,![1,3,2,20,6,3,1]),
     (42,178,720,60,0x2000002000,![1,2,6,4,5,12,12]),
     (36,64,1440,120,0x800000800000020000,![1,24,3,2,3,2,1]),
     (42,130,720,60,0x20020000000000,![1,3,4,20,12,1,1]),
     (84,208,1080,180,0x220000200000000200000200000000200000200200000,![18,1,18,36,1,1,9]),
     (42,94,1440,120,0x800000000000,![1,24,1,1,12,1,2]),
     (24,52,360,180,0x22000022000000022000000000000002000020000,![6,3,6,4,1,3,1]),
     (21,43,1080,180,0x200000000200000000200000000000000000000,![9,1,1,4,3,2,1]),
     (56,252,1800,180,0x20000000000000000000000000020000000000,![1,5,1,12,6,1,30]),
     (21,55,360,180,0x2000002002000000000002000000000000002000,![2,6,3,4,1,3,2]),
     (28,48,720,180,0x2000000002000000000000000000000000,![12,1,6,4,3,1,1]),
     (42,190,1440,360,0x80000000000000000000000000000000000080000000000000000,![1,1,3,1,6,24,6]),
     (42,46,1440,360,0x800000000000000000000000000000000000800000000000000000800000000000000000,![12,24,2,1,1,1,1]),
     (42,70,1440,120,0x800000800000000000,![2,24,10,1,3,1,1]),
     (28,104,1440,120,0x800000800000000000000000000,![1,3,2,1,12,8,1]),
     (56,156,2160,180,0x20000000000000,![1,3,12,36,1,1,2]),
     (21,49,1440,360,0x80000000800000000000000000000000000000800000800000000000000000000000000000800000000000,![1,8,3,4,3,1,1]),
     (21,91,1080,180,0x20020000000000000020000200002,![1,1,1,4,3,2,9]),
     (42,166,1440,360,0x80000000000000000080000000000080000000000000000080000000000000000000000,![1,1,8,5,2,24,1]),
     (63,232,2880,120,0x100000100000100000000000000000,![1,3,1,8,48,1,1]),
     (28,32,2880,360,0x20000000000000000000000000000000000000000,![16,3,4,2,1,1,1]),
     (42,166,1440,360,0x800000000000000000000000800000000000000000000000000000800000000000000000000000000,![1,6,2,8,5,8,12]),
     (42,82,1440,120,0x20000000000000000000000000000,![1,24,4,5,6,1,1]),
     (42,106,720,180,0x20000000000000000000000000000,![2,12,6,12,6,2,2]),
     (42,106,2160,180,0x200000000000000000000000000000,![9,1,12,12,1,1,6]),
     (42,154,720,180,0x20000000002000000000000000000000000000000,![1,6,2,12,3,12,6]),
     (28,72,1440,360,0x80000000000000000000000000000000000080000000000000000000000000000000000000000000000,![8,1,6,3,1,8,1]),
     (28,80,1440,360,0x800000000000000000800000000000000000000000000000000000000000000000,![1,8,1,8,6,2,2]),
     (56,116,1800,180,0x2000000002000000000000000,![6,5,30,12,1,1,1]),
     (84,292,2880,120,0x100000000000000000,![1,12,1,15,48,1,6]),
     (42,142,1440,120,0x80000000000000000080000000,![1,8,3,8,8,12,2]),
     (63,145,1440,120,0x20000000000000000000000000,![8,24,1,4,24,1,1]),
     (28,120,720,180,0x2000000000000000,![1,1,3,4,6,1,12]),
     (28,72,1440,360,0x80000000000000000000000000000000000000000000000000000000000000,![1,8,8,1,6,3,1]),
     (56,68,1800,180,0x2000000000000000000000000000000000,![30,5,6,12,1,1,1]),
     (42,118,1440,360,0x80000000000080000000000000000080000000000000000000000000000000000000,![1,8,3,24,1,2,3]),
     (42,178,2160,180,0x2000000000000000,![1,1,6,4,9,9,12]),
     (56,132,1440,180,0x800,![1,24,5,16,1,8,1]),
     (42,34,1800,180,0x20020000000000000020000000000000000000000000,![30,3,2,4,1,1,1]),
     (24,76,360,60,0x20000,![1,3,1,12,3,1,3]),
     (63,115,1440,120,0x80000000000000000000000000,![6,24,24,1,1,6,1]),
     (63,154,2880,120,0x400000000000000000000000000000,![1,1,48,3,3,6,1])]
  let packed : Array ℕ := #[0x1860b812c14a942610911200018f1c3460b14044880e182840608080,0x50453804c31292022d223448501f3c0419d3848d8c343410e246458a,0x2a112a10200f24060862e2ea4d2d500090c583409d56a8b1e2a50129,0x6e49b3568b460e2e045a406759840c14a8056c893118c17811c357ac,0x163419d66a4d9e480130c24e409a063c712502d78144357960a30a38,
     0x4050117af01844a480802a504881858f2928099007230d3b028493a,0x3e2cd8c86357c20a541821848b8182b478e40116407e01787747863e,0x63409256d5e4604389295090a006e30b05025099c24462b00604744,0x250964918757812c79794041129102024476e4860b2ea51215000f0c,0x505010124357bc963074432b0a9444846393c0418250b9b0460ee500,
     0x1c48c8014311210259795283579274a4dad1e0100c162809d661c305,0x3c10a0264017a7683462124045a406759844a7808026709391868182,0x2390195855f986e05d1e48f810c403579a071e61218b0b8186ad516,0x2c146142ea4911500018c1c3408b488c4889a182a906759004c312ad,0x2e06612502c50444850003c9019d1849781343578e241058a020272a,
     0xe00f0c06080ae6cd5e3b5140901583419d9e30b1e2050132404461a,0x4ab4080404458a18759a98414a800430931030578f1c357ac80a4da1,0x661dd1e18f8b8124ae2bc0608712320179444346160a04a386e49b04,0x7ac01a9504a1004c312880258f2428099517204d48448490c163419d,0x86357860a10182020292778b460e2ea5615500278c72780ad04c9011,
     0x7230d46043891916286186e04b0550509842446280063c744182d781,0x2757aa2c7979404a4d914e0130c4a4808b488d1215140f010635792,0x2434630960474432b0a844a840803c9018218b8ba934b65002431649,0x1405121545828c28357926cd5a2d1838b81169019d661030520017b2,0x5001c8c34340a124e858a06759a950792004c30939026818f1c48c8b,
     0x5901f806e1dd1e18f810140357bc06112920200a94873c6163ca4a02,0x267091151401811c3578b1430488210829506086122e060ad5039004,0x182cba944843803c3019d02497b5783410e24a45a4280130c2c14094,0x60992e6c1183b2000942583461d9e04b1e48501044a44080911e612,0x403058a02759870c14a9404049314ef0d8c1c357ac2a5112118e4f01,
     0x20098824e461a0608712500050c44340960a54a386e49d2950b4780,0x984862c2e044885058f042809900569da3b1884901163419d661129e,0xaa419d640130c4ab408e4065615506178174797be043101120681c7,0x1e3890416280806ea8b051850ba924462800630744022d7a38635786,0x2c7979404c90111868b816e49d0b14111212000f2406346127204d46,
     0x563c74432b202950843803c3018202b9b3578ee50824056490674d8c,0x185978128357926c112ad0201011162861d66a6105500010c24340c1,0x34357a1243058a0675987747863e2e0493150f01821c48c804851121,0x6e31c9e02b413240357b006a4d92840130c4b3c0963c90a025141781,0xa49de2d1838ba95854a00]
  let pick (j : ℕ) := ((packed[j/32]?.getD 0) >>> (7*(j%32))) % 128
  exact certified_patterns 7 30240 52 24 0 rows pick (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) n hn hc

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private lemma lcm_7_class_1 (n : ℕ) (hn : 52 ≤ n) (hc : (n-52)%24 = 1) :
    sumWithLcm 7 n := by
  let rows : Array (ℕ × ℕ × ℕ × ℕ × ℕ × (Fin 7 → ℕ)) :=
    #[(14,39,360,180,0x2000000002000002002000002000000002,![1,2,3,4,2,1,1]),
     (18,59,360,60,0x2000002002,![1,2,3,4,3,3,2]),
     (21,80,360,180,0x22000000000000020000002000020022000022002,![1,3,1,4,3,3,6]),
     (36,89,1080,60,0x2000002002,![9,1,6,12,1,6,1]),
     (36,113,360,60,0x2002,![1,1,6,20,1,6,1]),
     (36,137,720,60,0x2000002002,![1,1,3,12,4,12,3]),
     (42,155,720,180,0x20020000020002020000000020000020000000020002,![1,3,1,12,12,12,1]),
     (42,179,720,60,0x2000002002,![1,1,3,12,1,12,12]),
     (42,161,2880,360,0x4000000000000000000000000000000000004000000000000000000000004,![1,6,1,16,1,1,16]),
     (63,206,2160,60,0x2000002002,![1,1,12,36,1,3,9]),
     (21,44,1080,180,0x2200000002200000000000000000000000002000,![9,1,1,4,2,3,1]),
     (21,68,360,180,0x2000000002000002002,![1,1,1,12,2,3,1]),
     (18,59,360,60,0x20020000020000,![1,3,2,4,3,2,3]),
     (24,77,360,180,0x2000000000000000000002000000002000002000,![1,2,2,12,2,3,2]),
     (21,56,360,180,0x22000002002000000000002000020000000022000,![2,3,6,4,2,3,1]),
     (24,53,360,180,0x20000020000000002000020000000022000020000,![3,6,6,4,3,1,1]),
     (28,121,720,180,0x2000000000000000000000000000000000002000,![1,1,2,4,2,12,6]),
     (28,33,2880,360,0x20000000000000000000000000000000000020000,![16,3,3,3,1,1,1]),
     (28,57,720,60,0x20000020000,![2,12,5,4,3,1,1]),
     (24,77,1440,180,0x800000000000000000000000000000800000800000,![1,8,1,1,3,8,2]),
     (42,107,720,180,0x20020000000000020020000000000020020000002000,![3,12,4,12,6,3,2]),
     (42,131,720,60,0x2000002002,![1,4,12,12,4,3,6]),
     (42,155,360,60,0x2000,![1,1,6,12,10,6,6]),
     (36,137,720,60,0x20020000020000,![1,3,1,12,3,12,4]),
     (36,161,720,60,0x20020000020000,![1,3,1,4,3,12,12]),
     (21,44,360,180,0x20000000002000000022000022002000002000020002,![6,3,3,4,3,1,1]),
     (21,56,720,180,0x20020000020000000020000000000,![4,1,4,4,6,1,1]),
     (24,101,720,180,0x2000000000000000000002000000002000002000,![1,1,1,4,2,12,3]),
     (28,49,720,180,0x2000000002000000002000002000000000,![12,1,6,4,2,2,1]),
     (28,73,360,60,0x2000000002,![1,2,15,4,2,3,1]),
     (28,97,360,180,0x2000002000000000000002000000002000002000,![1,1,3,12,3,6,2]),
     (21,68,360,180,0x20020000002000020022000000002020020000020000,![1,3,3,4,6,1,3]),
     (28,81,360,60,0x20020000000000,![1,6,2,12,3,1,3]),
     (28,105,720,180,0x20000020000000020000000020000000000,![1,1,1,12,3,6,4]),
     (63,206,2160,60,0x20020000020000,![1,6,1,36,6,12,1]),
     (63,230,2880,120,0x20000020000,![1,3,3,6,48,1,1]),
     (56,205,1440,180,0x800000,![1,8,1,15,6,24,1]),
     (63,194,1080,60,0x200000200200000,![9,1,1,36,6,1,9]),
     (28,57,720,180,0x20000000000000,![2,12,6,4,1,1,2]),
     (21,92,1800,180,0x20000020020000020000000020000000000,![1,1,1,4,3,1,10]),
     (36,65,1440,120,0x800000800000000000,![1,24,2,3,3,2,1]),
     (24,77,360,180,0x2000020002000020000000000000000000,![1,1,3,12,3,2,2]),
     (42,143,1440,120,0x80000000000,![8,4,3,1,1,24,1]),
     (42,167,1440,120,0x80000080000080000000000,![1,1,6,8,1,24,1]),
     (42,191,1440,120,0x80000080000000000,![1,1,3,4,1,24,8]),
     (36,113,720,60,0x20020000000000,![1,6,1,12,12,3,1]),
     (28,73,1800,180,0x2000000002000000000000000000,![1,10,6,4,1,1,5]),
     (42,131,720,180,0x20020000000000000020000000000020000000000000,![1,3,12,12,6,4,4]),
     (63,146,3600,60,0x2000000000,![12,10,12,12,10,6,1]),
     (42,155,2160,180,0x200000000000000,![1,1,9,12,4,6,9]),
     (35,90,1800,36,0x2000002,![10,5,3,4,3,5,5]),
     (42,107,360,60,0x2000000002,![6,1,15,12,1,6,1]),
     (42,47,1440,360,0x800000000000000000000000000000000000000000000000000000800000000000000000,![12,24,1,2,1,1,1]),
     (42,71,1440,360,0x800000000000000000000000000000000000000000000000000000800000000000000000,![1,24,10,4,1,1,1]),
     (28,105,1440,120,0x800000000000000000000000000,![1,3,1,2,12,8,1]),
     (72,197,2160,60,0x20020000000000,![1,12,9,36,12,1,1]),
     (28,129,720,180,0x20000020000000000000000000000000000,![1,1,1,4,3,6,12]),
     (24,77,360,180,0x20000000000000000000000000000000000,![1,3,1,12,2,2,3]),
     (63,170,1080,60,0x20020000020000,![1,3,18,36,3,1,1]),
     (21,50,1440,360,0x800000000000000000000000000000800000800000000000000000000000000000800000000000,![1,8,5,1,3,1,2]),
     (42,167,1440,120,0x800000800000000000000000000,![1,3,2,8,12,8,8]),
     (36,89,720,60,0x20000020000,![1,6,12,12,3,1,1]),
     (42,83,720,180,0x20002000022000000022000000000020000000000000,![12,6,6,12,2,3,1]),
     (28,73,1440,360,0x80000080000000000000000000000000000000,![1,8,3,8,6,1,1]),
     (63,158,2160,60,0x2000002000,![9,12,12,12,5,12,1]),
     (63,230,1440,60,0x2000,![1,6,12,12,8,12,12]),
     (36,65,2160,60,0x20000,![6,12,9,4,3,1,1]),
     (21,92,1080,180,0x2000200000000000002,![1,1,1,4,2,3,9]),
     (28,81,1440,360,0x800000000000000000800000000000000000000000000000000000000000000000,![1,8,6,1,3,8,1]),
     (56,117,1080,180,0x2000000000000000000000000,![9,1,30,12,1,2,1]),
     (42,119,1440,120,0x800000000000000000800,![1,12,8,5,6,8,2]),
     (42,143,1440,120,0x800,![1,3,5,12,12,8,1]),
     (42,101,2880,120,0x10000,![16,1,3,8,1,12,1]),
     (36,161,1440,120,0x2000000080000080000000000,![1,1,3,2,1,24,4]),
     (42,119,1440,360,0x80000000000000000080000000000000000000000000000000000000,![1,8,3,24,1,1,4]),
     (42,143,1440,360,0x80000000000000000000000000000000000000,![1,8,3,5,12,12,1]),
     (42,83,1080,180,0x200000000000000000000000000000000000000,![18,1,3,12,1,6,1]),
     (63,224,1440,120,0x800000000000000000000000000,![1,12,1,12,12,24,1]),
     (36,101,2880,120,0x4000000000000000000000,![1,3,16,6,3,6,1]),
     (63,233,2880,120,0x100000000000000000000000000000,![1,3,6,1,48,1,3]),
     (42,119,1440,360,0x800000000000000000000000000000000000000000000000,![1,8,2,24,3,1,3]),
     (28,73,1440,360,0x80000080000000000000000000000000000000000000000000000000000080000000000000000000000,![3,8,6,1,1,8,1]),
     (21,32,1440,360,0x2000000000000000000000000000000000002000000000000000000,![6,8,3,1,1,1,1]),
     (42,203,2160,180,0x2000000000000000000,![1,1,1,4,5,12,18]),
     (21,80,1440,360,0x2000000000000000000000000000000000000000000000000000000000000000000000000000000,![1,1,3,1,6,8,1]),
     (42,203,1440,360,0x2000000000000000000000000000000000000000000000000000002000000000000000000000000000000,![1,2,1,1,1,24,12]),
     (84,209,2160,180,0x200000000000000000000000000000000000000000000,![1,6,36,36,3,1,1]),
     (63,155,2880,120,0x400000000000000000000000000000,![1,1,48,2,4,6,1]),
     (56,229,1440,180,0x800000000000000000000000000000000000000000,![1,8,1,1,15,24,6])]
  let packed : Array ℕ := #[0x1860b812c54a130a1001222407821c3460b14044880e182840608080,0x40992a40a30180027cca344850123e04f1d380078c363411a0018599,0x28101a10248f993cb86182eb562b54a400c365009d501d395326010e,0x6c01ab458ac6184004f9946a428406559b25038031182980134a47af,0x3664f182eb5e9f32f028c00ec0ba64087000ce478170a50162a31bae,
     0x4050122240f0406000af28f9f881860f997c087137631bab0284012,0x862c78c36347862acd91d18021817b0810e401019482247c0367c63c,0x3c7408050964b2046002d3e65f480a30b1502fa3c6004a2933c04d44,0x197941874e014ea47be0a3902602ea64b940061814b44a140a4f8c,0x66e410100a52cf9c31bc40cbca3e44846123e04f021ca428414ad54d,
     0x340030b3231c21025879436368002eb5eab043900c162809d381c315,0xa641821d487a536ac6210004f993c88284067c0bca31803b1860b82,0x2690065e51f136c0539f32f078c40487903c765001860a017b08393,0x2c546182eb401222a478c363409f328d1080e60bad7a747000a30530,0x2e05e8086a4c8406850123e64f1d1801d8174a410e001018a0322987,
     0x8048f8c3c080d26ad162b54e40015ea5f1d3831b9f32f810e4098618,0x58ac09a40485991874bad0c55993a23004302e87821c3431828b5ea1,0x390139f1860b8101092930a08d000c7c7be70846162a05f2e6c00284,0x2260f1d7a0032f2831fd5029cab37d507137605d2b708400c3628789,0x12a47860a101820202ba59f5861840b57947ca478c367c0bc0439012,
     0x7631bb2046800616646182e04b1528a4284004a2903c08744182c501,0x2747873634c9804390264b2428c060009f328d1214048f813ca4e00,0x3460a6004d440cbca0406840923e64f2e1860bad58ad5130031b94,0x1405c21405878c36347806ad162b18610013e6519d0a1019566c878e,0x1ca478c36ac0a100485993c60bad7a7ccbc0a3003b02e99021c00313,
     0x652089510139f18f010140a47903c1018002bca3ea2206183e65f02,0x8f1801222e478134a618b3231bd50e18ab364746008605ec20439004,0x186052d12850123e30f1d02007a5363411800b4f997d2028c2c540be,0x3c087130a1052b55340065e5061d380539566f828e40980ba992e500,0x403058a0274e070c5599304040574b3c78c36347af28f91211848f81,
     0x2f1fc600ec6182e08d000ca478c708409650524aea000bad7aac10e,0x94006182805ec20ea4299060875250964ab18840013ea47a20a1019f,0x2eb5e9d1c0028c14c009a40197947ce47814e7ccbc9c310122240f1d,0x43800406280c8a61cb151860bad004a2933c31bc4027c7a33634398,0x367c7be04390261860b817a0218b32101a14048f993c746007605d32,
     0x50087440c60a2d7a860123e30f020349ab458ad51300057947c7478c,0x1858a817ca47800a1162b0269012166461d2eb431566a478c010c0ba,0x74a5c210031b8a3c24e404e7c6182e040424aa4282340031f32f9c21,0x6c31b9f02f010e404ac183c75e800cbca0c07540a72acdf541ce4781,0xae967d6186102d5e51f13]
  let pick (j : ℕ) := ((packed[j/32]?.getD 0) >>> (7*(j%32))) % 128
  exact certified_patterns 7 30240 52 24 1 rows pick (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) n hn hc

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private lemma lcm_7_class_2 (n : ℕ) (hn : 52 ≤ n) (hc : (n-52)%24 = 2) :
    sumWithLcm 7 n := by
  let rows : Array (ℕ × ℕ × ℕ × ℕ × ℕ × (Fin 7 → ℕ)) :=
    #[(14,40,360,180,0x2000000002000000000002000000002000002002,![3,1,1,4,1,3,1]),
     (18,60,360,60,0x2000002002,![1,2,3,4,1,6,1]),
     (21,81,360,180,0x2000000000002000000022000002002,![1,1,1,4,6,6,2]),
     (36,90,1440,60,0x2000002002,![1,1,24,4,2,3,1]),
     (36,114,360,60,0x2002,![1,1,6,20,2,3,3]),
     (42,132,360,60,0x20020000002002,![3,6,6,12,3,6,6]),
     (21,51,1440,120,0x80000000000000000000000080,![1,8,3,4,1,3,1]),
     (56,190,1440,180,0x2000000000000000000000000000002,![1,1,6,20,24,3,1]),
     (35,95,1800,36,0x20000020,![5,10,3,4,3,5,5]),
     (21,45,720,180,0x2000000002000000000002000000002000002000,![6,4,2,4,1,3,1]),
     (21,69,360,60,0x2000002002,![1,1,6,4,2,6,1]),
     (18,60,1800,60,0x20020000020000,![1,3,1,4,3,5,1]),
     (24,78,360,60,0x2000002000,![1,1,3,12,2,3,2]),
     (21,57,360,60,0x20020000020000,![1,6,2,4,6,1,1]),
     (21,81,720,180,0x20000000000000020000000000020000000020000,![1,3,1,4,2,4,6]),
     (28,98,360,180,0x2000000000000000000002000000002000002000,![1,1,2,12,6,3,3]),
     (28,122,720,60,0x2000002000,![1,1,3,4,4,3,12]),
     (28,34,2880,360,0x20000000020000000000000000000000000000000000020000,![16,3,2,4,1,1,1]),
     (28,58,360,180,0x20000000000020020000000000020020000020000,![6,6,6,4,3,2,1]),
     (36,138,720,60,0x2000002000,![1,1,3,4,20,3,4]),
     (42,168,1440,120,0x800080800080000080000000800,![1,3,6,1,6,24,1]),
     (42,108,720,60,0x20022000002002,![1,12,12,4,6,6,1]),
     (36,90,720,60,0x20020000020000,![1,12,4,12,3,2,2]),
     (56,134,1440,90,0x800,![12,8,10,12,3,8,3]),
     (14,32,360,180,0x20000020000000020000000000020000000000000,![3,3,1,4,1,1,1]),
     (42,156,720,180,0x22000000000000000000000000020000000020000,![1,6,1,12,4,12,6]),
     (14,40,360,180,0x2000000002000000002000000000000000,![1,2,3,4,1,2,1]),
     (35,115,1800,36,0x2000000,![5,5,3,4,3,10,5]),
     (24,54,360,180,0x2000000002000000000000020000000000,![6,2,6,4,3,2,1]),
     (28,50,720,60,0x2000002000,![12,1,6,4,1,3,1]),
     (21,69,720,60,0x20020000020000,![1,3,2,4,6,4,1]),
     (28,82,360,180,0x20000000000,![1,6,6,4,6,2,3]),
     (28,106,720,180,0x20000020000000020000000020000000000,![1,1,3,4,12,3,4]),
     (28,74,1440,360,0x80000000000000000000000000080000000000000000080000000000000000000000000080000000000,![4,8,3,2,2,8,1]),
     (42,126,2880,360,0x100000000000000000000000000000000000000000000000000010000000,![1,3,12,8,16,1,1]),
     (21,45,360,180,0x20000000020000000022000000002000000000020000,![2,6,6,4,1,1,1]),
     (56,206,1440,90,0x20000800000,![3,8,1,12,12,8,12]),
     (63,132,2880,120,0x400000000000000000000000400000,![1,8,48,1,1,3,1]),
     (21,57,720,60,0x2000002002,![1,4,6,4,2,3,1]),
     (42,84,720,180,0x2000020002000020000000000000002000000002,![12,3,10,12,1,3,1]),
     (42,156,360,180,0x20000000020000020002000022000000002000000000,![1,1,3,4,30,1,2]),
     (36,66,1440,120,0x20800000800000020000,![1,24,1,4,3,2,1]),
     (28,74,360,180,0x2000000000000000002000000000000000,![2,3,6,12,3,1,1]),
     (24,78,720,60,0x20000000020000,![1,3,2,4,12,1,1]),
     (36,114,360,60,0x20020000000000,![1,3,2,20,6,1,3]),
     (42,72,1440,120,0x800000800000000000,![4,24,5,1,6,1,1]),
     (84,222,2880,120,0x400000400000,![1,6,48,1,24,3,1]),
     (21,81,1440,360,0x2000000000000000002000000000000000000000000000000000002000000000000000000000000,![1,1,3,2,4,8,2]),
     (24,54,360,180,0x22000000000000020000000000000002000020000,![6,3,5,4,2,3,1]),
     (63,219,1440,120,0x2000000000,![1,1,24,4,8,24,1]),
     (42,84,720,180,0x20000000000002000000000000000,![12,1,12,12,3,1,1]),
     (63,231,2880,120,0x20000000000,![1,3,6,1,48,3,1]),
     (28,82,360,180,0x20020000000000000020000000000020000000000000,![1,3,6,12,1,3,2]),
     (24,102,1440,180,0x2000000000000000000020000000000,![1,1,1,4,6,3,8]),
     (42,48,1440,360,0x800000000000000000000000000000000000800000000000000000800000000000000000,![12,24,1,1,2,1,1]),
     (63,141,1440,120,0x800000000000,![1,24,20,1,12,4,1]),
     (42,60,1440,360,0x2000000000000000000,![6,24,6,3,1,1,1]),
     (42,84,1440,120,0x2000000000000000000,![1,24,6,1,6,3,1]),
     (21,63,1440,360,0x80000000000000000000000000000080000080000000000000000000000000000080000000000,![3,4,3,1,1,8,1]),
     (21,51,1440,360,0x800000000000000000000000000000800000800000000000000000000000000000800000000000,![1,8,1,6,3,1,1]),
     (21,93,2160,180,0x200000000200002,![1,1,1,4,1,4,9]),
     (42,192,1440,360,0x80000000000000000080000000000000000000000000000080000000000000000000000,![1,1,1,3,6,24,6]),
     (42,84,720,180,0x20000000000000000002000000000020000000000000,![6,12,12,4,5,2,1]),
     (42,36,1800,180,0x20020000000000000020000000000020000000000000,![30,3,1,4,2,1,1]),
     (28,82,1440,360,0x800000000000000000800000000000000000000000000000000000000000000000,![1,8,1,8,3,6,1]),
     (42,120,1440,120,0x800000000000000000800,![1,12,4,10,6,8,1]),
     (42,144,1440,120,0x800,![1,3,10,5,12,8,3]),
     (84,378,4320,360,0x80000000000000000,![1,1,1,9,30,24,18]),
     (42,120,1440,120,0x80000000,![1,8,12,8,4,6,3]),
     (63,171,1440,60,0x20000000000,![1,12,20,4,24,1,1]),
     (56,70,2160,180,0x2000000000000000000000000000000000,![36,1,3,4,10,1,1]),
     (28,98,1080,180,0x2000000000000000000000000000000000,![1,1,3,12,1,9,1]),
     (21,33,2160,180,0x200000000200000000002000000000000000000,![9,4,1,4,1,1,1]),
     (42,120,1440,360,0x800000000000000000000000000000800000000000000000000000000000000000000000000000,![1,8,1,24,3,4,1]),
     (42,144,1440,360,0x800000000000000000000000000000800000000000000000000000000000000000000000000000,![1,8,1,10,12,4,6]),
     (42,132,8640,360,0x200000000000000000000000000000000000000000000000000000000000000000000000000000000,![4,1,1,18,16,1,1]),
     (84,282,2880,120,0x20000000000,![1,3,24,1,48,6,1]),
     (84,210,4320,180,0x200000000000000000000000000000000000000000000,![1,3,40,36,2,1,1]),
     (63,234,2880,120,0x100000000000000000000000000000,![1,3,5,1,48,4,1]),
     (63,156,2880,120,0x400000000000000000000000000000,![1,1,48,1,5,6,1]),
     (56,150,1080,180,0x200000000000000000000000000000000000,![1,9,5,36,3,1,1])]
  let packed : Array ℕ := #[0x1660b812c14a942610012224078e1a3058a120440700182840608080,0x2c492a4266019a02291a24280f923c047883a00e0b363010d3464509,0x2a10c200218f231ebd32e5ab0b1430acd0b0a300aa520141e2a9c126,0x6e016b66a5058d680451066ace840c14ab2049803116918011a30e05,0x143182a3ab0b1e465098b00ec09b743869a50284813030e120a2dcb8,
     0x405a1222407983a680852a9d0bf16acf237c0932e762de940280d3c,0x6a28e0b10300060a553af4c01e012ca470d261029564618000c30594,0x1e3008052d8dc31c34d2c148d398262c18502ae14100488901e046c0,0x346429516a980132311a75e981920315d18886858a12b0b203e48f10,0x2aac1010030e248c2c6c05014abe30805863c047a94cac9840650c07,
     0x1a68c8a122cc200248295723180078b0b141c3499214400883a00305,0x3c101824cad8257a30c2034045238ea8e840678094110403b16add02,0x235a190a55f187e0431e4650e2668318101e60e9a1614a812ca4028,0x501459484b0012224078b1a3008a52cc40700182ac2c09300262c1a2,0x7404b1a78289840680f923c8c78816018013630e0d34105090260bc8,
     0x18f101e080ae5ad9e9430acd010a30e2a7e2d41e46f812668485a4,0x65008d684851016aceac0c14aa75e9803c029180e1a314052ab0c20,0x3b2261e165040100a659b261069a50291a730305920a05cca9201684,0x22407983a68c852a2c1bf02acf234ebd32e76062943080d0b143182a,0x1030e060a1018202027a59d3458d68b02957c61f8b0c300945299a12,
     0x762cdba0434d1914245982e04b052aac98400488901e386c01629801,0x2a98005030aa70498b124a90998066808a46890a03e48f011e30e00,0x305a48c046c03214a8430800863c8c7af4cad6ac2c50c07342c295,0x1204c20904828b72318005ada8141635a0114419883a103052aac126,0x4cadd8b7a300a034f05108ea8eac2c79194262c03b02add0e1a6940a,
     0xa55918520031e16501016830e101e60e9a0214aa742fc5a83c8df02,0x850401222407811a30e0a122c40700182954ebd3007804b291c34984,0x16284ac2c80f923c407880201836363180d34b05234e6098b0614094,0x1ea532e261019430acd190a305aa7e04c9e469d7a606480c5746221a,0x264851002ace800c14aa7040404f4a90e0b1a314052af8c201618f01,
     0x25044100ec59b740869a322848b30300920a55cca9201e2c2c5070d,0x3a685852a04b2900acf0406093485295e943080d011430e2a3a1019e,0xab0b024c0098b068808d68642957c61f810c311945e99a122240798,0x1c34d0414240982f2140516ae12c00488901e2c6c002298331030006,0x50311be0499a121691d012c69e0a26101a03e48f231e305807604dba,
     0x52386c05014aac30800063c4078202ad6b67a50c0734042954ea8e0b,0x16482817230e005a101940235a1214405883ab03052aad7a600300a4,0x8a30c20342c5108ea8ec86a78594100402996ac9841a6940a469cc20,0x7e2c31e025182668318101e60e9a3214a8b06fc0993c8d3af4cadd81,0x9e9674d1635a2c0a55f18]
  let pick (j : ℕ) := ((packed[j/32]?.getD 0) >>> (7*(j%32))) % 128
  exact certified_patterns 7 30240 52 24 2 rows pick (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) n hn hc

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private lemma lcm_7_class_3 (n : ℕ) (hn : 52 ≤ n) (hc : (n-52)%24 = 3) :
    sumWithLcm 7 n := by
  let rows : Array (ℕ × ℕ × ℕ × ℕ × ℕ × (Fin 7 → ℕ)) :=
    #[(21,34,1800,180,0x2000000002000002002000002000000002,![10,1,3,4,1,1,1]),
     (18,61,360,60,0x2000002002,![1,2,3,4,2,3,3]),
     (21,82,360,180,0x20002000022000000022000002002000022000002002,![1,1,3,4,3,3,6]),
     (28,99,360,60,0x2000002002,![1,1,3,12,2,6,3]),
     (36,115,360,60,0x2002,![1,3,3,20,1,6,2]),
     (42,133,360,180,0x2000000000000000000000000000002,![1,1,10,20,1,6,3]),
     (42,157,720,180,0x20022000020002020000000002000020000000020002,![1,3,2,12,12,6,6]),
     (14,41,360,180,0x2000000002000000000002000000002000002000,![2,2,1,4,1,3,1]),
     (56,191,1440,60,0x2000000002,![1,1,24,4,1,24,1]),
     (28,75,1440,360,0x80000000000000000000000000000000000000000000080000000000000000000000000000080,![4,8,3,1,3,8,1]),
     (21,46,360,180,0x20002000022002000022000002002000002000022002,![6,3,3,4,1,3,1]),
     (21,70,360,180,0x20022000020002020020000022000020022000022000,![1,3,2,4,6,3,2]),
     (18,61,720,60,0x20020000020000,![1,3,1,4,3,4,2]),
     (24,79,360,180,0x2000002000000002000002000000000000022000,![1,3,6,4,1,6,3]),
     (24,103,720,180,0x2000000000000000000000000000002000002000,![1,1,1,4,1,12,4]),
     (42,145,1440,120,0x80000000000000000080000080,![1,8,6,3,8,12,4]),
     (24,103,720,180,0x20000000000000000000000000000020000,![1,3,1,4,1,2,12]),
     (28,59,360,180,0x20000020000020020000000000020020000020000,![6,6,6,4,3,1,2]),
     (36,91,720,60,0x2000002002,![1,6,12,12,1,3,1]),
     (36,139,720,60,0x2000002000,![1,1,3,12,3,12,4]),
     (36,163,720,60,0x2000002000,![1,1,3,4,3,12,12]),
     (42,109,720,180,0x2000000000000002000002000002000,![2,12,6,12,4,3,3]),
     (36,67,1440,120,0x20800000800000020000,![1,24,1,4,3,1,2]),
     (36,91,720,60,0x20020000020000,![1,12,4,12,3,1,3]),
     (36,139,1800,60,0x20000000020000,![1,3,1,4,15,10,2]),
     (42,61,1440,120,0x20000000020000020000000020000,![8,24,1,4,3,1,1]),
     (14,41,360,180,0x2000000002000000002000000000000000,![1,2,3,4,1,1,2]),
     (21,58,360,180,0x20020000022000020022000020002000020000000000,![1,6,3,4,3,2,2]),
     (63,148,3600,60,0x2000002000,![10,12,12,12,10,6,1]),
     (21,52,1440,360,0x80000000800000000000000000000000000000800000800000000000000080000000000000800000000000,![1,8,4,1,3,3,1]),
     (24,103,1440,180,0x20000000000000000020000000000,![1,1,1,4,3,8,6]),
     (28,75,360,180,0x2000000002000000002000002000000002,![2,3,6,12,2,2,1]),
     (28,83,360,180,0x20000000000000020000000000,![1,2,6,12,3,3,1]),
     (28,107,720,180,0x20000020000000020000000020000000000,![1,1,1,12,3,4,6]),
     (21,82,1080,180,0x20000000000000000000000000220000000200000,![1,3,2,4,1,1,9]),
     (28,99,1440,360,0x80000000000000000080000000000080000000000,![1,1,3,10,4,8,1]),
     (21,70,360,180,0x2000000002000000002000000000000000,![1,1,6,4,3,3,3]),
     (63,133,2880,120,0x400000000000000000400000400000,![6,1,48,1,3,3,1]),
     (36,115,720,60,0x20020000000000,![1,3,1,20,6,4,1]),
     (42,85,720,180,0x20002000022000000022000002000000002000000000,![6,12,12,4,4,3,1]),
     (72,199,1080,60,0x200200000,![18,1,1,36,1,6,9]),
     (28,51,720,180,0x2000000002000000002000000000000000,![3,12,6,4,1,1,1]),
     (42,133,720,180,0x20000000002000020020000002002020020000000000,![1,3,3,20,12,2,1]),
     (24,79,360,180,0x20000000000000020000000000000000000,![1,1,1,12,6,2,1]),
     (42,145,1440,360,0x80000080000000000000000000000000000080000000000,![1,1,12,8,8,8,4]),
     (21,64,1440,360,0x80000080000000000000000000000000000080000000000000000000000080000000000000000000000,![4,2,3,2,1,8,1]),
     (42,109,720,60,0x20020000000000,![1,12,1,20,6,1,1]),
     (24,55,360,180,0x2000002000000002000000000000002000000000,![3,6,6,4,1,3,1]),
     (63,172,2160,60,0x2000002002,![1,12,6,36,1,6,1]),
     (56,143,4320,180,0x80000000000,![9,8,12,9,8,8,2]),
     (21,58,720,180,0x2000000002000000000002000000000000002000,![4,4,1,4,1,6,1]),
     (28,99,1440,120,0x80000000000000000000000080,![1,8,3,1,1,6,8]),
     (42,193,1440,360,0x80000000000000000,![1,1,3,2,3,24,8]),
     (42,73,1440,120,0x800000800000000000,![4,24,1,8,3,1,1]),
     (63,142,1440,120,0x800000000000,![8,24,4,1,24,1,1]),
     (28,75,1800,180,0x2000000000000000000000000000,![3,10,2,4,1,3,5]),
     (63,172,3600,60,0x20020000020000,![10,12,4,12,12,10,3]),
     (63,181,2880,120,0x4000000000000000,![1,12,16,2,30,1,1]),
     (42,157,1800,180,0x2000000000002000000002000000000000000,![5,1,3,12,1,10,10]),
     (42,205,1440,180,0x2000002000000000000000000,![1,1,3,4,3,6,24]),
     (63,235,2880,120,0x100000000000100000000000000000,![1,6,1,1,48,4,2]),
     (28,35,2880,360,0x20000000000000000000000000000000000000000,![16,3,1,5,1,1,1]),
     (24,55,720,60,0x20000020000,![1,12,1,4,3,1,2]),
     (63,184,1080,60,0x200200000,![9,1,6,36,1,1,9]),
     (56,223,1080,180,0x200000000000000000000000,![1,1,1,12,30,2,9]),
     (28,123,720,180,0x2000000000000000000000000000000000002000,![1,3,1,4,1,6,12]),
     (36,115,7200,120,0x80000000,![1,8,3,8,8,3,5]),
     (42,145,1440,360,0x800000000000000000000000000000000,![1,1,10,8,12,8,2]),
     (84,295,2880,120,0x100000100000000000000000,![1,6,1,24,48,1,3]),
     (42,49,1440,360,0x800000000000000000000000000000000000800000000000000000000000000000000000,![12,24,1,1,1,2,1]),
     (42,121,1440,360,0x800000000000000000000080000000800000000080000000000000000000000000000000000000,![1,8,3,16,12,1,1]),
     (21,34,1080,180,0x20000200000000200000000000000000000000000000,![9,3,2,4,1,1,1]),
     (63,211,2880,120,0x100000000000100000000000000000,![8,3,1,1,48,1,1]),
     (56,191,1440,180,0x80000000000000000000000000000000000080,![1,8,15,1,6,24,1]),
     (28,99,4320,360,0x80000000000000000000000000000000000000000000000000000000000000000000000000000,![1,2,2,9,5,8,1]),
     (56,183,2160,180,0x20000000000000000000000000000000000000000000,![1,2,1,36,12,1,3]),
     (28,83,720,180,0x20000000000000000000000000000000000000000000,![1,3,4,12,5,2,1]),
     (35,120,1800,36,0x20,![5,5,3,4,3,5,10]),
     (42,133,4320,360,0x200000000000000000000000000000000000000000000000000000000000000000000000000000000,![1,4,10,9,9,8,1]),
     (42,205,1440,360,0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000,![1,1,1,2,1,24,12]),
     (63,157,2880,120,0x400000000000000000000000000000,![1,1,48,1,6,3,3]),
     (63,208,1080,60,0x2,![1,1,3,36,18,3,1]),
     (63,196,3600,60,0x20,![10,6,10,12,3,10,12]),
     (28,83,1440,360,0x800000000000000000000000000000000000000000000000000000000000000000,![1,8,1,3,12,2,1]),
     (42,169,1440,360,0x80000000000000000000000000000000000000000000000000000,![1,1,6,6,3,24,1]),
     (56,87,2160,540,0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,![1,36,12,4,1,1,1]),
     (63,184,2880,120,0x20000000000000000000000000000,![1,12,16,1,30,1,2])]
  let packed : Array ℕ := #[0x1864c012e58a942610911203418f1c3460b14044880e182840608080,0x2e45294263091a02905234485011160419f3c1ce8c1c7011b341858a,0x5c10921027458a0608d803098bad58acd0c543409f521d40b2a9c126,0x6c1daa568cc11b400520a067d48424a8aa32cc943118c0e0136357aa,0x1c2819f5298b8b145098c24740b80688d9a202c501323579154313b7,
     0x4040117af018424680aa5c9d13b18e858a2e099393a3182d0284d11,0x3c2c50c1cfd7860a541823600c012e59114261152e2035f071c34623,0x6340872d15444046cd264829399263092a029e1880e461410604dc0,0x341942e067d4810c34527046c91102e168f8c6860b1498ba1404458c,0x20ac10100357bc9008dc70ca9727328461d1604182645098424b5608,
     0x366830b1430ca10245f151c357876a98bc4585100c242809f521c305,0x16113826435f251c34621340520a067d484242c0ca132439d18c0182,0x26e60654ba5997e04e8b14cc11b1c457c1063e31a18a97012e58394,0xca86273098b914aac18236340a415344880ee9526067d914263091c,0x3004b9a3c505042485011162819f181ce81703579b341090a0265dc7,
     0xe5058c06080806b15e4820acd01543419f5231d0b149c1327244630,0x24cc09b404458a067d4a62e14aa3046c03102e1f221c357aa5c98ba1,0x531dd0b18cc4812e5a7140608d9a0c905271c3461154053b78c1da84,0x7b041a62e683145c3094f021858a4e08d803a05c2d3c84d0c1c2819f,0xa2357860a101820202825792011b8e9952e4e65f0c3a340a304c9411,
     0x3a3181c046cd0616286193004b963c509842446941063d440182c501,0x27d4871c357a70498b914a5098c24680a414cd12140445810635787,0x1c346303804dd30ca9704248409d16281823600c262eb5608343152e,0x1404ca18e4550c1cdd7876a95a44046d001482819f521092a2a35f32,0x64ace8c60340a1344540a067d4a62e2c514263091d02e01a2366a10b,
     0x54ba5992c1d40b18cc10100357bc061091a02a972744ec63a1628b82,0x872439120ac181363578b14304bf0e182950608d803004b964450984,0x182c5262e85011163019f021df451c3411b349920a4e6498c24a80a7,0x609914261092d2034d061c3419f520430b149c11b24440b85a3e31a,0x403090a027d4870c1612304040503cf1f02371d7aa5c9cca11874581,
     0x2cc4880e746300608d9a0c2c50c32340912c554378c1daa62ecd614,0x8c6862a5c04b960e505844e099002c954541884d01482819f521090b,0x549819f645098c247009b981952e2065f813a34523046c0117b0418f,0x446cd042428099771c32a189cc262e452c10608dc0029054d1c357ba,0x1c2c52704c9c9118c0c012e6aa941410921403458a06346073a05c44,
     0x2c894530ca97262e8439416301820201ac57922108340552e067d48c,0x18455014e357876a10944026d011162819f5298b852aac11b00340b8,0x70357a1343058a067d4c7742c64a1204b963c501823668324149cca1,0xac30e8b02cc1321c357c10698b9a0c5170c253c086162938236ace81,0xa095e48046e3a654b9399]
  let pick (j : ℕ) := ((packed[j/32]?.getD 0) >>> (7*(j%32))) % 128
  exact certified_patterns 7 30240 52 24 3 rows pick (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) n hn hc

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private lemma lcm_7_class_4 (n : ℕ) (hn : 52 ≤ n) (hc : (n-52)%24 = 4) :
    sumWithLcm 7 n := by
  let rows : Array (ℕ × ℕ × ℕ × ℕ × ℕ × (Fin 7 → ℕ)) :=
    #[(14,42,360,180,0x2000000002000000000002000000002000002002,![1,3,1,4,1,3,1]),
     (18,62,720,60,0x2000002002,![1,1,3,4,4,3,2]),
     (28,76,360,180,0x2000000000000000002000002000000002,![1,6,3,12,3,2,1]),
     (42,86,720,60,0x2000002002,![12,1,12,12,1,3,1]),
     (42,110,360,180,0x20000000002000020000000000000020000000002,![6,3,10,12,6,3,2]),
     (36,140,720,60,0x2000002002,![1,1,6,12,1,3,12]),
     (42,158,1080,180,0x200000000000000000200002,![1,1,1,20,9,1,9]),
     (56,192,1440,90,0x2002000000000000002,![1,8,12,12,3,8,12]),
     (14,34,360,180,0x20000020000000020000000000020000000020000,![2,3,2,4,1,1,1]),
     (21,47,720,180,0x2000000002000000000000000000000000002000,![4,6,2,4,1,3,1]),
     (21,71,360,60,0x2000002002,![1,1,6,4,1,6,2]),
     (18,62,360,60,0x20020000020000,![1,3,1,4,3,3,3]),
     (28,84,1440,90,0x800000000000000000800,![1,8,3,4,3,8,1]),
     (21,59,360,180,0x20020000020000020020000020000020020000020000,![1,6,3,4,3,1,3]),
     (21,83,1440,180,0x20000000000000020000000000020000000020000,![1,3,1,4,2,2,8]),
     (24,56,360,180,0x20000002000000000000000000000000000020000,![3,6,6,4,1,2,2]),
     (24,80,360,180,0x20000020000000020000020000000020000020000,![1,3,6,4,3,1,6]),
     (28,36,1800,180,0x20000000000000000000000000000000000020000,![15,3,3,4,1,1,1]),
     (28,60,360,180,0x20000020000000020000000000020000000020000,![6,6,6,4,2,2,2]),
     (28,108,360,180,0x20000000000000000000000000000020000,![1,3,1,4,10,3,6]),
     (42,110,360,180,0x20000000020000000002000000000020000000022000,![6,6,6,12,5,6,1]),
     (42,134,360,60,0x2000,![1,1,6,20,10,3,1]),
     (36,92,360,60,0x20000020000,![1,3,15,12,3,1,1]),
     (36,140,1080,60,0x20000000020000,![1,3,1,4,15,9,3]),
     (42,158,720,180,0x20000002002000002000000002020000000020000,![1,6,3,12,2,6,12]),
     (14,42,360,180,0x2000000002000000002000000000000000,![1,1,3,4,3,1,1]),
     (21,83,720,180,0x2000000000000000000002000000022000002002,![1,1,2,4,3,6,4]),
     (63,149,3600,60,0x2000002000,![12,10,12,12,10,3,4]),
     (42,110,1080,180,0x200000000200000200200000200000000200000,![9,9,1,12,1,1,9]),
     (24,104,1800,180,0x20000000000000000020000000000,![1,1,1,4,6,1,10]),
     (28,100,360,180,0x2000002000000002000002000000002000002000,![1,1,3,4,15,3,1]),
     (21,47,360,180,0x20020000022000000020000022002020000000000002,![3,6,3,4,3,1,1]),
     (21,71,360,60,0x20020000020000,![1,3,2,4,6,2,3]),
     (28,60,1440,360,0x20000000000,![2,8,10,3,3,1,1]),
     (63,161,720,60,0x20000,![1,6,30,12,12,1,1]),
     (28,108,720,180,0x20000000020000000020000000000,![1,1,3,4,12,1,6]),
     (28,132,1800,180,0x20000000000,![1,1,1,4,3,3,15]),
     (28,100,1440,360,0x80000000000000000000000000000080000080000000000000000000000000000080000000000,![1,1,6,3,8,8,1]),
     (56,136,1440,90,0x20000000800000800000,![12,8,8,12,6,8,2]),
     (42,110,4320,360,0x200000000,![1,8,9,18,1,4,1]),
     (63,71,1440,120,0x800000,![24,24,6,4,3,1,1]),
     (21,35,1080,180,0x20000200002000200000000002000000002000000000,![9,2,3,4,1,1,1]),
     (36,116,360,60,0x20020000000000,![1,3,1,20,6,3,2]),
     (42,158,360,180,0x20002000020000020000000022000000002000002000,![1,1,2,4,30,3,1]),
     (28,52,1080,180,0x2000000000000000002000000000000000,![9,6,3,4,3,2,1]),
     (42,134,360,180,0x20000000002000020000000000000020000000002,![2,3,10,12,6,3,6]),
     (42,170,1440,120,0x80000000000080000000000,![1,1,6,5,4,24,1]),
     (42,194,1440,120,0x80000080000080000000000,![1,1,3,1,4,24,8]),
     (42,98,1440,90,0x20000000800000000000,![8,8,10,4,3,8,1]),
     (42,146,1440,180,0x800000000000000000000800000000800,![1,8,1,8,12,8,4]),
     (21,53,1440,360,0x80000000000000000000000000000000000000000000000000000000000080000000000000000000000000,![1,8,1,6,1,3,1]),
     (36,116,720,60,0x2002,![1,1,6,20,1,3,4]),
     (42,134,720,180,0x20000000000000020000000000000020000000000000,![1,3,3,20,12,1,2]),
     (56,184,1440,90,0x800000000020000000000,![2,8,8,12,12,8,6]),
     (56,144,1440,90,0x2000080000000000,![8,8,12,12,6,8,2]),
     (21,59,720,60,0x2000002002,![1,4,6,4,1,3,2]),
     (72,248,1080,60,0x200000200200000,![9,1,1,36,6,1,18]),
     (63,89,1440,120,0x20000000000,![24,24,1,1,6,6,1]),
     (42,134,1440,90,0x2000000000000000,![1,8,3,12,8,8,2]),
     (42,170,1440,360,0x80000000000000000,![1,2,1,12,1,24,1]),
     (84,260,1080,180,0x200000000200000000000000000000000000200000000,![18,1,1,36,9,1,18]),
     (42,74,1440,360,0x800000000000000000000000000000800000000000000000,![1,24,8,5,2,1,1]),
     (56,136,1440,90,0x800000020000000000000,![1,24,1,20,1,8,1]),
     (42,62,1440,360,0x2000000000000000000,![6,24,6,1,3,1,1]),
     (42,86,1080,180,0x20000000020000000020000200000000000000000000,![18,1,1,12,6,1,3]),
     (63,221,1080,60,0x20020000020000,![1,3,1,36,3,18,1]),
     (28,100,1440,360,0x80000000000000000000000000000000,![1,8,1,1,6,3,8]),
     (63,245,2880,120,0x2000000000000000,![1,1,12,20,1,12,16]),
     (42,62,1800,180,0x20000000000000020000000000000000000000000,![10,15,10,4,1,1,1]),
     (28,124,720,180,0x2000000000000000000000000000000000002000,![1,2,2,4,1,6,12]),
     (63,137,2880,120,0x2000000000000000000,![4,1,48,5,1,3,1]),
     (42,110,1440,360,0x20000000000000000000000000000,![2,8,12,10,3,6,1]),
     (48,152,1440,90,0x20000000800,![1,8,10,12,3,8,6]),
     (42,170,7200,360,0x80000000000000000000000000000000000,![2,5,4,1,1,24,5]),
     (63,236,2880,120,0x100000100000000000000000000000,![1,3,1,6,48,3,1]),
     (42,50,7200,360,0x800000000000000000000000000000000000,![10,24,4,1,1,1,1]),
     (48,128,1440,90,0x80000000000,![4,8,12,12,2,8,2]),
     (28,52,1440,360,0x80000000000000000000000000000000000000000000000000000000000000,![6,8,8,1,1,3,1]),
     (42,170,1440,360,0x80000000000000000000000000000080000000000000000000000000000000000000000000000,![1,2,6,8,5,8,12]),
     (42,116,2880,360,0x4000000000000000000000000000004000000000000000000000000000000000000000000000000000,![1,6,16,1,16,1,1]),
     (84,212,2880,120,0x2000000000000000002,![6,1,48,15,1,12,1]),
     (28,84,360,180,0x20000000000,![1,1,6,12,6,1,1]),
     (42,74,1440,360,0x800080000000000000000000000000000000000000000000000000000000000000000000,![3,24,6,1,6,1,1]),
     (28,68,1080,180,0x200000000000000000000,![9,1,5,4,3,3,3]),
     (21,83,1440,360,0x2000000000000000002000000000000000000000000000000000000000000000000000000000000,![1,1,3,2,3,8,3]),
     (28,120,2880,360,0x4000000000000000000000000000000,![4,2,1,1,3,1,16]),
     (84,296,2880,360,0x100000000000000000000000000000100000000000000000000000000000000000000000000000000000000000,![1,1,10,20,48,1,3])]
  let packed : Array ℕ := #[0x1620b812c54a030a4c012224078e1a3058a120440700182840608080,0x52494270a2d3190228fa5488d121407cf023a4030b386cd0d3260514,0xacc42302c901f3cc45b02ea97ae1040c8b5a1008258015a03e0cd2a,0x7c01ebc5eec58d2e0451f3a2028030e9c8370dc0361641a811a30c34,0x147cf0258a8b203f0828b010409c80386995628481108c7ab2a2c1bf,
     0x340549223142884c640ad0902207166102a0669bc30c2d7ae1040c92,0x3a28f8b101c0185a101821600b812d2070d0acda476a207808c805a5,0x3c08080712e5491c34caa14520080a2cc15020d89300488c53c0468c,0x326168416096015680f830acd49202726084c6458a2ea9223524100b,0x840d0100d87ca6a2c6a956d0a40108c5b2407cb1a6ec02b35eb844d,
     0x1a64c0a282c423024079406c5f007aa8b4e1c3428b14240884c0032d,0x407c19a6e407a85eb8593320451f3c096339e80fa5701c0061670b9a,0x2346186851a887c059203e4188b60488c53c2131916b42012c1c02b,0x56545832e4c0122240f0b1a3008a3f404070061d2a0609b800a2ce1b,0x2e20b193a28fb3488e8a1407cf021642081390070d32cc5090222629,
     0x11900b3c680a9a4f17ae1040c815a10782582cc20280cd37864859c,0x5f3808d184851f1620b8030b4203a82c041024078e1a315b4a6a8423,0x58a67a01708b8100daaca0acc69956287c0108c5982a041b17c002b3,0x2314f082c64c2d082e20702ad01f0751ba982057ae1040c8b1424f02,0x101c0060a10182020263c952058d52a9a148021f0b6480fa534dd812,
     0xc2ce1b3434c9814505882e04b15280c29300488c5703868c1628481,0x2087805680f8334a9492509c28b4c6408a3f41223444101f3c08780,0xd859c6a0468c30d02b3108c0b2407cf3116c0baa5eb844d322d684,0x12044235240a8b06fdf007af17bb1634b81147cf080a00c3a72407b7,0x6e4030b5eb8413324851f3c0962a2c80fa50a2c041027200e1a6558a,
     0x691da887c023201640d0152488c50a2131902b4240881c59840a819a,0x624c0122240f011a3078a3e2c407006168406085802e04b561c342b3,0x1628baa488d4a1402cf0202407cb952470d32a8514802028b3054083,0x2c69bb00acd7ae1040c985a1058258055a03e0c2b3524809c7021319,0xa2c50902213000cb420334040363a41a8b1aa55b4290042316c901f,
     0x3f0a607001859c2e686993028a0b108c0ab2a501b17c01eaa2d3870d,0x4c645ad0804b0700ad01f0669ba970a17ae1640c81147cf0258ce7a0,0x74a81826e0028b386c08d1861a146a21f016480fa5622d8122314f08,0x1c34cb3142408870a5595160cb9300488c53c2c68c0228fa5101c018,0x3080a0334de1921670b882c6690a3ecd223a24079f3c085808204e40,
     0x6a3868c56d29aa108c046402cf1a02a693c5eb844d3205684800960b,0x1640a8106c5f000acd7ce0234612147c5882e00c2d0842a0b010409c,0x5eb8413322c5093c096299e805a52e040363b282b31a6558a2900423,0x7c2d9203e407b760488c53c20b1930b420b881c0ab407c1d46e42081,0x70f255616354aa6852008]
  let pick (j : ℕ) := ((packed[j/32]?.getD 0) >>> (7*(j%32))) % 128
  exact certified_patterns 7 30240 52 24 4 rows pick (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) n hn hc

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private lemma lcm_7_class_5 (n : ℕ) (hn : 52 ≤ n) (hc : (n-52)%24 = 5) :
    sumWithLcm 7 n := by
  let rows : Array (ℕ × ℕ × ℕ × ℕ × ℕ × (Fin 7 → ℕ)) :=
    #[(14,43,360,180,0x2000000002000000000002000000002000002002,![1,2,2,4,1,3,1]),
     (21,60,360,60,0x20022000022002,![1,3,6,4,3,3,1]),
     (21,84,720,180,0x2000000000000002002,![1,1,2,4,4,3,6]),
     (42,87,720,60,0x20022000022002,![6,12,12,4,3,3,2]),
     (42,111,360,60,0x20022000002002,![6,6,6,12,6,3,3]),
     (42,135,360,60,0x20020000002002,![6,3,3,12,6,6,6]),
     (42,159,720,180,0x22000000002000000000000000020000000022002,![1,3,4,12,4,12,6]),
     (56,193,1440,180,0x2000000000002000000000000000002,![8,1,1,20,1,24,1]),
     (28,77,1440,360,0x80000000000080000000080000000000000000000000080000000000080000000080,![2,8,6,1,2,8,1]),
     (18,63,360,60,0x2000002002,![1,1,3,4,2,6,1]),
     (21,48,360,180,0x20002000000002000020000000000000000000002000,![6,3,2,4,2,3,1]),
     (21,72,720,60,0x2000002002,![1,1,6,4,2,3,4]),
     (18,63,720,60,0x20020000020000,![1,3,1,4,3,2,4]),
     (24,81,360,60,0x22000022000,![1,3,3,4,6,6,1]),
     (21,84,1440,120,0x20000000000000000020000020000,![1,3,1,1,3,8,4]),
     (24,57,360,180,0x20000000020000000000000000000020000,![3,6,6,4,1,1,3]),
     (36,117,1440,120,0x800000000000000000800,![1,3,4,16,3,8,1]),
     (28,61,360,60,0x20000020000,![3,6,10,4,3,1,1]),
     (28,109,360,180,0x20000000000000020000000020000020000,![1,3,2,4,6,6,6]),
     (42,147,1440,120,0x800000800000000000000000800,![1,3,1,16,12,8,1]),
     (36,141,1440,120,0x800000820000000000000020000,![1,3,1,4,15,8,4]),
     (42,63,720,180,0x20000020000000020000000000000000000020000,![12,12,10,4,2,1,1]),
     (21,48,720,180,0x2000000000000002002000002000000000,![3,4,6,4,1,2,1]),
     (14,43,360,180,0x2000000002000000002000000000000000,![1,1,3,4,2,2,1]),
     (21,90,1440,360,0x80000080000000000000000000000000000080000000000000000000000000000000000080000000000,![1,1,3,1,1,8,6]),
     (21,54,1440,360,0x80000000000000000000000000000000000000800000800000000080000080000000000000800000000000,![1,8,2,3,3,3,1]),
     (24,105,1440,180,0x20002020000000000000000020000000000,![1,1,1,4,3,6,8]),
     (28,77,360,180,0x2000000002000002000000002,![1,1,15,4,3,2,2]),
     (28,101,360,180,0x2000000000000002000000002000000000,![1,1,3,4,15,2,2]),
     (21,72,720,60,0x20020000020000,![1,3,2,4,6,1,4]),
     (28,85,360,180,0x20000000000000000000000000020020000000000,![1,3,3,12,6,2,1]),
     (63,234,720,60,0x20000020000,![3,6,6,12,12,12,12]),
     (42,123,1440,120,0x80000000000000000080000000,![1,8,12,8,4,3,6]),
     (24,105,2160,180,0x200000000200000000200000,![1,1,1,4,4,4,9]),
     (56,209,1440,180,0x800000,![1,8,6,1,15,24,1]),
     (63,72,1440,120,0x800000800000800000,![24,24,8,1,3,1,2]),
     (28,61,720,180,0x20000000000000,![1,12,6,4,1,3,1]),
     (42,159,720,180,0x2000000002000002000000002000000000,![1,1,12,4,10,2,12]),
     (42,39,1800,180,0x20000000000000000020000020000000020000000000,![30,2,1,4,3,1,1]),
     (42,147,1440,120,0x80080000000,![4,8,3,1,1,24,1]),
     (36,69,1440,60,0x20020000020000,![6,12,8,4,3,1,2]),
     (36,93,720,60,0x20020000020000,![1,12,2,12,6,1,2]),
     (36,117,360,60,0x20020000002002,![1,3,6,12,6,6,2]),
     (42,75,1440,360,0x800080000000000000000000800000000000800000000000000000800000800000000000,![1,24,6,8,1,1,1]),
     (42,99,1440,360,0x800000000000000000000000000000800000000000,![4,8,10,12,6,1,1]),
     (28,77,360,180,0x2000002000000000000002000000000000000000,![1,6,3,12,2,3,1]),
     (28,133,2880,360,0x20000000000000000000000000000000000000000000000000000020000000000000000000,![1,1,1,4,3,2,16]),
     (36,141,1440,120,0x2000002080000080000000002,![4,2,3,1,1,24,1]),
     (36,69,1440,120,0x800000000000000000,![1,24,1,1,6,2,1]),
     (28,53,720,180,0x2000000002000000000000000000000000,![4,12,3,4,3,1,1]),
     (28,125,720,60,0x2000002000,![1,1,3,4,1,6,12]),
     (42,171,1440,360,0x800080000080000000000000000000000000000080000000000000000000800080000000000000000,![1,3,1,8,4,24,1]),
     (36,57,2880,120,0x10000010000000000000000000000,![16,8,3,1,1,6,1]),
     (21,36,2160,180,0x20000200000000200000000002000000002000000000,![9,1,4,4,1,1,1]),
     (24,105,720,180,0x2000000000000000000000000000000002,![1,1,3,4,1,2,12]),
     (28,101,360,180,0x2000000000000000000000000000000,![1,1,2,12,3,6,3]),
     (63,174,1440,120,0x20000020000000000000,![1,24,1,4,30,2,1]),
     (24,57,360,60,0x2000002000,![6,2,6,4,1,3,2]),
     (36,93,1440,120,0x80000080,![1,8,15,1,4,6,1]),
     (63,138,2880,120,0x2000002000000000000020000,![1,6,48,1,3,3,1]),
     (63,150,1440,60,0x20020000020000,![12,12,8,12,12,4,3]),
     (21,36,1440,360,0x20000000000000000000000000000000000020000000000000000000000000000,![6,8,1,1,3,1,1]),
     (36,69,1440,120,0x2000000000000000080000080,![6,8,15,2,1,3,1]),
     (28,37,2880,360,0x20000000020000000000000000000000000000000000000000,![16,3,1,4,1,2,1]),
     (63,300,1440,120,0x80000000000080000000000,![1,1,6,5,2,24,24]),
     (84,429,7200,360,0x80000000000000000,![1,1,1,2,15,24,40]),
     (42,87,4320,360,0x200000000000000000000000000000000000000000000,![8,8,10,9,4,2,1]),
     (42,123,1440,360,0x800000000000000000000000000800800000000000000000000000000000000000000000000000,![1,8,12,5,6,8,2]),
     (42,171,1440,360,0x800000000000000000000000000000000000800000000000000000000000000000000000000000000000000,![1,1,4,8,3,24,1]),
     (42,195,1440,360,0x80000080000000000000000080000000000000000000000000000000000000000000000000000,![1,1,1,4,3,24,8]),
     (28,101,360,180,0x2000000000000000000000000000000000002000,![1,3,2,4,10,6,2]),
     (63,150,2880,120,0x2000000000,![1,1,48,4,5,3,1]),
     (56,153,5400,180,0x200000000000000000000000000000000000000000000,![1,5,10,36,1,2,1]),
     (28,77,1800,180,0x2000000000000000000000000000002000000,![5,2,6,4,5,5,1]),
     (56,161,1080,180,0x20000000000000000000000000000020000000000000,![9,6,9,12,5,9,6]),
     (28,93,4320,360,0x200000000000008000000000000000000000200000000,![1,4,2,9,3,8,1]),
     (84,213,4320,180,0x200000000000000000000000000000000000000000000,![1,2,40,36,3,1,1]),
     (28,69,4320,360,0x200000000000000000000000000000000000000000000,![1,8,5,9,2,2,1]),
     (63,159,2880,120,0x400000000000000000000000000000,![1,1,48,1,5,3,4]),
     (28,41,2880,360,0x10000000000000000000000000000000000000000000000000000000000,![16,1,3,1,5,1,1]),
     (42,159,360,180,0x20000020000000020000000000000000000,![1,2,1,4,30,1,3]),
     (56,177,1080,180,0x200000000000000000000000000000000000000000000,![1,1,6,36,5,6,1])]
  let packed : Array ℕ := #[0x1854a090c142032648011203478e023460b142440700182840608080,0x3c911a24231017122cb1f1048f113a24e1b3434c8c30347012e18596,0x8a97121244e8a38b40ac56a94a84e34b8c0a3449b4c0129d080c101,0x20015a334cc60128245b23e6d8aa3214203600402f18347890234305,0x1635cad62a949d14cc98c00644b86e3809734345096c35ab40a30194,
     0x2604f1146c97ad6c5c485080ca871894e8406080b43230c141234b91,0x3434b0c10340060a1019b0200a0952f070142a82840634780763463a,0x3834480570602f1c04baa16a01954231285120c9920045fb27c240bd,0x2e1828418347890c342034204f241261e27405c60b14a94923c34e8c,0x8347816c35cb48430094201420334486113a254ad02b17aa30cd387,
     0x25c30b2c30a9412342840635c8056a94a81c0578c162849b6200305,0x3a1018202347a38a346122e245b23eb58aa6c744c4270c0191861baa,0x1205e860a101ba7c24c9d14349813c35cb28cb501718142095298025,0x4a146032648011463630c023448b2c7c4070064284066c0804232447,0x2825497342d7aa1048f113a28e2f183478970347012ea858a1325335,
     0x44e8c38b40b5568e2b33434b890a341954c3129d080c1013c90618,0x6ccc4817a445b2186d8aa0c1420310040141235e0e0235c8508a9492,0x62d5d9d18cc98900a25c06ea809720347832a3463a0a241ca86017aa,0x7eca32d525c3050830a871218e8407240ba7c24c3c3434b8c1635cad,0x10340060a10182020274b9b306016aa8284063530c32344c42604f11,
     0x3230c141c04b8616586152824305080c9920045fb260380af1834509,0x12353004a342030404f24473d78c405c48b2c7c4123c347896c35c80,0x3463a7c240bd0c1422a6c484913a28e2d02b15aa52a13872e30284,0x1425726343428c0635c80568e0331804a0916c8f9b62a8c850834781,0x234c8c30344922e445b238b58aa5274533263001912e1b8e025e80b,
     0xa101ca6001d9d18347813c351b28cb501712142032a986253a10182,0x264801134347890235c8b2c304070018284066c08028254bc34057aa,0x182c52a5248f113a30e1412355cb80347012ea85a8065578c4a14483,0x52b40ac42a8c332034b860a346157c2431d080d7813c90498789d017,0x423058a126d8800c14203040404e343610c0235c85080d7121844e89,
     0x13109c300646186ea80970c34b0c2a344860a101af86015aa52a0701,0x345c60508254870094e8406080b5608e2af1834b891634fad62a9d9d,0xa1019b020178c9af84817a1828406347896c345342604f1120ca32d,0x1c04baa16284c94cd5285180c99200451b28c300941234b1f1034019,0x4a342030404f241860a09525d58b42a84123c3478a38346003225c3c,
     0x78380afa01422a52480113a30e2d02d55a38acd3872e24284063530c,0x18342890635c8042aa2b31205e9116c861b62a8305083440100344b8,0x6c35c922e3058a20b58b5347463326240283501baa025e80b600caaf,0x4c30c9d12349813c35cb28cb54970c1420c2af84863a101c90234789,0x9d4644c1805aaa0a101ca]
  let pick (j : ℕ) := ((packed[j/32]?.getD 0) >>> (7*(j%32))) % 128
  exact certified_patterns 7 30240 52 24 5 rows pick (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) n hn hc

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private lemma lcm_7_class_6 (n : ℕ) (hn : 52 ≤ n) (hc : (n-52)%24 = 6) :
    sumWithLcm 7 n := by
  let rows : Array (ℕ × ℕ × ℕ × ℕ × ℕ × (Fin 7 → ℕ)) :=
    #[(14,44,360,60,0x2000002002,![1,1,3,4,1,3,1]),
     (18,64,360,60,0x2000002002,![1,1,3,4,3,3,3]),
     (24,82,360,180,0x2000022002000022000002002000002000002002,![1,1,6,4,6,3,3]),
     (28,102,360,60,0x2000002002,![1,1,3,12,2,3,6]),
     (36,118,360,60,0x2002,![1,1,3,20,6,3,2]),
     (36,142,1080,60,0x2000002002,![1,1,3,4,18,3,6]),
     (21,55,1440,120,0x80000000000000000000000080,![1,8,3,2,2,3,2]),
     (72,178,2880,60,0x2000002002,![1,1,48,12,6,3,1]),
     (14,36,360,180,0x20000020000000020000000000020000000020000,![1,3,3,4,1,1,1]),
     (21,49,360,180,0x20022000022002000022000002002000002000002000,![3,6,3,4,1,3,1]),
     (36,94,1440,120,0x80000080,![1,8,12,3,8,3,1]),
     (18,64,1800,60,0x20020000020000,![1,3,1,4,3,1,5]),
     (21,61,360,180,0x20000022000020020000020002020020000020000,![1,3,6,4,3,2,2]),
     (21,85,1080,180,0x20000000000000000000000000220000000220000,![1,3,1,4,1,2,9]),
     (28,126,720,180,0x2000000000000000000000000000000000002002,![1,1,1,4,6,3,12]),
     (28,38,1800,180,0x20000000000000000000000000000000000020000,![15,3,2,4,2,1,1]),
     (28,62,720,60,0x20000020000,![1,12,5,4,3,2,1]),
     (42,88,720,180,0x2000022000000022000000000020002000002000,![6,12,12,4,1,6,1]),
     (42,112,1440,120,0x2002000002000002000,![1,8,12,12,2,6,1]),
     (48,154,1440,90,0x20000000800,![1,8,5,12,12,8,2]),
     (42,160,720,180,0x20002000020000020000000022000000002000002000,![1,2,1,12,12,12,2]),
     (36,142,720,60,0x20000000020000,![1,3,1,12,6,1,12]),
     (21,73,360,180,0x20020000022000000022000002002020002000020002,![1,3,3,4,1,6,3]),
     (42,160,1080,180,0x20000000000000000000000000020000000020000,![1,3,2,12,9,9,6]),
     (21,85,360,180,0x20000000000000020000000000,![1,1,1,4,6,2,6]),
     (18,40,1800,60,0x20020000000000,![5,3,1,4,3,1,1]),
     (24,58,360,60,0x20000020000,![2,3,10,4,3,1,1]),
     (42,124,1440,360,0x800000000000000000000000000000800000000000000000000000000000000000000000800000,![1,8,2,16,12,2,1]),
     (28,86,360,180,0x20020000000000000020000000000000020000000000,![1,3,3,12,6,1,2]),
     (28,110,360,180,0x20000000000000020000000020000000000,![1,2,3,4,6,6,6]),
     (63,235,1440,60,0x20020000020000,![4,3,8,12,12,12,12]),
     (36,94,360,60,0x2000000002,![1,3,15,12,1,3,1]),
     (36,166,1080,60,0x2000002000,![1,1,3,4,6,3,18]),
     (63,199,1080,60,0x200000200200000,![9,1,1,36,1,6,9]),
     (21,37,1080,180,0x20000200000000200000000002000000002000000000,![9,2,2,4,2,1,1]),
     (36,118,720,60,0x20020000000000,![1,3,1,20,6,1,4]),
     (21,85,720,180,0x2000000000002000000000000002002,![1,1,1,4,1,12,1]),
     (36,142,1440,120,0x80000080000080000000000,![3,3,3,1,1,24,1]),
     (36,70,1440,120,0x800000800000000000,![1,24,1,1,6,1,2]),
     (28,78,360,180,0x2000000000000002002000000000000000,![1,6,3,12,2,2,2]),
     (42,124,1440,360,0x800000000080000000800000000000000000000080000000000,![1,6,12,10,3,8,2]),
     (21,67,1440,360,0x80000080000000000000000000000000000000000000000000000000000080000000000000000000000,![2,2,6,1,1,8,1]),
     (36,94,720,60,0x20020000020000,![1,12,3,12,3,2,3]),
     (42,112,720,60,0x20020000000000,![1,12,1,20,3,4,1]),
     (42,136,360,60,0x20000000000000,![1,3,1,20,15,1,1]),
     (21,61,720,180,0x2000000002000000000002000000000000002000,![1,4,4,4,4,3,1]),
     (35,95,1800,36,0x2,![5,10,3,4,3,5,5]),
     (42,136,720,180,0x2002000020000002002000000000000000,![1,4,6,12,12,6,1]),
     (36,94,720,60,0x2000,![1,12,3,12,1,6,1]),
     (28,54,720,180,0x2000000002000000000000000000000000,![4,12,3,4,2,2,1]),
     (42,196,1440,360,0x80000000000000000080000000000000000000000000000000000080000000000000000,![1,1,1,3,4,24,8]),
     (63,73,1440,120,0x800000800000000000,![24,24,4,6,3,1,1]),
     (42,76,1440,120,0x800000800000000000,![1,24,10,1,3,1,2]),
     (63,145,1440,120,0x800000000000,![8,24,1,4,24,1,1]),
     (72,178,1440,60,0x20000000000,![1,3,40,20,6,1,1]),
     (24,58,360,180,0x2000000000000000000000000000000000,![6,1,6,4,3,3,1]),
     (63,175,1440,120,0x20000020000000000000,![1,24,1,4,30,1,2]),
     (21,55,1440,360,0x800000000000000000000000000000000000000000,![1,8,3,1,3,4,1]),
     (72,178,3600,60,0x20000000000000,![1,30,1,20,15,4,1]),
     (63,223,1440,60,0x2002,![1,1,12,12,24,12,1]),
     (63,184,2880,120,0x4000000000000000,![1,12,16,1,30,1,2]),
     (42,208,1800,180,0x2000002000000000000000000,![2,1,3,4,1,1,30]),
     (36,70,1440,120,0x2000000000000000080000080,![1,24,3,1,1,3,3]),
     (42,88,1440,360,0x20000000000000000000000000000,![12,8,8,2,3,8,1]),
     (21,85,1440,360,0x2000000000000000000000000000000000000000000000000000000000000,![1,1,3,2,2,8,4]),
     (28,62,1440,360,0x800000000000000000000000000000000000000000000000,![3,8,8,1,6,1,1]),
     (42,148,1440,360,0x800000000000000000800000000000000000000000000000000,![1,2,8,8,12,8,3]),
     (63,238,2880,120,0x100000100000000000000000000000,![1,3,1,6,48,1,3]),
     (28,138,2880,360,0x400000000000000000000000000000400000000000000000000000000000000000000000000000000000000,![1,1,2,1,1,6,16]),
     (63,175,3600,60,0x20000000000,![5,12,12,12,12,5,5]),
     (28,62,720,180,0x20000000000000,![1,12,6,4,1,2,2]),
     (42,136,1440,360,0x20000000000000000000000000000000000000000,![1,3,12,5,12,8,1]),
     (36,106,2880,120,0x4000000000000000000000,![1,6,16,1,3,1,8]),
     (56,130,2160,180,0x200000000200000000000000000000000000000000000,![12,3,2,36,1,1,1]),
     (42,172,1440,360,0x800000000000000000000000000000800000800000000000000000000000000000000000000000000000000,![1,1,1,3,24,8,4]),
     (28,54,1080,540,0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000,![3,9,9,4,1,1,1]),
     (42,76,1440,360,0x80000000000000000000000000000000000000000000000000000000000000000000,![12,8,10,5,3,3,1]),
     (63,115,1440,120,0x2000000000000000000000000,![6,24,24,1,1,6,1]),
     (63,139,720,60,0x2000000000,![12,12,12,12,10,3,2]),
     (24,82,3600,180,0x2000000000000,![1,5,2,4,4,3,5]),
     (42,40,3240,180,0x20000000000000000000000000000000000000000,![27,3,5,4,1,1,1]),
     (63,160,2880,120,0x400000000000000000000000000000,![1,1,48,1,3,6,3]),
     (72,202,1080,60,0x200000000000000,![9,1,15,36,1,1,9])]
  let packed : Array ℕ := #[0x1620a81284c9110a100101e3818d180858a120440700182840608080,0x44090a00a20f80025849e1a74e102c041873600d0b3208c0c005cb09,0x561041d0040b09069c5992a8d52910a000b32081a74c00a252445223,0x6a01a33640858c3804b09062188060bc92e4cb40251608d011808bac,0x2c081a7628d516128028b00e40b8063460028084811009b945e2ccb6,
     0x7c04e101e381883e000af56446bd0064b2322916bc762ccba1074010,0x825848b10080065e381c01800a81544c68c381162b7e20d000c0858a,0x6080804c861a530300142c248880a2cfaf0246128004078e0604607,0x5e3ab0608d0028584910a30fc603154888800599128d51d3840d0b,0x2408d010009bc3902cca228b159e10080102c241a75a8028460a4428,
     0x1800b96122c43a0250d122208d80688d5491a30e103e241886200325,0xa108a45a88d21640841d0004b09069d8843e580ca84a003b16641a3,0x230e1758ac88888003161328d0b380878e06225801665581544c014,0x28bc5992a8c0101e3818b18080961278425001978e06096800a2cfc9,0x2a2150098582846074e102c241a51600d01700868c0010f890221ea2,
     0x4028b069c0a268cd92510080015e081a77a00c96244522d7808599,0x3e0808c3840b09062188054bc92e803003a02e0d0d1808a2c568c41d,0x628a74d1664a81004d0a006106002858491100858a5e048873600284,0x1e381885400ba0562cfd00050b09233c60a7c062a9107401032241a7,0x10080060a101a402028a1864c599385152b3c20d0032584ca4cb4e10,
     0x762ccb630300172c245882a04a072444284004078e06346251608481,0x69cd002808911488d14642802883e00096127869d3808b010609b80,0x858a7c046072eb158410080102c241a71664aa354a4428002ccab,0x120443d445178b3209a8068cd9491630e012c24188620182f24b8d2d,0x5af0d0b320841d0040b25069d8a354584a00a2c03902e018d1800a0a,
     0x58adf884c003251608d01380878e0620f8002bd5911af40192c8c8a4,0x84a00101e081811809b96122c436001978e06086002a055491a30e04,0x16644a35474e109a2c1ba0200d218608c0c0050b09222028b3ebc091,0x69d6a00a1182910a00178e081a77c00a16124428c3e080c55222900,0x3840f8906218800d3c92e4804007430cd0b3208a2c567841d0040b09,
     0x32a128004c599068c6002e5848b10080944c488a53601a23540868c,0x96005995605507005028422916a24c8592510080012c241a76210f96,0x5e381a45a0028b3ef808c385d62b2220d000c584ca902ce101e38188,0x1a300043e240887a88a2f1664aa3004078e062c63a025849e1008006,0x325891148b5e461664a8854026160a1181d3840b0906085807205c07,
     0x4c3462528b15a310080100a2c1a70289a33653c40a00057ab069cd00,0x16097812208d800a10fc90230e102c24188620152f24ba00c00080b8,0x8a0841d0040c89069d8a29c085992a0400742801841800a161244425,0x8800c961328d2d380878e06215002e8158b3ef80142c248a51808d01,0xa2869491664e1454acf08]
  let pick (j : ℕ) := ((packed[j/32]?.getD 0) >>> (7*(j%32))) % 128
  exact certified_patterns 7 30240 52 24 6 rows pick (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) n hn hc

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private lemma lcm_7_class_7 (n : ℕ) (hn : 52 ≤ n) (hc : (n-52)%24 = 7) :
    sumWithLcm 7 n := by
  let rows : Array (ℕ × ℕ × ℕ × ℕ × ℕ × (Fin 7 → ℕ)) :=
    #[(14,45,360,180,0x2000000002000000000002000000002000002002,![1,2,1,4,2,3,1]),
     (18,65,360,60,0x2000002002,![1,1,3,4,1,6,2]),
     (21,86,1080,180,0x2000000002000000002200000000200002,![1,1,3,4,2,1,9]),
     (24,107,1080,180,0x20000000000000000000000002,![1,1,1,4,2,6,9]),
     (36,119,720,60,0x2,![1,1,3,20,4,6,1]),
     (36,143,720,60,0x2000002002,![1,1,3,12,1,12,6]),
     (42,161,720,180,0x2000000002000002000002000000002000000002,![1,3,6,12,2,6,12]),
     (28,55,1440,360,0x80000000000000000000000000000080,![3,8,12,1,1,2,1]),
     (14,37,360,180,0x20020000020000000020000000000020000000020000,![2,3,1,4,1,2,1]),
     (21,50,720,180,0x2000000002000000000002000000002000002000,![6,1,4,4,2,3,1]),
     (21,74,360,180,0x22000000002020020000000000020020000022000,![1,3,1,4,6,3,3]),
     (24,59,360,180,0x22000000000000002000000000000002000022000,![2,6,6,4,2,3,1]),
     (24,83,360,180,0x22000020000000020000000000000020000002000,![1,6,1,4,3,3,6]),
     (21,62,360,180,0x22000002002000002000002002020000000022000,![1,3,6,4,2,3,2]),
     (21,86,1800,180,0x20000000000000000000000000000000000020000,![1,3,1,4,1,1,10]),
     (28,127,720,180,0x2000000000000000000000000000000000002000,![1,1,2,4,2,6,12]),
     (28,39,720,180,0x20000000000000000000000000000000000020000,![12,6,3,4,1,1,1]),
     (28,63,720,60,0x20000020000,![1,12,5,4,3,1,2]),
     (36,119,720,60,0x2000002000,![1,1,12,4,10,6,2]),
     (42,89,720,180,0x20002000022002000022000002002000000000022000,![6,12,6,12,2,3,1]),
     (42,113,720,180,0x20000000000000000020000002000000000000002000,![2,12,4,12,6,3,3]),
     (36,71,720,60,0x20000020000,![3,12,12,4,3,1,1]),
     (36,95,1080,60,0x20020000020000,![1,6,9,12,6,1,1]),
     (36,143,720,60,0x20020000020000,![1,3,1,4,12,12,3]),
     (21,74,360,180,0x2000002002000002000000002,![1,1,6,4,2,1,6]),
     (42,161,1080,60,0x20020000020000,![1,3,1,12,6,18,1]),
     (14,45,360,180,0x2000000002000000002000000000000000,![1,1,3,4,1,2,2]),
     (21,62,360,180,0x20000000020000020020000020000000020000000000,![2,1,1,12,3,1,1]),
     (24,83,360,180,0x2000000002000002000000002000000000,![1,2,3,4,10,1,3]),
     (35,120,1800,36,0x2000002,![5,5,3,4,3,5,10]),
     (42,137,2160,180,0x200000000000000000200000,![1,4,12,12,1,3,9]),
     (21,56,1440,360,0x80000000000000000000000000000000000000800000000000000000000080000000000000800000000000,![1,8,3,1,3,3,2]),
     (28,55,720,180,0x2000002000000002000000002000002000000000,![4,12,3,4,1,3,1]),
     (40,115,1800,36,0x2000000,![10,5,3,4,3,10,5]),
     (28,103,360,180,0x2000000000000000000002000000002000002000,![1,2,1,12,3,3,6]),
     (28,87,360,180,0x20000000000000020000000000,![1,1,5,12,6,2,1]),
     (28,111,720,180,0x20000000020000000000,![1,1,1,4,12,6,3]),
     (24,35,1800,180,0x20000000000000000000000000020000000000000,![10,6,1,4,1,1,1]),
     (21,50,360,180,0x20000000020000020020000020002000020000020000,![3,3,6,4,3,1,1]),
     (36,95,1440,120,0x2000002002000002080002080,![1,8,12,4,6,3,2]),
     (24,35,720,180,0x2000000000000002002000000000000002,![12,2,3,4,1,1,1]),
     (63,74,1440,120,0x800000800000800000,![24,24,6,1,6,1,1]),
     (28,63,720,180,0x20000000000000,![1,12,6,4,1,1,3]),
     (21,38,1080,180,0x20000200002000200002000002002000000000000000,![9,1,3,4,2,1,1]),
     (36,167,1080,60,0x20000020000,![1,3,1,4,3,6,18]),
     (72,179,1080,60,0x200000000200000,![18,6,1,36,1,1,9]),
     (36,71,1440,120,0x800000800000000000,![1,24,1,2,3,3,2]),
     (42,137,360,180,0x22000000002000020000000000000020000000002,![2,3,10,12,3,6,6]),
     (56,195,1440,60,0x80080000000,![1,8,6,15,1,24,1]),
     (42,173,1440,120,0x80000080000000000,![1,1,3,8,4,24,1]),
     (36,119,360,60,0x20020000000000,![1,3,1,20,3,6,2]),
     (42,137,360,180,0x20000000002000000000000002000020000000000000,![3,3,6,12,10,2,6]),
     (24,59,720,180,0x20000000020000020000000000000000000,![1,4,10,4,3,1,1]),
     (42,137,720,180,0x2000000000000000,![1,2,12,12,6,3,6]),
     (36,47,1080,60,0x20000,![18,6,3,4,3,1,1]),
     (21,86,1440,180,0x20000000020000000000000020000000000,![1,2,1,4,3,2,8]),
     (42,197,1440,360,0x80000000000000000000000000000000000000000000000000000080000000000000000,![1,1,1,2,5,24,8]),
     (42,77,1440,360,0x800000000000000000000000000000000000000000000000000000800000000000000000,![1,24,5,8,2,1,1]),
     (28,111,1440,120,0x800000000000000000000020000,![1,6,1,1,3,8,8]),
     (42,149,2880,720,0x800000000000000000,![1,3,4,16,1,16,1]),
     (21,68,1440,360,0x80000000000000800000000000000000000080000000000000000000000000000080000000000,![1,3,6,1,1,8,1]),
     (63,224,1440,120,0x20000000000000,![1,12,1,12,12,24,1]),
     (28,103,1440,360,0x2000000000000000000000080000000000000000000000080000000000000000000000000000080,![1,8,3,1,1,2,12]),
     (28,79,360,180,0x2000000000000000000000000000000000,![1,3,6,12,3,2,1]),
     (63,176,1800,60,0x2,![10,1,15,20,1,15,1]),
     (21,38,1440,360,0x2000000000000000000000000000002000002000000000000000000000000000000000000000000000000,![6,8,1,1,1,3,1]),
     (21,86,360,180,0x2000000002000002000,![1,1,1,4,5,3,6]),
     (63,140,2880,120,0x2000002000000000000000000,![3,1,48,6,1,3,1]),
     (42,89,1440,120,0x20000000000000000000000000000,![12,12,2,1,6,8,1]),
     (42,113,1440,120,0x20000000000000000000000000000,![2,12,8,5,6,8,1]),
     (42,77,1440,360,0x80000080000000000000000000000000000000,![12,8,6,12,1,1,2]),
     (42,149,1440,360,0x800000000000000000000000000800000000000000000800000000000000000000000000000000,![1,8,4,3,12,8,6]),
     (63,326,5760,240,0x80000000000000000000000,![1,1,3,1,1,24,32]),
     (42,113,2160,180,0x200000000000000000000000000000000000000,![9,1,1,20,6,4,1]),
     (42,125,1440,360,0x80080000000000000000000000000080000000000,![1,8,12,3,8,8,2]),
     (63,215,2880,120,0x100000000000000000000000000000,![6,3,3,1,48,1,1]),
     (63,137,2880,120,0x400000000000000000000000000000,![4,1,48,5,1,3,1]),
     (42,197,7200,120,0x80000000000000000000000,![1,1,3,2,1,24,10]),
     (28,87,720,180,0x20000000000000000000000000000000000000000000,![1,1,6,12,3,4,1]),
     (42,131,2880,360,0x100000000000000000000000000000000000000000000000000000000000,![1,6,1,16,16,1,1]),
     (42,209,1440,180,0x2000000000000000000002000000000000000000,![1,1,1,4,5,6,24]),
     (72,251,2160,60,0x2002,![1,1,12,36,1,12,9]),
     (28,71,4320,360,0x200000000000000000000000000000000000000000000,![1,8,4,9,3,2,1]),
     (56,203,4320,180,0x8000000000000000000000,![1,8,8,9,10,8,12]),
     (24,83,1800,180,0x20000000000000000000000000000000000000,![1,5,1,4,6,2,5]),
     (28,87,1440,360,0x800000000000000000000000000000000000000000000000000000000000000000,![1,8,3,1,6,8,1]),
     (56,155,2160,180,0x200000000000000000000000000000000000000000000,![1,3,12,36,1,2,1]),
     (56,203,4320,180,0x200000000000000000000000000000000000000000000,![1,1,1,36,1,8,8])]
  let packed : Array ℕ := #[0x2620b812c54a130a48011203c58e1a3058a120440700182840608080,0x56a94a80a2139a0261325049119114051214030f9e3a7059b3464c09,0xa10424024452644086ab2ec8b3110c0d195e700a85c0032d4cb0b8d,0x7401ca970c5b9b2e04b156c202804ed4e935c340210631a0136705b3,0x30305bf2ec8b154cf829200f409d783869a3228481107158666509bb,
     0x8406091203d10806680a8284c12d001852627086c13e7a0210230d11,0x8c304bc10705865e749821aacb812c5440d0a493c588205808629327,0x44700805d20ead6e6cd322c549880a493b3024e3a5004480f4404da1,0x34657a10631a010c7131304355aa0325e08746a30a2ec8b245644526,0x3a3010100726289620dab32cca13109001114051151b042924ec444a,
     0x3668c98124c421023059426305802ec8b311c342911424088400032f,0xa993c21aac5a99a304273404c267cfc28406280a88ec002d3c74bb2,0x26e71967162087404f8a4c3010d564458f442101a32bcb812c54006,0xccca132ec8011203d13736700a85cf842d00b1ab226546800a493cf,0x2e04b1a6c602924e911915c991210631e813a7058d3410509022282b,
     0x4452645080c172a5c311030d015e50982400030a4c4e10d82a8f40,0x6c409b4644c097820bb20cbce9304355a102305881a305ac2ec8424,0x40ae18a4cf8b810055b1d0a48d9a326059310305a766049c77400284,0x203d1082c68ca80a493d002197a626086aba2064bc1030d1114245bf,0x10705860a1138202029cca52c41b56c8b142621a003e280a85c36091,
     0x3e78ebc6e6cd1930249882e04b15284c292004480f44386a10628481,0x2305800c3132c2e355aa53502884e680984cf812446305014471000,0x305a7a204dd532cc284109009114991021aacbb22cc444a34657a1,0x12044505631994267058072a5c316e6cb812c55b080a013b53a4c58d,0x1b05a1e80700a83444c2d7cfcbb22c553280a4803d0275e0e1a68c8a,
     0x4f162085c0218a4c31a01824458f442139a02bca1304c000614989c2,0x8ee80112031101367232812f8407001979d26086ab2e04b151034292,0x8c28bb22c91591149912102305a53a3059b34c8b1526202924ecc093,0x44546c10a493b110c0d195e305a7a00432f4c4c10d06a80a8782251a,0xa4450902210000cbcea70404021983258836ac5b3284c4240044501,
     0x2fa387007cf1d2ec8d9a326049310700a85c509ad7400bb22cc470d,0x4068caf2e04b1500182a64f086ab5ca66a11030d0130985bf0a1138a,0x6ac89951a002924f3c09b9c659c58821a013e293280435591203d108,0x1c34d041424088a0ac32d284cbb2004480f44dcda102305a510305ac,0xc2931384360aa3d00b812c69b180a493a446445a644305807a04ebc,
     0x5c206ad32b0bb2109001114991420305ca570c442734057942631000,0x631a0126705800a113b1026d1913025e082ec832f3a4c10d56700a8,0x927042834445097cfd02b862932c2e040156c742923668c985c4c421,0x7400f8a023058d823058f4420b1a32bc2924f400865e989821a31a01,0xaf32b2d106d5b22c50988]
  let pick (j : ℕ) := ((packed[j/32]?.getD 0) >>> (7*(j%32))) % 128
  exact certified_patterns 7 30240 52 24 7 rows pick (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) n hn hc

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private lemma lcm_7_class_8 (n : ℕ) (hn : 52 ≤ n) (hc : (n-52)%24 = 8) :
    sumWithLcm 7 n := by
  let rows : Array (ℕ × ℕ × ℕ × ℕ × ℕ × (Fin 7 → ℕ)) :=
    #[(14,46,360,180,0x2000000002000002002000002000000002,![1,1,3,4,1,1,3]),
     (21,63,720,60,0x2000002002,![1,2,6,4,4,3,1]),
     (21,87,360,180,0x2000000000000000000002000000002,![1,1,2,4,1,6,6]),
     (42,90,720,60,0x20022000022002,![12,3,12,4,6,3,2]),
     (42,114,360,60,0x20020000022002,![6,6,6,12,3,6,3]),
     (42,138,360,60,0x20022000002002,![3,6,3,12,6,6,6]),
     (42,162,720,180,0x20022000020002000000000002000020002000020002,![1,6,1,12,4,6,12]),
     (14,46,360,180,0x2000000002000000000000000000000000002000,![1,1,2,4,2,3,1]),
     (28,28,2880,360,0x100000000000000000000000000000000000100,![16,6,2,1,1,1,1]),
     (14,38,360,180,0x20000000000000000000000000020000000020000,![1,3,2,4,2,1,1]),
     (18,66,720,60,0x2000002002,![1,1,3,4,2,3,4]),
     (21,51,1440,120,0x2000000000002000,![1,8,3,4,1,3,1]),
     (21,75,360,60,0x2000002000,![1,1,3,4,5,6,1]),
     (42,78,1440,120,0x80000080,![12,8,12,1,4,3,2]),
     (24,84,360,180,0x2000020000000000000002000000002000022000,![1,3,1,4,10,3,2]),
     (21,63,720,60,0x20020000020000,![1,3,4,4,6,2,1]),
     (28,80,360,180,0x2000,![1,3,6,12,2,3,1]),
     (24,60,360,180,0x20000020000000022000000000000002000020000,![2,6,6,4,2,2,2]),
     (28,40,1800,60,0x20000020000,![15,3,1,4,3,1,1]),
     (28,64,720,180,0x20000020000000020000000000000020000020000,![2,12,3,4,3,2,2]),
     (36,120,360,60,0x2002,![1,2,3,20,1,6,3]),
     (14,38,360,180,0x20000000020000020020000020000000020000000000,![3,1,1,4,3,1,1]),
     (36,96,360,60,0x20000020000,![1,6,10,12,3,2,2]),
     (36,144,2880,120,0x20000,![1,6,5,1,6,1,16]),
     (21,69,1440,360,0x80000000000000000000000000000080000080000000000000000000000000000080000000000,![1,4,3,3,1,8,1]),
     (18,42,720,60,0x20020000020000,![4,3,2,4,3,1,1]),
     (42,138,1080,180,0x200000000200000,![1,1,15,12,3,1,9]),
     (21,57,1440,360,0x800000000000000000000000000000800000800000000000000000000000000000800000000000,![1,8,1,2,6,1,2]),
     (28,56,720,180,0x2000000002000000002000002000000000,![2,12,6,4,1,2,1]),
     (28,104,360,180,0x2000000000000000000002000000002000002000,![1,1,2,12,3,3,6]),
     (21,51,360,60,0x20020000020000,![3,6,2,4,3,1,2]),
     (21,75,720,180,0x20000000000000000000000000020000000000000,![1,3,1,4,4,6,2]),
     (28,88,360,180,0x20020000000000000020000000000,![1,1,6,12,3,3,2]),
     (28,112,1800,180,0x20000000020000000000,![1,1,3,4,3,15,1]),
     (21,87,1080,180,0x2000000002200000000200000,![1,1,3,4,1,2,9]),
     (24,36,720,180,0x20000000000000,![12,3,1,4,2,1,1]),
     (21,75,720,180,0x20000000000002000000000000002,![1,1,3,4,6,4,2]),
     (36,144,720,60,0x2000000000,![1,2,3,4,10,12,4]),
     (42,114,4320,360,0x200000000,![9,8,2,9,4,1,9]),
     (63,75,1440,120,0x800000800000800000,![24,24,2,8,3,1,1]),
     (36,72,720,60,0x20000020000,![4,12,10,4,3,2,1]),
     (18,42,1440,120,0x2000000000000000000000000,![1,8,3,1,1,3,1]),
     (42,162,720,180,0x20000000020000000020000000000,![1,4,1,12,6,12,6]),
     (24,84,360,180,0x20000000000000000000,![1,1,1,12,3,3,3]),
     (42,174,1440,120,0x80000080000000000,![1,1,6,1,8,24,1]),
     (56,156,2160,180,0x200000000,![1,3,12,36,1,1,2]),
     (36,120,720,60,0x20022000000000,![1,3,3,12,12,3,2]),
     (42,78,1440,120,0x800000800000000000,![1,24,8,1,6,1,1]),
     (21,57,1440,120,0x80000000000000000000000000,![1,8,3,1,1,6,1]),
     (24,84,720,180,0x2000000002000000000000000000000000,![1,1,3,4,12,1,2]),
     (40,116,1800,36,0x2000000,![5,5,6,12,2,5,5]),
     (40,124,1800,36,0x20000020,![5,5,2,12,6,5,5]),
     (21,69,1440,120,0x800,![1,6,1,1,3,8,1]),
     (28,136,1080,180,0x20000000000000000000000000,![1,1,1,4,2,1,18]),
     (24,108,720,180,0x2000000000000000000000000000002,![1,1,2,4,1,3,12]),
     (28,112,1440,360,0x800000000000000000000020000,![1,3,1,1,10,8,4]),
     (42,66,1080,180,0x200000000000000000000,![18,3,6,12,1,1,1]),
     (42,114,2160,180,0x200000000000000000200000000000000000000,![9,1,4,20,1,1,6]),
     (42,174,1440,120,0x800000800000000000000000000,![1,6,1,2,12,8,12]),
     (28,80,1440,90,0x80000000000,![2,8,3,4,2,8,1]),
     (28,104,1440,180,0x2000000000000000000000000000000000,![1,1,3,12,2,1,8]),
     (63,138,2880,120,0x400000000000004000000000000000,![1,6,48,1,3,3,1]),
     (42,186,1080,180,0x200000000000000000000000,![1,1,1,12,6,3,18]),
     (56,212,1080,180,0x20000000000000000000,![1,1,10,4,30,1,9]),
     (28,88,1080,180,0x20000000000000000000000000000000000000000,![1,3,1,12,9,1,1]),
     (21,39,360,180,0x20000000000000000000000000000020000000000000,![6,6,1,4,2,1,1]),
     (28,128,2880,360,0x2000000000000000000000000000000000002000000000000000000000000000000000000000000000000,![1,2,4,1,1,3,16]),
     (21,87,1440,180,0x20000000000000020000000000,![1,1,2,4,3,2,8]),
     (63,216,2880,120,0x100000100000000000000000000000,![4,6,2,1,48,1,1]),
     (63,303,1440,120,0x80000000000080000000000,![1,1,3,8,2,24,24]),
     (42,54,1440,360,0x800000000000000000000000000000000000,![8,24,6,1,1,1,1]),
     (42,126,1440,90,0x2000000000800800,![1,8,6,12,6,8,1]),
     (21,39,1080,180,0x2000000000000000000000000000000000,![9,1,3,4,1,2,1]),
     (28,56,1440,360,0x2000000000000000000000080000000000000000000000000000000000000000000000000000000000000,![4,8,10,1,1,3,1]),
     (28,32,1080,180,0x2000000000000000000,![18,1,2,4,1,1,1]),
     (63,240,2880,120,0x100000000000000000000000000000,![1,3,3,1,48,6,1]),
     (42,198,1440,360,0x80000000000000000000000080000000000000000000000000000000000000000000000000000,![1,1,1,1,6,24,8]),
     (28,140,2880,360,0x400000000000000000000000000000000000400000000000000000000000000000000000000000000000000,![1,1,1,1,2,6,16]),
     (21,39,1080,180,0x200000000220000000002000000000000000000,![9,2,1,4,3,1,1]),
     (42,132,8640,360,0x100000000000000000000000000000000000000000000000000010000000,![4,1,1,18,16,1,1]),
     (63,141,1440,120,0x20000020000,![1,24,20,1,12,4,1]),
     (48,132,1440,90,0x82000000000,![3,8,12,12,3,8,2]),
     (42,138,4320,360,0x200000000000000000000000000000000000000000000000000000000000000000000000000000000,![1,3,10,9,9,8,2]),
     (42,120,2880,360,0x4000000000000000000000000000000000000000000000000000400000000000000000000000000000,![1,1,16,16,3,3,2]),
     (42,210,1440,360,0x2000000000000000000000000,![1,1,3,1,4,8,24]),
     (63,162,2880,120,0x400000000000000000000000400000,![1,1,48,1,2,6,4]),
     (36,72,2880,120,0x2000000000000000000000000,![16,1,6,1,5,6,1])]
  let packed : Array ℕ := #[0x624b8a2c142032a5001324388901e3868c16284880e182840608080,0x2ca13a64a54c8014905a344850133e78e953800d9a326088f0018604,0x80c4a10ec091e3a880995eb96ac2aac02a0a101a9381c3053c0ca81,0x6e017a76cb1a8f404c60b6824e076614203040403234648951ec4885,0x242de3b38b8b283ce8aae006c53930e0780543088312c50060a10195,
     0x66060134efce956c00505080d1080e6429e06540be36f4c982aa4893,0x1a305b412383860a101a20200b8a2ca0a8f82a828406248876038f19,0x3a54e00671a2c4863c02e18101894ab8c85080caa3004c9423a407b2,0x1828406648870c14f032a0641b14e4c158e0069916b9da140ac91e,0x80c88100c5ecb66547c10c1420312843993e78ea8032979466b0ac9,
     0x1e0030c080c4b240a488406563805eb8b286a3d013182c509381c305,0xa7819502388a79838a99004c90b7888e146c7cf3a2b1c01b3464c2e,0x2a3e7060a101899a1d8323ce9101324c8c23a5648054142032ca0386,0xc142032ab80134eace901e3850c16d04880f4028406a00804ab8ccf,0x3054b001a9059466850132478e95380088a726088f00a860406268ce,
     0xec129e3a080ca5e9d6ac2a3888a0a101a2381cc853c0ca816c6de99,0x6cb050f404c60b6824e070c14203440403214a48951e39505080c4a8,0x393a9a43c64a8a00a294588507800c3088312390190a101956e01794,0x24fce952c00305080cc880e1829e06540c83629c982b1c013322c8bb,0x12c43860a1018202028bd9710a8f82b82840626887327cf296606013,
     0x3668c98863c00618101899a28b05080ca94004c9423a407b21a3088a,0x6a48870c14f032a04b284e992953200524173d121404c89e3a54e00,0x38d1966547ce0c1420312843b02478ea202657ae66b0ac900a8284,0x80c4b2401828406548805e9e2ac6a3d013182da09381e805080c881,0x2acdbd3260aa9004c90b78ece2e2ca0f3a2ab801b14e4c231e0150c,
     0xa101899a1d8323c64881804c8c23a56480141420345503990a78195,0x2adc01324388901ec468c16d04880e182840688080a628b282a3e0aa,0x1a645ae66850132478e9538008c68a3a18f00b860406252ae3214203,0x3aa00ca5e516ac2a388860a10199381c3053c0ca81906c5393056380,0x404c60b1424e070c1420304040327b2e2151e38885080c4a10e64f9e,
     0x3ce8ac7006cd1930b87800c3020312390290a101956e017ae2ca1a8f,0x6c01505080cb280e1829e06540ceaa9e6322a64893242c8a2385281f,0xa101a802012ae3358a8f9c18284062488760c4f3a4404c9324fce95,0x703c02a18101899b38305080caae004d3c23a407b214308b412383d0,0x3214f032a05f1b7a64c152c006a41651da1404c89e3a54e003629c98,
     0x66547c1541420312a03b04a78e8203297a766b0ac900282840688e07,0x406488406548805e5262c143d013182da09381c30508ad1010038529,0x7260ac7004cc8b78ece4e6c90f192a28028a5162141e0030c080c4b2,0x9a1cc9f3ca4881804c9423a54b000c1420333583860a78195032088a,0xaaf65c42a3e0ae0a10189]
  let pick (j : ℕ) := ((packed[j/32]?.getD 0) >>> (7*(j%32))) % 128
  exact certified_patterns 7 30240 52 24 8 rows pick (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) n hn hc

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private lemma lcm_7_class_9 (n : ℕ) (hn : 52 ≤ n) (hc : (n-52)%24 = 9) :
    sumWithLcm 7 n := by
  let rows : Array (ℕ × ℕ × ℕ × ℕ × ℕ × (Fin 7 → ℕ)) :=
    #[(14,47,360,180,0x2000000002000000000002000000002000002002,![1,2,1,4,1,3,2]),
     (21,64,360,180,0x22000002002000002000002002020002000022002,![1,3,6,4,1,3,3]),
     (21,88,1080,180,0x20000020020000000000200020000200002,![1,1,2,4,3,1,9]),
     (36,97,720,60,0x2002,![1,4,12,12,3,3,1]),
     (42,115,720,180,0x20000000000000020020000002000020020000000002,![1,3,12,20,3,2,1]),
     (42,139,1440,120,0x2,![1,8,6,5,8,12,2]),
     (42,163,720,180,0x22000000000020020000022000020022000020002,![1,3,2,12,6,12,6]),
     (28,57,1440,120,0x2000000000000000000000080,![8,8,3,1,1,6,1]),
     (14,39,360,180,0x20020000020000000020000000000020000000020000,![1,3,2,4,1,2,1]),
     (21,70,1440,360,0x80000000000000800000000000000000000080000000000000000000000000000000000000800,![2,3,3,1,3,8,1]),
     (21,52,360,180,0x20022000020002000020000002002020002000022000,![3,3,6,4,1,3,1]),
     (18,43,360,60,0x20020000020000,![2,6,1,4,3,1,1]),
     (24,61,360,180,0x2000000002000002002000000000002000,![2,6,6,4,1,3,2]),
     (24,85,360,180,0x22000020000000000000020000000020000022000,![1,3,2,4,6,6,2]),
     (28,81,720,60,0x2002,![1,2,12,4,4,3,2]),
     (28,105,720,180,0x2000000000000000000002000000002000002000,![1,1,1,12,3,6,4]),
     (36,49,1080,60,0x2000002002,![18,6,3,4,1,3,1]),
     (28,65,720,180,0x20000020000000020000000000000020000020000,![1,6,12,4,3,1,1]),
     (36,121,360,60,0x2002,![1,1,3,20,3,6,2]),
     (14,39,360,180,0x20000000020000000020000000000,![2,2,1,4,3,1,1]),
     (42,91,720,180,0x20002000002002000002000000002020002000002002,![6,12,6,12,1,3,2]),
     (24,61,1800,180,0x2000000,![5,2,6,4,1,5,1]),
     (36,73,1440,120,0x20000000000800000820000020000,![1,24,1,1,3,4,2]),
     (36,97,720,60,0x20020000020000,![1,12,1,12,6,1,3]),
     (36,121,720,60,0x20020000020000,![1,3,3,12,12,2,3]),
     (56,141,1440,60,0x800800,![1,24,1,15,6,8,1]),
     (42,91,720,60,0x20000020000,![3,12,10,12,3,1,1]),
     (42,139,360,180,0x2000020000000000000002000000000000020000,![2,3,6,12,10,6,3]),
     (21,40,1080,180,0x20000000000000220000000020000000020000000000,![9,1,2,4,3,1,1]),
     (21,64,360,180,0x20020000020000000020000000000,![1,1,2,12,3,1,1]),
     (63,154,1440,120,0x2000000000002000,![1,24,12,12,1,12,1]),
     (42,139,1080,180,0x200002,![1,1,15,12,2,2,9]),
     (24,61,360,180,0x22000020000000020000020000000022000020000,![2,6,5,4,3,3,1]),
     (24,109,720,180,0x20000000000000020020000000000000020000000000,![1,1,1,4,3,2,12]),
     (21,76,720,180,0x20000000000000020000000000020000000020000,![1,3,2,4,4,1,6]),
     (28,89,360,180,0x20000000000,![1,1,6,12,3,2,3]),
     (28,113,720,180,0x20000020000000020000000020000020000,![1,3,1,4,3,12,4]),
     (63,238,2880,120,0x20000020000,![1,3,1,6,48,1,3]),
     (21,76,360,180,0x2000002000020000000002002000000000000000,![1,1,3,4,6,3,3]),
     (36,73,720,60,0x2000002002,![3,12,12,4,1,3,1]),
     (36,145,720,60,0x2000002000,![1,1,3,4,12,12,3]),
     (36,169,1080,60,0x2000002000,![1,1,3,4,3,6,18]),
     (21,52,360,180,0x20000000020000000020000000000,![2,6,3,4,3,2,1]),
     (36,145,1440,120,0x80000080000000000,![2,3,3,2,1,24,1]),
     (24,37,1080,180,0x200000000200000000202000000000000000000,![9,6,2,4,1,1,1]),
     (42,79,1440,120,0x800000800000000000,![1,24,4,8,3,1,1]),
     (21,58,1440,360,0x800000000000000000000080000000000000800000000000,![1,8,1,1,6,3,1]),
     (35,90,1800,36,0x20000020,![10,5,3,4,3,5,5]),
     (21,40,360,180,0x20000020000000020000000000000000000000000,![6,3,5,4,1,1,1]),
     (42,175,1440,360,0x80000000000000000000800000000000000000000000000000000080000000000000000,![1,1,3,6,6,24,1]),
     (24,109,1800,180,0x2000000000000000000000000000000,![1,1,1,4,1,6,10]),
     (42,55,1440,360,0x800000000000000000000000000000000000000000000000000000800000000000000000,![8,24,5,2,1,1,1]),
     (36,121,1440,120,0x800000800000000000000000000,![1,3,6,12,3,8,3]),
     (42,115,2160,180,0x200000002000000000200000000000000000000,![9,1,1,20,4,6,1]),
     (28,57,720,180,0x2000000002000000000000000000000000,![2,12,6,4,1,1,2]),
     (28,41,720,180,0x20000020000000000000000000000000000020000,![12,6,2,4,2,1,1]),
     (56,117,1440,180,0x800000000000000800,![1,24,20,1,1,8,1]),
     (42,43,1440,180,0x20000000000000000000000000,![24,6,5,4,1,1,1]),
     (42,139,720,60,0x20000000000,![1,3,1,20,12,4,1]),
     (28,129,720,180,0x2000000000000000000000000000000000002000,![1,1,1,4,3,6,12]),
     (28,89,360,180,0x20000020000000000000000000020000000000000,![1,6,1,12,1,1,6]),
     (28,81,1440,360,0x80000000000000000080000000000000000000000,![1,8,6,1,3,8,1]),
     (63,142,2880,120,0x2000002000000000000000000,![1,3,48,6,1,3,1]),
     (63,226,1440,120,0x20000000000000000000,![1,6,12,12,12,8,12]),
     (42,163,1440,360,0x2000000000000000000000000000000,![1,2,8,5,1,24,1]),
     (24,85,720,180,0x2000000000000002000000000,![1,1,3,4,10,4,1]),
     (56,117,1080,180,0x20000000000000000000000000,![9,1,30,12,1,2,1]),
     (63,304,1440,120,0x80000080000080000000000,![1,1,6,1,6,24,24]),
     (42,55,7200,120,0x800000,![10,24,1,2,3,1,1]),
     (28,65,1440,360,0x800000000000000000000000000000000000000000000000000000000,![8,6,3,1,1,8,1]),
     (42,103,1440,360,0x80000000000000000080000000000000000000000000080000000000,![6,8,12,3,4,8,1]),
     (28,113,1440,360,0x800000000000000000000000000000800000800000000000000000000000000000000000000000000000000,![1,2,1,1,12,8,3]),
     (63,217,2880,120,0x100000000000000000000000000000,![4,6,1,2,48,1,1]),
     (63,241,2880,120,0x100000000000000000000000000000,![1,3,1,5,48,1,4]),
     (63,163,2880,120,0x400000000000000000000000000000,![1,1,48,1,3,3,6]),
     (36,157,2880,120,0x4000000000000000000000004,![1,3,1,8,3,4,16]),
     (42,115,1440,120,0x2000000000000000000,![1,8,12,10,5,3,3]),
     (42,127,1440,360,0x800000000000000000000000000000800000000000000000000,![1,12,3,5,12,8,1]),
     (28,105,1440,360,0x2000000000000000000000000000000000000080000000000000000000000000000000000000000,![1,1,3,4,10,8,1]),
     (42,199,4320,360,0x80000000000000000000000000000000000000000000000000000,![1,1,1,2,4,24,9]),
     (56,181,2160,180,0x200000000000000000000000000000000000000000000,![1,1,3,36,10,4,1]),
     (63,142,1440,120,0x20000000000,![8,24,4,1,24,1,1]),
     (63,202,1800,60,0x20000000000000,![1,15,1,20,15,1,10]),
     (21,40,1440,180,0x2000000000,![8,2,3,4,1,2,1]),
     (72,253,2160,60,0x2002,![1,1,3,36,18,12,1]),
     (28,97,4320,360,0x200000000000000000000000000000000000000000000,![1,2,3,9,4,8,1]),
     (63,148,1440,120,0x80,![1,24,6,24,1,6,1])]
  let packed : Array ℕ := #[0x342cc982e58a942648011203478e023460b142440700182840608080,0x2e5862950205a7209852504911914428793420101f167811d3818d8a,0x8481a700b910a1e3808b5a60bac1035006161062c2c0032b5450981,0x68016b364c410b604532c4221400069c8142c0402b422d0023a7062f,0x6e3500e6c60bac14a4987169c83512380b00c9901a10906063610593,
     0x7a05e116eec792069c33a0868139002d1182e4c0b85cbc59e1035011,0x429900917040400ad4a0e022df982e58401504818420350007c3550b,0x164c6002d121ab04758182e5860851085a720509a40045bbb1e38e9c,0x2c19d2b422d0000d0461426041a720d44888f1a28b1460bac383532a,0x8341010128649902059c68bc214109000b44607ac02a5412069c407,
     0x2e7031b14685a4683504c284d0005a60bac9605411169c8086c0031f,0x50a8193023502f9e3460b784530a9c09b12069c831273402e422cf02,0x474e065e10a088e017224235001164503b1e203c60c2c2182e58006,0xc6c20b26600116e3478216c06262c9442b01442982e5808051405a7,0x3c20bac42a5412069c8112c28793422d0526b0460160493272020cb8,
     0xf942a169c0d35ace1b11035006741060272005a2145098178b978b,0x69c81d384530a422db002e59a947a045bf6835008023432f0860bac,0x6c71f26542c9980058aa950081a7203501a103460ba930a139601692,0x6eec7882e5863a50685a70018d8a284c0b8a8bda894235011170500e,0x11040060a101820202555932040b3860b842835000168862c2c05e11,
     0x5c7c59e0474e066428d0b8e60bac4250992004483b1e380ab422d009,0x68350000c355142604bac5ea5408169c8261494124463510a1e4c600,0x3460ba808e9c0cbc212069c02e442878e022d6982e584078c18584,0x14684244235004164d0005ace1b1042d8114c5928850001a72035001,0x23502f167862c2c45bab9c39b182e5862927345a720d448e02c0326,
     0x6108082c01f2b542d001784463b1e481a70ce821a04e400b4460b93,0x26900116e3478e3a70626142458701002b5283808b7e60bac4205412,0x422c5182e58e114ca85936801044863411d6060bac9621438169c814,0x1e580a950481a71035006743460ba80031b1450981069c8351220cc6,0x50445a72021b000c7c214040404a4235008167102f0850424002d118,
     0x20c498700b8f8b3c08b9c0c3501a169062c2d30a13ac016982e58601,0x651830b0860bac001942a064c0b82cbe7ab422d0114d046026c481a7,0xa60bac0201455169c11d381978428350005c8864e7a045916eec788,0x96058124c9c8088f0831b082c9980045bbb1e085b068990251034051,0x16890142605e2e5e2cf082e5a2a950481a7203500a1e4c60ba949a89,
     0x2c200ab0cbc2182e5803e50a85a7034d6b386c4407a819d044235000,0x422d04c284c6005a481a72074e114c2848b6c00bac6a3500116fc62c,0x6a24624784458a9c39b1c649950b266002c42a5402069c81b2c6842b,0x8e005a21435001783503b1e20bac0ce941a169c0063628a13023502f,0x95424c8422ce182e10a08]
  let pick (j : ℕ) := ((packed[j/32]?.getD 0) >>> (7*(j%32))) % 128
  exact certified_patterns 7 30240 52 24 9 rows pick (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) n hn hc

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private lemma lcm_7_class_10 (n : ℕ) (hn : 52 ≤ n) (hc : (n-52)%24 = 10) :
    sumWithLcm 7 n := by
  let rows : Array (ℕ × ℕ × ℕ × ℕ × ℕ × (Fin 7 → ℕ)) :=
    #[(18,44,1800,60,0x2000002002,![5,1,3,4,1,3,1]),
     (18,68,1800,60,0x2000002002,![1,1,3,4,1,3,5]),
     (36,74,720,60,0x2000002002,![12,1,6,12,1,3,1]),
     (28,106,720,180,0x2000002000000000000002000000002000000002,![1,1,3,4,12,3,4]),
     (36,122,360,60,0x2000002002,![1,2,6,12,6,6,3]),
     (36,146,720,60,0x2000002002,![1,1,3,12,4,3,12]),
     (42,164,1440,120,0x2,![1,1,12,1,1,24,2]),
     (14,48,360,180,0x2000000002000000000002000000002000002000,![1,1,1,4,3,3,1]),
     (28,30,2880,360,0x100,![16,6,1,1,2,1,1]),
     (14,40,360,60,0x20020000020000,![1,3,1,4,3,1,1]),
     (21,53,720,60,0x2000002002,![2,4,6,4,1,3,1]),
     (21,77,360,180,0x22000020000020020000002000020022000022002,![1,3,1,4,3,6,3]),
     (42,80,1440,360,0x80000000000000000000000000000080,![12,8,6,8,5,2,1]),
     (24,86,360,60,0x2000002000,![1,1,3,4,10,3,2]),
     (21,65,360,60,0x20000020000,![1,3,5,4,3,2,3]),
     (28,82,360,180,0x2002000000000002000000000000002002,![1,3,6,12,1,3,2]),
     (24,62,360,180,0x20000020000000022000020000000022000020000,![3,3,6,4,6,1,1]),
     (24,86,360,180,0x20000000000000020000000020000020000,![1,3,3,4,6,1,6]),
     (28,42,720,180,0x20020000000000000000000000000000000000020000,![12,3,6,4,1,1,1]),
     (28,66,360,60,0x20000020000,![2,6,10,4,3,2,1]),
     (42,92,720,180,0x2000020000000002000000000000002000022000,![12,3,6,12,5,3,1]),
     (42,116,720,180,0x20000000000002000020000002002000000000002002,![1,3,12,20,2,3,1]),
     (36,74,1800,60,0x20020000020000,![3,15,6,4,6,1,1]),
     (36,146,2160,60,0x20020000020000,![1,3,1,4,12,9,6]),
     (42,164,720,180,0x20000020000000000000022000000022000020000,![1,6,1,4,12,12,6]),
     (21,41,1440,360,0x20000020000000000000000020000000000,![4,8,2,2,3,1,1]),
     (18,44,360,60,0x20020000020000,![3,3,3,4,3,1,1]),
     (63,203,2160,60,0x2000002002,![1,1,12,36,1,6,6]),
     (42,128,1440,90,0x800000000020000800800,![1,8,1,20,3,8,1]),
     (28,90,360,180,0x20020000000000000020000000000,![1,2,3,12,6,2,2]),
     (48,158,1440,90,0x800000,![1,8,4,12,12,8,3]),
     (21,89,1080,180,0x20000000020000000000200000000200002,![1,1,2,4,2,2,9]),
     (63,239,720,60,0x20000,![2,3,10,12,12,12,12]),
     (63,179,1080,60,0x200000200200000,![9,6,1,36,1,1,9]),
     (36,50,1080,60,0x20000020000,![18,3,6,4,3,1,1]),
     (36,98,720,60,0x20020000000000,![1,3,12,12,6,1,1]),
     (21,65,360,180,0x2000002002020002000002002000002000002000,![1,2,6,4,3,3,2]),
     (21,53,360,180,0x20000000020000020020000020000000020000020000,![2,6,3,4,3,1,2]),
     (36,146,1440,120,0x80000080000080000000000,![1,4,3,2,1,24,1]),
     (36,74,1440,120,0x800000800000000000,![1,24,1,1,3,3,3]),
     (36,122,360,60,0x20000000000000,![1,3,1,12,15,3,1]),
     (42,140,1440,120,0x20000000000020020000000000,![1,6,2,12,12,8,1]),
     (21,41,1080,180,0x20002200000002200020000000000000000000002000,![9,2,1,4,1,3,1]),
     (28,106,1440,360,0x80000000000000000000000000000000000080000000000000000080000000000000000000000,![1,1,6,1,8,8,3]),
     (36,98,720,60,0x2002,![4,1,6,20,1,3,1]),
     (28,58,360,180,0x2000000002000000000000000000000000,![6,6,6,4,3,2,1]),
     (42,176,4320,360,0x80000080000000000000000,![1,1,5,1,9,24,1]),
     (63,305,1440,120,0x80000080000000000,![1,1,3,6,4,24,24]),
     (42,56,1440,360,0x800000000000000000000000800000000000800000000000000000800000000000000000,![8,24,4,3,1,1,1]),
     (42,80,1440,360,0x800000000000000000000000000000000000000000000000000000800000000000000000,![1,24,8,1,4,3,1]),
     (36,122,1440,120,0x800000000020000000000,![1,3,2,15,6,8,1]),
     (42,140,720,180,0x20002000000000002000000000000000000,![1,2,12,12,3,6,6]),
     (28,114,720,180,0x20000020000000020000000000000000000,![1,1,1,4,12,3,6]),
     (21,71,1440,360,0x80000000000000000000000000000000000080000000000000000000000000000080000000000,![1,4,3,1,3,8,1]),
     (28,106,1440,360,0x80000000000000000000000000000000,![1,8,2,1,1,3,12]),
     (28,90,1440,360,0x800000000000000000000000000000000,![1,8,3,2,3,8,3]),
     (21,59,1440,360,0x800000000000000000000000000000000000800000000000,![1,8,1,1,6,2,2]),
     (42,212,1800,180,0x2000002000000000000000000,![1,1,3,4,2,1,30]),
     (21,71,1440,120,0x800000800000000000000000800,![2,3,2,2,3,8,1]),
     (28,130,1800,180,0x2000000000000000000000000000000000002000,![1,1,2,4,2,3,15]),
     (72,254,3600,60,0x2,![1,4,15,20,1,30,1]),
     (63,143,1440,60,0x2000002002,![12,12,12,12,8,3,4]),
     (21,65,720,180,0x20000000000000,![1,3,4,4,4,4,1]),
     (36,110,2880,120,0x10000000,![8,1,3,1,16,6,1]),
     (72,254,1440,60,0x2000,![1,1,6,20,40,3,1]),
     (42,80,1440,360,0x80000000000000000000000000000000000000,![12,8,6,10,1,4,1]),
     (42,104,1440,360,0x80000000000000000080000000000000000000000000000000000000,![3,8,12,8,8,2,1]),
     (42,128,1440,360,0x80080000000000000000000000000000000000000,![1,8,6,10,8,8,1]),
     (35,115,1800,36,0x20000000,![5,5,3,4,3,10,5]),
     (72,254,2880,60,0x20020000000000,![1,3,6,12,48,1,1]),
     (63,140,2880,120,0x400000000000000000000000400000,![3,1,48,6,1,3,1]),
     (42,212,1800,180,0x20000000000000020000000000,![2,1,1,4,3,1,30]),
     (63,227,2160,60,0x20000,![2,6,10,12,12,9,12]),
     (21,41,360,180,0x2000000000000002000000000000000000,![6,2,6,4,1,1,1]),
     (63,218,2880,120,0x100000000000000000000000000000,![3,6,3,1,48,1,1]),
     (48,134,1440,90,0x80000000000,![2,8,12,12,5,8,1]),
     (42,116,1440,360,0x20000000000,![2,8,10,10,3,8,1]),
     (72,158,2880,60,0x2,![6,1,48,12,1,3,1]),
     (56,206,2160,180,0x200000000000000000000000000000000000000000000,![1,1,1,36,2,3,12])]
  let packed : Array ℕ := #[0x2824b810058a941210393244480f1c3460b14044880e182840608080,0x46591210a24d0202005203e78e931604189381c81b343480e326058a,0xa104820e4c5a5063d21a2ea1196124481834340804e1cc264a504a4,0x641d8b05eb8f9a3a4c00a44256875808aab4e9152636688094864829,0x162818f5add1964ad84840e080806a3c726302c80112d15186654d09,
     0x789001324ec18958080802ae8fb90e685a5282522a706cd2e12d0813,0x182c83a1234386665418f4868b8100584be0a1090274248077a2d29a,0x34240874ec10a63e395184628a090a10d02020049c0e4c93b800473f,0x4e614a67468807002d29412916020201a89870a09a14a119654445a5,0x2a4480100363218a24d2a88a4aba12d039a160418f48a828458084c3,
     0x1c64c0b14504b43a008152824e072ec11964438e9316080895a1dea6,0xa94a094844846423449a784c00a067d684582c08012703b83669aa8,0x1290cc42479d09801c00b4a44824344c83b06263c23068b810058398,0x30cca9a12a0393244481f346408014e84a60e18b95063d22a0a10d02,0x2e24016442c5045808e934e94189381c801003480e0a105820225caa,
     0xe4c5a5340920062c17a612448010055d1f721cd0b4a504a454e0d9a,0x580808e3a4c58a742568746ccaab8a90d4802008097c362292ee84b4,0x5aa9e8b4a684810e591210a1072a304481412d0e9a7804009381c284,0x24ec1894658c290a10d020e005a5282524980040351244813342880f,0x12343860a1018202025c6432849a54a09157424807342c0804e91513,
     0x706cd356438c981628a092e040162a504840e4c93b4e3c726182c801,0x20080730352941291196448428934080801480fa63a445810624e07,0x5434d9a782521988a42841208393169418f4868ba846584c78a60d4c,0x14044b45444815342480762c17ae3e68e9300291095a1d6022a44824,0x484481b34344b44e4c58a063d6b246592ab12103820201a8f1c78c0b,
     0x2409d094e1de8b4a68824004c83b06256020200aba3ee439a1694a09,0x127039324448011c3460b14e84880e19995063d21a2e0401612f8284,0x826852846595131694d09021c8304234f8e546118a28242843408080,0x63d22a0a1160212448185235d1a781c00b4a504a458080806a261c2,0x3a4c58202256877a78aab3e0403f8c4480934a88292ae84b40e68581,
     0x20049c0ee0d9a6aa0719302c81412d0e804e54a09381cbb0465910e,0x8f08c1a2e040160e602a528252494f190a61268813002881f5a1160b,0x2e5418f48a828434084a433109267424807002d2ab8a90d1324ec189,0x9a38284160808972a8c332a684a80e4c93b8a7cd19020083a1234386,0x342d29412915383668b89005910b14116023a448250624e077804035,
     0x4e25f2688a4bb212d03931694d0248018b05e784c780040157444807,0x3a6880100248070a116020238e931629d095a1d1b32a448243434080,0x344b48a4cd0a063d6aa7a2d29a120439644842841ca8c3314504b4,0x8a1cd0b0200824544c93b062519630a428434083801694a094844801,0x9d190ca12695282455d09]
  let pick (j : ℕ) := ((packed[j/32]?.getD 0) >>> (7*(j%32))) % 128
  exact certified_patterns 7 30240 52 24 10 rows pick (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) n hn hc

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private lemma lcm_7_class_11 (n : ℕ) (hn : 52 ≤ n) (hc : (n-52)%24 = 11) :
    sumWithLcm 7 n := by
  let rows : Array (ℕ × ℕ × ℕ × ℕ × ℕ × (Fin 7 → ℕ)) :=
    #[(18,45,720,60,0x2000002002,![4,2,3,4,1,3,1]),
     (21,66,360,60,0x20022000022002,![1,3,3,4,6,3,1]),
     (24,87,360,180,0x20000000002,![1,2,5,4,3,3,6]),
     (42,93,720,60,0x20022000022002,![4,12,12,4,6,3,1]),
     (42,117,360,60,0x20020000002002,![6,6,6,12,3,3,6]),
     (42,141,360,60,0x20020000022002,![3,3,6,12,6,6,6]),
     (63,144,720,60,0x22000002002,![12,12,12,12,6,6,3]),
     (63,168,720,60,0x20022000002002,![6,12,12,12,12,6,3]),
     (42,171,2880,120,0x4000000000000000000000004,![1,3,1,16,3,2,16]),
     (21,72,1440,120,0x800,![1,3,4,1,3,8,1]),
     (21,54,720,60,0x2000002002,![4,1,6,4,2,3,1]),
     (18,45,360,60,0x20020000020000,![1,6,2,4,3,1,1]),
     (24,63,360,60,0x22000022000,![1,6,6,4,3,3,1]),
     (42,105,1440,120,0x80000080,![1,8,12,16,1,3,1]),
     (28,83,360,180,0x2002000000000000000000000000002000,![1,2,6,12,3,3,1]),
     (24,87,360,180,0x2000020000000000000000000000000000020000,![1,3,2,4,5,6,3]),
     (28,43,720,60,0x20000020000,![12,6,1,4,3,1,1]),
     (28,67,360,60,0x20000020000,![2,6,10,4,3,1,2]),
     (28,91,360,180,0x20000000020000020020000020000000020000020000,![1,3,2,12,3,6,1]),
     (36,123,360,60,0x2002,![1,1,3,20,2,6,3]),
     (14,41,360,180,0x20000000020000000020000000000,![1,2,2,4,3,1,1]),
     (36,123,360,60,0x20000000020000,![1,3,1,12,15,2,2]),
     (56,143,4320,180,0x800,![9,8,12,9,8,8,2]),
     (42,165,720,180,0x20000000002000020000000000020000000020000,![1,3,4,12,4,6,12]),
     (21,42,1440,360,0x20000000000000000020000000000000000000000000000000000000000020000000000000000020000000000,![3,8,4,1,3,1,1]),
     (21,72,1440,360,0x80000000000000000000000000000080000080000000000000000000000000000080000000000,![1,1,6,3,1,8,1]),
     (21,36,1440,360,0x800000000000000000000000000000000000800000000000000000000000000000800000000000,![6,8,1,1,3,1,1]),
     (28,59,360,180,0x2000000002000000002000002000000000,![6,6,6,4,3,1,2]),
     (21,54,720,60,0x20020000020000,![1,6,4,4,3,2,1]),
     (21,78,360,180,0x20000000000000000000002000020000000020002,![1,3,2,4,2,3,6]),
     (28,115,720,180,0x20000000020000000020000000000,![1,1,3,4,3,12,4]),
     (21,90,2160,180,0x20000000020200000000200000000200002,![1,1,1,4,4,1,9]),
     (63,240,2880,120,0x20000,![1,3,3,1,48,6,1]),
     (42,81,1440,360,0x800080000000000000000000000000000000000000000000000000000000800080000000,![1,24,4,8,1,3,1]),
     (14,41,360,180,0x20020000020000000020000000000000000000020000,![1,3,1,4,2,2,1]),
     (36,147,2520,420,0x2000000000000000000000000000000000000002000000000,![1,1,3,4,14,6,7]),
     (24,39,1440,180,0x22000000002000000002000002000000000,![8,6,3,4,1,1,1]),
     (63,78,1440,120,0x800000800000800000,![24,24,1,8,3,2,1]),
     (36,75,1440,60,0x20020000020000,![4,12,8,4,6,1,1]),
     (36,99,1080,60,0x20020000000000,![1,3,18,4,3,6,1]),
     (36,147,1440,120,0x80000000000,![1,2,6,1,1,24,1]),
     (42,165,1080,180,0x20000020000200022000200002000000000,![1,1,2,12,15,2,9]),
     (42,189,1080,180,0x2000000000000000000022000000022000200000,![1,1,1,12,3,6,18]),
     (28,67,1800,180,0x20000000000000020000000000000000,![5,6,5,4,2,5,1]),
     (42,129,1440,360,0x80000800000000080080000800000000000000000000080000000000,![1,8,12,3,6,8,4]),
     (21,90,1440,360,0x2000000000000000000000000000000000002000000000000000000000000,![1,1,3,1,1,8,6]),
     (28,107,360,60,0x2000002000,![1,1,3,4,10,6,3]),
     (63,204,1440,120,0x2000002000000000,![1,2,30,4,1,24,1]),
     (21,42,1440,180,0x2000000000000000000000000000000,![8,3,1,4,1,3,1]),
     (36,75,1440,120,0x800000800000000000,![1,24,1,1,3,2,4]),
     (42,177,1440,360,0x80000000000000000080000000000080000000000000000000800080000000000000000,![1,1,1,8,6,24,1]),
     (63,306,1440,120,0x80000080000080000000000,![2,1,3,1,8,24,24]),
     (42,81,1440,120,0x800000000000800000,![1,24,2,10,3,1,1]),
     (28,91,1440,360,0x800000000000000000000000000,![1,3,5,8,2,8,1]),
     (56,143,1440,180,0x20000000000000000020000000000020000000000000,![1,24,1,20,1,1,8]),
     (36,123,720,60,0x2000000000,![1,1,12,4,5,12,1]),
     (36,123,720,60,0x20000000000,![1,3,2,12,12,4,2]),
     (21,42,1440,120,0x2000002000000000000000000,![4,8,3,1,1,3,1]),
     (63,168,3600,60,0x20,![10,12,5,12,12,10,2]),
     (36,99,720,60,0x2002,![1,4,12,12,2,3,2]),
     (36,75,1440,120,0x2000000002000002080000080,![4,8,15,4,1,3,1]),
     (21,78,720,180,0x20000020020000020000000020000000000,![1,2,1,4,6,4,3]),
     (63,228,2880,120,0x20000000000000000000,![1,3,5,4,48,1,1]),
     (36,159,2880,120,0x4000004,![1,6,1,1,3,8,16]),
     (36,99,1440,120,0x80000000000000000080000000,![1,8,3,16,4,3,1]),
     (42,57,1440,360,0x800000000000000000000000000000000000,![8,24,3,4,1,1,1]),
     (42,81,1440,360,0x80000000000000000080000000000000000000000000000000000080,![1,24,3,8,4,1,1]),
     (36,123,1440,120,0x800000800000000000000000000,![1,3,1,16,6,8,1]),
     (63,219,2880,120,0x100000100000000000000000000000,![4,3,5,1,48,1,1]),
     (42,165,4320,360,0x200000000000000000000000000000000000000000000,![1,1,1,18,5,8,8]),
     (42,153,1440,360,0x80000000000000000000000000000080000000000000000000000000000000000000000000000,![1,1,6,12,10,8,4]),
     (28,75,4320,360,0x200000000000000000000008000000000000200000000000000000000000000000000000000000000,![1,8,3,9,2,4,1]),
     (28,91,1440,360,0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000,![1,1,10,4,3,8,1]),
     (28,127,2880,360,0x4000000000000000000000000000000,![1,1,5,1,3,1,16]),
     (28,131,2880,360,0x2000000002000000000000000000000000000000000000000,![1,2,1,4,1,3,16]),
     (28,99,4320,360,0x200000000000000000000000000000000000000000000,![1,2,2,9,5,8,1]),
     (84,291,4320,180,0x200000000000000000000000000000000000000000000,![1,1,3,36,40,2,1]),
     (84,411,4320,360,0x80000000000000000000000000000000000000000000000000000000000000000000000,![1,1,1,12,9,24,36]),
     (56,127,1440,180,0x80000000000000000000000000000000000000,![1,24,15,1,6,8,1]),
     (56,159,1080,180,0x200000000000000000000000000000000000000000000,![1,6,5,36,6,1,1]),
     (56,183,2160,180,0x200000000000000000000000000000000000000000000,![1,2,1,36,12,1,3])]
  let packed : Array ℕ := #[0x62cb150014203284c911203c60e023460b14240080e182840608080,0x4e992a4468858d42005203e789113a70014360861a1664601305c28a,0x80d11e240081c5cb408b42553a644b062b161060036a94a8380ca01,0x6cd5a2566c8f81244400a5c88d930c1420362058295e2c6220260605,0x3a2860e36e13a638c8a3716acd0032380aa521460300786240a10594,
     0x780401120cd7137608b80080cf88742ce9c06500b952bc5994400611,0x7e7460916206170a101ad022df150099101244c28406886070cf460b,0x165060063059a83e04c290a281a46cdc5850800a2c24448405c3808d,0x625c284062c62a00f46032805dbc3400ca2583610b145539e244461c,0x80c601011462488880988614203447890b3a7002602e519376c912c,
     0x260b85140c59e2400604065064068e13a68c049111629700361c305,0x7a70194023c6258ec860b244400a5c38d937674e0028b152b342cc8e,0x44049170a101a26d2003d380860116446245c8962a842c2030021529,0x521420b285491120cc60e023460014251280e1828406980a452dc5bc,0x325400d427451376789112071714362c61a0064601544c28a0600b2a,
     0x244481c16f008042959b2443c617001062436e859d380ca0172a578b,0x760a3012444e8a5c2cd952e142035a045be8600622023c605080d11e,0x361c33d382ca1500ae4b3883809852146033e7860b0a100146cd5a13,0x21297224e98b85080c5885401e9c06500c078680194408611162860e,0x206060a1019f020264b8f111012454284068860716746006205c91,
     0x68685998604c170a2818b6c54005080ca13244484a5c3808d842c609,0x60062a523c60328053a64b1d1a216350801480f9e244461c005062a,0x60a460b78880982e142034478900207172d022d0954e9912c54ac584,0x140c01e2408604165062468959b23e049110029722364c305080c601,0x2e462f16646002444e8a5c38db84e98e2428dc5ab3400c8e02a9485,
     0xa101a26c1c33d382c60100446335c4ddbc2e002033e21d0b3a70194,0x28b0911203c60e023461d1424588865c28406b408b7c540264404913,0x842c5154e7891120705943600641663c60130a428a067cb371614200,0x980b9464ddb2443c6170a1060b36a803d380ca017608d00328960d,0x244458a5c00d870c142033e040457e086220260605080d11e242ce9c,
     0x3800a2c54acd0b32380982e1460316786000a101946cd5a384e9a301,0x58aa10b080c00854a5e9c06500b962966b2442c611002860e364dd9d,0xa101a602c14b716f1101245c284068862400f46245a045912129722,0x7e055130a281806ca9485082ca1524448335c3808d8600609443c606,0x16746032805ca95e2cc95003509d144dd9e244461c5c5060b7868019,
     0x62880a85214203447891120705bc02010a566c9140785c004060863a,0x242c6040050624684ddbc8c049113a2970b3654b85080c60116f8600,0x64624244458a5c38d870cf4e0b285402b9cce20e0261485140cf9e,0x6c1c59d380060172446405c893a62e1420316215007a70194023c61a,0x99427c444049150a101a2]
  let pick (j : ℕ) := ((packed[j/32]?.getD 0) >>> (7*(j%32))) % 128
  exact certified_patterns 7 30240 52 24 11 rows pick (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) n hn hc

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private lemma lcm_7_class_12 (n : ℕ) (hn : 52 ≤ n) (hc : (n-52)%24 = 12) :
    sumWithLcm 7 n := by
  let rows : Array (ℕ × ℕ × ℕ × ℕ × ℕ × (Fin 7 → ℕ)) :=
    #[(18,46,360,60,0x2000002002,![3,3,3,4,1,3,1]),
     (21,67,360,60,0x2000002002,![1,2,6,4,2,3,3]),
     (21,91,1080,180,0x20000000020000020000000020000200002,![1,1,1,4,3,2,9]),
     (42,94,360,180,0x20000000002000000000000002,![1,3,30,4,2,1,1]),
     (42,118,720,180,0x20000000002002000000000002002020000000002002,![1,3,12,20,1,3,2]),
     (42,142,720,180,0x2002000000000002002000000000002002,![1,1,3,20,12,3,2]),
     (63,145,1440,120,0x2000002000000000000000002,![1,24,24,1,1,6,6]),
     (14,50,360,180,0x2000000002000000000002000000002000002000,![1,1,1,4,2,3,2]),
     (56,200,1440,90,0x2000000000080000002,![1,8,1,20,1,24,1]),
     (21,73,1440,360,0x80000000000000800000000000000000000080000000000000000000000000000000000000800,![1,3,3,2,3,8,1]),
     (21,55,360,180,0x2000002002000002000002002000002000002002,![2,6,3,4,1,3,2]),
     (21,79,360,180,0x20002000020000020022000022000000022000002002,![1,1,3,4,3,6,3]),
     (42,82,1440,360,0x800000000000000000000000000000000080000000000000000000000000000000000080,![1,24,6,1,8,1,1]),
     (24,88,360,180,0x2000000000000000000000000000020000002000,![1,1,6,4,3,3,6]),
     (21,67,360,180,0x20020000020000000020000000000020020000020000,![1,3,3,4,6,2,2]),
     (28,84,360,180,0x2000000000000000000000000002000,![1,6,1,12,1,6,1]),
     (28,108,360,180,0x2000000000000000000002000000002000002000,![1,3,1,4,10,3,6]),
     (28,132,1800,180,0x2000000000000000000000000000000000002000,![1,1,1,4,3,3,15]),
     (28,44,720,180,0x20000000000000000000000000000000000020000,![12,6,1,4,2,2,1]),
     (28,68,360,180,0x20000020000000020000000000000000000020000,![3,6,3,12,1,2,1]),
     (36,124,360,60,0x2000002000,![1,1,3,12,15,3,1]),
     (14,42,360,180,0x20000000020000000020000000000,![1,1,3,4,3,1,1]),
     (42,94,720,60,0x2000002000,![12,2,12,4,5,6,1]),
     (36,76,720,60,0x20020000020000,![2,12,12,4,3,2,1]),
     (36,124,360,60,0x20000000020000,![1,3,1,12,15,1,3]),
     (56,144,1440,90,0x820000000000000800800,![8,8,12,12,6,8,2]),
     (18,46,720,60,0x20020000020000,![2,3,4,4,3,1,1]),
     (42,94,1440,120,0x20000000000000000000000020000,![1,24,1,1,12,1,2]),
     (42,166,720,60,0x20020000020000,![1,3,1,12,12,1,12]),
     (21,43,1080,180,0x200000000020000000000000000020000000000,![9,1,1,4,3,2,1]),
     (63,157,1080,60,0x2000002002,![1,18,3,36,1,3,1]),
     (42,142,1080,180,0x200000000200000200200000200000000200000,![9,1,1,12,1,9,9]),
     (42,82,1440,120,0x800000000000800000,![1,24,4,5,6,1,1]),
     (28,60,360,180,0x2000000002000000002000002000000000,![6,6,6,4,2,2,2]),
     (21,55,360,60,0x20020000020000,![2,6,1,4,6,1,1]),
     (21,79,720,180,0x20000000000000000000000000020000000020000,![1,3,1,4,2,6,4]),
     (28,68,1080,180,0x20000000000,![9,1,5,4,3,3,3]),
     (28,92,360,180,0x20000000020000020020000000000000020000000000,![1,3,1,12,6,3,2]),
     (28,116,1440,180,0x20000000020000000020000000000,![1,1,1,4,12,1,8]),
     (28,84,1440,90,0x2000000080000000002,![1,8,3,4,3,8,1]),
     (42,136,2880,360,0x10000000,![1,1,6,16,16,1,1]),
     (24,64,360,60,0x20000000000000,![3,3,1,12,3,1,1]),
     (42,82,1440,360,0x80000000000000000000000000000080000000000000000000000080000000,![12,8,8,6,1,6,1]),
     (42,106,1440,120,0x80000000000000000080000000,![3,8,12,10,2,6,1]),
     (14,42,360,180,0x20020000020000000020000000000020000000020000,![1,3,1,4,1,3,1]),
     (56,192,1440,90,0x20000800000,![1,8,12,12,3,8,12]),
     (24,40,1800,180,0x2000000000000000002000000000000000,![10,1,6,4,1,1,1]),
     (24,64,720,180,0x2000000002000002000000000,![1,1,12,4,4,1,1]),
     (36,100,720,60,0x20020000000000,![4,3,1,20,6,1,1]),
     (42,166,1080,180,0x200002002200002000000000,![3,1,6,12,1,1,18]),
     (28,108,720,180,0x2000000000000000002000000000000000,![1,1,3,4,12,1,6]),
     (42,118,360,60,0x20000000000,![1,3,10,20,6,1,1]),
     (42,106,1440,180,0x80000000080000000000000000000080000000000,![4,8,12,8,1,8,1]),
     (42,82,1440,360,0x800000000000000000000000000000800000000000,![12,8,5,8,6,2,1]),
     (28,52,1080,180,0x200000000200000000000000000000,![9,6,3,4,3,2,1]),
     (42,142,720,60,0x20020000000000,![1,3,1,20,12,1,4]),
     (21,43,1440,180,0x2000000002000000000002000000000000002000,![8,2,2,4,1,3,1]),
     (63,241,2880,120,0x20000000000,![1,3,1,5,48,1,4]),
     (42,178,1440,360,0x80000080000000000000000000000000000080000000000000000000000080000000000000000,![6,1,1,1,1,24,8]),
     (84,244,1080,180,0x200000000200000000000000200000000000200000000,![18,1,9,36,1,1,18]),
     (42,58,1440,120,0x800000800000800000,![8,24,4,1,3,1,1]),
     (36,124,1440,120,0x800000000000000000000,![1,3,6,5,12,8,1]),
     (21,43,720,180,0x20020000022000000020000000000000000000000000,![4,6,3,4,2,1,1]),
     (63,229,2880,120,0x20000020000020000000000000,![1,6,1,4,48,1,2]),
     (28,108,1440,360,0x82000000000000000000000000000000,![1,8,1,1,2,3,12]),
     (28,36,1800,180,0x2000000000000000000000000000000000,![15,3,3,4,1,1,1]),
     (36,100,360,60,0x2,![1,1,15,12,3,3,1]),
     (42,118,1440,90,0x800000,![2,8,8,12,3,8,1]),
     (42,94,720,180,0x2000000000000000000000000000000,![6,12,10,4,2,6,2]),
     (42,166,1440,360,0x2000000000000000000000000000000,![1,1,8,5,2,24,1]),
     (42,130,1440,90,0x20000800800,![1,8,8,4,12,8,1]),
     (72,184,1080,60,0x200000200200000,![18,1,6,36,1,1,9]),
     (63,307,1440,120,0x80000000000000000000000,![1,1,3,4,6,24,24]),
     (63,142,2880,120,0x400000000000000000000000400000,![1,3,48,6,1,3,1]),
     (28,68,1800,180,0x20000000000000000000000,![1,15,1,4,1,1,5]),
     (36,160,2880,120,0x4000000000000000000000004,![1,3,1,2,12,1,16]),
     (42,202,7200,360,0x80000000000000000000000000000000000000000000000000000,![1,1,1,1,4,24,10]),
     (42,82,7200,360,0x800000000000000000000000000000000000000000000000000000,![5,24,1,1,4,5,2]),
     (36,52,3600,60,0x20000,![20,3,1,4,6,1,1]),
     (42,190,1440,360,0x20000000000000000000000000000000000000000000000000000000000000000000000,![1,1,3,1,6,24,6]),
     (48,160,1440,90,0x20000000000,![1,8,8,12,3,8,8]),
     (84,292,4320,180,0x200000000000000000000000000000000000000000000,![1,1,3,36,40,1,2]),
     (56,216,1080,540,0x20000000000000000000000000000000000000000000000000000000000000000000000000,![1,1,1,12,30,9,2])]
  let packed : Array ℕ := #[0x3668c98005c2162a50393244480f1c3460b14240080e182840608080,0x605d7ae5ab0d2b54014a84e992a44688015423501f347810e3a7058a,0x8d96260e005a2209c09a6a618175821a1c34cd900421d88b4458a81,0x7a1d03c76e810e4a4c00a72b148762142034e05c313e68f2c0074e37,0x1635927430580b4500a940efcf80123c73e382c53600992b10a10d15,
     0x4e04013244482c84ace00660c1080e694a260540b8627cd1e5801293,0x543450934203c50a122270269f98005d60e4a71bc336b0c870c3511a,0x345508040f24470439f1c16297ac3250d050800ac60e4c911203c034,0x6871bb36469087002d1162a05f3f3e004ac32ac61a14618174a905a2,0x80c101012a4ae5ab073e38dc236589839a468801702e149476e9608,
     0x1c5ce0b14d8d264a002842c5630740f181796392931628480421c305,0x1688b1502e26c9983561a4a4c00a649d0c1848d1002b183c73e6948f,0x580149c6e10dac321c00b4435381344c91120b0cab3869998005c3b1,0x621421a2a60393244480f1cf950014e56080ec4284065c0ae6250d1e,0x3cb00179c2d4944e992a41688815421d01f002578e7c7058a3600c9d,
     0xe185a2349c08018f1dba582279c00cc182421cd234458a8170c4f9a,0x84e81004a4c58a1269487605c2444e04d3f3e016ac1c34e3786d9617,0x430430b4468a98005e748803c73e382c536583529a0a100158c1d03c,0x244482c605ce2e6650d080e014a22c540be7e7c00958352933429927,0x203860a1018202028c9774160e4a7180436b0c87348d1004e05c13,
     0x407cd1e0438e9c1628d9a32600170858a940e4c911203c747182c509,0x640108762351162a0581793496ac34ad50014a13a64a911a20055087,0x7034f9a3cb001d38dc236589838016888270269498605d6086870d33,0x14d80264a34284345578740f1dba04392930029cac421d885080d381,0x2e189f34796004a4c58a649d0c1602d12e2a503bf3e0148f1cf8e0b,
     0x6f0cdac321c30b4469381004c91120b212b3801983042039a4689815,0x2b18393244480f00d150b1424d080f14284889c09a7e60017583949c,0x1869498605d2a41688d15420103c903410e7c7058a36b0c943414200,0x5c0b86a51dba5821a1c6e3591a421c00b4458a817cfcf8012b0cab,0x4a4c58a12014870c14203040404a92356ac1cf8e3708d96260e691a2,
     0x4400ac60f40f9a3c3c717382c53634992800a10b158c1d03c605d78e,0x32ace1a66600170ec54a22c540b89b26647586929300299274306123,0xa1019702e189434796004a71b8436b0c87002d12e4e04d13244482c,0x9639f1c1628d8032758850868a980e4c911203c73e540053958343b1,0x348d1162a05c313e68f2c005e70b14513a64a905a22055087407c009,
     0x5ab074738de1b6585c3ae1688d2702014bc76e96089e700330635087,0x4a68284005578740f213a0401293162849a421d817091138134fcf80,0x2562e4a4cd0a649d0c10c2d11a2a600179d2148f1cf8e0b14d9626,0x321cd234401381703491120b181738dd99434203801688b1502f9f9f,0xa325dc7583949c6010dac]
  let pick (j : ℕ) := ((packed[j/32]?.getD 0) >>> (7*(j%32))) % 128
  exact certified_patterns 7 30240 52 24 12 rows pick (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) n hn hc

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private lemma lcm_7_class_13 (n : ℕ) (hn : 52 ≤ n) (hc : (n-52)%24 = 13) :
    sumWithLcm 7 n := by
  let rows : Array (ℕ × ℕ × ℕ × ℕ × ℕ × (Fin 7 → ℕ)) :=
    #[(18,47,720,60,0x2000002002,![2,4,3,4,1,3,1]),
     (21,68,360,180,0x2000000002000002002,![1,1,1,12,2,3,1]),
     (28,85,360,180,0x2000000000000002000000000000000002,![1,3,3,12,6,2,1]),
     (36,101,720,60,0x2002,![1,4,6,20,1,3,1]),
     (36,125,720,60,0x2000002002,![1,1,12,4,4,12,2]),
     (42,143,720,60,0x2002,![1,1,6,20,1,12,1]),
     (42,167,720,60,0x2000002002,![1,1,6,12,4,6,12]),
     (42,191,1440,120,0x2000000002000002000000002,![1,1,3,4,1,24,8]),
     (42,215,1800,180,0x2000000000000000002,![1,2,1,4,1,3,30]),
     (21,74,1440,360,0x80000000000000800000000000000000000080000000000000000000000000000000000000800,![1,3,3,1,4,8,1]),
     (21,56,360,180,0x22000002002000000000002002020000000022002,![2,3,6,4,2,3,1]),
     (18,47,360,60,0x20020000020000,![3,3,2,4,3,2,1]),
     (24,65,360,180,0x2000000000000000000000000000000000002000,![1,6,6,4,2,3,2]),
     (21,44,360,180,0x20020000002000020020000022000020020000020000,![6,3,3,4,3,1,1]),
     (21,68,360,180,0x20000002000020022000000002020020000020000,![1,3,3,4,6,1,3]),
     (24,41,720,180,0x20000020000000000000000000020000000020000,![4,12,1,4,1,1,1]),
     (28,109,360,180,0x2000000000000000000002000000002000002000,![1,3,2,4,6,6,6]),
     (24,89,360,180,0x20000000000000022000000020000020000,![1,3,1,4,6,6,3]),
     (28,45,720,180,0x20000000000000000000000000000000000020000,![6,12,3,4,1,1,1]),
     (28,69,360,180,0x20020000000000000020000000000020000000020000,![1,6,6,12,1,1,1]),
     (28,93,360,60,0x20020000020000,![1,3,6,4,6,6,2]),
     (14,43,360,180,0x20000000020000000020000000000,![2,1,1,4,3,2,1]),
     (42,95,720,180,0x2000000002000000000000000000000000002000,![6,6,12,12,2,3,1]),
     (36,53,720,60,0x20000020000,![12,12,3,4,3,1,1]),
     (36,125,720,60,0x20020000020000,![1,3,1,12,12,6,1]),
     (36,149,1080,60,0x20020000020000,![1,3,1,4,6,18,3]),
     (42,95,720,180,0x20020000000000020022000020002020022000020002,![1,12,12,12,3,1,1]),
     (42,119,360,180,0x22000020002000020000000000000000000020002,![2,6,10,12,6,3,3]),
     (21,80,360,180,0x20022000020000020020000022000020022000020002,![1,3,1,4,3,3,6]),
     (42,167,720,180,0x20000000020000020000000020000020000,![1,3,4,4,12,12,6]),
     (24,65,360,180,0x20000022000000022000022000000022000020000,![1,6,6,4,3,1,3]),
     (63,158,2160,60,0x2000002000,![9,12,12,12,5,12,1]),
     (63,206,2160,60,0x2000002002,![1,1,12,36,1,3,9]),
     (56,145,1440,60,0x20000000020000,![1,24,1,4,24,1,1]),
     (28,69,1440,360,0x800000000000000000800000000000000000000000000000000000020000000000,![1,8,4,10,3,1,1]),
     (28,117,720,180,0x20000000020000000020000000000,![1,1,1,4,6,12,3]),
     (21,92,1080,180,0x200000000000002,![1,1,1,4,2,3,9]),
     (35,90,1800,36,0x2000002,![10,5,3,4,3,5,5]),
     (36,77,720,60,0x2000002002,![2,12,12,4,2,3,1]),
     (36,149,720,60,0x2000002002,![1,1,3,12,1,6,12]),
     (24,41,1440,180,0x2000000002000000002000000000000000,![6,8,3,4,1,1,1]),
     (21,56,720,180,0x20020000020000000020000000000,![4,1,4,4,6,1,1]),
     (28,61,720,180,0x2000000000000000002000000000000000,![1,12,6,4,1,3,1]),
     (14,43,360,180,0x20020000020000000020000000000020000000020000,![1,3,1,4,1,2,2]),
     (42,179,1440,120,0x80000080000080000000000,![1,1,3,8,1,24,4]),
     (36,101,720,60,0x20020000000000,![1,3,12,12,3,4,1]),
     (42,119,720,180,0x20000000002000000000000002002020000000000000,![1,3,12,20,1,2,3]),
     (63,230,1440,60,0x2000002000,![1,6,12,12,8,12,12]),
     (21,44,1080,180,0x2200000002200000000000000000000000002000,![9,1,1,4,2,3,1]),
     (72,233,1080,60,0x200200000,![9,6,1,36,1,1,18]),
     (28,85,1440,360,0x80000000000000000080000000000000000000000,![1,2,12,3,1,8,1]),
     (21,92,1800,180,0x20000000020000020000000020000000000,![1,1,1,4,3,1,10]),
     (42,203,1440,360,0x80000000000000000080000000000000000000000000000000000080000000000000000,![1,2,1,1,1,24,12]),
     (42,59,1440,360,0x800000000000000000000000000000000000000000000000000000800000000000000000,![8,24,1,6,1,1,1]),
     (42,83,1440,360,0x800000000000000000000000000000000000000000000000000000800000000000000000,![1,24,1,12,1,1,2]),
     (28,93,1440,360,0x800000000000000000000000000000800000000000000000000000000,![1,3,2,12,1,8,1]),
     (63,197,2880,120,0x10000000000000,![1,1,30,2,16,12,1]),
     (63,206,2160,60,0x20020000020000,![1,6,1,36,6,12,1]),
     (56,249,2160,540,0x2000000000000000,![1,1,1,4,12,36,1]),
     (56,97,1440,180,0x800000000800000000000000000,![12,24,8,1,2,8,1]),
     (42,173,2880,360,0x4000000000000000000000000000000000004000000000000000000000000,![1,3,1,16,1,4,16]),
     (42,71,1440,360,0x20000000000000000000000000,![1,24,10,4,1,1,1]),
     (56,217,1440,180,0x20000000020000000000000000000,![1,1,1,12,30,8,3]),
     (36,77,720,60,0x20000020000,![2,12,12,4,3,1,2]),
     (24,41,720,180,0x2000000000000000000000000000002000000000,![12,2,1,4,1,3,1]),
     (63,194,1080,60,0x200200000,![9,1,1,36,6,1,9]),
     (28,133,2880,360,0x2000000000000000000000000000000000000000000000000,![1,1,1,5,1,3,16]),
     (63,221,2880,120,0x100000100000000000000000000000,![3,3,6,1,48,1,1]),
     (63,245,2880,120,0x100000100000000000000000000000,![1,3,3,1,48,1,6]),
     (42,143,720,180,0x20020000020000020000000000000020000000000000,![1,3,6,12,12,4,4]),
     (28,93,1800,180,0x20000000000000020000000000000000,![5,3,1,4,2,10,3]),
     (28,61,1440,360,0x2000000000000000000000080000000000000000000000000000080000000000000000000000000000000,![6,8,5,1,1,6,1]),
     (63,167,2880,120,0x400000000000000000000000000000,![1,1,48,1,1,3,8]),
     (56,201,1440,60,0x80000080,![1,8,15,1,1,24,6]),
     (28,109,1080,180,0x2000000000000000000000000000000000,![1,1,6,4,5,2,9]),
     (42,107,1440,360,0x80000000000000000000000000000000000000000000000000000000,![2,8,12,8,10,1,1]),
     (28,93,1440,360,0x800000000000000000000000000000000000000000000000000000000000000000000000000800000000000,![1,8,3,1,3,8,4]),
     (63,170,1080,60,0x20020000000000,![1,3,18,36,3,1,1]),
     (36,149,1440,120,0x800000000000000000000000000,![1,3,2,2,12,8,8]),
     (63,146,3600,60,0x2000000000,![12,10,12,12,10,6,1]),
     (63,143,2880,120,0x400000000000000000000000000000,![2,4,48,1,1,6,1]),
     (63,242,2880,120,0x20000,![1,3,1,3,48,6,1]),
     (42,131,1440,360,0x80000000000000000000000000000000000000,![1,8,3,20,1,1,8]),
     (42,95,2160,180,0x200000000000000000000000000000,![9,12,1,12,1,1,6])]
  let packed : Array ℕ := #[0x342cc980014b962a10a13244480f1c3460b14240080e182840608080,0x284cba84e105a64a0050f488ca2238280154244f20167cf0e1a74e1b,0x5c101a32800e29200870b32616ac5644f1d1644f00541c31c5268a98,0x42ddb3568b198b284c00a2ead384061571a64c582f402cf2b1c34f28,0x3828602546169c2ee8a841699c8012e070d3a7050f008ca280ab8595,
     0x6404a1324f88040698e803669ebc0e2ce0a5a540b076805ac5600a0f,0x447050917043c00a6cb021c2cc9800fcb8e284c1a63444f0f4a7060b,0x1654f0076c624366386985afcba84e105855c00a8f284c94220cc00d,0x8cc629b342d5070070f162a38a1372004ab42dd28b14616a32844e29,0x364520f0120f2886ac58d451571a568ca0b38280022ec138406995c7,
     0x1c34e9c36685a3280028f2c5464032616bf2e38a131628480421c305,0x38101950234f0f68b060b289400a940950406705002b2632f402cc98,0x5638a138ab8d2b833001c5244f0e164c94020ae3cb3a2cc9800fcb86,0xc1570b2a60a1324448331644f0014c55bc9a182ae5a08bb04e105a6,0x326003f2e70504068ca2238c4815422cf390024f0e1a10e0a3400430,
     0x2894e0416080806cd5a2c5644f0f006cf28541c59c1468a81284d00b,0x699980284ce0a122e0985a14d9664385ce7200f0f1c3464532616a3,0x54c279c522ca9800fcbc44e1070d3a44f0f568ca0b0ab801542dd384,0x24f88185afcba84e105a60e00e0f2c5470d76e40095644a251628f02,0x1243a80a101820202450890d58b284d6ae3444f4d167050064c4a13,
     0x768059f663869d386cd0b32600052e58a84284c94220c470d442c509,0x340150f0c706402a60a132ef9384169928015452232844e0a0054f28,0x60bc60b3eac70d4515704068ca0038a48021c2cc985ab15c78c745ce,0x146802328442ae1654f406cd5a2c662ca130028bab4e101855c44f0f,0x244f20164558028c4e0a94095185a70ba82a105a6720048f1c34e9c,
     0x698d2b42c529c522cf01284c92820101a63a00d9a7af038b3829695,0x2b24a13244480f0034f1c14245c10e1829b2c0870b326003f2e38a13,0x4a2c5185a8ca2238a45954200f0f890c60e1a616bf2ead3841615700,0x8bb04e101a65644f0f8a6c60b541c01c3658a8e284dc8012ae94c,0x284c58a120040f0c14d9a4804048a044f2b1634f455c695a3282ce0a,
     0x1400ac78cbd00b326070d3a70f1a1644a000ac4b1542dcc985afcb8e,0x432ce8b326003f2e18e04065408d76c5a2c562ca250028f02541019c,0xab96822ec1384169958e284e2ae344608f00714a8643859324f882b,0x70386843828d0010c03055c2ca98284c94220cc5ce440050f5724640,0x16705402a04a13402cc9800fcb9c14101a32844e0f205460b76e4009,
     0xa6ac70d4514c985a8ca2838105820201b0f68b15c78c7401b3445507,0x282c2ae0054f284e101a66600a13382848b82616853644f0e1644f00,0x255a8289458a94095309e7148b2a6003f2f113841c34ec536c55a3,0x433459c1400f0f284c64020616bf2f153841698380386cb151c34f0f,0x9142243562ca135ab8d2b]
  let pick (j : ℕ) := ((packed[j/32]?.getD 0) >>> (7*(j%32))) % 128
  exact certified_patterns 7 30240 52 24 13 rows pick (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) n hn hc

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private lemma lcm_7_class_14 (n : ℕ) (hn : 52 ≤ n) (hc : (n-52)%24 = 14) :
    sumWithLcm 7 n := by
  let rows : Array (ℕ × ℕ × ℕ × ℕ × ℕ × (Fin 7 → ℕ)) :=
    #[(18,48,1800,60,0x2000002002,![1,5,3,4,1,3,1]),
     (21,69,360,60,0x2000002002,![1,1,6,4,2,6,1]),
     (21,93,2160,180,0x200000000200002,![1,1,1,4,1,4,9]),
     (42,96,720,60,0x20022000022002,![4,12,12,4,3,6,1]),
     (42,120,360,60,0x20020000002002,![6,6,3,12,6,6,3]),
     (42,144,720,180,0x2000000002000000000000000000002000000002,![1,2,10,12,2,12,3]),
     (42,168,720,180,0x20000000020000020020000022000000022000000002,![1,1,3,12,12,1,12]),
     (14,52,360,180,0x2000000000002000000002000002000,![1,1,1,4,1,3,3]),
     (28,34,2880,360,0x100,![16,3,2,4,1,1,1]),
     (14,44,360,180,0x20020000020000000020000000000020000000020000,![1,3,1,4,1,1,3]),
     (84,222,2880,120,0x2000000000000000002,![1,6,48,1,24,3,1]),
     (21,57,720,60,0x2000002002,![1,4,6,4,2,3,1]),
     (18,48,360,60,0x20020000020000,![1,6,1,4,3,2,1]),
     (42,84,1440,120,0x800000800080800080,![1,24,6,1,6,3,1]),
     (21,45,360,180,0x20020000020000000020000000000020000000020000,![2,6,6,4,1,1,1]),
     (21,69,720,60,0x20020000020000,![1,3,2,4,6,4,1]),
     (28,86,720,60,0x2002,![1,1,6,12,4,3,1]),
     (24,66,360,60,0x20000020000,![2,3,2,12,3,1,1]),
     (28,134,2880,360,0x2000000002000000000000000000000000000000000002000,![1,1,1,4,2,3,16]),
     (28,46,720,60,0x20020000020000,![12,3,4,4,3,1,1]),
     (28,70,360,180,0x20000020000000020000000000000000000020000,![1,3,15,4,1,3,1]),
     (28,118,720,60,0x20020000020000,![1,3,1,4,6,1,12]),
     (14,44,360,180,0x20000000020000000020000000000,![1,2,1,4,3,2,1]),
     (36,78,720,60,0x20000020000,![3,12,10,4,3,2,2]),
     (36,126,1440,60,0x20020000020000,![1,3,2,4,24,1,1]),
     (42,216,1800,180,0x2000000000000002000,![1,1,2,4,1,3,30]),
     (21,81,360,180,0x20000000002000000022000000002,![1,1,1,4,6,6,2]),
     (42,168,1080,180,0x20000000000000000000000000020000000020000,![1,3,6,12,1,1,18]),
     (21,45,1440,360,0x20000000000000000000000000000000000020000000000000000020000000000,![2,8,4,2,3,1,1]),
     (24,66,720,60,0x2000000002,![1,1,12,4,2,3,1]),
     (24,90,360,180,0x2000000000000000000002000000022000002000,![1,2,2,4,6,6,3]),
     (63,207,1440,60,0x2000,![1,1,24,4,20,12,1]),
     (28,62,720,180,0x2000000002000000002000002000000000,![1,12,6,4,1,2,2]),
     (28,110,360,180,0x2000002002000002000002000000002000002000,![1,2,3,4,6,6,6]),
     (21,57,360,60,0x20020000020000,![1,6,2,4,6,1,1]),
     (28,70,1080,180,0x20000000000,![1,9,1,12,3,1,1]),
     (28,94,360,180,0x20000020000000000000000020000000000,![1,1,3,12,6,3,2]),
     (24,42,1440,180,0x20000002000000022000000002020002000000000,![8,3,6,4,1,1,1]),
     (28,94,1440,360,0x800000000000000000000800000800000000000000000000000000000000000000800000800000,![1,8,2,2,3,8,4]),
     (36,150,1800,60,0x2000000000,![1,2,3,4,10,6,10]),
     (36,102,720,60,0x20020000002002,![1,3,12,12,3,3,2]),
     (42,132,1440,360,0x80000000000000000000000000000080000000000,![1,1,12,15,4,8,1]),
     (21,75,1440,360,0x80000000000000000000000000000080000080000000000000000080000000000000000000000,![1,1,3,6,1,8,1]),
     (35,115,1800,36,0x2000000,![5,5,3,4,3,10,5]),
     (56,130,1440,90,0x2000080000000000,![12,8,12,12,1,8,3]),
     (56,266,2160,180,0x20000000000,![1,1,10,4,3,1,36]),
     (21,45,720,180,0x2000000002000000000002000000000000002000,![6,4,2,4,1,3,1]),
     (28,86,1440,360,0x80000000000000000080000000000000000000000,![1,2,12,2,2,8,1]),
     (42,144,720,180,0x22000000000000002002000000000000000,![1,3,12,12,1,1,12]),
     (42,180,1440,360,0x80000080000000000000000080000000000000000000000000000000000080000000000000000,![1,1,8,1,1,24,6]),
     (42,204,1440,360,0x80000000000000000080000000000000000000000000000000000080000000000000000,![1,1,2,1,1,24,12]),
     (42,60,1440,360,0x800000800000000000000000000000000000000000000000000000800000000000000000,![6,24,6,3,1,1,1]),
     (56,146,1440,180,0x20000000000000,![1,3,24,20,6,1,1]),
     (24,90,1080,180,0x22000000002000000000000000000000000,![1,1,3,4,5,9,1]),
     (21,63,1440,360,0x800000000000000000000000000000800000800000000000000000000000000000800000000000,![1,8,1,1,3,4,3]),
     (36,126,720,60,0x2000002000,![1,1,6,4,20,3,1]),
     (36,174,2880,120,0x2000000000000000000000000,![1,1,3,1,2,12,16]),
     (35,95,1800,36,0x20000020,![5,10,3,4,3,5,5]),
     (21,81,720,180,0x20000000000000020000000000020000000020000,![1,3,1,4,2,4,6]),
     (56,202,1440,90,0x2000000000000000000,![3,8,3,12,10,8,12]),
     (63,213,1440,120,0x80000000000000000,![1,2,30,1,1,24,4]),
     (63,147,2880,120,0x2000000000000000000,![1,3,48,1,6,3,1]),
     (42,126,2880,360,0x4000000000000000000000000000000000000000000000000000400000000000000000000000000000,![1,1,16,8,12,3,1]),
     (21,33,2160,180,0x200000000200000000002000000000000000000,![9,4,1,4,1,1,1]),
     (84,282,2880,120,0x100000100000000000000000,![1,3,24,1,48,6,1]),
     (63,222,2880,120,0x100000100000000000000000000000,![1,6,5,1,48,1,1]),
     (63,246,2880,120,0x100000100000000000000000000000,![1,3,1,1,48,8,1]),
     (36,54,1440,120,0x800000800000,![4,24,2,1,3,1,1]),
     (42,132,1440,120,0x80000000000000000080000000,![1,8,3,16,1,12,1]),
     (42,144,1440,120,0x20000000000,![1,3,10,5,12,8,3]),
     (60,174,3600,36,0x20,![5,10,12,12,6,10,5]),
     (42,132,1440,120,0x800000000000000000000,![1,12,1,6,12,8,2]),
     (42,108,1440,360,0x80000000000000000000000000000000000000000000000000000000,![4,8,12,6,3,8,1]),
     (42,48,1440,360,0x20000000000000000000000000000020000000000000000000000000000000000000000000000000000000000,![12,24,1,1,2,1,1]),
     (42,168,1440,120,0x2,![1,3,6,1,6,24,1]),
     (36,126,1800,60,0x2,![1,10,3,4,2,6,10]),
     (36,102,1440,120,0x80000000000000000080000000,![1,8,3,16,1,6,1]),
     (63,144,2880,120,0x400000000000000000000000000000,![1,4,48,1,5,3,1]),
     (84,294,4320,180,0x200000000000000000000000000000000000000000000,![1,1,2,36,40,3,1]),
     (36,150,1440,120,0x800000000000000000000,![1,3,1,3,12,8,8]),
     (42,192,1440,360,0x20000000000,![1,1,1,3,6,24,6]),
     (42,96,2160,180,0x200000000000000000000000000000,![9,1,12,12,6,1,1])]
  let packed : Array ℕ := #[0x630c98005c2032c5439426488901e3868c16284880e182840608080,0x505c9a54e246261a005a504552232689096401c89f1878e8f386cd0b,0x80c49556009a2424008c1a6142a12a48861810180401c305440cb01,0x681c6b364c4e8c1c5098b422500750c02035e0572d58308891e70ea5,0x342d090406141744e0b3718d9600424078e0cd488312552062610616,
     0x5e04014264908950f0300080c13b0e31d2206580ae6ce462a1254894,0x1a688bf18783a50a101900231f18005c48f1c1898406248ab7a6910c,0x18590071b0e141803c706602c1894edc630080cb150e50992424079c,0x8c6e284063088700151032c054362601509889868c1661415488c8a2,0x80c88100d5625822460e0ce42031254e8c268909702b86b750fc4a9,
     0x1e70d9a160c61548008840658e871a61417803c714182d089401c305,0xa8819602b88b9647848c485098b420902650e91002d1c3b65831098,0x123ce25261018992ac03a447888118509a542262480c30203005c386,0xcc020c2c5439426488901838680170c4880f29804065c0a54edc63f,0x54240171a685b75055223268909640308a500a8e8f1c1940b0624ca6,
     0x56f4d2218400801acd93112d48860010182401c63a440cb015cd898c,0x50c4e8f3850d0b423100750142035e0462d58008891e38339080c495,0x410df1a4430b180e5d64242dc78e0cc0883127920c2610196681c6cb,0x2649089505cea5080c63b0e002a206580cc6ce402a1278894182d0a5,0x12d43860a10182020274d850448c1c1898406248ab18791005e05714,
     0x1a7c64f803ce1b342c18c3260017080cb150e50992424078e1a308a5,0x6008870c791032c0541726e138918986801628115488c8a24259007,0x5c7960c7e2479c36e42031254e802689090023069850a84a9a018604,0x160c49548788841858e871b0d9318030714262d089401d430080c881,0x2b88b918784954850d0b4241018505d1252cdc63658010a51e3834c,
     0x26101898cade9a443088100509a5422543c0c0020304ec38c7488196,0x2c5439426488901e7069a16fc6080f28284064008c7c60017123c706,0x1a3059850552233488616401c8a58478e8f1c1980b06253b718c0203,0x425c0ae1add43f12a489b8a1018c401c005440cb0150d89805426226,0x1c5060b42250070c14203040402d58788891838325080c49556309a2,
     0x4400b470ed960c426079c366888318792002610196681c698505ce8f,0x892030c080c0170e182a206580ae8ce59311230894262d082412d43a,0x601019702b93b718fc48f386c98406248ab00e91255e046142649089,0x803c706502c18932983300830b150e50992424060e1a008a512783ca,0x18791032c057362631509005c69a16dd415488c8a2425900c1acc02a,
     0xa22478e0ce42031254ea5348861002006a564c44cc78180040678887,0x48308840658e871b2d431803ce14342d08c401d405080c8811879600,0xa8495485060b42410267c6910c2c6039759090b71e38330160c495,0x92ac63a44008815c509cc422541736e020318ec3800a8819602d48b9,0x9d3614112307062610189]
  let pick (j : ℕ) := ((packed[j/32]?.getD 0) >>> (7*(j%32))) % 128
  exact certified_patterns 7 30240 52 24 14 rows pick (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) n hn hc

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private lemma lcm_7_class_15 (n : ℕ) (hn : 52 ≤ n) (hc : (n-52)%24 = 15) :
    sumWithLcm 7 n := by
  let rows : Array (ℕ × ℕ × ℕ × ℕ × ℕ × (Fin 7 → ℕ)) :=
    #[(18,49,360,60,0x2000002002,![3,2,3,4,2,3,1]),
     (36,55,720,60,0x2000002002,![12,12,3,4,1,3,1]),
     (28,87,360,60,0x2000002002,![1,2,6,12,1,3,3]),
     (36,103,720,60,0x2002,![1,3,12,12,1,6,1]),
     (42,121,720,180,0x20000000000002000020000002000020000000002002,![1,6,12,12,4,3,4]),
     (42,145,720,180,0x20020000000000020002000002000020000000000002,![1,3,6,12,12,2,6]),
     (42,169,720,180,0x2020000000022000000022000020002,![1,3,2,12,6,6,12]),
     (24,67,1440,180,0x80000080000000000000000000000000000080,![2,8,3,1,1,8,1]),
     (28,63,1440,120,0x80,![1,8,12,2,1,3,1]),
     (72,235,2160,60,0x2002,![1,1,12,36,9,12,1]),
     (21,58,720,180,0x2000000002000000000002000000002000002002,![4,4,1,4,1,6,1]),
     (18,49,360,60,0x20020000020000,![1,6,1,4,3,1,2]),
     (42,85,1440,120,0x80000080,![8,8,12,8,2,3,1]),
     (21,46,360,180,0x20022000022002000020000002000000000000022000,![6,3,3,4,1,3,1]),
     (21,70,360,180,0x22000000002000020000002000020022000022000,![1,3,2,4,6,3,2]),
     (28,111,720,180,0x2000000002000000000000000000000000002000,![1,1,1,4,12,6,3]),
     (56,107,1440,180,0x80,![6,24,15,1,1,8,1]),
     (21,82,1080,180,0x20000000000000000000000000220000000200000,![1,3,2,4,1,1,9]),
     (36,79,720,60,0x2000002002,![2,12,12,4,1,3,2]),
     (28,95,360,180,0x20000000020000020020000000000000000000020000,![1,3,1,12,3,6,2]),
     (36,127,720,60,0x2000002000,![1,1,3,12,12,6,1]),
     (14,45,360,180,0x20000000020000020020000020000000020000000000,![1,1,2,4,3,2,1]),
     (42,97,720,180,0x20002000000002000002000000002020002000002002,![1,12,12,12,1,3,1]),
     (36,79,720,60,0x20020000020000,![3,12,4,12,3,1,1]),
     (36,127,720,60,0x20020000020000,![1,3,1,12,12,4,3]),
     (36,151,1440,60,0x20000020000,![1,3,2,4,6,12,8]),
     (21,34,1800,180,0x2000000002000002002000002000000002,![10,1,3,4,1,1,1]),
     (21,82,360,180,0x20002000020000020022000022000000022000000002,![1,1,3,4,3,3,6]),
     (21,46,1440,360,0x20000000000,![1,8,6,1,3,1,1]),
     (24,67,360,180,0x2000000002000002000000000,![1,6,6,4,1,3,3]),
     (24,91,360,180,0x2000022000000002000022000000002000002000,![1,1,3,4,6,6,3]),
     (63,208,1080,60,0x2000002002,![1,1,3,36,18,3,1]),
     (42,85,1440,120,0x800000800000800000,![1,24,1,8,6,1,1]),
     (28,39,720,180,0x2000002000000000,![12,6,3,4,1,1,1]),
     (28,63,720,180,0x2000000002000000002000002000000000,![1,12,6,4,1,1,3]),
     (28,71,360,180,0x20000020000000020000000000000020000020000,![1,6,10,4,3,3,1]),
     (63,172,3600,60,0x20020000020000,![10,12,4,12,12,10,3]),
     (28,119,720,180,0x20000000020000000000,![1,2,2,4,6,1,12]),
     (28,87,1440,360,0x80000000000000000080000000000080000000080000080000000000000000080000000000080000000080,![1,8,3,1,6,8,1]),
     (24,43,720,180,0x20000020000000020000000000020000000020000,![3,12,2,4,1,1,1]),
     (21,58,360,180,0x20020000022000020022000020002000020000000000,![1,6,3,4,3,2,2]),
     (36,151,2160,60,0x2000000000,![1,1,3,4,9,12,6]),
     (63,184,1080,60,0x200000200200000,![9,1,6,36,1,1,9]),
     (42,97,360,60,0x20000000000,![6,6,10,12,6,1,1]),
     (42,109,1440,360,0x800000000080000000000000000000000000000080000000000,![1,12,12,5,3,8,1]),
     (36,103,360,60,0x20020000000000,![1,3,6,20,3,2,1]),
     (21,70,360,180,0x2000000002000000002000000000000000,![1,1,6,4,3,3,3]),
     (21,34,1080,180,0x20000000000000200020000000000000000000000000,![9,3,2,4,1,1,1]),
     (36,151,1440,120,0x80000080000000000,![1,2,3,3,2,24,1]),
     (21,94,1440,360,0x20000000000000000000000000000000000020000000000000000000000000000000000,![1,1,1,1,3,8,6]),
     (42,181,1440,360,0x80000000000000000000000000000000000000000000000000000080000000000000000,![1,1,1,8,4,24,3]),
     (42,205,1440,360,0x80000000000000000000000000000000000000000000000000000080000000000000000,![1,1,1,2,1,24,12]),
     (42,61,1440,120,0x800000000000000000,![8,24,1,4,3,1,1]),
     (42,109,1440,120,0x800000000000000000,![1,24,1,1,3,4,8]),
     (36,151,1440,120,0x800000000000000000000000000,![1,3,2,2,3,24,1]),
     (35,120,1800,36,0x20,![5,5,3,4,3,5,10]),
     (42,193,1440,360,0x20000000000000002000000000000000000000000000002000000000000000000000000,![1,1,3,2,3,24,8]),
     (63,196,3600,60,0x20,![10,6,10,12,3,10,12]),
     (42,73,720,60,0x20020000020000,![12,12,1,12,3,1,1]),
     (56,219,1800,180,0x20000000000000000000,![1,1,1,12,30,6,5]),
     (63,148,3600,60,0x2000002000,![10,12,12,12,10,6,1]),
     (42,91,2880,360,0x10000000000000000000000010000000000000000000000000000000000010000000000000000000000000000,![16,1,1,16,1,6,1]),
     (28,71,360,180,0x20000000000000000000000000000000000000000000,![2,6,3,12,3,1,1]),
     (42,145,1440,120,0x2000000000000000002,![1,8,6,3,8,12,4]),
     (36,115,2880,120,0x10000000,![1,6,3,6,16,3,1]),
     (28,135,2880,360,0x2000000000000000000000000000000000002000000000000000000000000000000000000000000000000,![1,1,1,3,3,3,16]),
     (28,47,720,180,0x20000000000000000000000000000000000020000,![6,12,2,4,2,1,1]),
     (36,55,1440,120,0x800000800000020000,![4,24,1,2,3,1,1]),
     (63,172,2160,60,0x2000002002,![1,12,6,36,1,6,1]),
     (28,95,1440,360,0x800000800000000000000000000000000000000000000000000000000,![1,1,6,8,3,8,1]),
     (42,133,1440,360,0x80000000000000080080000000000000000000000000000000000000,![1,8,12,3,4,8,6]),
     (21,76,1440,360,0x80000000000000000000000000000000000080000000000000000000000000000080000000000,![1,1,6,1,2,8,2]),
     (63,223,2880,120,0x100000000000000000000000000000,![1,6,4,2,48,1,1]),
     (63,145,2880,120,0x400000000000000000000000000000,![3,1,48,1,6,3,1]),
     (63,154,1440,120,0x80,![1,24,12,12,1,12,1]),
     (42,169,1080,180,0x200000,![1,6,1,12,3,1,18]),
     (42,175,2880,360,0x400000000000000000000000000000000000000000000000000,![1,1,10,1,10,3,16]),
     (42,109,1440,120,0x80000000000000000000000000,![1,8,12,12,5,3,1]),
     (42,49,1440,360,0x20000000000000000000000000000000000000000000000000000000000,![12,24,1,1,1,2,1]),
     (42,169,1440,360,0x2000000000000000000000000000000000000000000000000000000000000,![1,1,6,6,3,24,1]),
     (28,95,1440,360,0x800000000000000000000000000000000000000000000000000000800000800000,![1,8,1,1,6,8,3]),
     (56,187,1080,180,0x200000000,![1,1,1,36,10,6,1]),
     (42,97,2160,180,0x200000000000000000000000000000,![9,1,12,12,5,2,1]),
     (28,119,720,180,0x20000000000000000000000000000020000,![1,3,1,4,5,2,12]),
     (84,295,2160,180,0x200000000000000000000000000000000000000000000,![1,1,3,36,36,6,1]),
     (56,131,1440,180,0x80000000000000000000000000000000000000,![1,24,6,15,1,8,1])]
  let packed : Array ℕ := #[0x342cc98005c2162a5099222407821c3460b14240080e182840608080,0x1a5ceaa525459202014274c952232224015448501f1678e8e3818d8a,0x8581920200da85e0970b40616972a796061679580448431b5058a8e,0xed503466c988b1a60028340911406480964c386b03e2d7950078e85,0x3678d02446169b50bca9416480801e0870d0c6c52700789860a10595,
     0x4c380230eec795064808008add39702c2985a5470d6e7c5b62a009a7,0x186c51a1678e867e10b025c2cc91005ca8e26f819202e9ea7786d40b,0x1655100410d530623869836a0eba52505920200aa7268e1411e08040,0x590c2b0562d121006d4162ab869202023958d1460b14616978878da8,0x879327007a4aa905458d0e14216749520b22a00021c350140648a88,
     0x5a5c31b14685b62601f842c5653540456970e3869416480804510305,0x36a01951c35ba75478a8b268c0280e0912406480802b3164b3e2c782,0x2a009be0a10b3a9c2401b50bd32e1678ec11e5634d0c2ccab005dc06,0xc1420b2a60997847878216346005069308493df985a08e8d5250592,0x3254017186c51406480a336a1795442d0270078e8e1a18d920201ed0,
     0xef0da8160870041459b22a79c27007958244845850e58a8e1adcf8b,0x648080268cd8a342d1185a5c2164cb85b622029151c783053261697,0x4511e1b502ca98005e1aa1e0818d026d427747898b7e240150ed5034,0x84ec7955a5ce8552ac5920200da82c5570d6e240472b4c9a31678e82,0x78e860a101820202a495520a8b1af96842c79ea416794004c386b0,
     0x407c5c70e38e063628d0b33140170858a9426488c11e0870d182c527,0x56011210c6d4162a386970ea94951648080506932548788a70055121,0x1a78f8b5e540500e14216064808036a17825c2d0185a5ca8858185b6,0x142404026182841654eb540d19b2622c69800a0d024450192025930e,0x1c35b9f1678a80268cd8a34091185a6d42f2a5059202007821c3431b,
     0x6480ba7b11e1b502d30e0078ec11e54192020022b74e5c0b0a61695,0x2b4c9a38478782007861b14685880e19f842c0970b32440172a389be,0x182c5185a5e23c36a05954401027547988e1a60da80ee94941648080,0x870d40501922b196270a7958b448401b5058aae1a480808e56350,0x1a5059202011270c142164c2404092aa4151634e850859d25482c8a8,
     0x200a88592cf8b1e096970c6c51a16789807e10b1594d50115a5ce8e,0x8d3430b32ac0177018da8065470d6f0d5302a2c9a700a0e824490192,0x7e616821c354941648a8026f82842c7a727006d42f4cb85a30eec795,0xe3868636480807b14305082ca98265e1411e0858d18014274c7924f,0x1678e962a386b73e2cc95005c61b1450192028cda85e5510b4024047,
     0xa4547300c14c985a5cebc36a05821c0102766c8a8870240045609121,0x262dfa70054eb540d019202009a33628d0b4461697087932e1678880,0x78ad3268c58a0e09144786d40b2a60017aaa8782063409b5069d30,0x7a90591500130e1a7a1411e556970e154ab164808036a0b155c35ba7,0xa9255482a2c6be5a10b3a]
  let pick (j : ℕ) := ((packed[j/32]?.getD 0) >>> (7*(j%32))) % 128
  exact certified_patterns 7 30240 52 24 15 rows pick (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) n hn hc

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private lemma lcm_7_class_16 (n : ℕ) (hn : 52 ≤ n) (hc : (n-52)%24 = 16) :
    sumWithLcm 7 n := by
  let rows : Array (ℕ × ℕ × ℕ × ℕ × ℕ × (Fin 7 → ℕ)) :=
    #[(18,50,360,60,0x2000002002,![2,1,6,4,1,3,1]),
     (21,71,360,60,0x2000002002,![1,1,6,4,1,6,2]),
     (24,92,360,180,0x2000020002000000000022000000002000022002,![1,3,1,4,6,3,6]),
     (42,98,360,60,0x2000000002,![2,1,30,4,1,3,1]),
     (36,128,1080,60,0x2000002002,![1,2,3,12,9,6,3]),
     (42,146,720,180,0x22002000000000002002000000000002002,![1,2,6,12,12,6,3]),
     (42,170,720,180,0x20000020000000020000002000020022000020002,![1,6,1,4,12,6,12]),
     (12,32,360,180,0x20020000020000000020000000000020000000020000,![1,3,1,4,1,1,1]),
     (28,64,1440,120,0x80000080,![1,8,12,1,2,3,1]),
     (63,245,2880,120,0x2,![1,1,12,20,1,12,16]),
     (21,59,720,60,0x2000002002,![1,4,6,4,1,3,2]),
     (18,50,360,60,0x20020000020000,![2,3,3,4,3,1,2]),
     (84,296,1080,180,0x200000200000000000000000200000000000200000002,![9,1,1,36,18,1,18]),
     (21,71,360,60,0x20020000020000,![1,3,2,4,6,2,3]),
     (28,88,360,180,0x2002000000000002000000000000002002,![1,1,6,12,3,3,2]),
     (24,68,360,180,0x20000020000000020000020000000020000020000,![1,3,3,12,3,1,1]),
     (21,41,1440,360,0x800000000000000000000000000000800000800000000000000000000000000000800000800000,![4,8,2,2,3,1,1]),
     (28,72,360,60,0x20000020000,![1,6,10,4,3,2,2]),
     (36,104,720,60,0x2002,![1,3,12,12,2,3,3]),
     (14,46,360,180,0x20000000020000020020000020000000020000000000,![1,1,2,4,3,1,2]),
     (42,98,1800,60,0x2000,![10,1,6,20,1,3,1]),
     (36,128,720,60,0x20000000020000,![1,3,1,12,12,3,4]),
     (36,152,720,60,0x20020000020000,![1,3,1,4,12,3,12]),
     (21,35,1080,180,0x20000200002000200020000002002000002000000000,![9,2,3,4,1,1,1]),
     (21,83,720,180,0x2000000000020000000022000000022000000002,![1,1,2,4,3,6,4]),
     (21,47,360,180,0x20020000022000020020000022000020020000000000,![3,6,3,4,3,1,1]),
     (24,68,720,60,0x2000002000,![1,1,12,4,1,3,2]),
     (28,40,1800,180,0x2000000002000000002000002000000000,![15,2,3,4,1,2,1]),
     (28,64,720,180,0x2000000002000000002000002000000000,![2,12,3,4,3,2,2]),
     (21,59,360,180,0x20020000020000020020000020000020020000020000,![1,6,3,4,3,1,3]),
     (21,83,1440,180,0x20020000020000000020000000000020000000020000,![1,3,1,4,2,2,8]),
     (28,120,720,180,0x20000000020000000020000000000,![1,1,3,4,6,1,12]),
     (63,221,1080,60,0x20020000020000,![1,3,1,36,3,18,1]),
     (42,86,1440,360,0x80000000000000000000000000000080000000000000000000000080000000,![12,8,5,8,2,6,1]),
     (28,96,1440,360,0x800000000000000000000000000000800000800000,![1,8,1,3,6,1,8]),
     (36,116,2880,120,0x4000000000004000000000,![1,3,16,1,3,6,6]),
     (24,44,1080,180,0x2000002000000000,![9,1,6,4,2,1,1]),
     (63,146,2880,120,0x400000000000000000400000400000,![1,1,48,8,1,3,1]),
     (24,92,1440,180,0x2000000002000000002000000000000000,![1,1,3,4,8,1,6]),
     (36,56,1440,120,0x800000000000,![3,24,3,1,3,1,1]),
     (28,112,1800,180,0x2000000000000000000000002000000000002000,![1,1,3,4,3,15,1]),
     (42,182,1440,120,0x80000080000000000,![1,1,3,1,10,24,2]),
     (36,104,360,60,0x20020000000000,![1,3,6,20,3,1,2]),
     (28,96,720,180,0x20000020000000020000000020000000000,![1,1,3,12,6,1,4]),
     (42,122,720,180,0x20000000002000020020000002002020020000000000,![1,3,12,12,12,1,1]),
     (42,146,1080,60,0x20020000000000,![1,3,1,20,6,9,2]),
     (56,244,7200,180,0x20000000000,![1,1,5,4,24,1,20]),
     (56,268,1800,180,0x20000000000000000020000000000,![1,1,1,12,6,5,30]),
     (21,47,720,180,0x2000000002000000000000000000000000002000,![4,6,2,4,1,3,1]),
     (28,88,1440,360,0x80000000000000000080000000000000000000000,![1,1,12,3,2,8,1]),
     (42,158,1440,120,0x80000000000000000,![2,1,12,1,1,24,1]),
     (42,206,1440,360,0x80000000000000000080000000000000000000000000000000000080000000000000000,![1,1,1,1,2,24,12]),
     (36,104,1440,120,0x800000000000000000000,![1,12,2,6,6,8,1]),
     (28,120,1440,120,0x800000800000000000000000000,![1,3,1,1,6,8,8]),
     (42,98,1440,90,0x20000000800000000000,![8,8,10,4,3,8,1]),
     (21,77,1440,360,0x80000080000000000000000000000000000080000000000,![1,1,3,4,3,8,1]),
     (42,86,1440,120,0x800000000000000000000,![12,12,2,4,3,8,1]),
     (84,212,2880,120,0x400000000000,![6,1,48,15,1,12,1]),
     (42,74,720,60,0x20000020000,![12,12,5,4,6,2,1]),
     (42,98,720,180,0x20000000000000020020000000000000000000000000,![12,1,1,20,6,1,1]),
     (56,220,1800,180,0x20000000020000000000000000000,![1,1,1,12,30,5,6]),
     (63,149,3600,60,0x2000002000,![12,10,12,12,10,3,4]),
     (63,161,720,60,0x20000020000,![1,6,30,12,12,1,1]),
     (28,136,1080,180,0x2,![1,1,1,4,2,1,18]),
     (28,136,2880,360,0x2000000000000000000000000000000000002000000000000000000000000000000000000000000000000,![1,1,1,2,4,3,16]),
     (42,110,1440,120,0x800000000000000000800,![2,12,8,8,3,8,1]),
     (42,134,1440,180,0x800000000000000000000000000800000,![1,8,4,8,12,8,1]),
     (63,224,2880,120,0x100000100000000000000000000000,![1,6,3,3,48,1,1]),
     (63,248,2880,120,0x100000100000000000000000000000,![1,3,1,1,48,6,3]),
     (42,86,1440,360,0x800000800000000000000000000000000000800000000000000000000000000000000000,![1,24,1,8,5,2,1]),
     (28,96,1440,360,0x800000000000000000000000000000800000800000000000000000000000000000000000000000000000000,![1,1,8,3,6,8,1]),
     (36,152,1440,120,0x80000000000000000,![1,1,6,1,1,24,2]),
     (28,40,1440,360,0x2000000000000000000000080000000000000000000000000000000000000000000000000000000000000,![12,8,2,1,1,3,1]),
     (36,164,2880,120,0x400000000000000000000,![1,1,3,2,10,3,16]),
     (48,140,1440,90,0x2000000080000000000,![1,8,12,12,5,8,2]),
     (42,110,1440,360,0x800000000000000000000000000000800000000000000000000000000000000000000000000000,![2,8,12,10,3,6,1]),
     (24,44,1440,180,0x20000000000000000000000000000000000000000,![8,6,1,4,2,2,1]),
     (56,204,1440,180,0x80000000000000000000000000000000000000000,![1,8,1,16,5,24,1]),
     (42,134,1440,90,0x2000080000000000,![1,8,3,12,8,8,2]),
     (42,74,1440,360,0x20000000000000000000000000000000000000000000000000000000000,![1,24,8,5,2,1,1]),
     (42,170,1440,120,0x2,![1,1,6,5,4,24,1]),
     (42,62,1440,360,0x800000000000000000000000000000000000000000000000000000000000000000000000,![6,24,6,1,3,1,1]),
     (42,194,1440,120,0x2000000000000000000000000,![1,1,3,1,4,24,8]),
     (42,74,1440,360,0x20000000000000000000000000000,![3,24,6,1,6,1,1])]
  let packed : Array ℕ := #[0x2e2cb1500143942610911200878e1a0860b14240080e182840608080,0x32992a4464c5a24200517407c3913c74013386c7901608d0d3218c0a,0x581091f5600f1d2e3838b2c555290e087861609400389c3180e0c981,0x6ad0625660990b324400a0e80e042415603620582f5c2c79300643ad,0x300838e386d51e3a5c98416e08006e386990e087b6007d5860ab0593,
     0x62040110ef1413240830058edd080e2cb1d544c3b072405b72600791,0x42607971608d240afc18e022cb1500f838d321092c76087a27a08e8b,0x164ce008a9e2430e34c865429b246a1058558009c282443c05038019,0x90196c7502c79b00783832604caf2001f136b1838b2c5551f0e0879d,0xe0878100992c4464c59992b563b400958b2c7400e0ec0604245c988,
     0x1a64398145c59f56007cc284c3cb2c4152964365111628480386c305,0x307419302647a5660898b564400a0e38e042408e80270a0b80e2cb0e,0x2600c865ab03cf6b1801e3a5c7811608d24504e7480c2d6150134386,0xc1438b26555110e0878e1664d00145d0080f402ac54380a44610597,0x2c4c0220e60504247d5913c74b93382c79000dc38d3210c0a6c02522,
     0x5644c1d16380808b459a90e0878600b143a386c59e3a0c981600880b,0x24099003244c0a0e2ce15541438362045af5c007931a643ad58ed51f,0x386de983a2c99500e03c486386990c087b6740958b0ab00130f2c604,0xef0b9354983244610588a400f1d064c399724003e27387911608d0e,0x983860a1018e0200625890c38b325552c0e087a21608e806205811,
     0x46405b79234c863008b8b2c540050e50984244484050386c7182c789,0x50007cc0c083832604caf4af25131719080145d01f0e0879d004ce1b,0x6008d0b2e4c0190eb560424095803c74b8e0e2cb1554a438890185ac,0x14d801f56187ac164cd2418959a9642cc9100283a038109055808781,0xe0879016089805644c0a0e38e1b5478e9726105b82001b8e1a64398,
     0x24b1dd36b19e983a2c78100443c0504c9480c0163b753438b2c75513,0x270a0910e0878e0064d18145c58893402bf060808b2c5403e0e34c84,0xe2cb15547c391307459338007cc880838d321950a6cea5041615600,0x383b0181091726087865a0940b386c01e0e0c98132088007c4e722,0x464458a1200e1b0c14383620402f4b107931664d2458ed01f562cb1d,
     0x3a0098882e038b2c386990e0879716095800a9ca130f2cb1054a590d,0x9c0830b58540080e18c1d064c09972959c7262c791002838e381091e,0xab150e02c2504165c98032196ac0e087a20078e97620459192f1413,0xe34c843009b006b183050e2c99554443c05038599420079740083d0,0x1608e83260582f202cb130118398141091f560879d2e4ce0b8a40037,
     0x7c4c6990eb563b547d591307458e02022d166a4388901802c50e879b,0x562c7ac004c3cb18109296400c91302838b38555050e087811608d00,0xf89ce564458a9238e1b7a08e8b26540380f1218e1a6430514d9d1f,0x6b1859e3a0078160083c02e4d5480cb650417369003c741930e64790,0x18962430e2cc9554b03a0]
  let pick (j : ℕ) := ((packed[j/32]?.getD 0) >>> (7*(j%32))) % 128
  exact certified_patterns 7 30240 52 24 16 rows pick (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) n hn hc

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private lemma lcm_7_class_17 (n : ℕ) (hn : 52 ≤ n) (hc : (n-52)%24 = 17) :
    sumWithLcm 7 n := by
  let rows : Array (ℕ × ℕ × ℕ × ℕ × ℕ × (Fin 7 → ℕ)) :=
    #[(18,51,360,60,0x2000002002,![1,2,6,4,1,3,1]),
     (21,72,720,60,0x2000002002,![1,1,6,4,2,3,4]),
     (28,89,360,60,0x2000002002,![1,1,6,12,1,6,1]),
     (36,105,360,60,0x20020000002002,![1,6,6,12,6,3,2]),
     (42,123,360,60,0x20020000002002,![6,3,6,12,6,6,3]),
     (42,147,720,60,0x20022000022002,![1,3,6,12,6,12,2]),
     (42,171,720,60,0x20022000022002,![2,3,3,4,12,6,12]),
     (42,195,3600,180,0x2000002002000000000000002,![1,1,3,4,1,20,12]),
     (28,37,2880,360,0x100000000000000000000000000000000000100,![16,3,1,4,1,2,1]),
     (36,57,2880,120,0x2000000000000000080000080,![16,8,3,1,1,6,1]),
     (21,60,360,60,0x20022000022002,![1,3,6,4,3,3,1]),
     (18,51,720,60,0x20020000020000,![1,3,4,4,3,2,1]),
     (24,69,360,60,0x2000022000,![1,6,3,4,6,3,1]),
     (24,93,360,60,0x2000002000,![2,1,3,4,2,6,6]),
     (21,72,720,60,0x20020000020000,![1,3,2,4,6,1,4]),
     (24,93,360,180,0x20000000000000000000000000000020000,![1,3,2,4,2,6,6]),
     (28,49,720,60,0x20020000020000,![6,12,1,4,3,1,1]),
     (28,73,360,60,0x20000020000,![1,6,10,4,3,1,3]),
     (36,129,720,60,0x2000002002,![1,1,6,12,2,12,2]),
     (42,75,720,60,0x20022000022002,![12,12,6,4,3,3,2]),
     (42,99,720,60,0x20022000022002,![3,12,12,4,6,3,2]),
     (36,81,720,60,0x20022000020002,![1,12,12,4,3,3,1]),
     (36,129,1440,60,0x20020000020000,![1,3,1,4,24,2,1]),
     (36,153,1800,60,0x20000,![1,3,2,4,6,10,10]),
     (21,48,1440,360,0x20000000000000000020000000000,![1,8,4,3,3,1,1]),
     (24,45,720,180,0x20000002000000002000000002000002000020000,![2,12,3,4,1,1,1]),
     (21,42,1440,360,0x800000800000000000000000000000000000800000000000,![3,8,4,1,3,1,1]),
     (63,234,720,60,0x20020000022002,![3,6,6,12,12,12,12]),
     (24,93,360,180,0x20000000020000000020000000000,![1,2,2,4,6,3,6]),
     (28,65,720,180,0x2000000002000000002000002000000000,![1,6,12,4,3,1,1]),
     (28,97,360,180,0x20000020020000020000000020000000000,![1,1,3,12,3,6,2]),
     (28,121,720,60,0x20000020000,![1,3,1,4,3,4,12]),
     (63,222,2880,120,0x20000020000,![1,6,5,1,48,1,1]),
     (63,246,2880,120,0x20000,![1,3,1,1,48,8,1]),
     (28,73,1440,360,0x800000000000,![1,8,3,8,6,1,1]),
     (36,153,1440,120,0x2000000000000082000000000,![1,1,3,4,2,24,1]),
     (36,57,1440,120,0x800000800000800000,![3,24,2,2,3,1,1]),
     (42,159,1440,120,0x80000080000000000,![1,2,12,1,1,24,1]),
     (42,87,1440,120,0x800000800000000000,![1,24,5,1,6,4,1]),
     (28,113,720,60,0x2000002002,![1,1,3,4,4,12,3]),
     (24,45,1440,180,0x20000000020000000000000020000000000,![6,8,1,4,3,1,1]),
     (21,36,2160,180,0x20000200000000200000000002000000000000000000,![9,1,4,4,1,1,1]),
     (63,147,2880,120,0x400000000000000000004000000000,![1,3,48,1,6,3,1]),
     (40,125,1800,36,0x2000000,![5,10,3,4,3,5,10]),
     (21,48,360,180,0x20022000000002000020000000000020000000002000,![6,3,2,4,2,3,1]),
     (42,183,1440,360,0x80000000000000000000000000000000000000000000000000000080000000000000000,![1,1,1,2,12,24,1]),
     (56,53,1440,180,0x20000000000000000000000000020000000020000,![24,24,1,4,1,1,1]),
     (42,63,1440,360,0x800000000000000000000000000000000000000000000000000000800000000000000000,![8,24,1,4,1,3,1]),
     (28,97,1440,360,0x800000000000000000000020000,![1,6,1,1,10,8,1]),
     (36,129,1440,120,0x800000800000000000000000000,![1,3,4,6,12,8,2]),
     (42,159,1440,120,0x800000800000000000000000000,![1,3,4,8,12,8,6]),
     (56,229,1440,180,0x80000000080000000000000000,![1,8,1,1,15,24,6]),
     (56,181,720,180,0x2000000000000000000,![1,1,12,20,15,6,1]),
     (56,221,1440,180,0x20000000000000000000,![1,1,5,12,12,24,1]),
     (63,150,2880,120,0x2000002000000000000000000,![1,1,48,4,5,3,1]),
     (36,57,720,60,0x20000,![12,12,2,4,3,1,2]),
     (21,84,720,180,0x2000000000000000002,![1,1,2,4,4,3,6]),
     (42,87,1440,360,0x80800080000000000000000000000000000080,![1,24,3,8,1,1,4]),
     (36,105,1440,120,0x80000000000000000080000000,![1,8,3,15,1,6,2]),
     (56,181,2160,180,0x2000000000000000000000000,![1,1,3,36,10,4,1]),
     (84,417,4320,360,0x80000000000000000000002000000000000000000000000000000080000000000000000,![1,1,1,6,15,24,36]),
     (42,111,1440,360,0x80000800000000080080000000000000000000000000080000000000,![4,8,12,3,6,8,1]),
     (42,135,1440,360,0x800000000000000000000080000800800000080080000000000000000000000000080000000000,![1,8,6,5,12,8,2]),
     (42,159,1440,120,0x80000000,![1,8,3,1,4,24,1]),
     (21,78,1440,360,0x80000000000000000000000000000000000080000000000000000000000000000080000000000,![1,1,3,3,4,8,1]),
     (72,237,2880,60,0x20000000000,![1,12,5,4,48,1,1]),
     (63,225,2880,120,0x100000000000000000000000000000,![1,6,2,4,48,1,1]),
     (28,121,1440,360,0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000,![1,1,1,6,3,8,8]),
     (42,117,2880,360,0x100000000000000000000000000000000000000000000000000000000000,![1,6,15,2,16,1,1]),
     (42,51,3240,180,0x20000000000000000000,![27,2,1,4,6,1,1]),
     (56,165,2160,180,0x200000000000000000000000000200000000,![1,1,12,36,1,2,3]),
     (42,99,2160,180,0x200000000000000000000000000000,![9,1,12,12,3,4,1]),
     (28,137,2880,360,0x2000000000000000002000000000000000000000000000000,![1,2,1,1,1,6,16]),
     (21,84,720,180,0x20000000000000000000000000000,![1,2,1,4,3,4,6]),
     (63,174,1440,120,0x20000000000000000000000000000,![1,24,1,4,30,2,1]),
     (84,201,4320,180,0x200000000000000000000000000000000000000000000,![1,18,24,36,1,1,3]),
     (56,165,4320,180,0x8000000008000000000000000000000,![4,8,12,9,12,8,3]),
     (84,297,4320,180,0x200000000000000000000000000000000000000000000,![1,1,1,36,40,4,1]),
     (56,205,1440,180,0x80000000000000000000000000000000000000000,![1,8,1,15,6,24,1]),
     (56,101,4320,180,0x800000000000000000,![9,24,12,1,1,8,1]),
     (21,48,720,180,0x2000000000000000000,![3,4,6,4,1,2,1]),
     (42,195,1440,360,0x20000000000000000000000000000000000000000000000000000000000000000000000,![1,1,1,4,3,24,8]),
     (28,41,2880,360,0x2000000000000000000000000000000000000000000000000000000000000000000000000000000,![16,1,3,1,5,1,1]),
     (56,165,1080,180,0x200000000000000000000000000000000000000000000,![1,1,10,36,5,2,1])]
  let packed : Array ℕ := #[0x282cb9600542142648191203c6021c3460b14240080e182840608080,0x65481946485954400521407cf1120280023a70d9a1634619301828a,0x8481953c0080a4e0808b4c581954a7060616346003a903051450981,0x62c132f5cb528b3c4400a4e08e920614214260562b542d4a80034619,0x20286023a5819514a59121654d004e0872c0c1451400346192010593,
     0x640401120d538206543000850988682c28a06540ac36685ab6600f11,0x72e052916346190a11382022cd960055b8e5848184284c6196c3450b,0x16346007291e2366396060628a194648595080099f764483a4e0802b,0x7a182844e2cea800345192604195200203f7cf5c8b14581953c4460a,0x850601003461985045ac0c14214267cf0b202800202b131206a52be,
     0x65430514505ab3c00804283463a4c581954a38f1116293803a1c305,0xa28193023c6195c3460b3c4400a4e08e92065450064f9e9b342d382,0x8800c062010a13862402b147190116346194e09f3d0c2c2140055b86,0xc1420b26581912070602163460014910230e1828406080ac4648595,0x2e580156ee0512067cf1120293823a2cd9a0034619584818a2802287,
     0x3c4480a16080804cbe32d4a3c60600346023a1c5851450981586c80b,0x6552803c4480a4e2ce960654214260459b62023991c346050850195,0x3a91b49142d9160055bc84e081ac0c14519263460b20100137cc1312,0x20d538206543190848595680028a284c0ba36240406670f111628602,0x346190a1018202026aa990a58b5818184284c64a16345006405611,
     0x36685c06638c060a28a0b2e58015085099206448484e0872b722c528,0x4e00e990c34514260419520f11921654480148501f3c4460a0034619,0x583460b52240180c142120654f002029382022d31606552be7a18584,0x14500453c1880416346194c9232d4a2cf1100293823a481850850601,0x2b061a16346003c4480a4e08e960654519644859534013821cb0305,
     0x610a138691b2b142d90100346194e081950c00214273838b0a28195,0x267d811203c602003461914a458862182844e0808b36580156e39612,0x442c5160654f1120285823a01c995c3460e581818a284d1921654200,0x80ac4c481a94af86190a3460b3a240051450981065480080fdf3d,0x3c4458a4e00e870c14214260402b54721281634619085099f3c2c80a,
     0x140193e7a6cd0b4e081950c1451416346002010a137cc13160655299,0x7cf430b08500156e1828a064c0d09e91e2b662cf1100286023a48195,0xa1018202b119216544803018804284c6280034519640459120d5382,0x66396120628a008a1c305082c99606448484e085ab62005194034606,0x1634519260561b202cb960055bb8144819f3c4460a4e3460b3668040,
     0x8e9072c0c142140654f112028582020132f98b52baa2180044e08ea8,0x3c2c80400346194c481954a00f11202938b3a5819508506011634600,0x346193c4458a4e08ed26d2450b64580156e7138206b030514509ab,0x87285ab1401901583463a4e081950c1421216544800a28a13023c628,0x9aaa9c2962d6060610a13]
  let pick (j : ℕ) := ((packed[j/32]?.getD 0) >>> (7*(j%32))) % 128
  exact certified_patterns 7 30240 52 24 17 rows pick (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) n hn hc

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private lemma lcm_7_class_18 (n : ℕ) (hn : 52 ≤ n) (hc : (n-52)%24 = 18) :
    sumWithLcm 7 n := by
  let rows : Array (ℕ × ℕ × ℕ × ℕ × ℕ × (Fin 7 → ℕ)) :=
    #[(18,52,360,60,0x2000002002,![2,3,3,4,1,3,2]),
     (21,73,360,180,0x20000002000000022000002002020002000020002,![1,3,3,4,1,6,3]),
     (28,90,360,60,0x2000002002,![1,1,6,12,2,3,3]),
     (36,106,720,60,0x2002,![1,1,12,12,6,3,1]),
     (42,124,720,180,0x2000020000000002002000020000000002,![1,1,12,20,3,3,2]),
     (36,154,720,60,0x2000002002,![1,1,3,4,12,3,12]),
     (42,172,720,180,0x20000000000000022000000022000000002,![1,4,3,4,12,6,12]),
     (24,70,1440,180,0x80080000080000000080000000000080000000080,![1,8,3,2,1,8,1]),
     (28,66,1440,120,0x2000000000000000000000080,![1,8,12,1,1,3,2]),
     (21,79,1440,360,0x800,![1,1,1,6,3,8,1]),
     (21,61,720,180,0x2000000002000000000002000000002000002000,![1,4,4,4,4,3,1]),
     (18,52,360,60,0x20020000020000,![2,3,1,4,6,1,1]),
     (24,70,360,180,0x22000002002000002000002002000002000002002,![1,3,3,12,1,3,1]),
     (24,94,360,180,0x2000022000020002000020000000020000002000,![1,1,3,4,6,3,6]),
     (12,34,360,180,0x2000000002000002002000002000000002,![1,1,3,4,1,1,1]),
     (36,106,4320,120,0x800000000000000000800,![1,6,9,8,3,8,1]),
     (21,85,1080,180,0x20000000000000000000000000220000000220000,![1,3,1,4,1,2,9]),
     (28,74,360,180,0x20020000000000000000000000000020020000020000,![2,3,6,12,3,1,1]),
     (36,130,720,60,0x2000002002,![1,1,3,12,12,3,4]),
     (14,48,360,180,0x20000000020000020020000000000000020000000000,![1,1,1,4,3,3,1]),
     (42,100,1080,60,0x2000002002,![1,18,3,12,1,6,1]),
     (36,58,1440,120,0x20000000000000000000000820000,![2,24,4,1,3,1,1]),
     (36,82,720,60,0x20020000020000,![1,12,12,4,3,2,2]),
     (36,130,720,60,0x20020000020000,![1,3,1,12,12,1,6]),
     (21,37,1080,180,0x20000200000000200000000002000000002000000000,![9,2,2,4,2,1,1]),
     (42,148,360,60,0x20000000020000,![2,3,1,4,30,1,1]),
     (24,46,2160,180,0x2000000002000000002000002000000000,![4,9,3,4,2,1,1]),
     (21,79,1440,360,0x80000080000000000000000000000000000080000000000,![1,1,3,2,5,8,1]),
     (21,43,1440,360,0x80800000000000000000800000800000000080000000000000000000800000000000,![3,8,3,2,3,1,1]),
     (24,70,360,180,0x20000020000000020000000000,![1,1,5,12,3,1,1]),
     (21,61,360,180,0x20000022000020020000020002020020000020000,![1,3,6,4,3,2,2]),
     (28,98,360,180,0x20000020000000000000000020000000000,![1,1,2,12,6,3,3]),
     (28,122,720,180,0x20000000000000000020000000000,![1,2,1,4,6,2,12]),
     (63,223,2880,120,0x20000020000,![1,6,4,2,48,1,1]),
     (63,247,2880,120,0x20000,![1,3,1,3,48,1,6]),
     (35,95,1800,36,0x2,![5,10,3,4,3,5,5]),
     (42,112,1440,120,0x80000000000000000080000000,![1,8,12,12,2,6,1]),
     (21,49,360,180,0x20022000022002000020000002000000000000002000,![3,6,3,4,1,3,1]),
     (36,154,1440,120,0x80000080000000000,![1,1,3,3,3,24,1]),
     (28,42,720,180,0x2000000002000000000000000,![12,3,6,4,1,1,1]),
     (28,66,720,180,0x2000000002000002000000000,![1,4,15,4,1,2,1]),
     (36,106,360,60,0x20020000000000,![1,6,6,12,6,2,3]),
     (42,88,1440,120,0x800000800000,![1,24,1,8,3,4,1]),
     (28,114,720,180,0x2000000000000002000,![1,1,1,4,12,3,6]),
     (63,199,1080,60,0x200000200200000,![9,1,1,36,1,6,9]),
     (42,100,720,180,0x20000000000020000000000000020000000000000,![3,12,6,12,6,2,1]),
     (42,148,4320,180,0x200000000000000,![1,1,10,12,8,1,9]),
     (72,238,1080,60,0x200000200200000,![9,1,6,36,1,1,18]),
     (72,166,3600,60,0x2000000000,![1,30,15,12,1,12,1]),
     (42,184,1440,360,0x80000080000000000000000000000000000000000000000000000000000080000000000000000,![1,1,1,3,10,24,2]),
     (84,250,4320,180,0x200000000,![1,1,24,36,18,3,1]),
     (48,118,1440,90,0x2000080000000000,![6,8,12,12,1,8,1]),
     (42,148,1800,180,0x2000000000000002002,![3,1,1,20,1,15,1]),
     (24,46,720,180,0x20000020000000000000000000000000000020000,![3,12,1,4,1,2,1]),
     (63,235,1440,60,0x20000000020000,![4,3,8,12,12,12,12]),
     (21,85,720,180,0x2000000000000000002,![1,1,1,4,1,12,1]),
     (84,214,2880,360,0x4000000000000000000000000000000000400000000000,![1,1,48,24,6,3,1]),
     (63,175,3600,60,0x20,![5,12,12,12,12,5,5]),
     (42,52,1800,180,0x20000000000000020000000000000000000000000,![15,15,5,4,1,1,1]),
     (42,76,720,180,0x20000000020000000020000000000020000000000000,![12,12,1,12,1,2,2]),
     (72,142,2160,60,0x2,![1,36,15,12,1,6,1]),
     (28,90,1440,360,0x80000000000000000080000000000000000000000,![1,8,3,2,3,8,3]),
     (63,151,2880,120,0x2000002000000000000000000,![1,1,48,3,6,3,1]),
     (36,118,2880,120,0x10000000,![1,3,6,6,16,3,1]),
     (28,138,2880,360,0x2000000000000000002000000000000000000000000000000,![1,1,2,1,1,6,16]),
     (42,112,1440,360,0x800000000000000000800000000000000000000000000000000,![4,8,8,10,3,8,1]),
     (42,136,1440,360,0x800000000000000000000000000000000,![1,3,12,5,12,8,1]),
     (48,190,1440,90,0x22080002000,![1,8,1,4,6,24,4]),
     (84,418,4320,360,0x80000000000000000000002000000000000000000000000000000080000000000000000,![1,1,3,1,18,24,36]),
     (42,148,1080,180,0x20000000000000000000000000000000000000000,![1,3,5,12,9,9,3]),
     (63,199,1440,60,0x20000000000000,![1,12,1,20,24,1,4]),
     (63,226,2880,120,0x100000000000000000000000000000,![1,6,1,5,48,1,1]),
     (60,154,3600,36,0x2000000,![10,10,12,12,1,10,5]),
     (42,88,1440,360,0x800000000000000000000000000000000000000000000000000,![12,8,8,2,3,8,1]),
     (56,278,2160,180,0x2000000002000000000000000000000000002000,![1,1,1,12,2,3,36]),
     (21,85,360,180,0x20000020020000000000000020000000000,![1,1,1,4,6,2,6]),
     (36,58,1440,120,0x80000000,![3,24,3,1,1,3,1]),
     (42,124,1440,360,0x20000000000000000000000000000000000000000000000000000000000,![1,6,12,10,3,8,2]),
     (21,49,1440,360,0x20000000000000000000000000000,![1,8,3,4,3,1,1]),
     (56,166,2160,180,0x200000000000000000000000000000000000200000000,![1,1,12,36,1,1,4]),
     (42,64,1440,360,0x800000000000000000000000000000000000000000000000000000000000000000000000,![4,24,8,3,1,1,1]),
     (42,196,1440,360,0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000,![1,1,1,3,4,24,8]),
     (63,175,1440,120,0x20000000000000000000000000000,![1,24,1,4,30,1,2]),
     (42,112,1440,360,0x80000000000,![2,8,12,10,1,8,1]),
     (63,223,1440,60,0x2000,![1,1,12,12,24,12,1]),
     (42,136,1440,360,0x80000000000000000000000000000000000000,![1,8,3,10,12,4,4]),
     (56,150,1080,180,0x20000000000000000000,![1,9,5,36,3,1,1]),
     (42,100,4320,180,0x200000000000000000000000000000,![9,1,10,12,8,1,1])]
  let packed : Array ℕ := #[0x302c7170058a942648191203c702023460b14240080e182840608080,0x4a4461a0a4c5a44600f224280f911c780020e34e9c166c61a1c54c8a,0xab41ac0e0071e560808b545d4962634e861610600509c3263c50981,0xe3c73364c460b4a5c01e60342a706702141cbd2a65c2cc130034619,0x6e346021c5d4960e6029216d8e0036080a50c3473500346066810593,
     0x7a040110ef029306906001cbddba722c81e524caa5707059b2600635,0xe34e9816b061a1c54a02022c71000589810a44c845a3c7357c34f0b,0x160860054be2268605286525863b0a4859c08009c28244e401c0803f,0x1cbe2a65a2cea70034f1426052910e00713869118b145d4963e34e9e,0x834701003461a8e4c5a50e64733771860b1c7800260942920660988,
     0x5258a9914605a03e00635284c6481c414960e042921628480509c334,0xa781930294735943498b3e8c01e0e082920640f001cbe0c9382cd82,0x260271133356bb1d3004b3c34e81164461a1c4c4240c2c7170058a86,0xcd020b265d4918634e8216946003cbd088872070452086250a48598,0x1c4c016463429206b0f911cbcc02502ce9c00346014a18c8a0e00733,
     0xef829e160808055427b126347350034602509c5903c509b34a4460b,0x6c46001cbdb8a302d6275258a947a045b6200061302346191cb5496,0x1c55f4b3c2c7080058ac00a080a50c64735763460b38100130ef029c,0x872071352586450ab45baa20259e284c0a51d3003f2634fa31628602,0x346060a101820200733871c98b4a454968634ed21640f007abd291,
     0x547059b0e3c733322860b1c5c016603499206448401c080a6702ce89,0xe006270c34f1426052910f1029316911803c890a03e3471e003461a,0x4a3460b304c04e0e642ad06b06001c79582022d5175258988a618584,0x1d300203e34e84164c61a1c55931862d2970078a820a9c19c0850735,0x8694e9c166c9803e8dba6860871752586180a485b63800d820294319,
     0x32116d41cbdf4b3c2ce81003461a0a4c1a40e0073376e9c8b2079493,0x270a0913834702003463714605ac0e3c733280808b1c400162604291,0x462c5175258f9196785820e0063594346014a194960eec2921670200,0x8aa50a48198263c7358a3460b509c04b3c509814a446001c4eaa4,0xa4858a12004270cd02141c0403f0e34e9316946191c55dc6862c71e,
     0x3c007088724e0b36094968634e98168060068bca1387207105258601,0xac9060b1c5c016603429e064c0a51cbe226262cfa300786020a48190,0x1c114820e9429216609809c44ccd5a347350034f1a7a045910e3c713,0xe0528632286001cbc334082c9975244ac056085a50e00f354234648,0x1640f142655291382c7130058ab70a481ac3e44735303460b6c7001b,
     0xae4c0a6866472d525863e0a78582020155094c49881d3003f0e34ea7,0x3e2ce84004c61a0a701b10e007338628c0b589d4968634e8116d8600,0x3499a3e8c58a0e087337d2cf0b1c5c016603428202943191cbdda0,0x8d485903c006354a346481c4d4960f142ad16ea8809678a130294735,0x1cbe7c7262d2915258abb]
  let pick (j : ℕ) := ((packed[j/32]?.getD 0) >>> (7*(j%32))) % 128
  exact certified_patterns 7 30240 52 24 18 rows pick (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) n hn hc

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private lemma lcm_7_class_19 (n : ℕ) (hn : 52 ≤ n) (hc : (n-52)%24 = 19) :
    sumWithLcm 7 n := by
  let rows : Array (ℕ × ℕ × ℕ × ℕ × ℕ × (Fin 7 → ℕ)) :=
    #[(18,53,720,60,0x2000002002,![1,4,3,4,1,3,2]),
     (24,71,360,180,0x2000000000000000000000000000002000000002,![1,2,10,4,1,3,3]),
     (28,91,360,180,0x2000000000000000000000000000002,![1,3,2,12,3,6,1]),
     (36,107,360,60,0x2002,![1,2,6,20,3,3,1]),
     (36,131,720,60,0x2002,![1,1,6,12,1,12,3]),
     (42,149,720,60,0x2002,![1,1,3,20,4,12,1]),
     (42,173,720,180,0x20000020000020000000022000000022000020002,![1,3,4,4,12,6,12]),
     (24,71,1440,180,0x80000000080000000000000000000080,![1,8,3,1,2,8,1]),
     (56,207,1440,180,0x2000000000002000000000000000002,![1,1,8,20,1,24,1]),
     (72,239,1440,60,0x2002,![1,1,24,20,1,24,1]),
     (21,62,360,180,0x22000002002000002000002002020002000022000,![1,3,6,4,2,3,2]),
     (18,53,360,60,0x20020000020000,![2,3,2,4,3,2,2]),
     (28,75,1440,360,0x800000000000000000000800000000800000000000000800000000000000000000820000000800,![4,8,3,1,3,8,1]),
     (21,50,360,180,0x20020000020000020020000020000000020000020000,![3,3,6,4,3,1,1]),
     (21,74,360,180,0x22000000002020020000000000020020000022000,![1,3,1,4,6,3,3]),
     (28,91,360,60,0x2000,![1,2,3,12,5,3,2]),
     (24,71,360,60,0x20020000020000,![1,3,2,12,3,2,1]),
     (24,95,360,180,0x2000020002000000000022000000022000022000,![1,3,1,4,3,6,6]),
     (21,86,1080,180,0x2000000000200000000200002,![1,1,3,4,2,1,9]),
     (28,75,360,180,0x20000000020000000020000000000020000000020000,![2,3,6,12,2,2,1]),
     (28,99,360,60,0x20020000020000,![1,3,1,12,3,2,6]),
     (14,49,360,180,0x20000000020000020020000020000000020000000000,![1,1,1,4,3,2,2]),
     (42,101,720,180,0x20000000000000000000000000000020000000002000,![3,12,6,12,5,3,1]),
     (42,125,1080,180,0x2000000000000000020000000002000,![1,3,9,20,2,6,1]),
     (56,127,1440,180,0x800000000000000000000000000000000000000800,![1,24,15,1,6,8,1]),
     (36,155,1080,60,0x20020000020000,![1,3,1,4,3,18,6]),
     (42,101,360,180,0x22000000002000000000000000000000000020000,![6,6,10,12,3,3,2]),
     (21,86,360,180,0x2000000002000000000,![1,1,1,4,5,3,6]),
     (21,44,1440,360,0x800000800000000000000000000000000000800000000000,![2,8,5,1,3,1,1]),
     (28,67,720,180,0x2000002000000002000000002000002000000000,![1,6,12,4,1,3,1]),
     (24,71,1440,180,0x800000000800000000000000000000800000800800,![2,8,1,1,3,8,1]),
     (36,107,1440,120,0x80000000000000000080000000,![1,8,3,8,12,3,1]),
     (28,123,720,180,0x20000000020000000020000000000,![1,1,1,4,3,12,6]),
     (63,224,1440,120,0x20000020000,![1,12,1,12,12,24,1]),
     (21,38,1080,180,0x20000200002000200002000002002000000000000000,![9,1,3,4,2,1,1]),
     (35,120,1800,36,0x2000002,![5,5,3,4,3,5,10]),
     (36,155,1440,120,0x2080000082000082000000002,![1,1,3,4,1,24,2]),
     (63,125,2880,120,0x400000000000000000400000400000,![8,1,48,1,1,3,1]),
     (63,149,2880,120,0x400000000000000000000000400000,![1,4,48,1,1,6,2]),
     (36,131,720,60,0x20020000000000,![1,3,1,12,6,12,1]),
     (42,101,360,180,0x22000000002000022000000000,![1,1,30,4,3,2,1]),
     (21,62,360,180,0x20000000020000020020000020000000020000000000,![2,1,1,12,3,1,1]),
     (63,176,1800,60,0x2000002,![10,1,15,20,1,15,1]),
     (36,83,720,60,0x20020000020000,![1,12,6,12,3,1,1]),
     (36,107,720,60,0x20020000000000,![1,6,3,12,12,1,1]),
     (21,74,360,180,0x2000000002000002002000002000000002,![1,1,6,4,2,1,6]),
     (28,115,720,180,0x2000002000000002000002000000000000002000,![1,1,3,4,3,12,4]),
     (21,86,1440,180,0x20000000020000020020000000000000000000000000,![1,2,1,4,3,2,8]),
     (24,47,360,180,0x22000000022000000000000002000000000,![6,6,3,4,3,1,1]),
     (24,71,720,180,0x2000000000000000000000000,![1,2,3,12,4,1,1]),
     (63,149,2880,120,0x4000000000,![1,3,48,1,6,1,3]),
     (21,50,720,180,0x2000000002000000000002000000000000002000,![6,1,4,4,2,3,1]),
     (42,77,720,180,0x20000000020000020020000000002000000000000000,![12,6,12,4,6,1,1]),
     (42,125,720,180,0x20000000002000000020000002002000000000000002,![1,1,12,20,3,2,3]),
     (42,161,1440,120,0x80000000000000000,![1,1,12,2,1,24,1]),
     (42,65,1440,360,0x800000000000000000000000000000000000800000000000000000800000000000000000,![6,24,1,8,1,1,1]),
     (42,89,1440,360,0x800000000000000000800000000000000000,![1,24,1,5,8,2,1]),
     (28,99,1440,120,0x800000800000000000000000000,![1,3,1,8,6,8,1]),
     (21,80,1440,360,0x80000000000000000000800000000000000080000000000000000000000000000000000000000,![1,1,3,1,6,8,1]),
     (42,89,1440,120,0x800000000000000000000,![12,12,2,1,6,8,1]),
     (28,67,1440,360,0x80000080000000000000000000000000000080000000000000080000000000000000000000000000000,![6,8,3,1,1,8,1]),
     (36,155,1440,120,0x800000800000000000000000000,![1,3,1,2,3,24,2]),
     (42,197,3240,180,0x2000000002000000000000000,![1,2,6,4,1,1,27]),
     (36,83,720,60,0x2002,![1,12,12,4,2,3,2]),
     (56,223,1080,180,0x20000000000000000000,![1,1,1,12,30,2,9]),
     (28,51,720,180,0x20000000000000000000000000000000000020000,![3,12,6,4,1,1,1]),
     (63,110,1440,120,0x800000000000800000,![6,24,24,1,6,1,1]),
     (63,152,2880,120,0x2000000000000000000,![1,1,48,5,1,6,1]),
     (28,123,720,180,0x20000,![1,3,1,4,1,6,12]),
     (56,231,4320,180,0x80000000000000000000000000,![1,8,1,5,8,24,9]),
     (63,251,2880,120,0x100000100000000000000000,![1,3,1,1,48,3,6]),
     (42,137,1440,360,0x80000000000000000000000000000000000000,![1,8,12,3,2,8,8]),
     (42,149,720,180,0x20000000000000000000000000020000000000000,![1,6,1,20,1,1,12]),
     (56,183,1080,180,0x2000000000000000000000000000000,![2,9,9,12,9,6,9]),
     (21,86,1800,180,0x20000000000000000000000000000000000020000,![1,3,1,4,1,1,10]),
     (42,149,720,180,0x20000000000000020000000000000000000000000000,![1,1,1,20,12,4,3]),
     (56,159,1440,180,0x2000000000000000000000000000000002,![1,1,24,20,1,8,1]),
     (42,113,1440,120,0x800000000000000000000,![2,12,8,5,6,8,1]),
     (56,151,2880,180,0x800,![1,24,1,5,16,8,1]),
     (36,59,2160,60,0x20000,![9,12,6,4,3,1,1]),
     (42,155,2880,360,0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000,![1,3,16,1,4,1,16]),
     (42,197,1440,360,0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000,![1,1,1,2,5,24,8]),
     (42,161,1440,360,0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000,![1,1,6,8,12,8,6]),
     (84,227,2160,180,0x200000000000000000000000000000000000200000000,![1,12,18,36,15,1,1]),
     (84,299,4320,180,0x200000000000000000000000000000000000000000000,![1,1,1,36,40,2,3]),
     (28,139,2880,360,0x2000000000000000000000000000000000000000000000000,![1,1,1,2,1,6,16]),
     (56,151,1440,180,0x20000000000000000020000000000020000000000000,![1,3,24,20,1,6,1]),
     (36,119,2880,120,0x10000000,![1,1,12,1,16,3,2]),
     (56,143,4320,180,0x8000000000000000000000000000000,![9,8,12,9,8,8,2]),
     (56,87,2160,540,0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,![1,36,12,4,1,1,1])]
  let packed : Array ℕ := #[0x342cc980014b962a10a13244480f1c3460b14240080e182840608080,0x284d32548545a318005224280a1f3c280153a4481c164408e1a18d8a,0x2e101a028017a95c3d68b329d62b2a4480616454003aa832452a0aa7,0xee5c374a45b0b1a4c00a5c848040615aa868399a4642c8151c358b0,0x244571f3a9d62b5288abc16ece00740870d0c445300080a300ad4595,
     0x3cb4a42830171506fc0806aa1a087c2c80a50547333c705bd2a00813,0x184452216440b00a5cd025a2cc9200aca8e284c1bf7444823864548b,0x1654e8070de3248a38686242913448e45856a00ac4284e09f5c3c00d,0x921a424342c83000bd4b02a10a130e01d158ee460b149d6202844829,0x6a4483001313303c5458d0f2da966844a0b942802b1ccc8040688a88,
     0x1c3431b14685a028008172c5409f324962b6c3869316297003aa8305,0x3c101955a448264a44a8b284c00a5c84e8406fc5002af26bb382c802,0x2a38693905cb1f3ce402f524482d16440b05c54e980c2cca800ad506,0xc15a8b2a9ca13824480f163460014890a47d302b5500873348c85a2,0x325402b18488040680a0c5ea51153a2c83000e988e1a1018a0e02718,
     0x290d229163d68084de3242a4483000d54303af85ca14a0a8e2844e0b,0x6fc0801a4cd8a5c2c8275814b9a3cb45bd24008151c4409f329d620,0x3b4062f522cabc00ae7c63c0870d0c445226844a0b0ad40150ee5204,0x83017153aac3484868588a200829345569f3c2403a2a448131629730,0xf15300a101820e02a264b4ca8b1a4d6352c448231644500a438a24,
     0x3c705bd0e386863628d0b32e40052e58a84284c9555c3c70d182c530,0x500082a0c440a82a9ca134c9521516e460014890a0284480a0054eb0,0x664590b445470d0f20b840680a005ea570f5a2c82758aca883c185bd,0x1424020284483516540b070dd2d36c2c69300297213a101856a4480e,0x1c4481c1644a80284c9245c3cea758ad4a22af05bb38008021c3431f,
     0x6fdd34ace61a4522c830290a0b05c541bf0e01aa868f1f0b9429415,0x2b10a138244830003463014885880f30297344568b324802b2a38813,0x182c5275880a0c3ca45953a008378c4408e1a1890a44d12181615a80,0xac7333c101a22a448069044d0b3a2402f5268a84284c08074563a3,0x1a4c58a5c0082a0c15a9f3cb40574c4481516340b06a59a20282e50a,
     0x1400abc9aece0b320870d0c4451a1644a000a5cb15ace4c9258adb0e,0x3a4430b32a002b541880406556b384992a42a2c83000297303a101bf,0xad54021ccd2321688a8e1a4e4172c4483000bd4b03cb45bd8301715,0xe386840628080ace43056a2caa7284e0a55c3c58d1800522424409f,0x16445302a38a13382cc9500ac6123c101a028448294454e8b3c7003a,
     0xb2547240d2cca75880a4348a458f5a008378d60a9f3c24035504483e,0x282c83000558b048101bf0e00693362970b3a9d6052e4482d1644900,0xe8ab0284c58a5c3ced0184548b2af002b9f188021c343121489a20,0x3ce45ca140080e284409f5c54eab0d2121a16f28805ea4d155a44830,0xa8992d32a2c69358d4b34]
  let pick (j : ℕ) := ((packed[j/32]?.getD 0) >>> (7*(j%32))) % 128
  exact certified_patterns 7 30240 52 24 19 rows pick (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) n hn hc

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private lemma lcm_7_class_20 (n : ℕ) (hn : 52 ≤ n) (hc : (n-52)%24 = 20) :
    sumWithLcm 7 n := by
  let rows : Array (ℕ × ℕ × ℕ × ℕ × ℕ × (Fin 7 → ℕ)) :=
    #[(18,54,360,60,0x2000002002,![1,1,6,4,2,3,1]),
     (28,68,360,180,0x2000000002000000002000002000000002,![3,6,3,12,1,2,1]),
     (30,90,1800,36,0x22000022,![5,5,3,4,3,5,5]),
     (28,116,720,60,0x2000002002,![1,1,6,4,1,3,12]),
     (42,126,360,60,0x20020000002002,![3,6,6,12,6,6,3]),
     (21,45,1440,120,0x80000000000000000000000080,![3,8,3,2,1,3,1]),
     (42,174,720,60,0x2000002002,![2,2,6,4,4,12,12]),
     (18,66,1440,120,0x800,![1,3,1,1,3,8,1]),
     (21,81,1440,360,0x800,![1,1,2,2,6,8,1]),
     (21,63,720,60,0x2000002002,![1,2,6,4,4,3,1]),
     (18,54,360,60,0x20020000020000,![1,3,2,4,6,1,1]),
     (24,72,360,180,0x22000000000000020000002000000000000022000,![1,3,2,12,2,3,1]),
     (21,51,360,60,0x20020000020000,![3,6,2,4,3,1,2]),
     (21,75,720,180,0x20000000000000000000000000020000000020000,![1,3,1,4,4,6,2]),
     (24,48,360,180,0x20000000000000000000000000000020000,![6,6,3,4,2,2,1]),
     (28,28,2880,360,0x20000000000000000000000000000000000020000,![16,6,2,1,1,1,1]),
     (28,52,1080,180,0x20000000000000000000000000020000000020000,![9,6,3,4,3,2,1]),
     (14,34,360,180,0x2000000002000002002000002000000002,![3,1,3,4,1,1,1]),
     (36,108,720,60,0x20020000002002,![1,3,12,4,12,3,1]),
     (18,42,1440,120,0x80000000000000000080000000,![1,8,3,1,1,3,1]),
     (14,50,360,180,0x20000000020000020020000020000000020000000000,![1,1,1,4,3,1,3]),
     (42,102,720,60,0x20022000022002,![3,12,12,4,3,6,2]),
     (42,150,360,60,0x2000002000,![3,2,3,12,10,6,6]),
     (28,100,1440,360,0x800000800000,![1,8,1,1,6,3,8]),
     (28,68,1800,180,0x2000000,![5,5,6,4,2,5,1]),
     (42,150,360,60,0x20000000020000,![1,3,2,4,30,1,1]),
     (21,75,720,180,0x20000000000000020000000002,![1,1,3,4,6,4,2]),
     (24,96,360,180,0x2000020000000000000020000000002000002000,![1,2,2,4,3,6,6]),
     (42,150,1080,180,0x200000000200000,![1,1,9,12,9,1,9]),
     (42,114,1440,180,0x880000000800000000000000000000000000800000,![2,8,12,8,3,8,1]),
     (21,63,720,60,0x20020000020000,![1,3,4,4,6,2,1]),
     (28,76,360,180,0x20000000000000020000000000020020000000000,![1,6,3,12,3,2,1]),
     (28,100,360,180,0x20000000000,![1,2,1,12,3,6,3]),
     (28,124,1800,180,0x20000000020000000020000000000,![1,1,1,4,6,5,10]),
     (28,92,1440,360,0x80000000080000080000000000000000080000000000080000000080,![1,8,3,2,2,8,4]),
     (36,156,3600,60,0x2000000000,![1,2,3,4,4,12,10]),
     (42,126,1080,180,0x200000000200000000000000000000000000200000000,![1,1,1,36,1,1,1]),
     (21,75,360,60,0x2000002000,![1,1,3,4,5,6,1]),
     (28,128,2880,360,0x400000000000000000000000000000000000400000000000000,![1,2,4,1,1,3,16]),
     (42,186,1440,120,0x80000080000000000,![1,1,3,1,8,24,4]),
     (42,90,1440,120,0x800000000000,![1,24,2,1,12,1,1]),
     (28,92,720,60,0x2000002002,![1,1,6,12,1,3,4]),
     (28,100,360,180,0x20000020000000020000000000000000000,![1,1,3,4,15,3,1]),
     (21,51,1440,120,0x2000000000000000002,![1,8,3,4,1,3,1]),
     (36,60,1440,120,0x800000000000000000,![2,24,2,3,3,1,1]),
     (42,162,1440,120,0x80000000000000000,![1,1,12,1,2,24,1]),
     (56,168,4320,90,0x8000200000000,![1,8,1,36,1,8,1]),
     (42,66,1440,120,0x800000000000800000,![4,24,8,1,3,1,1]),
     (42,114,1440,360,0x800000000000000000000000000000800000000000000000,![1,24,1,1,2,1,12]),
     (24,72,360,180,0x2000000000000000000000020000000000,![1,2,3,12,3,2,1]),
     (21,45,1440,360,0x800000000000000000000000000000000000800000000000000000000000000000000000000000,![2,8,4,2,3,1,1]),
     (28,68,1440,360,0x80000080000000000000000000000000000080,![1,8,6,8,2,2,1]),
     (21,39,360,180,0x20000000000000000020000000000000000000000000,![6,6,1,4,2,1,1]),
     (21,87,1440,180,0x20000000000000000000000000000000000000000000,![1,1,2,4,3,2,8]),
     (28,100,1440,360,0x800000000000000000000000000000800000000000000000000000800000000000000000000000000000000,![1,1,10,1,3,8,4]),
     (21,87,360,180,0x2000000000000000002,![1,1,2,4,1,6,6]),
     (21,81,1440,360,0x80000000000000000000000000000000000080000000000,![1,1,3,2,4,8,2]),
     (28,100,1800,180,0x20000000000000000000000000000000000000,![1,5,2,4,6,5,5]),
     (42,78,720,60,0x20020000020000,![12,12,4,4,6,2,2]),
     (63,153,2880,120,0x2000002000000000000000000,![1,1,48,1,8,3,1]),
     (42,102,1080,180,0x200000000200000000000000000000000000000,![9,1,9,12,9,1,1]),
     (21,87,1080,180,0x200000000200000,![1,1,3,4,1,2,9]),
     (21,39,1080,180,0x200000000002000000000000000000,![9,2,1,4,3,1,1]),
     (28,76,1440,360,0x800000000000000000800000000000000000000000000000000000000000000000,![1,8,2,8,6,2,1]),
     (28,140,2880,360,0x2000000000000000000000000000000000002000000000000000000000000000000000000000000000000,![1,1,1,1,2,6,16]),
     (84,288,8640,120,0x100000000000000000,![1,6,18,1,48,9,1]),
     (36,156,1440,120,0x80000080000000000,![1,1,3,1,5,24,1]),
     (42,138,1440,180,0x80080000000000000000000000000000000000800,![1,8,3,8,12,8,2]),
     (28,44,1440,360,0x2000000000000000002000000000000000000000000000000000000000000000000000000000080,![8,8,6,3,1,1,1]),
     (42,150,720,180,0x20000000000000000000000000000000000000000,![1,3,10,12,1,3,12]),
     (63,228,2880,120,0x100000000000000000000000000000,![1,3,5,4,48,1,1]),
     (28,68,1440,360,0x80000080000000000000000000000000000000000000000000000000000000000000000000000000000,![8,3,6,1,1,8,1]),
     (28,68,1080,180,0x2000000000000000000000000000000000000000,![9,1,5,4,3,3,3]),
     (21,39,1080,180,0x2000000000000000000000000000000000,![9,1,3,4,1,2,1]),
     (36,60,3600,60,0x20000,![10,12,4,4,3,2,1]),
     (63,150,2880,120,0x400000000000000000000000000000,![1,1,48,4,5,3,1]),
     (28,68,1440,360,0x80000000000000000000000000000000000000000000000000000000000000,![1,8,10,1,4,3,1]),
     (28,124,1440,360,0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000,![1,1,1,3,6,8,8]),
     (84,216,2880,360,0x400000000000000000000000000000000000000000000000000000000000000000000000,![1,1,48,20,12,1,1])]
  let packed : Array ℕ := #[0x2a28c170058215284c911203c18e1a3058a122000704182840608080,0x247c82446505172200482448501f0478014027489c146c11a1844c89,0x854902540029e06a528a5008927286c111141018002983163c54a25,0x4c08af5c0968a187c00906a4093241421544b159138285940030119,0x6e6c1a902d89353cd0a331445900060868c226c48e00858862c10514,
     0x449401f203c19424088800855d337228b1e24512ab044c5382800591,0x7edd8be146c1060a1018202288bd00f0a0d184cc842ae858e766cf0a,0x145008022bd24282686113224aba30985160800a023a4484006a400c,0x3a4628406280c40058f15289491f2001e1486d888a1208921406c11e,0x86c10e00458a48c5050c0464215740950a0a780294a75413249ca43,
     0x243089912545215400b042a505b022f49275a3461f14241800208305,0x2c789144aac58e486ca0a544400906a40c42408f00291ce913828182,0x28006023210aba04d80053cd18a5146c84006524022228215011dc86,0xc5820a2808911206c19314305801325133881828406a40ab227053e,0x705001722dc493248501f6a7819402288b2001c10d1844c892a00c17,
     0x54ec29e14a52805009727286c11100118ba02985163c54a25567c80a,0x2409680187db8906280822414215044c5117a005941a305990854921,0x2d9d823c28a330046524064c90c226448e746c58a2c1001404748af,0x203c19424748c508545337200b1e2a512ab04c803c290d891146c1a9,0x1c1060a1018202008cb4918a0a1808c842a6c1131414f004494e9f,
     0x227053804686113224a8a30980160854a13244484006b068c7e28488,0x6000c40c6cf15289491f209119414d88801209121406c10e005189d,0x564458a7c5000c046421524095000a781a94a29402249ca4c0444504,0x12540215419884145013022bd7025a2861f00241a9024c905085458e,0x4a6c11314e0a005445b8906a40c424d4f34291c51164001821a30899,
     0x3210aba9ab1d853c285a5007c84006509022200215751dc8a2c78914,0x2808e91206c18e00318b712f85330418284060808a22f403c2834613,0x2228482248501f047851402008af486c59a1844c892ae8c171458200,0xa529d504c927290c5918a1018a02980163c54a25247c8007852197,0x187c50906000820c142150468011969189414301190855d02542829e,
     0x3c00a333a44e0a060890c226c49514845802c10a9486c08bd249d68d,0x900888a08540337218b1e24512ab9cb1242282859100241a902d8902,0xa101a902ac89c14f8a001808c842a6c10e00158b4449451f203c194,0x4346113224a8030983160828a022444840064c50c7e004c9446c586,0x146cf15289559f2029c1400d88b7124c921407c58e065008a22c8007,
     0x785068c7e64215248553b0a785294a014025c9ca4c044400406e98c4,0x5428b04005011d22bc9025a0061f6e2418a0208905086c1131444580,0xf0a43544450906a40c47608f0a291c011949019324308991255d42,0x44c5053c005a53a6c840065091d2314215151dc802c78a944a6c10e,0x232d24628286023210aba]
  let pick (j : ℕ) := ((packed[j/32]?.getD 0) >>> (7*(j%32))) % 128
  exact certified_patterns 7 30240 52 24 20 rows pick (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) n hn hc

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private lemma lcm_7_class_21 (n : ℕ) (hn : 52 ≤ n) (hc : (n-52)%24 = 21) :
    sumWithLcm 7 n := by
  let rows : Array (ℕ × ℕ × ℕ × ℕ × ℕ × (Fin 7 → ℕ)) :=
    #[(18,55,360,60,0x2000002002,![2,2,3,4,2,3,2]),
     (24,73,360,60,0x2000002002,![1,2,3,12,2,3,1]),
     (28,93,360,60,0x2000002002,![1,3,6,4,6,6,2]),
     (36,109,720,60,0x2002,![1,1,12,12,3,6,1]),
     (42,127,360,180,0x2000000002000000000000000000000000000002,![6,1,10,12,1,6,6]),
     (42,151,720,180,0x2000000000002002000002000002002,![1,1,6,12,12,6,4]),
     (42,175,720,180,0x20000000002002000002000000002,![1,1,6,4,12,6,12]),
     (24,73,1440,180,0x80080000080000000000000000000080000000080,![1,8,3,1,1,8,2]),
     (28,69,1440,120,0x80000000000000000080000080,![1,8,6,8,1,3,1]),
     (36,61,1440,120,0x80000080,![2,24,3,2,1,3,1]),
     (21,64,360,180,0x22000002002000002000002002020002000022002,![1,3,6,4,1,3,3]),
     (18,55,360,60,0x20020000020000,![1,3,3,4,3,2,2]),
     (21,52,360,180,0x20022000022002000020000002000020000000022000,![3,3,6,4,1,3,1]),
     (21,76,720,180,0x20000000000000020000000000020000000020000,![1,3,2,4,4,1,6]),
     (24,73,360,180,0x20020000000000000000000000000000000000020000,![1,3,2,12,2,2,2]),
     (36,109,1440,120,0x800000000000000000800,![1,3,12,8,3,8,1]),
     (21,88,1080,180,0x20000020020000000000200020000200002,![1,1,2,4,3,1,9]),
     (14,35,360,180,0x2000000002000002002000002000000002,![2,2,3,4,1,1,1]),
     (36,133,720,60,0x2000002000,![1,1,3,12,6,12,1]),
     (42,79,720,180,0x20002000022000000022000000002000002000002000,![12,6,12,4,4,3,1]),
     (42,103,720,180,0x2000000000000000000000000002000,![12,1,1,20,1,6,1]),
     (36,61,1440,120,0x20000000020800020800000020000,![2,24,1,4,3,1,1]),
     (28,101,1440,360,0x800000000000000800000000000000000000000000000800000800000,![1,8,1,1,3,8,6]),
     (42,55,1440,360,0x20000,![8,24,5,2,1,1,1]),
     (21,40,1440,180,0x2002000002000000002,![8,2,3,4,1,2,1]),
     (42,151,720,60,0x20020000020000,![1,3,4,12,12,4,6]),
     (21,52,360,180,0x20000000020000000020000000000,![2,6,3,4,3,2,1]),
     (24,49,360,180,0x22000022000000022000000000020002000020000,![6,6,3,4,1,3,1]),
     (24,97,360,180,0x20000000000000022000000022000000000,![1,1,3,4,3,6,6]),
     (21,46,1440,360,0x800000000000000000000000000000000000800000000000,![1,8,6,1,3,1,1]),
     (28,53,720,180,0x20000000000000020000020000000020000020000,![4,12,3,4,3,1,1]),
     (28,77,360,180,0x20000000000000020000000000,![1,1,15,4,3,2,2]),
     (28,101,360,180,0x20000000000,![1,1,2,12,3,6,3]),
     (63,202,3600,60,0x20000,![1,12,10,12,12,10,6]),
     (63,226,1440,120,0x20000,![1,6,12,12,12,8,12]),
     (36,85,720,60,0x2000002002,![1,12,6,12,1,3,1]),
     (36,157,2160,60,0x2000000000,![1,1,3,4,6,12,9]),
     (63,127,2880,120,0x400000000000000000400000400000,![6,3,48,1,1,3,1]),
     (28,77,360,180,0x20020000000000000000000000000020000000000000,![1,6,3,12,2,3,1]),
     (36,109,360,60,0x20020000000000,![1,3,3,20,6,2,1]),
     (21,76,360,180,0x2000002000000000000002002000000000002000,![1,1,3,4,6,3,3]),
     (21,40,1080,180,0x20000000000000200000000020000000000000000000,![9,1,2,4,3,1,1]),
     (21,64,360,180,0x20020000020000000020000000000,![1,1,2,12,3,1,1]),
     (28,45,720,180,0x2000000002000000002000000000000000,![6,12,3,4,1,1,1]),
     (28,69,360,180,0x2000000000000002002000000000000000,![1,6,6,12,1,1,1]),
     (24,73,360,180,0x20000000020000020000000020000000000,![1,1,10,4,3,2,3]),
     (36,85,720,60,0x20020000000000,![2,12,4,12,3,1,2]),
     (36,133,720,60,0x20000000000000,![1,6,1,12,3,1,12]),
     (24,73,1440,180,0x800000000000000000000800000000800000000800,![1,8,2,1,3,8,1]),
     (21,40,360,180,0x20000000020000000000000000000000000,![6,3,5,4,1,1,1]),
     (36,61,1080,60,0x2000002002,![6,18,3,4,1,3,1]),
     (42,103,720,60,0x20020000000000,![1,12,4,20,3,1,1]),
     (42,127,720,60,0x20020000000000,![1,6,1,20,12,1,1]),
     (56,249,2160,540,0x20000000000,![1,1,1,4,12,36,1]),
     (42,103,720,180,0x2000000000000002,![1,1,30,4,1,4,1]),
     (42,127,720,180,0x2002000000000000000,![1,1,12,20,1,4,3]),
     (35,90,1800,36,0x20000020,![10,5,3,4,3,5,5]),
     (42,187,1440,360,0x80000000000000000080000000000000000000000000000000000080000000000000000,![1,1,1,8,1,24,6]),
     (42,67,1440,120,0x800000800000000000,![6,24,1,6,3,1,1]),
     (72,193,1440,60,0x20020000000000,![1,24,1,20,24,1,1]),
     (42,55,3240,180,0x20000000020000000000000000000,![27,1,1,4,6,2,1]),
     (21,82,1440,360,0x80000000000000000000000000000080000080000000000000000000000000000000000000000,![1,1,3,1,5,8,2]),
     (28,45,1440,360,0x80000000000000000000000000000000000000,![8,8,6,2,2,1,1]),
     (28,117,720,180,0x2000000000000000000000000000000000002000,![1,1,1,4,6,12,3]),
     (63,253,2880,120,0x100000100000000000000000,![1,3,1,1,48,1,8]),
     (63,154,1440,120,0x2000002000000000000000000,![1,24,12,12,1,12,1]),
     (63,229,2880,120,0x10000000000000000000,![3,1,6,1,48,3,1]),
     (56,113,1800,180,0x2000000000000000000000000,![1,30,6,12,1,5,1]),
     (28,101,360,180,0x20000,![1,3,2,4,10,6,2]),
     (63,202,1800,60,0x20000020000000,![1,15,1,20,15,1,10]),
     (63,268,1440,120,0x80000000000080000000000,![1,1,6,1,24,24,6]),
     (63,229,2880,120,0x100000100000000000000000000000,![1,6,1,4,48,1,2]),
     (42,139,1440,120,0x80000000000000000080000000,![1,8,6,5,8,12,2]),
     (42,163,1440,120,0x80000000,![1,8,6,1,2,12,12]),
     (56,185,1080,180,0x2000000000000000000000000000002,![1,9,10,12,9,6,9]),
     (42,91,1440,120,0x800000000000,![1,24,1,2,12,1,1]),
     (36,97,2880,120,0x4000000000000000000000,![2,3,16,1,12,1,1]),
     (42,199,4320,360,0x200000000000000000000000000000000000000000000000000,![1,1,1,2,4,24,9]),
     (84,205,2160,180,0x200020000000000000020000000000000000000000000,![1,12,30,36,1,3,1]),
     (56,209,1440,180,0x80000000000000000000000000000000000000080,![1,8,6,1,15,24,1]),
     (42,115,1440,120,0x80000000000000000000000000,![1,8,12,10,5,3,3]),
     (56,129,1440,180,0x20000000000000000020000000000020000000000000,![1,24,1,20,8,1,1]),
     (56,177,1440,180,0x20000000000000000000000000000000020000000000,![1,8,1,20,24,1,1]),
     (63,226,2880,120,0x20000000000,![1,6,1,5,48,1,1]),
     (42,163,1440,360,0x80000000000000000080000000000000000000000000000000000000000000000000000,![1,2,8,5,1,24,1]),
     (28,29,2880,360,0x20000000000000000000000000000000000000000,![16,6,1,2,1,1,1]),
     (28,93,1440,360,0x80000000000000000000000000000000000000000,![1,8,3,1,3,8,4]),
     (63,151,2880,120,0x400000000000000000000000000000,![1,1,48,3,6,3,1]),
     (84,217,2880,360,0x400000000000000000000000004000000000000000000000000000000000000000000000,![1,1,48,24,3,6,1]),
     (28,101,360,180,0x20000020000000020000000000000000000,![1,1,3,4,15,2,2]),
     (56,185,2880,180,0x80000000000000000000000000000000000000000,![1,8,16,5,1,24,1]),
     (56,153,1080,180,0x20000000000000,![9,6,9,12,9,9,2])]
  let packed : Array ℕ := #[0x302cb960014a942648191203c7021a3008b14240080e182840608080,0x4e980a548485a3220051b448501f3c280020e7089d167009b3444c8a,0x68cc1a3640082a620960b60bd3ae2a71691167008058ac30554a49a8,0xe3c8ba4ae408b187c00a2a09c120615bb626546116a2d49b006809b,0x202808258ad3ae0ea521216459007a0868c227051b00f009b0adc5bb,
     0x60240263d01f82068c88068cc9887c2c70a4e4d40c60745bd0e00711,0xe70518167009b0a10a02502c8900108a8d18981b4663c71b824008b,0x160808022560478c346114e280938a485a3640099b8844f437e0801a,0x9444cb4662d61b004009b26a01a66401ec9905888b14bd3ae407082a,0x87169b004409b8f3058c0e3da33271408b3c280025032592068d908,
     0x4e6889914605bb0e0071b284c09b22413ae0e34612162990070ac305,0xa49493503c71b4ae408b604400a0e0962b068c5009ce26913a2c702,0x6400d2632d19d261440105471688167009b7e0a450222da33013ca86,0xc15b8b60bd3913c71f821670080145698894182b74e0808c22485a9,0x7b240162240512068d01f3c55482702c89b00f409b184418a6401e16,
     0xf04812160960096ea039a87169100d008258ac5bb143c9a8189808b,0x68c080347cf0a302c72b4e14a9460a0591200071b1a3009b68cd3ae,0x58ae090542e7080044ac08e086a3223c51b271408b60240130f448ba,0x3d55f824eb88996848588640081b624d40c602403d0e716911628082,0xe009b0a1018264008d74b1e70b60993b466716961670500aca0626,
     0x22745bb0e3cd11322808b2f440052a5099206448437e0868cb02c51b,0x660161b0c1409b26a13a60e95212168c88014611084070f0a000809b,0x184408b522401a0e65a33068c08020a9882582c72f4eb8a8860445b4,0x142403c0e702b7167009b22e92b98c2c61f0028a8270481856e3c71b,0x507169d1670080b24480a300962b4eb80a948485916401e821a30899,
     0x6d19d27856090542d69b009809b7e081a32201a33273ed0b6029393,0x273e2113c71f82006809b14605880e3c284280940b22400422a34626,0x222c52f4eb904120a85820e0089b811c09b184538a0e4e292168d900,0x940c96481a3643c71132d008b58ac0100ec49a806980807b26416,0x184858a6401c1b0c1423660240110e716d2167009b68cc9c5b22cf0a,
     0x14027089a44e8b600939a227051816700800a54a13b7448904eb808d,0x914088b68cc0082a18292524d40cb0552b9a82d691002808258ac1a3,0xadd3820e3089216a59003498cb4667169b004009bad305a63c3df82,0xe34611062808079443056e2c72f4e44f257e0858c0e0051ba6e009b,0x167051b26a06263a2dec900588901448188403c71b520808b222403d,
     0x845468c0c65a334eb80c12048582580259b80e6a086044034660962b,0xb22d69b004c09b22e81a36400d1f3c28c0b60ad3852a716a81644080,0xf409bb24458a0e0962b824008b9ce00112b023821a8c89914549c5,0x61445bb1400728189809b7e093ae2265a12168d9002011893507169b,0x235d2c79c2c7264ed1993]
  let pick (j : ℕ) := ((packed[j/32]?.getD 0) >>> (7*(j%32))) % 128
  exact certified_patterns 7 30240 52 24 21 rows pick (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) n hn hc

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private lemma lcm_7_class_22 (n : ℕ) (hn : 52 ≤ n) (hc : (n-52)%24 = 22) :
    sumWithLcm 7 n := by
  let rows : Array (ℕ × ℕ × ℕ × ℕ × ℕ × (Fin 7 → ℕ)) :=
    #[(18,56,360,60,0x2000002002,![1,1,6,4,1,3,2]),
     (21,77,360,180,0x22000000000000020000002000020022000022002,![1,3,1,4,3,6,3]),
     (28,94,360,180,0x2000002000000000000000000000000000002002,![1,1,3,12,6,3,2]),
     (42,104,360,60,0x2000000002,![1,1,30,4,1,3,2]),
     (42,128,720,60,0x2002,![1,1,12,20,1,3,4]),
     (42,152,720,60,0x2002,![1,1,12,12,1,3,12]),
     (42,176,720,180,0x2000000000002002000002000000002,![3,2,3,4,6,12,12]),
     (42,200,1440,180,0x2000000000000000002,![1,1,3,4,8,1,24]),
     (63,203,2160,60,0x2000002002,![1,1,12,36,1,6,6]),
     (21,41,1080,180,0x20002200000002200020000000000000000000002000,![9,2,1,4,1,3,1]),
     (21,65,360,180,0x2000002002020002000002002000002000002000,![1,2,6,4,3,3,2]),
     (18,56,360,60,0x20020000020000,![1,3,3,4,3,1,3]),
     (24,74,360,180,0x20000000020000020020000020000020020000022000,![1,3,1,12,3,3,1]),
     (21,53,360,180,0x20000000020000020020000020000000020000020000,![2,6,3,4,3,1,2]),
     (24,50,360,180,0x20020000002000000002000020002020022000020000,![6,3,6,4,3,1,1]),
     (28,30,2880,360,0x20000000000000000020000000000000000000000000000000000020000,![16,6,1,1,2,1,1]),
     (12,38,360,180,0x20000000020000020020000000000000020000000000,![1,1,1,4,3,1,1]),
     (14,36,360,180,0x2000000000000002002000002000000002,![1,3,3,4,1,1,1]),
     (36,110,720,60,0x2002,![1,1,6,20,4,3,1]),
     (36,134,360,60,0x2000002000,![1,1,3,12,10,3,6]),
     (24,74,1440,180,0x800000000800000000000800000000800000800800,![1,8,1,2,3,8,1]),
     (42,104,720,180,0x20020000000000000020000000000020000000002000,![3,12,6,12,2,6,1]),
     (36,62,720,60,0x20020000020000,![12,3,12,4,3,1,1]),
     (36,134,1440,120,0x20000,![1,3,5,1,15,8,3]),
     (28,70,1800,180,0x2000000000000000000000000002000000,![5,5,6,4,1,5,2]),
     (21,41,360,180,0x2000000000000002002000002000000000,![6,2,6,4,1,1,1]),
     (42,152,1080,60,0x20020000020000,![1,6,1,12,3,18,1]),
     (24,74,360,180,0x2000000002000002000000002000000000,![1,1,3,12,5,1,1]),
     (24,98,1440,180,0x2000000000000000000002000000002000002000,![1,1,1,4,8,3,6]),
     (24,98,1080,180,0x20000020000000000000000020000000000,![2,1,1,4,6,1,9]),
     (28,70,360,180,0x2000000000000000000000002000002000000000,![1,3,15,4,1,3,1]),
     (35,115,1800,36,0x20000000,![5,5,3,4,3,10,5]),
     (21,65,720,180,0x20000000000000,![1,3,4,4,4,4,1]),
     (36,110,4320,120,0x80000000000000000080000000,![1,8,3,8,9,6,1]),
     (28,126,720,180,0x20000000020000000020000000000,![1,1,1,4,6,3,12]),
     (63,227,2160,60,0x20000020000,![2,6,10,12,12,9,12]),
     (36,86,1440,60,0x2000000002,![2,1,24,4,1,3,1]),
     (42,188,1440,360,0x80000000000000000000000000000000000000000000000000000000000080000000,![1,8,1,1,4,3,24]),
     (28,78,360,180,0x20020000020000000020000000000020000000000000,![1,6,3,12,2,2,2]),
     (36,110,360,60,0x20020000000000,![1,3,3,20,6,1,2]),
     (42,80,720,180,0x20000000020000020022000000000000002000000000,![12,6,12,4,3,4,1]),
     (72,194,1080,60,0x200000200200000,![18,1,1,36,6,1,9]),
     (28,46,720,180,0x2000000000000000002000000000000000,![12,2,6,4,1,2,1]),
     (21,83,1440,360,0x80000000000000000000800000000000000080000000000000000080800000000000000000000,![1,1,3,2,3,8,3]),
     (42,140,1440,360,0x80080000000000000000000000000080000000000,![1,8,3,10,8,8,4]),
     (21,89,1080,180,0x20000000020200000000200000000200002,![1,1,2,4,2,2,9]),
     (48,170,1440,90,0x20000800000,![1,8,1,12,12,8,6]),
     (21,65,360,60,0x20000020000,![1,3,5,4,3,2,3]),
     (63,179,1080,60,0x200000200200000,![9,6,1,36,1,1,9]),
     (48,98,1440,90,0x800020880000000080,![4,24,6,4,1,8,1]),
     (63,143,1440,60,0x2000002002,![12,12,12,12,8,3,4]),
     (42,152,4320,180,0x200000000000000,![1,1,8,12,10,1,9]),
     (21,53,720,60,0x2000002002,![2,4,6,4,1,3,1]),
     (36,62,1440,120,0x800000800000000000,![1,24,3,3,3,1,1]),
     (42,164,1440,120,0x80000080000000000000000,![1,1,12,1,1,24,2]),
     (42,188,1440,360,0x80000000000000000,![1,1,1,3,8,24,4]),
     (56,114,2880,180,0x10000000010000,![16,6,15,1,16,1,1]),
     (63,89,1440,120,0x800000800000000000,![24,24,1,1,6,6,1]),
     (56,130,2160,180,0x20000000000000000020000000000020000000000000,![12,3,2,36,1,1,1]),
     (28,126,1440,360,0x800000000000000000000020000,![1,3,2,1,1,8,12]),
     (36,158,1440,120,0x800000800000000000000000000,![1,3,1,1,3,24,3]),
     (36,158,1440,120,0x80000000000000000000002,![1,1,3,1,4,24,2]),
     (42,80,4320,180,0x200000000000000000200000000000000000000,![9,9,8,12,2,1,1]),
     (36,86,720,60,0x20000020000,![1,12,5,12,3,2,1]),
     (28,102,360,180,0x20000020000000020000000000000000000,![1,1,3,4,15,1,3]),
     (21,47,1440,360,0x800000000000000000000000000000800000800000000000000000000000000000000000000000,![1,8,5,2,3,1,1]),
     (42,128,1440,90,0x800000000020000800800,![1,8,1,20,3,8,1]),
     (21,77,1440,360,0x2000000000000000002000000000000000000000000000000000000000000000000000000000000,![1,1,3,4,3,8,1]),
     (28,78,1440,360,0x800000000000000000800000000000000000000000000000000000000000000000,![1,8,4,1,12,1,1]),
     (42,116,1440,360,0x800000000000000000000000000000000,![2,8,10,10,3,8,1]),
     (84,422,2880,120,0x80000080000080000000000,![6,1,3,1,1,24,48]),
     (63,155,2880,120,0x2000002000000000000000000,![1,1,48,2,4,6,1]),
     (42,128,720,180,0x20000000000000000000000000000000000000000,![1,6,6,12,12,4,1]),
     (28,54,1080,540,0x20000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000,![3,9,9,4,1,1,1]),
     (36,98,2880,120,0x4000000000000000000000,![1,3,16,6,6,3,1]),
     (56,186,1440,60,0x80000000,![1,8,15,6,1,24,1]),
     (42,140,1440,120,0x800000000000000000000,![1,6,2,12,12,8,1]),
     (42,116,1440,360,0x80000000000000000000000000000000000000000000000000000000,![1,8,3,24,1,4,1]),
     (28,78,720,180,0x20000000000,![1,2,12,4,6,2,1]),
     (84,254,1080,180,0x200000000200000000000000000000000000000000000,![1,1,30,36,1,9,6]),
     (42,104,4320,180,0x200000000000000000000000000000,![9,1,8,12,10,1,1]),
     (28,54,720,180,0x20000000000000000000000000,![4,12,3,4,2,2,1]),
     (21,47,1440,360,0x800000000000000000000000000000000000000000000000000000000000000000,![2,8,2,4,3,1,1]),
     (42,80,1440,360,0x2000000000000000000000000000000000000000000000000000000000000000000000000000000,![12,8,6,10,1,4,1]),
     (56,114,3600,180,0x2000000002000000000000000,![1,15,30,4,4,1,1]),
     (42,110,2880,360,0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000,![1,3,16,16,4,1,1]),
     (42,164,1440,360,0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000,![1,2,1,12,12,8,6]),
     (63,152,2880,120,0x400000000000000000000000000000,![1,1,48,5,1,6,1])]
  let packed : Array ℕ := #[0x322cc170014b15284c911203c60e023460b14240080e182840608080,0x4e98b0e4a4c5a4200050e4688821288001f3c7488e1670d811a44d0a,0x625492260016af12b880b28b53ab2cb061116715803ca8329200d401,0x76e88b970ddb0b1a9800a2c74613241480362d5a11662c6320034d8e,0x5a7080230c13bf2c24f93164480056f80bd22745090088d8e0a105bc,
     0x2804026723de823c908808455429202c60e06a00b429045bc6c0200e,0x887450e1670d8e0a10182862c8ad00fcb01289894220a060e627060b,0x167cf0022d632920046914e28b0e304c585200060e8a44821280800d,0x6244d482a2c62a00b578e630c92682015be62b880b14253a22d1c60a,0x200c6010044d8e292858d886a115508a00b92bc03f02d0613242482c,
     0x23489a14645a2800028e2a7082122b53bf2c046a61628800101c305,0x284c1a802d060e627060b289800a3209eaa24910003f32591202c60e,0x200068e34b882128c002d5e2460e169968e5608f4d222e12b00fcb06,0xc1480b28ed3912c3c60e1634d8014651a920182840608b0e224c589,0x4ac803f2cb4613248884e62d449f3c2c8c100acd81624490a1200c07,
     0x2d1e493169008062e67bd20746110108d8e3ca85bc5e0d401689a08b,0x2491b001a9a88a202c60e4e14b03290c5915a0280e027081a84ad3a2,0x10aa3d5142cf970044b54284c08d226850e508860b0a1005376e88d2,0x203c4823cfc88e904c5a4200060e06b8834290402b6c7460e162848e,0x20d8e0a1018202008d79eb880b1a993c22ca060e1671780ac05a26,
     0x23285bc64046913428c8b30e80052c746132444854620808d882c509,0x5600f0e0c7080350053a62c3d293169080014651a22074620007cf0e,0x684460b12c800d8869e9524898005abc4a9202c60e4eacb2c28445c2,0x1424022807460e1670d8e22e63376c2c6a60028b23284c905200c60e,0x2d060e1670d8080996a92008c304efcb0e3e4c591200060e02b889a,
     0x250882810ea3a95e2c6010098d8e6208f24220211550b880b28bc1a8,0x62ee29120746020034d8e14645bc6018284060a18b22b403f2c04626,0x202c50e4e88b47282859f3c0088e70708011a4538a2ca0c131614800,0xfc0b4284c90920b0611352060b3ca802d5e0dec3249a08056f9629,0x1a9858a200060e0c148032804011ae7460e1634d8e8455422802e4af,
     0x4000fcc624480b28c808d226850e1688d800a10aa920e88ad4efcb01,0x3d3488b84ac03f2c7461306a00b462d63296c2c6260028d8e62a8924,0xa101822cd089316248001a98d3d207463000b578e29285a65a3d582,0x7c05e91242848030e8305202c60e4e44b54280858d880050e4670806,0x167178e5005a26822d29700fcb2d284c922213860e127c60b230402b,
     0xa0d40a9206a12b4e88b0e924c5a4020060e9eb882128440422aa060e,0x802c604014cd8e23489246c006a6a22880b28c13852c0c60e1645680,0xacd8e289858a120842a8f5450b3f300112c74613023489a14d5422,0x28e85bc5e02b0168988211208f3f226a41316908005abc1bd20d0641,0x235e7a9202c68e4f08b28]
  let pick (j : ℕ) := ((packed[j/32]?.getD 0) >>> (7*(j%32))) % 128
  exact certified_patterns 7 30240 52 24 22 rows pick (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) n hn hc

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private lemma lcm_7_class_23 (n : ℕ) (hn : 52 ≤ n) (hc : (n-52)%24 = 23) :
    sumWithLcm 7 n := by
  let rows : Array (ℕ × ℕ × ℕ × ℕ × ℕ × (Fin 7 → ℕ)) :=
    #[(18,57,720,60,0x2000002002,![1,2,3,4,4,3,1]),
     (21,78,360,180,0x20000000000000000000002000020000000022002,![1,3,2,4,2,3,6]),
     (42,81,720,60,0x20022000022002,![12,6,12,4,3,3,2]),
     (42,105,720,60,0x20022000022002,![2,12,6,12,6,3,1]),
     (42,129,360,60,0x20020000002002,![3,6,6,12,6,3,6]),
     (42,153,1440,60,0x2000000002,![1,1,6,12,8,12,2]),
     (42,177,720,60,0x20022000022002,![2,3,3,4,6,12,12]),
     (42,201,2160,180,0x2000000002000020000002000000000000002002,![1,1,2,4,4,12,18]),
     (63,204,1440,120,0x2,![1,2,30,4,1,24,1]),
     (40,115,1800,36,0x20,![10,5,3,4,3,10,5]),
     (21,66,360,60,0x20022000022002,![1,3,3,4,6,3,1]),
     (18,57,360,60,0x20020000020000,![1,3,1,4,6,2,1]),
     (24,75,360,60,0x2000002000,![1,2,3,12,1,3,2]),
     (21,54,720,60,0x20020000020000,![1,6,4,4,3,2,1]),
     (24,51,360,60,0x20000020000,![6,6,2,4,3,1,2]),
     (24,75,360,60,0x20000020000,![1,3,1,12,3,2,2]),
     (36,111,1440,120,0x800000000000000000800,![1,12,1,1,12,8,1]),
     (28,55,720,60,0x20020000020000,![3,12,4,4,3,1,1]),
     (28,79,360,180,0x20000000000000020000000000020020000020000,![1,3,6,12,3,2,1]),
     (36,111,720,60,0x2000,![1,1,12,12,2,6,2]),
     (36,135,720,60,0x2000002000,![1,1,3,4,20,6,1]),
     (36,87,720,60,0x20000020000,![1,12,5,12,3,1,2]),
     (42,57,1440,360,0x2000020000000000000000000000002000000000000002000000000000020000,![8,24,3,4,1,1,1]),
     (42,153,360,60,0x20000000020000,![1,3,1,4,30,2,1]),
     (21,78,720,180,0x20000000000000020000000000,![1,2,1,4,6,4,3]),
     (63,168,720,60,0x20022000022002,![6,12,12,12,12,6,3]),
     (24,99,720,180,0x2000020000020000000020000000020000002000,![1,1,1,4,3,12,2]),
     (28,71,360,180,0x2000000000000000000000000000002000000002,![1,6,10,4,3,3,1]),
     (28,95,720,60,0x2000002002,![1,1,3,12,4,6,1]),
     (28,103,360,180,0x20000020000000020000000020000000000,![1,2,1,12,3,3,6]),
     (28,127,2880,360,0x20000000000,![1,1,5,1,3,1,16]),
     (63,228,2880,120,0x20000020000,![1,3,5,4,48,1,1]),
     (21,42,720,180,0x2000000000000000,![6,4,3,4,1,2,1]),
     (28,79,1440,360,0x800000000800000000000000000000800000000800000800000000800000000000000000000800000000000,![2,8,5,1,3,8,1]),
     (36,87,1440,60,0x2000002002,![1,2,24,4,1,3,1]),
     (36,159,720,60,0x2000002000,![2,1,3,4,2,12,12]),
     (24,51,360,180,0x2000000002000000002000000000000000,![6,3,6,4,2,2,1]),
     (21,54,720,60,0x2000002002,![4,1,6,4,2,3,1]),
     (28,71,360,180,0x2000000002000002002000000000000000,![2,6,3,12,3,1,1]),
     (42,165,1440,120,0x80000080000000000,![1,4,6,1,5,24,1]),
     (36,87,1080,60,0x20000000000000,![1,6,18,4,3,3,1]),
     (36,111,1440,60,0x20000000000000,![1,3,8,12,6,4,2]),
     (21,90,2160,180,0x20200000000200000000200002,![1,1,1,4,4,1,9]),
     (42,93,1440,120,0x800000800000000000,![1,24,1,1,12,2,1]),
     (28,119,720,60,0x2000002000,![1,1,3,4,1,12,6]),
     (42,153,4320,180,0x200000000000000,![1,1,8,12,9,2,9]),
     (36,159,1440,120,0x80000080000080000000000,![1,1,3,2,2,24,3]),
     (36,63,1440,120,0x20800000000000020000,![1,24,2,4,3,1,1]),
     (42,189,4320,360,0x80000000000000000000000000000000000000000000000000000080000000000000000,![1,1,1,2,9,24,4]),
     (56,171,4320,180,0x8000000008000000000000,![3,8,12,9,12,8,4]),
     (42,69,1440,360,0x800000000000000000000000000000000000000000000000000000800000000000000000,![1,24,12,2,1,1,1]),
     (24,99,1440,180,0x2000000000000002000000002000000000,![1,1,3,4,1,8,6]),
     (21,48,1440,360,0x800000000000800000000000000000800000800000000000000000000000000000800000000000,![1,8,4,3,3,1,1]),
     (36,147,2880,120,0x4000000000000000000000000,![1,3,8,1,6,1,16]),
     (28,47,720,60,0x2000002000,![12,4,3,4,1,3,1]),
     (63,144,720,60,0x22000002002,![12,12,12,12,6,6,3]),
     (56,107,1440,180,0x800000000800000000000000000,![6,24,15,1,1,8,1]),
     (42,201,3240,180,0x2000000002000000000000000,![1,1,6,4,1,2,27]),
     (42,57,3600,180,0x20000000000000020020000020000000000000000000,![12,20,1,4,3,1,1]),
     (28,31,2880,360,0x20000000000000000000000000000000000000000,![16,3,5,1,1,1,1]),
     (28,95,1440,360,0x80000000000000000000000000000000000080000000000000000000000000000000000000000,![1,1,6,8,3,8,1]),
     (36,159,2880,120,0x800000800000000000000020000,![1,6,1,1,3,8,16]),
     (21,78,1440,360,0x2000000000000000002000000000000000000000000000000000000000000000000000000000000,![1,1,3,3,4,8,1]),
     (56,115,7200,180,0x2000000002000000000000000,![1,20,24,4,1,5,1]),
     (42,117,1440,360,0x800000000000000000000000000800800000080080000800000000000000000000080000000000,![2,8,12,5,6,8,1]),
     (56,235,4320,180,0x80000000000000000000000000,![1,8,1,1,12,24,9]),
     (84,423,21600,360,0x80000000000000000000000000000000000000000000000000000080000000000000000,![1,1,1,8,9,24,40]),
     (21,42,1440,180,0x2000000000000000000000000000000,![8,3,1,4,1,3,1]),
     (42,141,1440,360,0x800000000000000000000000000000800000000080000000000000000000000000000000000000,![1,8,3,1,24,2,3]),
     (42,153,720,180,0x20000000000000000000002000000000000000000,![1,3,1,20,1,12,4]),
     (28,71,1440,360,0x80000000000000000000000000000000000000000000000000000000000000,![1,8,5,8,2,3,1]),
     (63,231,2880,120,0x100000000000000000000000000000,![1,3,6,1,48,3,1]),
     (56,171,1080,180,0x200000000200000000000000000000000000200000000,![1,1,9,36,2,6,1]),
     (42,93,1440,120,0x800000000000000000000,![1,24,4,1,3,8,1]),
     (42,141,1440,120,0x800000000000000000000,![1,12,1,1,15,8,4]),
     (56,283,1440,180,0x2000000002000000000000000000000000002000,![1,1,1,4,1,24,24]),
     (24,51,360,180,0x2000000000000000000000000000002000000000,![6,6,2,4,2,3,1]),
     (42,75,2880,120,0x10000000000000000000000000000,![16,1,15,1,5,3,1]),
     (63,132,2880,120,0x2000000000000000000000000,![1,8,48,1,1,3,1]),
     (84,207,4320,180,0x200000000000000000020000000000000000000000000,![1,4,40,36,1,1,1]),
     (63,153,2880,120,0x400000000000000000000000000000,![1,1,48,1,8,3,1]),
     (84,303,2160,180,0x200000000000000000000000000000000000000000000,![1,1,1,36,36,6,3]),
     (42,135,2880,360,0x400000000000000000000000000000,![1,1,16,8,3,12,1]),
     (72,195,2880,60,0x2000,![1,1,48,4,5,12,1]),
     (42,165,1440,360,0x80000000000000000000000000000000000000000000000000000,![1,1,8,6,1,24,1])]
  let packed : Array ℕ := #[0x62cb0700542030450992224078e023460b14240080e182840608080,0x4a488a446505a242005203e78e92222801c366878e16646181a18b8a,0x80c1223a0088a587130b56a94a84e6878e16106004c24305140c101,0x2c415b262c138b1a4800a58693140c1420304bd2ae5a2c78e0034617,0x222861c4cd909514d51941689a00327008d0c5c50e00cc6062210582,
     0x782401222ed61c36d8300080c13a722c28a06080a570d05996e0078e,0x426850e16cc6060a101827c2deaa00557811a18b84060878e426850b,0x1670600702612e82606862e2818246505a2080011680488bf587000d,0x801a284062c78e001450304f92922200cb7890108b150d4a83a4878a,0x80c78e00cc6248e2458d0c5c20304e8e8b22280154c9519426893c6,
     0x5234317140c5bd3a0078e066864056aa4154e0469216296004cd8305,0xa28182029478e966860b3a2400a58713364288500792a049682ccb7,0x6e006862e101822d3402a146878e164864c5870db60c2c2030055786,0xd1420b0459492226878e16346001424fae72182840608da54650599,0x32dc01542685142688e92222961c362c78e00646011a18b8a0601d07,
     0x3ad488a168930056ca42e4e6878e00106024ce4585140c1014a4888b,0x62893801a4888a582d3360c1420304f85bd540078e0234617080c115,0x4cd90ce142deca00557bf465098d0c5c50e046860b221000289015b4,0x22ed61c3654324080c5a20e0028a0609f2570d00196e6878e162861c,0x206060a1018202028d0631e78b1a18b84066878e16cc5007825292,
     0x70d05996e406862e2818b2c1c015080c11426488bf587008d422c50e,0x60078e0c68503040529222d519416890801480fae3a4878a0070624,0x4a6860b32dc00d0c5c2030488e80222961c4c2d5aa52a13c68018584,0x140c03a3a6878e160864c56ca4304e2c692002961c4c50305080c78e,0x29478e16646003a2488a5871336425452446505a26800c9c0234317,
     0x2e1018275350ae142c78e00486245870db60c0020304e9c8b0a28182,0x45a012226878e003462414245bd0e182840609f0ba4a80155e04686,0x422c54352a0e92222859c360078e96686181a18b8a06091941688200,0x5532546509a24e4078e8a1060b4c1c005140c13e4a4888032de240,0x1a4858a58013360c142030404053a06878e1634617080c13a3a2c88a,
     0x14027ca8125a0b32dd48d0c5c50e16cc600221018289015aa6255381,0x36d830b080c0155e6828a06080a570be12ea82c78e00286244cd90a2,0xa1018236951941665b801a18b84066878e00a85247824592224161c,0x82046862e28180741c345082c11652488bf587058d420050e3e68606,0x16145030405292222ccb700550aa14509a23a4878a586860b70d0019,
     0x322408d0c5c2030454ea422285a24c015b296c13c60e18004066878e,0x3a2c78e000862456d24224e00692222960b4cd8305080c78e16cc600,0x646243a2458a5871336433850b79280155e691942634317140c12e,0x75345bd140078e4a4864c5870d950d1420316883800a281827c9478e,0xa3424479e2c6862e10182]
  let pick (j : ℕ) := ((packed[j/32]?.getD 0) >>> (7*(j%32))) % 128
  exact certified_patterns 7 30240 52 24 23 rows pick (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) n hn hc

/-- Every total at or above the minimum is represented for 7 summands. -/
theorem lcm_7_above (n : ℕ) (hn : 40 ≤ n) : sumWithLcm 7 n := by
  by_cases low : n < 52
  · let small : List (ℕ × (Fin 7 → ℕ)) :=
      [(1,![1,1,1,5,7,9,16]),
       (1,![1,1,2,5,7,9,16]),
       (1,![1,1,3,5,7,9,16]),
       (1,![1,1,4,5,7,9,16]),
       (1,![1,1,5,5,7,9,16]),
       (1,![1,1,1,7,9,10,16]),
       (1,![1,1,2,7,9,10,16]),
       (1,![1,1,1,5,9,14,16]),
       (1,![1,1,2,5,9,14,16]),
       (1,![1,1,1,5,7,16,18]),
       (1,![1,1,1,7,9,15,16]),
       (1,![1,1,2,7,9,15,16])]
    exact finite_lcm_table (N := 40) small (by decide +kernel) hn (by change n < 40+12; omega)
  have bound := Nat.mod_lt (n-52) (by decide : 0 < 24)
  generalize hj : (n-52)%24 = j at bound
  interval_cases j
  · exact lcm_7_class_0 n (by omega) hj
  · exact lcm_7_class_1 n (by omega) hj
  · exact lcm_7_class_2 n (by omega) hj
  · exact lcm_7_class_3 n (by omega) hj
  · exact lcm_7_class_4 n (by omega) hj
  · exact lcm_7_class_5 n (by omega) hj
  · exact lcm_7_class_6 n (by omega) hj
  · exact lcm_7_class_7 n (by omega) hj
  · exact lcm_7_class_8 n (by omega) hj
  · exact lcm_7_class_9 n (by omega) hj
  · exact lcm_7_class_10 n (by omega) hj
  · exact lcm_7_class_11 n (by omega) hj
  · exact lcm_7_class_12 n (by omega) hj
  · exact lcm_7_class_13 n (by omega) hj
  · exact lcm_7_class_14 n (by omega) hj
  · exact lcm_7_class_15 n (by omega) hj
  · exact lcm_7_class_16 n (by omega) hj
  · exact lcm_7_class_17 n (by omega) hj
  · exact lcm_7_class_18 n (by omega) hj
  · exact lcm_7_class_19 n (by omega) hj
  · exact lcm_7_class_20 n (by omega) hj
  · exact lcm_7_class_21 n (by omega) hj
  · exact lcm_7_class_22 n (by omega) hj
  · exact lcm_7_class_23 n (by omega) hj


private lemma exact_lcm_entry (k L n : ℕ)
    (at_min : k + ∑ p ∈ k.factorial.primeFactors, (p^k.factorial.factorization p-1) = L)
    (above : L ≤ n → sumWithLcm k n) : sumWithLcm k n ↔ L ≤ n := by
  refine ⟨fun h => ?_,above⟩
  rw [← at_min]
  exact lower_bound h

/-- The least feasible sums in these cases are also the exact thresholds
for uninterrupted LCM coverage. -/
theorem lcm_thresholds (k L : ℕ)
    (h : (k,L) ∈ ([(3,6),(4,13),(5,18),(6,33),(7,40)] : List (ℕ × ℕ))) (n : ℕ) :
    sumWithLcm k n ↔ L ≤ n := by
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact exact_lcm_entry 3 6 n (by decide +kernel) (lcm_3_above n)
  · exact exact_lcm_entry 4 13 n (by decide +kernel) (lcm_4_above n)
  · exact exact_lcm_entry 5 18 n (by decide +kernel) (lcm_5_above n)
  · exact exact_lcm_entry 6 33 n (by decide +kernel) (lcm_6_above n)
  · exact exact_lcm_entry 7 40 n (by decide +kernel) (lcm_7_above n)

/-- For 8 or more summands, cover the tail beyond the factorial construction. -/
def H1 : Prop := ∀ k : ℕ, 8 ≤ k →
  let P := k.factorial.primeFactors
  let t := min (k-P.card) (k.factorial.factorization 2)
  ∀ n : ℕ, k + (∑ p ∈ P, (p ^ k.factorial.factorization p - 1)) + 2^t ≤ n →
    sumWithLcm k n

/-- Eventual coverage for products of three consecutive positive integers. -/
def H2 : Prop := ∃ M : ℕ, 0 < M ∧ ∀ n : ℕ, M ≤ n → sumWithProduct 3 n

theorem main : H1 → H2 → type_of% @OMA.S_mo_507228.main := by
  intro htail hthree k hk
  let L := k + ∑ p ∈ k.factorial.primeFactors, (p^k.factorial.factorization p-1)
  let t := min (k-k.factorial.primeFactors.card) (k.factorial.factorization 2)
  have cover (n : ℕ) (hn : L ≤ n) : sumWithLcm k n := by
    by_cases hlarge : 8 ≤ k
    · by_cases h : L + 2^t ≤ n
      · exact htail k hlarge n h
      · have hd : n-L < 2^t := by omega
        have hrep := lcm_interval k (n-L) hd
        change sumWithLcm k (L + (n-L)) at hrep
        simpa [Nat.add_sub_of_le hn] using hrep
    · have smallCases : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
      rcases smallCases with rfl | rfl | rfl | rfl | rfl
      · exact lcm_3_above n ((show 6 ≤ L by decide +kernel).trans hn)
      · exact lcm_4_above n ((show 13 ≤ L by decide +kernel).trans hn)
      · exact lcm_5_above n ((show 18 ≤ L by decide +kernel).trans hn)
      · exact lcm_6_above n ((show 33 ≤ L by decide +kernel).trans hn)
      · exact lcm_7_above n ((show 40 ≤ L by decide +kernel).trans hn)
  refine ⟨fun n hn => cover n ((minimum_le_threshold k hk).trans hn), ?_, ?_⟩
  · refine ⟨L, by dsimp [L]; omega, fun n => ⟨fun h => lower_bound h, cover n⟩⟩
  · by_cases he : k = 3
    · subst k
      exact hthree
    · exact ⟨k*k+2, by omega, fun n hn => product_tail k n (by omega) (by omega)⟩

end OMA.R_mo_507228_R1
