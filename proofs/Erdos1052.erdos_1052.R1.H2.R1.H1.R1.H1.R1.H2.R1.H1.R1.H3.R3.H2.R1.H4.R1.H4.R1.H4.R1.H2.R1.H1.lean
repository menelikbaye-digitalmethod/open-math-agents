import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1
import Mathlib

/-!
For either supplier of 127, the shifts of 191 and that supplier exhaust the
ternary valuation. The remaining odd divisors can each be used only once.
This gives a reciprocal-sum bound for the unexamined primes and a finite
certificate excluding the required interval.
-/

namespace OMA.Erdos1052Interval191

open Finset

private def excluded : Finset ℕ := {257, 331, 661}

private structure Tail (q m : ℕ) (A : List ℕ) (T : Finset ℕ) : Prop where
  lower : ∀ r ∈ T, m ≤ r
  prime : ∀ r ∈ T, r.Prime ∧ 191 ≤ r ∧ r ∉ excluded ∧ r ≠ q ∧ ¬3 ∣ r + 1
  square : ∀ r ∈ T, ∀ p : ℕ, p.Prime → p ≠ 2 → ¬ p ^ 2 ∣ r + 1
  unique : ∀ r ∈ T, ∀ s ∈ T, ∀ p : ℕ, p.Prime → p ≠ 2 →
    p ∣ r + 1 → p ∣ s + 1 → r = s
  factors : ∀ r ∈ T, ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ r + 1 → p ∈ A ∨ p ∈ T

private def advance (A : List ℕ) (r : ℕ) : List ℕ :=
  A.filter (fun p => (r + 1) % p != 0) ++ [r]

private theorem Tail.removeMin {q m r : ℕ} {A : List ℕ} {T : Finset ℕ}
    (h : Tail q m A T) (hr : r ∈ T) (hmin : ∀ s ∈ T, r ≤ s) :
    Tail q (r + 1) (advance A r) (T.erase r) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro s hs
    have := hmin s (mem_of_mem_erase hs)
    have := ne_of_mem_erase hs
    omega
  · exact fun s hs => h.prime s (mem_of_mem_erase hs)
  · exact fun s hs => h.square s (mem_of_mem_erase hs)
  · exact fun s hs t ht => h.unique s (mem_of_mem_erase hs) t (mem_of_mem_erase ht)
  · intro s hs p hp hp2 hd
    have hs' := mem_of_mem_erase hs
    rcases h.factors s hs' p hp hp2 hd with hpA | hpT
    · left
      have hnd : ¬ p ∣ r + 1 := fun hrd =>
        ne_of_mem_erase hs (h.unique s hs' r hr p hp hp2 hd hrd)
      simp [advance, hpA, Nat.dvd_iff_mod_eq_zero.mpr.mt hnd]
    · by_cases he : p = r
      · left
        simp [advance, he]
      · exact Or.inr (mem_erase.mpr ⟨he, hpT⟩)

private theorem two_dvd_shift {r : ℕ} (hr : r.Prime) (hlo : 191 ≤ r) : 2 ∣ r + 1 := by
  obtain ⟨k, hk⟩ := hr.odd_of_ne_two (by omega)
  exact ⟨k + 1, by omega⟩

private theorem double_le_shift {p r : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hr : r.Prime) (hlo : 191 ≤ r) (hd : p ∣ r + 1) : 2 * p ≤ r + 1 := by
  have hc := (Nat.coprime_primes Nat.prime_two hp).mpr hp2.symm
  exact Nat.le_of_dvd (by omega) (hc.mul_dvd_of_dvd_of_dvd (two_dvd_shift hr hlo) hd)

private theorem shift_factorization {r : ℕ}
    (hr : r.Prime) (hlo : 191 ≤ r)
    (hs : ∀ p : ℕ, p.Prime → p ≠ 2 → ¬ p ^ 2 ∣ r + 1) :
    let n := r + 1
    0 < n.factorization 2 ∧
      n = 2 ^ n.factorization 2 * ∏ p ∈ n.primeFactors.erase 2, p := by
  dsimp only
  have hn : r + 1 ≠ 0 := by omega
  have h2 := two_dvd_shift hr hlo
  have hm : 2 ∈ (r + 1).primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, hn⟩
  refine ⟨Nat.prime_two.factorization_pos_of_dvd hn h2, ?_⟩
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn]
  unfold Finsupp.prod
  rw [Nat.support_factorization]
  rw [← Finset.mul_prod_erase _ _ hm]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  have hp2 := Finset.ne_of_mem_erase hp
  obtain ⟨hpp, hpd, _⟩ := Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase hp)
  have hlo' := hpp.factorization_pos_of_dvd hn hpd
  have hhi : ¬ 2 ≤ (r + 1).factorization p :=
    fun ht => hs p hpp hp2 ((hpp.pow_dvd_iff_le_factorization hn).mpr ht)
  change p ^ (r + 1).factorization p = p
  rw [show (r + 1).factorization p = 1 by omega, pow_one]

private def weight (r : ℕ) : ℚ := 1 / ((r : ℚ) - 1)

private def abundancy (r : ℕ) : ℚ := ((r : ℚ) + 1) / r

private def ratio (a b : ℕ) (T : Finset ℕ) : ℚ :=
  (a : ℚ) / b * ∏ r ∈ T, abundancy r

private theorem weight_nonneg {r : ℕ} (hr : 2 ≤ r) : 0 ≤ weight r := by
  have h : (2 : ℚ) ≤ r := by exact_mod_cast hr
  unfold weight
  exact div_nonneg zero_le_one (by linarith)

private theorem weight_mono {r s : ℕ} (hr : 2 ≤ r) (h : r ≤ s) : weight s ≤ weight r := by
  have hr' : (2 : ℚ) ≤ r := by exact_mod_cast hr
  have h' : (r : ℚ) ≤ s := by exact_mod_cast h
  exact one_div_le_one_div_of_le (by linarith) (by linarith)

private theorem weight_step {r s : ℕ} (hr : 2 ≤ r) (h : 2 * r ≤ s + 1) :
    weight s ≤ weight r / 2 := by
  have hp : (1 : ℚ) < r := by exact_mod_cast (show 1 < r by omega)
  have hh : 2 * (r : ℚ) ≤ (s : ℚ) + 1 := by exact_mod_cast h
  unfold weight
  calc
    (1 : ℚ) / ((s : ℚ) - 1) ≤ 1 / (2 * ((r : ℚ) - 1)) :=
      one_div_le_one_div_of_le (by linarith) (by linarith)
    _ = (1 / ((r : ℚ) - 1)) / 2 := by rw [mul_comm, div_mul_eq_div_div]

private theorem weight_mersenne {L : ℕ} {M : Finset ℕ}
    (hL : 2 ≤ L) (hlo : ∀ r ∈ M, L ≤ r)
    (hp : ∀ r ∈ M, ∃ k : ℕ, r + 1 = 2 ^ k) :
    (∑ r ∈ M, weight r) ≤ 2 * weight L := by
  induction M using Finset.induction_on_min generalizing L with
  | empty => simpa using mul_nonneg (by norm_num : (0 : ℚ) ≤ 2) (weight_nonneg hL)
  | insert r M hmin ih =>
    have hr := hlo r (mem_insert_self r M)
    have hr2 : 2 ≤ r := hL.trans hr
    have hnot : r ∉ M := fun hh => (lt_irrefl r) (hmin r hh)
    have hstep (s : ℕ) (hs : s ∈ M) : 2 * r ≤ s + 1 := by
      obtain ⟨i, hi⟩ := hp r (mem_insert_self _ _)
      obtain ⟨j, hj⟩ := hp s (mem_insert_of_mem hs)
      have hrs := hmin s hs
      have hij : i < j := by
        by_contra! hji
        have h := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hji
        omega
      have h := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show i + 1 ≤ j by omega)
      rw [pow_succ, ← hi, ← hj] at h
      omega
    rw [sum_insert hnot]
    have htail := ih (L := 2 * r - 1) (by omega) (fun s hs => by have := hstep s hs; omega)
      (fun s hs => hp s (mem_insert_of_mem hs))
    have hhalf := weight_step (s := 2 * r - 1) hr2 (by omega)
    linarith only [htail, hhalf, weight_mono hL hr]

/-- Every odd divisor is used by at most one shift. The weight charged to
an odd divisor in the tail is at most half its weight. -/
private theorem Tail.weight_bound {q m L : ℕ} {A : List ℕ} {T : Finset ℕ}
    (ht : Tail q m A T) (hL : 2 ≤ L) (hlo : ∀ r ∈ T, L ≤ r) :
    (∑ r ∈ T, weight r) ≤ ((2 * (A.length + 2) : ℕ) : ℚ) * weight L := by
  classical
  let Has (r : ℕ) := ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ r + 1
  let parent (r : ℕ) := if h : Has r then h.choose else 0
  let B := T.filter Has
  let E := B.filter (fun r => parent r ∈ A)
  let I := B.filter (fun r => parent r ∉ A)
  let M := T.filter (fun r => ¬ Has r)
  have hB : B ⊆ T := filter_subset _ _
  have hp {r : ℕ} (hr : r ∈ B) :
      (parent r).Prime ∧ parent r ≠ 2 ∧ parent r ∣ r + 1 := by
    have hh : Has r := (mem_filter.mp hr).2
    simpa [parent, hh] using hh.choose_spec
  have hinj : Set.InjOn parent (B : Set ℕ) := by
    intro r hr s hs he
    have hpr := hp (mem_coe.mp hr)
    have hps := hp (mem_coe.mp hs)
    exact ht.unique r (hB hr) s (hB hs) (parent r) hpr.1 hpr.2.1 hpr.2.2 (he ▸ hps.2.2)
  have hcard : E.card ≤ A.length := by
    refine (card_le_card_of_injOn parent (t := A.toFinset) ?_ ?_).trans (List.toFinset_card_le _)
    · intro r hr
      exact List.mem_toFinset.mpr (mem_filter.mp hr).2
    · exact hinj.mono (by intro r hr; exact (mem_filter.mp hr).1)
  have hEsum : (∑ r ∈ E, weight r) ≤ (A.length : ℚ) * weight L := by
    calc
      _ ≤ ∑ _r ∈ E, weight L := sum_le_sum (fun r hr =>
        weight_mono hL (hlo r (hB (mem_filter.mp hr).1)))
      _ = (E.card : ℚ) * weight L := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (weight_nonneg hL)
  have hIsub : I.image parent ⊆ T := by
    intro p hpI
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hpI
    obtain ⟨hb, ha⟩ := mem_filter.mp hr
    have hpr := hp hb
    exact (ht.factors r (hB hb) (parent r) hpr.1 hpr.2.1 hpr.2.2).resolve_left ha
  have hIsum : (∑ r ∈ I, weight r) ≤ (∑ r ∈ T, weight r) / 2 := by
    calc
      _ ≤ ∑ r ∈ I, weight (parent r) / 2 := by
        apply sum_le_sum
        intro r hr
        have hb := (mem_filter.mp hr).1
        have hpr := hp hb
        have hrr := ht.prime r (hB hb)
        exact weight_step hpr.1.two_le (double_le_shift hpr.1 hpr.2.1 hrr.1 hrr.2.1 hpr.2.2)
      _ = ∑ p ∈ I.image parent, weight p / 2 := by
        symm
        exact sum_image (hinj.mono (by intro r hr; exact (mem_filter.mp hr).1))
      _ ≤ ∑ r ∈ T, weight r / 2 :=
        sum_le_sum_of_subset_of_nonneg hIsub (fun r hr _ => div_nonneg
          (weight_nonneg (hL.trans (hlo r hr))) (by norm_num))
      _ = _ := by rw [sum_div]
  have hMsum : (∑ r ∈ M, weight r) ≤ 2 * weight L := by
    apply weight_mersenne hL (fun r hr => hlo r (mem_filter.mp hr).1)
    intro r hr
    have hn := (mem_filter.mp hr).2
    -- @adammcarter's two-power lemma applies when a shift has no odd divisor.
    exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_pow_of_no_odd_prime
      (fun p hpp hp2 hd => hn ⟨p, hpp, hp2, hd⟩)
  have hsplit₁ : ∑ r ∈ E, weight r + ∑ r ∈ I, weight r = ∑ r ∈ B, weight r :=
    sum_filter_add_sum_filter_not B (fun r => parent r ∈ A) weight
  have hsplit₂ : ∑ r ∈ B, weight r + ∑ r ∈ M, weight r = ∑ r ∈ T, weight r :=
    sum_filter_add_sum_filter_not T Has weight
  push_cast
  linarith only [hEsum, hIsum, hMsum, hsplit₁, hsplit₂]

private theorem one_le_abundancy {r : ℕ} (hr : 0 < r) : 1 ≤ abundancy r := by
  have hr' : (0 : ℚ) < r := by exact_mod_cast hr
  apply (le_div_iff₀ hr').mpr
  linarith

-- The product-excess inequality is the one used by @drdedge in PR #47497.
private theorem prod_excess (T : Finset ℕ) (f : ℕ → ℚ) (hf : ∀ r ∈ T, 1 ≤ f r) :
    (1 - ∑ r ∈ T, (f r - 1)) * (∏ r ∈ T, f r) ≤ 1 := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert r T hr ih =>
    have h₁ := hf r (mem_insert_self r T)
    have h₂ (s) (hs : s ∈ T) := hf s (mem_insert_of_mem hs)
    have hsum : 0 ≤ ∑ s ∈ T, (f s - 1) :=
      sum_nonneg (fun s hs => sub_nonneg.mpr (h₂ s hs))
    have hprod : 0 ≤ ∏ s ∈ T, f s :=
      prod_nonneg (fun s hs => zero_le_one.trans (h₂ s hs))
    have hmul := mul_nonneg (mul_nonneg (sub_nonneg.mpr h₁)
      (add_nonneg (sub_nonneg.mpr h₁) hsum)) hprod
    rw [sum_insert hr, prod_insert hr]
    nlinarith only [ih h₂, hmul]

private theorem excess_le_weight {r : ℕ} (hr : 2 ≤ r) : abundancy r - 1 ≤ weight r := by
  have hr' : (2 : ℚ) ≤ r := by exact_mod_cast hr
  have he : abundancy r - 1 = 1 / (r : ℚ) := by
    unfold abundancy
    field_simp
    ring
  rw [he]
  exact one_div_le_one_div_of_le (by linarith [hr']) (by linarith)

private def lowN : ℕ := 100876566552
private def lowD : ℕ := 100000000000
private def highN : ℕ := 257 * 8631514233
private def highD : ℕ := 2 ^ 41

private def lower : ℚ := (lowN : ℚ) / lowD
private def upper : ℚ := (highN : ℚ) / highD

private theorem high_contradiction {q m a b : ℕ} {A : List ℕ} {T : Finset ℕ}
    (ht : Tail q m A T) (hb : 0 < b) (hi : ratio a b T < upper)
    (hn : highN * b ≤ highD * a) : False := by
  have hb' : (0 : ℚ) < b := by exact_mod_cast hb
  have hD : (0 : ℚ) < (highD : ℚ) := by decide
  have hbase : upper ≤ (a : ℚ) / b := by
    unfold upper
    apply (div_le_div_iff₀ hD hb').mpr
    exact_mod_cast (show highN * b ≤ a * highD by simpa [mul_comm] using hn)
  have hprod : (1 : ℚ) ≤ ∏ r ∈ T, abundancy r :=
    Finset.one_le_prod (fun r hr => one_le_abundancy (ht.prime r hr).1.pos)
  have hbase' : (a : ℚ) / b ≤ ratio a b T := by
    unfold ratio
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ (a : ℚ) / b)
  exact (not_le_of_gt hi) (hbase.trans hbase')

private theorem low_contradiction {q m a b L : ℕ} {A : List ℕ} {T : Finset ℕ}
    (ht : Tail q m A T) (hb : 0 < b) (hwin : lower ≤ ratio a b T)
    (hn : a * lowD * (L - 1) + b * lowN * (2 * (A.length + 2)) < b * lowN * (L - 1))
    (hlo : ∀ r ∈ T, L ≤ r) : False := by
  have hL : 2 ≤ L := by
    by_contra! h
    have he : L - 1 = 0 := by omega
    simp [he] at hn
  let W : ℚ := ((2 * (A.length + 2) : ℕ) : ℚ) * weight L
  let x : ℚ := (a : ℚ) / b / lower
  have hL' : (2 : ℚ) ≤ L := by exact_mod_cast hL
  have hb' : (0 : ℚ) < b := by exact_mod_cast hb
  have hlow : 0 < lower := by norm_num [lower, lowN, lowD]
  have hcut : x + W < 1 := by
    have hn' := (show ((a * lowD * (L - 1) + b * lowN * (2 * (A.length + 2)) : ℕ) : ℚ) <
        ((b * lowN * (L - 1) : ℕ) : ℚ) by exact_mod_cast hn)
    push_cast [Nat.cast_sub (show 1 ≤ L by omega)] at hn'
    have hpos : (0 : ℚ) < (L : ℚ) - 1 := by linarith
    have hposN : (0 : ℚ) < (lowN : ℚ) := by decide
    have hposD : (0 : ℚ) < (lowD : ℚ) := by decide
    dsimp [x, W, weight, lower]
    push_cast
    field_simp [ne_of_gt hpos, ne_of_gt hb', ne_of_gt hposN, ne_of_gt hposD]
    nlinarith only [hn']
  have hsum : (∑ r ∈ T, (abundancy r - 1)) ≤ W :=
    (sum_le_sum (fun r hr => excess_le_weight (hL.trans (hlo r hr)))).trans
      (ht.weight_bound hL hlo)
  have hx : 0 ≤ x := div_nonneg (by positivity) hlow.le
  let z : ℚ := ∏ r ∈ T, abundancy r
  let e : ℚ := ∑ r ∈ T, (abundancy r - 1)
  change e ≤ W at hsum
  have hpos : 0 ≤ 1 - e := by linarith only [hcut, hsum, hx]
  have hz : (1 - e) * z ≤ 1 := prod_excess T abundancy
    (fun r hr => one_le_abundancy (ht.prime r hr).1.pos)
  have hy : 1 ≤ x * z := by
    dsimp [x]
    rw [div_mul_eq_mul_div, le_div_iff₀ hlow, one_mul]
    exact hwin
  have hd : 1 - e ≤ x := calc
    1 - e = (1 - e) * 1 := by ring
    _ ≤ (1 - e) * (x * z) := mul_le_mul_of_nonneg_left hy hpos
    _ = x * ((1 - e) * z) := by ring
    _ ≤ x * 1 := mul_le_mul_of_nonneg_left hz hx
    _ = x := mul_one x
  linarith only [hcut, hsum, hd]

/-- Products of subsets of the available odd factors, keeping products at most the cap. -/
private def products (cap : ℕ) : List ℕ → List ℕ
  | [] => [1]
  | p :: A =>
    let rest := products cap A
    rest ++ (rest.map (p * ·)).filter (· ≤ cap)

private theorem mem_products {cap : ℕ} {X : Finset ℕ} {A : List ℕ}
    (hX : ∀ p ∈ X, p ∈ A) (hpos : ∀ p ∈ X, 0 < p) (hcap : (∏ p ∈ X, p) ≤ cap) :
    (∏ p ∈ X, p) ∈ products cap A := by
  induction A generalizing X with
  | nil =>
    have h : X = ∅ := by
      exact eq_empty_iff_forall_notMem.mpr (fun p hp => List.not_mem_nil (hX p hp))
    simp [h, products]
  | cons p A ih =>
    rw [products, List.mem_append]
    by_cases hp : p ∈ X
    · right
      rw [← mul_prod_erase X (fun p => p) hp] at hcap ⊢
      refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_, ?_, rfl⟩, by simpa using hcap⟩
      apply ih
      · intro s hs
        exact (List.mem_cons.mp (hX s (mem_of_mem_erase hs))).resolve_left (ne_of_mem_erase hs)
      · exact fun s hs => hpos s (mem_of_mem_erase hs)
      · apply le_trans _ hcap
        simpa [mul_comm] using Nat.le_mul_of_pos_right (∏ s ∈ X.erase p, s) (hpos p hp)
    · left
      exact ih (fun s hs => (List.mem_cons.mp (hX s hs)).resolve_left
        (fun he => hp (he ▸ hs))) hpos hcap

private def trialDivisors : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31]

private def passesTrial (r : ℕ) : Bool :=
  trialDivisors.all (fun d => r % d != 0)

private theorem passesTrial_of_prime {r : ℕ} (hr : r.Prime) (hlo : 191 ≤ r) :
    passesTrial r = true := by
  apply List.all_eq_true.mpr
  intro d hd
  have hsmall : 2 ≤ d ∧ d ≤ 31 := by
    simp [trialDivisors] at hd
    omega
  have hndvd : r % d ≠ 0 := fun h =>
    Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero h) hsmall.1 (by omega) hr
  simpa using hndvd

private def eligible (q m r : ℕ) : Bool :=
  decide (m ≤ r ∧ r ≠ q ∧ r ≠ 257 ∧ r ≠ 331 ∧ r ≠ 661 ∧ (r + 1) % 3 ≠ 0) && passesTrial r

/-- The shifts below the cutoff with the given odd part. -/
private def shifts (q m L : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, z =>
    if z ≤ L then
      (if eligible q m (z - 1) then [z - 1] else []) ++ shifts q m L k (2 * z)
    else []

private theorem mem_shifts {q m L fuel z j r : ℕ} (hj : j < fuel)
    (hz : z * 2 ^ j = r + 1) (hL : r + 1 ≤ L) (hr : eligible q m r = true) :
    r ∈ shifts q m L fuel z := by
  induction fuel generalizing j z with
  | zero => omega
  | succ fuel ih =>
    have hsmall : z ≤ L := by
      apply le_trans _ (hz ▸ hL)
      exact Nat.le_mul_of_pos_right _ (by positivity)
    rw [shifts, if_pos hsmall, List.mem_append]
    cases j with
    | zero =>
      have hz' : z = r + 1 := by simpa using hz
      have he : z - 1 = r := by omega
      simp [he, hr]
    | succ j =>
      right
      apply ih (show j < fuel by omega) _
      rw [pow_succ] at hz
      simpa only [mul_assoc, mul_comm, mul_left_comm] using hz

private def candidates (q m L : ℕ) (A : List ℕ) : List ℕ :=
  (products (L / 2) A).flatMap (fun z => shifts q m L (L.log2 + 1) (2 * z))

private theorem mem_candidates {q m L r : ℕ} {A : List ℕ} {T : Finset ℕ}
    (ht : Tail q m A T) (hr : r ∈ T) (hmin : ∀ s ∈ T, r ≤ s) (hL : r < L) :
    r ∈ candidates q m L A := by
  obtain ⟨hprime, hlo, hex, hq, h3⟩ := ht.prime r hr
  let X := (r + 1).primeFactors.erase 2
  obtain ⟨he, hfac⟩ := shift_factorization hprime hlo (ht.square r hr)
  change r + 1 = 2 ^ (r + 1).factorization 2 * ∏ p ∈ X, p at hfac
  have hX (p : ℕ) (hp : p ∈ X) : p.Prime ∧ p ∣ r + 1 ∧ p ≠ 2 := by
    obtain ⟨hpp, hpd, _⟩ := Nat.mem_primeFactors.mp (mem_of_mem_erase hp)
    exact ⟨hpp, hpd, ne_of_mem_erase hp⟩
  have hA (p : ℕ) (hp : p ∈ X) : p ∈ A := by
    obtain ⟨hpp, hpd, hp2⟩ := hX p hp
    apply (ht.factors r hr p hpp hp2 hpd).resolve_right
    intro hpT
    have := double_le_shift hpp hp2 hprime hlo hpd
    have := hmin p hpT
    omega
  let z := ∏ p ∈ X, p
  let j := (r + 1).factorization 2 - 1
  have hpow : 2 * z * 2 ^ j = r + 1 := by
    rw [hfac, show (r + 1).factorization 2 = j + 1 by unfold j; omega, pow_succ]
    change 2 * z * 2 ^ j = 2 ^ j * 2 * z
    ac_rfl
  have hz : 0 < z := Finset.prod_pos (fun p hp => (hX p hp).1.pos)
  have hzL : 2 * z ≤ L := by
    have h := Nat.le_mul_of_pos_right (2 * z) (show 0 < 2 ^ j by positivity)
    rw [hpow] at h
    omega
  have hmem : z ∈ products (L / 2) A :=
    mem_products hA (fun p hp => (hX p hp).1.pos) (by omega)
  have hlt : j < L.log2 + 1 := by
    by_contra! h
    have h' := (Nat.lt_log2_self (n := L)).trans_le
      (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) h)
    have h'' : 2 ^ j ≤ 2 * z * 2 ^ j := by
      simpa only [mul_comm] using Nat.le_mul_of_pos_right (2 ^ j) (show 0 < 2 * z by omega)
    rw [hpow] at h''
    omega
  apply List.mem_flatMap.mpr
  refine ⟨z, hmem, mem_shifts hlt hpow (by omega) ?_⟩
  have hm := ht.lower r hr
  have hm3 : (r + 1) % 3 ≠ 0 := Nat.dvd_iff_mod_eq_zero.mpr.mt h3
  simpa [eligible, excluded, hm, hq, hm3, passesTrial_of_prime hprime hlo] using hex

private theorem ratio_erase {a b r : ℕ} {T : Finset ℕ} (hr : r ∈ T) :
    ratio (a * (r + 1)) (b * r) (T.erase r) = ratio a b T := by
  unfold ratio abundancy
  rw [← Finset.mul_prod_erase T (fun r : ℕ => ((r : ℚ) + 1) / r) hr]
  push_cast
  rw [← div_mul_div_comm, mul_assoc]

private inductive Certificate where
  | high
  | split (limit : ℕ) (rows : List Certificate)
  | factor (d : ℕ)

private def rowOK (next : ℕ → Certificate → Bool) (r : ℕ) : Certificate → Bool
  | .factor d => decide (2 ≤ d ∧ d < r ∧ r % d = 0)
  | c => next r c

private def check (q : ℕ) : ℕ → ℕ → List ℕ → ℕ → ℕ → Certificate → Bool
  | 0, _, _, _, _, _ => false
  | _ + 1, _, _, a, b, .high => decide (highN * b ≤ highD * a)
  | fuel + 1, m, A, a, b, .split L rows =>
    let rs := candidates q m L A
    let next := fun r => check q fuel (r + 1) (advance A r) (a * (r + 1)) (b * r)
    decide (a * lowD * (L - 1) + b * lowN * (2 * (A.length + 2)) < b * lowN * (L - 1)) &&
      (rs.length == rows.length) && (rs.zip rows).all (fun (r, c) => rowOK next r c)
  | _ + 1, _, _, _, _, .factor _ => false

private theorem zip_cover {α β : Type} {xs : List α} {ys : List β} {x : α}
    (h : xs.length = ys.length) (hx : x ∈ xs) : ∃ y, (x, y) ∈ xs.zip ys := by
  induction xs generalizing ys with
  | nil => simp at hx
  | cons a xs ih =>
    cases ys with
    | nil => simp at h
    | cons b ys =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨b, by simp⟩
      · obtain ⟨y, hy⟩ := ih h hx
        exact ⟨y, List.mem_cons_of_mem _ hy⟩

private theorem check_sound {q fuel m a b : ℕ} {A : List ℕ} {c : Certificate}
    (hc : check q fuel m A a b c = true) {T : Finset ℕ} (ht : Tail q m A T)
    (hb : 0 < b) (hlo : lower ≤ ratio a b T) (hhi : ratio a b T < upper) : False := by
  induction fuel generalizing m A a b c T with
  | zero => simp [check] at hc
  | succ fuel ih =>
    cases c with
    | factor d => simp [check] at hc
    | high =>
      exact high_contradiction ht hb hhi (of_decide_eq_true hc)
    | split L rows =>
      simp only [check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      obtain ⟨⟨hcut, hlen⟩, hrows⟩ := hc
      by_cases hlarge : ∀ r ∈ T, L ≤ r
      · exact low_contradiction ht hb hlo hcut hlarge
      · simp only [not_forall, not_le, exists_prop] at hlarge
        obtain ⟨r', hr', hr'L⟩ := hlarge
        let r := T.min' ⟨r', hr'⟩
        have hr : r ∈ T := min'_mem _ _
        have hmin (s : ℕ) (hs : s ∈ T) : r ≤ s := min'_le _ _ hs
        have hrL := (hmin r' hr').trans_lt hr'L
        obtain ⟨c, hmem⟩ := zip_cover hlen (mem_candidates ht hr hmin hrL)
        have hrow := List.all_eq_true.mp hrows (r, c) hmem
        have hnext (d : Certificate)
            (hd : check q fuel (r + 1) (advance A r) (a * (r + 1)) (b * r) d = true) : False := by
          have he := ratio_erase (a := a) (b := b) hr
          exact ih hd (ht.removeMin hr hmin) (Nat.mul_pos hb (ht.prime r hr).1.pos)
            (he ▸ hlo) (he ▸ hhi)
        cases c with
        | factor d =>
          have hd : 2 ≤ d ∧ d < r ∧ r % d = 0 := of_decide_eq_true hrow
          exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero hd.2.2) hd.1 hd.2.1
            (ht.prime r hr).1
        | high => exact hnext .high hrow
        | split L rows => exact hnext (.split L rows) hrow

private def pool (q : ℕ) : List ℕ := [31, 47, 71, 73, 191, q]

private theorem square_in_prod {S : Finset ℕ} {p r s : ℕ}
    (hr : r ∈ S) (hs : s ∈ S) (hne : s ≠ r) (hpr : p ∣ r + 1) (hps : p ∣ s + 1) :
    p ^ 2 ∣ ∏ t ∈ S, (t + 1) := by
  rw [← mul_prod_erase S (fun t => t + 1) hr, pow_two]
  exact mul_dvd_mul hpr (hps.trans (dvd_prod_of_mem _ (mem_erase.mpr ⟨hne, hs⟩)))

private theorem starting_tail {S : Finset ℕ} {q : ℕ}
    (hS : ∀ r ∈ S, r.Prime ∧ 191 ≤ r ∧ r ∉ excluded)
    (h191 : 191 ∈ S)
    (hclosed : ∀ r ∈ S, ∀ l : ℕ, l.Prime → l ∣ r + 1 →
      l ∈ ({2, 3, 31, 47, 71, 73, 127} : Finset ℕ) ∨ l ∈ S)
    (hsquare : ∀ l ∈ S, ¬ l ^ 2 ∣ ∏ r ∈ S, (r + 1))
    (hspecial : ∀ l ∈ ({31, 47, 71, 73, 127} : Finset ℕ),
      l ∣ ∏ r ∈ S, (r + 1) ∧ ¬ l ^ 2 ∣ ∏ r ∈ S, (r + 1))
    (hthree : (∑ r ∈ S, (r + 1).factorization 3) = 2)
    (hq : q ∈ S) (hq127 : 127 ∣ q + 1) (hcases : q = 761 ∨ q = 1523) :
    Tail q 192 (pool q) ((S.erase 191).erase q) := by
  let T := (S.erase 191).erase q
  have hnq : q ≠ 191 := by omega
  have hq' : q ∈ S.erase 191 := mem_erase.mpr ⟨hnq, hq⟩
  have hsub : T ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
  have v191 : (192 : ℕ).factorization 3 = 1 := by decide +kernel
  have vq : (q + 1).factorization 3 = 1 := by
    rcases hcases with h | h <;> subst q <;> decide +kernel
  have hsum : (∑ r ∈ T, (r + 1).factorization 3) = 0 := by
    rw [← add_sum_erase S _ h191, ← add_sum_erase (S.erase 191) _ hq'] at hthree
    change (192 : ℕ).factorization 3 + ((q + 1).factorization 3 +
      ∑ r ∈ T, (r + 1).factorization 3) = 2 at hthree
    omega
  have hnot3 (r : ℕ) (hr : r ∈ T) : ¬ 3 ∣ r + 1 := by
    intro hd
    have hpos := Nat.prime_three.factorization_pos_of_dvd (by omega) hd
    have hle := Finset.single_le_sum (f := fun r : ℕ => (r + 1).factorization 3)
      (fun r _ => Nat.zero_le _) hr
    omega
  have hnot127 (r : ℕ) (hr : r ∈ T) : ¬ 127 ∣ r + 1 := by
    intro hd
    exact (hspecial 127 (by simp)).2 (square_in_prod hq (hsub hr) (ne_of_mem_erase hr) hq127 hd)
  have hclass (r : ℕ) (hr : r ∈ T) (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hd : p ∣ r + 1) :
      p ∈ ({31, 47, 71, 73} : Finset ℕ) ∨ p ∈ S := by
    rcases hclosed r (hsub hr) p hp hd with hp' | hp'
    · simp only [mem_insert, mem_singleton] at hp'
      rcases hp' with h | h | h | h | h | h | h
      · exact (hp2 h).elim
      · exact (hnot3 r hr (h ▸ hd)).elim
      · exact Or.inl (by simp [h])
      · exact Or.inl (by simp [h])
      · exact Or.inl (by simp [h])
      · exact Or.inl (by simp [h])
      · exact (hnot127 r hr (h ▸ hd)).elim
    · exact Or.inr hp'
  have hnotsq (r : ℕ) (hr : r ∈ T) (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hd : p ∣ r + 1) :
      ¬ p ^ 2 ∣ ∏ s ∈ S, (s + 1) := by
    rcases hclass r hr p hp hp2 hd with hp' | hp'
    · have hmem : p ∈ ({31, 47, 71, 73, 127} : Finset ℕ) := by
        simp only [mem_insert, mem_singleton] at hp' ⊢
        tauto
      exact (hspecial p hmem).2
    · exact hsquare p hp'
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    have := (hS r (hsub hr)).2.1
    have := ne_of_mem_erase (mem_of_mem_erase hr)
    omega
  · intro r hr
    obtain ⟨hp, hl, he⟩ := hS r (hsub hr)
    exact ⟨hp, hl, he, ne_of_mem_erase hr, hnot3 r hr⟩
  · intro r hr p hp hp2 hd
    have hpd : p ∣ r + 1 := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hd
    exact hnotsq r hr p hp hp2 hpd (hd.trans (dvd_prod_of_mem _ (hsub hr)))
  · intro r hr s hs p hp hp2 hdr hds
    by_contra hne
    exact hnotsq r hr p hp hp2 hdr
      (square_in_prod (hsub hr) (hsub hs) (Ne.symm hne) hdr hds)
  · intro r hr p hp hp2 hd
    rcases hclass r hr p hp hp2 hd with he | he
    · left
      simp only [mem_insert, mem_singleton] at he
      simp only [pool, List.mem_cons, List.not_mem_nil, or_false]
      tauto
    · by_cases h : p = q
      · exact Or.inl (by simp [pool, h])
      by_cases h' : p = 191
      · exact Or.inl (by simp [pool, h'])
      exact Or.inr (mem_erase.mpr ⟨h, mem_erase.mpr ⟨h', he⟩⟩)

private theorem starting_window {S : Finset ℕ} {q : ℕ}
    (hS : ∀ r ∈ S, r.Prime) (h191 : 191 ∈ S) (hq : q ∈ S) (hnq : q ≠ 191)
    (hlo : highN * (∏ r ∈ S, r) * 2 ^ 424 ≤ highD * (∏ r ∈ S, (r + 1)) * (2 ^ 424 + 1))
    (hhi : highD * (∏ r ∈ S, (r + 1)) < highN * (∏ r ∈ S, r)) :
    let T := (S.erase 191).erase q
    lower ≤ ratio (192 * (q + 1)) (191 * q) T ∧ ratio (192 * (q + 1)) (191 * q) T < upper := by
  dsimp only
  have hhq : q ∈ S.erase 191 := mem_erase.mpr ⟨hnq, hq⟩
  have he : ratio (192 * (q + 1)) (191 * q) ((S.erase 191).erase q) = ratio 1 1 S := by
    rw [ratio_erase hhq]
    simpa using (ratio_erase (a := 1) (b := 1) h191)
  rw [he]
  let P : ℚ := ∏ r ∈ S, ((r : ℚ) + 1)
  let Q : ℚ := ∏ r ∈ S, (r : ℚ)
  have hQ : 0 < Q := Finset.prod_pos (fun r hr => by exact_mod_cast (hS r hr).pos)
  have hQ' : (0 : ℚ) < (highD : ℚ) := by decide
  have he' : ratio 1 1 S = P / Q := by simp [ratio, abundancy, prod_div_distrib, P, Q]
  rw [he']
  constructor
  · apply le_trans (b := (highN : ℚ) * 2 ^ 424 / ((highD : ℚ) * (2 ^ 424 + 1)))
    · unfold lower
      apply (div_le_div_iff₀ (by decide : (0 : ℚ) < (lowD : ℚ)) (by positivity)).mpr
      exact_mod_cast (show lowN * (highD * (2 ^ 424 + 1)) ≤ highN * 2 ^ 424 * lowD by
        decide +kernel)
    · have hpos : (0 : ℚ) < (highD : ℚ) * (2 ^ 424 + 1) := by positivity
      apply (div_le_div_iff₀ hpos hQ).mpr
      have hlo' : (highN : ℚ) * Q * 2 ^ 424 ≤ (highD : ℚ) * P * (2 ^ 424 + 1) := by
        dsimp only [P, Q]
        simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_prod, Nat.cast_one,
          Nat.cast_ofNat] using (Nat.cast_le (α := ℚ)).2 hlo
      simpa only [mul_assoc, mul_comm, mul_left_comm] using hlo'
  · unfold upper
    apply (div_lt_div_iff₀ hQ hQ').mpr
    have hhi' : (highD : ℚ) * P < (highN : ℚ) * Q := by
      dsimp only [P, Q]
      simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_prod, Nat.cast_one] using
        (Nat.cast_lt (α := ℚ)).2 hhi
    simpa only [mul_comm] using hhi'

/-- A composite row is discharged by its divisor. The other rows require
the corresponding continuation of the search. -/
private def continuation (c : Certificate) : Bool :=
  match c with
  | .factor _ => false
  | _ => true

private def certifiedRows (q m L : ℕ) (A : List ℕ) (rows : List Certificate) :
    List (ℕ × Certificate) :=
  ((candidates q m L A).zip rows).filter (fun (_, c) => continuation c)

private def checkDivisors (q m L : ℕ) (A : List ℕ) (rows : List Certificate) : Bool :=
  let rs := candidates q m L A
  (rs.length == rows.length) && (rs.zip rows).all (fun (r, c) => rowOK (fun _ _ => true) r c)

private theorem join_checks {q fuel m a b L : ℕ} {A : List ℕ} {rows : List Certificate}
    {next : List (ℕ × Certificate)}
    (hcut : a * lowD * (L - 1) + b * lowN * (2 * (A.length + 2)) < b * lowN * (L - 1))
    (hdiv : checkDivisors q m L A rows = true)
    (hnext : certifiedRows q m L A rows = next)
    (hchecks : ∀ r c, (r, c) ∈ next →
      check q fuel (r + 1) (advance A r) (a * (r + 1)) (b * r) c = true) :
    check q (fuel + 1) m A a b (.split L rows) = true := by
  simp only [checkDivisors, Bool.and_eq_true, beq_iff_eq] at hdiv
  simp only [check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  refine ⟨⟨hcut, hdiv.1⟩, List.all_eq_true.mpr ?_⟩
  rintro ⟨r, c⟩ hr
  have hd := List.all_eq_true.mp hdiv.2 (r, c) hr
  have hc : continuation c = true → (r, c) ∈ next := fun h => by
    rw [← hnext]
    exact List.mem_filter.mpr ⟨hr, h⟩
  cases c with
  | factor d => exact hd
  | high => exact hchecks r .high (hc rfl)
  | split L rows => exact hchecks r (.split L rows) (hc rfl)

/- Each row either supplies a proper divisor or continues with the next prime. -/

private def node2 : Certificate :=
  .split 24349 [
    .split 26538 [
      .split 25394 [
      ],
      .factor 43
    ],
    .split 28467 [
      .split 31506 [
        .factor 37
      ],
      .factor 37, .factor 59
    ],
    .split 23153 [
    ],
    .factor 59, .factor 43,
    .split 25569 [
      .split 28331 [
      ],
      .split 30840 [
        .split 34950 [
          .factor 181
        ]
      ]
    ]
  ]

private def node3 : Certificate :=
  .split 23025 [
    .split 31418 [
      .split 35162 [
        .factor 181, .factor 37,
        .split 34504 [
          .factor 181
        ],
        .factor 43
      ],
      .factor 41,
      .split 38629 [
        .split 44450 [
          .factor 181, .factor 37
        ],
        .factor 41, .factor 37, .factor 59
      ],
      .factor 37,
      .split 30492 [
      ],
      .factor 59, .factor 43,
      .split 34828 [
        .split 40162 [
          .factor 181
        ],
        .factor 41,
        .split 45399 [
          .split 54906 [
            .factor 181, .factor 113
          ],
          .factor 41
        ]
      ]
    ],
    .factor 41,
    .split 27212 [
      .factor 41, .factor 37, .factor 59
    ],
    .split 21648 [
    ],
    .factor 59, .factor 43,
    .split 24080 [
      .factor 41,
      .split 29508 [
        .factor 41
      ]
    ]
  ]

private def node4 : Certificate :=
  .split 21212 [
    .factor 59
  ]

private def node6 : Certificate :=
  .split 36931 [
    .split 42216 [
      .factor 181, .factor 37,
      .split 42310 [
        .factor 181
      ]
    ],
    .split 47316 [
      .split 56356 [
        .factor 181, .factor 113, .factor 37
      ],
      .factor 37
    ],
    .factor 37,
    .split 36432 [
    ]
  ]

private def node7 : Certificate :=
  .split 33097 [
    .split 49805 [
      .split 59923 [
        .factor 181, .factor 113, .factor 43, .factor 37,
        .split 63451 [
          .factor 181, .factor 113
        ]
      ],
      .factor 113,
      .split 70750 [
        .split 93076 [
          .factor 181, .factor 41,
          .split 101331 [
            .factor 41, .factor 97
          ],
          .factor 113, .factor 37
        ],
        .split 75419 [
          .factor 41
        ],
        .factor 113, .factor 37
      ],
      .factor 37,
      .split 51087 [
        .factor 113
      ]
    ],
    .split 42502 [
      .factor 37
    ],
    .factor 37,
    .split 32168 [
    ]
  ]

private def node9 : Certificate :=
  .split 56073 [
    .split 69234 [
      .factor 181, .factor 113, .factor 43, .factor 37,
      .split 75555 [
        .factor 181, .factor 113
      ]
    ],
    .factor 41, .factor 113,
    .split 84105 [
      .factor 41,
      .split 117657 [
        .factor 181, .factor 41, .factor 113,
        .split 111316 [
        ],
        .factor 37, .factor 157
      ],
      .factor 41, .factor 113, .factor 37
    ],
    .factor 43, .factor 37,
    .split 58653 [
      .factor 113
    ]
  ]

private def node12 : Certificate :=
  .split 134359 [
    .split 158302 [
      .split 167150 [
      ]
    ],
    .factor 181,
    .split 152266 [
      .split 180855 [
        .split 192496 [
        ]
      ],
      .split 161397 [
      ],
      .split 146841 [
        .split 177632 [
          .split 190184 [
          ]
        ]
      ],
      .factor 157
    ],
    .factor 113, .factor 43,
    .split 128291 [
    ],
    .factor 37, .factor 157,
    .split 186612 [
      .split 230442 [
        .factor 131
      ],
      .factor 181,
      .split 228624 [
        .split 288669 [
          .factor 131
        ],
        .factor 131
      ],
      .factor 113
    ]
  ]

private def node13 : Certificate :=
  .split 100419 [
  ]

private def node15 : Certificate :=
  .split 248866 [
    .factor 131
  ]

private def node17 : Certificate :=
  .split 1034997 [
    .split 1263176 [
      .split 1336350 [
        .factor 331,
        .split 1281823 [
          .factor 331,
          .split 1356563 [
            .factor 331
          ]
        ],
        .split 1409974 [
          .factor 331
        ]
      ],
      .factor 331,
      .split 1338882 [
        .split 1421376 [
          .factor 331,
          .split 1368177 [
            .factor 331,
            .split 1453663 [
              .factor 331
            ]
          ],
          .split 1504960 [
            .factor 331
          ]
        ],
        .factor 331,
        .split 1284386 [
          .factor 331,
          .split 1359433 [
            .factor 331
          ]
        ],
        .split 1412793 [
          .factor 331
        ]
      ],
      .split 1207989 [
        .factor 331,
        .split 1274145 [
          .factor 331
        ]
      ],
      .split 1328761 [
        .factor 331
      ]
    ],
    .split 1090576 [
    ],
    .factor 131,
    .split 1133228 [
      .split 1430972 [
        .split 1535761 [
          .factor 331,
          .split 1644302 [
            .factor 331
          ]
        ],
        .factor 421, .factor 331,
        .split 1539442 [
          .split 1661397 [
            .factor 331,
            .split 1789162 [
              .factor 331
            ]
          ],
          .factor 331,
          .split 1648521 [
            .factor 331
          ]
        ],
        .split 1524753 [
          .factor 331
        ]
      ],
      .factor 421,
      .split 1208131 [
        .factor 331,
        .split 1282106 [
          .factor 331
        ]
      ]
    ],
    .factor 571
  ]

private def node18 : Certificate :=
  .split 798542 [
  ]

private def node24 : Certificate :=
  .split 50274608 [
    .split 52722985 [
      .factor 89
    ],
    .factor 89,
    .split 48304269 [
    ],
    .split 43544349 [
    ]
  ]

private def node25 : Certificate :=
  .split 50275208 [
    .split 53949485 [
      .split 56778949 [
      ],
      .split 52051572 [
        .split 54958194 [
        ]
      ],
      .split 46928296 [
      ]
    ],
    .split 52723645 [
    ],
    .split 48304878 [
    ],
    .split 43544899 [
    ]
  ]

private def node26 : Certificate :=
  .split 48460119 [
    .factor 229,
    .split 52231874 [
      .factor 229,
      .split 50089969 [
      ]
    ],
    .split 52232586 [
      .factor 229,
      .split 56641148 [
        .factor 229,
        .split 54620663 [
        ]
      ],
      .split 50090697 [
      ]
    ],
    .factor 181,
    .split 46253953 [
    ]
  ]

private def node27 : Certificate :=
  .split 48553580 [
    .split 52059675 [
      .split 54967227 [
        .factor 89
      ],
      .factor 89
    ],
    .split 52340466 [
      .split 56437873 [
        .split 59871164 [
          .factor 89
        ],
        .factor 89
      ],
      .split 55280353 [
        .factor 89
      ],
      .factor 89
    ],
    .split 52341181 [
      .split 56438705 [
        .split 59872100 [
        ]
      ],
      .split 56768871 [
        .split 61621092 [
          .split 65736958 [
          ]
        ],
        .split 60243791 [
        ]
      ],
      .split 55281151 [
      ]
    ],
    .factor 61,
    .split 50388075 [
      .factor 229,
      .split 54630577 [
        .factor 229
      ],
      .split 54974450 [
        .factor 229,
        .split 60063413 [
          .factor 229
        ]
      ],
      .split 54975327 [
        .factor 229,
        .split 60064460 [
          .factor 229
        ],
        .split 60480404 [
          .factor 229,
          .split 66697422 [
            .factor 229
          ]
        ]
      ],
      .factor 181
    ],
    .factor 181
  ]

private def node28 : Certificate :=
  .split 45060814 [
  ]

private def node29 : Certificate :=
  .split 61956655 [
    .factor 47, .factor 61,
    .split 68258506 [
      .split 73345390 [
      ]
    ],
    .split 68259723 [
      .factor 397,
      .split 75988995 [
        .factor 397,
        .split 82346999 [
          .factor 397
        ],
        .factor 241
      ],
      .split 73346795 [
        .factor 397
      ]
    ],
    .split 66118984 [
    ],
    .factor 1447, .factor 181
  ]

private def node30 : Certificate :=
  .split 40616082 [
  ]

private def node23 : Certificate :=
  .split 47068973 [
    .factor 47, node24, node25, .factor 37, .factor 61, node26, .factor 1447, .factor 181, node27, node28,
    .factor 211, node29, .factor 79, node30
  ]

private def node31 : Certificate :=
  .split 30715796 [
    .factor 181
  ]

private def node32 : Certificate :=
  .split 30753317 [
    .factor 61,
    .split 30219207 [
      .factor 181
    ],
    .factor 181
  ]

private def node33 : Certificate :=
  .split 35636228 [
    .factor 47, .factor 61, .factor 71,
    .split 37635096 [
    ],
    .factor 1447, .factor 181
  ]

private def node34 : Certificate :=
  .split 154179440 [
    .factor 47, .high, .factor 181, .high, .factor 71,
    .split 174189158 [
      .factor 373, .factor 1381,
      .split 177961396 [
        .factor 373, .factor 1381
      ]
    ],
    .factor 373, .factor 233,
    .split 200177748 [
      .factor 397, .factor 181,
      .split 235266629 [
        .factor 373, .factor 137,
        .split 252320812 [
          .factor 373
        ]
      ],
      .factor 373,
      .split 251288283 [
        .factor 397, .factor 181,
        .split 309173538 [
          .factor 373,
          .split 325614999 [
          ],
          .factor 137
        ],
        .factor 373, .factor 137
      ],
      .factor 137,
      .split 208722205 [
        .factor 373
      ]
    ],
    .factor 1381,
    .split 182819299 [
      .factor 181,
      .split 211648348 [
        .factor 373, .factor 1381, .factor 137
      ],
      .factor 373, .factor 1381, .factor 89
    ],
    .factor 37, .factor 89, .factor 61,
    .split 239903170 [
      .factor 229, .factor 181,
      .split 299356395 [
        .factor 373, .factor 1381
      ],
      .factor 373,
      .split 398032015 [
        .factor 397, .factor 229, .factor 181,
        .split 593643687 [
          .factor 233,
          .split 632498639 [
            .factor 233,
            .split 672908847 [
            ]
          ],
          .split 629102355 [
          ],
          .factor 373,
          .split 665314816 [
            .factor 233,
            .split 714506819 [
              .factor 233,
              .split 766506087 [
              ]
            ],
            .split 710175747 [
            ]
          ]
        ],
        .factor 373,
        .split 429019493 [
        ]
      ],
      .factor 1381
    ],
    .split 155109829 [
      .factor 373, .factor 1381
    ]
  ]

private def node22 : Certificate :=
  .split 31169444 [
    .factor 47, node23, .factor 71, .factor 233, .factor 331, .factor 37, .factor 61, node31,
    .factor 1447, .factor 181, .high, .high, node32, .factor 61, .factor 211, node33, node34, .factor 79
  ]

private def node35 : Certificate :=
  .split 15481240 [
    .factor 47, .factor 37, .factor 1447, .factor 211,
    .split 15668062 [
      .factor 47, .factor 61, .factor 1447
    ],
    .factor 79
  ]

private def node38 : Certificate :=
  .split 64534890 [
    .factor 47,
    .split 71402533 [
      .factor 397,
      .split 75414543 [
      ],
      .split 76987993 [
        .factor 397,
        .split 81672823 [
        ]
      ],
      .split 71079424 [
        .factor 397,
        .split 77280912 [
          .factor 397
        ]
      ],
      .split 70162436 [
        .factor 397,
        .split 74489047 [
        ],
        .split 76198153 [
          .factor 397,
          .split 81328390 [
          ]
        ]
      ]
    ],
    .split 69063506 [
      .split 72810072 [
      ]
    ],
    .split 63593990 [
      .split 68512892 [
      ]
    ],
    .split 70747278 [
      .split 79405278 [
        .split 84992291 [
        ],
        .split 87224582 [
          .split 94013152 [
          ]
        ]
      ],
      .factor 47,
      .split 75148582 [
      ],
      .split 80135705 [
        .factor 397,
        .split 91427452 [
          .factor 397,
          .split 98914067 [
          ],
          .split 101950615 [
            .factor 397,
            .split 111348380 [
            ]
          ]
        ],
        .split 85829663 [
        ],
        .split 88106745 [
          .factor 397,
          .split 95038782 [
          ]
        ]
      ],
      .split 76888441 [
        .split 82115237 [
        ]
      ]
    ],
    .split 62858971 [
      .split 67660532 [
        .split 71675254 [
        ]
      ]
    ]
  ]

private def node40 : Certificate :=
  .split 197449538 [
    .factor 373, .factor 1381,
    .split 247003961 [
      .factor 373, .factor 1381, .factor 73
    ],
    .split 231549590 [
      .factor 373, .factor 1381,
      .split 313502637 [
        .factor 223, .factor 373, .factor 1381
      ]
    ],
    .factor 73
  ]

private def node42 : Certificate :=
  .split 479766473 [
    .factor 223, .factor 373, .factor 1381,
    .split 520554205 [
      .factor 59
    ],
    .split 936083969 [
      .factor 233, .factor 223, .factor 373, .factor 1381,
      .split 1105018333 [
        .factor 233,
        .split 1164963672 [
          .factor 18401
        ],
        .factor 277
      ],
      .factor 821, .factor 277, .factor 73
    ],
    .factor 5519, .factor 821,
    .split 992699770 [
      .factor 233, .factor 223, .factor 373, .factor 1381, .high, .factor 53
    ],
    .factor 73, .factor 59
  ]

private def node43 : Certificate :=
  .split 479826597 [
    .factor 397,
    .split 1683619580 [
      .factor 233,
      .split 1826844686 [
        .factor 14437, .factor 53, .factor 18401
      ],
      .factor 397, .factor 1483, .factor 223, .factor 373,
      .split 2322122343 [
        .factor 233,
        .split 2700331007 [
          .factor 41
        ],
        .split 2603664679 [
          .split 3048856784 [
            .factor 41
          ],
          .factor 41, .factor 18401
        ],
        .factor 1483, .factor 53, .factor 277, .factor 18401, .factor 59
      ],
      .factor 14437, .high, .factor 53, .factor 5519, .factor 821, .factor 277, .factor 18401, .high,
      .factor 73, .factor 59
    ],
    .factor 229, .factor 223, .factor 373,
    .split 520624987 [
      .factor 59
    ],
    .split 936312879 [
      .factor 233, .factor 397, .factor 229, .factor 223, .factor 373,
      .split 1105337336 [
        .factor 233, .factor 1483, .factor 277
      ],
      .factor 821, .factor 277, .factor 73
    ],
    .factor 5519, .factor 821,
    .split 992985824 [
      .factor 233, .factor 397, .factor 229, .factor 223, .factor 373, .high, .factor 53
    ],
    .factor 73, .factor 59
  ]

private def node44 : Certificate :=
  .split 390868066 [
    .factor 229, .factor 223, .factor 373, .factor 1381,
    .split 417520815 [
    ],
    .factor 821, .factor 73
  ]

private def node45 : Certificate :=
  .split 1124552940 [
    .factor 233, .high, .factor 47, .high, .factor 229, .factor 47, .factor 223, .high, .factor 1381,
    .split 1412872480 [
      .factor 233, .factor 47, .factor 53
    ],
    .high, .factor 53, .factor 5519
  ]

private def node46 : Certificate :=
  .split 375509076 [
    .factor 229, .factor 223, .factor 373, .factor 1381,
    .split 651853100 [
      .factor 233, .factor 229, .factor 223, .factor 373, .factor 1381
    ]
  ]

private def node41 : Certificate :=
  .split 279761350 [
    node42, .factor 229, .factor 47, .factor 373, node43, .factor 1381, node44, node45, node46, .factor 73
  ]

private def node47 : Certificate :=
  .split 197459721 [
    .factor 397,
    .split 279783180 [
      .factor 397, .factor 373,
      .split 390910679 [
        .factor 397, .factor 223, .factor 373,
        .split 417569438 [
        ],
        .factor 821, .factor 73
      ],
      .split 375552776 [
        .factor 397, .factor 223, .factor 373,
        .split 651984799 [
          .factor 233, .factor 397, .factor 223, .factor 373
        ]
      ],
      .factor 73
    ],
    .factor 229, .factor 373,
    .split 247019897 [
      .factor 397, .factor 229, .factor 373, .factor 73
    ],
    .split 231565150 [
      .factor 397, .factor 229, .factor 373,
      .split 313531161 [
        .factor 397, .factor 229, .factor 223, .factor 373
      ]
    ],
    .factor 73
  ]

private def node48 : Certificate :=
  .split 180549550 [
    .factor 229, .factor 373, .factor 1381, .factor 73
  ]

private def node50 : Certificate :=
  .split 376021950 [
    .split 405388521 [
      .factor 223,
      .split 437578333 [
      ]
    ],
    .factor 229, .factor 223, .factor 1381,
    .split 403558593 [
    ],
    .split 653400157 [
      .factor 233,
      .split 747492597 [
        .factor 233, .factor 223,
        .split 864796361 [
          .factor 233
        ]
      ],
      .factor 229, .factor 223, .factor 1381,
      .split 741294566 [
        .factor 233
      ]
    ]
  ]

private def node51 : Certificate :=
  .split 392939638 [
    .split 996292148 [
      .factor 233,
      .split 1232936416 [
        .factor 233,
        .split 1316948244 [
        ],
        .factor 223,
        .split 1588291041 [
          .factor 233,
          .split 1730502062 [
          ],
          .factor 53
        ],
        .factor 53, .factor 5519
      ],
      .factor 223, .factor 1381,
      .split 1216164259 [
        .factor 233,
        .split 1297830238 [
        ],
        .factor 53
      ],
      .high, .factor 53, .factor 5519
    ],
    .factor 223, .factor 1381,
    .split 423109237 [
    ],
    .split 706236320 [
      .factor 233, .factor 47, .factor 223, .factor 1381,
      .split 810049585 [
        .factor 233, .factor 47
      ]
    ]
  ]

private def node52 : Certificate :=
  .split 392984450 [
    .factor 397,
    .split 996580277 [
      .factor 233,
      .split 1233377707 [
        .factor 233, .factor 1483, .factor 223,
        .split 1589023441 [
          .factor 233, .factor 1483, .factor 53
        ],
        .factor 53, .factor 5519
      ],
      .factor 397, .factor 229, .factor 223,
      .split 1216593623 [
        .factor 233, .factor 1483, .factor 53
      ],
      .high, .factor 53, .factor 5519
    ],
    .split 1124944959 [
      .factor 233,
      .split 1194469374 [
      ],
      .factor 397, .factor 1483, .high, .factor 47, .factor 223,
      .split 1413491339 [
        .factor 233,
        .split 1525023672 [
        ],
        .factor 1483, .factor 47, .factor 53
      ],
      .high, .factor 53, .factor 5519
    ],
    .factor 229, .factor 223,
    .split 423161194 [
    ],
    .split 706381089 [
      .factor 233, .factor 397, .factor 47, .factor 229, .factor 223,
      .split 810240050 [
        .factor 233, .factor 47
      ]
    ]
  ]

private def node53 : Certificate :=
  .split 325557482 [
    .factor 229, .factor 223, .factor 1381,
    .split 345998028 [
    ]
  ]

private def node49 : Certificate :=
  .split 238060229 [
    node50, node51, .factor 229, .factor 47, node52, .factor 1381, node53
  ]

private def node54 : Certificate :=
  .split 167380075 [
    .factor 229, .factor 373, .factor 1381,
    .split 206378613 [
      .factor 229, .factor 373, .factor 1381
    ]
  ]

private def node39 : Certificate :=
  .split 152561985 [
    .factor 47, node40, .factor 229, .factor 47, node41, .factor 373, node47, .factor 1381, node48,
    node49, node54, .factor 211
  ]

private def node55 : Certificate :=
  .split 58874292 [
    .split 62620249 [
    ],
    .split 57536924 [
      .split 61533992 [
      ]
    ],
    .split 56934589 [
      .split 60845563 [
      ]
    ]
  ]

private def node56 : Certificate :=
  .split 57274871 [
  ]

private def node57 : Certificate :=
  .split 52531684 [
    .split 55843560 [
    ]
  ]

private def node58 : Certificate :=
  .split 57319092 [
    .split 62873327 [
      .split 67677165 [
        .split 71693919 [
        ]
      ]
    ],
    .factor 47,
    .split 63330393 [
      .split 70180321 [
        .factor 397,
        .split 74509207 [
        ],
        .split 76219249 [
          .factor 397,
          .split 81352422 [
          ]
        ]
      ],
      .split 68207039 [
        .factor 397,
        .split 72288834 [
        ]
      ]
    ],
    .split 61284909 [
    ]
  ]

private def node59 : Certificate :=
  .split 52029130 [
    .split 55275984 [
    ]
  ]

private def node37 : Certificate :=
  .split 54125058 [
    .factor 47, .factor 47, node38, node39, .factor 71, node55, node56, node57, node58, node59,
    .factor 211
  ]

private def node60 : Certificate :=
  .split 27030545 [
    .split 26299618 [
    ]
  ]

private def node61 : Certificate :=
  .split 35645023 [
    .factor 47,
    .split 37644535 [
    ],
    .split 39881677 [
      .split 42401549 [
      ],
      .split 42402018 [
        .split 45261862 [
          .split 43029409 [
          ]
        ]
      ],
      .split 40358716 [
        .split 43035561 [
        ],
        .split 43248670 [
          .split 46337270 [
          ]
        ],
        .split 43249213 [
          .split 46337893 [
          ],
          .split 46585057 [
            .split 50188424 [
              .split 53202950 [
              ]
            ]
          ]
        ]
      ]
    ],
    .split 37644906 [
      .split 39882121 [
      ]
    ],
    .split 35600911 [
      .split 37830823 [
        .split 40173107 [
        ]
      ],
      .split 37831238 [
        .split 40173575 [
        ],
        .split 40359221 [
          .split 43036135 [
          ]
        ]
      ]
    ],
    .factor 211
  ]

private def node62 : Certificate :=
  .split 24192726 [
  ]

private def node36 : Certificate :=
  .split 25015372 [
    .factor 47, node37, node60, node61, .factor 71, .factor 233, .factor 331, .high, node62, .factor 61,
    .factor 211
  ]

private def node63 : Certificate :=
  .split 27505312 [
    .factor 47, .factor 43,
    .split 29720059 [
      .factor 61,
      .split 29173566 [
        .factor 181
      ],
      .factor 181
    ],
    .split 39185981 [
      .factor 47,
      .split 41382730 [
      ],
      .factor 43,
      .split 43840373 [
        .split 46608392 [
        ],
        .split 46608908 [
          .split 49750092 [
            .split 52146430 [
            ]
          ]
        ],
        .factor 61,
        .split 44729535 [
          .factor 229,
          .split 47923784 [
            .factor 229
          ],
          .split 47924384 [
            .factor 229,
            .split 51610034 [
              .factor 229
            ]
          ],
          .factor 181
        ],
        .factor 181
      ],
      .split 41383137 [
        .split 43840861 [
        ]
      ],
      .factor 37, .factor 61,
      .split 39468238 [
        .factor 229,
        .split 41934520 [
          .factor 229
        ],
        .split 41934979 [
          .factor 229,
          .split 44730093 [
            .factor 229
          ]
        ],
        .factor 181
      ],
      .factor 1447, .factor 181
    ],
    .factor 71, .factor 233, .factor 331, .factor 37,
    .split 26839987 [
    ],
    .factor 1447
  ]

private def node64 : Certificate :=
  .split 13202173 [
    .factor 47, .factor 1447
  ]

private def node65 : Certificate :=
  .split 18460489 [
    .factor 47,
    .split 25146329 [
      .factor 47,
      .split 27183515 [
        .split 26429726 [
        ]
      ],
      .split 35911512 [
        .factor 47,
        .split 37941885 [
        ],
        .factor 37,
        .split 40215575 [
          .split 42779174 [
          ],
          .factor 37,
          .split 42779652 [
            .split 45692411 [
            ]
          ],
          .factor 61,
          .split 40665921 [
            .factor 229,
            .split 43601638 [
              .factor 229
            ],
            .factor 37,
            .split 43602190 [
              .factor 229,
              .split 46994842 [
                .factor 229
              ]
            ]
          ]
        ],
        .split 37942261 [
          .split 40216026 [
          ]
        ],
        .factor 37, .factor 61,
        .split 35839740 [
          .split 38100620 [
            .factor 229
          ],
          .factor 37,
          .split 38101042 [
            .factor 229,
            .split 40666434 [
              .factor 229
            ]
          ]
        ]
      ],
      .factor 71, .factor 37,
      .split 24302779 [
      ]
    ],
    .split 19535252 [
      .split 18573905 [
      ]
    ],
    .split 23669346 [
      .factor 47,
      .split 25465703 [
        .split 24634541 [
        ]
      ],
      .factor 37,
      .split 22776562 [
      ]
    ],
    .factor 71, .factor 233, .factor 37,
    .split 17497707 [
    ]
  ]

private def node21 : Certificate :=
  .split 13257047 [
    .factor 47, node22, node35, .factor 233, .factor 331, .factor 37, .factor 1447, node36, node63,
    .factor 61, .factor 211, node64, node65, .factor 79
  ]

private def node66 : Certificate :=
  .split 6008857 [
  ]

private def node70 : Certificate :=
  .split 4967291021 [
    .factor 9241, .factor 1129,
    .split 4717569919 [
    ],
    .factor 103,
    .split 4934450412 [
      .factor 9241, .factor 1129,
      .split 4655213233 [
      ],
      .factor 103
    ],
    .factor 53, .factor 6203
  ]

private def node71 : Certificate :=
  .split 6845820800 [
    .factor 233,
    .split 9243510597 [
      .factor 9241, .factor 1129,
      .split 9217230057 [
        .factor 5591
      ],
      .factor 103, .factor 257,
      .split 10083111329 [
        .factor 9241, .factor 1129,
        .split 10162940421 [
        ],
        .factor 103, .factor 257
      ],
      .factor 53, .factor 6203, .factor 5591
    ],
    .factor 2131, .factor 7247, .factor 1129, .factor 14437,
    .split 6615600740 [
    ],
    .factor 53, .factor 103, .factor 53,
    .split 7108506058 [
      .factor 1129,
      .split 6862715489 [
      ],
      .factor 103
    ],
    .factor 18401, .factor 53, .factor 6203
  ]

private def node72 : Certificate :=
  .split 14686165448 [
    .factor 233,
    .split 26316412973 [
      .factor 9241, .factor 41, .factor 761, .factor 409, .factor 103,
      .split 47186485273 [
        .factor 9241, .factor 761, .factor 59, .factor 409, .factor 103
      ],
      .factor 53, .factor 233, .factor 5591
    ],
    .factor 41, .high, .factor 761, .factor 2131, .factor 7247, .factor 53, .factor 409, .factor 103,
    .split 18887381119 [
      .factor 761, .factor 409, .factor 103
    ],
    .factor 18401, .factor 53, .factor 59, .factor 5591
  ]

private def node73 : Certificate :=
  .split 3889646887 [
    .factor 103
  ]

private def node69 : Certificate :=
  .split 4007123084 [
    .factor 233, node70, node71, .factor 3319, .factor 2131, .factor 373, .factor 1381, .factor 7247,
    node72, .factor 14437, .factor 53, .factor 103, .factor 5519, .factor 53, .factor 821, node73,
    .factor 18401, .factor 73, .factor 6203, .factor 59
  ]

private def node74 : Certificate :=
  .split 1116146300 [
    .factor 233, .factor 8941, .factor 53, .factor 41, .factor 59
  ]

private def node68 : Certificate :=
  .split 928156770 [
    .factor 233, .factor 3319, .factor 71, node69, .factor 373, .high, .factor 1381, node74, .high,
    .factor 53, .factor 5519, .factor 821, .high, .factor 41, .high, .high, .factor 73, .factor 59
  ]

private def node75 : Certificate :=
  .split 179968770 [
    .factor 227,
    .split 211475905 [
      .factor 227, .factor 373, .factor 1381, .factor 73
    ],
    .factor 373, .factor 1381,
    .split 225858230 [
      .factor 227,
      .split 277800339 [
        .factor 227, .factor 373, .factor 1381, .factor 73
      ],
      .factor 373, .factor 1381, .factor 73
    ],
    .split 218719415 [
      .factor 227, .factor 373, .factor 1381,
      .split 302848235 [
        .split 323404094 [
          .split 346265247 [
          ]
        ],
        .factor 227, .factor 373, .factor 1381
      ]
    ],
    .split 209252143 [
      .factor 227,
      .split 259902685 [
        .factor 227, .factor 373, .factor 1381
      ],
      .factor 373, .factor 1381,
      .split 284994498 [
        .factor 227,
        .split 387971332 [
          .factor 227, .factor 373, .factor 1381
        ],
        .factor 373, .factor 1381
      ]
    ],
    .factor 73
  ]

private def node76 : Certificate :=
  .split 160727532 [
    .factor 373, .factor 1381, .factor 401
  ]

private def node78 : Certificate :=
  .split 256375287 [
    .factor 227, .factor 397,
    .split 325448433 [
      .factor 227, .factor 373,
      .split 345874858 [
      ],
      .factor 821, .factor 73
    ],
    .factor 373,
    .split 360806529 [
      .factor 227, .factor 397,
      .split 514477419 [
        .factor 227, .factor 373,
        .split 567454571 [
          .factor 233,
          .split 602854686 [
            .factor 233
          ]
        ],
        .factor 821, .factor 73
      ],
      .factor 373,
      .split 386084856 [
      ],
      .factor 821, .factor 73
    ],
    .split 369128779 [
      .split 400127314 [
        .split 435718986 [
        ]
      ],
      .factor 227, .factor 397, .factor 373,
      .split 399212065 [
      ],
      .split 694928146 [
        .factor 233,
        .split 813589825 [
          .factor 233,
          .split 975635224 [
            .factor 233
          ]
        ],
        .factor 227, .factor 397, .factor 373,
        .split 809814724 [
          .factor 233
        ]
      ]
    ],
    .split 342942890 [
      .factor 227, .factor 397,
      .split 503877905 [
        .factor 227, .factor 373
      ],
      .factor 373,
      .split 607587508 [
        .factor 233, .factor 227, .factor 397,
        .split 1399533529 [
          .factor 233,
          .split 1671940025 [
            .factor 233, .factor 1483
          ],
          .factor 227, .factor 1483, .factor 373
        ],
        .factor 373
      ]
    ],
    .factor 73
  ]

private def node79 : Certificate :=
  .split 219023420 [
    .factor 373, .factor 401, .factor 73
  ]

private def node80 : Certificate :=
  .split 234488203 [
    .factor 397,
    .split 290971872 [
      .factor 373, .factor 401, .factor 73
    ],
    .factor 373, .factor 401, .factor 73
  ]

private def node81 : Certificate :=
  .split 227855320 [
    .factor 397, .factor 373,
    .split 320649926 [
      .split 343785699 [
        .split 369734770 [
        ]
      ],
      .factor 397, .factor 373,
      .split 343109837 [
      ]
    ]
  ]

private def node82 : Certificate :=
  .split 217599178 [
    .factor 397,
    .split 272905209 [
      .factor 373
    ],
    .factor 373,
    .split 300704700 [
      .factor 397,
      .split 417677438 [
        .factor 373
      ],
      .factor 373
    ]
  ]

private def node77 : Certificate :=
  .split 185405945 [
    .factor 397, node78, node79, .factor 373, node80, .factor 401, node81, node82, .factor 73
  ]

private def node83 : Certificate :=
  .split 168901957 [
    .split 196357722 [
      .factor 373, .factor 1381, .factor 401, .factor 73
    ],
    .factor 373, .factor 1381, .factor 401
  ]

private def node84 : Certificate :=
  .split 159955572 [
    .factor 373, .factor 1381,
    .split 200736620 [
      .factor 373, .factor 1381
    ]
  ]

private def node87 : Certificate :=
  .split 398013567 [
    .split 433213653 [
    ]
  ]

private def node88 : Certificate :=
  .split 952798403 [
    .factor 233, .factor 227,
    .split 1200755635 [
      .factor 233, .factor 8941,
      .split 1590680962 [
        .factor 233, .factor 8941, .factor 53
      ],
      .factor 53, .factor 5519
    ],
    .split 8459500763 [
      .factor 233,
      .split 12625347955 [
        .factor 9241, .factor 761, .factor 3449, .factor 1129, .factor 103, .factor 257
      ],
      .split 557390692906 [
        .factor 233, .high, .factor 223, .factor 59, .high, .factor 3449, .high, .factor 2099,
        .factor 7247, .factor 18719, .factor 1129, .factor 41, .factor 53, .factor 37, .factor 17581,
        .factor 43, .factor 103, .factor 53, .factor 257, .factor 89, .factor 5689
      ],
      .factor 227, .high, .factor 3449, .factor 1381, .factor 7247, .high, .factor 1129, .factor 53,
      .factor 103, .factor 5519, .factor 53, .factor 257
    ],
    .factor 1381,
    .split 1182882337 [
      .factor 233, .factor 8941, .factor 53
    ],
    .high, .factor 53, .factor 5519
  ]

private def node89 : Certificate :=
  .split 556211093 [
    .factor 233,
    .split 594720422 [
      .factor 233
    ],
    .split 632452056 [
      .factor 233,
      .split 682719071 [
        .factor 233, .factor 19541
      ],
      .factor 19541,
      .split 726216317 [
        .factor 233,
        .split 793283131 [
          .factor 233, .factor 19541, .factor 53
        ],
        .factor 19541
      ],
      .factor 5519
    ],
    .factor 1381,
    .split 627458372 [
      .factor 233,
      .split 676903700 [
        .factor 233, .factor 19541
      ],
      .factor 19541
    ],
    .factor 5519
  ]

private def node90 : Certificate :=
  .split 396030056 [
  ]

private def node92 : Certificate :=
  .split 804898151 [
    .factor 233, .factor 19541,
    .split 963162991 [
      .factor 233, .factor 19541
    ]
  ]

private def node94 : Certificate :=
  .split 2430852127 [
    .factor 233,
    .split 2942911091 [
      .split 3159848487 [
      ]
    ],
    .factor 19541,
    .split 2596501854 [
    ],
    .factor 7247
  ]

private def node95 : Certificate :=
  .split 3214777285 [
    .factor 233,
    .split 3989931769 [
      .split 4399430909 [
        .factor 9241
      ]
    ],
    .split 5137496677 [
      .factor 233,
      .split 6795796978 [
        .factor 9241, .factor 607,
        .split 8076171253 [
          .factor 173, .factor 9241, .factor 607, .factor 1129
        ],
        .factor 1129
      ],
      .factor 19541,
      .split 5938153737 [
        .factor 173, .factor 1129
      ],
      .factor 7247, .factor 1129
    ],
    .factor 19541,
    .split 3511005147 [
    ],
    .factor 7247,
    .split 9353119908 [
      .factor 233,
      .split 14457856326 [
        .factor 9241, .factor 41, .factor 761, .factor 607,
        .split 21816045791 [
          .factor 173, .factor 9241, .factor 41, .factor 761, .factor 607
        ],
        .factor 37, .factor 65309
      ],
      .factor 41, .high, .factor 761, .factor 607, .factor 19541,
      .split 12395970082 [
        .factor 173, .factor 41, .factor 761, .factor 607
      ],
      .factor 7247
    ]
  ]

private def node96 : Certificate :=
  .split 3089783763 [
    .factor 233,
    .split 3819470906 [
      .factor 41,
      .split 4193089387 [
        .factor 41
      ]
    ],
    .factor 41,
    .split 4825532093 [
      .factor 233,
      .split 6315711378 [
        .factor 9241, .factor 41, .factor 607, .factor 3449,
        .split 7407047201 [
          .factor 173, .factor 9241, .factor 41, .factor 607, .factor 3449
        ]
      ],
      .factor 41, .factor 3449, .factor 19541,
      .split 5525282652 [
        .factor 173, .factor 41, .factor 3449
      ],
      .factor 7247
    ],
    .factor 19541,
    .split 3362447337 [
      .factor 41
    ],
    .factor 7247
  ]

private def node93 : Certificate :=
  .split 1894676500 [
    .factor 233, node94, node95, .factor 19541, .factor 1381, node96
  ]

private def node97 : Certificate :=
  .split 796827405 [
    .factor 233, .factor 19541
  ]

private def node91 : Certificate :=
  .split 685342592 [
    .factor 233, node92, .factor 19541, node93, .factor 1381, node97
  ]

private def node86 : Certificate :=
  .split 366406636 [
    node87, node88, node89, .factor 1381, node90, node91
  ]

private def node98 : Certificate :=
  .split 359274346 [
    .factor 227,
    .split 539939713 [
      .factor 233,
      .split 576155545 [
        .factor 233
      ],
      .factor 227, .factor 1381,
      .split 606828784 [
        .factor 233,
        .split 652956720 [
          .factor 233, .factor 47
        ],
        .factor 47
      ],
      .factor 5519
    ],
    .factor 1381,
    .split 387710969 [
    ],
    .split 660805623 [
      .factor 233, .factor 227, .factor 47,
      .split 1718287914 [
        .factor 233,
        .split 2147958076 [
          .factor 233,
          .split 2577587652 [
          ],
          .factor 47, .factor 7247
        ],
        .factor 227, .factor 47, .factor 1381,
        .split 2646711847 [
          .factor 233,
          .split 3226051833 [
            .factor 41
          ],
          .factor 41,
          .split 3825392378 [
            .factor 233,
            .split 4842724203 [
              .factor 9241, .factor 41
            ],
            .factor 41, .factor 47, .factor 7247
          ],
          .factor 47, .factor 7247
        ]
      ],
      .factor 1381,
      .split 763850339 [
        .factor 233, .factor 47
      ]
    ]
  ]

private def node99 : Certificate :=
  .split 283147606 [
    .factor 1381
  ]

private def node101 : Certificate :=
  .split 1154438506 [
    .factor 233,
    .split 1539667390 [
      .factor 233, .factor 1483, .factor 19541, .factor 8941,
      .split 2245457293 [
        .factor 233,
        .split 2702769229 [
          .factor 41,
          .split 2884652828 [
            .factor 41
          ]
        ],
        .factor 1483, .factor 19541, .factor 8941, .factor 53
      ],
      .factor 53, .factor 5519
    ],
    .factor 397, .factor 1483, .high, .factor 19541, .high, .factor 8941,
    .split 1510403741 [
      .factor 233, .factor 1483, .factor 19541, .factor 8941, .factor 53
    ],
    .high, .factor 53, .factor 5519
  ]

private def node102 : Certificate :=
  .split 1086481739 [
    .factor 233, .factor 227, .factor 397, .factor 1483, .factor 47, .high, .factor 8941,
    .split 1396151416 [
      .factor 233, .factor 1483, .factor 47, .factor 8941, .factor 53
    ],
    .high, .factor 53, .factor 5519
  ]

private def node103 : Certificate :=
  .split 599254300 [
    .factor 233,
    .split 644195237 [
      .factor 233, .factor 47, .factor 19541
    ],
    .factor 47, .factor 19541,
    .split 682783407 [
      .factor 233,
      .split 741742320 [
        .factor 233, .factor 47, .factor 19541
      ],
      .factor 47, .factor 19541
    ],
    .factor 5519
  ]

private def node104 : Certificate :=
  .split 417375693 [
  ]

private def node105 : Certificate :=
  .split 751887429 [
    .factor 233, .factor 397, .factor 47, .factor 19541,
    .split 2508424201 [
      .factor 233,
      .split 3044219732 [
        .split 3276940751 [
        ]
      ],
      .split 3543078333 [
        .factor 233,
        .split 4444240547 [
          .factor 9241,
          .split 4958310606 [
            .factor 173, .factor 9241, .factor 1129
          ]
        ],
        .factor 1483, .factor 47, .factor 19541,
        .split 3906316733 [
        ]
      ],
      .factor 1483, .factor 47, .factor 19541,
      .split 2685199283 [
      ],
      .split 5141142045 [
        .factor 233,
        .split 6801467469 [
          .factor 9241, .factor 41, .factor 607,
          .split 8084181008 [
            .factor 173, .factor 9241, .factor 41, .factor 607
          ]
        ],
        .factor 41,
        .split 12805228621 [
          .factor 233,
          .split 22964212541 [
            .factor 9241, .factor 59, .factor 41, .factor 607,
            .split 49462610294 [
              .factor 173, .factor 9241, .factor 59, .factor 41, .factor 607
            ],
            .factor 37
          ],
          .factor 41, .factor 607, .factor 1483, .factor 47, .factor 19541,
          .split 19287041720 [
            .factor 173, .factor 59, .factor 41, .factor 607
          ],
          .factor 37
        ],
        .factor 1483, .factor 47, .factor 19541,
        .split 5943024412 [
          .factor 173, .factor 41
        ]
      ]
    ],
    .split 888226480 [
      .factor 233, .factor 47, .factor 19541
    ]
  ]

private def node100 : Certificate :=
  .split 384604988 [
    .factor 397, node101, node102, node103, node104, node105
  ]

private def node106 : Certificate :=
  .split 313187785 [
    .split 442156450 [
      .factor 1381,
      .split 486027778 [
      ]
    ],
    .factor 1381,
    .split 334579619 [
    ]
  ]

private def node85 : Certificate :=
  .split 224061696 [
    node86, node98, node99, node100, .factor 1381, node106
  ]

private def node107 : Certificate :=
  .split 154832516 [
    .split 180921400 [
      .factor 373, .factor 1381
    ],
    .factor 373, .factor 1381,
    .split 192733640 [
      .split 234897377 [
        .factor 373, .factor 1381
      ],
      .factor 373, .factor 1381
    ]
  ]

private def node67 : Certificate :=
  .split 141852867 [
    .high, .factor 47, .factor 421, .factor 47, node68, node75, .high, .factor 71, node76, .factor 373,
    .factor 233, node77, .factor 1381, .factor 331, node83, .high, .factor 401, node84, node85, node107,
    .factor 61, .factor 211
  ]

private def node108 : Certificate :=
  .split 6649784 [
    .split 7905617 [
      .split 8830272 [
        .factor 47, .factor 211
      ],
      .factor 211
    ],
    .split 7292069 [
      .factor 211
    ],
    .factor 233, .factor 331,
    .split 9744442 [
      .factor 47, .factor 43,
      .split 12700980 [
        .factor 47, .factor 43,
        .split 15269851 [
          .factor 47, .factor 43
        ]
      ],
      .split 11188555 [
        .factor 47, .factor 43
      ],
      .factor 233, .factor 331
    ],
    .factor 61
  ]

private def node109 : Certificate :=
  .split 7387728 [
    .split 8101192 [
      .factor 1447
    ],
    .factor 233, .factor 331, .factor 1447
  ]

private def node110 : Certificate :=
  .split 6018576 [
    .split 6660028 [
      .split 7304390 [
      ]
    ],
    .split 6539934 [
    ],
    .factor 233
  ]

private def node20 : Certificate :=
  .split 5607205 [
    node21, node66, .factor 233, .factor 331, .factor 131, node67, node108, node109, .factor 61,
    .factor 571, node110
  ]

private def node111 : Certificate :=
  .split 2153114 [
    .split 2399462 [
      .factor 233, .factor 331,
      .split 2407955 [
        .split 2554919 [
        ],
        .factor 233, .factor 331,
        .split 2720850 [
          .split 2909990 [
          ],
          .factor 233, .factor 331
        ],
        .factor 61
      ],
      .split 2675385 [
        .factor 233, .factor 331
      ],
      .factor 61,
      .split 2319854 [
        .factor 233
      ]
    ],
    .factor 233, .factor 331,
    .split 2135512 [
      .factor 233, .factor 331,
      .split 2378043 [
        .split 2521270 [
        ],
        .factor 233, .factor 331
      ],
      .factor 61
    ],
    .split 2372696 [
      .factor 233, .factor 331
    ],
    .factor 61,
    .split 2065932 [
    ]
  ]

private def node112 : Certificate :=
  .split 2062845 [
    .split 3077478 [
      .split 3677015 [
        .factor 47, .factor 233, .factor 331,
        .split 4460272 [
          .factor 47, .factor 233, .factor 331
        ],
        .factor 61
      ],
      .factor 421, .factor 47, .factor 233, .factor 331,
      .split 3607720 [
        .factor 47, .factor 233, .factor 331
      ],
      .factor 61
    ],
    .factor 421, .factor 331,
    .split 2319971 [
      .factor 233, .factor 331
    ],
    .factor 61
  ]

private def node113 : Certificate :=
  .split 1547955 [
    .factor 331,
    .split 1688373 [
      .factor 331
    ]
  ]

private def node114 : Certificate :=
  .split 1741392 [
    .factor 331
  ]

private def node117 : Certificate :=
  .split 3513869276 [
    .factor 233,
    .split 4294705295 [
    ],
    .factor 397, .factor 1483, .factor 43, .factor 373,
    .split 9697227013 [
      .factor 233,
      .split 14382907214 [
        .factor 9241, .factor 41, .factor 59,
        .split 14613015014 [
          .split 15619600178 [
          ]
        ],
        .factor 409, .factor 53
      ],
      .factor 41, .factor 1483, .factor 59, .factor 43, .factor 53,
      .split 9425959408 [
      ],
      .factor 13339, .factor 1109,
      .split 15919685472 [
        .split 33371420314 [
          .factor 9241, .factor 4271, .factor 41, .factor 59, .factor 59
        ],
        .factor 4271, .factor 41, .factor 59
      ],
      .factor 53
    ],
    .factor 14437, .high, .factor 53, .factor 13339, .factor 5519, .factor 53, .factor 211, .factor 1109,
    .factor 101, .factor 37, .factor 241,
    .split 3745842281 [
      .split 4729696290 [
        .factor 9241, .factor 4271, .factor 59
      ],
      .factor 4271, .factor 14437
    ]
  ]

private def node118 : Certificate :=
  .split 568469266 [
    .factor 233
  ]

private def node119 : Certificate :=
  .split 1232117621 [
    .factor 233, .factor 43, .factor 373, .factor 1381,
    .split 1586932504 [
      .factor 233, .factor 43, .factor 1109
    ],
    .factor 14437, .factor 211, .factor 101, .factor 461
  ]

private def node116 : Certificate :=
  .split 515311356 [
    .factor 47, .high, .high, .factor 373, .factor 233, node117, .factor 1381, .factor 331, node118,
    node119, .factor 5519, .factor 211, .factor 101, .factor 461, .factor 1447, .factor 181, .factor 241
  ]

private def node115 : Certificate :=
  .split 8237747 [
    .high, node116, .factor 233, .factor 331, .factor 131, .factor 1447
  ]

private def node19 : Certificate :=
  .split 1607689 [
    node20, node111, .factor 41, .factor 331, .factor 131, node112, node113, node114, node115,
    .factor 571, .factor 157
  ]

private def node120 : Certificate :=
  .split 680472 [
    .split 833110 [
      .factor 421
    ],
    .factor 421
  ]

private def node121 : Certificate :=
  .split 903997 [
    .split 1787508 [
      .split 2450213 [
        .split 2774353 [
          .factor 233, .factor 331
        ],
        .factor 233, .factor 331,
        .split 2786387 [
          .split 3213323 [
            .factor 233, .factor 331
          ],
          .factor 233, .factor 331
        ]
      ],
      .factor 331,
      .split 1981269 [
        .factor 331
      ],
      .factor 131
    ],
    .split 1139827 [
      .split 1213084 [
        .factor 331
      ],
      .split 1215635 [
        .split 1299318 [
          .factor 331
        ],
        .factor 331
      ]
    ],
    .factor 131
  ]

private def node16 : Certificate :=
  .split 667831 [
    node17, node18, .factor 181, .factor 41, node19, .factor 113, .factor 131, node120, node121,
    .factor 571, .factor 37, .factor 157
  ]

private def node122 : Certificate :=
  .split 249177 [
    .split 309555 [
      .split 328980 [
        .split 313839 [
        ]
      ],
      .factor 131,
      .split 294266 [
      ]
    ],
    .factor 41, .factor 131,
    .split 254031 [
      .split 325171 [
        .split 349239 [
        ],
        .factor 131
      ],
      .factor 131
    ],
    .factor 157
  ]

private def node123 : Certificate :=
  .split 203200 [
    .split 253124 [
      .factor 131
    ],
    .factor 131
  ]

private def node14 : Certificate :=
  .split 204561 [
    node15, .factor 41, node16, node122, .factor 41, .factor 113, .factor 131, node123, .factor 37,
    .factor 157
  ]

private def node124 : Certificate :=
  .split 109010 [
    .split 122118 [
    ],
    .factor 113
  ]

private def node11 : Certificate :=
  .split 92307 [
    node12, node13, .factor 41, .factor 113, node14, .factor 43, .factor 37, node124
  ]

private def node125 : Certificate :=
  .split 76173 [
    .factor 41,
    .split 82349 [
      .factor 41
    ],
    .factor 41, .factor 113, .factor 37
  ]

private def node126 : Certificate :=
  .split 52079 [
    .factor 113
  ]

private def node10 : Certificate :=
  .split 50466 [
    node11, .factor 41, .factor 113, node125, .factor 37, node126
  ]

private def node127 : Certificate :=
  .split 47611 [
    .factor 41, .factor 37
  ]

private def node128 : Certificate :=
  .split 35459 [
  ]

private def node8 : Certificate :=
  .split 36115 [
    node9, .factor 41, node10, node127, .factor 37, node128
  ]

private def node129 : Certificate :=
  .split 31845 [
    .factor 37
  ]

private def node130 : Certificate :=
  .split 24947 [
  ]

private def node5 : Certificate :=
  .split 26256 [
    node6, node7, node8, node129, node130
  ]

private def node131 : Certificate :=
  .split 18723 [
    .split 21848 [
    ]
  ]

private def node1 : Certificate :=
  .split 18578 [
    node2, node3, node4, .high, node5, .factor 59, .factor 43, node131
  ]

private def node132 : Certificate :=
  .split 6863 [
  ]

private def node133 : Certificate :=
  .split 13526 [
    .split 16965 [
      .split 17999 [
      ],
      .split 18866 [
        .split 20154 [
        ],
        .factor 53
      ],
      .factor 53,
      .split 16191 [
      ]
    ],
    .split 15138 [
      .split 19251 [
        .split 20594 [
        ],
        .factor 83,
        .split 21736 [
          .split 23464 [
          ],
          .factor 83, .factor 53
        ],
        .factor 53,
        .split 18557 [
          .split 19969 [
          ],
          .factor 83
        ]
      ],
      .split 16841 [
        .factor 83, .factor 53
      ],
      .factor 53,
      .split 14225 [
      ]
    ],
    .split 14869 [
      .factor 53
    ],
    .factor 53,
    .split 13549 [
      .split 17557 [
        .split 18816 [
        ],
        .split 19890 [
          .split 21522 [
          ]
        ]
      ],
      .split 15431 [
        .split 20374 [
          .split 22089 [
          ],
          .factor 83,
          .split 23585 [
            .split 25916 [
            ],
            .factor 83
          ]
        ],
        .split 17492 [
          .factor 83
        ]
      ],
      .split 15113 [
      ]
    ]
  ]

private def node134 : Certificate :=
  .split 8256 [
    .split 9910 [
      .split 10530 [
      ]
    ],
    .split 8829 [
      .split 10648 [
        .split 11366 [
        ]
      ]
    ],
    .split 7828 [
    ]
  ]

private def node135 : Certificate :=
  .split 6937 [
  ]

private def certificate761 : Certificate :=
  .split 7308 [
    .high, node1, node132, node133, node134, node135
  ]

private def node137 : Certificate :=
  .split 12901 [
    .split 13971 [
    ],
    .split 12482 [
      .split 13618 [
      ]
    ]
  ]

private def node138 : Certificate :=
  .split 11844 [
    .split 14645 [
      .factor 41,
      .split 16040 [
        .factor 41, .factor 59
      ],
      .split 14342 [
        .factor 41,
        .split 15862 [
          .factor 41
        ]
      ]
    ],
    .split 13479 [
      .split 16900 [
        .split 17926 [
        ],
        .factor 41,
        .split 18785 [
          .split 20062 [
          ],
          .factor 41, .factor 59
        ],
        .factor 59,
        .split 16813 [
          .split 17964 [
          ],
          .factor 41,
          .split 18941 [
            .split 20415 [
            ],
            .factor 41
          ]
        ]
      ],
      .factor 41,
      .split 14813 [
        .factor 41
      ],
      .split 13041 [
        .factor 41,
        .split 14483 [
          .factor 41
        ]
      ]
    ],
    .split 12861 [
      .factor 41
    ],
    .split 11313 [
      .split 12383 [
        .factor 41
      ]
    ]
  ]

private def node139 : Certificate :=
  .split 11824 [
    .split 14618 [
      .split 16008 [
        .factor 59
      ],
      .split 14313 [
        .split 15826 [
        ]
      ]
    ],
    .split 12837 [
    ],
    .split 11292 [
      .split 12358 [
      ]
    ]
  ]

private def node140 : Certificate :=
  .split 11345 [
  ]

private def node142 : Certificate :=
  .split 46424 [
    .split 55094 [
      .factor 181, .factor 37,
      .split 57452 [
        .factor 181
      ]
    ],
    .split 64115 [
      .split 81922 [
        .factor 181, .factor 41, .factor 37
      ],
      .factor 37
    ],
    .factor 37,
    .split 47126 [
    ]
  ]

private def node143 : Certificate :=
  .split 41703 [
    .split 68798 [
      .split 89727 [
        .factor 181, .factor 43, .factor 37,
        .split 104999 [
          .factor 181, .factor 97
        ]
      ],
      .factor 83,
      .split 116402 [
        .factor 41,
        .split 192306 [
          .split 232633 [
            .factor 131
          ],
          .factor 181, .factor 41, .factor 97, .factor 37, .factor 157
        ],
        .factor 83, .factor 97, .factor 37, .factor 157
      ],
      .factor 43, .factor 37,
      .split 74972 [
      ]
    ],
    .factor 83,
    .split 57828 [
      .factor 83, .factor 37
    ],
    .factor 37,
    .split 41735 [
    ]
  ]

private def node145 : Certificate :=
  .split 81326 [
    .split 112288 [
      .factor 181, .factor 43, .factor 37, .factor 157,
      .split 142763 [
        .split 172339 [
        ],
        .factor 181
      ]
    ],
    .factor 41,
    .split 157443 [
      .split 187443 [
      ],
      .factor 41,
      .split 337782 [
        .split 438021 [
          .factor 131, .factor 431
        ],
        .factor 181, .factor 41, .factor 131, .factor 431, .factor 37, .factor 157
      ],
      .factor 41, .factor 37, .factor 157
    ],
    .factor 43, .factor 37,
    .split 92428 [
    ]
  ]

private def node146 : Certificate :=
  .split 73642 [
    .split 189050 [
      .split 228351 [
        .factor 131,
        .split 247231 [
          .factor 131
        ],
        .split 216601 [
        ]
      ],
      .split 526732 [
        .split 753471 [
          .split 892983 [
            .split 850488 [
            ],
            .factor 397
          ],
          .factor 131,
          .split 1007294 [
            .split 1225772 [
              .split 1294558 [
                .split 1363530 [
                ]
              ],
              .split 1287435 [
              ],
              .factor 397
            ],
            .factor 131, .factor 397
          ],
          .split 815905 [
            .split 992354 [
              .factor 397
            ]
          ],
          .split 765006 [
            .split 924987 [
            ]
          ]
        ],
        .split 619853 [
        ],
        .factor 181, .factor 131,
        .split 654917 [
          .split 781949 [
          ],
          .factor 131
        ],
        .factor 43,
        .split 538892 [
          .split 647871 [
          ]
        ],
        .factor 37, .factor 157, .high,
        .split 513505 [
        ]
      ],
      .factor 83, .factor 41, .high,
      .split 203333 [
        .factor 131
      ],
      .factor 43, .factor 37, .factor 157,
      .split 340563 [
        .split 457410 [
          .split 506514 [
          ],
          .factor 131
        ],
        .split 370662 [
        ],
        .factor 131
      ]
    ],
    .factor 83, .factor 41,
    .split 145108 [
      .split 175380 [
      ],
      .factor 41, .factor 83, .factor 41, .factor 37, .factor 157
    ],
    .factor 43, .factor 37,
    .split 82819 [
    ]
  ]

private def node149 : Certificate :=
  .split 403492 [
    .split 437136 [
      .factor 431,
      .split 421173 [
      ]
    ],
    .split 450075 [
      .factor 457,
      .split 492344 [
        .factor 457, .factor 431,
        .split 478628 [
          .factor 457
        ]
      ],
      .factor 131,
      .split 450511 [
        .factor 457,
        .split 498068 [
          .factor 457, .factor 431
        ],
        .factor 431
      ],
      .factor 431,
      .split 434547 [
        .factor 457
      ]
    ],
    .factor 131,
    .split 466431 [
      .split 511983 [
        .factor 67, .factor 431
      ],
      .split 529822 [
        .split 613818 [
        ],
        .factor 457,
        .split 589388 [
          .split 686937 [
          ],
          .split 624493 [
            .split 730443 [
            ]
          ],
          .factor 457, .factor 67, .factor 431
        ],
        .factor 67, .factor 131, .factor 431
      ],
      .factor 131, .factor 431
    ],
    .split 399246 [
      .split 436152 [
        .factor 431
      ],
      .factor 431
    ],
    .factor 431,
    .split 386658 [
    ]
  ]

private def node150 : Certificate :=
  .split 337197 [
    .factor 431,
    .split 317670 [
    ]
  ]

private def node151 : Certificate :=
  .split 345715 [
    .split 373049 [
      .factor 431,
      .split 353697 [
      ]
    ],
    .factor 131,
    .split 336250 [
      .split 365558 [
        .factor 431
      ],
      .factor 431
    ],
    .factor 431,
    .split 326188 [
    ]
  ]

private def node152 : Certificate :=
  .split 356381 [
    .split 385498 [
      .factor 431
    ],
    .split 396672 [
      .factor 457,
      .split 433082 [
        .factor 457, .factor 431
      ],
      .factor 131, .factor 431
    ],
    .factor 131, .factor 431
  ]

private def node153 : Certificate :=
  .split 303525 [
    .split 327205 [
      .factor 431
    ],
    .factor 431
  ]

private def node156 : Certificate :=
  .split 16446066 [
    .factor 47, .factor 1811,
    .split 17745838 [
      .factor 1531, .factor 47
    ],
    .factor 47
  ]

private def node159 : Certificate :=
  .split 162317785 [
    .split 206090223 [
      .split 268580370 [
        .factor 227, .factor 2749
      ],
      .factor 227, .factor 1823,
      .split 194905942 [
      ],
      .factor 241, .factor 2749
    ],
    .split 198736397 [
      .factor 227, .factor 2749
    ],
    .factor 227, .factor 4219, .factor 1823, .factor 241
  ]

private def node160 : Certificate :=
  .split 153658426 [
    .factor 229,
    .split 185908930 [
      .factor 229, .factor 227
    ],
    .factor 227, .factor 1823, .factor 241
  ]

private def node164 : Certificate :=
  .split 2980472364 [
  ]

private def node165 : Certificate :=
  .split 2795044202 [
    .split 3347667809 [
      .factor 151, .factor 431
    ]
  ]

private def node166 : Certificate :=
  .split 2882454888 [
    .split 3460796903 [
      .factor 151, .factor 431
    ],
    .split 3267594306 [
      .split 3965910224 [
        .factor 151, .factor 431
      ],
      .factor 151, .factor 431
    ],
    .split 2966522058 [
      .split 3652701138 [
        .factor 4271
      ],
      .factor 4271,
      .split 3435331159 [
        .split 4294074703 [
          .factor 4271
        ],
        .factor 4271
      ]
    ]
  ]

private def node167 : Certificate :=
  .split 8305227861 [
    .factor 233,
    .split 12321710599 [
      .factor 9241, .factor 107,
      .split 13388807800 [
        .split 12908646679 [
        ]
      ],
      .split 11800202643 [
      ]
    ],
    .split 13440181569 [
      .split 24834477483 [
        .factor 9241, .factor 409,
        .split 26323985817 [
        ],
        .factor 107,
        .split 29587297847 [
          .factor 409,
          .split 31726034743 [
          ],
          .split 31781220250 [
            .factor 677, .factor 409,
            .split 34599818470 [
            ]
          ]
        ],
        .split 25811796684 [
          .factor 677, .factor 409,
          .split 27640543572 [
          ]
        ]
      ],
      .factor 409, .factor 107,
      .split 14897156606 [
        .factor 409,
        .split 14446345071 [
          .factor 409
        ]
      ],
      .split 12896891493 [
        .factor 409
      ]
    ],
    .split 16077695696 [
      .split 33993936328 [
        .factor 9241,
        .split 36847914392 [
        ],
        .factor 107,
        .split 43575458015 [
          .split 48378674835 [
            .split 46265110628 [
            ]
          ],
          .split 51922875524 [
            .factor 677,
            .split 59894238151 [
            ]
          ],
          .split 41360261370 [
          ]
        ],
        .split 37684389528 [
          .factor 677,
          .split 41713682030 [
          ]
        ]
      ],
      .split 61745027545 [
        .high, .factor 409,
        .split 73354660366 [
          .split 72959765424 [
          ]
        ],
        .factor 107,
        .split 112122916953 [
          .factor 409,
          .split 157342889495 [
            .factor 223, .factor 449,
            .split 185536289546 [
              .factor 223
            ]
          ],
          .factor 449,
          .split 370631939535 [
            .factor 223, .factor 677, .factor 409, .high
          ],
          .split 120203937534 [
          ]
        ],
        .split 90789432471 [
          .factor 677, .factor 409,
          .split 123684554578 [
          ]
        ],
        .split 60112055079 [
        ]
      ],
      .factor 107,
      .split 18207933319 [
        .split 18092281817 [
        ]
      ],
      .split 15726091461 [
      ]
    ],
    .factor 107
  ]

private def node168 : Certificate :=
  .split 2529703760 [
    .split 3072097012 [
      .factor 4271
    ],
    .factor 4271,
    .split 2862861447 [
      .split 3513461567 [
        .factor 4271
      ],
      .factor 4271
    ]
  ]

private def node163 : Certificate :=
  .split 2508358753 [
    .factor 233, node164, node165, node166, .high, .factor 53, .factor 227, node167, .factor 241, node168,
    .factor 2749
  ]

private def node169 : Certificate :=
  .split 1729462740 [
    .factor 233,
    .split 1899430121 [
    ],
    .factor 97, .factor 227, .factor 2749
  ]

private def node170 : Certificate :=
  .split 627951110 [
    .factor 233
  ]

private def node162 : Certificate :=
  .split 585762075 [
    .factor 233, node163, node169, .factor 227, .factor 4219, node170, .factor 241, .factor 2749
  ]

private def node171 : Certificate :=
  .split 486768502 [
    .factor 229,
    .split 1080612482 [
      .factor 233, .factor 229, .factor 227, .factor 2749
    ],
    .factor 227,
    .split 504269681 [
    ],
    .factor 241, .factor 2749
  ]

private def node172 : Certificate :=
  .split 447645241 [
    .factor 229, .factor 227, .factor 2749
  ]

private def node173 : Certificate :=
  .split 289423839 [
  ]

private def node161 : Certificate :=
  .split 297364578 [
    .factor 941, node162, .factor 229, node171, node172, .factor 37, .factor 227, .factor 4219, node173,
    .factor 47, .factor 241, .factor 2749
  ]

private def node174 : Certificate :=
  .split 149532971 [
    .factor 229, .factor 227
  ]

private def node158 : Certificate :=
  .split 127935287 [
    .factor 47, node159, .factor 1811, node160, node161, node174, .factor 37, .factor 4219, .factor 1823,
    .factor 47, .factor 241
  ]

private def node175 : Certificate :=
  .split 50623897 [
    .split 53692562 [
    ],
    .factor 1823
  ]

private def node176 : Certificate :=
  .split 60210308 [
    .factor 941, .factor 71,
    .split 65359727 [
      .split 70566758 [
        .split 74944935 [
        ]
      ]
    ],
    .split 64601617 [
    ],
    .factor 37, .factor 4219, .factor 47
  ]

private def node157 : Certificate :=
  .split 47478811 [
    .factor 47, .high, node158, .factor 71, .factor 1811, node175, node176, .high, .factor 37,
    .factor 4219, .factor 47
  ]

private def node177 : Certificate :=
  .split 14368476 [
  ]

private def node178 : Certificate :=
  .split 21423686 [
    .factor 47,
    .split 29911695 [
      .factor 47, .factor 1811, .factor 1531,
      .split 34508740 [
        .factor 941,
        .split 36599913 [
        ],
        .factor 1531, .factor 47
      ],
      .factor 47
    ],
    .factor 71, .factor 1811, .factor 1531,
    .split 23683362 [
      .factor 71, .factor 1531, .factor 47
    ],
    .factor 47
  ]

private def node155 : Certificate :=
  .split 13504321 [
    .high, .factor 47, node156, .factor 1811, .high, node157, .high, node177, .factor 67, node178,
    .factor 131, .factor 47
  ]

private def node179 : Certificate :=
  .split 2551399 [
    .split 2950199 [
      .split 3209374 [
      ]
    ],
    .split 2950255 [
      .split 3200412 [
      ],
      .split 3496845 [
        .split 3853891 [
        ],
        .split 3866989 [
          .split 4308394 [
          ]
        ]
      ],
      .split 3209440 [
        .split 3507703 [
        ]
      ]
    ],
    .split 2742966 [
    ],
    .factor 47
  ]

private def node180 : Certificate :=
  .split 3108519 [
    .split 5555891 [
      .split 7873564 [
        .split 10036710 [
          .factor 47, .factor 137
        ]
      ],
      .split 6552387 [
      ],
      .factor 47
    ],
    .split 4938936 [
      .split 13511291 [
        .factor 47,
        .split 47550687 [
          .factor 47, .factor 41, .factor 1447, .factor 1811,
          .split 50705619 [
            .split 53784500 [
            ],
            .factor 1823
          ],
          .split 60325946 [
            .factor 941, .factor 1447,
            .split 65496013 [
              .split 70725650 [
              ]
            ],
            .split 64734756 [
            ],
            .factor 37, .factor 4219, .factor 47
          ],
          .high, .factor 37, .factor 4219, .factor 47
        ],
        .factor 41, .factor 1811,
        .split 14376368 [
        ],
        .split 21441235 [
          .factor 47,
          .split 23079906 [
          ],
          .factor 41, .factor 1447, .factor 1811,
          .split 23704810 [
            .split 25724029 [
              .factor 941
            ],
            .factor 1447, .factor 47
          ],
          .factor 47
        ],
        .factor 47
      ],
      .factor 41,
      .split 5824853 [
        .factor 41
      ],
      .factor 47
    ],
    .factor 67,
    .split 3437583 [
    ],
    .factor 47
  ]

private def node181 : Certificate :=
  .split 1997877 [
  ]

private def node184 : Certificate :=
  .split 18541978 [
    .factor 47, .factor 113, .factor 313, .factor 1811, .factor 1531,
    .split 37652586 [
      .factor 47, .factor 313,
      .split 41098476 [
      ],
      .factor 1811, .factor 1531, .factor 47
    ],
    .factor 47
  ]

private def node186 : Certificate :=
  .split 36454953 [
    .factor 47,
    .split 41459815 [
      .split 45676821 [
        .split 48580403 [
        ],
        .factor 37, .factor 4219
      ],
      .factor 37, .factor 4219
    ],
    .factor 313,
    .split 39675744 [
      .factor 37
    ],
    .factor 1811, .factor 37, .factor 47
  ]

private def node187 : Certificate :=
  .split 1060098049 [
    .factor 47, .factor 233, .high, .factor 113, .factor 313, .high, .factor 1811, .high, .factor 97,
    .high, .factor 53, .high, .factor 37, .factor 227, .factor 241, .factor 4219,
    .split 1364017830 [
      .factor 233, .factor 97
    ],
    .factor 47, .factor 241, .factor 2749
  ]

private def node188 : Certificate :=
  .split 19757403 [
  ]

private def node190 : Certificate :=
  .split 17234814753 [
    .factor 47, .factor 233,
    .split 34558049798 [
      .factor 9241, .factor 21407, .factor 59, .factor 7741, .factor 37, .factor 181,
      .split 42859636887 [
        .split 52848666570 [
          .split 53053552662 [
            .factor 139
          ]
        ],
        .factor 7741, .factor 37,
        .split 60623699836 [
          .factor 151,
          .split 86700761532 [
            .factor 151
          ],
          .factor 37
        ],
        .split 41998888107 [
        ]
      ],
      .factor 401, .factor 15053,
      .split 42585005665 [
        .factor 151, .factor 37, .factor 1543
      ],
      .split 33350424316 [
      ],
      .factor 617, .factor 53
    ],
    .factor 21407, .high, .high, .factor 59, .factor 313, .high, .factor 1777, .factor 7741, .factor 1811,
    .high, .factor 97, .factor 37, .high, .factor 53,
    .split 18066095663 [
      .split 19844802575 [
      ],
      .factor 7741, .factor 37,
      .split 19189004862 [
        .factor 151,
        .split 21531701504 [
          .factor 151
        ],
        .factor 37
      ]
    ],
    .factor 401, .factor 15053,
    .split 18011014928 [
      .factor 151, .factor 37
    ],
    .factor 47, .factor 617, .factor 241,
    .split 82797784584 [
      .high, .factor 4271, .factor 21407, .factor 59, .factor 20897, .factor 1777, .factor 7741,
      .factor 37
    ],
    .factor 53
  ]

private def node191 : Certificate :=
  .split 43027668 [
    .split 47587185 [
      .split 50747122 [
        .factor 1499,
        .split 53831200 [
          .factor 1499
        ]
      ]
    ],
    .split 45594750 [
    ]
  ]

private def node192 : Certificate :=
  .split 41109234 [
  ]

private def node189 : Certificate :=
  .split 37661615 [
    .factor 47, node190, node191, .factor 313, node192, .factor 1811, .factor 47
  ]

private def node185 : Certificate :=
  .split 18544167 [
    .factor 47, node186, node187, node188, .factor 113, .factor 313, .factor 1811, node189, .factor 47
  ]

private def node193 : Certificate :=
  .split 12572200 [
    .factor 47, .factor 313, .factor 1811
  ]

private def node183 : Certificate :=
  .split 9353345 [
    .factor 47, node184, .factor 113, .factor 313, node185, node193, .factor 47
  ]

private def node194 : Certificate :=
  .split 962258842 [
    .high, .factor 47, .factor 233, .high, .factor 137, .factor 761, .factor 41, .factor 5197,
    .factor 457, .factor 113, .factor 313, .high, .factor 1811, .high, .factor 97, .high, .factor 53,
    .factor 67, .high, .factor 37, .factor 227, .factor 1949, .factor 241, .factor 4219,
    .split 1230441129 [
      .factor 233, .factor 5197, .factor 97, .factor 1487
    ],
    .factor 1487, .factor 47, .factor 241, .factor 47, .factor 2749
  ]

private def node195 : Certificate :=
  .split 5559413 [
    .split 6663592 [
      .factor 313
    ],
    .factor 113,
    .split 6707787 [
      .split 8384019 [
        .factor 313
      ],
      .factor 313
    ]
  ]

private def node196 : Certificate :=
  .split 4791746 [
  ]

private def node182 : Certificate :=
  .split 4175595 [
    node183, .factor 457, .factor 113, node194, node195, .factor 67, node196, .factor 131, .factor 47
  ]

private def node154 : Certificate :=
  .split 1785259 [
    node155, node179, node180, node181, node182, .factor 67, .factor 131, .factor 47
  ]

private def node148 : Certificate :=
  .split 314706 [
    node149, .high, node150, node151, .factor 41, .factor 131, .high, node152, .factor 43, node153,
    .factor 431, .factor 37, .factor 157, node154
  ]

private def node197 : Certificate :=
  .split 301142 [
    .high,
    .split 395586 [
      .split 445856 [
        .factor 457, .factor 131,
        .split 445814 [
          .factor 457
        ],
        .split 428297 [
          .factor 457
        ]
      ],
      .factor 131,
      .split 463755 [
        .split 534390 [
          .split 629406 [
          ],
          .factor 457, .factor 131
        ],
        .factor 131
      ],
      .split 390056 [
      ],
      .split 376581 [
      ]
    ],
    .factor 83,
    .split 333328 [
      .factor 131,
      .split 321702 [
      ],
      .split 311206 [
      ]
    ],
    .factor 41, .factor 131, .high,
    .split 344511 [
      .split 387293 [
        .factor 131
      ],
      .factor 131
    ],
    .factor 43,
    .split 287777 [
    ],
    .factor 37, .factor 157,
    .split 2858947 [
      .high,
      .split 5351946 [
        .split 7858959 [
          .factor 1367, .factor 337
        ],
        .factor 1367
      ],
      .high, .factor 131
    ]
  ]

private def node198 : Certificate :=
  .split 221464 [
    .split 278561 [
      .split 302584 [
        .factor 131, .factor 431
      ],
      .factor 131
    ],
    .factor 41,
    .split 238392 [
      .factor 131
    ],
    .factor 41, .factor 131, .factor 37, .factor 157
  ]

private def node199 : Certificate :=
  .split 106846 [
  ]

private def node147 : Certificate :=
  .split 89257 [
    node148, .factor 41, node197, node198, .factor 43, .factor 37, node199
  ]

private def node200 : Certificate :=
  .split 67688 [
    .factor 41, .factor 37
  ]

private def node201 : Certificate :=
  .split 47433 [
  ]

private def node144 : Certificate :=
  .split 46597 [
    node145, .factor 41, node146, node147, node200, .factor 37, node201
  ]

private def node203 : Certificate :=
  .split 80491 [
    .split 110703 [
      .factor 181, .factor 97, .factor 43, .factor 37, .factor 157,
      .split 139898 [
        .split 168633 [
        ],
        .factor 181, .factor 97
      ]
    ],
    .split 154344 [
      .split 183496 [
      ],
      .factor 41,
      .split 323833 [
        .split 417056 [
          .split 467018 [
            .factor 457, .factor 131, .factor 431
          ],
          .factor 131, .factor 431
        ],
        .factor 181, .factor 41,
        .split 356761 [
          .factor 131, .factor 431
        ],
        .factor 97, .factor 131, .factor 431, .factor 37, .factor 157
      ],
      .factor 97, .factor 37, .factor 157
    ],
    .factor 43, .factor 37,
    .split 91219 [
    ]
  ]

private def node206 : Certificate :=
  .split 222520 [
    .split 235990 [
      .factor 131,
      .split 224251 [
      ]
    ],
    .factor 131,
    .split 240410 [
      .split 256209 [
        .factor 131
      ],
      .factor 131
    ]
  ]

private def node208 : Certificate :=
  .split 693502 [
    .split 816876 [
      .split 793996 [
      ]
    ],
    .split 843569 [
      .split 1009106 [
        .split 997077 [
        ],
        .split 967077 [
        ]
      ],
      .factor 457, .factor 131,
      .split 819450 [
      ],
      .split 936216 [
        .split 1154799 [
          .split 1222092 [
            .split 1289845 [
            ]
          ]
        ],
        .factor 457
      ],
      .split 869810 [
        .split 1064573 [
          .split 1121502 [
          ],
          .split 1056088 [
            .split 1118681 [
            ]
          ]
        ],
        .factor 457,
        .split 844267 [
        ]
      ]
    ],
    .factor 131,
    .split 664297 [
    ],
    .split 902912 [
      .split 1086782 [
        .split 1140512 [
        ],
        .split 1081058 [
          .split 1139813 [
          ]
        ]
      ],
      .split 1175079 [
        .split 1455718 [
          .split 1553765 [
            .split 1654196 [
              .factor 113
            ]
          ],
          .split 1495890 [
            .split 1610786 [
              .factor 113,
              .split 1730604 [
                .factor 113
              ]
            ],
            .split 1598679 [
              .factor 113
            ]
          ],
          .split 1543515 [
          ]
        ],
        .factor 457, .factor 131,
        .split 1178220 [
          .split 1248470 [
          ]
        ],
        .split 1237586 [
        ]
      ],
      .factor 131,
      .split 882020 [
      ]
    ],
    .split 739015 [
      .split 890890 [
      ]
    ],
    .split 697010 [
      .split 836215 [
        .split 811745 [
        ]
      ],
      .split 664404 [
      ]
    ]
  ]

private def node209 : Certificate :=
  .split 574383 [
    .split 679563 [
      .split 650105 [
      ]
    ],
    .factor 457, .factor 131,
    .split 540630 [
    ],
    .split 595780 [
      .split 721493 [
      ],
      .factor 457
    ],
    .split 564904 [
      .split 681403 [
        .split 648475 [
        ]
      ],
      .factor 457
    ]
  ]

private def node210 : Certificate :=
  .split 604438 [
    .split 717554 [
      .split 688873 [
      ]
    ],
    .split 730242 [
      .split 879427 [
        .split 857174 [
        ]
      ],
      .factor 457, .factor 131,
      .split 698491 [
      ]
    ],
    .factor 131,
    .split 570676 [
    ]
  ]

private def node211 : Certificate :=
  .split 500220 [
  ]

private def node212 : Certificate :=
  .split 478273 [
  ]

private def node207 : Certificate :=
  .split 493580 [
    node208, .factor 181, node209, .factor 97, .factor 131, node210, .factor 43, node211, .factor 37,
    .factor 157, .high, node212
  ]

private def node213 : Certificate :=
  .split 198194 [
    .split 210060 [
      .factor 131
    ],
    .factor 131
  ]

private def node214 : Certificate :=
  .split 324700 [
    .split 432201 [
      .split 475784 [
      ],
      .split 492921 [
        .factor 457,
        .split 550425 [
          .split 649462 [
            .split 619581 [
            ]
          ],
          .split 584520 [
            .split 692348 [
              .split 663121 [
              ]
            ],
            .split 550743 [
            ]
          ],
          .factor 457
        ],
        .factor 131
      ],
      .factor 131
    ],
    .split 351947 [
    ],
    .split 362433 [
      .split 396716 [
        .factor 457
      ],
      .factor 131
    ],
    .factor 97, .factor 131
  ]

private def node205 : Certificate :=
  .split 184600 [
    node206, node207, .factor 83, .factor 97, .high, node213, .factor 43, .factor 37, .factor 157, node214
  ]

private def node215 : Certificate :=
  .split 142150 [
    .split 171544 [
    ],
    .factor 41, .factor 83, .factor 97, .factor 37, .factor 157
  ]

private def node216 : Certificate :=
  .split 81710 [
  ]

private def node204 : Certificate :=
  .split 72872 [
    node205, .factor 83, node215, .factor 43, .factor 37, node216
  ]

private def node217 : Certificate :=
  .split 67037 [
    .factor 37
  ]

private def node218 : Certificate :=
  .split 47068 [
  ]

private def node202 : Certificate :=
  .split 46288 [
    node203, node204, node217, .factor 37, node218
  ]

private def node219 : Certificate :=
  .split 39724 [
    .factor 37
  ]

private def node220 : Certificate :=
  .split 30334 [
  ]

private def node141 : Certificate :=
  .split 31388 [
    node142, node143, node144, node202, node219, .factor 37, node220
  ]

private def node221 : Certificate :=
  .split 12644 [
    .split 15740 [
      .split 17363 [
        .split 18448 [
        ]
      ]
    ],
    .split 14040 [
      .split 17687 [
        .split 18814 [
        ],
        .split 19763 [
          .split 21181 [
          ]
        ]
      ],
      .split 15493 [
      ]
    ],
    .split 14555 [
      .split 18418 [
        .split 19643 [
        ],
        .factor 41,
        .split 20680 [
          .split 22238 [
          ],
          .factor 41
        ]
      ],
      .factor 41,
      .split 16438 [
        .split 21141 [
          .split 22772 [
            .split 21557 [
            ]
          ],
          .factor 41,
          .split 24178 [
            .split 26335 [
            ],
            .factor 41
          ],
          .split 19920 [
          ]
        ],
        .factor 41,
        .split 18466 [
          .factor 41
        ]
      ],
      .split 17107 [
        .split 22131 [
          .split 23925 [
            .split 22722 [
            ]
          ],
          .factor 41,
          .split 25481 [
            .split 27889 [
              .factor 37
            ],
            .factor 41
          ],
          .split 20911 [
          ]
        ],
        .factor 41,
        .split 19769 [
          .split 26186 [
            .split 28736 [
              .factor 37,
              .split 27672 [
              ]
            ],
            .factor 41,
            .split 31010 [
              .split 34652 [
                .factor 181, .factor 37
              ],
              .factor 41, .factor 37
            ],
            .split 25031 [
            ]
          ],
          .factor 41,
          .split 22778 [
            .factor 41
          ]
        ],
        .split 19315 [
          .factor 41
        ]
      ],
      .split 16123 [
        .factor 41
      ]
    ],
    .split 14525 [
      .split 18374 [
        .split 19594 [
        ],
        .split 20625 [
          .split 22175 [
          ]
        ]
      ],
      .split 16399 [
        .split 21084 [
          .split 22707 [
            .split 21490 [
            ]
          ],
          .split 24103 [
            .split 26247 [
            ]
          ],
          .split 19863 [
          ]
        ],
        .split 18418 [
        ]
      ],
      .split 16086 [
      ]
    ],
    .split 13810 [
    ]
  ]

private def node222 : Certificate :=
  .split 9974 [
    .split 10796 [
    ]
  ]

private def node136 : Certificate :=
  .split 10546 [
    node137, node138, node139, node140, node141, node221, node222
  ]

private def node223 : Certificate :=
  .split 8702 [
    .split 10485 [
      .split 11180 [
      ]
    ],
    .split 9342 [
      .split 11315 [
        .split 12129 [
          .factor 53
        ]
      ]
    ],
    .split 9554 [
      .split 11591 [
        .split 12447 [
          .factor 53
        ]
      ],
      .split 10330 [
        .split 12614 [
          .split 13635 [
            .factor 53
          ],
          .factor 53
        ],
        .split 11096 [
        ]
      ],
      .split 10205 [
      ],
      .split 9179 [
        .split 11402 [
          .split 12341 [
          ]
        ],
        .split 10006 [
          .split 12526 [
            .split 13669 [
            ]
          ],
          .split 10833 [
          ]
        ]
      ]
    ],
    .split 8289 [
      .split 10209 [
        .split 10956 [
        ]
      ],
      .split 8957 [
        .split 11101 [
          .split 11990 [
          ]
        ]
      ]
    ]
  ]

private def node224 : Certificate :=
  .split 6170 [
    .split 6586 [
    ]
  ]

private def certificate1523 : Certificate :=
  .split 5625 [
    .high, node136, node223, node224
  ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode2 :
    check 761 22 8192 [31, 71, 73, 191, 761, 751, 8191]
      901288820736 894118100791 node2 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode3 :
    check 761 22 6008 [31, 71, 73, 191, 761, 6007]
      661003812864 655715716207 node3 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode4 :
    check 761 22 9344 [31, 71, 191, 761, 751, 9343]
      1028032561152 1019868809143 node4 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode6 :
    check 761 21 8192 [71, 73, 191, 761, 751, 3967, 8191]
      3576314040680448 3546966505837897 node6 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode7 :
    check 761 21 7934 [71, 73, 191, 761, 751, 7933]
      3463681103364096 3435244205934811 node7 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode9 :
    check 761 20 8192 [71, 73, 191, 761, 3967, 6007, 8191]
      21486494756408131584 21306627800568247279 node9 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode12 :
    check 761 18 16382 [71, 73, 191, 761, 6007, 7933, 16381]
      2792702600827258544106504192 2768806360718793402687012967 node12 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode13 :
    check 761 18 63464 [71, 73, 191, 761, 6007, 8191, 63463]
      10818952378152920049027907584 10726863932012501417173915141 node13 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode15 :
    check 761 17 131072 [71, 191, 761, 6007, 7933, 8191, 9343, 131071]
      208785591339419530924757989982208 206987984341580908338378394472371 node15 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode17 :
    check 761 16 131072 [71, 191, 761, 6007, 7933, 9343, 16381, 131071]
      3420325557322370755609385391888531456 3390670171499436859490976479851909351 node17 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode18 :
    check 761 16 524288 [71, 191, 761, 6007, 7933, 9343, 16381, 524287]
      13681302229289483022437541567554125824 13562758292871232025024189833694089447 node18 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode23 :
    check 761 12 4194272 [71, 191, 761, 6007, 9343, 16381, 63463, 1048573, 4194271]
      500518898975408610931609417222958507474426921721859015704576 496169873763144703450169080045086980836065286781151464919373 node23 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode31 :
    check 761 12 18285308 [71, 191, 9343, 16381, 63463, 131071, 1048573, 18285307]
      2182057393413262391360561530015769358875675775718904838488064 2163097822222347146383793710642919660243835088585452954649441 node31 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode32 :
    check 761 12 18023492 [191, 761, 6007, 9343, 16381, 131071, 1048573, 18023491]
      2150813865083639138295507510824919050504419796388634832142336 2132125762555918464575081429566879391750317318960196515106233 node32 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode33 :
    check 761 12 6915968 [191, 6007, 9343, 16381, 63463, 131071, 1048573, 6915967]
      825309538510892650769301780621912432722746023378283967545344 818138473489212925270244936965727791931389252917605885119021 node33 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode34 :
    check 761 12 1735808 [761, 6007, 9343, 16381, 63463, 131071, 1048573, 1735807]
      207140764593404068721335926542424802431070289704667855192064 205340842322106253568672038675093311076968554786214381680941 node34 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode22 :
    check 761 13 1048574 [71, 191, 761, 6007, 9343, 16381, 63463, 131071, 1048573]
      119333915152715086415857010995700447532832139098718208 118297047034668170809699487716718109258096409788769363 node22 = true := by
  unfold node22
  refine join_checks (next := [
    (4194271, node23), (18285307, node31), (1162807, .high), (1163263, .high), (18023491, node32),
    (6915967, node33), (1735807, node34)
  ]) ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · rfl
  · intro r c hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hh | hh | hh | hh | hh | hh | hh <;> rcases Prod.mk.inj hh with ⟨rfl, rfl⟩
    · exact verifyNode23
    · exact verifyNode31
    · decide +kernel
    · decide +kernel
    · exact verifyNode32
    · exact verifyNode33
    · exact verifyNode34

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode35 :
    check 761 13 4194272 [71, 191, 761, 6007, 9343, 16381, 63463, 524287, 4194271]
      477332929269091748347383605947657015598734015645876224 473185818977929723014200327535695636675811113562099601 node35 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode38 :
    check 761 11 16777184 [71, 6007, 9343, 16381, 63463, 131071, 2325613, 16777183]
      5163325643169633525564845173615442503098430530265593207911388020736 5118460530349419839584969091728184467378113941091635090501464191643 node38 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode40 :
    check 761 10 33554168 [71, 6007, 9343, 16381, 63463, 524287, 2325613, 33554167]
      43312526179251853944955112530124567643787016544865186054936672765722230784 42936166492269616149853197751991631663183096429088800986691085466633395597 node40 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode41 :
    check 761 10 16777184 [71, 6007, 9343, 16381, 63463, 2325613, 4194271, 16777183]
      21656392172028385146537914296030389258355660417038130155332913256508424192 21468210567089191499995887897331863994174469337816353402672666716546677253 node41 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode47 :
    check 761 10 33548288 [71, 6007, 9343, 63463, 524287, 2325613, 4194271, 33548287]
      43304936133987313310206060309199967979812470442059602936499552595260473344 42928642399688967512592700812735720145720018993520126546053004849625564517 node47 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode48 :
    check 761 10 49209344 [71, 9343, 16381, 63463, 524287, 2325613, 4194271, 49209343]
      63520603469107329480351090721534511361878642316208298599487897549534134272 62968648395390128135097658893590925253582884771989898757219038093536275813 node48 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode49 :
    check 761 10 18023492 [6007, 9343, 16381, 524287, 2325613, 4194271, 18023491]
      23265156480456805114704882894005892321074810807415797701783655672809783296 23062995733076103371910074865045566631312753788279534484775554067192244881 node49 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode54 :
    check 761 10 42454592 [6007, 16381, 63463, 524287, 2325613, 4194271, 42454591]
      54801407307415767974835786742813179825927411530797043424424233320470020096 54325216523396668299618709670334660898692198706960168272702656478760594981 node54 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode39 :
    check 761 11 4194272 [71, 6007, 9343, 16381, 63463, 524287, 2325613, 4194271]
      1290824024581740603580309681054364621521446055371278645768736473088 1279607581742965520492676744202639024332897205556877659537519899291 node39 = true := by
  unfold node39
  refine join_checks (next := [
    (33554167, node40), (16777183, node41), (33548287, node47), (49209343, node48),
    (18023491, node49), (42454591, node54)
  ]) ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · rfl
  · intro r c hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hh | hh | hh | hh | hh | hh <;> rcases Prod.mk.inj hh with ⟨rfl, rfl⟩
    · exact verifyNode40
    · exact verifyNode41
    · exact verifyNode47
    · exact verifyNode48
    · exact verifyNode49
    · exact verifyNode54

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode55 :
    check 761 11 33548288 [71, 6007, 9343, 63463, 131071, 524287, 2325613, 33548287]
      10324780112970096672367948552025230595395928171100873509514774577152 10235066451282944643441661450281996596242831947082133354295181415227 node55 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode56 :
    check 761 11 49209344 [71, 9343, 16381, 63463, 131071, 524287, 2325613, 49209343]
      15144607566964500509349677541545829970464157383261814827337830629376 15013013797961583344304089767587961114954871721924954004454895283003 node56 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode57 :
    check 761 11 37224164 [6007, 9343, 16381, 63463, 524287, 2325613, 37224163]
      11456063218162947856775248419357486016002833741420097981197536198656 11356519690510215634182731500303232688571799924681480946196167426223 node57 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode58 :
    check 761 11 18023492 [6007, 9343, 16381, 131071, 524287, 2325613, 18023491]
      5546887870042001356780123676768195367652553484231780318916764499968 5498689935170165058936362210511806850657183045225149849586627584911 node58 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode59 :
    check 761 11 42454592 [6007, 16381, 63463, 131071, 524287, 2325613, 42454591]
      13065773346939771186712685000594424926644578971224814085596793274368 12952242838718973642766218413243841635099925280688865424456992998011 node59 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode37 :
    check 761 12 2325614 [71, 6007, 9343, 16381, 63463, 131071, 524287, 2325613]
      307758777824075454233847895666843881732383129985675379605504 305084621795531457193079976044141884092109738630831832167621 node37 = true := by
  unfold node37
  refine join_checks (next := [
    (16777183, node38), (4194271, node39), (33548287, node55), (49209343, node56),
    (37224163, node57), (18023491, node58), (42454591, node59)
  ]) ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · rfl
  · intro r c hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hh | hh | hh | hh | hh | hh | hh <;> rcases Prod.mk.inj hh with ⟨rfl, rfl⟩
    · exact verifyNode38
    · exact verifyNode39
    · exact verifyNode55
    · exact verifyNode56
    · exact verifyNode57
    · exact verifyNode58
    · exact verifyNode59

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode60 :
    check 761 12 16777184 [71, 6007, 9343, 16381, 63463, 131071, 1162807, 16777183]
      2220198899374373187280797747870215135916119584017637152129024 2200908117708930866651058921552375424190574244765416726902311 node60 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode61 :
    check 761 12 4194272 [71, 6007, 9343, 16381, 63463, 524287, 1162807, 4194271]
      555046548817534037712324436064783158994332703265150040276992 550223782608269527428973240260799636196089893527804350740007 node61 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode62 :
    check 761 12 18023492 [6007, 9343, 16381, 131071, 524287, 1162807, 18023491]
      2385128344618669029675657128297385278748989937380743459110912 2364404539865474203548209530352559454499602059854821008304747 node62 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode36 :
    check 761 13 1162808 [71, 6007, 9343, 16381, 63463, 131071, 524287, 1162807]
      132334419135796161458370948776041029049697469135323136 131184604573302375413742516938175820350208628275999417 node36 = true := by
  unfold node36
  refine join_checks (next := [
    (2325613, node37), (16777183, node60), (4194271, node61), (1163263, .high), (18023491, node62)
  ]) ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · rfl
  · intro r c hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hh | hh | hh | hh | hh <;> rcases Prod.mk.inj hh with ⟨rfl, rfl⟩
    · exact verifyNode37
    · exact verifyNode60
    · exact verifyNode61
    · decide +kernel
    · exact verifyNode62

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode63 :
    check 761 13 1163264 [191, 761, 6007, 9343, 16381, 63463, 131071, 524287, 1163263]
      132386314629399510463215271443791745168993743366258688 131236049206578083147862337843729199521541184009232753 node63 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode64 :
    check 761 13 6915968 [191, 6007, 9343, 16381, 63463, 131071, 524287, 6915967]
      787078011195101777050834543505668109950033114857209856 780239881714685506178630326134401507507240080488059377 node64 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode65 :
    check 761 13 1735808 [761, 6007, 9343, 16381, 63463, 131071, 524287, 1735807]
      197545203861057082019329037857532994744357851429339136 195828847702645646577464839048014121169406950957362417 node65 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode21 :
    check 761 14 524288 [71, 191, 761, 6007, 9343, 16381, 63463, 131071, 524287]
      113805907024888168518251464365605524772531208192 112817178236201171315396722704778884501218713231 node21 = true := by
  unfold node21
  refine join_checks (next := [
    (1048573, node22), (4194271, node35), (1162807, node36), (1163263, node63), (6915967, node64),
    (1735807, node65)
  ]) ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · rfl
  · intro r c hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hh | hh | hh | hh | hh | hh <;> rcases Prod.mk.inj hh with ⟨rfl, rfl⟩
    · exact verifyNode22
    · exact verifyNode35
    · exact verifyNode36
    · exact verifyNode63
    · exact verifyNode64
    · exact verifyNode65

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode66 :
    check 761 14 4194272 [71, 191, 761, 6007, 9343, 16381, 63463, 4194271]
      910440310037787911124007427115739852139919310848 902532046337082023804138434742222554966671143023 node66 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode68 :
    check 761 13 9302432 [71, 6007, 9343, 16381, 63463, 131071, 9302431]
      587001769671555785096891680605223132107179320909234176 581901031249764593883284047483515742646385286814591203 node68 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode75 :
    check 761 13 37209728 [71, 6007, 9343, 16381, 63463, 131071, 37209727]
      2348007078686223140387566722420892528428717283636936704 2327604312660014285799364625259424959354630425013379651 node75 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode76 :
    check 761 13 67108352 [71, 6007, 9343, 16381, 63463, 290701, 67108351]
      4234669104137680341433139313238396903948461176034164736 4197872432740556853761331730514791367067306675941940163 node76 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode77 :
    check 761 13 33548288 [71, 6007, 9343, 63463, 131071, 290701, 33548287]
      2116963007679176680517162609277664157092865470611062784 2098567869190652559318618727459372061272915984502676931 node77 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode83 :
    check 761 13 49209344 [71, 9343, 16381, 63463, 131071, 290701, 49209343]
      3105206467768466960470446442569056490240362098030804992 3078224115698722685463426351568166754022222931727480259 node83 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode84 :
    check 761 13 37224164 [6007, 9343, 16381, 63463, 290701, 37224163]
      2348918018701369564388694462811923282658912058581450752 2328507337179854486890595410901314916212234982144784919 node84 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode87 :
    check 761 11 288375848 [6007, 9343, 16381, 131071, 290701, 288375847]
      11822508608072740141413906973835191797170988882745947628932412175548416 11719777434374716156349861493670871755979701998606636557911887804572581 node87 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode88 :
    check 761 11 37209728 [6007, 9343, 16381, 131071, 36046981, 37209727]
      1525482569483576394638614166862235299263215918893459497949426012389376 1512226919731747173265407566075758646638722586602432507838012644875821 node88 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode89 :
    check 761 11 67108352 [6007, 9343, 16381, 290701, 36046981, 67108351]
      2751232721797060782338936535681680392014186035896465851245495775657984 2727325973689807376086171959882094911632014003578793743630626575539373 node89 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode90 :
    check 761 11 306151424 [6007, 16381, 131071, 290701, 36046981, 306151423]
      12551251676297549335254417677319408212080983348996830333818668431966208 12442188123948911943681610000230854568564802606333968737154836549075629 node90 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode91 :
    check 761 11 49209344 [9343, 16381, 131071, 290701, 36046981, 49209343]
      2017429327291003394436296879686869451192616584004708332849425807310848 1999898929301819780577747075484245590612924863597260627914602885423789 node91 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode86 :
    check 761 12 36046982 [6007, 9343, 16381, 131071, 290701, 36046981]
      40996875050620536506975115939096230406823073764297860439867392 40640634631147580665276247957308545871318071927870701868842323 node86 = true := by
  unfold node86
  refine join_checks (next := [
    (288375847, node87), (37209727, node88), (67108351, node89), (306151423, node90),
    (49209343, node91)
  ]) ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · rfl
  · intro r c hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hh | hh | hh | hh | hh <;> rcases Prod.mk.inj hh with ⟨rfl, rfl⟩
    · exact verifyNode87
    · exact verifyNode88
    · exact verifyNode89
    · exact verifyNode90
    · exact verifyNode91

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode98 :
    check 761 12 37209728 [6007, 9343, 16381, 131071, 18023491, 37209727]
      42319286798644513280990185721019177118994758531892059589050368 41951555380788953539976276129081618420103547273554823019381641 node98 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode99 :
    check 761 12 67108352 [6007, 9343, 16381, 290701, 18023491, 67108351]
      76323524721072648532377454947037740691139858418562359845978112 75660316010647531788755678592947767571215298268079475050369033 node99 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode100 :
    check 761 12 33548288 [6007, 9343, 131071, 290701, 18023491, 33548287]
      38155065833201579467887636151015105714050004066634725198921728 37823519103246903687006090766795445212003849790440137141786121 node100 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode106 :
    check 761 12 49209344 [9343, 16381, 131071, 290701, 18023491, 49209343]
      55966663930173222114303407694071849099395244350961429526872064 55480344645278887032945895676651689377618748809983854900764169 node106 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode85 :
    check 761 13 18023492 [6007, 9343, 16381, 131071, 290701, 18023491]
      1137317821797689928853825153492634429335112541857120256 1127435183300026725269343581292107260558604670051860983 node85 = true := by
  unfold node85
  refine join_checks (next := [
    (36046981, node86), (37209727, node98), (67108351, node99), (33548287, node100),
    (49209343, node106)
  ]) ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · rfl
  · intro r c hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hh | hh | hh | hh | hh <;> rcases Prod.mk.inj hh with ⟨rfl, rfl⟩
    · exact verifyNode86
    · exact verifyNode98
    · exact verifyNode99
    · exact verifyNode100
    · exact verifyNode106

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode107 :
    check 761 13 42454592 [6007, 16381, 63463, 131071, 290701, 42454591]
      2678968320830926241818076903791294700415160072122925056 2655689709946461809778102731720046092909858184396225283 node107 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode67 :
    check 761 14 290702 [71, 6007, 9343, 16381, 63463, 131071, 290701]
      63101968353174286584077333820362581753586515968 62553651970088742811775120662923029759251671613 node67 = true := by
  unfold node67
  refine join_checks (next := [
    (524287, .high), (9302431, node68), (37209727, node75), (4194271, .high), (67108351, node76),
    (33548287, node77), (49209343, node83), (1163263, .high), (37224163, node84),
    (18023491, node85), (42454591, node107)
  ]) ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · rfl
  · intro r c hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> rcases Prod.mk.inj hh with ⟨rfl, rfl⟩
    · decide +kernel
    · exact verifyNode68
    · exact verifyNode75
    · decide +kernel
    · exact verifyNode76
    · exact verifyNode77
    · exact verifyNode83
    · decide +kernel
    · exact verifyNode84
    · exact verifyNode85
    · exact verifyNode107

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode108 :
    check 761 14 1162808 [71, 6007, 9343, 16381, 63463, 131071, 1162807]
      252407873412697146336309335281450327014346063872 250215253426658252853384724279213141562176113991 node108 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode109 :
    check 761 14 1163264 [191, 761, 6007, 9343, 16381, 63463, 131071, 1163263]
      252506856211470623899870436561187258089053618176 250313376464757057008589451662408565387929099919 node109 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode110 :
    check 761 14 1735808 [761, 6007, 9343, 16381, 63463, 131071, 1735807]
      376787574503053821600587917056146611679759695872 373514597353445053143535580794515448922836062991 node110 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode20 :
    check 761 15 131072 [71, 191, 761, 6007, 9343, 16381, 63463, 131071]
      217067541169906937633994034510813760323584 215182101093868761413875840340841723142513 node20 = true := by
  unfold node20
  refine join_checks (next := [
    (524287, node21), (4194271, node66), (290701, node67), (1162807, node108), (1163263, node109),
    (1735807, node110)
  ]) ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · rfl
  · intro r c hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hh | hh | hh | hh | hh | hh <;> rcases Prod.mk.inj hh with ⟨rfl, rfl⟩
    · exact verifyNode21
    · exact verifyNode66
    · exact verifyNode67
    · exact verifyNode108
    · exact verifyNode109
    · exact verifyNode110

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode111 :
    check 761 15 524288 [71, 191, 761, 6007, 9343, 16381, 63463, 524287]
      868270164679627750535976138043255041294336 860733329540486998004110159415727998574961 node111 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode112 :
    check 761 15 290702 [71, 6007, 9343, 16381, 63463, 290701]
      481429812264818470642679853976154951122944 477250131379853230781600206475292244350403 node112 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode113 :
    check 761 15 1162808 [71, 6007, 9343, 16381, 63463, 1162807]
      1925719249059273882570719415904619804491776 1909005450684424875475007623953530083406521 node113 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode114 :
    check 761 15 1163264 [191, 761, 6007, 9343, 16381, 63463, 1163263]
      1926474427882924071501697056283472122871808 1909754075766241632463240927912418196152689 node114 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode115 :
    check 761 15 108062 [191, 6007, 9343, 16381, 63463, 108061]
      178960820265979640919530207498989536804864 177406085452194247599734778731158665490483 node115 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode19 :
    check 761 16 63464 [71, 191, 761, 6007, 9343, 16381, 63463]
      1656093911513572217056228900991926272 1641721670650782868932684120368668303 node19 = true := by
  unfold node19
  refine join_checks (next := [
    (131071, node20), (524287, node111), (290701, node112), (1162807, node113), (1163263, node114),
    (108061, node115)
  ]) ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · rfl
  · intro r c hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hh | hh | hh | hh | hh | hh <;> rcases Prod.mk.inj hh with ⟨rfl, rfl⟩
    · exact verifyNode20
    · exact verifyNode111
    · exact verifyNode112
    · exact verifyNode113
    · exact verifyNode114
    · exact verifyNode115

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode120 :
    check 761 16 290702 [71, 6007, 7933, 9343, 16381, 290701]
      7585872498815367304971004884283293696 7520131909614314337198055661965117381 node120 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode121 :
    check 761 16 108062 [191, 6007, 7933, 9343, 16381, 108061]
      2819879305842361668340007051225726976 2795425451872654107113353902764739541 node121 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode16 :
    check 761 17 16382 [71, 191, 761, 6007, 7933, 9343, 16381]
      26095013102129903836131175170048 25868957828195686761304762150681 node16 = true := by
  unfold node16
  refine join_checks (next := [
    (131071, node17), (524287, node18), (63463, node19), (290701, node120), (108061, node121)
  ]) ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · rfl
  · intro r c hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hh | hh | hh | hh | hh <;> rcases Prod.mk.inj hh with ⟨rfl, rfl⟩
    · exact verifyNode17
    · exact verifyNode18
    · exact verifyNode19
    · exact verifyNode120
    · exact verifyNode121

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode122 :
    check 761 17 63464 [71, 191, 761, 6007, 8191, 9343, 63463]
      101092291021460884938116768464896 100221089716792800740655889162363 node122 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode123 :
    check 761 17 108062 [191, 6007, 7933, 8191, 9343, 108061]
      172132786341250254446343978221568 170650476275725175942454911346361 node123 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode14 :
    check 761 18 9344 [71, 191, 761, 6007, 7933, 8191, 9343]
      1592907648768764731786788864 1579205044148445562621620301 node14 = true := by
  unfold node14
  refine join_checks (next := [
    (131071, node15), (16381, node16), (63463, node122), (108061, node123)
  ]) ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · rfl
  · intro r c hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hh | hh | hh | hh <;> rcases Prod.mk.inj hh with ⟨rfl, rfl⟩
    · exact verifyNode15
    · exact verifyNode16
    · exact verifyNode122
    · exact verifyNode123

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode124 :
    check 761 18 20732 [191, 761, 6007, 7933, 8191, 20731]
      3534263845705696748651937792 3504067191506092792326748417 node124 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode11 :
    check 761 19 8192 [71, 73, 191, 761, 6007, 7933, 8191]
      170473849397342115987456 169025478341907905664307 node11 = true := by
  unfold node11
  refine join_checks (next := [
    (16381, node12), (63463, node13), (9343, node14), (20731, node124)
  ]) ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · rfl
  · intro r c hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hh | hh | hh | hh <;> rcases Prod.mk.inj hh with ⟨rfl, rfl⟩
    · exact verifyNode12
    · exact verifyNode13
    · exact verifyNode14
    · exact verifyNode124

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode125 :
    check 761 19 9344 [71, 191, 761, 6007, 7933, 9343]
      194446734468843351048192 192797588102605977612211 node125 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode126 :
    check 761 19 20732 [191, 761, 6007, 7933, 20731]
      431428692102746185138176 427794798132840043013887 node126 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode10 :
    check 761 20 7934 [71, 73, 191, 761, 6007, 7933]
      20809796069011488768 20635511945050409677 node10 = true := by
  unfold node10
  refine join_checks (next := [
    (8191, node11), (9343, node125), (20731, node126)
  ]) ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · rfl
  · intro r c hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hh | hh | hh <;> rcases Prod.mk.inj hh with ⟨rfl, rfl⟩
    · exact verifyNode11
    · exact verifyNode125
    · exact verifyNode126

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode127 :
    check 761 20 9344 [71, 191, 761, 3967, 6007, 9343]
      24508033081528025088 24303238132182777967 node127 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode128 :
    check 761 20 20732 [191, 761, 3967, 6007, 20731]
      54377198399640305664 53925979847830586539 node128 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode8 :
    check 761 21 6008 [71, 73, 191, 761, 3967, 6007]
      2622863129444352 2601224246193169 node8 = true := by
  unfold node8
  refine join_checks (next := [
    (8191, node9), (7933, node10), (9343, node127), (20731, node128)
  ]) ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · rfl
  · intro r c hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hh | hh | hh | hh <;> rcases Prod.mk.inj hh with ⟨rfl, rfl⟩
    · exact verifyNode9
    · exact verifyNode10
    · exact verifyNode127
    · exact verifyNode128

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode129 :
    check 761 21 9344 [71, 191, 761, 751, 3967, 9343]
      4079233202651136 4045819565870281 node129 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode130 :
    check 761 21 20732 [191, 761, 751, 3967, 20731]
      9050798668382208 8977189919732077 node130 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode5 :
    check 761 22 3968 [71, 73, 191, 761, 751, 3967]
      436561772544 433032170167 node5 = true := by
  unfold node5
  refine join_checks (next := [
    (8191, node6), (7933, node7), (6007, node8), (9343, node129), (20731, node130)
  ]) ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · rfl
  · intro r c hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hh | hh | hh | hh | hh <;> rcases Prod.mk.inj hh with ⟨rfl, rfl⟩
    · exact verifyNode6
    · exact verifyNode7
    · exact verifyNode8
    · exact verifyNode129
    · exact verifyNode130

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode131 :
    check 761 22 8804 [73, 191, 761, 751, 8803]
      968621432832 960923164603 node131 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode1 :
    check 761 23 752 [31, 71, 73, 191, 761, 751]
      110020608 109158601 node1 = true := by
  unfold node1
  refine join_checks (next := [
    (8191, node2), (6007, node3), (9343, node4), (991, .high), (3967, node5), (8803, node131)
  ]) ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · rfl
  · intro r c hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hh | hh | hh | hh | hh | hh <;> rcases Prod.mk.inj hh with ⟨rfl, rfl⟩
    · exact verifyNode2
    · exact verifyNode3
    · exact verifyNode4
    · decide +kernel
    · exact verifyNode5
    · exact verifyNode131

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode132 :
    check 761 23 6674 [31, 73, 191, 761, 6673]
      976432896 969927223 node132 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode133 :
    check 761 23 992 [47, 71, 73, 191, 761, 991]
      145133568 144042841 node133 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode134 :
    check 761 23 3968 [47, 71, 73, 191, 761, 3967]
      580534272 576607417 node134 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode135 :
    check 761 23 5828 [71, 73, 191, 761, 5827]
      852659712 846960277 node135 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verified761 :
    check 761 24 192 (pool 761)
      (192 * (761 + 1)) (191 * 761) certificate761 = true := by
  unfold certificate761
  refine join_checks (next := [
    (283, .high), (751, node1), (6673, node132), (991, node133), (3967, node134), (5827, node135)
  ]) ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · rfl
  · intro r c hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hh | hh | hh | hh | hh | hh <;> rcases Prod.mk.inj hh with ⟨rfl, rfl⟩
    · decide +kernel
    · exact verifyNode1
    · exact verifyNode132
    · exact verifyNode133
    · exact verifyNode134
    · exact verifyNode135

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode137 :
    check 1523 22 8192 [31, 71, 73, 191, 1523, 751, 8191]
      1802577641472 1789411126813 node137 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode138 :
    check 1523 22 6008 [31, 71, 73, 191, 1523, 6007]
      1322007625728 1312293082501 node138 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode139 :
    check 1523 22 6092 [31, 71, 73, 191, 751, 6091]
      1340491087872 1330643776513 node139 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode140 :
    check 1523 22 9344 [31, 71, 191, 1523, 751, 9343]
      2056065122304 2041077787549 node140 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode142 :
    check 1523 21 8192 [71, 73, 191, 1523, 751, 991, 8191]
      1788157020340224 1773306426671683 node142 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode143 :
    check 1523 21 7928 [71, 73, 191, 1523, 751, 7927]
      1730530866364416 1716151879407451 node143 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode145 :
    check 1523 20 8192 [71, 73, 191, 1523, 991, 6007, 8191]
      10743247378204065792 10652251705016799781 node145 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode146 :
    check 1523 20 7928 [71, 73, 191, 1523, 6007, 7927]
      10397029445117411328 10308924339600558157 node146 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode149 :
    check 1523 18 131072 [71, 73, 191, 991, 6007, 6091, 8191, 131071]
      8578382302808528493591134208 8504262016143313168305392041 node149 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode150 :
    check 1523 18 262112 [71, 73, 191, 991, 6007, 6091, 262111]
      17154670274000160373780512768 17006512663467433359459335881 node150 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode151 :
    check 1523 18 194912 [71, 73, 191, 991, 6007, 8191, 194911]
      12756573878517272230093651968 12646384126378140953739364681 node151 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode152 :
    check 1523 18 149504 [71, 191, 991, 6007, 6091, 8191, 149503]
      9784717314140977813002387456 9700182986316376228160012713 node152 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode153 :
    check 1523 18 223088 [71, 991, 6007, 6091, 8191, 223087]
      14600632867194740330339500032 14474523734429151412423381177 node153 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode156 :
    check 1523 16 4194272 [191, 991, 6007, 6091, 8191, 20731, 4194271]
      745938784246217271770239391853950533632 739457761265798660839085481285197308141 node156 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode159 :
    check 1523 14 33554168 [191, 991, 6007, 6091, 20731, 1048447, 33554167]
      26241977489127739801961586073240190886174103173070848 26013950807562057714196658468263936132010700244631509 node159 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode160 :
    check 1523 14 42457088 [191, 991, 6007, 6091, 1048447, 4194271, 42457087]
      33204755592506882960500931882177297007963120460627968 32916226847484622171388390112511768667039828025450349 node160 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode161 :
    check 1523 14 12474368 [191, 991, 6007, 20731, 1048447, 4194271, 12474367]
      9755929106842864507858336601917028415199622146818048 9671155582359576478297620319609847330594197816876909 node161 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode174 :
    check 1523 14 49209344 [191, 991, 6091, 20731, 1048447, 4194271, 49209343]
      38485546639175890394815319630744107496374408298102784 38151131216413397830549610604806689066374612369553261 node174 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode158 :
    check 1523 15 4194272 [191, 991, 6007, 6091, 20731, 1048447, 4194271]
      782078026465378006152963949910490729085403136 775282271425842808560756655597021262128507027 node158 = true := by
  unfold node158
  refine join_checks (next := [
    (33554167, node159), (42457087, node160), (12474367, node161), (49209343, node174)
  ]) ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · rfl
  · intro r c hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hh | hh | hh | hh <;> rcases Prod.mk.inj hh with ⟨rfl, rfl⟩
    · exact verifyNode159
    · exact verifyNode160
    · exact verifyNode161
    · exact verifyNode174

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode175 :
    check 1523 15 42457088 [191, 991, 6007, 6091, 131071, 1048447, 42457087]
      7916691047339534241103326604039341513369452544 7847901780186502534382826029246028372282055219 node175 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode176 :
    check 1523 15 12474368 [191, 991, 6007, 20731, 131071, 1048447, 12474367]
      2326012501536110320899154037200503070663901184 2305801313830121248316482249146477976886614579 node176 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode157 :
    check 1523 16 1048448 [191, 991, 6007, 6091, 20731, 131071, 1048447]
      186463354418926098773032352196159602688 184843151867354972666467344527099289037 node157 = true := by
  unfold node157
  refine join_checks (next := [
    (2096893, .high), (4194271, node158), (42457087, node175), (12474367, node176), (2029567, .high)
  ]) ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · rfl
  · intro r c hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hh | hh | hh | hh | hh <;> rcases Prod.mk.inj hh with ⟨rfl, rfl⟩
    · decide +kernel
    · exact verifyNode158
    · exact verifyNode175
    · exact verifyNode176
    · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode177 :
    check 1523 16 12474368 [191, 991, 6007, 8191, 20731, 131071, 12474367]
      2218529198907442544503069334101932638208 2199254052737163870292425128925427777357 node177 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode178 :
    check 1523 16 2029568 [191, 6007, 6091, 8191, 20731, 131071, 2029567]
      360952624547246028829837745870138769408 357816428685448124521090841053321076557 node178 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode155 :
    check 1523 17 131072 [191, 991, 6007, 6091, 8191, 20731, 131071]
      177847021901826412729131394400256 176301855856667025292139082401971 node155 = true := by
  unfold node155
  refine join_checks (next := [
    (524287, .high), (4194271, node156), (262111, .high), (1048447, node157), (194911, .high),
    (12474367, node177), (2029567, node178)
  ]) ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · rfl
  · intro r c hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hh | hh | hh | hh | hh | hh | hh <;> rcases Prod.mk.inj hh with ⟨rfl, rfl⟩
    · decide +kernel
    · exact verifyNode156
    · decide +kernel
    · exact verifyNode157
    · decide +kernel
    · exact verifyNode177
    · exact verifyNode178

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode179 :
    check 1523 17 524288 [191, 991, 6007, 6091, 8191, 20731, 524287]
      711388087607305650916525577601024 705211458686699458227523426961587 node179 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode180 :
    check 1523 17 262112 [191, 991, 6007, 6091, 20731, 262111]
      355650624120571324869217590706176 352562014026343360974951492149011 node180 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode181 :
    check 1523 17 1048448 [191, 991, 6007, 6091, 20731, 1048447]
      1422602496482285299476870362824704 1410252091365404800958773065949747 node181 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode183 :
    check 1523 16 524288 [191, 991, 6007, 8191, 20731, 194911, 524287]
      138658074931715159031441833381370789888 137453470624083278102584818672509883757 node183 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode194 :
    check 1523 16 262112 [191, 991, 6007, 20731, 194911, 262111]
      69320574448588798072908939039722176512 68718214715888610830988770286255883021 node194 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode195 :
    check 1523 16 1048448 [191, 991, 6007, 20731, 194911, 1048447]
      277282297794355192291635756158888706048 274873645380122415159675417057331137517 node195 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode196 :
    check 1523 16 2029568 [191, 6007, 8191, 20731, 194911, 2029567]
      536758407255194228906870534691165831168 532096023769631569138332178136611945837 node196 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode182 :
    check 1523 17 194912 [191, 991, 6007, 8191, 20731, 194911]
      264469289649420087874301592600576 262172189323945240111970769201811 node182 = true := by
  unfold node182
  refine join_checks (next := [
    (524287, node183), (262111, node194), (1048447, node195), (2029567, node196)
  ]) ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · rfl
  · intro r c hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hh | hh | hh | hh <;> rcases Prod.mk.inj hh with ⟨rfl, rfl⟩
    · exact verifyNode183
    · exact verifyNode194
    · exact verifyNode195
    · exact verifyNode196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode154 :
    check 1523 18 20732 [191, 991, 6007, 6091, 8191, 20731]
      1356865096296893407662440448 1345086677119019655699117901 node154 = true := by
  unfold node154
  refine join_checks (next := [
    (131071, node155), (524287, node179), (262111, node180), (1048447, node181), (194911, node182)
  ]) ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · rfl
  · intro r c hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hh | hh | hh | hh | hh <;> rcases Prod.mk.inj hh with ⟨rfl, rfl⟩
    · exact verifyNode155
    · exact verifyNode179
    · exact verifyNode180
    · exact verifyNode181
    · exact verifyNode182

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode148 :
    check 1523 19 8192 [71, 73, 191, 991, 6007, 6091, 8191]
      65447863028019168804864 64882865135257327466071 node148 = true := by
  unfold node148
  refine join_checks (next := [
    (131071, node149), (16381, .high), (262111, node150), (194911, node151), (9343, .high),
    (149503, node152), (223087, node153), (20731, node154)
  ]) ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · rfl
  · intro r c hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hh | hh | hh | hh | hh | hh | hh | hh <;> rcases Prod.mk.inj hh with ⟨rfl, rfl⟩
    · exact verifyNode149
    · decide +kernel
    · exact verifyNode150
    · exact verifyNode151
    · decide +kernel
    · exact verifyNode152
    · exact verifyNode153
    · exact verifyNode154

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode197 :
    check 1523 19 7928 [71, 73, 191, 6007, 6091, 7927]
      63338703379655269810176 62791658152506999734287 node197 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode198 :
    check 1523 19 9344 [71, 191, 991, 6007, 6091, 9343]
      74651468766334364418048 74008131969076939386583 node198 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode199 :
    check 1523 19 20732 [191, 991, 6007, 6091, 20731]
      165632946325304371052544 164215196815897894725811 node199 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode147 :
    check 1523 20 6092 [71, 73, 191, 991, 6007, 6091]
      7989241092287496192 7921238571023968681 node147 = true := by
  unfold node147
  refine join_checks (next := [
    (8191, node148), (7927, node197), (9343, node198), (20731, node199)
  ]) ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · rfl
  · intro r c hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hh | hh | hh | hh <;> rcases Prod.mk.inj hh with ⟨rfl, rfl⟩
    · exact verifyNode148
    · exact verifyNode197
    · exact verifyNode198
    · exact verifyNode199

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode200 :
    check 1523 20 9344 [71, 191, 1523, 991, 6007, 9343]
      12254016540764012544 12150407481378581413 node200 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode201 :
    check 1523 20 20732 [191, 1523, 991, 6007, 20731]
      27188599199820152832 26960301562288276921 node201 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode144 :
    check 1523 21 6008 [71, 73, 191, 1523, 991, 6007]
      1311431564722176 1300482444758491 node144 = true := by
  unfold node144
  refine join_checks (next := [
    (8191, node145), (7927, node146), (6091, node147), (9343, node200), (20731, node201)
  ]) ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · rfl
  · intro r c hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hh | hh | hh | hh | hh <;> rcases Prod.mk.inj hh with ⟨rfl, rfl⟩
    · exact verifyNode145
    · exact verifyNode146
    · exact verifyNode147
    · exact verifyNode200
    · exact verifyNode201

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode202 :
    check 1523 21 6092 [71, 73, 191, 751, 991, 6091]
      1329767159169024 1318667982524383 node202 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode219 :
    check 1523 21 9344 [71, 191, 1523, 751, 991, 9343]
      2039616601325568 2022708087461059 node219 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode220 :
    check 1523 21 20732 [191, 1523, 751, 991, 20731]
      4525399334191104 4488147421722703 node220 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode141 :
    check 1523 22 992 [71, 73, 191, 1523, 751, 991]
      218280886272 216494497213 node141 = true := by
  unfold node141
  refine join_checks (next := [
    (8191, node142), (7927, node143), (6007, node144), (6091, node202), (9343, node219),
    (20731, node220)
  ]) ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · rfl
  · intro r c hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hh | hh | hh | hh | hh | hh <;> rcases Prod.mk.inj hh with ⟨rfl, rfl⟩
    · exact verifyNode142
    · exact verifyNode143
    · exact verifyNode144
    · exact verifyNode202
    · exact verifyNode219
    · exact verifyNode220

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode221 :
    check 1523 22 3968 [71, 73, 191, 1523, 751, 3967]
      873123545088 866633370781 node221 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode222 :
    check 1523 22 8804 [73, 191, 1523, 751, 8803]
      1937242865664 1923109040329 node222 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode136 :
    check 1523 23 752 [31, 71, 73, 191, 1523, 751]
      220041216 218460643 node136 = true := by
  unfold node136
  refine join_checks (next := [
    (8191, node137), (6007, node138), (6091, node139), (9343, node140), (991, node141),
    (3967, node221), (8803, node222)
  ]) ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · rfl
  · intro r c hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hh | hh | hh | hh | hh | hh | hh <;> rcases Prod.mk.inj hh with ⟨rfl, rfl⟩
    · exact verifyNode137
    · exact verifyNode138
    · exact verifyNode139
    · exact verifyNode140
    · exact verifyNode141
    · exact verifyNode221
    · exact verifyNode222

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode223 :
    check 1523 23 992 [47, 71, 73, 191, 1523, 991]
      290267136 288274963 node223 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verifyNode224 :
    check 1523 23 3968 [47, 71, 73, 191, 1523, 3967]
      1161068544 1153972531 node224 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem verified1523 :
    check 1523 24 192 (pool 1523)
      (192 * (1523 + 1)) (191 * 1523) certificate1523 = true := by
  unfold certificate1523
  refine join_checks (next := [
    (283, .high), (751, node136), (991, node223), (3967, node224)
  ]) ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · rfl
  · intro r c hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hh | hh | hh | hh <;> rcases Prod.mk.inj hh with ⟨rfl, rfl⟩
    · decide +kernel
    · exact verifyNode136
    · exact verifyNode223
    · exact verifyNode224

end OMA.Erdos1052Interval191

open OMA.Erdos1052Interval191 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1.H1 := by
  intro S hS h191 hclosed hsquare hspecial hthree hsupplier hlower hupper
  obtain ⟨q, hq, hq127, hcases⟩ := hsupplier
  have ht := starting_tail hS h191 hclosed hsquare hspecial hthree hq hq127 hcases
  obtain ⟨hl, hh⟩ := starting_window (fun r hr => (hS r hr).1) h191 hq (by omega) hlower hupper
  have hb : 0 < 191 * q := Nat.mul_pos (by decide) (hS q hq).1.pos
  rcases hcases with h | h <;> subst q
  · exact check_sound verified761 ht hb hl hh
  · exact check_sound verified1523 ht hb hl hh
