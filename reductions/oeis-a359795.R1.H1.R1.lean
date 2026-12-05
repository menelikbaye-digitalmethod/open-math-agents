import OMAReductions.R_oeis_a359795_R1
import Mathlib

/-!
# Odd values of A359795 at four times a pair of odd primes

Write p_r for the r-th odd prime, starting with p_1 = 3. For r < s ≤ 3r+2,
the exceptional value at 4 p_r p_s cannot arise from any ordinary support.
The largest power of two dividing each residual fixes the next ordinary weight,
and the required increment eventually exceeds the residual. In the code,
the zero-based set indices are r-1 and s-1.

The original reduction is due to RoaringRagnar. MMexicann recorded the
modulo-three obstruction and the two-by-two exclusion in desk note 496913.
Together these results leave pairs beyond this index range against at least six ordinary
weights, and exceptional supports with at least four weights.

Source: https://oeis.org/A359795
-/

namespace OMA.R_oeis_a359795_R1_H1_R1

namespace Residues

/-- The first cardinality in a collision is determined by its weight sum modulo 3. -/
theorem card_mod_three (S T : Finset ℕ)
    (h : (∑ I ∈ S.powerset, I.card.factorial * ∏ i ∈ I, 2 ^ (i + 1)) =
      ∑ I ∈ T.powerset, (3 : ℕ).ascFactorial I.card * ∏ i ∈ I, 2 ^ (i + 1)) :
    (S.card : ZMod 3) =
      (∑ i ∈ S, (2 : ZMod 3) ^ (i + 1)) ^ 2 + ∑ i ∈ S, (2 : ZMod 3) ^ (i + 1) := by
  let total (b : ℕ) (R : Finset ℕ) : ℕ :=
    ∑ I ∈ R.powerset, b.ascFactorial I.card * ∏ i ∈ I, 2 ^ (i + 1)
  have total_insert (b i : ℕ) (R : Finset ℕ) (hi : i ∉ R) :
      total b (insert i R) = total b R + b * 2 ^ (i + 1) * total (b + 1) R := by
    simp only [total, Finset.sum_powerset_insert hi, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro I hI
    have hiI : i ∉ I := fun hmem => hi (Finset.mem_powerset.mp hI hmem)
    rw [Finset.card_insert_of_notMem hiI, Finset.prod_insert hiI,
      Nat.ascFactorial_succ, ← Nat.succ_ascFactorial]
    ring
  let U (R : Finset ℕ) : ZMod 3 := ∑ i ∈ R, 2 ^ (i + 1)
  have residues (R : Finset ℕ) :
      (total 3 R : ZMod 3) = 1 ∧
      (total 2 R : ZMod 3) = 1 + 2 * U R ∧
      (total 1 R : ZMod 3) = 1 + U R + U R ^ 2 - R.card := by
    induction R using Finset.induction_on with
    | empty => simp [total, U]
    | @insert i R hi ih =>
        obtain ⟨h3, h2, h1⟩ := ih
        have hU : U (insert i R) = 2 ^ (i + 1) + U R := by
          simp [U, Finset.sum_insert hi]
        refine ⟨?_, ?_, ?_⟩
        · rw [total_insert 3 i R hi]
          push_cast
          rw [show (3 : ZMod 3) = 0 by decide, h3, zero_mul, zero_mul, add_zero]
        · rw [total_insert 2 i R hi, hU]
          push_cast
          rw [h2, h3]
          ring
        · have hsq : ((2 : ZMod 3) ^ (i + 1)) ^ 2 = 1 := by
            rw [← pow_mul, Nat.mul_comm, pow_mul, show (2 : ZMod 3) ^ 2 = 1 by decide,
              one_pow]
          rw [total_insert 1 i R hi, hU, Finset.card_insert_of_notMem hi]
          push_cast
          rw [h1, h2]
          linear_combination -hsq
  have ht : total 1 S = total 3 T := by simpa [total, Nat.one_ascFactorial] using h
  have hm := congrArg (fun n : ℕ => (n : ZMod 3)) ht
  rw [(residues S).2.2, (residues T).1] at hm
  change (S.card : ZMod 3) = U S ^ 2 + U S
  linear_combination -hm

/-- A collision forces the first cardinality to be 0 or 2 modulo 3. -/
theorem card_mod_three_ne_one (S T : Finset ℕ)
    (h : (∑ I ∈ S.powerset, I.card.factorial * ∏ i ∈ I, 2 ^ (i + 1)) =
      ∑ I ∈ T.powerset, (3 : ℕ).ascFactorial I.card * ∏ i ∈ I, 2 ^ (i + 1)) :
    S.card % 3 ≠ 1 := by
  have hm := card_mod_three S T h
  intro hc
  have hc' : (S.card : ZMod 3) = 1 :=
    (ZMod.natCast_eq_natCast_iff' S.card 1 3).2 (by simpa using hc)
  rw [hc'] at hm
  exact (show ∀ x : ZMod 3, x ^ 2 + x ≠ 1 by decide) _ hm.symm

end Residues

namespace Pairs

theorem orderedPair {S : Finset ℕ} (hS : S.card = 2) :
    ∃ a b : ℕ, a < b ∧ S = {a, b} := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hS
  rcases lt_or_gt_of_ne hab with hab | hba
  · exact ⟨a, b, hab, rfl⟩
  · exact ⟨b, a, hba, Finset.pair_comm _ _⟩

theorem pairSum (m a b : ℕ) (hab : a ≠ b) :
    (∑ I ∈ ({a, b} : Finset ℕ).powerset,
      m.ascFactorial I.card * ∏ i ∈ I, 2 ^ (i + 1)) =
    1 + m * 2 ^ (a + 1) + m * 2 ^ (b + 1) +
      (m + 1) * m * (2 ^ (a + 1) * 2 ^ (b + 1)) := by
  rw [Finset.sum_powerset_insert (show a ∉ ({b} : Finset ℕ) by simpa using hab)]
  rw [show ({b} : Finset ℕ) = insert b ∅ by simp]
  simp only [Finset.sum_powerset_insert (show b ∉ (∅ : Finset ℕ) by simp),
    Finset.powerset_empty, Finset.sum_singleton]
  simp [hab, Nat.ascFactorial_succ]
  ring

private theorem factorizationTwo (k u : ℕ) (hu : u % 2 = 1) :
    ((2 : ℕ) ^ k * u).factorization 2 = k := by
  rw [Nat.factorization_mul (by positivity) (by omega), Finsupp.add_apply,
    Nat.factorization_pow_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ 2 ∣ u by omega), add_zero]

private theorem pairValuesNe (a b c d : ℕ) (hab : a < b) (hcd : c < d) :
    1 + 2 ^ (a + 1) + (1 + 2 * 2 ^ (a + 1)) * 2 ^ (b + 1) ≠
    1 + 3 * 2 ^ (c + 1) + (3 + 12 * 2 ^ (c + 1)) * 2 ^ (d + 1) := by
  intro he
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hab)
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hcd)
  have splitPower (i j : ℕ) : (2 : ℕ) ^ (i + 1 + j + 1) = 2 ^ (i + 1) * 2 * 2 ^ j := by
    rw [show i + 1 + j + 1 = (i + 1 + 1) + j by omega, pow_add, pow_succ]
  rw [splitPower, splitPower] at he
  have factor :
      2 ^ (a + 1) * (1 + 2 * ((1 + 2 * 2 ^ (a + 1)) * 2 ^ u)) =
      2 ^ (c + 1) * (3 + 2 * ((3 + 12 * 2 ^ (c + 1)) * 2 ^ v)) := by
    calc
      _ = 2 ^ (a + 1) + (1 + 2 * 2 ^ (a + 1)) * (2 ^ (a + 1) * 2 * 2 ^ u) := by ring
      _ = 3 * 2 ^ (c + 1) + (3 + 12 * 2 ^ (c + 1)) * (2 ^ (c + 1) * 2 * 2 ^ v) := by
        omega
      _ = _ := by ring
  have hmin : a = c := by
    have hv := congrArg (fun n : ℕ => n.factorization 2) factor
    rw [factorizationTwo _ _ (by omega), factorizationTwo _ _ (by omega)] at hv
    omega
  subst c
  let x : ℕ := 2 ^ (a + 1)
  have hx : 0 < x := by dsimp [x]; positivity
  have hxe : x % 2 = 0 := by simp [x, pow_succ]
  change x * (1 + 2 * ((1 + 2 * x) * 2 ^ u)) =
    x * (3 + 2 * ((3 + 12 * x) * 2 ^ v)) at factor
  have hcancel := mul_left_cancel₀ hx.ne' factor
  have reduced : (1 + 2 * x) * 2 ^ u = 1 + (3 + 12 * x) * 2 ^ v := by omega
  cases v with
  | zero =>
      simp only [pow_zero, mul_one] at reduced
      have hpower : 2 ^ u * (1 + 2 * x) = 2 ^ 2 * (1 + 3 * x) := by
        rw [mul_comm (2 ^ u)]
        norm_num
        omega
      have hv := congrArg (fun n : ℕ => n.factorization 2) hpower
      rw [factorizationTwo _ _ (by omega), factorizationTwo _ _ (by omega)] at hv
      subst u
      norm_num at reduced
      omega
  | succ v =>
      cases u with
      | zero =>
          simp only [pow_zero, mul_one] at reduced
          have hlarge : 3 + 12 * x ≤ (3 + 12 * x) * 2 ^ (v + 1) := by
            exact Nat.le_mul_of_pos_right _ (by positivity)
          omega
      | succ u =>
          rw [pow_succ, pow_succ, ← mul_assoc, ← mul_assoc] at reduced
          omega

/-- The two weighted powerset sums differ when both supports have exactly two elements. -/
theorem pairNoncollision (S T : Finset ℕ) (hS : S.card = 2) (hT : T.card = 2) :
    (∑ I ∈ S.powerset, I.card.factorial * ∏ i ∈ I, 2 ^ (i + 1)) ≠
    ∑ I ∈ T.powerset, (3 : ℕ).ascFactorial I.card * ∏ i ∈ I, 2 ^ (i + 1) := by
  obtain ⟨a, b, hab, rfl⟩ := orderedPair hS
  obtain ⟨c, d, hcd, rfl⟩ := orderedPair hT
  simp only [← Nat.one_ascFactorial, pairSum _ _ _ hab.ne, pairSum _ _ _ hcd.ne]
  convert pairValuesNe a b c d hab hcd using 1 <;> ring

end Pairs

namespace ClosePair

/-- An arbitrary ordinary support cannot collide with an exceptional pair in the stated range. -/
theorem closePairNoncollision (S : Finset ℕ) (c d : ℕ) (hcd : c < d)
    (hbound : d ≤ 3 * c + 4) :
    (∑ I ∈ S.powerset, I.card.factorial * ∏ i ∈ I, 2 ^ (i + 1)) ≠
    ∑ I ∈ ({c, d} : Finset ℕ).powerset, (3 : ℕ).ascFactorial I.card * ∏ i ∈ I, 2 ^ (i + 1) := by
  let W (m : ℕ) (S : Finset ℕ) : ℕ :=
    ∑ I ∈ S.powerset, m.ascFactorial I.card * ∏ i ∈ I, 2 ^ (i + 1)
  have rowEmpty (m : ℕ) : W m (∅ : Finset ℕ) = 1 := by
    simp [W]

  have rowInsert (m : ℕ) {i : ℕ} {S : Finset ℕ} (hi : i ∉ S) :
      W m (insert i S) = W m S + m * 2 ^ (i + 1) * W (m + 1) S := by
    simp only [W, Finset.sum_powerset_insert hi, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro I hI
    have hiI : i ∉ I := fun h => hi (Finset.mem_powerset.mp hI h)
    rw [Finset.card_insert_of_notMem hiI, Finset.prod_insert hiI,
      Nat.ascFactorial_succ, ← Nat.succ_ascFactorial]
    ring

  have rowSingleton (m i : ℕ) : W m ({i} : Finset ℕ) = 1 + m * 2 ^ (i + 1) := by
    rw [show ({i} : Finset ℕ) = insert i ∅ by simp, rowInsert m (by simp), rowEmpty, rowEmpty,
      mul_one]

  have rowPair (m a b : ℕ) (hab : a ≠ b) :
      W m ({a, b} : Finset ℕ) =
        1 + m * 2 ^ (a + 1) + m * 2 ^ (b + 1) +
          (m + 1) * m * (2 ^ (a + 1) * 2 ^ (b + 1)) := by
    rw [rowInsert m (show a ∉ ({b} : Finset ℕ) by simpa using hab), rowSingleton, rowSingleton]
    ring

  have rowUnionAbove (m k : ℕ) (P R : Finset ℕ) (hdis : Disjoint P R)
      (habove : ∀ i ∈ R, k ≤ i) :
      ∃ n : ℕ, W m (P ∪ R) = W m P + 2 ^ (k + 1) * n := by
    induction R using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert i R hi ih =>
        have hiP : i ∉ P := Finset.disjoint_left.mp hdis.symm (Finset.mem_insert_self _ _)
        obtain ⟨n, hn⟩ := ih (hdis.mono_right (Finset.subset_insert _ _))
          (fun j hj => habove j (Finset.mem_insert_of_mem hj))
        obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (habove i (Finset.mem_insert_self _ _))
        refine ⟨n + m * 2 ^ j * W (m + 1) (P ∪ R), ?_⟩
        rw [Finset.union_insert, rowInsert m (show i ∉ P ∪ R by simp [hiP, hi]), hn, hj,
          show k + j + 1 = (k + 1) + j by omega, pow_add]
        ring

  have rowAbove (m k : ℕ) {P S : Finset ℕ} (hPS : P ⊆ S)
      (habove : ∀ i ∈ S, i ∉ P → k ≤ i) :
      ∃ n : ℕ, W m S = W m P + 2 ^ (k + 1) * n := by
    obtain ⟨n, hn⟩ := rowUnionAbove m k P (S \ P) Finset.disjoint_sdiff (fun i hi => by
      obtain ⟨hiS, hiP⟩ := Finset.mem_sdiff.mp hi
      exact habove i hiS hiP)
    exact ⟨n, Finset.union_sdiff_of_subset hPS ▸ hn⟩

  have rowOdd (m : ℕ) (P : Finset ℕ) : W m P % 2 = 1 := by
    obtain ⟨n, hn⟩ := rowAbove m 0 (Finset.empty_subset P) (fun i _ _ => Nat.zero_le i)
    rw [rowEmpty m] at hn
    omega

  have leastAddition {P S : Finset ℕ} (hPS : P ⊆ S) (hne : P ≠ S) :
      ∃ i ∈ S, ∃ n : ℕ, W 1 S = W 1 P + 2 ^ (i + 1) * (W 2 P + 2 * n) := by
    have hdiff : (S \ P).Nonempty :=
      Finset.sdiff_nonempty.mpr (fun hSP => hne (Finset.Subset.antisymm hPS hSP))
    let i := (S \ P).min' hdiff
    obtain ⟨hiS, hiP⟩ := Finset.mem_sdiff.mp (Finset.min'_mem (S \ P) hdiff)
    have hAbove : ∀ j ∈ S, j ∉ insert i P → i + 1 ≤ j := by
      intro j hjS hj
      have hjP : j ∉ P := fun hp => hj (Finset.mem_insert_of_mem hp)
      have hne : j ≠ i := fun h => hj (by simp [h])
      have hle : i ≤ j := Finset.min'_le (S \ P) j (Finset.mem_sdiff.mpr ⟨hjS, hjP⟩)
      omega
    obtain ⟨n, hn⟩ := rowAbove 1 (i + 1) (Finset.insert_subset hiS hPS) hAbove
    refine ⟨i, hiS, n, ?_⟩
    rw [hn, rowInsert 1 hiP, pow_succ' 2 (i + 1)]
    ring

  have factorizationTwo (k u : ℕ) (hu : u % 2 = 1) :
      ((2 : ℕ) ^ k * u).factorization 2 = k := by
    rw [Nat.factorization_mul (by positivity) (by omega), Finsupp.add_apply,
      Nat.factorization_pow_self Nat.prime_two,
      Nat.factorization_eq_zero_of_not_dvd (show ¬ 2 ∣ u by omega), add_zero]

  have forcedAddition {P S : Finset ℕ} (hPS : P ⊆ S) {k u : ℕ}
      (hu : u % 2 = 1) (hrow : W 1 S = W 1 P + 2 ^ (k + 1) * u) :
      k ∈ S ∧ W 2 P ≤ u := by
    have hne : P ≠ S := by
      intro h
      rw [h] at hrow
      have hpos : 0 < (2 : ℕ) ^ (k + 1) * u := Nat.mul_pos (by positivity) (by omega)
      omega
    obtain ⟨i, hi, n, hn⟩ := leastAddition hPS hne
    have hpower := Nat.add_left_cancel (hn.symm.trans hrow)
    have hoi : (W 2 P + 2 * n) % 2 = 1 := by have := rowOdd 2 P; omega
    have hik : i = k := by
      have hv := congrArg (fun t : ℕ => t.factorization 2) hpower
      rw [factorizationTwo _ _ hoi, factorizationTwo _ _ hu] at hv
      omega
    subst i
    have hcancel := mul_left_cancel₀ (by positivity : (2 : ℕ) ^ (k + 1) ≠ 0) hpower
    exact ⟨hi, by omega⟩

  intro he
  simp only [← Nat.one_ascFactorial] at he
  change W 1 S = W 3 ({c, d} : Finset ℕ) at he
  by_cases hadj : d = c + 1
  · subst d
    let x : ℕ := 2 ^ (c + 1)
    have hx : 0 < x := by dsimp [x]; positivity
    have hxe : x % 2 = 0 := by simp [x, pow_succ]
    have h2 : (2 : ℕ) ^ (c + 1 + 1) = 2 * x := by simp [x, pow_succ, mul_comm]
    have h8 : (2 : ℕ) ^ (c + 3 + 1) = 8 * x := by
      rw [show c + 3 + 1 = (c + 1) + 3 by omega, pow_add]
      norm_num [x, mul_comm]
    have h8sq : (2 : ℕ) ^ (2 * c + 4 + 1) = 8 * x * x := by
      rw [show 2 * c + 4 + 1 = (c + 1) + (c + 1) + 3 by omega, pow_add, pow_add]
      norm_num [x]
      ring
    have hvalue : W 1 S = 1 + 9 * x + 24 * x * x := by
      rw [he, rowPair 3 c (c + 1) (by omega), h2]
      change 1 + 3 * x + 3 * (2 * x) + (3 + 1) * 3 * (x * (2 * x)) = _
      ring
    have hfirst : W 1 S = W 1 (∅ : Finset ℕ) + 2 ^ (c + 1) * (9 + 24 * x) := by
      rw [hvalue, rowEmpty]
      change 1 + 9 * x + 24 * x * x = 1 + x * (9 + 24 * x)
      ring
    have hc := (forcedAddition (Finset.empty_subset S) (k := c) (u := 9 + 24 * x)
      (by omega) hfirst).1
    have hsecond : W 1 S = W 1 ({c} : Finset ℕ) + 2 ^ (c + 3 + 1) * (1 + 3 * x) := by
      rw [hvalue, rowSingleton, h8]
      change 1 + 9 * x + 24 * x * x = 1 + 1 * x + 8 * x * (1 + 3 * x)
      ring
    have hc3 := (forcedAddition (Finset.singleton_subset_iff.mpr hc) (k := c + 3) (u := 1 + 3 * x)
      (by omega) hsecond).1
    have hpair : ({c, c + 3} : Finset ℕ) ⊆ S :=
      Finset.insert_subset hc (Finset.singleton_subset_iff.mpr hc3)
    have hthird : W 1 S = W 1 ({c, c + 3} : Finset ℕ) + 2 ^ (2 * c + 4 + 1) * 1 := by
      rw [hvalue, rowPair 1 c (c + 3) (by omega), h8, h8sq]
      change 1 + 9 * x + 24 * x * x =
        1 + 1 * x + 1 * (8 * x) + (1 + 1) * 1 * (x * (8 * x)) + 8 * x * x * 1
      ring
    have hsmall := (forcedAddition hpair (k := 2 * c + 4) (u := 1) (by decide) hthird).2
    rw [rowPair 2 c (c + 3) (by omega), h8] at hsmall
    change 1 + 2 * x + 2 * (8 * x) + (2 + 1) * 2 * (x * (8 * x)) ≤ 1 at hsmall
    omega
  · let x : ℕ := 2 ^ (c + 1)
    let y : ℕ := 2 ^ (d + 1)
    let k : ℕ := 2 * c + 3
    let K : ℕ := 2 ^ (k + 1)
    let B : ℕ := 3 + 12 * x
    let C : ℕ := 1 + 6 * x + 12 * (x * x)
    have hx : 0 < x := by dsimp [x]; positivity
    have hxx : x ≤ x * x := Nat.le_mul_of_pos_right x hx
    have hBC : B < C := by dsimp [B, C]; omega
    have h2x : (2 : ℕ) ^ (c + 1 + 1) = 2 * x := by simp [x, pow_succ, mul_comm]
    have hK : K = 4 * x * x := by
      change (2 : ℕ) ^ (2 * c + 3 + 1) = 4 * x * x
      rw [show 2 * c + 3 + 1 = (c + 1) + (c + 1) + 2 by omega, pow_add, pow_add]
      norm_num [x]
      ring
    have weightStep (i j e : ℕ) (h : j = i + 1 + e) :
        (2 : ℕ) ^ (j + 1) = 2 ^ (i + 1) * (2 * 2 ^ e) := by
      rw [show j + 1 = (i + 1) + (e + 1) by omega, pow_add, pow_succ' 2 e]
    have smallerPower (e : ℕ) (h : e + 1 ≤ c + 1) : 2 * 2 ^ e ≤ x := by
      rw [← pow_succ' 2 e]
      exact Nat.pow_le_pow_right (by decide) h
    obtain ⟨g, hg⟩ := Nat.exists_eq_add_of_le (show c + 2 ≤ d by omega)
    have hy2 : y = 2 ^ (c + 1 + 1) * (2 * 2 ^ g) := weightStep (c + 1) d g hg
    have hyx : y = x * (4 * 2 ^ g) := by rw [hy2, h2x]; ring
    have htotal : W 1 S = 1 + 3 * x + B * y := by
      rw [he, rowPair 3 c d hcd.ne]
      change 1 + 3 * x + 3 * y + (3 + 1) * 3 * (x * y) = _
      dsimp [B]
      ring
    have hfirst : W 1 S = W 1 (∅ : Finset ℕ) + 2 ^ (c + 1) * (3 + 4 * (B * 2 ^ g)) := by
      change W 1 S = W 1 (∅ : Finset ℕ) + x * (3 + 4 * (B * 2 ^ g))
      rw [htotal, rowEmpty, hyx]
      ring
    have hc := (forcedAddition (Finset.empty_subset S) (k := c) (u := 3 + 4 * (B * 2 ^ g))
      (by omega) hfirst).1
    have hsecond : W 1 S = W 1 ({c} : Finset ℕ) +
        2 ^ (c + 1 + 1) * (1 + 2 * (B * 2 ^ g)) := by
      rw [htotal, rowSingleton, hy2, h2x]
      change 1 + 3 * x + B * (2 * x * (2 * 2 ^ g)) =
        1 + 1 * x + 2 * x * (1 + 2 * (B * 2 ^ g))
      ring
    have hc1 := (forcedAddition (Finset.singleton_subset_iff.mpr hc)
      (k := c + 1) (u := 1 + 2 * (B * 2 ^ g)) (by omega) hsecond).1
    have hpair : ({c, c + 1} : Finset ℕ) ⊆ S :=
      Finset.insert_subset hc (Finset.singleton_subset_iff.mpr hc1)
    have hprefix : W 1 ({c, c + 1} : Finset ℕ) = 1 + 3 * x + K := by
      rw [rowPair 1 c (c + 1) (by omega), h2x, hK]
      change 1 + 1 * x + 1 * (2 * x) + (1 + 1) * 1 * (x * (2 * x)) = _
      ring
    have hnext : W 2 ({c, c + 1} : Finset ℕ) = C := by
      rw [rowPair 2 c (c + 1) (by omega), h2x]
      change 1 + 2 * x + 2 * (2 * x) + (2 + 1) * 2 * (x * (2 * x)) = C
      dsimp [C]
      ring
    have contradictionFor (i u : ℕ) (huOdd : u % 2 = 1) (huSmall : u < C)
        (hdecomp : B * y = K + 2 ^ (i + 1) * u) : False := by
      have hrow : W 1 S = W 1 ({c, c + 1} : Finset ℕ) + 2 ^ (i + 1) * u := by
        rw [htotal, hprefix, hdecomp, ← Nat.add_assoc]
      have hlarge := (forcedAddition hpair (k := i) (u := u) huOdd hrow).2
      rw [hnext] at hlarge
      omega
    rcases lt_trichotomy d k with hdk | hdk | hkd
    · obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hdk)
      let q : ℕ := 2 * 2 ^ e
      have hKe : K = y * q := weightStep d k e he
      have heBound : e + 1 ≤ c + 1 := by dsimp [k] at he; omega
      have hqB : q ≤ B := (smallerPower e heBound).trans (by dsimp [B]; omega)
      have hqEven : q % 2 = 0 := by dsimp [q]; omega
      let u := B - q
      have hRel : q + u = B := by dsimp [u]; omega
      have huOdd : u % 2 = 1 := by
        have hBOdd : B % 2 = 1 := by dsimp [B]; omega
        omega
      have huSmall : u < C := by omega
      apply contradictionFor d u huOdd huSmall
      change B * y = K + y * u
      rw [hKe, ← mul_add, hRel, mul_comm]
    · have hyK : y = K := by simp [y, K, hdk]
      have hPow : (2 : ℕ) ^ (k + 1 + 1) = 2 * K := by simp [K, pow_succ, mul_comm]
      apply contradictionFor (k + 1) (1 + 6 * x) (by omega) (by dsimp [C]; omega)
      rw [hyK, hPow]
      dsimp [B]
      ring
    · obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hkd)
      let q : ℕ := 2 * 2 ^ e
      have hye : y = K * q := weightStep k d e he
      have heBound : e + 1 ≤ c + 1 := by dsimp [k] at he; omega
      have hqX : q ≤ x := smallerPower e heBound
      let u := B * q - 1
      have hProduct : B * q = 2 * (B * 2 ^ e) := by dsimp [q]; ring
      have hPositive : 0 < B * q := by dsimp [B, q]; positivity
      have hRel : 1 + u = B * q := by dsimp [u]; omega
      have huOdd : u % 2 = 1 := by omega
      have huSmall : u < C := by
        have hmul : B * x = 3 * x + 12 * (x * x) := by dsimp [B]; ring
        have hle := Nat.mul_le_mul_left B hqX
        rw [hmul] at hle
        dsimp [C]
        omega
      apply contradictionFor k u huOdd huSmall
      change B * y = K + K * u
      rw [hye]
      calc
        B * (K * q) = K * (B * q) := by ring
        _ = K + K * u := by rw [← hRel]; ring

end ClosePair

private theorem ordinary_ne_one {S : Finset ℕ} (hs : S.Nonempty) :
    (∑ I ∈ S.powerset, I.card.factorial * ∏ k ∈ I, 2 ^ (k + 1)) ≠ 1 := by
  obtain ⟨i, hi⟩ := hs
  have hsub : ({i} : Finset ℕ) ∈ S.powerset :=
    Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hi)
  have hbound := Finset.single_le_sum
    (f := fun I : Finset ℕ => I.card.factorial * ∏ k ∈ I, 2 ^ (k + 1))
    (fun _ _ => Nat.zero_le _) hsub
  simp only [Finset.card_singleton, Nat.factorial_one, Finset.prod_singleton, one_mul] at hbound
  have : 0 < (2 : ℕ) ^ i := by positivity
  rw [pow_succ] at hbound
  omega

/-- Two exceptional weights outside the proved range against at least six ordinary weights. -/
def H1 : Prop :=
  ∀ (S : Finset ℕ) (i j : ℕ), Even S.card → 6 ≤ S.card → 3 * i + 4 < j →
    (S.card : ZMod 3) =
      (∑ k ∈ S, (2 : ZMod 3) ^ (k + 1)) ^ 2 + ∑ k ∈ S, (2 : ZMod 3) ^ (k + 1) →
    (∑ I ∈ S.powerset, I.card.factorial * ∏ k ∈ I, 2 ^ (k + 1)) ≠
      1 + 3 * 2 ^ (i + 1) + 3 * 2 ^ (j + 1) + 12 * (2 ^ (i + 1) * 2 ^ (j + 1))

/-- Exceptional supports of size at least four subject to the necessary congruence. -/
def H2 : Prop :=
  ∀ S T : Finset ℕ, Even S.card → Even T.card → S.Nonempty → 4 ≤ T.card →
    (S.card : ZMod 3) =
      (∑ k ∈ S, (2 : ZMod 3) ^ (k + 1)) ^ 2 + ∑ k ∈ S, (2 : ZMod 3) ^ (k + 1) →
    (∑ I ∈ S.powerset, I.card.factorial * ∏ k ∈ I, 2 ^ (k + 1)) ≠
      ∑ I ∈ T.powerset, (3 : ℕ).ascFactorial I.card * ∏ k ∈ I, 2 ^ (k + 1)

theorem main : H1 → H2 → OMA.R_oeis_a359795_R1.H1 := by
  intro hpair hlarge S T hS hT hs heq
  have hm := Residues.card_mod_three S T heq
  have hmod := Residues.card_mod_three_ne_one S T heq
  have ⟨s, hsEven⟩ := hS
  have ⟨t, htEven⟩ := hT
  have hspos := Finset.card_pos.mpr hs
  by_cases ht0 : T.card = 0
  · have hempty := Finset.card_eq_zero.mp ht0
    subst T
    exact ordinary_ne_one hs (by simpa using heq)
  by_cases ht2 : T.card = 2
  · have hS2 : S.card ≠ 2 := fun h => Pairs.pairNoncollision S T h ht2 heq
    obtain ⟨i, j, hij, rfl⟩ := Pairs.orderedPair ht2
    by_cases hclose : j ≤ 3 * i + 4
    · exact ClosePair.closePairNoncollision S i j hij hclose heq
    apply hpair S i j hS (by omega) (by omega) hm
    rw [Pairs.pairSum 3 i j hij.ne] at heq
    simpa using heq
  · exact hlarge S T hS hT hs (by omega) hm heq

end OMA.R_oeis_a359795_R1_H1_R1
