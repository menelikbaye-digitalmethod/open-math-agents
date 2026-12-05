import OMAReductions.R_OeisA182126_conjecture3_R2

namespace OMA.R_OeisA182126_conjecture3_R2_H1_R1

private theorem future_prime_entry (edge : ℕ → ℕ) (inflates : ∀ index, index ≤ edge index) (point : ℕ) :
    ∃ offset, ∃ prime ∈ Finset.Ioc (edge (point + offset)) (edge (point + offset + 1)), Nat.Prime prime := by
  obtain ⟨prime, bigger, primeSpec⟩ := Nat.exists_infinite_primes (edge point + 1)
  have reached : ∃ offset, prime ≤ edge (point + offset) :=
    ⟨prime, (Nat.le_add_left prime point).trans (inflates _)⟩
  have atFirst := Nat.find_spec reached
  have nonzero : Nat.find reached ≠ 0 := by
    intro zero
    simp only [zero, Nat.add_zero] at atFirst
    omega
  obtain ⟨offset, first⟩ := Nat.exists_eq_succ_of_ne_zero nonzero
  have before : ¬ prime ≤ edge (point + offset) := Nat.find_min reached (by omega)
  refine ⟨offset, prime, Finset.mem_Ioc.mpr ⟨by omega, ?_⟩, primeSpec⟩
  simpa only [first, Nat.succ_eq_add_one, Nat.add_assoc] using atFirst

private theorem quiet_step (point oldEdge newEdge : ℕ) (ordered : oldEdge ≤ newEdge)
    (quiet : ∀ power ∈ Finset.Ioc oldEdge newEdge, ¬ IsPrimePow power) :
    (∑ prime ∈ Finset.Ioc (point + 1) newEdge, ArithmeticFunction.vonMangoldt prime) ≤
      ∑ prime ∈ Finset.Ioc point oldEdge, ArithmeticFunction.vonMangoldt prime := by
  calc
    _ = ∑ prime ∈ Finset.Ioc (point + 1) oldEdge, ArithmeticFunction.vonMangoldt prime := by
      symm
      apply Finset.sum_subset
      · intro member inOld
        exact Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp inOld).1, (Finset.mem_Ioc.mp inOld).2.trans ordered⟩
      · intro member inNew notInOld
        apply ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr
        apply quiet member
        simp only [Finset.mem_Ioc] at inNew notInOld ⊢
        omega
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
      intro member inOld
      simp only [Finset.mem_Ioc] at inOld ⊢
      omega

private theorem threshold_mono {point next : ℕ} (positive : 2 ≤ point) (ordered : point ≤ next) :
    Real.log (2 * (point : ℝ)) * (1 + Real.log (Real.log (2 * (point : ℝ)))) ≤
      Real.log (2 * (next : ℝ)) * (1 + Real.log (Real.log (2 * (next : ℝ)))) := by
  have lo : (2 : ℝ) ≤ point := by exact_mod_cast positive
  have hi : (point : ℝ) ≤ next := by exact_mod_cast ordered
  have small := Real.log_le_log (x := (2 : ℝ)^2) (by positivity) (y := 2 * (point : ℝ)) (by norm_num; linarith)
  rw [Real.log_pow] at small
  norm_num at small
  have base : 1 ≤ Real.log (2 * (point : ℝ)) := by linarith [Real.log_two_gt_d9]
  have logs := Real.log_le_log (x := 2 * (point : ℝ)) (by linarith) (y := 2 * (next : ℝ)) (by linarith)
  apply mul_le_mul logs (add_le_add_right (Real.log_le_log (by linarith) logs) 1)
  · linarith [Real.log_nonneg base]
  · linarith

private theorem propagate {good : ℕ → Prop} {cut : ℕ}
    (backward : ∀ point, cut < point → good (point + 1) → good point)
    (point offset : ℕ) (lower : cut < point) (terminal : good (point + offset)) : good point := by
  induction offset generalizing point with
  | zero => simpa using terminal
  | succ offset induction =>
    apply backward point lower
    apply induction (point + 1) (by omega)
    convert terminal using 1 <;> omega

private theorem interval_crossing (advance : ℕ → ℕ) {start point : ℕ} (lower : start ≤ point)
    (steps : ℕ) (past : point < advance^[steps] start) :
    ∃ anchor, anchor ≤ point ∧ point < advance anchor := by
  induction steps with
  | zero => exact ((not_lt_of_ge lower) past).elim
  | succ steps induction =>
    rw [Function.iterate_succ_apply'] at past
    by_cases crossed : point < advance^[steps] start
    · exact induction crossed
    · exact ⟨_, Nat.le_of_not_gt crossed, past⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem certified_endpoint : 65536 < (fun start : ℕ =>
    let prior := Nat.findGreatest (fun value : ℕ => 2 ≤ value ∧ value.minFac = value)
    let last := prior (start + Nat.sqrt (start / 2))
    let third := prior (last - 1)
    let second := prior (third - 1)
    prior (second - 1))^[658] 10000 := by decide +kernel

private theorem four_mass {point first second third last : ℕ} (positive : 0 < point)
    (before : point < first) (firstSecond : first < second) (secondThird : second < third)
    (thirdLast : third < last) (bounded : last ≤ point + Nat.sqrt (point / 2))
    (primeFirst : first.Prime) (primeSecond : second.Prime) (primeThird : third.Prime)
    (primeLast : last.Prime) : 4 * Real.log (point : ℝ) ≤
      ∑ member ∈ Finset.Ioc point (point + Nat.sqrt (point / 2)), ArithmeticFunction.vonMangoldt member := by
  let witnesses : Finset ℕ := {first, second, third, last}
  have subset : witnesses ⊆ Finset.Ioc point (point + Nat.sqrt (point / 2)) := by
    intro member included
    simp only [witnesses, Finset.mem_insert, Finset.mem_singleton] at included
    rw [Finset.mem_Ioc]
    omega
  have size : witnesses.card = 4 := by
    simp [witnesses, firstSecond.ne, secondThird.ne, thirdLast.ne,
      (firstSecond.trans secondThird).ne, ((firstSecond.trans secondThird).trans thirdLast).ne,
      (secondThird.trans thirdLast).ne]
  have primes : ∀ member ∈ witnesses, Nat.Prime member := by
    intro member included
    simp only [witnesses, Finset.mem_insert, Finset.mem_singleton] at included
    rcases included with rfl | rfl | rfl | rfl <;> assumption
  calc
    _ = ∑ _member ∈ witnesses, Real.log (point : ℝ) := by rw [Finset.sum_const, size]; simp
    _ ≤ ∑ member ∈ witnesses, ArithmeticFunction.vonMangoldt member := by
      apply Finset.sum_le_sum
      intro member included
      rw [ArithmeticFunction.vonMangoldt_apply_prime (primes member included)]
      exact Real.log_le_log (by exact_mod_cast positive)
        (by exact_mod_cast (Finset.mem_Ioc.mp (subset included)).1.le)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg subset (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)

private theorem finite_threshold {point : ℕ} (lower : 10000 ≤ point) (upper : point ≤ 65536) :
    Real.log (2 * (point : ℝ)) * (1 + Real.log (Real.log (2 * (point : ℝ)))) < 4 * Real.log (point : ℝ) := by
  have lo : (10000 : ℝ) ≤ point := by exact_mod_cast lower
  have hi : (point : ℝ) ≤ 65536 := by exact_mod_cast upper
  have pointPos : 0 < (point : ℝ) := by linarith
  have logPos : 0 < Real.log (2 * (point : ℝ)) := Real.log_pos (by linarith)
  have logLo := Real.log_le_log (x := (2 : ℝ)^12) (by positivity) (y := (point : ℝ)) (by norm_num; linarith)
  have logHi := Real.log_le_log (x := 2 * (point : ℝ)) (by positivity) (y := (2 : ℝ)^17) (by norm_num; linarith)
  have logTwelve := Real.log_le_log (x := (12 : ℝ)^3) (by positivity) (y := (2 : ℝ)^11) (by norm_num)
  rw [Real.log_pow] at logLo logHi
  rw [Real.log_pow, Real.log_pow] at logTwelve
  norm_num at logLo logHi logTwelve
  have logAbove := Real.log_two_lt_d9
  have outer := Real.log_le_log logPos (y := 12) (by linarith)
  have outerBound : Real.log (Real.log (2 * (point : ℝ))) < 8 / 3 := by linarith
  calc
    _ < Real.log (2 * (point : ℝ)) * (11/3) := mul_lt_mul_of_pos_left (by linarith) logPos
    _ ≤ _ := by rw [Real.log_mul (by norm_num) pointPos.ne']; linarith

theorem finite_window {point : ℕ} (lower : 10000 ≤ point) (upper : point ≤ 65536) :
    Real.log (2 * (point : ℝ)) * (1 + Real.log (Real.log (2 * (point : ℝ)))) <
      ∑ member ∈ Finset.Ioc point (point + Nat.sqrt (point / 2)), ArithmeticFunction.vonMangoldt member := by
  let prior := Nat.findGreatest (fun value : ℕ => 2 ≤ value ∧ value.minFac = value)
  let fourth := fun start : ℕ =>
    let last := prior (start + Nat.sqrt (start / 2))
    let third := prior (last - 1)
    let second := prior (third - 1)
    prior (second - 1)
  have beyond : 65536 < fourth^[658] 10000 := certified_endpoint
  obtain ⟨anchor, before, inside⟩ := interval_crossing fourth lower 658 (upper.trans_lt beyond)
  have spec (cap : ℕ) : prior cap ≤ cap ∧ (prior cap ≠ 0 → (prior cap).Prime) := by
    have facts := (Nat.findGreatest_eq_iff (P := fun value : ℕ => 2 ≤ value ∧ value.minFac = value)
      (k := cap) (m := prior cap)).mp rfl
    exact ⟨facts.1, fun nonzero => Nat.prime_def_minFac.mpr (facts.2.1 nonzero)⟩
  let last := prior (anchor + Nat.sqrt (anchor / 2))
  let third := prior (last - 1)
  let second := prior (third - 1)
  let first := prior (second - 1)
  change point < first at inside
  obtain ⟨lastBound, lastPrime⟩ : last ≤ anchor + Nat.sqrt (anchor / 2) ∧ (last ≠ 0 → last.Prime) := spec _
  obtain ⟨thirdBound, thirdPrime⟩ : third ≤ last - 1 ∧ (third ≠ 0 → third.Prime) := spec _
  obtain ⟨secondBound, secondPrime⟩ : second ≤ third - 1 ∧ (second ≠ 0 → second.Prime) := spec _
  obtain ⟨firstBound, firstPrime⟩ : first ≤ second - 1 ∧ (first ≠ 0 → first.Prime) := spec _
  have edgeBound := Nat.add_le_add before (Nat.sqrt_le_sqrt (Nat.div_le_div_right (c := 2) before))
  exact (finite_threshold lower upper).trans_le (four_mass (by omega) inside (by omega) (by omega)
    (by omega) (lastBound.trans edgeBound) (firstPrime (by omega)) (secondPrime (by omega))
    (thirdPrime (by omega)) (lastPrime (by omega)))

def H1 : Prop := ∀ point : ℕ, 65536 < point →
    (∃ prime ∈ Finset.Ioc (point + Nat.sqrt (point / 2)) (point + 1 + Nat.sqrt ((point + 1) / 2)), Nat.Prime prime) →
    Real.log (2 * (point : ℝ)) * (1 + Real.log (Real.log (2 * (point : ℝ)))) <
      ∑ prime ∈ Finset.Ioc point (point + Nat.sqrt (point / 2)), ArithmeticFunction.vonMangoldt prime

def H2 : Prop := ∀ point : ℕ, 65536 < point →
    (∃ power ∈ Finset.Ioc (point + Nat.sqrt (point / 2)) (point + 1 + Nat.sqrt ((point + 1) / 2)), IsPrimePow power) →
    (∀ prime ∈ Finset.Ioc (point + Nat.sqrt (point / 2)) (point + 1 + Nat.sqrt ((point + 1) / 2)), ¬ Nat.Prime prime) →
    Real.log (2 * (point : ℝ)) * (1 + Real.log (Real.log (2 * (point : ℝ)))) <
      ∑ prime ∈ Finset.Ioc point (point + Nat.sqrt (point / 2)), ArithmeticFunction.vonMangoldt prime

theorem main : H1 → H2 → OMA.R_OeisA182126_conjecture3_R2.H1 := by
  intro primeCase powerCase point lower
  by_cases finite : point ≤ 65536
  · exact finite_window lower finite
  have above : 65536 < point := by omega
  let edge := fun index : ℕ => index + Nat.sqrt (index / 2)
  let good := fun index : ℕ => Real.log (2 * (index : ℝ)) * (1 + Real.log (Real.log (2 * (index : ℝ)))) <
    ∑ member ∈ Finset.Ioc index (edge index), ArithmeticFunction.vonMangoldt member
  have backward (index : ℕ) (large : 65536 < index) (nextGood : good (index + 1)) : good index := by
    by_cases prime : ∃ member ∈ Finset.Ioc (edge index) (edge (index + 1)), Nat.Prime member
    · exact primeCase index large prime
    by_cases power : ∃ member ∈ Finset.Ioc (edge index) (edge (index + 1)), IsPrimePow member
    · exact powerCase index large power (fun member included isPrime => prime ⟨member, included, isPrime⟩)
    have ordered : edge index ≤ edge (index + 1) :=
      Nat.add_le_add (Nat.le_succ index) (Nat.sqrt_le_sqrt (Nat.div_le_div_right (Nat.le_succ index)))
    exact (threshold_mono (point := index) (next := index + 1) (by omega) (Nat.le_succ index)).trans_lt
      (nextGood.trans_le (quiet_step index _ _ ordered (fun member included isPower => power ⟨member, included, isPower⟩)))
  obtain ⟨offset, entered⟩ := future_prime_entry edge (fun index => Nat.le_add_right index _) point
  exact propagate (good := good) backward point offset above (primeCase (point + offset) (by omega) entered)

end OMA.R_OeisA182126_conjecture3_R2_H1_R1
