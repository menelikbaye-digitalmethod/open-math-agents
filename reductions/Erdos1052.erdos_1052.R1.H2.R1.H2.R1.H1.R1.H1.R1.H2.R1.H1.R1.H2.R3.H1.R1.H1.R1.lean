import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R3_H1_R1

-- Credit: @LordMike
-- Port of reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R2.H1.R1.H1.R1.lean by its author onto the identical hypothesis statement Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R3.H1.R1.H1.

/-!
# Terminal primes in the 19423 branch

The four unused small simple primes can each divide at most one terminal's
successor. Every other terminal is a Mersenne prime or has a repeated
prime divisor in its successor.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R3_H1_R1_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
open scoped Classical

/-- Bound the terminal primes whose successor is a power of two. -/
def H1 : Prop := ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → ¬ 16381 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 41348 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423) →
    let extra := fun q : ℕ => 19423 < q ∧ q.Prime ∧ q ∣ n ∧ ¬ q ^ 2 ∣ n
    (∀ q, extra q → 126943 ≤ q) →
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p^2 ∣ n)
    let Q := P.filter (fun q => 19423 < q)
    let terminals := Q.filter (fun q => ∀ r ∈ Q, ¬ r ∣ q+1)
    (terminals.filter (fun q => ∃ k : ℕ, q + 1 = 2 ^ k)).card ≤ B

/-- Bound the terminal primes whose successor has a repeated prime divisor. -/
def H2 : Prop := ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → ¬ 16381 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 41348 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423) →
    let extra := fun q : ℕ => 19423 < q ∧ q.Prime ∧ q ∣ n ∧ ¬ q ^ 2 ∣ n
    (∀ q, extra q → 126943 ≤ q) →
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p^2 ∣ n)
    let Q := P.filter (fun q => 19423 < q)
    let terminals := Q.filter (fun q => ∀ r ∈ Q, ¬ r ∣ q+1)
    (terminals.filter (fun q => ∃ z ∈ S, z ∣ q + 1)).card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R3_H1_R1.H1 := by
  classical
  rintro ⟨BM, hM⟩ ⟨BS, hSterm⟩
  refine ⟨BM + BS + 4, ?_⟩
  intro n hn hns S hS hadm hprod h4 h3 h5 h7 h19 hres h16 h64 h31 h223 h607 h3967 h48
    hthin hmin h8191 h7933 h16381 h19423 hsmall extra hfloor
  specialize hM n hn hns S hS hadm hprod h4 h3 h5 h7 h19 hres h16 h64 h31 h223 h607
    h3967 h48 hthin hmin h8191 h7933 h16381 h19423 hsmall hfloor
  specialize hSterm n hn hns S hS hadm hprod h4 h3 h5 h7 h19 hres h16 h64 h31 h223 h607
    h3967 h48 hthin hmin h8191 h7933 h16381 h19423 hsmall hfloor
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p^2 ∣ n)
  let Q := P.filter (fun q => 19423 < q)
  let T := Q.filter (fun q => ∀ r ∈ Q, ¬ r ∣ q+1)
  let isM := fun q : ℕ => ∃ k : ℕ, q + 1 = 2 ^ k
  let hasRepeat := fun q : ℕ => ∃ z ∈ S, z ∣ q + 1
  let M := T.filter isM
  let R := T.filter hasRepeat
  let L := T.filter (fun q => ¬ isM q ∧ ¬ hasRepeat q)
  let core : Finset ℕ := {3,5,7,19,31,223,607,3967,8191,19423}
  let unused : Finset ℕ := {223,3967,8191,19423}
  change T.card ≤ BM + BS + 4
  change M.card ≤ BM at hM
  change R.card ≤ BS at hSterm
  have hm2 : 2 ∣ n := dvd_of_one_le_padicValNat (le_trans (by norm_num) h48)
  obtain ⟨K, K', P₀, hP₀, hK, _, _, E, mem⟩ := setup7 hn hS hm2
  obtain ⟨closure, _, unique, _, _, _, _, _⟩ := facts hP₀ hK E
  have cdata : ∀ r ∈ core, Nat.Prime r ∧ r ≠ 2 ∧ r < 25000 := by
    intro r hr
    simp only [core, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  have coreSub : core ⊆ P₀ := by
    intro r hr
    obtain ⟨rp, r2, rl⟩ := cdata r hr
    refine (mem r).mpr ⟨rp, r2, ?_, fun hs => (not_le.mpr rl) (hmin r hs)⟩
    simp only [core, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  have coreMax : ∀ r ∈ core, r ≤ 19423 := by
    intro r hr
    simp only [core, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  have inP₀ {q : ℕ} (hq : q ∈ Q) : q ∈ P₀ := by
    obtain ⟨herr, hsqr⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hq).1
    obtain ⟨h2, hpf⟩ := Finset.mem_erase.mp herr
    exact (mem q).mpr ⟨Nat.prime_of_mem_primeFactors hpf, h2, Nat.dvd_of_mem_primeFactors hpf,
      fun hs => hsqr ((hS q).mp hs).2.2⟩
  have charge (q : ℕ) (hq : q ∈ L) : ∃ r ∈ unused, r ∣ q+1 := by
    obtain ⟨hqT, hNoM, hNoR⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqQ, terminal⟩ := Finset.mem_filter.mp hqT
    have hqLarge := (Finset.mem_filter.mp hqQ).2
    obtain ⟨r, rp, r2, rd⟩ : ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ∣ q+1 := by
      by_contra h
      apply hNoM
      refine ⟨(q+1).primeFactorsList.length, Nat.eq_prime_pow_of_unique_prime_dvd (Nat.succ_ne_zero q) ?_⟩
      intro d dp dd
      by_contra d2
      exact h ⟨d, dp, d2, dd⟩
    have rS : r ∉ S := fun hr => hNoR ⟨r, hr, rd⟩
    have rP₀ := closure r rp r2 rS q (inP₀ hqQ) rd
    have rn := ((mem r).mp rP₀).2.2.1
    have rSquare : ¬ r ^ 2 ∣ n := fun hs => rS ((hS r).mpr ⟨rp, r2, hs⟩)
    have rSmall : r ≤ 19423 := by
      by_contra h
      have rQ : r ∈ Q := Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨r2, rp.mem_primeFactors rn hn.2.ne'⟩, rSquare⟩,
          Nat.lt_of_not_ge h⟩
      exact terminal r rQ rd
    have rCore : r ∈ core := by
      have rBelow : r < 41348 := lt_of_le_of_lt rSmall (by decide)
      have eq := (hsmall r rp rn rSquare rBelow).resolve_left r2
      simpa only [core, Finset.mem_insert, Finset.mem_singleton] using eq
    have exhausted (t : ℕ) (ht : t ∈ core) (hd : r ∣ t+1) : False := by
      have eq := unique r rp r2 rS q (inP₀ hqQ) t (coreSub ht) rd hd
      exact (ne_of_gt (lt_of_le_of_lt (coreMax t ht) hqLarge)) eq
    refine ⟨r, ?_, rd⟩
    simp only [core, Finset.mem_insert, Finset.mem_singleton] at rCore
    rcases rCore with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (exhausted 5 (by decide) (by decide)).elim
    · exact (exhausted 19 (by decide) (by decide)).elim
    · exact (exhausted 223 (by decide) (by decide)).elim
    · exact (exhausted 607 (by decide) (by decide)).elim
    · exact (exhausted 3967 (by decide) (by decide)).elim
    · decide
    · exact (exhausted 19423 (by decide) (by decide)).elim
    · decide
    · decide
    · decide
  let pick (q : ℕ) := if hq : q ∈ L then (charge q hq).choose else 0
  have pickSpec {q : ℕ} (hq : q ∈ L) : pick q ∈ unused ∧ pick q ∣ q+1 := by
    simpa only [pick, dif_pos hq] using (charge q hq).choose_spec
  have unusedData : ∀ r ∈ unused, Nat.Prime r ∧ r ≠ 2 ∧ r < 25000 := by
    intro r hr
    simp only [unused, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl|rfl|rfl|rfl <;> norm_num
  have lbound : L.card ≤ 4 := by
    have cardUnused : unused.card = 4 := by decide
    rw [← cardUnused]
    refine Finset.card_le_card_of_injOn pick (fun _ hq => (pickSpec hq).1) ?_
    intro q hq t ht eq
    have qQ := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    have tQ := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1
    obtain ⟨rp, r2, rl⟩ := unusedData (pick q) (pickSpec hq).1
    have td : pick q ∣ t+1 := by
      rw [eq]
      exact (pickSpec ht).2
    exact unique (pick q) rp r2 (fun hs => (not_le.mpr rl) (hmin _ hs))
      q (inP₀ qQ) t (inP₀ tQ) (pickSpec hq).2 td
  have covered : T ⊆ M ∪ (R ∪ L) := by
    intro q hq
    by_cases hm : isM q
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hq, hm⟩))
    by_cases hr : hasRepeat q
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hq, hr⟩))))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hq, hm, hr⟩))))
  calc
    T.card ≤ (M ∪ (R ∪ L)).card := Finset.card_le_card covered
    _ ≤ M.card + (R ∪ L).card := Finset.card_union_le _ _
    _ ≤ M.card + (R.card + L.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
    _ ≤ BM + BS + 4 := by
      rw [← Nat.add_assoc]
      exact Nat.add_le_add (Nat.add_le_add hM hSterm) lbound

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R3_H1_R1_H1_R1
