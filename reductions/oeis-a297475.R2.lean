import OMAStatements.S_oeis_a297475

namespace OMA.R_oeis_a297475_R2

open Finset OMA.S_oeis_a297475

def H1 : Prop := ∀ target root : ℕ, 8 ∣ target → Odd root → root.totient = target →
  (∀ value : ℕ, Odd value → value.totient = target → value = root) →
  (∀ core : ℕ, 0 < core → (4 * core).totient = target → root ≤ 4 * core ∧ 4 * core ≤ 2 * root) →
  let inner := (Icc 1 (root / 2)).filter fun core => (4 * core).totient = target
  inner.card = 0 ∨ Odd inner.card

def H2 : Prop := ∀ target root : ℕ, 8 ∣ target → Odd root → root.totient = target → 5 ∣ root →
  (∀ value : ℕ, Odd value → value.totient = target → value = root) →
  (∀ core : ℕ, 0 < core → (4 * core).totient = target → root ≤ 4 * core ∧ 4 * core ≤ 2 * root) →
  let inner := (Icc 1 (root / 2)).filter fun core => (4 * core).totient = target
  inner.Nonempty → inner.card % 4 = 3

-- uses note #577047
theorem endpoints {target : ℕ} (qualifies : InSeq target) :
    let root := sInf (S target)
    Odd root ∧ root.totient = target ∧ sSup (S target) = 2 * root ∧
    (∀ value : ℕ, Odd value → value.totient = target → value = root) ∧
    (∀ core : ℕ, 0 < core → (4 * core).totient = target → root ≤ 4 * core ∧ 4 * core ≤ 2 * root) := by
  obtain ⟨size, divisibility⟩ := qualifies
  obtain ⟨_, finite⟩ := Set.one_lt_ncard_iff_nontrivial_and_finite.mp size
  have nonempty := Set.nonempty_of_ncard_ne_zero (show (S target).ncard ≠ 0 by omega)
  have first := Nat.sInf_mem nonempty
  have last := Nat.sSup_mem nonempty finite.bddAbove
  obtain ⟨other, member, distinct⟩ := Set.exists_ne_of_one_lt_ncard size (sInf (S target))
  have lt : sInf (S target) < sSup (S target) :=
    lt_of_lt_of_le (lt_of_le_of_ne (Nat.sInf_le member) distinct.symm) (le_csSup finite.bddAbove member)
  have eqPhi := first.2.trans last.2.symm
  have bound := (Nat.eq_or_eq_of_totient_eq_totient divisibility eqPhi).resolve_left lt.ne
  have oddRoot : Odd (sInf (S target)) := by
    rcases Nat.even_or_odd (sInf (S target)) with evenRoot | oddRoot
    · exact (lt.ne (evenRoot.eq_of_totient_eq_totient divisibility eqPhi)).elim
    · exact oddRoot
  refine ⟨oddRoot, first.2, bound.symm, ?_, ?_⟩
  · intro value oddValue targetValue
    have low := Nat.sInf_le (show value ∈ S target from ⟨oddValue.pos, targetValue⟩)
    have high := le_csSup finite.bddAbove (show 2 * value ∈ S target from
      ⟨by have := oddValue.pos; omega, (Nat.totient_two_mul_of_odd oddValue).trans targetValue⟩)
    omega
  · intro core positive phi
    have present : 4 * core ∈ S target := ⟨by omega, phi⟩
    exact ⟨Nat.sInf_le present, (le_csSup finite.bddAbove present).trans_eq bound.symm⟩

theorem fiber_count {target root : ℕ} (oddRoot : Odd root) (rootPhi : root.totient = target)
    (unique : ∀ value : ℕ, Odd value → value.totient = target → value = root)
    (bounds : ∀ core : ℕ, 0 < core → (4 * core).totient = target → root ≤ 4 * core ∧ 4 * core ≤ 2 * root) :
    (S target).ncard = ((Icc 1 (root / 2)).filter fun core => (4 * core).totient = target).card + 2 := by
  let inner := (Icc 1 (root / 2)).filter fun core => (4 * core).totient = target
  let multiples := inner.image fun core => 4 * core
  have rootPos := oddRoot.pos
  have form : S target = ((insert root (insert (2 * root) multiples)) : Finset ℕ) := by
    ext value
    change (0 < value ∧ value.totient = target) ↔ value ∈ insert root (insert (2 * root) multiples)
    simp only [mem_insert, multiples, mem_image]
    constructor
    · rintro ⟨positive, phi⟩
      rcases Nat.even_or_odd value with even | odd
      · obtain ⟨half, eqHalf⟩ := even
        have double : value = 2 * half := by omega
        rcases Nat.even_or_odd half with evenHalf | oddHalf
        · obtain ⟨core, eqCore⟩ := evenHalf
          have four : 4 * core = value := by omega
          have corePhi : (4 * core).totient = target := four ▸ phi
          have high := (bounds core (by omega) corePhi).2
          exact .inr (.inr ⟨core, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, corePhi⟩, four⟩)
        · have halfPhi : half.totient = target := by rwa [double, Nat.totient_two_mul_of_odd oddHalf] at phi
          have same := unique half oddHalf halfPhi
          exact .inr (.inl (by omega))
      · exact .inl (unique value odd phi)
    · rintro (rfl | rfl | ⟨core, member, rfl⟩)
      · exact ⟨rootPos, rootPhi⟩
      · exact ⟨by omega, (Nat.totient_two_mul_of_odd oddRoot).trans rootPhi⟩
      · obtain ⟨rangeMem, corePhi⟩ := mem_filter.mp member
        have low := (mem_Icc.mp rangeMem).1
        exact ⟨by omega, corePhi⟩
  obtain ⟨halfRoot, oddEq⟩ := oddRoot
  have firstOutside : root ∉ insert (2 * root) multiples := by
    simp only [mem_insert, multiples, mem_image, not_or]
    exact ⟨by omega, by rintro ⟨core, _, eq⟩; omega⟩
  have lastOutside : 2 * root ∉ multiples := by
    intro member
    obtain ⟨core, _, eq⟩ := mem_image.mp member
    omega
  rw [form, Set.ncard_coe_finset, card_insert_of_notMem firstOutside, card_insert_of_notMem lastOutside]
  have count := card_image_of_injective inner (show Function.Injective (fun core : ℕ => 4 * core) by
    intro left right eq; change 4 * left = 4 * right at eq; omega)
  change multiples.card + 1 + 1 = inner.card + 2
  rw [show multiples.card = inner.card from count]

theorem small_target_exclusions {target root : ℕ}
    (unique : ∀ value : ℕ, Odd value → value.totient = target → value = root)
    (bounds : ∀ core : ℕ, 0 < core → (4 * core).totient = target → root ≤ 4 * core ∧ 4 * core ≤ 2 * root) :
    target ≠ 4 ∧ target ≠ 12 := by
  constructor
  · rintro rfl
    have small := unique 5 (by decide) (by decide)
    have far := (bounds 3 (by decide) (by decide)).2
    omega
  · rintro rfl
    have first := unique 13 (by decide) (by decide)
    have second := unique 21 (by decide) (by decide)
    omega

theorem odd_inner_core {target core : ℕ} (notEight : ¬ 8 ∣ target) (notFour : target ≠ 4)
    (phi : (4 * core).totient = target) : Odd core := by
  rcases Nat.even_or_odd core with even | odd
  · obtain ⟨half, halfEq⟩ := even
    have shape : 4 * core = 8 * half := by omega
    rcases Nat.even_or_odd half with evenHalf | oddHalf
    · obtain ⟨quarter, quarterEq⟩ := evenHalf
      have hd := Nat.totient_dvd_of_dvd (show 16 ∣ 4 * core from ⟨quarter, by omega⟩)
      rw [phi, show Nat.totient 16 = 8 by decide] at hd
      exact (notEight hd).elim
    · have cop : (8 : ℕ).Coprime half := oddHalf.coprime_two_left.pow_left 3
      rw [shape, Nat.totient_mul cop, show Nat.totient 8 = 4 by decide] at phi
      by_cases big : 2 < half
      · obtain ⟨part, evenPhi⟩ := Nat.totient_even big
        exact (notEight ⟨part, by omega⟩).elim
      · obtain ⟨part, halfOdd⟩ := oddHalf
        have eqOne : half = 1 := by omega
        rw [eqOne, Nat.totient_one, mul_one] at phi
        exact (notFour phi.symm).elim
  · exact odd

theorem power_of_three {core : ℕ} (oddCore : Odd core) (three : 3 ∣ core) (limited : ¬ 4 ∣ core.totient) :
    ∃ exponent : ℕ, core = 3 ^ (exponent + 1) := by
  obtain ⟨exponent, rest, free, shape⟩ := Nat.exists_eq_pow_mul_and_not_dvd oddCore.pos.ne' 3 (by decide)
  cases exponent with
  | zero => simp only [pow_zero, one_mul] at shape; exact (free (shape ▸ three)).elim
  | succ exponent =>
    refine ⟨exponent, ?_⟩
    have restOdd : Odd rest := (Nat.odd_mul.mp (shape ▸ oddCore)).2
    by_cases unit : rest = 1
    · simpa [unit] using shape
    · have big : 2 < rest := by obtain ⟨half, eq⟩ := restOdd; omega
      obtain ⟨halfPhi, evenPhi⟩ := Nat.totient_even big
      have cop := (Nat.prime_three.coprime_iff_not_dvd.mpr free).pow_left (exponent + 1)
      apply (limited ?_).elim
      refine ⟨3 ^ exponent * halfPhi, ?_⟩
      rw [shape, Nat.totient_mul cop, Nat.totient_prime_pow_succ Nat.prime_three, evenPhi]
      ring

theorem inner_classification {target root core : ℕ} (notEight : ¬ 8 ∣ target)
    (excluded : target ≠ 4 ∧ target ≠ 12)
    (unique : ∀ value : ℕ, Odd value → value.totient = target → value = root)
    (phi : (4 * core).totient = target) :
    ¬ 5 ∣ root ∧ ((¬ 9 ∣ root ∧ root = 3 * core) ∨ (9 ∣ root ∧ 4 * core = 3 * target)) := by
  have oddCore := odd_inner_core notEight excluded.1 phi
  have copFour : (4 : ℕ).Coprime core := oddCore.coprime_two_left.pow_left 2
  rw [Nat.totient_mul copFour, show Nat.totient 4 = 2 by decide] at phi
  have limited : ¬ 4 ∣ core.totient := by omega
  by_cases three : 3 ∣ core
  · obtain ⟨exponent, shape⟩ := power_of_three oddCore three limited
    have targetEq : target = 4 * 3 ^ exponent := by
      rw [shape, Nat.totient_prime_pow_succ Nat.prime_three] at phi
      omega
    cases exponent with
    | zero => exact (excluded.1 (by simpa using targetEq)).elim
    | succ exponent =>
      have positive : 0 < exponent := by
        by_contra! hz
        have zero : exponent = 0 := by omega
        rw [zero] at targetEq
        exact excluded.2 (by norm_num at targetEq ⊢; omega)
      have cop : (7 : ℕ).Coprime (3 ^ (exponent + 1)) := (by decide : (7 : ℕ).Coprime 3).pow_right _
      have phiWitness : (7 * 3 ^ (exponent + 1)).totient = target := by
        rw [Nat.totient_mul cop, Nat.totient_prime_pow_succ Nat.prime_three,
          show Nat.totient 7 = 6 by decide, targetEq, pow_succ]
        ring
      have oddWitness : Odd (7 * 3 ^ (exponent + 1) : ℕ) := (by decide : Odd (7 : ℕ)).mul (by decide : Odd (3 : ℕ)).pow
      have identify := unique _ oddWitness phiWitness
      have notFive : ¬ 5 ∣ root := by
        rw [← identify]
        intro div
        have primeFive : Nat.Prime 5 := by decide
        rcases primeFive.dvd_mul.mp div with left | right
        · norm_num at left
        · have := primeFive.dvd_of_dvd_pow right
          norm_num at this
      have nine : 9 ∣ root := by
        rw [← identify]
        exact (pow_dvd_pow 3 (show 2 ≤ exponent + 1 by omega)).trans (dvd_mul_left _ _)
      refine ⟨notFive, .inr ⟨nine, ?_⟩⟩
      rw [shape, targetEq, pow_succ 3 (exponent + 1)]
      ring
  · have threetimes : (3 * core).totient = target := by
      rw [Nat.totient_mul (Nat.prime_three.coprime_iff_not_dvd.mpr three), show Nat.totient 3 = 2 by decide]
      exact phi
    have identify := unique (3 * core) ((by decide : Odd (3 : ℕ)).mul oddCore) threetimes
    have noFive : ¬ 5 ∣ core := by
      intro div
      have hd := Nat.totient_dvd_of_dvd div
      rw [show Nat.totient 5 = 4 by decide] at hd
      exact limited hd
    exact ⟨by omega, .inl ⟨by omega, identify.symm⟩⟩

theorem classify_below_eight {target : ℕ} (qualifies : InSeq target) (notEight : ¬ 8 ∣ target) :
    (S target).ncard = 2 ∨ ((S target).ncard = 3 ∧ ¬ 5 ∣ sInf (S target)) := by
  let root := sInf (S target)
  obtain ⟨rootOdd, rootPhi, _, unique, bounds⟩ := endpoints qualifies
  let inner := (Icc 1 (root / 2)).filter fun core => (4 * core).totient = target
  have count : (S target).ncard = inner.card + 2 := fiber_count rootOdd rootPhi unique bounds
  have excluded := small_target_exclusions unique bounds
  have describe (core : ℕ) (member : core ∈ inner) : ¬ 5 ∣ root ∧
      ((¬ 9 ∣ root ∧ root = 3 * core) ∨ (9 ∣ root ∧ 4 * core = 3 * target)) :=
    inner_classification notEight excluded unique (mem_filter.mp member).2
  have cap : inner.card ≤ 1 := by
    apply card_le_one.mpr
    intro first inFirst second inSecond
    rcases (describe first inFirst).2 with firstCase | firstCase <;>
      rcases (describe second inSecond).2 with secondCase | secondCase <;> omega
  by_cases empty : inner.card = 0
  · exact .inl (by omega)
  · obtain ⟨core, member⟩ := card_pos.mp (show 0 < inner.card by omega)
    exact .inr ⟨by omega, (describe core member).1⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a297475.main := by
  intro oddCount residue
  have solve (target : ℕ) (qualifies : InSeq target) :
      ((S target).ncard = 2 ∨ Odd (S target).ncard) ∧
      (5 ∣ sInf (S target) → (S target).ncard ≠ 2 → (S target).ncard % 4 = 1) := by
    by_cases eight : 8 ∣ target
    · let root := sInf (S target)
      obtain ⟨rootOdd, rootPhi, _, unique, bounds⟩ := endpoints qualifies
      let inner := (Icc 1 (root / 2)).filter fun core => (4 * core).totient = target
      have count : (S target).ncard = inner.card + 2 := fiber_count rootOdd rootPhi unique bounds
      have cases : inner.card = 0 ∨ Odd inner.card := oddCount target root eight rootOdd rootPhi unique bounds
      constructor
      · rcases cases with none | ⟨half, oddEq⟩
        · exact .inl (by omega)
        · exact .inr ⟨half + 1, by omega⟩
      · intro five notPair
        have member : inner.Nonempty := card_pos.mp (by omega)
        have modFour : inner.card % 4 = 3 := residue target root eight rootOdd rootPhi five unique bounds member
        omega
    · rcases classify_below_eight qualifies eight with pair | ⟨triple, noFive⟩
      · exact ⟨.inl pair, fun _ different => (different pair).elim⟩
      · exact ⟨.inr (triple ▸ (by decide : Odd (3 : ℕ))), fun five _ => (noFive five).elim⟩
  exact ⟨fun target qualifies => (solve target qualifies).1,
    fun target qualifies five _ notPair => (solve target qualifies).2 five notPair⟩

end OMA.R_oeis_a297475_R2
