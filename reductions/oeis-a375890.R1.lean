import OMAStatements.S_oeis_a375890

namespace OMA.R_oeis_a375890_R1

open OMA.S_oeis_a375890

private theorem fermat_steps {prime : ℕ} (hp : prime.Prime) (steps : ℕ) :
    (2 : ZMod prime) ^ (1 + (prime - 1) * steps) = 2 := by
  let _ : Fact prime.Prime := ⟨hp⟩
  induction steps with
  | zero => simp
  | succ steps previous =>
    rw [Nat.mul_succ, ← Nat.add_assoc, pow_add, previous]
    calc (2 : ZMod prime) * 2 ^ (prime - 1) = 2 ^ (prime - 1 + 1) := by rw [pow_succ, mul_comm]
      _ = (2 : ZMod prime) ^ prime := by rw [Nat.sub_add_cancel hp.one_le]
      _ = 2 := ZMod.pow_card _

private theorem mask_coprime (value multiplier : ℕ) (positive : 0 < value) :
    value.Coprime (2 ^ (1 + value.factorial * multiplier) - 1) := by
  by_contra bad
  obtain ⟨prime, hp, dividesValue, dividesMask⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
  let _ : Fact prime.Prime := ⟨hp⟩
  have prime_le := Nat.le_of_dvd positive dividesValue
  obtain ⟨times, htimes⟩ := Nat.dvd_factorial (m := prime - 1) (n := value)
    (by have := hp.two_le; omega) (by omega)
  have hpowers : (2 : ZMod prime) ^ (1 + value.factorial * multiplier) = 2 := by
    rw [htimes, Nat.mul_assoc]
    exact fermat_steps hp _
  have enough : 1 ≤ (2 : ℕ) ^ (1 + value.factorial * multiplier) := by
    change 0 < (2 : ℕ) ^ (1 + value.factorial * multiplier)
    positivity
  have vanish := (ZMod.natCast_eq_zero_iff (2 ^ (1 + value.factorial * multiplier) - 1) prime).2 dividesMask
  push_cast [Nat.cast_sub enough] at vanish
  rw [hpowers] at vanish
  exact one_ne_zero (show (1 : ZMod prime) = 0 by linear_combination vanish)

private theorem member_le_sum {value : ℕ} {past : List ℕ} (member : value ∈ past) :
    value ≤ past.sum := by
  induction past with
  | nil => simp at member
  | cons first rest previous =>
    rcases List.mem_cons.mp member with equal | inside
    · simp [equal]
    · have := previous inside
      simp only [List.sum_cons]
      omega

private theorem has_candidate (past : List ℕ) (positive : 0 < past.getLastD 0) :
    ∃ candidate : ℕ, 0 < candidate ∧ candidate ∉ past ∧
      candidate.Coprime (past.getLastD 0) ∧
      candidate &&& past.getLastD 0 = min candidate (past.getLastD 0) := by
  let current := past.getLastD 0
  let bound := past.sum + current + 1
  let exponent := 1 + current.factorial * bound
  have fac_pos := Nat.factorial_pos current
  have above : bound ≤ exponent := by dsimp [exponent]; nlinarith
  have power : exponent < 2 ^ exponent := Nat.lt_two_pow_self
  have large : past.sum < 2 ^ exponent - 1 ∧ current < 2 ^ exponent - 1 := by
    dsimp [bound] at above
    omega
  refine ⟨2 ^ exponent - 1, by omega, fun member => ?_, (mask_coprime current bound positive).symm, ?_⟩
  · have := member_le_sum member
    omega
  · change (2 ^ exponent - 1) &&& current = min (2 ^ exponent - 1) current
    rw [Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega), min_eq_right (by omega)]

private theorem pre_last (index : ℕ) : (pre (index + 1)).getLastD 0 = a index := by
  simp [pre, a]

private theorem fresh_positive (index : ℕ) : 0 < a index ∧ a index ∉ pre index := by
  induction index with
  | zero => simp [a, pre, next]
  | succ index previous =>
    have nonempty : pre (index + 1) ≠ [] := by simp [pre]
    have positive : 0 < (pre (index + 1)).getLastD 0 := by rw [pre_last]; exact previous.1
    have selected := Nat.sInf_mem (s := {candidate : ℕ | 0 < candidate ∧ candidate ∉ pre (index + 1) ∧
        candidate.Coprime ((pre (index + 1)).getLastD 0) ∧
        candidate &&& (pre (index + 1)).getLastD 0 = min candidate ((pre (index + 1)).getLastD 0)})
      (has_candidate _ positive)
    simpa only [a, next, if_neg nonempty] using And.intro selected.1 selected.2.1

private theorem pre_members (value index : ℕ) :
    value ∈ pre index ↔ ∃ earlier < index, a earlier = value := by
  induction index with
  | zero => simp [pre]
  | succ index previous =>
    rw [pre, List.mem_append, previous, List.mem_singleton]
    change ((∃ earlier < index, a earlier = value) ∨ value = a index) ↔ _
    constructor
    · rintro (⟨earlier, hlt, equal⟩ | equal)
      · exact ⟨earlier, by omega, equal⟩
      · exact ⟨index, by omega, equal.symm⟩
    · rintro ⟨earlier, hlt, equal⟩
      by_cases same : earlier = index
      · exact Or.inr (same ▸ equal.symm)
      · exact Or.inl ⟨earlier, by omega, equal⟩

private theorem distinct_values : Function.Injective a := by
  have not_equal (first second : ℕ) (hlt : first < second) : a first ≠ a second := by
    intro equal
    exact (fresh_positive second).2 ((pre_members _ _).2 ⟨first, hlt, equal⟩)
  intro first second equal
  rcases lt_trichotomy first second with less | same | greater
  · exact False.elim (not_equal first second less equal)
  · exact same
  · exact False.elim (not_equal second first greater equal.symm)

private theorem bounded_next (index target : ℕ) (hpos : 0 < target)
    (missing : ¬ ∃ earlier, a earlier = target) (cop : target.Coprime (a index))
    (bits : target &&& a index = min target (a index)) : a (index + 1) ≤ target := by
  have nonempty : pre (index + 1) ≠ [] := by simp [pre]
  rw [a, next, if_neg nonempty]
  apply Nat.sInf_le
  refine ⟨hpos, ?_, ?_, ?_⟩
  · intro member
    obtain ⟨earlier, _, equal⟩ := (pre_members _ _).1 member
    exact missing ⟨earlier, equal⟩
  · simpa only [pre_last] using cop
  · simpa only [pre_last] using bits

def H1 : Prop := ∀ bound : ℕ, ∃ exponent index : ℕ,
  bound ≤ exponent ∧ a index = 2 ^ exponent - 1

def H2 : Prop := ∀ modulus exponent : ℕ, 0 < modulus →
  (∃ index : ℕ, a index = 2 ^ exponent - 1) →
  ∃ multiplier index : ℕ, exponent ≤ 1 + modulus * multiplier ∧
    a index = 2 ^ (1 + modulus * multiplier) - 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a375890.main := by
  intro unbounded progressions
  refine ⟨fun index => (fresh_positive index).1, distinct_values, ?_⟩
  intro target positive
  by_contra missed
  let smallNext := (fun index : ℕ => a (index + 1)) ⁻¹' Set.Iic target
  have inj : Function.Injective (fun index : ℕ => a (index + 1)) := by
    intro first second equal
    have := distinct_values equal
    omega
  have finite : smallNext.Finite := Set.Finite.preimage inj.injOn (Set.finite_Iic target)
  obtain ⟨bound, hbound⟩ := (finite.image a).bddAbove
  obtain ⟨initial, original, above, visited⟩ := unbounded (bound + target + 1)
  obtain ⟨multiplier, index, later, reached⟩ := progressions target.factorial initial
    (Nat.factorial_pos _) ⟨original, visited⟩
  have power : 1 + target.factorial * multiplier < 2 ^ (1 + target.factorial * multiplier) := Nat.lt_two_pow_self
  have cop : target.Coprime (a index) := by rw [reached]; exact mask_coprime _ _ positive
  have bits : target &&& a index = min target (a index) := by
    rw [reached, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega), min_eq_left (by omega)]
  have small : index ∈ smallNext := bounded_next index target positive missed cop bits
  have restricted := hbound (Set.mem_image_of_mem a small)
  omega

theorem necessary (hits : ∀ target : ℕ, 0 < target → ∃ index, a index = target) : H1 ∧ H2 := by
  constructor
  · intro bound
    have greater : bound + 1 < 2 ^ (bound + 1) := Nat.lt_two_pow_self
    obtain ⟨index, equal⟩ := hits (2 ^ (bound + 1) - 1) (by omega)
    exact ⟨bound + 1, index, by omega, equal⟩
  · intro modulus exponent positive _
    have lower : exponent ≤ 1 + modulus * exponent := by nlinarith
    have greater : 1 + modulus * exponent < 2 ^ (1 + modulus * exponent) := Nat.lt_two_pow_self
    obtain ⟨index, equal⟩ := hits (2 ^ (1 + modulus * exponent) - 1) (by omega)
    exact ⟨exponent, index, lower, equal⟩

end OMA.R_oeis_a375890_R1
