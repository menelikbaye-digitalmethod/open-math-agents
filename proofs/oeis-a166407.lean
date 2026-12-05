import OMAStatements.S_oeis_a166407
import Mathlib

namespace OMA.P_oeis_a166407

open OMA.S_oeis_a166407

/-- The Jacobi symbol as a function on residues. -/
def chi (m : ℕ) (x : ZMod m) : ℤ := jacobiSym (x.val : ℤ) m

lemma chi_intCast (m : ℕ) [NeZero m] (a : ℤ) : chi m (a : ZMod m) = jacobiSym a m := by
  unfold chi
  rw [ZMod.val_intCast, ← jacobiSym.mod_left]

lemma chi_natCast (m : ℕ) [NeZero m] (a : ℕ) : chi m (a : ZMod m) = jacobiSym a m := by
  have := chi_intCast m (a : ℤ)
  simpa using this

lemma chi_mul (m : ℕ) [NeZero m] (c : ℤ) (x : ZMod m) :
    chi m ((c : ZMod m) * x) = jacobiSym c m * chi m x := by
  have hx : x = (((x.val : ℕ) : ℤ) : ZMod m) := by simp
  have h1 : (c : ZMod m) * x = ((c * (x.val : ℤ) : ℤ) : ZMod m) := by
    push_cast; simp
  rw [h1, chi_intCast, jacobiSym.mul_left]
  rfl

/-- Sum over `Icc 1 m` of a function of the residue is the sum over all residues. -/
lemma sum_Icc_eq (m : ℕ) [NeZero m] (g : ZMod m → ZMod m) :
    ∑ i ∈ Finset.Icc 1 m, g (i : ZMod m) = ∑ x : ZMod m, g x := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have h1 : ∑ i ∈ Finset.range m, g (i : ZMod m) = ∑ x : ZMod m, g x := by
    refine Finset.sum_nbij' (fun i => (i : ZMod m)) (fun x => x.val) ?_ ?_ ?_ ?_ ?_
    · intro i _; simp
    · intro x _; simp [ZMod.val_lt x]
    · intro i hi; exact ZMod.val_cast_of_lt (Finset.mem_range.mp hi)
    · intro x _; simp
    · intro i _; rfl
  rw [← h1, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hm]
  have h2 : Finset.Icc 1 m = Finset.Ico 1 (m + 1) := by
    ext i; simp
  rw [h2, Finset.sum_Ico_succ_top hm]
  simp [add_comm]

lemma key (n : ℕ) :
    ((2 * n + 1 : ℕ) : ℤ) ∣ 3 * a166406 n ∧
    ((2 * n + 1 : ℕ) : ℤ) ∣ a166406 n + 2 * (a166100 n : ℤ) := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = 2 * n + 1 := ⟨_, rfl⟩
  rw [← hm]
  have : NeZero m := ⟨by omega⟩
  have hodd : Odd m := ⟨n, hm⟩
  -- integer identities
  have hS : a166406 n = ∑ i ∈ Finset.Icc 1 m, (-(jacobiSym (i : ℤ) m) * (i : ℤ)) := by
    unfold a166406 a166405 a166100
    rw [← hm]
    push_cast
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    rcases jacobiSym.trichotomy (i : ℤ) m with h | h | h <;> simp [h]
  have hU : a166406 n + 2 * (a166100 n : ℤ) =
      ∑ i ∈ Finset.Icc 1 m, ((jacobiSym (i : ℤ) m) ^ 2 * (i : ℤ)) := by
    have : a166406 n + 2 * (a166100 n : ℤ) = (a166405 n : ℤ) + (a166100 n : ℤ) := by
      unfold a166406; ring
    rw [this]
    unfold a166405 a166100
    rw [← hm]
    push_cast
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    rcases jacobiSym.trichotomy (i : ℤ) m with h | h | h <;> simp [h]
  -- residue sums
  have hT : ((a166406 n : ℤ) : ZMod m) = -∑ x : ZMod m, ((chi m x : ℤ) : ZMod m) * x := by
    rw [hS, ← sum_Icc_eq m (fun x => ((chi m x : ℤ) : ZMod m) * x)]
    push_cast
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [chi_natCast]; ring
  have hV : ((a166406 n + 2 * (a166100 n : ℤ) : ℤ) : ZMod m)
      = ∑ x : ZMod m, ((chi m x : ℤ) : ZMod m) ^ 2 * x := by
    rw [hU, ← sum_Icc_eq m (fun x => ((chi m x : ℤ) : ZMod m) ^ 2 * x)]
    push_cast
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [chi_natCast]
  have h2unit : IsUnit ((2 : ℤ) : ZMod m) := by
    have : IsUnit ((2 : ℕ) : ZMod m) := by
      rw [ZMod.isUnit_iff_coprime]
      exact hodd.coprime_two_left
    simpa using this
  have hneg1unit : IsUnit ((-1 : ℤ) : ZMod m) := by simp
  -- reindex by x -> 2x
  have hT3 : 3 * ∑ x : ZMod m, ((chi m x : ℤ) : ZMod m) * x = 0 := by
    have hre : ∑ x : ZMod m, ((chi m x : ℤ) : ZMod m) * x
        = ∑ x : ZMod m, ((chi m (((2 : ℤ) : ZMod m) * x) : ℤ) : ZMod m) * (((2 : ℤ) : ZMod m) * x) :=
      (Fintype.sum_bijective (fun x : ZMod m => ((2 : ℤ) : ZMod m) * x)
        h2unit.unit.mulLeft_bijective _ _ (fun x => rfl)).symm
    have hre2 : ∑ x : ZMod m, ((chi m x : ℤ) : ZMod m) * x
        = (2 * (jacobiSym 2 m : ZMod m)) * ∑ x : ZMod m, ((chi m x : ℤ) : ZMod m) * x := by
      conv_lhs => rw [hre]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro x _
      rw [chi_mul]; push_cast; ring
    have hcop : Int.gcd 2 m = 1 := by
      have : Nat.Coprime 2 m := hodd.coprime_two_left
      simpa [Int.gcd] using this
    have hsq := jacobiSym.sq_one hcop
    rcases jacobiSym.trichotomy 2 m with h | h | h
    · rw [h] at hsq; norm_num at hsq
    · rw [h] at hre2; push_cast at hre2; linear_combination (-3 : ZMod m) * hre2
    · rw [h] at hre2; push_cast at hre2; linear_combination hre2
  -- reindex by x -> -x
  have hV0 : ∑ x : ZMod m, ((chi m x : ℤ) : ZMod m) ^ 2 * x = 0 := by
    have hre : ∑ x : ZMod m, ((chi m x : ℤ) : ZMod m) ^ 2 * x
        = ∑ x : ZMod m, ((chi m (((-1 : ℤ) : ZMod m) * x) : ℤ) : ZMod m) ^ 2 * (((-1 : ℤ) : ZMod m) * x) :=
      (Fintype.sum_bijective (fun x : ZMod m => ((-1 : ℤ) : ZMod m) * x)
        hneg1unit.unit.mulLeft_bijective _ _ (fun x => rfl)).symm
    have hcop : Int.gcd (-1) m = 1 := by simp [Int.gcd]
    have hsq := jacobiSym.sq_one hcop
    have hsq' : ((jacobiSym (-1) m : ℤ) : ZMod m) ^ 2 = 1 := by
      rw [← Int.cast_pow, hsq]; simp
    have hre2 : ∑ x : ZMod m, ((chi m x : ℤ) : ZMod m) ^ 2 * x
        = - ∑ x : ZMod m, ((chi m x : ℤ) : ZMod m) ^ 2 * x := by
      conv_lhs => rw [hre]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl ?_
      intro x _
      rw [chi_mul]; push_cast
      linear_combination (-(((chi m x : ℤ) : ZMod m) ^ 2 * x)) * hsq'
    have h2 : ((2 : ℤ) : ZMod m) * ∑ x : ZMod m, ((chi m x : ℤ) : ZMod m) ^ 2 * x = 0 := by
      push_cast; linear_combination hre2
    exact (h2unit.mul_right_eq_zero).mp h2
  constructor
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hT]
    linear_combination (-1 : ZMod m) * hT3
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hV, hV0]

lemma dvd_iff (n : ℕ) :
    ((2 * n + 1 : ℕ) : ℤ) ∣ a166406 n ↔ (2 * n + 1) ∣ a166100 n := by
  obtain ⟨-, h2⟩ := key n
  have hc : IsCoprime ((2 * n + 1 : ℕ) : ℤ) 2 := ⟨1, -n, by push_cast; ring⟩
  rw [← Int.natCast_dvd_natCast]
  constructor
  · intro h
    have : ((2 * n + 1 : ℕ) : ℤ) ∣ 2 * (a166100 n : ℤ) := (dvd_add_right h).mp h2
    exact hc.dvd_of_dvd_mul_left this
  · intro h
    exact (dvd_add_left (h.mul_left 2)).mp h2

end OMA.P_oeis_a166407

open OMA.S_oeis_a166407 OMA.P_oeis_a166407 in
theorem OMA.solution : type_of% @OMA.S_oeis_a166407.main := by
  intro i
  obtain ⟨h3, -⟩ := key i
  have hiff := dvd_iff i
  have hm0 : ((2 * i + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  obtain ⟨c, hc⟩ := h3
  have hq : (a166406 i : ℚ) / ((2 * i + 1 : ℕ) : ℚ) = (c : ℚ) / ((3 : ℤ) : ℚ) := by
    rw [div_eq_div_iff hm0 (by norm_num)]
    have : ((3 * a166406 i : ℤ) : ℚ) = ((((2 * i + 1 : ℕ) : ℤ) * c : ℤ) : ℚ) := by rw [hc]
    push_cast at this ⊢
    linear_combination this
  refine ⟨?_, ?_, ?_⟩
  · intro hmem
    have hnd : ¬ ((2 * i + 1 : ℕ) : ℤ) ∣ a166406 i := fun h => hmem (hiff.mp h)
    have h3c : ¬ (3 : ℤ) ∣ c := by
      rintro ⟨d, rfl⟩
      exact hnd ⟨d, by linarith⟩
    have hcop : Nat.Coprime c.natAbs (3 : ℤ).natAbs := by
      have : (3 : ℤ).natAbs = 3 := rfl
      rw [this, Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
      intro h
      exact h3c (Int.natCast_dvd.mpr h)
    have := Rat.den_div_eq_of_coprime (a := c) (b := 3) (by norm_num) hcop
    rw [hq]
    exact_mod_cast this
  · intro hmem
    have hd : ((2 * i + 1 : ℕ) : ℤ) ∣ a166406 i := hiff.mpr (not_not.mp hmem)
    obtain ⟨d, hd⟩ := hd
    have : (a166406 i : ℚ) / ((2 * i + 1 : ℕ) : ℚ) = ((d : ℤ) : ℚ) := by
      rw [div_eq_iff hm0, hd]; push_cast; ring
    rw [this]
    exact Rat.den_intCast d
  · unfold a166407
    have : (3 : ℚ) * ((a166406 i : ℚ) / ((2 * i + 1 : ℕ) : ℚ)) = ((c : ℤ) : ℚ) := by
      rw [hq]; push_cast; ring
    rw [this, Int.floor_intCast]
