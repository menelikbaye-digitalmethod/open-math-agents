import OMAStatements.S_oeis_a346387
-- oeis-a346387: shorter proof (unused auxiliary lemmas removed)
-- Credit: @yongukpark

/-!
# A uniform permutation for Sun's reciprocal congruence

Use the cycle `2, 3, …, p−3, 1, p−2, p−1`. The edges between successive
integers telescope. The complete rational edge sum is
`p² / (2 (p−1) (p−2))`, and its denominator is coprime to `p`.
The modular proof works directly in `ZMod (p²)`, a ring with zero divisors.

Source: Zhi-Wei Sun's 2021 conjecture in https://oeis.org/A346387.
-/

namespace OMA.Sun

private def permIndex (k i : ℕ) : ℕ :=
  if i ≤ k then i + 1 else if i = k + 1 then 0 else i

private def inverseIndex (k i : ℕ) : ℕ :=
  if i = 0 then k + 1 else if i ≤ k + 1 then i - 1 else i

private def cyclePerm (k : ℕ) : Equiv.Perm (Fin (k + 4)) where
  toFun i := ⟨permIndex k i, by
    have hi := i.isLt
    unfold permIndex
    split_ifs <;> omega⟩
  invFun i := ⟨inverseIndex k i, by
    have hi := i.isLt
    unfold inverseIndex
    split_ifs <;> omega⟩
  left_inv i := by
    apply Fin.ext
    change inverseIndex k (permIndex k i) = i
    by_cases h : (i:ℕ) ≤ k
    · simp [permIndex, inverseIndex, h]
    · by_cases h' : (i:ℕ) = k+1
      · simp [permIndex, inverseIndex, h']
      · simp [permIndex, inverseIndex, h, h', show (i:ℕ) ≠ 0 by omega,
            show ¬(i:ℕ) ≤ k+1 by omega]
  right_inv i := by
    apply Fin.ext
    change permIndex k (inverseIndex k i) = i
    unfold inverseIndex permIndex
    split_ifs <;> omega

private def term (k i : ℕ) : ZMod ((k+5)^2) :=
  ((((permIndex k i + 1) * (permIndex k (if i = k+3 then 0 else i+1) + 1) : ℕ)) :
    ZMod ((k+5)^2))⁻¹

theorem explicit_cycle (p : ℕ) (hp5 : 5 ≤ p) :
    ∃ τ : Equiv.Perm (Fin (p - 1)),
        (∀ i : Fin (p - 1), (i : ℕ) = p - 2 → (τ i : ℕ) = p - 2) ∧
        (∀ i : Fin (p - 1), (i : ℕ) = p - 3 → (τ i : ℕ) = p - 3) ∧
        ∑ i : Fin (p - 1),
          ((((τ i : ℕ) + 1) * ((τ (finRotate (p - 1) i) : ℕ) + 1) : ℕ) : ZMod (p ^ 2))⁻¹ =
        (∑ i ∈ Finset.range (p-5), ((((i+2)*(i+3):ℕ):ZMod (p^2))⁻¹)) +
        (((p-3:ℕ):ZMod (p^2))⁻¹) + (((p-2:ℕ):ZMod (p^2))⁻¹) +
        ((((p-2)*(p-1):ℕ):ZMod (p^2))⁻¹) + (((2*(p-1):ℕ):ZMod (p^2))⁻¹) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hp5
  change ∃ τ : Equiv.Perm (Fin (k+4)), _
  refine ⟨cyclePerm k, ?_, ?_, ?_⟩
  · intro i h
    change permIndex k i = k+3
    change (i:ℕ) = k+3 at h
    simp [permIndex, h]
  · intro i h
    change permIndex k i = k+2
    change (i:ℕ) = k+2 at h
    simp [permIndex, h]
  · change (∑ i : Fin (k+4), ((((permIndex k i + 1) *
       (permIndex k (finRotate (k+4) i) + 1) : ℕ)) : ZMod ((k+5)^2))⁻¹) = _
    have rot (i : Fin (k+4)) : (finRotate (k+4) i : ℕ) =
        if (i : ℕ) = k+3 then 0 else (i:ℕ)+1 := by
      rw [coe_finRotate]
      have iff_last : i = Fin.last (k+3) ↔ (i:ℕ) = k+3 := Fin.ext_iff
      simp only [iff_last]
    simp_rw [rot]
    change (∑ i : Fin (k+4), term k i) = _
    rw [Fin.sum_univ_eq_sum_range]
    rw [Finset.sum_range_succ, Finset.sum_range_succ (n:=k+2),
      Finset.sum_range_succ (n:=k+1), Finset.sum_range_succ (n:=k)]
    have reg : (∑ i ∈ Finset.range k, term k i) =
        (∑ i ∈ Finset.range k, (((i+2)*(i+3):ℕ):ZMod ((k+5)^2))⁻¹) := by
      apply Finset.sum_congr rfl
      intro i hi
      have h := Finset.mem_range.mp hi
      simp [term, permIndex, show i ≠ k+3 by omega, show i ≤ k by omega,
        show i+1 ≤ k by omega]
      ring_nf
    rw [reg]
    change _ = (∑ i ∈ Finset.range k, (((i+2)*(i+3):ℕ):ZMod ((k+5)^2))⁻¹) +
        (((k+2:ℕ):ZMod ((k+5)^2))⁻¹) + (((k+3:ℕ):ZMod ((k+5)^2))⁻¹) +
        ((((k+3)*(k+4):ℕ):ZMod ((k+5)^2))⁻¹) + (((2*(k+4):ℕ):ZMod ((k+5)^2))⁻¹)
    simp [term,permIndex, Nat.mul_comm]
    ring_nf

private lemma unit_small {p a : ℕ} (hp : p.Prime) (ha : 0 < a) (hap : a < p) :
    IsUnit (a : ZMod (p^2)) :=
  (ZMod.isUnit_iff_coprime _ _).2 ((hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt ha hap)).symm.pow_right 2)

private lemma inv_product {m : ℕ} {a b : ZMod m} (ha : IsUnit a) (hb : IsUnit b) :
    (a*b)⁻¹ = a⁻¹*b⁻¹ := by
  apply ZMod.inv_eq_of_mul_eq_one
  calc
    _ = (a*a⁻¹)*(b*b⁻¹) := by ring
    _ = 1 := by rw [ZMod.mul_inv_of_unit _ ha, ZMod.mul_inv_of_unit _ hb, one_mul]

private lemma inv_adjacent {m : ℕ} {a b : ZMod m} (ha : IsUnit a) (hb : IsUnit b)
    (h : b - a = 1) : (a*b)⁻¹ = a⁻¹ - b⁻¹ := by
  apply ZMod.inv_eq_of_mul_eq_one
  calc
    _ = b*(a*a⁻¹) - a*(b*b⁻¹) := by ring
    _ = 1 := by rw [ZMod.mul_inv_of_unit _ ha, ZMod.mul_inv_of_unit _ hb, mul_one, mul_one, h]

private lemma telescope {p : ℕ} (hp : p.Prime) (k : ℕ) (hk : k+2 < p) :
    (∑ i ∈ Finset.range k, ((((i+2)*(i+3):ℕ):ZMod (p^2))⁻¹)) =
        (2 : ZMod (p^2))⁻¹ - (((k+2:ℕ):ZMod (p^2))⁻¹) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih (by omega), Nat.cast_mul,
      inv_adjacent (unit_small hp (by omega) (by omega)) (unit_small hp (by omega) (by omega))
        (by push_cast; ring)]
    ring

theorem sum_chain (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    (∑ i ∈ Finset.range (p-5), ((((i+2)*(i+3):ℕ):ZMod (p^2))⁻¹)) +
      (((p-3:ℕ):ZMod (p^2))⁻¹) + (((p-2:ℕ):ZMod (p^2))⁻¹) +
      ((((p-2)*(p-1):ℕ):ZMod (p^2))⁻¹) + (((2*(p-1):ℕ):ZMod (p^2))⁻¹) = 0 := by
  rw [telescope hp _ (by omega), show p-5+2 = p-3 by omega, sub_add_cancel]
  let a : ZMod (p^2) := 2
  let b : ZMod (p^2) := (p-2 : ℕ)
  let c : ZMod (p^2) := (p-1 : ℕ)
  have ha : IsUnit a := by
    simpa [a] using (unit_small (a:=2) hp (by decide) (by omega))
  have hb : IsUnit b := unit_small hp (by omega) (by omega)
  have hc : IsUnit c := unit_small hp (by omega) (by omega)
  rw [Nat.cast_mul, Nat.cast_mul]
  change a⁻¹ + b⁻¹ + (b*c)⁻¹ + (a*c)⁻¹ = 0
  rw [inv_product hb hc, inv_product ha hc]
  apply (ha.mul (hb.mul hc)).mul_left_cancel
  rw [mul_zero]
  calc
    _ = (a*a⁻¹)*(b*c) + (b*b⁻¹)*(a*c) + a*(b*b⁻¹)*(c*c⁻¹) +
        b*(a*a⁻¹)*(c*c⁻¹) := by ring
    _ = b*c + a*c + a+b := by
      rw [ZMod.mul_inv_of_unit _ ha, ZMod.mul_inv_of_unit _ hb, ZMod.mul_inv_of_unit _ hc]
      ring
    _ = (p : ZMod (p^2)) ^ 2 := by
      dsimp [a,b,c]
      rw [Nat.cast_sub (by omega : 2 ≤ p), Nat.cast_sub (by omega : 1 ≤ p)]
      push_cast
      ring
    _ = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]

end OMA.Sun

theorem OMA.solution : type_of% @OMA.S_oeis_a346387.main := by
  intro p hp h
  have h5 : 5 ≤ p := by
    by_contra! h'
    have hp4 : p = 4 := by omega
    subst p
    exact (by decide : ¬ Nat.Prime 4) hp
  obtain ⟨τ, hlast, hprev, hsum⟩ := OMA.Sun.explicit_cycle p h5
  exact ⟨τ, hlast, hprev, hsum.trans (OMA.Sun.sum_chain p hp h5)⟩
