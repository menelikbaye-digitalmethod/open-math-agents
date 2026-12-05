import FormalConjectures.ErdosProblems.«770»

theorem OMA.solution : type_of% @Erdos770.erdos_770.variants.odd_h_unbounded := by
  intro a
  obtain ⟨p, -, hp, hpa⟩ := Nat.forall_exists_prime_gt_and_zmodEq 0 (q := 8 * a.factorial)
    (by positivity) isCoprime_one_left.neg_left
  have := Fact.mk hp
  push_cast at hpa
  have h8 : (p : ℤ) % 8 = 7 := hpa.of_mul_right _
  have hpOdd : Odd p := Nat.odd_iff.2 (by omega)
  have hj (i) : 0 < i → i ≤ a → jacobiSym i p = 1 := Nat.evenOddRec nofun
    (fun j ih h0 hi => by
      rw [Nat.cast_mul, jacobiSym.mul_left, jacobiSym.mod_right' 2 hpOdd,
        show p % (4 * 2) = 7 by omega, ih (by omega) (by omega)]
      norm_num)
    (fun j _ h0 hi => by
      rw [jacobiSym.quadratic_reciprocity' (odd_two_mul_add_one j) hpOdd, jacobiSym.mod_left'
        ((hpa.of_mul_left _).of_dvd (mod_cast Nat.dvd_factorial h0 hi)),
        qrSign, ZMod.χ₄_nat_three_mod_four (by omega), ← sq, jacobiSym.sq_one]
      simp) i
  have := Nat.lt_two_pow_self (n := p / 2)
  refine ⟨_, ⟨_, ⟨p / 2, Nat.odd_iff.2 (by omega), rfl⟩, rfl⟩, fun _ => ?_⟩
  obtain ⟨-, hg⟩ : Erdos770.h (p / 2) ∈ _ := csInf_mem ⟨(2 ^ (p / 2) - 1 : ℕ), by norm_cast; omega, by
    have hd (i) (h1 : 2 ≤ i) (h2 : i ≤ 2 ^ (p / 2) - 1) := Finset.gcd_dvd (f := id)
      (Finset.mem_image_of_mem (· ^ (p / 2) - 1) (Finset.mem_Icc.2 ⟨h1, h2⟩))
    have := Nat.dvd_sub (dvd_pow (hd 2 le_rfl (by omega)) (by omega : p / 2 ≠ 0)) (hd _ (by omega) le_rfl)
    rwa [id, id, Nat.sub_sub_self (Nat.one_le_pow _ _ (by omega)), Nat.dvd_one] at this⟩
  refine hp.not_dvd_one (hg ▸ Finset.dvd_gcd (Finset.forall_mem_image.2 fun i hi => ?_))
  simp at hi
  simpa [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow _ i (by omega)), sub_eq_zero, jacobiSym.legendreSym.to_jacobiSym, hj i (by omega) (by omega)] using (legendreSym.eq_pow p i).symm
