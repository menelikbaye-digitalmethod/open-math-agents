import OMAReductions.R_oeis_a000166_R1

-- Reduction of the odd-prime-power step for derangement numbers.
-- Credit: @perturbedmuffin

namespace A000166

theorem odd_power_residue {n a k : ℕ} (hk : Odd k)
    (hpower : numDerangements n = a ^ k) (m : ℕ) :
    ∃ x : ZMod m, x ^ k = (numDerangements (n % m) : ZMod m) := by
  have hperiod := (ZMod.intCast_eq_intCast_iff _ _ m).mpr (signed_mod_reduce m n)
  rw [hpower] at hperiod
  push_cast at hperiod
  let s : ZMod m := (-1) ^ (n % m)
  have hs : s * s = 1 := by
    rw [← sq, pow_right_comm (-1 : ZMod m), neg_one_sq, one_pow]
  have hsign (j : ℕ) : ((-1 : ZMod m) ^ j) ^ k = (-1 : ZMod m) ^ j := by
    rw [pow_right_comm, hk.neg_one_pow]
  refine ⟨s * ((-1) ^ n * (a : ZMod m)), ?_⟩
  calc
    _ = s * ((-1) ^ n * (a : ZMod m) ^ k) := by simp only [mul_pow, s, hsign]
    _ = s * (s * (numDerangements (n % m) : ZMod m)) := congrArg (s * ·) hperiod
    _ = _ := by rw [← mul_assoc, hs, one_mul]

theorem cube_index_residues {n a : ℕ} (hpower : numDerangements n = a ^ 3) :
    n % 7 ∉ ({3, 4, 5} : Finset ℕ) ∧
      n % 13 ∉ ({3, 4, 10, 11, 12} : Finset ℕ) := by
  have hseven : ∀ i : Fin 7, ∀ x : ZMod 7, x ^ 3 = (numDerangements i.val : ZMod 7) →
      i.val ∉ ({3, 4, 5} : Finset ℕ) := by decide
  have hthirteen : ∀ i : Fin 13, ∀ x : ZMod 13, x ^ 3 = (numDerangements i.val : ZMod 13) →
      i.val ∉ ({3, 4, 10, 11, 12} : Finset ℕ) := by decide
  obtain ⟨x, hx⟩ := odd_power_residue (by decide : Odd 3) hpower 7
  obtain ⟨y, hy⟩ := odd_power_residue (by decide : Odd 3) hpower 13
  exact ⟨hseven ⟨n % 7, Nat.mod_lt _ (by decide)⟩ x hx,
    hthirteen ⟨n % 13, Nat.mod_lt _ (by decide)⟩ y hy⟩

theorem fifth_power_index_residues {n a : ℕ} (hpower : numDerangements n = a ^ 5) :
    n % 11 ∉ ({3, 4, 7, 8} : Finset ℕ) := by
  have heleven : ∀ i : Fin 11, ∀ x : ZMod 11, x ^ 5 = (numDerangements i.val : ZMod 11) →
      i.val ∉ ({3, 4, 7, 8} : Finset ℕ) := by decide
  obtain ⟨x, hx⟩ := odd_power_residue (by decide : Odd 5) hpower 11
  exact heleven ⟨n % 11, Nat.mod_lt _ (by decide)⟩ x hx

/-- If 3 and 11 are the only exceptional primes, the shift of a derangement
power has a kth-power-free kernel supported on those two primes. -/
theorem shift_factorization_of_exceptional_primes {n a k : ℕ}
    (hn : 2 < n) (hk : 0 < k) (heq : numDerangements n = a ^ k)
    (hclass : ∀ p : ℕ, p.Prime →
      ((-1 : ℤ) ^ (p - 1) * (numDerangements (p - 1) : ℤ) ≡ 1 [ZMOD (p : ℤ)]) →
      p = 3 ∨ p = 11) :
    ∃ r s b : ℕ, r < k ∧ s < k ∧ n - 1 = 3 ^ r * 11 ^ s * b ^ k := by
  let m := n - 1
  have hm : m ≠ 0 := by dsimp [m]; omega
  let r := m.factorization 3 % k
  let s := m.factorization 11 % k
  let b := Nat.floorRoot k m
  refine ⟨r, s, b, Nat.mod_lt _ hk, Nat.mod_lt _ hk, ?_⟩
  have hb : b ≠ 0 := Nat.floorRoot_ne_zero.mpr ⟨hk.ne', hm⟩
  change m = _
  apply Nat.eq_of_factorization_eq hm (by positivity)
  intro p
  have hbval : b.factorization p = m.factorization p / k := by
    simp [b, Nat.factorization_floorRoot]
  have h11 : Nat.Prime 11 := by decide
  rw [Nat.factorization_mul (by positivity) (pow_ne_zero _ hb),
      Nat.factorization_mul (by positivity) (by positivity),
      Nat.prime_three.factorization_pow, h11.factorization_pow, Nat.factorization_pow]
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hbval]
  by_cases h3 : p = 3
  · subst p
    simpa [r, Finsupp.single_apply] using (Nat.mod_add_div (m.factorization 3) k).symm
  by_cases h_11 : p = 11
  · subst p
    simpa [s, Finsupp.single_apply] using (Nat.mod_add_div (m.factorization 11) k).symm
  have hdiv : k ∣ m.factorization p := by
    by_cases hp : p.Prime
    · by_cases hpm : p ∣ m
      · apply power_exponent_dvd_inherited_factorization hn hp hpm _ heq
        intro hex
        exact (hclass p hp hex).elim h3 h_11
      · simp [Nat.factorization_eq_zero_of_not_dvd hpm]
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  have hd : k * (m.factorization p / k) = m.factorization p := Nat.mul_div_cancel' hdiv
  simpa [Finsupp.single_apply, Ne.symm h3, Ne.symm h_11] using hd.symm

end A000166

namespace OMA.R_oeis_a000166_R1_H3_R1

private theorem cancel_power {d b c a k : ℕ} (hb : 0 < b) (hk : 0 < k)
    (h : (d * b ^ k) * c = a ^ k) : ∃ q : ℕ, d * c = q ^ k := by
  have hdiv : b ^ k ∣ a ^ k := ⟨d*c, by rw [← h]; ac_rfl⟩
  obtain ⟨q, rfl⟩ := (Nat.pow_dvd_pow_iff hk.ne').mp hdiv
  refine ⟨q, Nat.eq_of_mul_eq_mul_left (pow_pos hb k) ?_⟩
  calc
    b ^ k * (d * c) = d * b ^ k * c := by ac_rfl
    _ = (b * q) ^ k := h
    _ = b ^ k * q ^ k := mul_pow _ _ _

/-- The exceptional-prime conjecture for the signed derangement residue.
For an odd prime the sign is positive. The conjecture is the left-factorial
residue-one problem of Miska, arXiv:1508.01987, Conjecture 3. -/
def H1 : Prop := ∀ p : ℕ, p.Prime →
    ((-1 : ℤ) ^ (p - 1) * (numDerangements (p - 1) : ℤ) ≡ 1 [ZMOD (p : ℤ)]) →
    p = 3 ∨ p = 11

/-- After removing a kth power from the index shift, only powers of 3 and 11
remain. The second step is a perfect-power exclusion for the adjacent-term
cofactor on these shifted indices. -/
def H2 : Prop := ∀ k r s b : ℕ, k.Prime → Odd k → r < k → s < k → 0 < b →
    let d := 3 ^ r * 11 ^ s
    let m := d * b ^ k
    10000 < m + 1 →
    (k = 3 → (m + 1) % 7 ∉ ({3, 4, 5} : Finset ℕ) ∧
      (m + 1) % 13 ∉ ({3, 4, 10, 11, 12} : Finset ℕ)) →
    (k = 5 → (m + 1) % 11 ∉ ({3, 4, 7, 8} : Finset ℕ)) →
    ∀ q : ℕ, d * (numDerangements (m - 1) + numDerangements m) ≠ q ^ k

theorem main : H1 → H2 → OMA.R_oeis_a000166_R1.H3 := by
  intro hclass hrest n a k hn _ hk hodd _ _ _ _ heq
  obtain ⟨r,s,b,hr,hs,hm⟩ :=
    A000166.shift_factorization_of_exceptional_primes (by omega : 2 < n) hk.pos heq hclass
  let d := 3 ^ r * 11 ^ s
  let m := d * b ^ k
  have hmn : n - 1 = m := hm
  have hsucc : m + 1 = n := by omega
  have hb : 0 < b := by
    by_contra! hz
    have hzero : b = 0 := by omega
    simp [m, hzero, zero_pow hk.pos.ne'] at hmn
    omega
  have hrec : m * (numDerangements (m - 1) + numDerangements m) = a ^ k := by
    have hstep := numDerangements_add_two (m - 1)
    rw [show m - 1 + 2 = n by omega, show m - 1 + 1 = m by omega] at hstep
    exact hstep.symm.trans heq
  obtain ⟨q,hq⟩ := cancel_power (d := d) hb hk.pos hrec
  apply hrest k r s b hk hodd hr hs hb (by change 10000 < m+1; omega) _ _ q hq
  · intro hk3
    subst k
    change (m+1) % 7 ∉ _ ∧ (m+1) % 13 ∉ _
    rw [hsucc]
    exact A000166.cube_index_residues heq
  · intro hk5
    subst k
    change (m+1) % 11 ∉ _
    rw [hsucc]
    exact A000166.fifth_power_index_residues heq

end OMA.R_oeis_a000166_R1_H3_R1
