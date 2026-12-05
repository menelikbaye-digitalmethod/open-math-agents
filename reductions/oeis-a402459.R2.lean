import OMAStatements.S_oeis_a402459

/-!
# Repeated ternary blocks in OEIS A402459

If a word consists of p copies of a block of length h, the same geometric sum
multiplies the block value before and after the digit shift. Its squarefree
part divides both block values. For prime p this gives descent to the block,
except when the prime is one modulo three and both block values are that
prime times squares. Conversely, multiplying those block values by the
exceptional geometric sum reconstructs the two squares. The cases of two,
three, and five copies are excluded outright, for every block length.

Source: https://oeis.org/A402459
Credit: @YizhiJiao
-/

namespace OMA.R_oeis_a402459_R2

/-- Exclude canonical words that are not a repetition of a shorter block. -/
def H1 : Prop :=
  ∀ w : List ℕ, w.getLast? = some 1 → (∀ d ∈ w, d ≤ 1) →
    (∀ (p : ℕ) (v : List ℕ), p.Prime → w ≠ (List.replicate p v).flatten) →
    IsSquare (Nat.ofDigits 3 w) →
    ¬ IsSquare (Nat.ofDigits 3 (w.map (· + 1)))

/-- Exclude the exceptional prime factor simultaneously in the geometric sum
and the two values of the shorter block. -/
def H2 : Prop :=
  ∀ (w : List ℕ) (p : ℕ), w.getLast? = some 1 → (∀ d ∈ w, d ≤ 1) →
    p.Prime → p % 3 = 1 → 3 ^ w.length ≡ 1 [MOD p] →
    (∃ z : ℕ, (∑ i ∈ Finset.range p, (3 ^ w.length) ^ i) = p * z ^ 2) →
    ¬ ∃ x y : ℕ, Nat.ofDigits 3 w = p * x ^ 2 ∧
      Nat.ofDigits 3 (w.map (· + 1)) = p * y ^ 2

/-- Concatenating copies is multiplication by a geometric sum. -/
theorem repeated_value (w : List ℕ) (p : ℕ) :
    Nat.ofDigits 3 (List.replicate p w).flatten =
      (∑ i ∈ Finset.range p, (3 ^ w.length) ^ i) * Nat.ofDigits 3 w := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [List.replicate_succ, List.flatten_cons, Nat.ofDigits_append, ih, geom_sum_succ]
    ring

private theorem repeated_map (w : List ℕ) (p : ℕ) :
    ((List.replicate p w).flatten.map (· + 1)) =
      (List.replicate p (w.map (· + 1))).flatten := by
  induction p with
  | zero => rfl
  | succ p ih => simp [List.replicate_succ, ih]

private theorem repeated_length (w : List ℕ) (p : ℕ) :
    (List.replicate p w).flatten.length = p * w.length := by
  induction p with
  | zero => simp
  | succ p ih => simp [List.replicate_succ, ih, Nat.succ_mul, Nat.add_comm]

private theorem shifted_value (w : List ℕ) :
    2 * Nat.ofDigits 3 (w.map (· + 1)) + 1 =
      2 * Nat.ofDigits 3 w + 3 ^ w.length := by
  induction w with
  | nil => decide
  | cons d w ih =>
    simp only [List.map_cons, Nat.ofDigits_cons, List.length_cons, pow_succ]
    omega

/-- Cancel the square part of a common multiplier. Each remaining prime
must occur to odd multiplicity in the block value. -/
private theorem extract_block {a b s : ℕ} (hb : 0 < b) (hs : Squarefree s)
    (h : IsSquare ((b ^ 2 * s) * a)) : ∃ u : ℕ, a = s * u ^ 2 := by
  obtain ⟨x, hx⟩ := h
  have hd : b ^ 2 ∣ x ^ 2 := ⟨s * a, by simpa only [pow_two, mul_assoc] using hx.symm⟩
  obtain ⟨v, hv⟩ := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hd
  have he : s * a = v ^ 2 := by
    apply Nat.mul_left_cancel (pow_pos hb 2)
    calc b ^ 2 * (s * a) = x * x := by simpa only [mul_assoc] using hx
         _ = b ^ 2 * v ^ 2 := by rw [hv]; ring
  have hsdiv : s ∣ v := hs.isRadical 2 v (he ▸ dvd_mul_right s a)
  obtain ⟨u, hu⟩ := hsdiv
  refine ⟨u, Nat.mul_left_cancel (Nat.pos_of_ne_zero hs.ne_zero) ?_⟩
  rw [he, hu]
  ring

private theorem classify_block (w : List ℕ) (hw : w ≠ []) (p : ℕ) (hp : p.Prime)
    (ha : IsSquare (Nat.ofDigits 3 (List.replicate p w).flatten))
    (hb : IsSquare (Nat.ofDigits 3 ((List.replicate p w).flatten.map (· + 1)))) :
    let t := 3 ^ w.length
    let q := ∑ i ∈ Finset.range p, t ^ i
    let a := Nat.ofDigits 3 w
    let b := Nat.ofDigits 3 (w.map (· + 1))
    (IsSquare q ∧ IsSquare a ∧ IsSquare b) ∨
      (p % 3 = 1 ∧ t ≡ 1 [MOD p] ∧ (∃ z : ℕ, q = p * z ^ 2) ∧
        ∃ x y : ℕ, a = p * x ^ 2 ∧ b = p * y ^ 2) := by
  let t := 3 ^ w.length
  let q := ∑ i ∈ Finset.range p, t ^ i
  let a := Nat.ofDigits 3 w
  let b := Nat.ofDigits 3 (w.map (· + 1))
  change (IsSquare q ∧ IsSquare a ∧ IsSquare b) ∨ _
  have hqa : IsSquare (q * a) := by simpa only [repeated_value] using ha
  have hqb : IsSquare (q * b) := by
    simpa only [repeated_map, repeated_value, List.length_map] using hb
  obtain ⟨s, z, hz, hs⟩ := Nat.sq_mul_squarefree q
  have hqpos : 0 < q := by
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
    simp only [q, hj, geom_sum_succ]
    omega
  have hzpos : 0 < z := by
    by_contra! hn
    have : z = 0 := by omega
    simp [this] at hz
    omega
  rw [← hz] at hqa hqb
  obtain ⟨x, hx⟩ := extract_block hzpos hs hqa
  obtain ⟨y, hy⟩ := extract_block hzpos hs hqb
  have hshift : 2 * b + 1 = 2 * a + t := shifted_value w
  have ha0 : 2 * a ≡ 0 [MOD s] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right (show s ∣ a from ⟨_, hx⟩) 2)
  have hb0 : 2 * b ≡ 0 [MOD s] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right (show s ∣ b from ⟨_, hy⟩) 2)
  have ht : t ≡ 1 [MOD s] := by
    calc t ≡ 2 * a + t [MOD s] := by simpa using (ha0.symm.add_right t)
         _ = 2 * b + 1 := hshift.symm
         _ ≡ 1 [MOD s] := by simpa using (hb0.add_right 1)
  have hsum : q ≡ p [MOD s] := by
    simpa [q] using (Nat.ModEq.sum (s := Finset.range p)
      (fun i _ => ht.pow i))
  have hsq : s ∣ q := hz ▸ dvd_mul_left s (z ^ 2)
  rcases (Nat.dvd_prime hp).mp ((hsum.dvd_iff (dvd_refl s)).mp hsq) with h | h
  · left
    subst s
    exact ⟨⟨z, by simpa [pow_two] using hz.symm⟩,
      ⟨x, by simpa [pow_two] using hx⟩, ⟨y, by simpa [pow_two] using hy⟩⟩
  · subst s
    have hthree : 3 ∣ t := dvd_pow_self 3 (List.length_pos_iff.mpr hw).ne'
    have hres : q ≡ 1 [MOD 3] := by
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
      simp only [q, hj, geom_sum_succ]
      simpa using (((Nat.modEq_zero_iff_dvd.mpr hthree).mul_right
        (∑ i ∈ Finset.range j, t ^ i)).add_right 1)
    have hpmod : p % 3 = 1 := by
      change q % 3 = 1 at hres
      rw [← hz, Nat.mul_mod, Nat.pow_mod] at hres
      have hzbound := Nat.mod_lt z (by decide : 0 < 3)
      have hpbound := Nat.mod_lt p (by decide : 0 < 3)
      interval_cases z % 3 <;> interval_cases p % 3 <;> norm_num at *
    exact Or.inr ⟨hpmod, ht, ⟨z, by simpa [mul_comm] using hz.symm⟩, x, y, hx, hy⟩

private theorem three_pow_succ_not_square {h : ℕ} (hh : 2 ≤ h) :
    ¬ IsSquare ((3 : ℕ) ^ h + 1) := by
  rintro ⟨z, hz⟩
  have h9 : 9 ≤ (3 : ℕ) ^ h := Nat.pow_le_pow_right (by decide : 0 < 3) hh
  cases z with
  | zero => simp at hz
  | succ k =>
    have he : 3 ^ h = k * (k + 2) := by nlinarith only [hz]
    have hpos : 1 < k := by
      by_contra! hk
      interval_cases k <;> omega
    have dl : k ∣ 3 ^ h := ⟨_, he⟩
    have dr : k + 2 ∣ 3 ^ h := ⟨k, by simpa [mul_comm] using he⟩
    obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp dl
    obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp dr
    have hi0 : i ≠ 0 := by rintro rfl; simp at hi; omega
    have hj0 : j ≠ 0 := by rintro rfl; simp at hj
    have di : 3 ∣ k := hi ▸ dvd_pow_self _ hi0
    have dj : 3 ∣ k + 2 := hj ▸ dvd_pow_self _ hj0
    omega

/-- A canonical word obtained by copying one nonempty block twice, three
times, or five times cannot satisfy both square conditions, at any length.
For three copies the multiplier lies between consecutive squares. For five
copies, four times the multiplier lies between consecutive squares when
the block has length at least two. -/
theorem no_short_repetition (w : List ℕ) (hw : w.getLast? = some 1)
    (p : ℕ) (hp : p = 2 ∨ p = 3 ∨ p = 5)
    (ha : IsSquare (Nat.ofDigits 3 (List.replicate p w).flatten)) :
    ¬ IsSquare (Nat.ofDigits 3 ((List.replicate p w).flatten.map (· + 1))) := by
  intro hb
  have hne : w ≠ [] := by rintro rfl; simp at hw
  have hp' : p.Prime := by rcases hp with rfl | rfl | rfl <;> decide
  have hmod : p % 3 ≠ 1 := by rcases hp with rfl | rfl | rfl <;> decide
  rcases classify_block w hne p hp' ha hb with h | hex
  · by_cases hlen : w.length = 1
    · obtain ⟨d, rfl⟩ := List.length_eq_one_iff.mp hlen
      have hd : d = 1 := by simpa using hw
      subst d
      obtain ⟨y, hy⟩ := h.2.2
      change 2 = y * y at hy
      by_cases hle : y ≤ 1
      · interval_cases y <;> contradiction
      · have htwo : 2 ≤ y := by omega
        nlinarith only [hy, Nat.mul_self_le_mul_self htwo]
    have hl : 2 ≤ w.length := by have := List.length_pos_iff.mpr hne; omega
    let t := (3 : ℕ) ^ w.length
    have ht : 9 ≤ t := Nat.pow_le_pow_right (by decide : 0 < 3) hl
    obtain ⟨z, hz⟩ := h.1
    change (∑ i ∈ Finset.range p, t ^ i) = z * z at hz
    rcases hp with rfl | rfl | rfl
    · apply three_pow_succ_not_square hl
      exact ⟨z, by simpa [Finset.sum_range_succ, add_comm, t] using hz⟩
    · norm_num [Finset.sum_range_succ] at hz
      by_cases hzlo : z ≤ t
      · nlinarith only [hz, ht, Nat.pow_le_pow_left hzlo 2]
      · have hzhi : t + 1 ≤ z := by omega
        nlinarith only [hz, ht, Nat.pow_le_pow_left hzhi 2]
    · norm_num [Finset.sum_range_succ] at hz
      have hlarge : 2 * t + 3 < t ^ 2 := by
        nlinarith [Nat.mul_le_mul_left t (show 4 ≤ t by omega)]
      by_cases hzlo : 2 * z ≤ 2 * t ^ 2 + t
      · nlinarith only [hz, ht, Nat.pow_le_pow_left hzlo 2]
      · have hzhi : 2 * t ^ 2 + t + 1 ≤ 2 * z := by omega
        nlinarith only [hz, hlarge, Nat.pow_le_pow_left hzhi 2]
  · exact hmod hex.1

private theorem exclude_word (h₁ : H1) (h₂ : H2) (n : ℕ) :
    ∀ w : List ℕ, w.length = n → w.getLast? = some 1 →
      (∀ d ∈ w, d ≤ 1) → IsSquare (Nat.ofDigits 3 w) →
      ¬ IsSquare (Nat.ofDigits 3 (w.map (· + 1))) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro w hn hlast hd ha hb
    by_cases hrep : ∃ (p : ℕ) (v : List ℕ),
        p.Prime ∧ w = (List.replicate p v).flatten
    · obtain ⟨p, v, hp, rfl⟩ := hrep
      have hv : v ≠ [] := by
        rintro rfl
        simp at hlast
      have hvl : v.getLast? = some 1 := by
        obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
        simpa [hj, List.replicate_succ', List.flatten_append,
          List.getLast?_append_of_ne_nil _ hv] using hlast
      have hvd : ∀ d ∈ v, d ≤ 1 := fun d dh =>
        hd d (List.mem_flatten.mpr ⟨v, List.mem_replicate.mpr ⟨hp.ne_zero, rfl⟩, dh⟩)
      rcases classify_block v hv p hp ha hb with hsmall | he
      · have hlt : v.length < n := by
          rw [← hn, repeated_length]
          simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt (List.length_pos_iff.mpr hv)
        exact ih v.length hlt v rfl hvl hvd hsmall.2.1 hsmall.2.2
      · exact h₂ v p hvl hvd hp he.1 he.2.1 he.2.2.1 he.2.2.2
    · exact h₁ w hlast hd (fun p v hp he => hrep ⟨p, v, hp, he⟩) ha hb

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a402459.main := by
  intro h₁ h₂ witness
  obtain ⟨m, hm, hsq, hno, hshift⟩ := witness
  have hd : ∀ d ∈ Nat.digits 3 m, d ≤ 1 := by
    intro d h
    have hlt := Nat.digits_lt_base (by decide : 1 < 3) h
    have hne : d ≠ 2 := fun he => hno (he ▸ h)
    omega
  have hn := (Nat.digits_ne_nil_iff_ne_zero (b := 3)).mpr hm.ne'
  have hlast : (Nat.digits 3 m).getLast? = some 1 := by
    apply (List.getLast_eq_iff_getLast?_eq_some hn).mp
    have hlo := Nat.getLast_digit_ne_zero 3 hm.ne'
    have hhi := hd _ (List.getLast_mem hn)
    omega
  exact exclude_word h₁ h₂ _ _ rfl hlast hd (by rwa [Nat.ofDigits_digits]) hshift

end OMA.R_oeis_a402459_R2
