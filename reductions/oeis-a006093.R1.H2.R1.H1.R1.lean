import OMAReductions.R_oeis_a006093_R1_H2_R1

/-!
For two blocks with equal reciprocal sums, let x be the reciprocal of
that common sum. A block of c denominators between l and u, of sum T,
satisfies l ≤ c*x and 0 ≤ T-c^2*x ≤ (u-l)^2/(4*x).
Comparing the two integral scaled sums yields two tests. When they agree,
a linear equation determines the only possible shift. Otherwise, their
integer difference gives an upper bound for the shift from one block's span.
-/

namespace OMA.R_oeis_a006093_R1_H2_R1_H1_R1

open Finset OMA.S_oeis_a006093

/-- The single shift obtained from the first moments of the unshifted primes. -/
def H1 : Prop :=
  let primeAt (k : ℕ) : ℕ := Nat.nth Nat.Prime (k - 1)
  let momentShift (A B : Finset ℕ) : ℕ :=
    (A.card^2 * (∑ k ∈ B, primeAt k) - B.card^2 * (∑ k ∈ A, primeAt k)) /
      (A.card * B.card * (B.card - A.card))
  let gapConditions (d i j s t : ℕ) : Prop :=
    primeAt s - primeAt i ≤ (t-s) * (primeAt i+d) ∧
    ∀ k ∈ Icc i j ∪ Icc s t, primeAt k+d ∣
      ((Icc i j ∪ Icc s t).erase k).lcm (fun l => primeAt l-primeAt k+(primeAt k-primeAt l))
  ∀ i j s t : ℕ, 0 < i → i ≤ j → j < s → s ≤ t → j-i < t-s →
    let d := momentShift (Icc i j) (Icc s t)
    0 < d → gapConditions d i j s t → intervalSum d 1 i j = intervalSum d 1 s t →
    d = 1 ∧ i = 4 ∧ j = 4 ∧ s = 8 ∧ t = 10

/-- The unequal-moment case, with the discrepancy itself bounding the shift. -/
def H2 : Prop :=
  let primeAt (k : ℕ) : ℕ := Nat.nth Nat.Prime (k - 1)
  let gapConditions (d i j s t : ℕ) : Prop :=
    primeAt s - primeAt i ≤ (t-s) * (primeAt i+d) ∧
    ∀ k ∈ Icc i j ∪ Icc s t, primeAt k+d ∣
      ((Icc i j ∪ Icc s t).erase k).lcm (fun l => primeAt l-primeAt k+(primeAt k-primeAt l))
  ∀ d i j s t : ℕ, 0 < d → 0 < i → i ≤ j → j < s → s ≤ t → j-i < t-s →
    let A := Icc i j
    let B := Icc s t
    let u := B.card^2 * (∑ k ∈ A, (primeAt k + d))
    let v := A.card^2 * (∑ k ∈ B, (primeAt k + d))
    ((v < u ∧ 4*(primeAt i+d)*(u-v) ≤ A.card*B.card^2*(primeAt j-primeAt i)^2) ∨
     (u < v ∧ 4*(primeAt s+d)*(v-u) ≤ B.card*A.card^2*(primeAt t-primeAt s)^2)) →
    gapConditions d i j s t → intervalSum d 1 i j = intervalSum d 1 s t →
    d = 1 ∧ i = 4 ∧ j = 4 ∧ s = 8 ∧ t = 10

lemma harmonic_block (A : Finset ℕ) (f : ℕ → ℚ) (l u x : ℚ)
    (hf : ∀ i ∈ A, 0 < f i) (hb : ∀ i ∈ A, l ≤ f i ∧ f i ≤ u)
    (hx : 0 < x) (hn : x * (∑ i ∈ A, (f i)⁻¹) = 1) :
    l ≤ A.card*x ∧
    0 ≤ (∑ i ∈ A, f i) - (A.card : ℚ)^2*x ∧
    4*x*((∑ i ∈ A, f i) - (A.card : ℚ)^2*x) ≤ (u-l)^2 := by
  let c : ℚ := A.card
  let h := c*x
  have add_lo (i : ℕ) (hi : i ∈ A) : l * (f i)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_iff₀ (hf i hi), one_mul]
    exact (hb i hi).1
  have add_sq (i : ℕ) (hi : i ∈ A) : 2*h ≤ f i + h^2 * (f i)⁻¹ := by
    apply (mul_le_mul_iff_right₀ (hf i hi)).mp
    calc
      f i * (2*h) ≤ (f i)^2 + h^2 := by nlinarith only [sq_nonneg (f i-h)]
      _ = f i * (f i + h^2 * (f i)⁻¹) := by field_simp [(hf i hi).ne'] <;> ring
  have add_span (i : ℕ) (hi : i ∈ A) : f i + (l*u) * (f i)⁻¹ ≤ l+u := by
    apply (mul_le_mul_iff_right₀ (hf i hi)).mp
    calc
      f i * (f i + (l*u) * (f i)⁻¹) = (f i)^2 + l*u := by
        field_simp [(hf i hi).ne'] <;> ring
      _ ≤ f i*(l+u) := by
        nlinarith only [mul_nonneg (sub_nonneg.mpr (hb i hi).1) (sub_nonneg.mpr (hb i hi).2)]
  have lo := Finset.sum_le_sum add_lo
  have sq := Finset.sum_le_sum add_sq
  have span := Finset.sum_le_sum add_span
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.mul_sum] at lo
  rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum] at sq span
  change l * (∑ i ∈ A, (f i)⁻¹) ≤ c at lo
  change c*(2*h) ≤ (∑ i ∈ A, f i) + h^2*(∑ i ∈ A, (f i)⁻¹) at sq
  change (∑ i ∈ A, f i) + (l*u)*(∑ i ∈ A, (f i)⁻¹) ≤ c*(l+u) at span
  have hl : l ≤ c*x := calc
    l = (l * (∑ i ∈ A, (f i)⁻¹))*x := by
      rw [show l * (∑ i ∈ A, (f i)⁻¹) * x = l*(x*(∑ i ∈ A, (f i)⁻¹)) by ring, hn, mul_one]
    _ ≤ c*x := mul_le_mul_of_nonneg_right lo hx.le
  have hxinv : (∑ i ∈ A, (f i)⁻¹) = x⁻¹ := by
    apply (mul_left_cancel₀ hx.ne')
    rw [hn, mul_inv_cancel₀ hx.ne']
  rw [hxinv] at sq span
  have h2 : h^2*x⁻¹ = c^2*x := by dsimp [h]; field_simp [hx.ne'] <;> ring
  rw [h2] at sq
  have hs : 0 ≤ (∑ i ∈ A, f i) - c^2*x := by
    dsimp [h] at sq
    nlinarith only [sq]
  have hspan := mul_le_mul_of_nonneg_right span hx.le
  have simplify : ((∑ i ∈ A, f i) + l*u*x⁻¹)*x = (∑ i ∈ A, f i)*x + l*u := by
    field_simp [hx.ne'] <;> ring
  rw [simplify] at hspan
  refine ⟨hl, hs, ?_⟩
  change 4*x*((∑ i ∈ A, f i)-c^2*x) ≤ (u-l)^2
  nlinarith only [hspan, sq_nonneg (2*c*x-(l+u))]

private lemma linear_shift (a b P Q d : ℕ) (ha : 0 < a) (hab : a < b)
    (h : b^2*(P+a*d) = a^2*(Q+b*d)) :
    d = (a^2*Q-b^2*P)/(a*b*(b-a)) := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab.le
  have hc : 0 < c := by omega
  have key : a^2*Q = (a+c)^2*P + d*(a*(a+c)*c) := by nlinarith only [h]
  rw [show a+c-a=c by omega, key, Nat.add_sub_cancel_left, Nat.mul_div_cancel _ (by positivity)]

private lemma discrepancy (a b P Q lo width x : ℚ) (ha : 0 ≤ a) (hx : 0 < x)
    (hl : lo ≤ a*x) (hn : 0 ≤ Q-b^2*x)
    (hw : 4*x*(P-a^2*x) ≤ width^2) (hd : 0 ≤ b^2*P-a^2*Q) :
    4*lo*(b^2*P-a^2*Q) ≤ a*b^2*width^2 := by
  have upper : b^2*P-a^2*Q ≤ b^2*(P-a^2*x) := by
    nlinarith only [mul_nonneg (sq_nonneg a) hn]
  calc
    4*lo*(b^2*P-a^2*Q) ≤ a*(4*x*(b^2*P-a^2*Q)) := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hl) hd]
    _ ≤ a*(4*x*(b^2*(P-a^2*x))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left upper (by positivity)) ha
    _ = a*b^2*(4*x*(P-a^2*x)) := by ring
    _ ≤ a*b^2*width^2 := mul_le_mul_of_nonneg_left hw (mul_nonneg ha (sq_nonneg b))

private lemma integer_cutoff (a b P Q l W : ℕ) (x : ℚ) (hx : 0 < x)
    (hl : (l : ℚ) ≤ a*x) (hn : 0 ≤ (Q : ℚ)-(b : ℚ)^2*x)
    (hw : 4*x*((P : ℚ)-(a : ℚ)^2*x) ≤ (W : ℚ)^2)
    (hg : a^2*Q ≤ b^2*P) :
    4*l*(b^2*P-a^2*Q) ≤ a*b^2*W^2 := by
  have hc : (a : ℚ)^2*Q ≤ (b : ℚ)^2*P := by exact_mod_cast hg
  have h := discrepancy a b P Q l W x (by positivity) hx hl hn hw (sub_nonneg.mpr hc)
  have e : ((4*l*(b^2*P-a^2*Q) : ℕ) : ℚ) ≤ ((a*b^2*W^2 : ℕ) : ℚ) := by
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_sub hg] using h
  exact_mod_cast e

theorem main : H1 → H2 → OMA.R_oeis_a006093_R1_H2_R1.H1 := by
  intro h1 h2 d i j s t hd hi hij hjs hst hlen hgap hdiv he
  let primeAt (k : ℕ) : ℕ := Nat.nth Nat.Prime (k - 1)
  let momentShift (A B : Finset ℕ) : ℕ :=
    (A.card^2 * (∑ k ∈ B, primeAt k) - B.card^2 * (∑ k ∈ A, primeAt k)) /
      (A.card * B.card * (B.card - A.card))
  let gapConditions (d i j s t : ℕ) : Prop :=
    primeAt s - primeAt i ≤ (t-s) * (primeAt i+d) ∧
    ∀ k ∈ Icc i j ∪ Icc s t, primeAt k+d ∣
      ((Icc i j ∪ Icc s t).erase k).lcm (fun l => primeAt l-primeAt k+(primeAt k-primeAt l))
  let A := Icc i j
  let B := Icc s t
  let w : ℕ → ℕ := fun k => primeAt k + d
  let f : ℕ → ℚ := fun k => (w k : ℚ)
  have aP : 0 < A.card := Finset.card_pos.mpr ⟨i, Finset.mem_Icc.mpr ⟨le_rfl,hij⟩⟩
  have ab : A.card < B.card := by
    dsimp [A,B]
    rw [Nat.card_Icc, Nat.card_Icc]
    omega
  have filters : gapConditions d i j s t := ⟨hgap,hdiv⟩
  have splitSum (I : Finset ℕ) :
      (∑ k ∈ I, w k) = (∑ k ∈ I, primeAt k) + I.card*d := by
    simp [w, Finset.sum_add_distrib, nsmul_eq_mul]
  by_cases eq : B.card^2*(∑ k ∈ A, w k) = A.card^2*(∑ k ∈ B, w k)
  · rw [splitSum A, splitSum B] at eq
    have uniqueShift : d = momentShift A B := linear_shift _ _ _ _ _ aP ab eq
    have once := h1 i j s t hi hij hjs hst hlen
    change 0 < momentShift A B → gapConditions (momentShift A B) i j s t →
      intervalSum (momentShift A B) 1 i j = intervalSum (momentShift A B) 1 s t →
      momentShift A B = 1 ∧ i = 4 ∧ j = 4 ∧ s = 8 ∧ t = 10 at once
    rw [← uniqueShift] at once
    exact once hd filters he
  · have mono : Monotone primeAt :=
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone.comp
        (fun _ _ h => Nat.sub_le_sub_right h 1)
    have positive (k : ℕ) : 0 < f k := by
      change (0 : ℚ) < ((primeAt k+d : ℕ) : ℚ)
      exact_mod_cast (show 0 < primeAt k+d by omega)
    have increasing : Monotone f := by
      intro k l h
      change ((primeAt k+d : ℕ) : ℚ) ≤ ((primeAt l+d : ℕ) : ℚ)
      exact_mod_cast Nat.add_le_add_right (mono h) d
    have heq : (∑ k ∈ A, (f k)⁻¹) = ∑ k ∈ B, (f k)⁻¹ := by
      simpa [intervalSum, A, B, f, w, primeAt, one_div] using he
    have sp : 0 < ∑ k ∈ A, (f k)⁻¹ :=
      Finset.sum_pos (fun k _ => inv_pos.mpr (positive k)) (Finset.card_pos.mp aP)
    let x := (∑ k ∈ A, (f k)⁻¹)⁻¹
    have hx : 0 < x := inv_pos.mpr sp
    have na : x*(∑ k ∈ A, (f k)⁻¹) = 1 := inv_mul_cancel₀ sp.ne'
    have nb : x*(∑ k ∈ B, (f k)⁻¹) = 1 := by rw [← heq]; exact na
    have block (l r : ℕ) (hlr : l ≤ r)
        (normal : x*(∑ k ∈ Icc l r, (f k)⁻¹) = 1) :
        (w l : ℚ) ≤ (Icc l r).card*x ∧
        0 ≤ ((∑ k ∈ Icc l r, w k : ℕ) : ℚ) - ((Icc l r).card : ℚ)^2*x ∧
        4*x*(((∑ k ∈ Icc l r, w k : ℕ) : ℚ) - ((Icc l r).card : ℚ)^2*x)
          ≤ ((primeAt r-primeAt l : ℕ) : ℚ)^2 := by
      have spans : ((primeAt r-primeAt l : ℕ) : ℚ) = f r-f l := by
        simp only [Nat.cast_sub (mono hlr), f, w, Nat.cast_add]
        ring
      rw [spans]
      simpa only [Nat.cast_sum, f] using
        harmonic_block (Icc l r) f (f l) (f r) x (fun k _ => positive k)
          (fun _ hk => ⟨increasing (Finset.mem_Icc.mp hk).1,
            increasing (Finset.mem_Icc.mp hk).2⟩) hx normal
    obtain ⟨la,da,wa⟩ := block i j hij na
    obtain ⟨lb,db,wb⟩ := block s t hst nb
    refine h2 d i j s t hd hi hij hjs hst hlen ?_ filters he
    rcases lt_or_gt_of_ne eq with h | h
    · exact Or.inr ⟨h, integer_cutoff B.card A.card _ _ _ _ x hx lb da wb h.le⟩
    · exact Or.inl ⟨h, integer_cutoff A.card B.card _ _ _ _ x hx la db wa h.le⟩

end OMA.R_oeis_a006093_R1_H2_R1_H1_R1
