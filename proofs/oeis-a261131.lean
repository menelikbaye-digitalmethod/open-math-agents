import OMAStatements.S_oeis_a261131

/-!
# Every integer n > 2 is a sum of three positive decimal palindromes

Proof sketch. For n with enough digits we use three palindromes of lengths
(L, L-1, L-2), or (L, L-2, L-3) for a thin band of numbers with leading digits
near 11 or 12. They are built from the outside in, one layer of digits at a time.
The first palindrome copies the top digit of the remaining target. The second
takes 9 minus the previous digit of the third. The third fixes the low digit.
An explicit numeric invariant on the remaining target makes the layer step
a plain linear identity; even lengths need a few alternative digit choices.
Small base cases and small n are finite checks.
-/

namespace OMA.P_oeis_a261131

def IsPal (m : ℕ) : Prop := (Nat.digits 10 m).reverse = Nat.digits 10 m

/-- palindromic digit string of length `l` (leading zeros allowed) with value `x` -/
def PS (l x : ℕ) : Prop :=
  ∃ L : List ℕ, L.length = l ∧ L.reverse = L ∧ (∀ d ∈ L, d < 10) ∧ Nat.ofDigits 10 L = x

theorem ps_zero : PS 0 0 := ⟨[], rfl, rfl, by simp, rfl⟩

theorem ps_one {d : ℕ} (hd : d < 10) : PS 1 d :=
  ⟨[d], rfl, rfl, by simpa using hd, by simp [Nat.ofDigits]⟩

theorem ps_wrap {l x d : ℕ} (h : PS l x) (hd : d < 10) :
    PS (l + 2) (d + 10 * x + d * 10 ^ (l + 1)) := by
  obtain ⟨L, hlen, hrev, hdig, hval⟩ := h
  refine ⟨d :: (L ++ [d]), ?_, ?_, ?_, ?_⟩
  · simp [hlen]
  · simp [hrev]
  · intro e he
    simp only [List.mem_cons, List.mem_append, List.mem_nil_iff, or_false] at he
    rcases he with rfl | he | rfl
    · exact hd
    · exact hdig e he
    · exact hd
  · rw [Nat.ofDigits_cons, Nat.ofDigits_append, hval, hlen]
    simp [Nat.ofDigits, pow_succ]
    ring

theorem ps_pal {l x d : ℕ} (h : PS l x) (hd1 : 1 ≤ d) (hd : d < 10) :
    IsPal (d + 10 * x + d * 10 ^ (l + 1)) := by
  obtain ⟨L, hlen, hrev, hdig, hval⟩ := h
  have key : Nat.ofDigits 10 (d :: (L ++ [d])) = d + 10 * x + d * 10 ^ (l + 1) := by
    rw [Nat.ofDigits_cons, Nat.ofDigits_append, hval, hlen]
    simp [Nat.ofDigits, pow_succ]
    ring
  have hd' : Nat.digits 10 (d + 10 * x + d * 10 ^ (l + 1)) = d :: (L ++ [d]) := by
    rw [← key]
    apply Nat.digits_ofDigits 10 (by norm_num)
    · intro e he
      simp only [List.mem_cons, List.mem_append, List.mem_nil_iff, or_false] at he
      rcases he with rfl | he | rfl
      · exact hd
      · exact hdig e he
      · exact hd
    · intro _
      simp
      omega
  unfold IsPal
  rw [hd']
  simp [hrev]

theorem pal_digit {d : ℕ} (hd1 : 1 ≤ d) (hd : d < 10) : IsPal d := by
  unfold IsPal
  rw [Nat.digits_of_lt 10 d (by omega) hd]
  rfl

def Rep (l T : ℕ) : Prop := ∃ X Y Z, PS l X ∧ PS (l - 1) Y ∧ PS (l - 2) Z ∧ X + Y + Z = T

theorem rep_step {l T x y z : ℕ} (hl : 2 ≤ l) (h : Rep l T) (hx : x < 10) (hy : y < 10)
    (hz : z < 10) :
    Rep (l + 2) (x + x * 10 ^ (l + 1) + (y + y * 10 ^ l) + (z + z * 10 ^ (l - 1)) + 10 * T) := by
  obtain ⟨X, Y, Z, hX, hY, hZ, hs⟩ := h
  have hY' := ps_wrap hY hy
  have hZ' := ps_wrap hZ hz
  have e1 : l - 1 + 2 = l + 2 - 1 := by omega
  have e2 : l - 2 + 2 = l + 2 - 2 := by omega
  have e3 : l - 1 + 1 = l := by omega
  have e4 : l - 2 + 1 = l - 1 := by omega
  rw [e1, e3] at hY'
  rw [e2, e4] at hZ'
  refine ⟨_, _, _, ps_wrap hX hx, hY', hZ', ?_⟩
  rw [← hs]
  ring

def RepS (s l T : ℕ) : Prop :=
  ∃ X Y Z, PS l X ∧ PS (l - s) Y ∧ PS (l - s - 1) Z ∧ X + Y + Z = T

theorem repS_step {s l T x y z : ℕ} (hl : s + 1 ≤ l) (h : RepS s l T) (hx : x < 10)
    (hy : y < 10) (hz : z < 10) :
    RepS s (l + 2) (x + x * 10 ^ (l + 1) + (y + y * 10 ^ (l + 1 - s)) +
      (z + z * 10 ^ (l - s)) + 10 * T) := by
  obtain ⟨X, Y, Z, hX, hY, hZ, hs⟩ := h
  have hY' := ps_wrap hY hy
  have hZ' := ps_wrap hZ hz
  have e1 : l - s + 2 = l + 2 - s := by omega
  have e2 : l - s - 1 + 2 = l + 2 - s - 1 := by omega
  have e3 : l - s + 1 = l + 1 - s := by omega
  have e4 : l - s - 1 + 1 = l - s := by omega
  rw [e1, e3] at hY'
  rw [e2, e4] at hZ'
  refine ⟨_, _, _, ps_wrap hX hx, hY', hZ', ?_⟩
  rw [← hs]
  ring

def Inv (s l : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ r pc cl : ℕ, r < 10 ^ l → P pc → cl ≤ 2 →
    ∃ T, RepS s l T ∧ T + pc * 10 ^ (l - s - 1) + cl = r + 10 ^ (l - s)

theorem decompN (r N : ℕ) (hN : 0 < N) (hr : r < 100 * N) :
    ∃ t m u, r = N * t * 10 + 10 * m + u ∧ t ≤ 9 ∧ m < N ∧ u ≤ 9 := by
  refine ⟨r / (10 * N), (r % (10 * N)) / 10, (r % (10 * N)) % 10, ?_, ?_, ?_, ?_⟩
  · have h1 := Nat.div_add_mod r (10 * N)
    have h2 := Nat.div_add_mod (r % (10 * N)) 10
    have h3 : 10 * N * (r / (10 * N)) = N * (r / (10 * N)) * 10 := by ring
    omega
  · have : r / (10 * N) < 10 := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      linarith
    omega
  · have : r % (10 * N) < 10 * N := Nat.mod_lt _ (by omega)
    omega
  · omega

/-- powers bookkeeping for level `l = s + 2 + k` -/
theorem pows (s k : ℕ) (hs : 1 ≤ s) :
    10 ^ (s + 2 + k + 2) = 100 * 10 ^ (s + 2 + k) ∧
    10 ^ (s + 2 + k + 1) = 10 * 10 ^ (s + 2 + k) ∧
    10 ^ (s + 2 + k + 2 - s) = 1000 * 10 ^ (k + 1) ∧
    10 ^ (s + 2 + k + 2 - s - 1) = 100 * 10 ^ (k + 1) ∧
    10 ^ (s + 2 + k + 1 - s) = 100 * 10 ^ (k + 1) ∧
    10 ^ (s + 2 + k - s) = 10 * 10 ^ (k + 1) ∧
    10 ^ (s + 2 + k - s - 1) = 10 ^ (k + 1) ∧
    100 * 10 ^ (k + 1) ≤ 10 ^ (s + 2 + k) ∧ 10 ≤ 10 ^ (k + 1) := by
  refine ⟨by ring, by ring, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show s + 2 + k + 2 - s = k + 1 + 3 by omega]; ring
  · rw [show s + 2 + k + 2 - s - 1 = k + 1 + 2 by omega]; ring
  · rw [show s + 2 + k + 1 - s = k + 1 + 2 by omega]; ring
  · rw [show s + 2 + k - s = k + 1 + 1 by omega]; ring
  · rw [show s + 2 + k - s - 1 = k + 1 by omega]
  · have e : 10 ^ (s + 2 + k) = 10 ^ (k + 1) * 10 ^ (s + 1) := by
      rw [← pow_add]; ring_nf
    have : 100 ≤ 10 ^ (s + 1) := by
      calc 100 = 10 ^ 2 := by norm_num
        _ ≤ 10 ^ (s + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [e, mul_comm]
    exact Nat.mul_le_mul_left _ this
  · calc 10 = 10 ^ 1 := by norm_num
      _ ≤ 10 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- core identity, generic in the digit choices -/
theorem inv_assemble {s l T' x y z G : ℕ} (hl : s + 1 ≤ l) (h : RepS s l T') (hx : x < 10)
    (hy : y < 10) (hz : z < 10)
    (hG : x + x * 10 ^ (l + 1) + (y + y * 10 ^ (l + 1 - s)) + (z + z * 10 ^ (l - s)) + 10 * T' = G) :
    RepS s (l + 2) G := by
  rw [← hG]; exact repS_step hl h hx hy hz

theorem inv_step_odd (s l : ℕ) (hs : 1 ≤ s) (hl : s + 2 ≤ l) (h : Inv s l (· ≤ 9)) : Inv s (l + 2) (· ≤ 9) := by
  intro r pc cl hr hpc hcl
  obtain ⟨k, rfl⟩ : ∃ k, l = s + 2 + k := ⟨l - s - 2, by omega⟩
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, hNW, hW⟩ := pows s k hs
  set W := 10 ^ (k + 1)
  set N := 10 ^ (s + 2 + k)
  rw [p1] at hr
  obtain ⟨t, m, u, hrd, ht, hm, hu⟩ := decompN r N (by omega) hr
  set c := (u + pc + 21 - t - cl) % 10 with hc
  set cl' := (t + (9 - pc) + c + cl) / 10 with hcl'
  have hlow : t + (9 - pc) + c + cl = u + 10 * cl' := by omega
  have hc9 : c ≤ 9 := by omega
  have hcl2 : cl' ≤ 2 := by omega
  obtain ⟨T', hT'rep, hT'⟩ := h m c cl' hm hc9 hcl2
  rw [p7, p6] at hT'
  refine ⟨_, inv_assemble (by omega) hT'rep (x := t) (y := 9 - pc) (z := c) (by omega)
    (by omega) (by omega) rfl, ?_⟩
  rw [p2, p5, p6, p3, p4]
  have hq : (9 - pc) * W + pc * W = 9 * W := by
    rw [← add_mul]; congr 1; omega
  have e1 : t * (10 * N) = N * t * 10 := by ring
  have e2 : (9 - pc) * (100 * W) = (9 - pc) * W * 100 := by ring
  have e3 : c * (10 * W) = c * W * 10 := by ring
  have e4 : pc * (100 * W) = pc * W * 100 := by ring
  rw [e1, e2, e3, e4]
  omega

theorem inv_step_even (s l : ℕ) (hs : 1 ≤ s) (hl : s + 2 ≤ l) (h : Inv s l (fun p => 1 ≤ p ∧ p ≤ 8)) :
    Inv s (l + 2) (fun p => 1 ≤ p ∧ p ≤ 8) := by
  intro r pc cl hr hpc hcl
  obtain ⟨hpc1, hpc8⟩ := hpc
  obtain ⟨k, rfl⟩ : ∃ k, l = s + 2 + k := ⟨l - s - 2, by omega⟩
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, hNW, hW⟩ := pows s k hs
  set W := 10 ^ (k + 1)
  set N := 10 ^ (s + 2 + k)
  rw [p1] at hr
  obtain ⟨t, m, u, hrd, ht, hm, hu⟩ := decompN r N (by omega) hr
  set c := (u + pc + 21 - t - cl) % 10 with hc
  set cl' := (t + (9 - pc) + c + cl) / 10 with hcl'
  have hlow : t + (9 - pc) + c + cl = u + 10 * cl' := by omega
  have hc9 : c ≤ 9 := by omega
  have hcl2 : cl' ≤ 2 := by omega
  have e1 : t * (10 * N) = N * t * 10 := by ring
  have e4 : pc * (100 * W) = pc * W * 100 := by ring
  have hpcW : pc * W ≤ 8 * W := Nat.mul_le_mul_right _ hpc8
  have hpcW1 : W ≤ pc * W := by nlinarith
  -- choose inner state and outer digits
  by_cases hc0 : c = 0
  · by_cases hmA : m + W < N
    · obtain ⟨T', hT'rep, hT'⟩ := h (m + W) 1 cl' (by omega) ⟨le_refl _, by norm_num⟩ hcl2
      rw [p7, p6] at hT'
      refine ⟨_, inv_assemble (by omega) hT'rep (x := t) (y := 9 - pc) (z := c) (by omega)
        (by omega) (by omega) rfl, ?_⟩
      rw [p2, p5, p6, p3, p4]
      have hq : (9 - pc) * W + pc * W = 9 * W := by
        rw [← add_mul]; congr 1; omega
      have e2 : (9 - pc) * (100 * W) = (9 - pc) * W * 100 := by ring
      have e3 : c * (10 * W) = c * W * 10 := by ring
      have e5 : c * W = 0 := by rw [hc0]; ring
      rw [e1, e2, e3, e4]
      omega
    · have hcl1 : cl' ≤ 1 := by omega
      obtain ⟨T', hT'rep, hT'⟩ := h (m - 18 * W) 1 (cl' + 1) (by omega) ⟨le_refl _, by norm_num⟩
        (by omega)
      rw [p7, p6] at hT'
      refine ⟨_, inv_assemble (by omega) hT'rep (x := t) (y := 10 - pc) (z := 9) (by omega)
        (by omega) (by omega) rfl, ?_⟩
      rw [p2, p5, p6, p3, p4]
      have hq : (10 - pc) * W + pc * W = 10 * W := by
        rw [← add_mul]; congr 1; omega
      have e2 : (10 - pc) * (100 * W) = (10 - pc) * W * 100 := by ring
      rw [e1, e2, e4]
      omega
  · by_cases hc9' : c = 9
    · by_cases hmA : W ≤ m
      · obtain ⟨T', hT'rep, hT'⟩ := h (m - W) 8 cl' (by omega) ⟨by norm_num, le_refl _⟩ hcl2
        rw [p7, p6] at hT'
        refine ⟨_, inv_assemble (by omega) hT'rep (x := t) (y := 9 - pc) (z := c) (by omega)
          (by omega) (by omega) rfl, ?_⟩
        rw [p2, p5, p6, p3, p4]
        have hq : (9 - pc) * W + pc * W = 9 * W := by
          rw [← add_mul]; congr 1; omega
        have e2 : (9 - pc) * (100 * W) = (9 - pc) * W * 100 := by ring
        have e3 : c * (10 * W) = c * W * 10 := by ring
        have e5 : c * W = 9 * W := by rw [hc9']
        rw [e1, e2, e3, e4]
        omega
      · have hcl1 : 1 ≤ cl' := by omega
        obtain ⟨T', hT'rep, hT'⟩ := h (m + 11 * W) 1 (cl' - 1) (by omega) ⟨le_refl _, by norm_num⟩
          (by omega)
        rw [p7, p6] at hT'
        refine ⟨_, inv_assemble (by omega) hT'rep (x := t) (y := 8 - pc) (z := 0) (by omega)
          (by omega) (by omega) rfl, ?_⟩
        rw [p2, p5, p6, p3, p4]
        have hq : (8 - pc) * W + pc * W = 8 * W := by
          rw [← add_mul]; congr 1; omega
        have e2 : (8 - pc) * (100 * W) = (8 - pc) * W * 100 := by ring
        rw [e1, e2, e4]
        omega
    · obtain ⟨T', hT'rep, hT'⟩ := h m c cl' hm ⟨by omega, by omega⟩ hcl2
      rw [p7, p6] at hT'
      refine ⟨_, inv_assemble (by omega) hT'rep (x := t) (y := 9 - pc) (z := c) (by omega)
        (by omega) (by omega) rfl, ?_⟩
      rw [p2, p5, p6, p3, p4]
      have hq : (9 - pc) * W + pc * W = 9 * W := by
        rw [← add_mul]; congr 1; omega
      have e2 : (9 - pc) * (100 * W) = (9 - pc) * W * 100 := by ring
      have e3 : c * (10 * W) = c * W * 10 := by ring
      have hcW : c * W ≤ 9 * W := Nat.mul_le_mul_right _ hc9
      rw [e1, e2, e3, e4]
      omega

theorem rep13 {a b c d : ℕ} (ha : a < 10) (hb : b < 10) (hc : c < 10) (hd : d < 10) :
    RepS 1 3 (101 * a + 10 * b + 11 * c + d) := by
  refine ⟨_, _, _, ps_wrap (ps_one hb) ha, ps_wrap ps_zero hc, ps_one hd, ?_⟩
  norm_num
  ring

theorem rep13' (T : ℕ) (h1 : 8 ≤ T) (h2 : T ≤ 1099) : RepS 1 3 T := by
  by_cases hA : T ≤ 1009
  · by_cases hR : T % 101 ≤ 99
    · have := rep13 (a := T / 101) (b := T % 101 / 10) (c := 0) (d := T % 101 % 10)
        (by omega) (by omega) (by omega) (by omega)
      convert this using 1 <;> omega
    · have := rep13 (a := T / 101) (b := 8) (c := 1) (d := 9)
        (by omega) (by omega) (by omega) (by omega)
      convert this using 1 <;> omega
  · by_cases h19 : T = 1099
    · have := rep13 (a := 9) (b := 9) (c := 9) (d := 1)
        (by omega) (by omega) (by omega) (by omega)
      convert this using 1 <;> omega
    · by_cases hq : (T - 909) / 10 - 9 ≤ (T - 909) % 10
      · have := rep13 (a := 9) (b := 9) (c := (T - 909) / 10 - 9)
          (d := (T - 909) % 10 - ((T - 909) / 10 - 9)) (by omega) (by omega) (by omega) (by omega)
        convert this using 1 <;> omega
      · have := rep13 (a := 9) (b := 8) (c := (T - 909) / 10 - 9)
          (d := (T - 909) % 10 + 10 - ((T - 909) / 10 - 9)) (by omega) (by omega) (by omega)
          (by omega)
        convert this using 1 <;> omega

theorem base13 : Inv 1 3 (· ≤ 9) := by
  intro r pc cl hr hpc hcl
  refine ⟨r + 100 - 10 * pc - cl, rep13' _ (by norm_num at hr; omega) (by norm_num at hr; omega), ?_⟩
  norm_num
  omega

theorem rep12 (T : ℕ) (h1 : T ≤ 108) (h2 : T % 11 ≤ 9) : RepS 1 2 T := by
  refine ⟨_, _, _, ps_wrap ps_zero (d := T / 11) (by omega), ps_one (d := T % 11) (by omega),
    ps_zero, ?_⟩
  norm_num
  omega

theorem rep23 (T : ℕ) (h1 : T ≤ 1008) (h2 : T % 101 ≤ 99) : RepS 2 3 T := by
  refine ⟨_, _, _, ps_wrap (ps_one (d := T % 101 / 10) (by omega)) (d := T / 101) (by omega),
    ps_one (d := T % 101 % 10) (by omega), ps_zero, ?_⟩
  norm_num
  omega

theorem rep24 (T : ℕ) (h1 : T ≤ 10107) (h2 : T % 11 ≤ 9) : RepS 2 4 T := by
  by_cases hw : T / 11 ≤ 909
  · refine ⟨_, _, _, ps_wrap (ps_wrap ps_zero (d := T / 11 % 91 / 10) (by omega))
      (d := T / 11 / 91) (by omega), ps_wrap ps_zero (d := T / 11 % 91 % 10) (by omega),
      ps_one (d := T % 11) (by omega), ?_⟩
    norm_num
    omega
  · refine ⟨_, _, _, ps_wrap (ps_wrap ps_zero (d := 9) (by omega))
      (d := 9) (by omega), ps_wrap ps_zero (d := T / 11 - 909) (by omega),
      ps_one (d := T % 11) (by omega), ?_⟩
    norm_num
    omega

private theorem base14_step {x y z T' : ℕ} (hx : x < 10) (hy : y < 10) (hz : z < 10)
    (h1 : T' ≤ 108) (h2 : T' % 11 ≤ 9) :
    RepS 1 4 (1001 * x + 101 * y + 11 * z + 10 * T') := by
  have := repS_step (s := 1) (l := 2) (by omega) (rep12 T' h1 h2) hx hy hz
  convert this using 1
  norm_num
  ring

private theorem base14_S (S : ℕ) (h1 : 90 ≤ S) (h2 : S ≤ 1089) (h3 : S % 11 ≠ 1) :
    ∃ z T', z < 10 ∧ T' ≤ 108 ∧ T' % 11 ≤ 9 ∧ 11 * z + 10 * T' = S := by
  set z := S % 10
  set T' := (S - 11 * z) / 10
  have hsum : 11 * z + 10 * T' = S := by omega
  exact ⟨z, T', by omega, by omega, by omega, hsum⟩

private theorem base14_R (R : ℕ) (h1 : 198 ≤ R) (h2 : R ≤ 1890) :
    ∃ y z T', y < 10 ∧ z < 10 ∧ T' ≤ 108 ∧ T' % 11 ≤ 9 ∧
      101 * y + 11 * z + 10 * T' = R := by
  set y0 := min 8 ((R - 191) / 101)
  by_cases hmod : (R - 101 * y0) % 11 ≠ 1
  · obtain ⟨z, T', hz, hT1, hT2, hsum⟩ := base14_S (R - 101 * y0) (by omega) (by omega) hmod
    exact ⟨y0, z, T', by omega, hz, hT1, hT2, by omega⟩
  · obtain ⟨z, T', hz, hT1, hT2, hsum⟩ :=
      base14_S (R - 101 * (y0 + 1)) (by omega) (by omega) (by omega)
    exact ⟨y0 + 1, z, T', by omega, hz, hT1, hT2, by omega⟩

private theorem base14_rep (T : ℕ) (h1 : 198 ≤ T) (h2 : T ≤ 10899) : RepS 1 4 T := by
  set x := min 9 ((T - 198) / 1001)
  obtain ⟨y, z, T', hy, hz, hT1, hT2, hsum⟩ := base14_R (T - 1001 * x) (by omega) (by omega)
  have := base14_step (x := x) (y := y) (z := z) (T' := T') (by omega) hy hz hT1 hT2
  convert this using 1
  omega

theorem base14 : Inv 1 4 (fun p => 1 ≤ p ∧ p ≤ 8) := by
  intro r pc cl hr hpc hcl
  refine ⟨r + 1000 - 100 * pc - cl,
    base14_rep _ (by norm_num at hr; omega) (by norm_num at hr; omega), ?_⟩
  norm_num
  omega

private theorem base25_assemble {T x y z T' : ℕ} (hx : x < 10) (hy : y < 10) (hz : z < 10)
    (h1 : T' ≤ 1008) (h2 : T' % 101 ≤ 99)
    (heq : 10001 * x + 101 * y + 11 * z + 10 * T' = T) : RepS 2 5 T := by
  have h := repS_step (s := 2) (l := 3) (by omega) (rep23 T' h1 h2) hx hy hz
  convert h using 1
  omega

private theorem base25_rem (R : ℕ) (h1 : 98 ≤ R) (h2 : R ≤ 10990) :
    ∃ y z T', y < 10 ∧ z < 10 ∧ T' ≤ 1008 ∧ T' % 101 ≤ 99 ∧
      101 * y + 11 * z + 10 * T' = R := by
  by_cases hR : R ≤ 10080
  · by_cases hmod : ((R - 11 * (R % 10)) / 10) % 101 ≤ 99
    · exact ⟨0, R % 10, (R - 11 * (R % 10)) / 10, by omega, by omega, by omega, hmod, by omega⟩
    · exact ⟨1, (R + 9) % 10, (R - 101 - 11 * ((R + 9) % 10)) / 10,
        by omega, by omega, by omega, by omega, by omega⟩
  · by_cases hmod : ((R - 909 - 11 * ((R + 1) % 10)) / 10) % 101 ≤ 99
    · exact ⟨9, (R + 1) % 10, (R - 909 - 11 * ((R + 1) % 10)) / 10,
        by omega, by omega, by omega, hmod, by omega⟩
    · exact ⟨8, (R + 2) % 10, (R - 808 - 11 * ((R + 2) % 10)) / 10,
        by omega, by omega, by omega, by omega, by omega⟩

private theorem base25_rep (T : ℕ) (h1 : 98 ≤ T) (h2 : T ≤ 100999) : RepS 2 5 T := by
  by_cases hT : T < 90107
  · obtain ⟨y, z, T', hy, hz, hT1, hT2, hEq⟩ :=
      base25_rem (T - 10001 * ((T - 98) / 10001)) (by omega) (by omega)
    exact base25_assemble (x := (T - 98) / 10001) (y := y) (z := z) (T' := T')
      (by omega) hy hz hT1 hT2 (by omega)
  · obtain ⟨y, z, T', hy, hz, hT1, hT2, hEq⟩ :=
      base25_rem (T - 90009) (by omega) (by omega)
    exact base25_assemble (x := 9) (y := y) (z := z) (T' := T')
      (by omega) hy hz hT1 hT2 (by omega)

theorem base25 : Inv 2 5 (· ≤ 9) := by
  intro r pc cl hr hpc hcl
  refine ⟨r + 1000 - 100 * pc - cl,
    base25_rep _ (by norm_num at hr; omega) (by norm_num at hr; omega), ?_⟩
  norm_num
  omega

private theorem base26_step {T' x y z : ℕ} (h1 : T' ≤ 10107) (h2 : T' % 11 ≤ 9)
    (hx : x < 10) (hy : y < 10) (hz : z < 10) :
    RepS 2 6 (100001 * x + 1001 * y + 101 * z + 10 * T') := by
  have h := repS_step (s := 2) (l := 4) (by omega) (rep24 T' h1 h2) hx hy hz
  convert h using 1
  norm_num
  ring

private theorem base26_rem (R : ℕ) (h1 : 1910 ≤ R) (h2 : R ≤ 108990) :
    ∃ y z T', y < 10 ∧ z < 10 ∧ T' ≤ 10107 ∧ T' % 11 ≤ 9 ∧
      1001 * y + 101 * z + 10 * T' = R := by
  by_cases hR : R ≤ 101070
  · set z := (R + 9) % 10
    set T1 := (R - 1001 - 101 * z) / 10
    by_cases hm : T1 % 11 ≤ 9
    · exact ⟨1, z, T1, by omega, by omega, by omega, hm, by omega⟩
    · by_cases hz9 : z < 9
      · exact ⟨0, z + 1, T1 + 90, by omega, by omega, by omega, by omega, by omega⟩
      · exact ⟨0, 0, T1 + 191, by omega, by omega, by omega, by omega, by omega⟩
  · set z := (R + 2) % 10
    set T1 := (R - 8008 - 101 * z) / 10
    by_cases hm : T1 % 11 ≤ 9
    · exact ⟨8, z, T1, by omega, by omega, by omega, hm, by omega⟩
    · by_cases hz0 : 0 < z
      · exact ⟨9, z - 1, T1 - 90, by omega, by omega, by omega, by omega, by omega⟩
      · exact ⟨9, 9, T1 - 191, by omega, by omega, by omega, by omega, by omega⟩

private theorem base26_rep (T : ℕ) (h1 : 1910 ≤ T) (h2 : T ≤ 1008999) : RepS 2 6 T := by
  by_cases hT : 901919 ≤ T
  · obtain ⟨y, z, T', hy, hz, hT1, hT2, hEq⟩ :=
      base26_rem (T - 900009) (by omega) (by omega)
    have h := base26_step hT1 hT2 (x := 9) (by omega) hy hz
    convert h using 1
    omega
  · set x := (T - 1910) / 100001
    have hx : x < 10 := by omega
    have hR1 : 1910 ≤ T - 100001 * x := by omega
    have hR2 : T - 100001 * x ≤ 108990 := by omega
    obtain ⟨y, z, T', hy, hz, hT1, hT2, hEq⟩ := base26_rem (T - 100001 * x) hR1 hR2
    have h := base26_step hT1 hT2 hx hy hz
    convert h using 1
    omega

theorem base26 : Inv 2 6 (fun p => 1 ≤ p ∧ p ≤ 8) := by
  intro r pc cl hr hpc hcl
  refine ⟨r + 10000 - pc * 1000 - cl,
    base26_rep _ (by norm_num at hr; omega) (by norm_num at hr; omega), ?_⟩
  norm_num
  omega

theorem inv_weaken {s l : ℕ} {P Q : ℕ → Prop} (h : Inv s l P) (hPQ : ∀ p, Q p → P p) :
    Inv s l Q := fun r pc cl hr hq hcl => h r pc cl hr (hPQ pc hq) hcl

theorem inv_odd_chain (s l0 : ℕ) (hs : 1 ≤ s) (hl0 : s + 2 ≤ l0) (h0 : Inv s l0 (· ≤ 9)) :
    ∀ k, Inv s (l0 + 2 * k) (· ≤ 9) := by
  intro k
  induction k with
  | zero => simpa using h0
  | succ k ih =>
    have := inv_step_odd s (l0 + 2 * k) hs (by omega) ih
    rw [show l0 + 2 * (k + 1) = l0 + 2 * k + 2 by ring]
    exact this

theorem inv_even_chain (s l0 : ℕ) (hs : 1 ≤ s) (hl0 : s + 2 ≤ l0)
    (h0 : Inv s l0 (fun p => 1 ≤ p ∧ p ≤ 8)) :
    ∀ k, Inv s (l0 + 2 * k) (fun p => 1 ≤ p ∧ p ≤ 8) := by
  intro k
  induction k with
  | zero => simpa using h0
  | succ k ih =>
    have := inv_step_even s (l0 + 2 * k) hs (by omega) ih
    rw [show l0 + 2 * (k + 1) = l0 + 2 * k + 2 by ring]
    exact this

theorem inv_all (s l : ℕ) (hs : 1 ≤ s) (hl : s + 2 ≤ l)
    (hodd : Inv s (s + 2) (· ≤ 9)) (heven : Inv s (s + 3) (fun p => 1 ≤ p ∧ p ≤ 8)) :
    Inv s l (fun p => 1 ≤ p ∧ p ≤ 8) := by
  obtain ⟨k, hk⟩ : ∃ k, l = s + 2 + 2 * k ∨ l = s + 3 + 2 * k := by
    refine ⟨(l - s - 2) / 2, ?_⟩
    omega
  rcases hk with rfl | rfl
  · exact inv_weaken (inv_odd_chain s (s + 2) hs le_rfl hodd k) (fun p hp => by omega)
  · exact inv_even_chain s (s + 3) hs (by omega) heven k

/-- assembling three genuine palindromes from an inner representation -/
theorem top_assemble {s L r pc cl t m u T' : ℕ} (hs : 1 ≤ s) (hL : s + 3 ≤ L)
    (hr : r = 10 ^ (L - 2) * t * 10 + 10 * m + u) (ht1 : 1 ≤ t) (ht : t ≤ 9) (hu : u ≤ 9)
    (hpc : pc ≤ 8) (hcl : cl ≤ 2)
    (hc1 : 1 ≤ (u + pc + 21 - t - cl) % 10)
    (hrep : RepS s (L - 2) T')
    (hT' : T' + (u + pc + 21 - t - cl) % 10 * 10 ^ (L - 2 - s - 1) +
      (t + (9 - pc) + (u + pc + 21 - t - cl) % 10 + cl) / 10 = m + 10 ^ (L - 2 - s)) :
    ∃ p q w : ℕ, 0 < p ∧ 0 < q ∧ 0 < w ∧ IsPal p ∧ IsPal q ∧ IsPal w ∧
      p + q + w + pc * 10 ^ (L - s - 1) + cl = r + 10 ^ (L - s) := by
  obtain ⟨k, rfl⟩ : ∃ k, L = s + 3 + k := ⟨L - s - 3, by omega⟩
  set c := (u + pc + 21 - t - cl) % 10 with hc
  set cl' := (t + (9 - pc) + c + cl) / 10 with hcl'
  have hlow : t + (9 - pc) + c + cl = u + 10 * cl' := by omega
  obtain ⟨X, Y, Z, hX, hY, hZ, hs'⟩ := hrep
  set W := 10 ^ k with hW
  set N := 10 ^ (s + 3 + k - 2) with hN
  have q1 : 10 ^ (s + 3 + k - 2 + 1) = 10 * N := by rw [hN]; ring
  have q2 : 10 ^ (s + 3 + k - 2 - s + 1) = 100 * W := by
    rw [show s + 3 + k - 2 - s + 1 = k + 2 by omega, hW]; ring
  have q3 : 10 ^ (s + 3 + k - 2 - s - 1 + 1) = 10 * W := by
    rw [show s + 3 + k - 2 - s - 1 + 1 = k + 1 by omega, hW]; ring
  have q4 : 10 ^ (s + 3 + k - s) = 1000 * W := by
    rw [show s + 3 + k - s = k + 3 by omega, hW]; ring
  have q5 : 10 ^ (s + 3 + k - s - 1) = 100 * W := by
    rw [show s + 3 + k - s - 1 = k + 2 by omega, hW]; ring
  have q6 : 10 ^ (s + 3 + k - 2 - s - 1) = W := by
    rw [show s + 3 + k - 2 - s - 1 = k by omega]
  have q7 : 10 ^ (s + 3 + k - 2 - s) = 10 * W := by
    rw [show s + 3 + k - 2 - s = k + 1 by omega, hW]; ring
  have hc9 : c ≤ 9 := by omega
  have hP := ps_pal hX ht1 (by omega)
  have hQ := ps_pal hY (d := 9 - pc) (by omega) (by omega)
  have hR := ps_pal hZ (d := c) hc1 (by omega)
  rw [q1] at hP
  rw [q2] at hQ
  rw [q3] at hR
  refine ⟨_, _, _, by positivity, by omega, by omega, hP, hQ, hR, ?_⟩
  rw [q4, q5]
  rw [q6, q7] at hT'
  have hqW : (9 - pc) * W + pc * W = 9 * W := by
    rw [← add_mul]; congr 1; omega
  have e1 : t * (10 * N) = N * t * 10 := by ring
  have e2 : (9 - pc) * (100 * W) = (9 - pc) * W * 100 := by ring
  have e3 : c * (10 * W) = c * W * 10 := by ring
  have e4 : pc * (100 * W) = pc * W * 100 := by ring
  rw [e1, e2, e3, e4]
  omega

theorem inv1 (l : ℕ) (hl : 3 ≤ l) : Inv 1 l (fun p => 1 ≤ p ∧ p ≤ 8) := by
  obtain ⟨k, hk⟩ : ∃ k, l = 3 + 2 * k ∨ l = 4 + 2 * k := ⟨(l - 3) / 2, by omega⟩
  rcases hk with rfl | rfl
  · exact inv_weaken (inv_odd_chain 1 3 le_rfl (by norm_num) base13 k) (fun p hp => by omega)
  · exact inv_even_chain 1 4 le_rfl (by norm_num) base14 k

theorem inv2 (l : ℕ) (hl : 5 ≤ l) : Inv 2 l (fun p => 1 ≤ p ∧ p ≤ 8) := by
  obtain ⟨k, hk⟩ : ∃ k, l = 5 + 2 * k ∨ l = 6 + 2 * k := ⟨(l - 5) / 2, by omega⟩
  rcases hk with rfl | rfl
  · exact inv_weaken (inv_odd_chain 2 5 (by norm_num) (by norm_num) base25 k)
      (fun p hp => by omega)
  · exact inv_even_chain 2 6 (by norm_num) (by norm_num) base26 k

theorem glue {s L n pc cl e t g v u Q Q' Kd B : ℕ} (hs : 1 ≤ s) (hL : s + 3 ≤ L)
    (hQ : Q = 10 * Q') (hN : 10 ^ (L - 2) = Kd * Q) (hB : 10 ^ (L - s - 1) = B)
    (hB10 : 10 ^ (L - s) = 10 * B)
    (he : e = 10 * Kd * t + g) (hg : g < 10 * Kd) (hv : v < Q') (hu : u ≤ 9)
    (hr : n + pc * B + cl = e * Q + 10 * v + u + 10 * B)
    (ht1 : 1 ≤ t) (ht : t ≤ 9) (hpc : pc ≤ 8) (hcl : cl ≤ 2)
    (hc1 : 1 ≤ (u + pc + 21 - t - cl) % 10) (hc8 : (u + pc + 21 - t - cl) % 10 ≤ 8)
    (hinv : Inv s (L - 2) (fun p => 1 ≤ p ∧ p ≤ 8)) :
    ∃ p q w : ℕ, 0 < p ∧ 0 < q ∧ 0 < w ∧ IsPal p ∧ IsPal q ∧ IsPal w ∧ p + q + w = n := by
  have hm : g * Q' + v < 10 ^ (L - 2) := by
    rw [hN, hQ]
    have h1 : (g + 1) * Q' ≤ (10 * Kd) * Q' := Nat.mul_le_mul_right _ (by omega)
    have h2 : Kd * (10 * Q') = (10 * Kd) * Q' := by ring
    rw [h2]; rw [add_mul] at h1; omega
  obtain ⟨T', hrep, hT'⟩ := hinv (g * Q' + v) ((u + pc + 21 - t - cl) % 10)
    ((t + (9 - pc) + (u + pc + 21 - t - cl) % 10 + cl) / 10) hm ⟨hc1, hc8⟩ (by omega)
  have hr' : e * Q + 10 * v + u = 10 ^ (L - 2) * t * 10 + 10 * (g * Q' + v) + u := by
    rw [hN, he, hQ]; ring
  obtain ⟨p, q, w, hp, hq, hw, hP, hQ', hW, hsum⟩ :=
    top_assemble hs hL hr' ht1 ht hu hpc hcl hc1 hrep hT'
  refine ⟨p, q, w, hp, hq, hw, hP, hQ', hW, ?_⟩
  rw [hB, hB10] at hsum
  omega

def okI (a u pc : ℕ) : Bool :=
  decide (a + pc - 10 < 100) && decide (1 ≤ (u + pc + 21 - (a + pc - 10) / 10) % 10) &&
    decide ((u + pc + 21 - (a + pc - 10) / 10) % 10 ≤ 8)

def okII (a u pc : ℕ) : Bool :=
  decide (100 ≤ a + pc - 10) && decide (1 ≤ (u + pc + 21 - (a + pc - 10) / 100) % 10) &&
    decide ((u + pc + 21 - (a + pc - 10) / 100) % 10 ≤ 8)

def okIII (a u pc : ℕ) : Bool :=
  decide (200 ≤ a + 10 * pc) &&
    decide (1 ≤ (u + pc + 21 - (a + 10 * pc - 100) / 100) % 10) &&
    decide ((u + pc + 21 - (a + 10 * pc - 100) / 100) % 10 ≤ 8)

theorem fin7 : ∀ a < 1000, ∀ u < 10, 100 ≤ a → ∃ pc < 9, okI a u pc = true ∨ okII a u pc = true := by
  decide +kernel

theorem fin6a : ∀ a < 108, ∀ u < 10, 100 ≤ a →
    ∃ pc < 9, okI a u pc = true ∨ okIII a u pc = true := by
  decide +kernel

theorem fin6b : ∀ a < 1000, ∀ u < 10, 140 ≤ a →
    ∃ pc < 9, okI a u pc = true ∨ okIII a u pc = true := by
  decide +kernel

theorem fin5 : ∀ a < 1000, ∀ u < 10, 140 ≤ a → ∃ pc < 9, okIII a u pc = true := by
  decide +kernel

/-- the three symbolic shapes, for `n = a * 10 ^ j + 10 * v + u` -/
theorem shapeI {n a pc v u j : ℕ} (hj : 3 ≤ j) (ha : 100 ≤ a) (hv : v < 10 ^ (j - 1))
    (hu : u ≤ 9) (hn : n = a * 10 ^ j + 10 * v + u) (hpc : pc < 9) (hok : okI a u pc = true) :
    ∃ p q w : ℕ, 0 < p ∧ 0 < q ∧ 0 < w ∧ IsPal p ∧ IsPal q ∧ IsPal w ∧ p + q + w = n := by
  simp only [okI, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨he, hc1⟩, hc8⟩ := hok
  have hQ : 10 ^ j = 10 * 10 ^ (j - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hmul : (a + pc - 10) * 10 ^ j + 10 * 10 ^ j = a * 10 ^ j + pc * 10 ^ j := by
    rw [← add_mul, ← add_mul]; congr 1; omega
  refine glue (s := 1) (L := j + 2) (n := n) (pc := pc) (cl := 0) (e := a + pc - 10)
    (t := (a + pc - 10) / 10) (g := (a + pc - 10) % 10) (v := v) (u := u) (Q := 10 ^ j)
    (Q' := 10 ^ (j - 1)) (Kd := 1) (B := 10 ^ j) le_rfl (by omega) hQ ?_ ?_ ?_ (by omega)
    (by omega) hv hu (by omega) (by omega) (by omega) (by omega) (by norm_num) ?_ ?_ ?_
  · rw [show j + 2 - 2 = j by omega]; ring
  · rw [show j + 2 - 1 - 1 = j by omega]
  · rw [show j + 2 - 1 = j + 1 by omega]; ring
  · simpa using hc1
  · simpa using hc8
  · rw [show j + 2 - 2 = j by omega]; exact inv1 j hj

theorem shapeII {n a pc v u j : ℕ} (hj : 4 ≤ j) (ha : 100 ≤ a) (ha' : a < 1000)
    (hv : v < 10 ^ (j - 1))
    (hu : u ≤ 9) (hn : n = a * 10 ^ j + 10 * v + u) (hpc : pc < 9) (hok : okII a u pc = true) :
    ∃ p q w : ℕ, 0 < p ∧ 0 < q ∧ 0 < w ∧ IsPal p ∧ IsPal q ∧ IsPal w ∧ p + q + w = n := by
  simp only [okII, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨he, hc1⟩, hc8⟩ := hok
  have hQ : 10 ^ j = 10 * 10 ^ (j - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hmul : (a + pc - 10) * 10 ^ j + 10 * 10 ^ j = a * 10 ^ j + pc * 10 ^ j := by
    rw [← add_mul, ← add_mul]; congr 1; omega
  refine glue (s := 2) (L := j + 3) (n := n) (pc := pc) (cl := 0) (e := a + pc - 10)
    (t := (a + pc - 10) / 100) (g := (a + pc - 10) % 100) (v := v) (u := u) (Q := 10 ^ j)
    (Q' := 10 ^ (j - 1)) (Kd := 10) (B := 10 ^ j) (by norm_num) (by omega) hQ ?_ ?_ ?_
    (by omega) (by omega) hv hu (by omega) (by omega) (by omega) (by omega) (by norm_num) ?_ ?_ ?_
  · rw [show j + 3 - 2 = j + 1 by omega]; ring
  · rw [show j + 3 - 2 - 1 = j by omega]
  · rw [show j + 3 - 2 = j + 1 by omega]; ring
  · simpa using hc1
  · simpa using hc8
  · rw [show j + 3 - 2 = j + 1 by omega]; exact inv2 (j + 1) (by omega)

theorem shapeIII {n a pc v u j : ℕ} (hj : 2 ≤ j) (ha' : a < 1000)
    (hv : v < 10 ^ (j - 1))
    (hu : u ≤ 9) (hn : n = a * 10 ^ j + 10 * v + u) (hpc : pc < 9) (hok : okIII a u pc = true) :
    ∃ p q w : ℕ, 0 < p ∧ 0 < q ∧ 0 < w ∧ IsPal p ∧ IsPal q ∧ IsPal w ∧ p + q + w = n := by
  simp only [okIII, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨he, hc1⟩, hc8⟩ := hok
  have hQ : 10 ^ j = 10 * 10 ^ (j - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hmul : (a + 10 * pc - 100) * 10 ^ j + 10 * (10 * 10 ^ j) =
      a * 10 ^ j + pc * (10 * 10 ^ j) := by
    have : (a + 10 * pc - 100) * 10 ^ j + 100 * 10 ^ j = (a + 10 * pc) * 10 ^ j := by
      rw [← add_mul]; congr 1; omega
    rw [show 10 * (10 * 10 ^ j) = 100 * 10 ^ j by ring, this]; ring
  refine glue (s := 1) (L := j + 3) (n := n) (pc := pc) (cl := 0) (e := a + 10 * pc - 100)
    (t := (a + 10 * pc - 100) / 100) (g := (a + 10 * pc - 100) % 100) (v := v) (u := u)
    (Q := 10 ^ j) (Q' := 10 ^ (j - 1)) (Kd := 10) (B := 10 * 10 ^ j) le_rfl (by omega) hQ
    ?_ ?_ ?_ (by omega) (by omega) hv hu (by omega) (by omega) (by omega) (by omega) (by norm_num)
    ?_ ?_ ?_
  · rw [show j + 3 - 2 = j + 1 by omega]; ring
  · rw [show j + 3 - 1 - 1 = j + 1 by omega]; ring
  · rw [show j + 3 - 1 = j + 2 by omega]; ring
  · simpa using hc1
  · simpa using hc8
  · rw [show j + 3 - 2 = j + 1 by omega]; exact inv1 (j + 1) (by omega)

theorem split_n (n j : ℕ) (hj : 1 ≤ j) :
    n = n / 10 ^ j * 10 ^ j + 10 * (n % 10 ^ j / 10) + n % 10 ^ j % 10 ∧
      n % 10 ^ j / 10 < 10 ^ (j - 1) ∧ n % 10 ^ j % 10 ≤ 9 := by
  have hQ : 10 ^ j = 10 * 10 ^ (j - 1) := by
    rw [← pow_succ']; congr 1; omega
  have h1 := Nat.div_add_mod n (10 ^ j)
  have h2 := Nat.div_add_mod (n % 10 ^ j) 10
  have h3 : n % 10 ^ j < 10 ^ j := Nat.mod_lt _ (by positivity)
  refine ⟨?_, ?_, by omega⟩
  · have : 10 ^ j * (n / 10 ^ j) = n / 10 ^ j * 10 ^ j := by ring
    omega
  · rw [hQ] at h3
    omega

def bR (s L n pc cl : ℕ) : ℕ := n + pc * 10 ^ (L - s - 1) + cl - 10 * 10 ^ (L - s - 1)
def bt (s L n pc cl : ℕ) : ℕ := bR s L n pc cl / (10 * 10 ^ (L - 2))
def bm (s L n pc cl : ℕ) : ℕ := bR s L n pc cl % (10 * 10 ^ (L - 2)) / 10
def bu (s L n pc cl : ℕ) : ℕ := bR s L n pc cl % 10
def bc (s L n pc cl : ℕ) : ℕ := (bu s L n pc cl + pc + 21 - bt s L n pc cl - cl) % 10
def bcl (s L n pc cl : ℕ) : ℕ := (bt s L n pc cl + (9 - pc) + bc s L n pc cl + cl) / 10
def bT (s L n pc cl : ℕ) : ℕ :=
  bm s L n pc cl + 10 * 10 ^ (L - 2 - s - 1) - bc s L n pc cl * 10 ^ (L - 2 - s - 1) -
    bcl s L n pc cl

def bOK (s L n pc cl : ℕ) : Bool :=
  decide (10 * 10 ^ (L - s - 1) ≤ n + pc * 10 ^ (L - s - 1) + cl) &&
  decide (bR s L n pc cl < 100 * 10 ^ (L - 2)) && decide (1 ≤ bt s L n pc cl) &&
  decide (1 ≤ bc s L n pc cl) && decide (pc ≤ 8) && decide (cl ≤ 2) &&
  decide (bc s L n pc cl * 10 ^ (L - 2 - s - 1) + bcl s L n pc cl ≤
    bm s L n pc cl + 10 * 10 ^ (L - 2 - s - 1))

theorem glueB {s L n pc cl : ℕ} (hs : 1 ≤ s) (hL : s + 3 ≤ L) (h : bOK s L n pc cl = true)
    (hrep : RepS s (L - 2) (bT s L n pc cl)) :
    ∃ p q w : ℕ, 0 < p ∧ 0 < q ∧ 0 < w ∧ IsPal p ∧ IsPal q ∧ IsPal w ∧ p + q + w = n := by
  simp only [bOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  set r := bR s L n pc cl with hr
  set N := 10 ^ (L - 2) with hN
  have hNpos : 0 < N := by positivity
  have d1 := Nat.div_add_mod r (10 * N)
  have d2 := Nat.div_add_mod (r % (10 * N)) 10
  have d3 : r % (10 * N) % 10 = r % 10 := Nat.mod_mod_of_dvd r (Dvd.intro N rfl)
  have ht9 : r / (10 * N) ≤ 9 := by
    have : r / (10 * N) < 10 := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      linarith
    omega
  have hr' : r = 10 ^ (L - 2) * bt s L n pc cl * 10 + 10 * bm s L n pc cl + bu s L n pc cl := by
    simp only [bt, bm, bu, ← hr, ← hN]
    have : 10 * N * (r / (10 * N)) = N * (r / (10 * N)) * 10 := by ring
    omega
  have hW : 10 ^ (L - 2 - s) = 10 * 10 ^ (L - 2 - s - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hT' : bT s L n pc cl + (bu s L n pc cl + pc + 21 - bt s L n pc cl - cl) % 10 *
      10 ^ (L - 2 - s - 1) + (bt s L n pc cl + (9 - pc) +
      (bu s L n pc cl + pc + 21 - bt s L n pc cl - cl) % 10 + cl) / 10 =
      bm s L n pc cl + 10 ^ (L - 2 - s) := by
    rw [hW]
    simp only [bT, bc, bcl] at h7 ⊢
    omega
  obtain ⟨p, q, w, hp, hq, hw, hP, hQ, hWp, hsum⟩ :=
    top_assemble hs hL hr' h3 (by simp only [bt]; omega) (by simp only [bu]; omega) h5 h6
      (by simpa [bc] using h4) hrep hT'
  refine ⟨p, q, w, hp, hq, hw, hP, hQ, hWp, ?_⟩
  have hB10 : 10 ^ (L - s) = 10 * 10 ^ (L - s - 1) := by
    rw [← pow_succ']; congr 1; omega
  rw [hB10] at hsum
  simp only [bR] at hr
  omega

theorem glueBI {s L n pc cl : ℕ} (hs : 1 ≤ s) (hL : s + 3 ≤ L) (h : bOK s L n pc cl = true)
    (hc8 : bc s L n pc cl ≤ 8) (hinv : Inv s (L - 2) (fun p => 1 ≤ p ∧ p ≤ 8)) :
    ∃ p q w : ℕ, 0 < p ∧ 0 < q ∧ 0 < w ∧ IsPal p ∧ IsPal q ∧ IsPal w ∧ p + q + w = n := by
  have h' := h
  simp only [bOK, Bool.and_eq_true, decide_eq_true_eq] at h'
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h'
  have hNpos : 0 < 10 ^ (L - 2) := by positivity
  have hm : bm s L n pc cl < 10 ^ (L - 2) := by
    simp only [bm]
    have : bR s L n pc cl % (10 * 10 ^ (L - 2)) < 10 * 10 ^ (L - 2) := Nat.mod_lt _ (by omega)
    omega
  have ht9 : bt s L n pc cl ≤ 9 := by
    simp only [bt]
    have : bR s L n pc cl / (10 * 10 ^ (L - 2)) < 10 := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      linarith
    omega
  have hbc9 : bc s L n pc cl ≤ 9 := by simp only [bc]; omega
  have hbcl : bcl s L n pc cl ≤ 2 := by simp only [bcl]; omega
  obtain ⟨T', hrep, hT'⟩ := hinv (bm s L n pc cl) (bc s L n pc cl) (bcl s L n pc cl) hm
    ⟨h4, hc8⟩ hbcl
  have hW : 10 ^ (L - 2 - s) = 10 * 10 ^ (L - 2 - s - 1) := by
    rw [← pow_succ']; congr 1; omega
  have : T' = bT s L n pc cl := by
    simp only [bT]; rw [hW] at hT'; omega
  exact glueB hs hL h (this ▸ hrep)

def ok12 (T : ℕ) : Bool := decide (T ≤ 108) && decide (T % 11 ≤ 9)
def ok23 (T : ℕ) : Bool := decide (T ≤ 1008) && decide (T % 101 ≤ 99)
def ok24 (T : ℕ) : Bool := decide (T ≤ 10107) && decide (T % 11 ≤ 9)

theorem band4' : ∀ hi < 100, ∀ lo < 100, 1324 ≤ 100 * hi + lo → ∃ pc < 9, ∃ cl < 3,
    (bOK 1 4 (100 * hi + lo) pc cl && ok12 (bT 1 4 (100 * hi + lo) pc cl)) = true := by
  decide +kernel

theorem band4 (n : ℕ) (h1 : n < 10000) (h2 : 1324 ≤ n) : ∃ pc < 9, ∃ cl < 3,
    (bOK 1 4 n pc cl && ok12 (bT 1 4 n pc cl)) = true := by
  have := band4' (n / 100) (by omega) (n % 100) (by omega) (by omega)
  rwa [show 100 * (n / 100) + n % 100 = n by omega] at this

private theorem small_pal1 {d : ℕ} (h1 : 1 ≤ d) (h2 : d ≤ 9) : 0 < d ∧ IsPal d :=
  ⟨by omega, pal_digit h1 (by omega)⟩

private theorem small_pal2 {a : ℕ} (h1 : 1 ≤ a) (h2 : a ≤ 9) : 0 < 11 * a ∧ IsPal (11 * a) := by
  refine ⟨by omega, ?_⟩
  have h := ps_pal ps_zero h1 (by omega)
  convert h using 1
  ring

private theorem small_pal3 {a b : ℕ} (ha1 : 1 ≤ a) (ha2 : a ≤ 9) (hb : b ≤ 9) :
    0 < 101 * a + 10 * b ∧ IsPal (101 * a + 10 * b) := by
  refine ⟨by omega, ?_⟩
  have h := ps_pal (ps_one (d := b) (by omega)) ha1 (by omega)
  convert h using 1
  ring

private theorem small_pal4 {a b : ℕ} (ha1 : 1 ≤ a) (ha2 : a ≤ 9) (hb : b ≤ 9) :
    0 < 1001 * a + 110 * b ∧ IsPal (1001 * a + 110 * b) := by
  refine ⟨by omega, ?_⟩
  have h := ps_pal (ps_wrap ps_zero (d := b) (by omega)) ha1 (by omega)
  convert h using 1
  ring

private theorem small_sum_two_digits {k : ℕ} (h1 : 2 ≤ k) (h2 : k ≤ 18) :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ IsPal q ∧ IsPal r ∧ q + r = k := by
  by_cases hk : k ≤ 10
  · obtain ⟨hq0, hqp⟩ := small_pal1 (d := 1) (by omega) (by omega)
    obtain ⟨hr0, hrp⟩ := small_pal1 (d := k - 1) (by omega) (by omega)
    exact ⟨1, k - 1, hq0, hr0, hqp, hrp, by omega⟩
  · obtain ⟨hq0, hqp⟩ := small_pal1 (d := 9) (by omega) (by omega)
    obtain ⟨hr0, hrp⟩ := small_pal1 (d := k - 9) (by omega) (by omega)
    exact ⟨9, k - 9, hq0, hr0, hqp, hrp, by omega⟩

private theorem small_sum_3dig_1dig {k : ℕ} (h1 : 102 ≤ k) (h2 : k ≤ 1008)
    (hrem1 : 1 ≤ k % 101) (hrem2 : k % 101 ≤ 99) (hmod : (k % 101) % 10 ≠ 0) :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ IsPal q ∧ IsPal r ∧ q + r = k := by
  set a := k / 101
  set b := (k % 101) / 10
  set r := (k % 101) % 10
  obtain ⟨hq0, hqp⟩ := small_pal3 (a := a) (b := b) (by omega) (by omega) (by omega)
  obtain ⟨hr0, hrp⟩ := small_pal1 (d := r) (by omega) (by omega)
  exact ⟨101 * a + 10 * b, r, hq0, hr0, hqp, hrp, by omega⟩

theorem small_case (n : ℕ) (h3 : 3 ≤ n) (h : n ≤ 1323) :
    ∃ p q r : ℕ, 0 < p ∧ 0 < q ∧ 0 < r ∧ IsPal p ∧ IsPal q ∧ IsPal r ∧ p + q + r = n := by
  by_cases h1 : n ≤ 19
  · obtain ⟨hp0, hpp⟩ := small_pal1 (d := 1) (by omega) (by omega)
    obtain ⟨q, r, hq0, hr0, hqp, hrp, hqr⟩ :=
      small_sum_two_digits (k := n - 1) (by omega) (by omega)
    exact ⟨1, q, r, hp0, hq0, hr0, hpp, hqp, hrp, by omega⟩
  · by_cases h2 : n ≤ 102
    · set a := (n - 2) / 11
      obtain ⟨hp0, hpp⟩ := small_pal2 (a := a) (by omega) (by omega)
      obtain ⟨q, r, hq0, hr0, hqp, hrp, hqr⟩ :=
        small_sum_two_digits (k := n - 11 * a) (by omega) (by omega)
      exact ⟨11 * a, q, r, hp0, hq0, hr0, hpp, hqp, hrp, by omega⟩
    · by_cases h4 : n ≤ 1000
      · set m := n - 2
        set a := m / 101
        set b := min ((m % 101) / 10) 9
        obtain ⟨hp0, hpp⟩ := small_pal3 (a := a) (b := b) (by omega) (by omega) (by omega)
        obtain ⟨q, r, hq0, hr0, hqp, hrp, hqr⟩ :=
          small_sum_two_digits (k := n - (101 * a + 10 * b)) (by omega) (by omega)
        exact ⟨101 * a + 10 * b, q, r, hp0, hq0, hr0, hpp, hqp, hrp, by omega⟩
      · by_cases h5 : n ≤ 1017
        · obtain ⟨hp0, hpp⟩ := small_pal3 (a := 9) (b := 9) (by omega) (by omega) (by omega)
          obtain ⟨q, r, hq0, hr0, hqp, hrp, hqr⟩ :=
            small_sum_two_digits (k := n - 999) (by omega) (by omega)
          exact ⟨101 * 9 + 10 * 9, q, r, hp0, hq0, hr0, hpp, hqp, hrp, by omega⟩
        · by_cases h6 : 1 ≤ n % 101 ∧ n % 101 ≤ 99 ∧ (n % 101) % 10 ≠ 0
          · have hmod : (n - 404) % 101 = n % 101 := by omega
            obtain ⟨hp0, hpp⟩ := small_pal3 (a := 4) (b := 0) (by omega) (by omega) (by omega)
            obtain ⟨q, r, hq0, hr0, hqp, hrp, hqr⟩ :=
              small_sum_3dig_1dig (k := n - 404) (by omega) (by omega) (by omega) (by omega)
                (by rw [hmod]; exact h6.2.2)
            exact ⟨101 * 4 + 10 * 0, q, r, hp0, hq0, hr0, hpp, hqp, hrp, by omega⟩
          · by_cases h7 : n % 101 ≤ 80
            · obtain ⟨hp0, hpp⟩ := small_pal3 (a := 3) (b := 9) (by omega) (by omega) (by omega)
              obtain ⟨q, r, hq0, hr0, hqp, hrp, hqr⟩ :=
                small_sum_3dig_1dig (k := n - 393) (by omega) (by omega) (by omega) (by omega)
                  (by omega)
              exact ⟨101 * 3 + 10 * 9, q, r, hp0, hq0, hr0, hpp, hqp, hrp, by omega⟩
            · have hu : n % 101 = 90 ∨ n % 101 = 100 := by omega
              have hq : n / 101 = 10 ∨ n / 101 = 11 ∨ n / 101 = 12 := by omega
              have hex :
                  n = 1100 ∨ n = 1110 ∨ n = 1201 ∨ n = 1211 ∨ n = 1302 ∨ n = 1312 := by omega
              rcases hex with rfl | rfl | rfl | rfl | rfl | rfl
              · obtain ⟨hp0, hpp⟩ := small_pal4 (a := 1) (b := 0) (by omega) (by omega) (by omega)
                obtain ⟨hq0, hqp⟩ := small_pal2 (a := 8) (by omega) (by omega)
                obtain ⟨hr0, hrp⟩ := small_pal2 (a := 1) (by omega) (by omega)
                exact ⟨_, _, _, hp0, hq0, hr0, hpp, hqp, hrp, by norm_num⟩
              · obtain ⟨hp0, hpp⟩ := small_pal4 (a := 1) (b := 0) (by omega) (by omega) (by omega)
                obtain ⟨hq0, hqp⟩ := small_pal3 (a := 1) (b := 0) (by omega) (by omega) (by omega)
                obtain ⟨hr0, hrp⟩ := small_pal1 (d := 8) (by omega) (by omega)
                exact ⟨_, _, _, hp0, hq0, hr0, hpp, hqp, hrp, by norm_num⟩
              · obtain ⟨hp0, hpp⟩ := small_pal4 (a := 1) (b := 0) (by omega) (by omega) (by omega)
                obtain ⟨hq0, hqp⟩ := small_pal3 (a := 1) (b := 9) (by omega) (by omega) (by omega)
                obtain ⟨hr0, hrp⟩ := small_pal1 (d := 9) (by omega) (by omega)
                exact ⟨_, _, _, hp0, hq0, hr0, hpp, hqp, hrp, by norm_num⟩
              · obtain ⟨hp0, hpp⟩ := small_pal4 (a := 1) (b := 1) (by omega) (by omega) (by omega)
                obtain ⟨hq0, hqp⟩ := small_pal2 (a := 9) (by omega) (by omega)
                obtain ⟨hr0, hrp⟩ := small_pal1 (d := 1) (by omega) (by omega)
                exact ⟨_, _, _, hp0, hq0, hr0, hpp, hqp, hrp, by norm_num⟩
              · obtain ⟨hp0, hpp⟩ := small_pal4 (a := 1) (b := 2) (by omega) (by omega) (by omega)
                obtain ⟨hq0, hqp⟩ := small_pal2 (a := 7) (by omega) (by omega)
                obtain ⟨hr0, hrp⟩ := small_pal1 (d := 4) (by omega) (by omega)
                exact ⟨_, _, _, hp0, hq0, hr0, hpp, hqp, hrp, by norm_num⟩
              · obtain ⟨hp0, hpp⟩ := small_pal4 (a := 1) (b := 2) (by omega) (by omega) (by omega)
                obtain ⟨hq0, hqp⟩ := small_pal2 (a := 8) (by omega) (by omega)
                obtain ⟨hr0, hrp⟩ := small_pal1 (d := 3) (by omega) (by omega)
                exact ⟨_, _, _, hp0, hq0, hr0, hpp, hqp, hrp, by norm_num⟩

def b5ok (n pc cl : ℕ) : Bool :=
  (bOK 1 4 n pc cl && ok12 (bT 1 4 n pc cl)) || (bOK 2 5 n pc cl && ok23 (bT 2 5 n pc cl)) ||
    (bOK 1 5 n pc cl && decide (bc 1 5 n pc cl ≤ 8))

def b6ok (n pc cl : ℕ) : Bool :=
  (bOK 2 6 n pc cl && ok24 (bT 2 6 n pc cl)) || (bOK 1 5 n pc cl && decide (bc 1 5 n pc cl ≤ 8)) ||
    (bOK 1 6 n pc cl && decide (bc 1 6 n pc cl ≤ 8))

theorem band5' : ∀ hi < 40, ∀ lo < 100, ∃ pc < 9, ∃ cl < 3,
    b5ok (10000 + 100 * hi + lo) pc cl = true := by
  decide +kernel

theorem band6' : ∀ hi < 320, ∀ lo < 100, ∃ pc < 9, ∃ cl < 3,
    b6ok (108000 + 100 * hi + lo) pc cl = true := by
  decide +kernel

theorem band5 (n : ℕ) (h1 : n < 14000) (h2 : 10000 ≤ n) : ∃ pc < 9, ∃ cl < 3,
    b5ok n pc cl = true := by
  have := band5' ((n - 10000) / 100) (by omega) ((n - 10000) % 100) (by omega)
  rwa [show 10000 + 100 * ((n - 10000) / 100) + (n - 10000) % 100 = n by omega] at this

theorem band6 (n : ℕ) (h1 : n < 140000) (h2 : 108000 ≤ n) : ∃ pc < 9, ∃ cl < 3,
    b6ok n pc cl = true := by
  have := band6' ((n - 108000) / 100) (by omega) ((n - 108000) % 100) (by omega)
  rwa [show 108000 + 100 * ((n - 108000) / 100) + (n - 108000) % 100 = n by omega] at this

theorem rep_of_ok12 {T : ℕ} (h : ok12 T = true) : RepS 1 2 T := by
  simp only [ok12, Bool.and_eq_true, decide_eq_true_eq] at h
  exact rep12 T h.1 h.2

theorem rep_of_ok23 {T : ℕ} (h : ok23 T = true) : RepS 2 3 T := by
  simp only [ok23, Bool.and_eq_true, decide_eq_true_eq] at h
  exact rep23 T h.1 h.2

theorem rep_of_ok24 {T : ℕ} (h : ok24 T = true) : RepS 2 4 T := by
  simp only [ok24, Bool.and_eq_true, decide_eq_true_eq] at h
  exact rep24 T h.1 h.2

theorem main_pal (n : ℕ) (hn : 2 < n) :
    ∃ p q w : ℕ, 0 < p ∧ 0 < q ∧ 0 < w ∧ IsPal p ∧ IsPal q ∧ IsPal w ∧ p + q + w = n := by
  by_cases h1 : n ≤ 1323
  · exact small_case n hn h1
  by_cases h2 : n < 10000
  · obtain ⟨pc, -, cl, -, h⟩ := band4 n h2 (by omega)
    simp only [Bool.and_eq_true] at h
    exact glueB (by norm_num) (by norm_num) h.1 (rep_of_ok12 h.2)
  by_cases h3 : n < 100000
  · by_cases h3' : n < 14000
    · obtain ⟨pc, -, cl, -, h⟩ := band5 n h3' (by omega)
      simp only [b5ok, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with (h | h) | h
      · exact glueB (by norm_num) (by norm_num) h.1 (rep_of_ok12 h.2)
      · exact glueB (by norm_num) (by norm_num) h.1 (rep_of_ok23 h.2)
      · exact glueBI (by norm_num) (by norm_num) h.1 h.2 (inv1 3 le_rfl)
    · obtain ⟨hn', hv, hu⟩ := split_n n 2 (by norm_num)
      obtain ⟨pc, hpc, hok⟩ := fin5 (n / 10 ^ 2) (by omega) (n % 10 ^ 2 % 10) (by omega) (by omega)
      exact shapeIII le_rfl (by omega) hv hu hn' hpc hok
  by_cases h4 : n < 1000000
  · by_cases h4' : 108000 ≤ n ∧ n < 140000
    · obtain ⟨pc, -, cl, -, h⟩ := band6 n h4'.2 h4'.1
      simp only [b6ok, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with (h | h) | h
      · exact glueB (by norm_num) (by norm_num) h.1 (rep_of_ok24 h.2)
      · exact glueBI (by norm_num) (by norm_num) h.1 h.2 (inv1 3 le_rfl)
      · exact glueBI (by norm_num) (by norm_num) h.1 h.2 (inv1 4 (by norm_num))
    · obtain ⟨hn', hv, hu⟩ := split_n n 3 (by norm_num)
      have hok : ∃ pc < 9, okI (n / 10 ^ 3) (n % 10 ^ 3 % 10) pc = true ∨
          okIII (n / 10 ^ 3) (n % 10 ^ 3 % 10) pc = true := by
        by_cases hlt : n < 108000
        · exact fin6a _ (by omega) (n % 10 ^ 3 % 10) (by omega) (by omega)
        · exact fin6b _ (by omega) (n % 10 ^ 3 % 10) (by omega) (by omega)
      obtain ⟨pc, hpc, hok | hok⟩ := hok
      · exact shapeI le_rfl (by omega) hv hu hn' hpc hok
      · exact shapeIII (by norm_num) (by omega) hv hu hn' hpc hok
  -- large numbers
  set D := Nat.log 10 n with hD
  have hD6 : 6 ≤ D := Nat.le_log_of_pow_le (by norm_num) (by norm_num; omega)
  have hlo : 10 ^ D ≤ n := Nat.pow_log_le_self 10 (by omega)
  have hhi : n < 10 ^ (D + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  set j := D - 2 with hj
  have hpj : 10 ^ D = 100 * 10 ^ j := by
    rw [show D = j + 2 by omega, pow_add]; ring
  have hpj1 : 10 ^ (D + 1) = 1000 * 10 ^ j := by
    rw [show D + 1 = j + 3 by omega, pow_add]; ring
  have hpos : 0 < 10 ^ j := by positivity
  have ha1 : 100 ≤ n / 10 ^ j := by
    rw [Nat.le_div_iff_mul_le hpos]; linarith
  have ha2 : n / 10 ^ j < 1000 := by
    rw [Nat.div_lt_iff_lt_mul hpos]; linarith
  obtain ⟨hn', hv, hu⟩ := split_n n j (by omega)
  obtain ⟨pc, hpc, hok | hok⟩ := fin7 (n / 10 ^ j) ha2 (n % 10 ^ j % 10) (by omega) ha1
  · exact shapeI (by omega) ha1 hv hu hn' hpc hok
  · exact shapeII (by omega) ha1 ha2 hv hu hn' hpc hok

end OMA.P_oeis_a261131

theorem OMA.solution : type_of% @OMA.S_oeis_a261131.main := by
  intro n hn
  exact OMA.P_oeis_a261131.main_pal n hn
