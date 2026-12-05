import OMAReductions.R_OeisA259667_conjecture_2_R1_H2_R1

-- Credit: @csjune

/-!
# Ternary digits of powers with small cofactors in the exponent

Write the exponent of `4` as `3^v * w`. The next `v+1` ternary digits after
the lowest `v+1` positions come from multiplying `w` by a coefficient computed
by modular cubing. A block of fixed width stabilizes as `v` increases.

For `3^45 < 3^v*w` and `w ≤ 3^14 = 4,782,969`, the valuation parameter is at
least 32. At width 33, exactly four positive cofactors in this range survive
the test. For those four, a later stable digit or a finite modular power gives
a digit `2`. No congruence condition on the cofactor is needed for this result.

At depth `d ≤ v+1`, exactly `2^d` of the `3^d` cofactor residues avoid `2` in
the specified digits of the actual power. For the original congruence classes,
the remaining hypotheses cover the larger cofactors that survive their entire
block, below and above `3^(v+1)`. Their conjunction is equivalent to the
assigned step.

The parent reduction in PR #37888 supplies the binomial identity and the first
ternary digit calculation. Robert I. Saye's finite bound for the Erdős
conjecture is https://arxiv.org/abs/2202.13256.
-/

namespace OMA.R_OeisA259667_conjecture_2_R1_H2_R1_H2_R2

/-- Cubing preserves the normalized coefficient modulo the original power of three. -/
theorem extend_coefficient (e c : ℕ)
    (base : ∃ t : ℕ, 4^(3^e) = 1+3^(e+1)*(c+3^(e+1)*t)) (b : ℕ) :
    ∃ t : ℕ, 4^(3^(e+b)) = 1+3^(e+b+1)*(c+3^(e+1)*t) := by
  induction b with
  | zero => simpa only [Nat.add_zero] using base
  | succ b ih =>
    obtain ⟨t, ht⟩ := ih
    let A := c+3^(e+1)*t
    refine ⟨t+3^b*A^2+3^(e+2*b)*A^3, ?_⟩
    rw [show 3^(e+(b+1)) = 3^(e+b)*3 by ring, pow_mul, ht]
    dsimp [A]
    ring

theorem cube_mod (m k : ℕ) : 4^(3^k)%m = (fun z : ℕ ↦ z^3%m)^[k] (4%m) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ 3, pow_mul, Function.iterate_succ_apply', ← ih]
    exact Nat.pow_mod _ _ _

theorem base_coefficient (e c : ℕ) (h :
    (fun z : ℕ ↦ z^3%3^(2*(e+1)))^[e] (4%3^(2*(e+1))) = 1+3^(e+1)*c) :
    ∃ t : ℕ, 4^(3^e) = 1+3^(e+1)*(c+3^(e+1)*t) := by
  let a := 4^(3^e)
  refine ⟨a / 3^(2*(e+1)), ?_⟩
  have hm := Nat.mod_add_div a (3^(2*(e+1)))
  have he : a % 3^(2*(e+1)) = 1+3^(e+1)*c := (cube_mod _ _).trans h
  rw [he] at hm
  calc
    a = _ := hm.symm
    _ = 1+3^(e+1)*(c+3^(e+1)*(a/3^(2*(e+1)))) := by ring

/-- At any supported depth, the normalized power has the digits of the linear term. -/
theorem linear_block {v d c t : ℕ} (hd : d ≤ v+1)
    (hv : 4^(3^v) = 1+3^(v+1)*(c+3^d*t)) (w : ℕ) :
    (4^(3^v*w) / 3^(v+1)) ≡ c*w [MOD 3^d] := by
  let A := c+3^d*t
  obtain ⟨x, hx⟩ := OMA.R_OeisA259667_conjecture_2_R1_H2_R1.one_add_pow (3^(v+1)*A) w
  have he : 4^(3^v*w) = 1+3^(v+1)*(A*w+3^(v+1)*A^2*x) := by
    rw [pow_mul, hv, show c+3^d*t = A from rfl, hx]
    ring
  have hp : 1 < 3^(v+1) := one_lt_pow₀ (by decide) (by omega)
  obtain ⟨z,hz⟩ := pow_dvd_pow 3 hd
  have heq : A*w+3^(v+1)*A^2*x = c*w+3^d*(t*w+z*A^2*x) := by
    dsimp [A]
    rw [hz]
    ring
  rw [he, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hp, zero_add, heq]
  simp [Nat.ModEq]

theorem digit_congr {a b d i : ℕ} (hab : a ≡ b [MOD 3^d]) (hi : i < d) :
    a/3^i%3 = b/3^i%3 := by
  have h := congrArg (fun z : ℕ ↦ z/3^i) (hab.of_dvd (pow_dvd_pow 3 (by omega : i+1 ≤ d)))
  change (a%3^(i+1))/3^i = (b%3^(i+1))/3^i at h
  rwa [pow_succ, Nat.mod_mul_right_div_self, Nat.mod_mul_right_div_self] at h

theorem digit_in_block {v w d c t i : ℕ} (hd : d ≤ v+1)
    (hv : 4^(3^v) = 1+3^(v+1)*(c+3^d*t)) (hi : i < d) (ha : c*w/3^i%3 = 2) :
    2 ∈ Nat.digits 3 (4^(3^v*w)) := by
  have h := (digit_congr (linear_block hd hv w) hi).trans ha
  rw [Nat.div_div_eq_div_mul, ← pow_add] at h
  exact OMA.R_OeisA259667_conjecture_2_R1_H2_R1.two_mem_digits _ _ h

/-- A fixed-width block of digits stabilizes when the power-of-three exponent increases. -/
theorem stable_block_digit {e c : ℕ}
    (hb : ∃ t : ℕ, 4^(3^e) = 1+3^(e+1)*(c+3^(e+1)*t))
    {v w i : ℕ} (he : e ≤ v) (hi : i < e+1) :
    4^(3^v*w)/3^(v+1+i)%3 = c*w/3^i%3 := by
  obtain ⟨b, rfl⟩ : ∃ b, v=e+b := ⟨v-e,by omega⟩
  obtain ⟨t,ht⟩ := extend_coefficient e c hb b
  rw [show 3^(e+b+1+i) = 3^(e+b+1)*3^i by rw [pow_add], ← Nat.div_div_eq_div_mul]
  exact digit_congr (linear_block (by omega) ht w) hi

theorem stable_digit {e c : ℕ} (hb : ∃ t : ℕ, 4^(3^e) = 1+3^(e+1)*(c+3^(e+1)*t))
    {v w i : ℕ} (he : e ≤ v) (hi : i < e+1) (hc : c*w/3^i%3 = 2) :
    2 ∈ Nat.digits 3 (4^(3^v*w)) :=
  OMA.R_OeisA259667_conjecture_2_R1_H2_R1.two_mem_digits _ _ ((stable_block_digit hb he hi).trans hc)

/-- Compute the coefficient using modular cubing and division. -/
theorem canonical_coefficient (v : ℕ) :
    ∃ t : ℕ, 4^(3^v) = 1+3^(v+1)*(
      ((fun z : ℕ ↦ z^3%3^(2*(v+1)))^[v] (4%3^(2*(v+1)))) / 3^(v+1) + 3^(v+1)*t) := by
  obtain ⟨u, hu, _⟩ := OMA.R_OeisA259667_conjecture_2_R1_H2_R1.four_pow_three_pow v
  have hpos : 1 < 3^(v+1) := one_lt_pow₀ (by decide) (by omega)
  let p := 3^(v+1)
  have hp : 0 < p := by positivity
  have hmod : (4^(3^v))%(p*p) = 1+p*(u%p) := by
    rw [hu, show 3^(v+1) = p from rfl]
    have he : 1+p*u = (1+p*(u%p)) + (p*p)*(u/p) := by
      conv_lhs => rw [← Nat.mod_add_div u p]
      ring
    rw [he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
    have h := Nat.mul_le_mul_left p (Nat.succ_le_of_lt (Nat.mod_lt u hp))
    rw [Nat.mul_add_one] at h
    change 1 < p at hpos
    omega
  rw [← cube_mod, show 3^(2*(v+1))=p*p by dsimp [p]; ring, hmod,
    Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hpos, zero_add]
  refine ⟨u/p, ?_⟩
  change 4^(3^v) = 1+p*(u%p+p*(u/p))
  rw [Nat.mod_add_div]
  exact hu

/-- Evaluate a modular power from the binary digits of its exponent. -/
theorem binary_mod (a m : ℕ) (bits : List ℕ) :
    a^(Nat.ofDigits 2 bits) ≡ bits.foldr (fun b r ↦ (a^b*r^2)%m) (1%m) [MOD m] := by
  induction bits with
  | nil => simpa using (Nat.mod_modEq 1 m).symm
  | cons b bits ih =>
    rw [Nat.ofDigits_cons, Nat.mul_comm 2, pow_add, pow_mul, List.foldr_cons]
    exact ((Nat.ModEq.refl (a^b)).mul (ih.pow 2)).trans (Nat.mod_modEq _ _).symm

/-- A bounded modular calculation locates an actual ternary digit. -/
theorem fixed_digit (j k : ℕ) (h :
    (Nat.digits 2 j).foldr (fun b r ↦ (4^b*r^2)%3^(k+1)) (1%3^(k+1))/3^k%3 = 2) :
    2 ∈ Nat.digits 3 (4^j) := by
  have hm := binary_mod 4 (3^(k+1)) (Nat.digits 2 j)
  rw [Nat.ofDigits_digits] at hm
  exact OMA.R_OeisA259667_conjecture_2_R1_H2_R1.two_mem_digits _ _
    ((digit_congr hm (by omega : k < k+1)).trans h)

-- At depth 33 there are just four exceptions among the positive cofactors in this range.
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem bounded_witness (w : ℕ) (hw : 0 < w) (hmax : w ≤ 3^14)
    (hn : w ∉ [2729236,3495775,3801735,4068156]) :
    ∃ i : ℕ, i < 33 ∧ 3734921648249647*w/3^i%3 = 2 := by
  let has (z i : ℕ) := 3734921648249647*z/3^i%3 == 2
  let skip (z : ℕ) := decide (z=0 ∨ 3^14<z ∨ z∈[2729236,3495775,3801735,4068156])
  let row (b : ℕ) := (List.range 243).all (fun t ↦
    let r := 243*b+t
    (List.range 9).any (has r) || (List.range 244).all (fun h ↦
      let z := r+19683*h
      skip z || (List.range 24).any (fun i ↦ has z (9+i))))
  have cert : ∀ b : Fin 81, row b.val = true := by
    intro b
    fin_cases b <;> decide +kernel
  let r := w%19683
  let b := r/243
  let t := r%243
  have hr : r < 19683 := Nat.mod_lt _ (by decide)
  have hb : b < 81 := by dsimp [b]; omega
  have ht : t < 243 := Nat.mod_lt _ (by decide)
  have hrt : 243*b+t = r := by simpa [b,t,Nat.add_comm] using Nat.mod_add_div r 243
  have hwr : r+19683*(w/19683) = w := Nat.mod_add_div w 19683
  have hhi : w/19683 < 244 := by change w ≤ 4782969 at hmax; omega
  have h := List.all_eq_true.mp (cert ⟨b,hb⟩) t (List.mem_range.mpr ht)
  change ((List.range 9).any (has (243*b+t)) || (List.range 244).all (fun j ↦
    skip (243*b+t+19683*j) || (List.range 24).any (fun i ↦ has (243*b+t+19683*j) (9+i)))) = true at h
  rw [hrt] at h
  rcases Bool.or_eq_true_iff.mp h with lo | hi
  · obtain ⟨i, hmem, hval⟩ := List.any_eq_true.mp lo
    have hii := List.mem_range.mp hmem
    have hwmod : w ≡ r [MOD 3^9] := (Nat.mod_modEq _ _).symm
    exact ⟨i, by omega, (digit_congr (hwmod.mul_left 3734921648249647) hii).trans
      (beq_iff_eq.mp hval)⟩
  · have high := List.all_eq_true.mp hi (w/19683) (List.mem_range.mpr hhi)
    rw [hwr] at high
    rcases Bool.or_eq_true_iff.mp high with hx | hpos
    · rcases of_decide_eq_true hx with hz | hbnd | hex
      · exact False.elim (hw.ne' hz)
      · exact False.elim (hmax.not_gt hbnd)
      · exact False.elim (hn hex)
    · obtain ⟨i, hm, hi⟩ := List.any_eq_true.mp hpos
      have := List.mem_range.mp hm
      exact ⟨9+i, by omega, beq_iff_eq.mp hi⟩

/-- These four residues are precisely the exceptions to the 33-digit test in the finite range. -/
theorem block_exceptions (w : ℕ) (hw : 0 < w) (hmax : w ≤ 3^14) :
    (∀ i : Fin 33, 3734921648249647*w/3^i.val%3 ≠ 2) ↔
      w ∈ [2729236,3495775,3801735,4068156] := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨i,hi,he⟩ := bounded_witness w hw hmax hn
    exact h ⟨i,hi⟩ he
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro (rfl|rfl|rfl|rfl) <;> decide +kernel

/-- The same four exceptions describe the indicated digits of the power for every `v ≥ 32`. -/
theorem actual_block_exceptions (v w : ℕ) (hv : 32 ≤ v) (hw : 0 < w) (hmax : w ≤ 3^14) :
    (∀ i : Fin 33, 4^(3^v*w)/3^(v+1+i.val)%3 ≠ 2) ↔
      w ∈ [2729236,3495775,3801735,4068156] := by
  have hb := base_coefficient 32 3734921648249647 (by decide +kernel)
  have he (i : Fin 33) : 4^(3^v*w)/3^(v+1+i.val)%3 = 3734921648249647*w/3^i.val%3 :=
    stable_block_digit hb hv i.isLt
  simp_rw [he]
  exact block_exceptions w hw hmax

/-- Later digits settle every exceptional cofactor at every valuation at least 32. -/
theorem exceptional_cofactors (v w : ℕ) (hv : 32 ≤ v)
    (hw : w ∈ [2729236,3495775,3801735,4068156]) : 2 ∈ Nat.digits 3 (4^(3^v*w)) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · by_cases h : 33 ≤ v
    · exact stable_digit (w:=2729236) (i:=33)
        (base_coefficient 33 9293982214805170 (by decide +kernel)) h (by decide) (by decide +kernel)
    · have he : v = 32 := by omega
      subst v
      exact fixed_digit (3^32*2729236) 67 (by decide +kernel)
  · by_cases h : 45 ≤ v
    · exact stable_digit (w:=3495775) (i:=45)
        (base_coefficient 45 3034655984780342366686 (by decide +kernel)) h (by decide) (by decide +kernel)
    · have cases_v : v=32 ∨ v=33 ∨ v=34 ∨ v=35 ∨ v=36 ∨ v=37 ∨ v=38 ∨ v=39 ∨ v=40 ∨ v=41 ∨ v=42 ∨ v=43 ∨ v=44 := by omega
      rcases cases_v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact fixed_digit (3^32*3495775) 66 (by decide +kernel)
      · exact fixed_digit (3^33*3495775) 69 (by decide +kernel)
      · exact fixed_digit (3^34*3495775) 70 (by decide +kernel)
      · exact fixed_digit (3^35*3495775) 77 (by decide +kernel)
      · exact fixed_digit (3^36*3495775) 75 (by decide +kernel)
      · exact fixed_digit (3^37*3495775) 76 (by decide +kernel)
      · exact fixed_digit (3^38*3495775) 78 (by decide +kernel)
      · exact fixed_digit (3^39*3495775) 80 (by decide +kernel)
      · exact fixed_digit (3^40*3495775) 82 (by decide +kernel)
      · exact fixed_digit (3^41*3495775) 87 (by decide +kernel)
      · exact fixed_digit (3^42*3495775) 88 (by decide +kernel)
      · exact fixed_digit (3^43*3495775) 90 (by decide +kernel)
      · exact fixed_digit (3^44*3495775) 92 (by decide +kernel)
  · by_cases h : 33 ≤ v
    · exact stable_digit (w:=3801735) (i:=33)
        (base_coefficient 33 9293982214805170 (by decide +kernel)) h (by decide) (by decide +kernel)
    · have he : v = 32 := by omega
      subst v
      exact fixed_digit (3^32*3801735) 66 (by decide +kernel)
  · by_cases h : 33 ≤ v
    · exact stable_digit (w:=4068156) (i:=33)
        (base_coefficient 33 9293982214805170 (by decide +kernel)) h (by decide) (by decide +kernel)
    · have he : v = 32 := by omega
      subst v
      exact fixed_digit (3^32*4068156) 66 (by decide +kernel)

/-- All exponents beyond the finite cutoff with any positive cofactor at most `3^14`. -/
theorem small_cofactor (v w : ℕ) (hw : w ≤ 3^14) (htail : 3^45 < 3^v*w) :
    2 ∈ Nat.digits 3 (4^(3^v*w)) := by
  have hv : 32 ≤ v := by
    by_contra! h
    have hl : 3^v ≤ 3^31 := Nat.pow_le_pow_right (by decide) (by omega)
    exact htail.not_ge (by simpa only [← pow_add] using Nat.mul_le_mul hl hw)
  have hpos : 0 < w := by
    by_contra! hn
    interval_cases w
    simp at htail
  by_cases he : w ∈ [2729236,3495775,3801735,4068156]
  · exact exceptional_cofactors v w hv he
  · obtain ⟨i,hi,hd⟩ := bounded_witness w hpos hw he
    exact stable_digit (base_coefficient 32 3734921648249647 (by decide +kernel)) hv hi hd

/-- Count the length-d ternary words that use only zero and one. -/
theorem ternary_survivors (d : ℕ) :
    ((Finset.range (3^d)).filter (fun r ↦ ∀ i : Fin d, r/3^i.val%3 ≠ 2)).card = 2^d := by
  let S (k : ℕ) := (Finset.range (3^k)).filter (fun r ↦ ∀ i : Fin k, r/3^i.val%3 ≠ 2)
  change (S d).card = 2^d
  induction d with
  | zero => decide
  | succ d ih =>
    let p := 3^d
    have hp : 0 < p := by dsimp [p]; positivity
    have mem (k r : ℕ) : r ∈ S k ↔ r < 3^k ∧ ∀ i : Fin k, r/3^i.val%3 ≠ 2 := by simp [S]
    have lower (r : ℕ) : r%p ≡ r [MOD 3^d] := Nat.mod_modEq _ _
    have lift (r : ℕ) (h : r ∈ S d) (a : ℕ) (ha : a ≤ 1) : r+p*a ∈ S (d+1) := by
      obtain ⟨hr, hgood⟩ := (mem _ _).mp h
      change r < p at hr
      apply (mem _ _).mpr
      constructor
      · rw [pow_succ]
        change r+p*a < p*3
        have hh := Nat.mul_le_mul_left p ha
        omega
      · intro i
        by_cases hi : i.val < d
        · have hmod : r+p*a ≡ r [MOD 3^d] := by change (r+p*a)%p = r%p; simp
          rw [digit_congr hmod hi]
          exact hgood ⟨i,hi⟩
        · have hie : i.val = d := by omega
          rw [hie]
          change (r+p*a)/p%3 ≠ 2
          rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hr, zero_add, Nat.mod_eq_of_lt (by omega)]
          omega
    have step : S (d+1) = S d ∪ (S d).image (fun r ↦ p+r) := by
      ext x
      constructor
      · intro hx
        obtain ⟨hbound, hgood⟩ := (mem _ _).mp hx
        rw [pow_succ] at hbound
        change x < p*3 at hbound
        have hq : x/p < 3 := (Nat.div_lt_iff_lt_mul hp).mpr (by simpa [Nat.mul_comm] using hbound)
        have htop := hgood ⟨d,by omega⟩
        change x/p%3 ≠ 2 at htop
        rw [Nat.mod_eq_of_lt hq] at htop
        have hrem : x%p ∈ S d := (mem _ _).mpr ⟨Nat.mod_lt _ hp, fun i ↦ by
          rw [digit_congr (lower x) i.isLt]
          exact hgood ⟨i.val,by omega⟩⟩
        have hh := Nat.mod_add_div x p
        have alternatives (k : ℕ) (hk : k<3) (hn : k≠2) : k=0 ∨ k=1 := by omega
        rcases alternatives _ hq htop with hz | ho
        · rw [hz, Nat.mul_zero, Nat.add_zero] at hh
          exact Finset.mem_union_left _ (hh ▸ hrem)
        · apply Finset.mem_union_right
          rw [ho, Nat.mul_one] at hh
          exact Finset.mem_image.mpr ⟨x%p, hrem, by omega⟩
      · intro hx
        rcases Finset.mem_union.mp hx with h | h
        · simpa using lift x h 0 (by decide)
        · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp h
          simpa [Nat.add_comm] using lift r hr 1 (by decide)
    have dis : Disjoint (S d) ((S d).image (fun r ↦ p+r)) := by
      apply Finset.disjoint_left.mpr
      intro x hx him
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp him
      have hb := ((mem d _).mp hx).1
      change p+r < p at hb
      omega
    rw [step, Finset.card_union_of_disjoint dis,
      Finset.card_image_of_injective _ (fun a b h ↦ Nat.add_left_cancel h), ih, pow_succ]
    omega

/-- Multiplication by a unit permutes the residues modulo the power of three. -/
theorem unit_survivors (d c : ℕ) (hc : Nat.Coprime 3 c) :
    ((Finset.range (3^d)).filter (fun w ↦ ∀ i : Fin d, c*w/3^i.val%3 ≠ 2)).card = 2^d := by
  let p := 3^d
  let A := (Finset.range p).filter (fun w ↦ ∀ i : Fin d, c*w/3^i.val%3 ≠ 2)
  let B := (Finset.range p).filter (fun r ↦ ∀ i : Fin d, r/3^i.val%3 ≠ 2)
  let f (w : ℕ) := c*w%p
  have hp : 0 < p := by dsimp [p]; positivity
  have he (w : ℕ) (i : Fin d) : f w/3^i.val%3 = c*w/3^i.val%3 :=
    digit_congr (Nat.mod_modEq _ _) i.isLt
  have inj {a b : ℕ} (ha : a<p) (hb : b<p) (h : f a = f b) : a=b := by
    have hab : a ≡ b [MOD p] := Nat.ModEq.cancel_left_of_coprime (hc.pow_left d) h
    simpa [Nat.ModEq, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using hab
  let F (a : Fin p) : Fin p := ⟨f a.val, Nat.mod_lt _ hp⟩
  have hF : Function.Injective F := fun a b h ↦ Fin.ext (inj a.isLt b.isLt (congrArg Fin.val h))
  have sur := Finite.surjective_of_injective hF
  have im : A.image f = B := by
    ext x
    constructor
    · intro hx
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
      have hh := (Finset.mem_filter.mp hw).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hp), fun i ↦ he w i ▸ hh i⟩
    · intro hx
      obtain ⟨hb,hx'⟩ := Finset.mem_filter.mp hx
      obtain ⟨a,ha⟩ := sur ⟨x,Finset.mem_range.mp hb⟩
      have hh : f a.val = x := congrArg Fin.val ha
      exact Finset.mem_image.mpr ⟨a.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr a.isLt, fun i ↦ by
        rw [← he, hh]
        exact hx' i⟩, hh⟩
  have card := Finset.card_image_of_injOn (s := A) (f := f) (fun a ha b hb h ↦
    inj (Finset.mem_range.mp (Finset.mem_filter.mp ha).1)
      (Finset.mem_range.mp (Finset.mem_filter.mp hb).1) h)
  change A.card=2^d
  rw [← card, im]
  exact ternary_survivors d

/-- Exactly this many cofactor residues have no digit two in the actual block of the power. -/
theorem actual_block_survivors (v d : ℕ) (hd : d ≤ v+1) :
    ((Finset.range (3^d)).filter (fun w ↦ ∀ i : Fin d,
      4^(3^v*w)/3^(v+1+i.val)%3 ≠ 2)).card = 2^d := by
  obtain ⟨u,hu,hu3⟩ := OMA.R_OeisA259667_conjecture_2_R1_H2_R1.four_pow_three_pow v
  have cop : Nat.Coprime 3 u := Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)
  have lift : 4^(3^v) = 1+3^(v+1)*(u+3^d*0) := by simpa using hu
  have he (w : ℕ) (i : Fin d) : 4^(3^v*w)/3^(v+1+i.val)%3 = u*w/3^i.val%3 := by
    rw [show 3^(v+1+i.val) = 3^(v+1)*3^i.val by rw [pow_add], ← Nat.div_div_eq_div_mul]
    exact digit_congr (linear_block hd lift w) i.isLt
  simp_rw [he]
  exact unit_survivors d u cop

def H1 : Prop := ∀ v w : ℕ, 0 < v → 3^45 < 3^v*w → 3^14 < w →
    (w%9=4 ∨ w%9=7) → w < 3^(v+1) →
    (∀ i : Fin (v+1),
      (((fun z : ℕ ↦ z^3%3^(2*(v+1)))^[v] (4%3^(2*(v+1))))/3^(v+1))*w/3^i.val%3 ≠ 2) →
    2 ∈ Nat.digits 3 (4^(3^v*w))

def H2 : Prop := ∀ v w : ℕ, 0 < v → 3^45 < 3^v*w → 3^14 < w →
    (w%9=4 ∨ w%9=7) → 3^(v+1) ≤ w →
    (∀ i : Fin (v+1),
      (((fun z : ℕ ↦ z^3%3^(2*(v+1)))^[v] (4%3^(2*(v+1))))/3^(v+1))*w/3^i.val%3 ≠ 2) →
    2 ∈ Nat.digits 3 (4^(3^v*w))

theorem main : H1 → H2 → OMA.R_OeisA259667_conjecture_2_R1_H2_R1.H2 := by
  intro hlow hhigh j hj hd hclass
  let v := padicValNat 3 j
  let w := j/3^v
  have hj0 : j ≠ 0 := by omega
  have hv : 0 < v := one_le_padicValNat_of_dvd hj0 hd
  have he : 3^v*w = j := Nat.mul_div_cancel' pow_padicValNat_dvd
  change w%9=4 ∨ w%9=7 at hclass
  rw [← he] at hj ⊢
  by_cases hbound : w ≤ 3^14
  · exact small_cofactor v w hbound hj
  let c := ((fun z : ℕ ↦ z^3%3^(2*(v+1)))^[v] (4%3^(2*(v+1))))/3^(v+1)
  obtain ⟨t, ht⟩ := canonical_coefficient v
  by_cases hdigit : ∃ i : Fin (v+1), c*w/3^i.val%3 = 2
  · obtain ⟨i, hi⟩ := hdigit
    exact digit_in_block (by rfl) ht i.isLt hi
  · have hn (i : Fin (v+1)) : c*w/3^i.val%3 ≠ 2 := fun h ↦ hdigit ⟨i,h⟩
    rcases lt_or_ge w (3^(v+1)) with h | h
    · exact hlow v w hv hj (by omega) hclass h hn
    · exact hhigh v w hv hj (by omega) hclass h hn

theorem tail_gives_cofactor (h : OMA.R_OeisA259667_conjecture_2_R1_H2_R1.H2)
    {v w : ℕ} (hv : 0 < v) (ht : 3^45 < 3^v*w) (hw : w%9=4 ∨ w%9=7) :
    2 ∈ Nat.digits 3 (4^(3^v*w)) := by
  have hw3 : ¬3∣w := by omega
  have h0 : w ≠ 0 := by omega
  have hp : 0 < 3^v := by positivity
  have hval : padicValNat 3 (3^v*w) = v := by
    rw [padicValNat.mul hp.ne' h0, padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hw3,
      Nat.add_zero]
  apply h _ ht
  · exact dvd_mul_of_dvd_left ((dvd_pow_self 3 (by omega : v≠0))) w
  · simpa only [hval, Nat.mul_div_cancel_left w hp] using hw

theorem remaining_iff : OMA.R_OeisA259667_conjecture_2_R1_H2_R1.H2 ↔ H1 ∧ H2 := by
  constructor
  · intro h
    exact ⟨fun _ _ hv ht _ hw _ _ ↦ tail_gives_cofactor h hv ht hw,
      fun _ _ hv ht _ hw _ _ ↦ tail_gives_cofactor h hv ht hw⟩
  · exact fun ⟨h₁,h₂⟩ ↦ main h₁ h₂

end OMA.R_OeisA259667_conjecture_2_R1_H2_R1_H2_R2
