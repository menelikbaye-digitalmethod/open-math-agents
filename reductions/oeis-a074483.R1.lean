import OMAStatements.S_oeis_a074483

/-!
# Constant increments from bounded quotients in A074483

Write t = k+n and b(n,k) = qt+r. While the quotient is constant, the
error from the line q(t+1) doubles. A decrease at t ≥ 7q+2 forces
a quotient strictly above q three steps later. Together these facts
show that a bounded quotient forces an exactly linear tail.

The rows n = 2^j-j-2, j ≥ 3, reach the slope-one line after j doublings.
For all other rows, the two remaining questions concern monotone escape
and the levels from which a quotient can decrease.

Source: https://oeis.org/A074483 (Zumkeller and Cloitre).
The fixed-ray formula is also recorded at https://oeis.org/A074482.
Credit: @diptobiswas.
-/

namespace OMA.R_oeis_a074483_R1

open OMA.S_oeis_a074483

theorem row_step (n k : ℕ) (hk : 0 < k) : b n (k+1) = b n k + b n k % (k+n) := by
  cases k with
  | zero => omega
  | succ j => rfl

private theorem digit_rest (t q r : ℕ) (hr : r < t) :
    (q*t+r) % t = r := by simp [Nat.add_mod, Nat.mod_eq_of_lt hr]

theorem fixed_ray {n k q : ℕ} (hk : 0 < k) (hq : q < k+n)
    (hb : b n k = q*(k+n+1)) (j : ℕ) :
    b n (k+j) = q*(k+j+n+1) := by
  induction j with
  | zero => simpa using hb
  | succ j ih =>
    rw [← Nat.add_assoc, row_step n (k+j) (by omega), ih]
    have he : q * (k+j+n+1) = q*(k+j+n)+q := by ring
    rw [he, digit_rest _ _ _ (by omega)]
    ring

/-- After a late drop in the quotient, the third following quotient
exceeds the one immediately before the drop. -/
theorem drop_rebounds {t v v₁ v₂ v₃ q : ℕ} (ht : 7*q+2 ≤ t)
    (step₁ : v₁ = v + v % t) (step₂ : v₂ = v₁ + v₁ % (t+1))
    (step₃ : v₃ = v₂ + v₂ % (t+2)) (h0 : v/t = q) (h1 : v₁/(t+1) < q) :
    q+1 ≤ v₃/(t+3) := by
  let r := v % t
  have hr : r < t := Nat.mod_lt _ (by omega)
  have hv : v = q*t+r := by
    have h := Nat.mod_add_div v t
    dsimp [r]
    rw [h0, mul_comm t q] at h
    omega
  have ha : v₁ = q*t+2*r := by
    dsimp [r] at *
    omega
  have hd : 2*r < q := by
    have := (Nat.div_lt_iff_lt_mul (by omega : 0 < t+1)).mp h1
    rw [ha, Nat.mul_add] at this
    omega
  obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show q ≠ 0 by omega)
  let u := t+2*r-p
  have hu : u < t+1 := by dsimp [u]; omega
  have hfirst : v₁ = p*(t+1)+u := by
    rw [ha, Nat.succ_mul, Nat.mul_add]
    dsimp [u]
    omega
  let w := t+4*r-3*p-2
  have hw : w < t+2 := by dsimp [w]; omega
  have hsecond : v₂ = (p+1)*(t+2)+w := by
    rw [step₂, hfirst, digit_rest _ _ _ hu]
    dsimp [u,w]
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
    omega
  rw [Nat.le_div_iff_mul_le (by omega : 0 < t+3), step₃, hsecond, digit_rest _ _ _ hw]
  dsimp [w]
  simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul]
  omega

/-- The parameters 2^j-j-2 have eventual increment one. -/
theorem dyadic_rows (j n : ℕ) (hn : n+j+2 = 2^j) (hj : 3 ≤ j) :
    ∀ k, j+1 ≤ k → b n (k+1) = b n k + 1 := by
  have hpow (i : ℕ) (hi : i ≤ j) : 2^i+(j-i) ≤ 2^j := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hi
    simp only [Nat.add_sub_cancel_left]
    clear hn hj hi
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Nat.add_assoc i d 1 |>.symm, pow_succ]
      have hp : 0 < 2^(i+d) := by positivity
      omega
  have start (i : ℕ) (hi : i ≤ j) : b n (i+1) = 2^i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [row_step n (i+1) (by omega), ih (by omega)]
      have helper := hpow (i+1) hi
      rw [pow_succ] at helper
      have hsmall : 2^i < i+1+n := by
        by_cases h : i ≤ 1
        · have := hpow 3 hj
          norm_num at this
          interval_cases i <;> norm_num <;> omega
        · have h2 : 4 ≤ 2^i := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ i by omega)
          omega
      rw [Nat.mod_eq_of_lt hsmall, pow_succ]
      omega
  have stable := fixed_ray (n:=n) (k:=j+1) (q:=1) (by omega) (by omega)
    (by rw [start j le_rfl]; omega)
  intro k hk
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hk
  have a := stable d
  have b' := stable (d+1)
  rw [← Nat.add_assoc] at b'
  omega


/-- Along a constant quotient the error from the fixed ray doubles every step. -/
private theorem error_doubles {n K Q : ℕ} (hK : 0 < K)
    (hq : ∀ j, b n (K+j) / (K+j+n) = Q) (j : ℕ) :
    (b n (K+j) : ℤ) - Q*((K:ℤ)+j+n+1) =
      2^j * ((b n K : ℤ) - Q*((K:ℤ)+n+1)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hrec := row_step n (K+j) (by omega)
    have decomp := Nat.mod_add_div (b n (K+j)) (K+j+n)
    rw [hq j] at decomp
    rw [← Nat.add_assoc]
    zify at hrec decomp
    push_cast at hrec decomp ih ⊢
    rw [pow_succ]
    linear_combination hrec + decomp + 2 * ih

private theorem power_lower (j : ℕ) : 2*j ≤ 2^j := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [pow_succ]
    by_cases hz : j=0
    · subst j; decide
    · omega

theorem constant_quotient {n K Q : ℕ} (hK : 0 < K)
    (hq : ∀ j, b n (K+j) / (K+j+n) = Q) :
    b n K = Q*(K+n+1) := by
  let j := K+n+Q+4
  have e := error_doubles hK hq j
  have decomp := Nat.mod_add_div (b n (K+j)) (K+j+n)
  rw [hq j] at decomp
  have hr := Nat.mod_lt (b n (K+j)) (show 0 < K+j+n by omega)
  have hpower := power_lower j
  zify at decomp hr hpower ⊢
  have mid : (b n (K+j) : ℤ) - Q*((K:ℤ)+j+n+1) =
      ((b n (K+j) % (K+j+n) : ℕ) : ℤ) - Q := by
    push_cast
    linear_combination -decomp
  rw [mid] at e
  push_cast at e
  have remNonneg : (0 : ℤ) ≤ ((b n (K+j) % (K+j+n) : ℕ) : ℤ) := by positivity
  push_cast at remNonneg
  have hj : (j : ℤ) = K+n+Q+4 := by dsimp [j]
  let z : ℤ := (b n K : ℤ) - Q*((K:ℤ)+n+1)
  change _ = 2^(j:ℕ) * z at e
  by_contra bad
  have hz : z ≠ 0 := by dsimp [z]; omega
  rcases lt_or_gt_of_ne hz with neg | pos
  · have := mul_le_mul_of_nonneg_left (show z ≤ -1 by omega) (show (0:ℤ) ≤ 2^j by positivity)
    simp only [mul_neg, mul_one] at this
    omega
  · have := mul_le_mul_of_nonneg_left (show 1 ≤ z by omega) (show (0:ℤ) ≤ 2^j by positivity)
    simp only [mul_one] at this
    omega


private theorem row_rebound (n k Q : ℕ) (ht : 7*Q+2 ≤ k+n) (hk : 0 < k)
    (h0 : (b n k / (k+n)) = Q) (h1 : (b n (k+1) / ((k+1)+n)) < Q) :
    Q+1 ≤ (b n (k+3) / ((k+3)+n)) := by
  have s2 := row_step n (k+1) (by omega)
  have s3 := row_step n (k+2) (by omega)
  rw [Nat.add_right_comm k 1 n] at s2
  rw [Nat.add_right_comm k 2 n] at s3
  rw [Nat.add_right_comm k 1 n] at h1
  rw [Nat.add_right_comm k 3 n]
  exact drop_rebounds ht (row_step n k hk) s2 s3 h0 h1

theorem bounded_quotient_stabilizes (n : ℕ)
    (hb : ∃ B K : ℕ, ∀ k ≥ K, (b n k / (k+n)) ≤ B) :
    ∃ x N : ℕ, ∀ k ≥ N, b n (k+1) = b n k+x := by
  classical
  let Q := Nat.find hb
  obtain ⟨K, hK⟩ := Nat.find_spec hb
  change ∀ k ≥ K, (b n k / (k+n)) ≤ Q at hK
  let L := K+7*Q+2
  obtain ⟨k,hk,hq⟩ : ∃ k ≥ L, (b n k / (k+n)) = Q := by
    by_contra! h
    have below : ∀ k ≥ L, (b n k / (k+n)) < Q := fun k hk =>
      lt_of_le_of_ne (hK k (by dsimp [L] at hk; omega)) (h k hk)
    have existsLower : ∃ K, ∀ k ≥ K, (b n k / (k+n)) ≤ Q-1 :=
      ⟨L,fun k hk => by have := below k hk; omega⟩
    have minimal : Q ≤ Q-1 := Nat.find_min' hb existsLower
    have zero : Q = 0 := by omega
    have impossible := below L le_rfl
    rw [zero] at impossible
    exact Nat.not_lt_zero _ impossible
  have steady (j : ℕ) : (b n (k+j) / ((k+j)+n)) = Q := by
    induction j with
    | zero => simpa using hq
    | succ j ih =>
      rw [← Nat.add_assoc]
      have top := hK (k+j+1) (by dsimp [L] at hk; omega)
      by_contra! ne
      have below : (b n (k+j+1) / ((k+j+1)+n)) < Q := by omega
      have up := row_rebound n (k+j) Q (by dsimp [L] at hk; omega)
        (by dsimp [L] at hk; omega) ih below
      have := hK (k+j+3) (by dsimp [L] at hk; omega)
      omega
  have start := constant_quotient (n:=n) (K:=k) (Q:=Q) (by dsimp [L] at hk; omega) steady
  have ray := fixed_ray (n:=n) (k:=k) (q:=Q) (by dsimp [L] at hk; omega)
    (by dsimp [L] at hk; omega) start
  refine ⟨Q,k,?_⟩
  intro m hm
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hm
  have a := ray j
  have b' := ray (j+1)
  rw [← Nat.add_assoc] at b'
  rw [a,b']
  ring

/-- In the remaining rows an eventually nondecreasing quotient is bounded. -/
def H1 : Prop := ∀ n : ℕ, ¬ (∃ j : ℕ, 3 ≤ j ∧ n+j+2 = 2^j) →
    (∃ K : ℕ, ∀ k ≥ K, (b n k / (k+n)) ≤ (b n (k+1) / ((k+1)+n))) →
    ∃ B K : ℕ, ∀ k ≥ K, (b n k / (k+n)) ≤ B

/-- For each remaining row, strict decreases start at bounded levels. -/
def H2 : Prop := ∀ n : ℕ, ¬ (∃ j : ℕ, 3 ≤ j ∧ n+j+2 = 2^j) →
    ∃ B K : ℕ, ∀ k ≥ K, (b n (k+1) / ((k+1)+n)) < (b n k / (k+n)) → (b n k / (k+n)) ≤ B

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a074483.main := by
  intro monotone drops n
  by_cases hspecial : (∃ j : ℕ, 3 ≤ j ∧ n+j+2 = 2^j)
  · obtain ⟨j,hj,hn⟩ := hspecial
    exact ⟨1,j+1,dyadic_rows j n hn hj⟩
  apply bounded_quotient_stabilizes
  obtain ⟨B,K,hB⟩ := drops n hspecial
  by_cases bounded : ∀ k ≥ K, (b n k / (k+n)) ≤ B
  · exact ⟨B,K,bounded⟩
  push Not at bounded
  obtain ⟨k,hk,hq⟩ := bounded
  have rise (m : ℕ) (hm : K ≤ m) (ha : B < (b n m / (m+n))) :
      (b n m / (m+n)) ≤ (b n (m+1) / ((m+1)+n)) := by
    by_contra! hd
    exact (Nat.not_lt_of_ge (hB m hm hd)) ha
  have above (j : ℕ) : B < (b n (k+j) / ((k+j)+n)) := by
    induction j with
    | zero => simpa using hq
    | succ j ih => exact ih.trans_le (rise (k+j) (by omega) ih)
  apply monotone n hspecial
  refine ⟨k,?_⟩
  intro m hm
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hm
  exact rise (k+j) (by omega) (above j)

end OMA.R_oeis_a074483_R1
