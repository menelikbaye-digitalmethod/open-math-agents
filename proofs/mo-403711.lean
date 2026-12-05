import OMAStatements.S_mo_403711

/-! Proof of `mo-403711`:
1. Encode binary zero-run sequences `enc : List ℕ → ℕ` so that `(4^(n+1) - 1)/3 = enc (0 :: replicate n 1)`.
2. Eliminate the trailing zero-run via a binomial transfer operator `M_{p, q}`.
3. Express `M_{p, q}` in the binomial difference basis `D_j(m) = ∑_{i=0}^j (-1)^(j-i) C(j, i) (1 + i p)^m`,
   where `M_{p, q}` is tridiagonal with diagonal `B_j(p, q)` and off-diagonal product `A_j(p, q) C_{j+1}(p, q)`
   both symmetric in `(p, q)`.
4. At `p = 2`, the tridiagonal matrix coincides with the square of the Stieltjes step operator `U`
   governing the `row n h` triangle evaluated at `q - 1`. -/

namespace OMA.Proof_mo_403711

open scoped BigOperators
open OMA.S_mo_403711

private def enc : List ℕ → ℕ
  | [] => 0
  | r :: rs => 2 ^ r * (2 * enc rs + 1)

private lemma enc_replicate_one (n : ℕ) :
    3 * enc (List.replicate n 1) = 2 * (4 ^ n - 1) := by
  induction n with
  | zero => simp [enc]
  | succ n ih =>
    have h4 : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by norm_num)
    have h4s : 4 ^ (n + 1) = 4 * 4 ^ n := by ring
    simp only [List.replicate_succ, enc, pow_one]
    omega

private lemma enc_target (n : ℕ) :
    enc (0 :: List.replicate n 1) = (4 ^ (n + 1) - 1) / 3 := by
  have hrep := enc_replicate_one n
  have h4 : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by norm_num)
  have h4s : 4 ^ (n + 1) = 4 * 4 ^ n := by ring
  simp only [enc, pow_zero, one_mul]
  omega

private def cCoeff (p q : ℝ) (b m : ℕ) : ℝ :=
  if m = 0 then p ^ b
  else p ^ (b - m) * ((b.choose m : ℝ) + q * (b.choose (m - 1) : ℝ))

private lemma sum_Icc_one_eq {α : Type*} [AddCommMonoid α] (n : ℕ) (f : ℕ → α) :
    ∑ m ∈ Finset.Icc 1 n, f m = ∑ r ∈ Finset.range n, f (r + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), Finset.sum_range_succ, ih]

private lemma cCoeff_sum_recurrence {p q : ℝ} {u : ℕ → ℕ → ℝ} {v : ℕ → ℝ}
    (h0 : ∀ s, u 0 s = v s)
    (hstep : ∀ i s, u (i + 1) s = p * u i s + u i (s + 1) + q * v (s + i + 1)) :
    ∀ b s, u b s = ∑ m ∈ Finset.range (b + 1), cCoeff p q b m * v (s + m) := by
  intro b
  induction b with
  | zero =>
    intro s
    simp [cCoeff, h0]
  | succ b ih =>
    intro s
    rw [hstep b s, ih s, ih (s + 1)]
    rw [Finset.mul_sum]
    have hsum1 : ∑ m ∈ Finset.range (b + 1), p * (cCoeff p q b m * v (s + m)) =
        p ^ (b + 1) * v s +
        ∑ m ∈ Finset.Icc 1 b, p * cCoeff p q b m * v (s + m) := by
      rw [Finset.sum_range_succ', sum_Icc_one_eq]
      simp only [add_zero, cCoeff, ↓reduceIte]
      rw [add_comm]
      congr 1
      · ring
      · apply Finset.sum_congr rfl
        intro x _
        ring
    have hsum2 : ∑ m ∈ Finset.range (b + 1), cCoeff p q b m * v (s + 1 + m) =
        ∑ m ∈ Finset.Icc 1 (b + 1), cCoeff p q b (m - 1) * v (s + m) := by
      rw [sum_Icc_one_eq]
      apply Finset.sum_congr rfl
      intro x _
      rw [Nat.add_sub_cancel, show s + 1 + x = s + (x + 1) by omega]
    have hsum2' : ∑ m ∈ Finset.Icc 1 (b + 1), cCoeff p q b (m - 1) * v (s + m) =
        (∑ m ∈ Finset.Icc 1 b, cCoeff p q b (m - 1) * v (s + m)) +
        cCoeff p q b b * v (s + (b + 1)) := by
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ b + 1), Nat.add_sub_cancel]
    have hrhs : ∑ m ∈ Finset.range (b + 2), cCoeff p q (b + 1) m * v (s + m) =
        p ^ (b + 1) * v s +
        (∑ m ∈ Finset.Icc 1 b, cCoeff p q (b + 1) m * v (s + m)) +
        cCoeff p q (b + 1) (b + 1) * v (s + (b + 1)) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ', sum_Icc_one_eq]
      simp only [add_zero, cCoeff, ↓reduceIte]
      ring
    rw [hsum1, hsum2, hsum2', hrhs]
    have hmid : ∑ m ∈ Finset.Icc 1 b, (p * cCoeff p q b m * v (s + m) +
        cCoeff p q b (m - 1) * v (s + m)) =
        ∑ m ∈ Finset.Icc 1 b, cCoeff p q (b + 1) m * v (s + m) := by
      apply Finset.sum_congr rfl
      intro m hm
      rw [Finset.mem_Icc] at hm
      have hm0 : m ≠ 0 := by omega
      have hpow : p * p ^ (b - m) = p ^ (b + 1 - m) := by
        rw [← pow_succ', show b - m + 1 = b + 1 - m by omega]
      have hpow2 : b - (m - 1) = b + 1 - m := by omega
      rcases eq_or_lt_of_le hm.1 with rfl | hm2
      · simp only [cCoeff, one_ne_zero, ↓reduceIte, Nat.sub_self, Nat.choose_one_right,
          Nat.choose_zero_right, Nat.cast_one, Nat.cast_add, mul_one, Nat.add_sub_cancel]
        have hpb : p ^ b = p * p ^ (b - 1) := by
          rw [← pow_succ', show b - 1 + 1 = b by omega]
        rw [hpb]
        ring
      · have hm1 : m - 1 ≠ 0 := by omega
        simp only [cCoeff, hm0, hm1, ↓reduceIte, hpow2]
        have hc1 : (b + 1).choose m = b.choose (m - 1) + b.choose m := by
          cases m with
          | zero => omega
          | succ m' => exact Nat.choose_succ_succ b m'
        have hc2 : (b + 1).choose (m - 1) = b.choose (m - 1 - 1) + b.choose (m - 1) := by
          cases m with
          | zero => omega
          | succ m' =>
            cases m' with
            | zero => omega
            | succ m'' => exact Nat.choose_succ_succ b m''
        rw [hc1, hc2]
        push_cast
        rw [show p * (p ^ (b - m) * ((b.choose m : ℝ) + q * (b.choose (m - 1) : ℝ))) * v (s + m) =
            (p * p ^ (b - m)) * ((b.choose m : ℝ) + q * (b.choose (m - 1) : ℝ)) * v (s + m) by ring]
        rw [hpow]
        ring
    have htop : cCoeff p q b b * v (s + (b + 1)) + q * v (s + b + 1) =
        cCoeff p q (b + 1) (b + 1) * v (s + (b + 1)) := by
      have hs : s + b + 1 = s + (b + 1) := by omega
      rw [hs]
      cases b with
      | zero =>
        simp [cCoeff]
        ring
      | succ b' =>
        simp only [cCoeff, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.sub_self, pow_zero, one_mul, Nat.choose_self, Nat.add_sub_cancel,
          Nat.choose_succ_self_right, Nat.cast_one, Nat.cast_add]
        ring
    rw [Finset.sum_add_distrib] at hmid
    linarith

private def gSeq (a : ℕ → ℝ → ℝ → ℝ) (p q : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | n + 1, h => a (enc ((h + 1) :: List.replicate n 1)) p q

private lemma g_step_eq (a : ℕ → ℝ → ℝ → ℝ)
    (h0 : ∀ p q, a 0 p q = 1)
    (hodd : ∀ n p q, a (2 * n + 1) p q = a n p q)
    (heven : ∀ i b p q, a (2 ^ (i + 1) * (2 * b + 1)) p q =
      p * a (2 ^ i * (2 * b + 1)) p q + q * a (2 ^ (i + 1) * b) p q +
        a (2 ^ i * (4 * b + 1)) p q)
    (p q : ℝ) :
    (∀ n h, gSeq a p q (n + 1) h = ∑ m ∈ Finset.range (h + 2), cCoeff p q (h + 1) m * gSeq a p q n m) ∧
    (∀ n, a ((4 ^ (n + 1) - 1) / 3) p q = gSeq a p q n 0) := by
  have hF0 : ∀ rs, a (enc (0 :: rs)) p q = a (enc rs) p q := fun rs => by
    simp only [enc, pow_zero, one_mul]
    exact hodd (enc rs) p q
  have hF1 : ∀ i, a (enc [i + 1]) p q =
      p * a (enc [i]) p q + a (enc [i]) p q + q * 1 := fun i => by
    have h := heven i 0 p q
    simp only [enc, mul_zero, zero_add, mul_one, h0] at h ⊢
    linarith
  have hF2 : ∀ i s ts, a (enc ((i + 1) :: s :: ts)) p q =
      p * a (enc (i :: s :: ts)) p q + a (enc (i :: (s + 1) :: ts)) p q +
        q * a (enc ((s + i + 1) :: ts)) p q := fun i s ts => by
    have h := heven i (enc (s :: ts)) p q
    have h1 : 2 ^ (i + 1) * enc (s :: ts) = enc ((s + i + 1) :: ts) := by
      simp only [enc]
      rw [← mul_assoc, ← pow_add, show i + 1 + s = s + i + 1 by omega]
    have h2 : 2 ^ i * (4 * enc (s :: ts) + 1) = enc (i :: (s + 1) :: ts) := by
      simp only [enc]
      have : 4 * (2 ^ s * (2 * enc ts + 1)) = 2 * (2 ^ (s + 1) * (2 * enc ts + 1)) := by ring
      rw [this]
    rw [h1, h2] at h
    simp only [enc] at h ⊢
    linarith
  constructor
  · intro n h
    cases n with
    | zero =>
      have hu := cCoeff_sum_recurrence (p := p) (q := q)
        (u := fun b _ => a (enc [b]) p q) (v := fun _ => 1)
        (fun _ => by rw [hF0]; exact h0 p q)
        (fun i _ => hF1 i)
        (h + 1) 0
      simpa [gSeq] using hu
    | succ n =>
      have hu := cCoeff_sum_recurrence (p := p) (q := q)
        (u := fun b s => a (enc (b :: s :: List.replicate n 1)) p q)
        (v := fun s => a (enc (s :: List.replicate n 1)) p q)
        (fun s => hF0 (s :: List.replicate n 1))
        (fun i s => hF2 i s (List.replicate n 1))
        (h + 1) 1
      have hrep : 1 :: List.replicate n 1 = List.replicate (n + 1) 1 := rfl
      rw [hrep] at hu
      convert hu using 2 with m
      congr 1
      simp only [gSeq]
      rw [show 1 + m = m + 1 by omega]
  · intro n
    rw [← enc_target n, hF0]
    cases n with
    | zero => exact h0 p q
    | succ n => rfl

private lemma M_apply_pow {p q : ℝ} (hp : p ≠ 0) (h : ℕ) (k : ℝ) :
    ∑ m ∈ Finset.range (h + 2), cCoeff p q (h + 1) m * k ^ m =
      ((p + k) * (p + q * k) * (p + k) ^ h - q * k ^ 2 * k ^ h) / p := by
  have h1 : ∑ m ∈ Finset.range (h + 2), p ^ (h + 1 - m) * ((h + 1).choose m : ℝ) * k ^ m =
      (p + k) ^ (h + 1) := by
    rw [add_comm p k, add_pow]
    apply Finset.sum_congr rfl
    intro m _
    ring
  have h2 : ∑ m ∈ Finset.Icc 1 (h + 1),
      p ^ (h + 1 - m) * ((h + 1).choose (m - 1) : ℝ) * k ^ m =
      ((p + k) ^ (h + 1) - k ^ (h + 1)) * k / p := by
    have hmul : p * ∑ m ∈ Finset.Icc 1 (h + 1),
        p ^ (h + 1 - m) * ((h + 1).choose (m - 1) : ℝ) * k ^ m =
        ((p + k) ^ (h + 1) - k ^ (h + 1)) * k := by
      rw [sum_Icc_one_eq, Finset.mul_sum]
      simp only [Nat.add_sub_cancel]
      have hterm : ∀ r ∈ Finset.range (h + 1),
          p * (p ^ (h + 1 - (r + 1)) * ((h + 1).choose r : ℝ) * k ^ (r + 1)) =
          (p ^ (h + 1 - r) * ((h + 1).choose r : ℝ) * k ^ r) * k := by
        intro r hr
        rw [Finset.mem_range] at hr
        have hp' : p * p ^ (h + 1 - (r + 1)) = p ^ (h + 1 - r) := by
          rw [← pow_succ', show h + 1 - (r + 1) + 1 = h + 1 - r by omega]
        rw [pow_succ, show p * (p ^ (h + 1 - (r + 1)) * ((h + 1).choose r : ℝ) * (k ^ r * k)) =
            (p * p ^ (h + 1 - (r + 1))) * ((h + 1).choose r : ℝ) * k ^ r * k by ring, hp']
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
      have hsplit : ∑ r ∈ Finset.range (h + 2), p ^ (h + 1 - r) * ((h + 1).choose r : ℝ) * k ^ r =
          (∑ r ∈ Finset.range (h + 1), p ^ (h + 1 - r) * ((h + 1).choose r : ℝ) * k ^ r) +
          k ^ (h + 1) := by
        rw [Finset.sum_range_succ]
        simp
      rw [h1] at hsplit
      have hsub : ∑ r ∈ Finset.range (h + 1), p ^ (h + 1 - r) * ((h + 1).choose r : ℝ) * k ^ r =
          (p + k) ^ (h + 1) - k ^ (h + 1) := by linarith
      rw [hsub]
    field_simp [hp]
    linarith
  have hsplit_c : ∑ m ∈ Finset.range (h + 2), cCoeff p q (h + 1) m * k ^ m =
      (∑ m ∈ Finset.range (h + 2), p ^ (h + 1 - m) * ((h + 1).choose m : ℝ) * k ^ m) +
      q * ∑ m ∈ Finset.Icc 1 (h + 1), p ^ (h + 1 - m) * ((h + 1).choose (m - 1) : ℝ) * k ^ m := by
    rw [Finset.sum_range_succ' (fun m => cCoeff p q (h + 1) m * k ^ m),
        Finset.sum_range_succ' (fun m => p ^ (h + 1 - m) * ((h + 1).choose m : ℝ) * k ^ m),
        sum_Icc_one_eq, Finset.mul_sum]
    simp only [Nat.add_sub_cancel, cCoeff, ↓reduceIte,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, pow_zero, mul_one, Nat.sub_zero,
      Nat.choose_zero_right, Nat.cast_one]
    have hcomb : ∀ x y z : ℝ, x + y + z = (x + z) + y := fun x y z => by ring
    rw [hcomb, ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro r _
    ring
  rw [hsplit_c, h1, h2]
  field_simp [hp]
  ring

private def DSeq (p : ℝ) (j m : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (j + 1), (-1 : ℝ) ^ (j - i) * (j.choose i : ℝ) * (1 + (i : ℝ) * p) ^ m

private lemma DSeq_zero_right (p : ℝ) (j : ℕ) : DSeq p j 0 = if j = 0 then 1 else 0 := by
  cases j with
  | zero => simp [DSeq]
  | succ j =>
    simp only [DSeq, pow_zero, mul_one, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    have h := add_pow (1 : ℝ) (-1 : ℝ) (j + 1)
    simp only [add_neg_cancel, zero_pow (Nat.succ_ne_zero j), one_pow, one_mul] at h
    rw [← h]

private noncomputable def ATrid (p q : ℝ) (j : ℕ) : ℝ :=
  (1 + ((j : ℝ) + 1) * p) * (p + q + (j : ℝ) * p * q) / p

private def BTrid (p q : ℝ) (j : ℕ) : ℝ :=
  (p + q + 1) + 2 * (j : ℝ) * (p + q) + (j : ℝ) * (2 * (j : ℝ) + 1) * p * q

private def CTrid (p q : ℝ) (j : ℕ) : ℝ :=
  (j : ℝ) * p * ((j : ℝ) * q + 1)

private lemma choose_mul_identity_2_nat (j : ℕ) :
    ∀ r : ℕ, (j + 1) * j.choose r = (r + 1) * (j + 1).choose (r + 1) := by
  induction j with
  | zero =>
    intro r
    cases r with
    | zero => simp
    | succ r => simp [Nat.choose_eq_zero_of_lt (by omega : 1 < r + 2)]
  | succ j ih =>
    intro r
    cases r with
    | zero => simp [Nat.choose_one_right]
    | succ r =>
      have h1 := ih r
      have h2 := ih (r + 1)
      rw [Nat.choose_succ_succ (j + 1) (r + 1), Nat.choose_succ_succ j r]
      have h3 : (j + 1).choose (r + 1) = j.choose r + j.choose (r + 1) := Nat.choose_succ_succ j r
      simp only [Nat.succ_eq_add_one] at h1 h2 h3 ⊢
      rw [h3] at h1
      have hdist : (j + 1 + 1) * (j.choose r + j.choose (r + 1)) =
          (j + 1) * j.choose r + (j + 1) * j.choose (r + 1) + (j.choose r + j.choose (r + 1)) := by ring
      have hdist2 : (r + 1 + 1) * (j.choose r + j.choose (r + 1) + (j + 1).choose (r + 1 + 1)) =
          (r + 1) * (j.choose r + j.choose (r + 1)) + (j.choose r + j.choose (r + 1)) +
          (r + 1 + 1) * (j + 1).choose (r + 1 + 1) := by ring
      linarith

private lemma choose_mul_identity_1 (j r : ℕ) :
    ((j + 1 : ℕ) : ℝ) * (j.choose r : ℝ) = ((j + 1 : ℝ) - (r : ℝ)) * ((j + 1).choose r : ℝ) := by
  rcases le_or_gt r (j + 1) with hr | hr
  · have hnat : (j + 1) * j.choose r = (j + 1 - r) * (j + 1).choose r := by
      rcases eq_or_lt_of_le hr with rfl | hlt
      · simp
      · have hle : r ≤ j := by omega
        have h1 : j.choose r = j.choose (j - r) := (Nat.choose_symm hle).symm
        have h2 : (j + 1).choose r = (j + 1).choose (j - r + 1) := by
          rw [← Nat.choose_symm hr, show j + 1 - r = j - r + 1 by omega]
        rw [h1, h2, show j + 1 - r = j - r + 1 by omega]
        exact choose_mul_identity_2_nat j (j - r)
    have hcast : ((j + 1 - r : ℕ) : ℝ) = (j + 1 : ℝ) - (r : ℝ) := by
      rw [Nat.cast_sub hr]; push_cast; ring
    rw [← hcast]
    exact_mod_cast hnat
  · rw [Nat.choose_eq_zero_of_lt (by omega : j < r), Nat.choose_eq_zero_of_lt hr]
    simp

private lemma choose_mul_identity_2 (j r : ℕ) (hr : 1 ≤ r) :
    ((j + 1 : ℕ) : ℝ) * (j.choose (r - 1) : ℝ) = (r : ℝ) * ((j + 1).choose r : ℝ) := by
  cases r with
  | zero => omega
  | succ r' =>
    have hnat : (j + 1) * j.choose r' = (r' + 1) * (j + 1).choose (r' + 1) :=
      choose_mul_identity_2_nat j r'
    exact_mod_cast hnat

private lemma M_apply_DSeq {p q : ℝ} (hp : p ≠ 0) (j h : ℕ) :
    ∑ m ∈ Finset.range (h + 2), cCoeff p q (h + 1) m * DSeq p j m =
      ATrid p q j * DSeq p (j + 1) h + BTrid p q j * DSeq p j h +
        CTrid p q j * DSeq p (j - 1) h := by
  -- Expand LHS in terms of b_r = (1 + r * p)^h
  have hlhs : ∑ m ∈ Finset.range (h + 2), cCoeff p q (h + 1) m * DSeq p j m =
      ∑ i ∈ Finset.range (j + 1), (-1 : ℝ) ^ (j - i) * (j.choose i : ℝ) *
        (((1 + ((i : ℝ) + 1) * p) * (p + q + (i : ℝ) * p * q) / p) * (1 + ((i : ℝ) + 1) * p) ^ h +
         (-q * (1 + (i : ℝ) * p) ^ 2 / p) * (1 + (i : ℝ) * p) ^ h) := by
    simp_rw [DSeq, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    have hpull : ∑ m ∈ Finset.range (h + 2),
        cCoeff p q (h + 1) m * ((-1 : ℝ) ^ (j - i) * (j.choose i : ℝ) * (1 + (i : ℝ) * p) ^ m) =
        (-1 : ℝ) ^ (j - i) * (j.choose i : ℝ) *
        ∑ m ∈ Finset.range (h + 2), cCoeff p q (h + 1) m * (1 + (i : ℝ) * p) ^ m := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m _; ring
    rw [hpull, M_apply_pow hp h (1 + (i : ℝ) * p)]
    congr 1
    have hpk : p + (1 + (i : ℝ) * p) = 1 + ((i : ℝ) + 1) * p := by ring
    rw [hpk]
    field_simp [hp]
    ring
  rw [hlhs]
  -- Reindex both sides as ∑ r ∈ range (j + 2), coeff(r) * (1 + r * p)^h
  let b : ℕ → ℝ := fun r => (1 + (r : ℝ) * p) ^ h
  let α : ℕ → ℝ := fun i => (1 + ((i : ℝ) + 1) * p) * (p + q + (i : ℝ) * p * q) / p
  let β : ℕ → ℝ := fun i => -q * (1 + (i : ℝ) * p) ^ 2 / p
  have hlhs2 : ∑ i ∈ Finset.range (j + 1),
      (-1 : ℝ) ^ (j - i) * (j.choose i : ℝ) * (α i * b (i + 1) + β i * b i) =
      ∑ r ∈ Finset.range (j + 2),
        ((if r = 0 then 0 else (-1 : ℝ) ^ (j + 1 - r) * (j.choose (r - 1) : ℝ) * α (r - 1)) +
         (if r ≤ j then (-1 : ℝ) ^ (j - r) * (j.choose r : ℝ) * β r else 0)) * b r := by
    have hsplit : ∑ i ∈ Finset.range (j + 1),
        (-1 : ℝ) ^ (j - i) * (j.choose i : ℝ) * (α i * b (i + 1) + β i * b i) =
        (∑ i ∈ Finset.range (j + 1), (-1 : ℝ) ^ (j - i) * (j.choose i : ℝ) * α i * b (i + 1)) +
        (∑ i ∈ Finset.range (j + 1), (-1 : ℝ) ^ (j - i) * (j.choose i : ℝ) * β i * b i) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _; ring
    rw [hsplit]
    have hs1 : ∑ i ∈ Finset.range (j + 1), (-1 : ℝ) ^ (j - i) * (j.choose i : ℝ) * α i * b (i + 1) =
        ∑ r ∈ Finset.range (j + 2),
          (if r = 0 then 0 else (-1 : ℝ) ^ (j + 1 - r) * (j.choose (r - 1) : ℝ) * α (r - 1)) * b r := by
      symm
      rw [Finset.sum_range_succ']
      simp only [↓reduceIte, zero_mul, add_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        Nat.add_sub_cancel]
      apply Finset.sum_congr rfl
      intro i _
      rw [show j + 1 - (i + 1) = j - i by omega]
    have hs2 : ∑ i ∈ Finset.range (j + 1), (-1 : ℝ) ^ (j - i) * (j.choose i : ℝ) * β i * b i =
        ∑ r ∈ Finset.range (j + 2),
          (if r ≤ j then (-1 : ℝ) ^ (j - r) * (j.choose r : ℝ) * β r else 0) * b r := by
      symm
      rw [Finset.sum_range_succ]
      simp only [show ¬ (j + 1 ≤ j) by omega, ↓reduceIte, zero_mul, add_zero]
      apply Finset.sum_congr rfl
      intro r hr
      rw [Finset.mem_range] at hr
      simp [show r ≤ j by omega]
    rw [hs1, hs2, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r _; ring
  have hrhs2 : ATrid p q j * DSeq p (j + 1) h + BTrid p q j * DSeq p j h +
      CTrid p q j * DSeq p (j - 1) h =
      ∑ r ∈ Finset.range (j + 2),
        (ATrid p q j * ((-1 : ℝ) ^ (j + 1 - r) * ((j + 1).choose r : ℝ)) +
         (if r ≤ j then BTrid p q j * ((-1 : ℝ) ^ (j - r) * (j.choose r : ℝ)) else 0) +
         (if 1 ≤ j ∧ r ≤ j - 1 then CTrid p q j * ((-1 : ℝ) ^ (j - 1 - r) * ((j - 1).choose r : ℝ)) else 0)) * b r := by
    have hA : ATrid p q j * DSeq p (j + 1) h =
        ∑ r ∈ Finset.range (j + 2), ATrid p q j * ((-1 : ℝ) ^ (j + 1 - r) * ((j + 1).choose r : ℝ)) * b r := by
      simp only [DSeq, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _; dsimp [b]; ring
    have hB : BTrid p q j * DSeq p j h =
        ∑ r ∈ Finset.range (j + 2),
          (if r ≤ j then BTrid p q j * ((-1 : ℝ) ^ (j - r) * (j.choose r : ℝ)) else 0) * b r := by
      rw [Finset.sum_range_succ]
      simp only [show ¬ (j + 1 ≤ j) by omega, ↓reduceIte, zero_mul, add_zero, DSeq, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r hr
      rw [Finset.mem_range] at hr
      simp only [show r ≤ j by omega, ↓reduceIte]
      dsimp [b]; ring
    have hC : CTrid p q j * DSeq p (j - 1) h =
        ∑ r ∈ Finset.range (j + 2),
          (if 1 ≤ j ∧ r ≤ j - 1 then CTrid p q j * ((-1 : ℝ) ^ (j - 1 - r) * ((j - 1).choose r : ℝ)) else 0) * b r := by
      cases j with
      | zero =>
        simp [CTrid]
      | succ j' =>
        simp only [Nat.add_sub_cancel, le_add_iff_nonneg_left, zero_le, true_and]
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        simp only [show ¬ (j' + 1 + 1 ≤ j') by omega, show ¬ (j' + 1 ≤ j') by omega,
          ↓reduceIte, zero_mul, add_zero, DSeq, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro r hr
        rw [Finset.mem_range] at hr
        simp only [show r ≤ j' by omega, ↓reduceIte]
        dsimp [b]; ring
    rw [hA, hB, hC, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r _; ring
  have hlhs_match : ∑ i ∈ Finset.range (j + 1), (-1 : ℝ) ^ (j - i) * (j.choose i : ℝ) *
        (((1 + ((i : ℝ) + 1) * p) * (p + q + (i : ℝ) * p * q) / p) * (1 + ((i : ℝ) + 1) * p) ^ h +
         (-q * (1 + (i : ℝ) * p) ^ 2 / p) * (1 + (i : ℝ) * p) ^ h) =
      ∑ i ∈ Finset.range (j + 1), (-1 : ℝ) ^ (j - i) * (j.choose i : ℝ) * (α i * b (i + 1) + β i * b i) := by
    apply Finset.sum_congr rfl
    intro i _
    dsimp [α, β, b]
    push_cast
    ring
  rw [hlhs_match, hlhs2, hrhs2]
  apply Finset.sum_congr rfl
  intro r hr
  rw [Finset.mem_range] at hr
  congr 1
  -- Termwise coefficient equality for every r ≤ j + 1
  cases j with
  | zero =>
    have hr2 : r = 0 ∨ r = 1 := by omega
    rcases hr2 with rfl | rfl
    · simp only [ATrid, BTrid, β, ↓reduceIte, le_refl,
        show ¬ (1 ≤ 0) by omega, false_and, Nat.choose_zero_right, Nat.cast_one]
      field_simp [hp]; ring
    · simp only [ATrid, α, one_ne_zero, ↓reduceIte, Nat.sub_self,
        Nat.cast_one, Nat.choose_self, Nat.cast_zero, zero_mul,
        show ¬ (1 ≤ 0) by omega, false_and]
      field_simp [hp]; ring
  | succ j' =>
    -- j = j' + 1 ≥ 1
    have hsign1 : ∀ (k : ℕ), r ≤ k → (-1 : ℝ) ^ (k + 1 - r) = - (-1 : ℝ) ^ (k - r) := fun k hk => by
      rw [show k + 1 - r = (k - r) + 1 by omega, pow_succ]; ring
    have hsign2 : r ≤ j' → (-1 : ℝ) ^ (j' + 1 + 1 - r) = (-1 : ℝ) ^ (j' - r) := fun hk => by
      rw [show j' + 1 + 1 - r = (j' - r) + 2 by omega, pow_add]; ring
    have hch1 : ((j' + 2 : ℕ) : ℝ) * ((j' + 1).choose r : ℝ) =
        ((j' + 2 : ℝ) - (r : ℝ)) * ((j' + 2).choose r : ℝ) := by
      have h := choose_mul_identity_1 (j' + 1) r
      push_cast at h ⊢
      linarith
    have hch2 : 1 ≤ r → ((j' + 2 : ℕ) : ℝ) * ((j' + 1).choose (r - 1) : ℝ) =
        (r : ℝ) * ((j' + 2).choose r : ℝ) := fun hr1 => by
      have h := choose_mul_identity_2 (j' + 1) r hr1
      push_cast at h ⊢
      linarith
    have hch3 : ((j' + 1 : ℕ) : ℝ) * ((j' + 2 : ℕ) : ℝ) * (j'.choose r : ℝ) =
        ((j' + 1 : ℝ) - (r : ℝ)) * ((j' + 2 : ℝ) - (r : ℝ)) * ((j' + 2).choose r : ℝ) := by
      have ha := choose_mul_identity_1 j' r
      have hb := choose_mul_identity_1 (j' + 1) r
      push_cast at ha hb ⊢
      nlinarith
    have hnz : ((j' + 1 : ℕ) : ℝ) * ((j' + 2 : ℕ) : ℝ) ≠ 0 := by
      have h1 : (0 : ℝ) < ((j' + 1 : ℕ) : ℝ) := by positivity
      have h2 : (0 : ℝ) < ((j' + 2 : ℕ) : ℝ) := by positivity
      exact mul_ne_zero h1.ne' h2.ne'
    apply mul_left_cancel₀ hnz
    rcases eq_or_lt_of_le (Nat.zero_le r) with rfl | hrpos
    · simp only [↓reduceIte, zero_le, le_add_iff_nonneg_left, true_and, Nat.add_sub_cancel,
        Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, Nat.cast_zero, ATrid, BTrid, CTrid, β]
      rw [pow_succ (-1 : ℝ) (j' + 1), pow_succ (-1 : ℝ) j']
      push_cast
      field_simp [hp]
      ring
    · rcases eq_or_lt_of_le (show r ≤ j' + 2 by omega) with rfl | hrl1
      · simp only [show j' + 2 ≠ 0 by omega, ↓reduceIte, Nat.sub_self,
          pow_zero, one_mul, Nat.add_sub_cancel, show j' + 2 - 1 = j' + 1 by omega,
          Nat.choose_self, Nat.cast_one,
          show ¬ (j' + 2 ≤ j' + 1) by omega, show ¬ (j' + 2 ≤ j') by omega, and_false,
          ATrid, α, add_zero]
        push_cast
        field_simp [hp]
      · rcases eq_or_lt_of_le (show r ≤ j' + 1 by omega) with rfl | hrl2
        · have hchoose_self : (j' + 1).choose (j' + 1) = 1 := Nat.choose_self _
          have hchoose_pred : (j' + 2).choose (j' + 1) = j' + 2 := Nat.choose_succ_self_right (j' + 1)
          have hchoose_j : (j' + 1).choose j' = j' + 1 := Nat.choose_succ_self_right j'
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
            le_refl, show ¬ (j' + 1 ≤ j') by omega, and_false, add_zero,
            show j' + 1 + 1 - (j' + 1) = 1 by omega, pow_one, Nat.sub_self, pow_zero, one_mul,
            hchoose_self, hchoose_pred, hchoose_j, ATrid, BTrid, α, β]
          push_cast
          field_simp [hp]
          ring
        · have hrle : r ≤ j' := by omega
          have hr1 : 1 ≤ r := by omega
          have hrm1 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
            rw [Nat.cast_sub hr1]; simp
          have hch2' := hch2 hr1
          simp only [show r ≠ 0 by omega, ↓reduceIte, show r ≤ j' + 1 by omega,
            le_add_iff_nonneg_left, zero_le, true_and, hrle, Nat.add_sub_cancel,
            ATrid, BTrid, CTrid, α, β]
          rw [hsign2 hrle, hsign1 j' hrle, hrm1]
          push_cast at hch1 hch2' hch3 ⊢
          have hL1 : ((j' : ℝ) + 1) * ((j' : ℝ) + 2) * ((j' + 1).choose (r - 1) : ℝ) =
              ((j' : ℝ) + 1) * (r : ℝ) * ((j' + 2).choose r : ℝ) := by nlinarith [hch2']
          have hL2 : ((j' : ℝ) + 1) * ((j' : ℝ) + 2) * ((j' + 1).choose r : ℝ) =
              ((j' : ℝ) + 1) * ((j' : ℝ) + 2 - (r : ℝ)) * ((j' + 2).choose r : ℝ) := by nlinarith [hch1]
          have hL3 : ((j' : ℝ) + 1) * ((j' : ℝ) + 2) * (j'.choose r : ℝ) =
              ((j' : ℝ) + 1 - (r : ℝ)) * ((j' : ℝ) + 2 - (r : ℝ)) * ((j' + 2).choose r : ℝ) := hch3
          have hpoly :
              ((j' : ℝ) + 1) * ((j' : ℝ) + 2) *
                ((-1 : ℝ) ^ (j' - r) * ((j' + 1).choose (r - 1) : ℝ) *
                    ((1 + (r : ℝ) * p) * (p + q + ((r : ℝ) - 1) * p * q)) +
                  -(-1 : ℝ) ^ (j' - r) * ((j' + 1).choose r : ℝ) * (-q * (1 + (r : ℝ) * p) ^ 2)) =
              ((j' : ℝ) + 1) * ((j' : ℝ) + 2) *
                ((1 + ((j' : ℝ) + 2) * p) * (p + q + ((j' : ℝ) + 1) * p * q) *
                    ((-1 : ℝ) ^ (j' - r) * ((j' + 2).choose r : ℝ)) +
                  p * (p + q + 1 + 2 * ((j' : ℝ) + 1) * (p + q) +
                      ((j' : ℝ) + 1) * (2 * ((j' : ℝ) + 1) + 1) * p * q) *
                    (-(-1 : ℝ) ^ (j' - r) * ((j' + 1).choose r : ℝ)) +
                  p * ((j' : ℝ) + 1) * p * (((j' : ℝ) + 1) * q + 1) *
                    ((-1 : ℝ) ^ (j' - r) * (j'.choose r : ℝ))) := by
            calc
              ((j' : ℝ) + 1) * ((j' : ℝ) + 2) *
                  ((-1 : ℝ) ^ (j' - r) * ((j' + 1).choose (r - 1) : ℝ) *
                      ((1 + (r : ℝ) * p) * (p + q + ((r : ℝ) - 1) * p * q)) +
                    -(-1 : ℝ) ^ (j' - r) * ((j' + 1).choose r : ℝ) * (-q * (1 + (r : ℝ) * p) ^ 2))
                  = (-1 : ℝ) ^ (j' - r) *
                      ((((j' : ℝ) + 1) * ((j' : ℝ) + 2) * ((j' + 1).choose (r - 1) : ℝ)) *
                          ((1 + (r : ℝ) * p) * (p + q + ((r : ℝ) - 1) * p * q)) +
                        (((j' : ℝ) + 1) * ((j' : ℝ) + 2) * ((j' + 1).choose r : ℝ)) *
                          (q * (1 + (r : ℝ) * p) ^ 2)) := by ring
              _ = (-1 : ℝ) ^ (j' - r) *
                      ((((j' : ℝ) + 1) * (r : ℝ) * ((j' + 2).choose r : ℝ)) *
                          ((1 + (r : ℝ) * p) * (p + q + ((r : ℝ) - 1) * p * q)) +
                        (((j' : ℝ) + 1) * ((j' : ℝ) + 2 - (r : ℝ)) * ((j' + 2).choose r : ℝ)) *
                          (q * (1 + (r : ℝ) * p) ^ 2)) := by rw [hL1, hL2]
              _ = (-1 : ℝ) ^ (j' - r) *
                      (((j' : ℝ) + 1) * ((j' : ℝ) + 2) * ((j' + 2).choose r : ℝ) *
                          ((1 + ((j' : ℝ) + 2) * p) * (p + q + ((j' : ℝ) + 1) * p * q)) -
                        (((j' : ℝ) + 1) * ((j' : ℝ) + 2 - (r : ℝ)) * ((j' + 2).choose r : ℝ)) *
                          (p * (p + q + 1 + 2 * ((j' : ℝ) + 1) * (p + q) +
                            ((j' : ℝ) + 1) * (2 * ((j' : ℝ) + 1) + 1) * p * q)) +
                        (((j' : ℝ) + 1 - (r : ℝ)) * ((j' : ℝ) + 2 - (r : ℝ)) * ((j' + 2).choose r : ℝ)) *
                          (((j' : ℝ) + 1) * p ^ 2 * (((j' : ℝ) + 1) * q + 1))) := by ring
              _ = (-1 : ℝ) ^ (j' - r) *
                      (((j' : ℝ) + 1) * ((j' : ℝ) + 2) * ((j' + 2).choose r : ℝ) *
                          ((1 + ((j' : ℝ) + 2) * p) * (p + q + ((j' : ℝ) + 1) * p * q)) -
                        (((j' : ℝ) + 1) * ((j' : ℝ) + 2) * ((j' + 1).choose r : ℝ)) *
                          (p * (p + q + 1 + 2 * ((j' : ℝ) + 1) * (p + q) +
                            ((j' : ℝ) + 1) * (2 * ((j' : ℝ) + 1) + 1) * p * q)) +
                        (((j' : ℝ) + 1) * ((j' : ℝ) + 2) * (j'.choose r : ℝ)) *
                          (((j' : ℝ) + 1) * p ^ 2 * (((j' : ℝ) + 1) * q + 1))) := by rw [← hL2, ← hL3]
              _ = ((j' : ℝ) + 1) * ((j' : ℝ) + 2) *
                    ((1 + ((j' : ℝ) + 2) * p) * (p + q + ((j' : ℝ) + 1) * p * q) *
                        ((-1 : ℝ) ^ (j' - r) * ((j' + 2).choose r : ℝ)) +
                      p * (p + q + 1 + 2 * ((j' : ℝ) + 1) * (p + q) +
                          ((j' : ℝ) + 1) * (2 * ((j' : ℝ) + 1) + 1) * p * q) *
                        (-(-1 : ℝ) ^ (j' - r) * ((j' + 1).choose r : ℝ)) +
                      p * ((j' : ℝ) + 1) * p * (((j' : ℝ) + 1) * q + 1) *
                        ((-1 : ℝ) ^ (j' - r) * (j'.choose r : ℝ))) := by ring
          have hclear : ∀ M a b c d e : ℝ, M * (a + b) = M * (c + p * d + p * e) →
              M * (a / p + b / p) = M * (c / p + d + e) := fun M a b c d e h => by
            apply mul_left_cancel₀ hp
            calc p * (M * (a / p + b / p))
                = M * (p * (a / p) + p * (b / p)) := by ring
              _ = M * (a + b) := by rw [mul_div_cancel₀ _ hp, mul_div_cancel₀ _ hp]
              _ = M * (c + p * d + p * e) := h
              _ = M * (p * (c / p) + p * d + p * e) := by rw [mul_div_cancel₀ _ hp]
              _ = p * (M * (c / p + d + e)) := by ring
          simp only [← mul_div_assoc, div_mul_eq_mul_div]
          apply hclear
          linear_combination hpoly

private def vJ (B P : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, j => if j = 0 then 1 else 0
  | n + 1, j =>
    (if j = 0 then 0 else vJ B P n (j - 1)) +
      B j * vJ B P n j + P j * vJ B P n (j + 1)

private lemma vJ_eq_zero_of_lt (B P : ℕ → ℝ) : ∀ n j, n < j → vJ B P n j = 0 := by
  intro n
  induction n with
  | zero =>
    intro j hj
    simp [vJ, show j ≠ 0 by omega]
  | succ n ih =>
    intro j hj
    simp only [vJ, show j ≠ 0 by omega, ↓reduceIte]
    rw [ih (j - 1) (by omega), ih j (by omega), ih (j + 1) (by omega)]
    ring

private def prodScale (A : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | j + 1 => A j * prodScale A j

private lemma g_eq_vJ_sum {p q : ℝ} (hp : p ≠ 0) {g : ℕ → ℕ → ℝ}
    (hg0 : ∀ h, g 0 h = 1)
    (hgstep : ∀ n h, g (n + 1) h = ∑ m ∈ Finset.range (h + 2), cCoeff p q (h + 1) m * g n m) :
    ∀ n h, g n h =
      ∑ j ∈ Finset.range (n + 1),
        prodScale (ATrid p q) j *
          vJ (BTrid p q) (fun k => ATrid p q k * CTrid p q (k + 1)) n j * DSeq p j h := by
  let P : ℕ → ℝ := fun k => ATrid p q k * CTrid p q (k + 1)
  let c : ℕ → ℕ → ℝ := fun n j => prodScale (ATrid p q) j * vJ (BTrid p q) P n j
  have hc_zero : ∀ n j, n < j → c n j = 0 := fun n j hj => by
    simp [c, vJ_eq_zero_of_lt _ _ n j hj]
  have hc_step : ∀ n j, c (n + 1) j =
      (if j = 0 then 0 else ATrid p q (j - 1) * c n (j - 1)) +
      BTrid p q j * c n j + CTrid p q (j + 1) * c n (j + 1) := by
    intro n j
    cases j with
    | zero =>
      simp only [c, prodScale, vJ, ↓reduceIte, zero_add, one_mul, P]
      ring
    | succ j =>
      simp only [c, prodScale, vJ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, P]
      ring
  intro n
  induction n with
  | zero =>
    intro h
    simp [hg0, prodScale, vJ, DSeq]
  | succ n ih =>
    intro h
    rw [hgstep n h]
    simp_rw [ih, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ j ∈ Finset.range (n + 1),
        ∑ m ∈ Finset.range (h + 2), cCoeff p q (h + 1) m * (c n j * DSeq p j m) =
        c n j * (ATrid p q j * DSeq p (j + 1) h + BTrid p q j * DSeq p j h +
          CTrid p q j * DSeq p (j - 1) h) := by
      intro j _
      rw [← M_apply_DSeq hp j h, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m _; ring
    change ∑ j ∈ Finset.range (n + 1),
        ∑ m ∈ Finset.range (h + 2), cCoeff p q (h + 1) m * (c n j * DSeq p j m) =
        ∑ j ∈ Finset.range (n + 2), c (n + 1) j * DSeq p j h
    rw [Finset.sum_congr rfl hinner]
    have hsplit : ∑ j ∈ Finset.range (n + 1),
        c n j * (ATrid p q j * DSeq p (j + 1) h + BTrid p q j * DSeq p j h +
          CTrid p q j * DSeq p (j - 1) h) =
        (∑ j ∈ Finset.range (n + 1), ATrid p q j * c n j * DSeq p (j + 1) h) +
        (∑ j ∈ Finset.range (n + 1), BTrid p q j * c n j * DSeq p j h) +
        (∑ j ∈ Finset.range (n + 1), CTrid p q j * c n j * DSeq p (j - 1) h) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _; ring
    rw [hsplit]
    have hA : ∑ j ∈ Finset.range (n + 1), ATrid p q j * c n j * DSeq p (j + 1) h =
        ∑ j ∈ Finset.range (n + 2),
          (if j = 0 then 0 else ATrid p q (j - 1) * c n (j - 1)) * DSeq p j h := by
      symm
      rw [Finset.sum_range_succ']
      simp
    have hB : ∑ j ∈ Finset.range (n + 1), BTrid p q j * c n j * DSeq p j h =
        ∑ j ∈ Finset.range (n + 2), BTrid p q j * c n j * DSeq p j h := by
      symm
      rw [Finset.sum_range_succ, hc_zero n (n + 1) (by omega)]
      simp
    have hC : ∑ j ∈ Finset.range (n + 1), CTrid p q j * c n j * DSeq p (j - 1) h =
        ∑ j ∈ Finset.range (n + 2), CTrid p q (j + 1) * c n (j + 1) * DSeq p j h := by
      rw [Finset.sum_range_succ' (fun j => CTrid p q j * c n j * DSeq p (j - 1) h)]
      simp only [CTrid, Nat.cast_zero, zero_mul, add_zero, Nat.add_sub_cancel]
      symm
      rw [Finset.sum_range_succ, Finset.sum_range_succ,
        hc_zero n (n + 2) (by omega), hc_zero n (n + 1) (by omega)]
      simp
    rw [hA, hB, hC, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [hc_step n j]
    ring

private lemma g_zero_eq_vJ {p q : ℝ} (hp : p ≠ 0) (g : ℕ → ℕ → ℝ)
    (hg0 : ∀ h, g 0 h = 1)
    (hgstep : ∀ n h, g (n + 1) h = ∑ m ∈ Finset.range (h + 2), cCoeff p q (h + 1) m * g n m)
    (n : ℕ) :
    g n 0 = vJ (BTrid p q) (fun k => ATrid p q k * CTrid p q (k + 1)) n 0 := by
  rw [g_eq_vJ_sum hp hg0 hgstep n 0]
  rw [Finset.sum_range_succ']
  have hrest : ∑ x ∈ Finset.range n,
      prodScale (ATrid p q) (x + 1) *
        vJ (BTrid p q) (fun k => ATrid p q k * CTrid p q (k + 1)) n (x + 1) *
        DSeq p (x + 1) 0 = 0 := by
    apply Finset.sum_eq_zero
    intro x _
    rw [DSeq_zero_right]
    simp
  rw [hrest, zero_add, DSeq_zero_right]
  simp [prodScale]

private def stieltjesU (w : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, k => if k = 0 then 1 else 0
  | m + 1, k => (if k = 0 then 0 else stieltjesU w m (k - 1)) + w k * stieltjesU w m (k + 1)

private lemma stieltjesU_succ (w : ℕ → ℝ) (m k : ℕ) :
    stieltjesU w (m + 1) k =
      (if k = 0 then 0 else stieltjesU w m (k - 1)) + w k * stieltjesU w m (k + 1) := rfl

private lemma stieltjesU_even_odd_vJ (w : ℕ → ℝ) :
    ∀ n j, stieltjesU w (2 * n + 1) (2 * j + 1) =
      vJ (fun k => w (2 * k) + w (2 * k + 1)) (fun k => w (2 * k + 1) * w (2 * k + 2)) n j := by
  intro n
  induction n with
  | zero =>
    intro j
    cases j with
    | zero => simp [stieltjesU, vJ]
    | succ j => simp [stieltjesU, vJ]
  | succ n ih =>
    intro j
    have hstep : 2 * (n + 1) + 1 = ((2 * n + 1) + 1) + 1 := by omega
    rw [hstep, stieltjesU_succ w ((2 * n + 1) + 1)]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    rw [stieltjesU_succ w (2 * n + 1) (2 * j), stieltjesU_succ w (2 * n + 1) (2 * j + 1 + 1)]
    have h1 := ih j
    have h2 := ih (j + 1)
    cases j with
    | zero =>
      simp only [mul_zero, zero_add, show (1 + 1 : ℕ) ≠ 0 by omega, ↓reduceIte, vJ] at h1 h2 ⊢
      have h2' : stieltjesU w (2 * n + 1) (1 + 1 + 1) =
          vJ (fun k => w (2 * k) + w (2 * k + 1)) (fun k => w (2 * k + 1) * w (2 * k + 2)) n 1 := by
        simpa using h2
      rw [h1, h2']
      ring
    | succ j' =>
      have h0 := ih j'
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        show 2 * (j' + 1) ≠ 0 by omega, show 2 * (j' + 1) - 1 = 2 * j' + 1 by omega,
        vJ, Nat.add_sub_cancel] at h0 h1 h2 ⊢
      have h2' : stieltjesU w (2 * n + 1) (2 * (j' + 1) + 1 + 1 + 1) =
          vJ (fun k => w (2 * k) + w (2 * k + 1)) (fun k => w (2 * k + 1) * w (2 * k + 2)) n (j' + 1 + 1) := by
        simpa [show 2 * (j' + 1) + 1 + 1 + 1 = 2 * (j' + 1 + 1) + 1 by omega] using h2
      have hw2 : w (2 * (j' + 1) + 1 + 1) = w (2 * (j' + 1) + 2) := rfl
      rw [h0, h1, h2', hw2]
      ring

private def rowVal (w : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | n + 1, h => ∑ j ∈ Finset.range (h + 1), w j * rowVal w n (j + 1)

private lemma stieltjesU_eq_rowVal (w : ℕ → ℝ) :
    ∀ m k, stieltjesU w m k =
      if k ≤ m ∧ (m - k) % 2 = 0 then rowVal w ((m - k) / 2) k else 0 := by
  intro m
  induction m with
  | zero =>
    intro k
    cases k with
    | zero => simp [stieltjesU, rowVal]
    | succ k => simp [stieltjesU]
  | succ m ih =>
    intro k
    simp only [stieltjesU, ih]
    cases k with
    | zero =>
      simp only [↓reduceIte, zero_add, Nat.sub_zero, zero_le, true_and]
      by_cases hpar : (m + 1) % 2 = 0
      · have h1 : 1 ≤ m := by omega
        have h2 : (m - 1) % 2 = 0 := by omega
        have hdiv : (m + 1) / 2 = (m - 1) / 2 + 1 := by omega
        simp only [hpar, h1, h2, and_self, ↓reduceIte, hdiv, rowVal, zero_add, Finset.range_one,
          Finset.sum_singleton]
      · have h2 : ¬ (1 ≤ m ∧ (m - 1) % 2 = 0) := by omega
        simp [hpar, h2]
    | succ k =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      by_cases hcond : k + 1 ≤ m + 1 ∧ (m + 1 - (k + 1)) % 2 = 0
      · obtain ⟨hle, hpar⟩ := hcond
        have hc1 : k ≤ m ∧ (m - k) % 2 = 0 := ⟨by omega, by omega⟩
        simp only [hle, hpar, hc1, and_self, ↓reduceIte]
        have hsub : m + 1 - (k + 1) = m - k := by omega
        rw [hsub]
        by_cases hle2 : k + 2 ≤ m
        · have hc2 : k + 1 + 1 ≤ m ∧ (m - (k + 1 + 1)) % 2 = 0 := ⟨by omega, by omega⟩
          simp only [hc2, and_self, ↓reduceIte]
          have hdiv : (m - k) / 2 = (m - (k + 1 + 1)) / 2 + 1 := by omega
          rw [hdiv]
          simp only [rowVal, Finset.sum_range_succ]
        · have hmk : m = k := by omega
          subst hmk
          have hc2 : ¬ (m + 1 + 1 ≤ m ∧ (m - (m + 1 + 1)) % 2 = 0) := by omega
          simp only [hc2, ↓reduceIte, mul_zero, add_zero, Nat.sub_self, Nat.zero_div, rowVal]
      · have hc1 : ¬ (k ≤ m ∧ (m - k) % 2 = 0) := by omega
        have hc2 : ¬ (k + 1 + 1 ≤ m ∧ (m - (k + 1 + 1)) % 2 = 0) := by omega
        simp only [hcond, hc1, hc2, ↓reduceIte, mul_zero, add_zero]

private lemma row_eval_eq_rowVal (q : ℝ) :
    ∀ n h, (row n h).eval (q - 1) =
      rowVal (fun j => ((j : ℝ) + 1) * ((j : ℝ) * q + 2) / 2) n h := by
  intro n
  induction n with
  | zero => intro h; simp [row, rowVal]
  | succ n ih =>
    intro h
    simp only [row, rowVal, Polynomial.eval_finsetSum, Polynomial.eval_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [ih (j + 1)]
    congr 1
    simp only [weight, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    ring

private lemma row_natDegree_le : ∀ n h, (row n h).natDegree ≤ n := by
  intro n
  induction n with
  | zero => intro h; simp [row]
  | succ n ih =>
    intro h
    simp only [row]
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro j _
    have hw : (weight j).natDegree ≤ 1 := by
      unfold weight
      refine (Polynomial.natDegree_add_le _ _).trans ?_
      simp only [Polynomial.natDegree_C, max_le_iff, zero_le, and_true]
      exact Polynomial.natDegree_mul_le.trans (by simp)
    have hih := ih (j + 1)
    exact (Polynomial.natDegree_mul_le).trans (by omega : (weight j).natDegree + (row n (j + 1)).natDegree ≤ n + 1)

private lemma row_eval_eq_sum_T (n : ℕ) (q : ℝ) :
    (row n 0).eval (q - 1) = ∑ k ∈ Finset.range (n + 1), (q - 1) ^ (n - k) * T n k := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (row_natDegree_le n 0))]
  have hrev := Finset.sum_range_reflect (fun i => (row n 0).coeff i * (q - 1) ^ i) (n + 1)
  rw [← hrev]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  simp only [T, show n + 1 - 1 - k = n - k by omega]
  ring

private lemma even_decomp : ∀ k : ℕ, 0 < k → k % 2 = 0 →
    ∃ i b : ℕ, k = 2 ^ (i + 1) * (2 * b + 1) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk hpar
    set t := k / 2
    have hkt : k = 2 * t := by omega
    have htpos : 0 < t := by omega
    by_cases htpar : t % 2 = 1
    · refine ⟨0, t / 2, ?_⟩
      omega
    · obtain ⟨i, b, hb⟩ := ih t (by omega) htpos (by omega)
      refine ⟨i + 1, b, ?_⟩
      rw [hkt, hb]
      ring

private lemma continuous_a_left (a : ℕ → ℝ → ℝ → ℝ)
    (h0 : ∀ p q, a 0 p q = 1)
    (hodd : ∀ n p q, a (2 * n + 1) p q = a n p q)
    (heven : ∀ i b p q, a (2 ^ (i + 1) * (2 * b + 1)) p q =
      p * a (2 ^ i * (2 * b + 1)) p q + q * a (2 ^ (i + 1) * b) p q +
        a (2 ^ i * (4 * b + 1)) p q)
    (q₀ : ℝ) :
    ∀ k, Continuous (fun p => a k p q₀) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · simpa [h0] using continuous_const
    · by_cases hpar : k % 2 = 1
      · have hk : k = 2 * (k / 2) + 1 := by omega
        have heq : (fun p => a k p q₀) = (fun p => a (k / 2) p q₀) := by
          funext p
          conv_lhs => rw [hk]
          exact hodd (k / 2) p q₀
        rw [heq]
        exact ih (k / 2) (by omega)
      · obtain ⟨i, b, hk_eq⟩ := even_decomp k (by omega) (by omega)
        have heq : (fun p => a k p q₀) = (fun p =>
            p * a (2 ^ i * (2 * b + 1)) p q₀ + q₀ * a (2 ^ (i + 1) * b) p q₀ +
              a (2 ^ i * (4 * b + 1)) p q₀) := by
          funext p; rw [hk_eq, heven]
        rw [heq]
        have hpow_pos : 0 < 2 ^ i := pow_pos (by norm_num) i
        have hlt1 : 2 ^ i * (2 * b + 1) < k := by rw [hk_eq, pow_succ]; nlinarith
        have hlt2 : 2 ^ (i + 1) * b < k := by rw [hk_eq]; nlinarith [pow_pos (by norm_num : 0 < 2) (i + 1)]
        have hlt3 : 2 ^ i * (4 * b + 1) < k := by rw [hk_eq, pow_succ]; nlinarith
        exact ((continuous_id.mul (ih _ hlt1)).add (continuous_const.mul (ih _ hlt2))).add (ih _ hlt3)

private lemma continuous_a_right (a : ℕ → ℝ → ℝ → ℝ)
    (h0 : ∀ p q, a 0 p q = 1)
    (hodd : ∀ n p q, a (2 * n + 1) p q = a n p q)
    (heven : ∀ i b p q, a (2 ^ (i + 1) * (2 * b + 1)) p q =
      p * a (2 ^ i * (2 * b + 1)) p q + q * a (2 ^ (i + 1) * b) p q +
        a (2 ^ i * (4 * b + 1)) p q)
    (p₀ : ℝ) :
    ∀ k, Continuous (fun q => a k p₀ q) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · simpa [h0] using continuous_const
    · by_cases hpar : k % 2 = 1
      · have hk : k = 2 * (k / 2) + 1 := by omega
        have heq : (fun q => a k p₀ q) = (fun q => a (k / 2) p₀ q) := by
          funext q
          conv_lhs => rw [hk]
          exact hodd (k / 2) p₀ q
        rw [heq]
        exact ih (k / 2) (by omega)
      · obtain ⟨i, b, hk_eq⟩ := even_decomp k (by omega) (by omega)
        have heq : (fun q => a k p₀ q) = (fun q =>
            p₀ * a (2 ^ i * (2 * b + 1)) p₀ q + q * a (2 ^ (i + 1) * b) p₀ q +
              a (2 ^ i * (4 * b + 1)) p₀ q) := by
          funext q; rw [hk_eq, heven]
        rw [heq]
        have hpow_pos : 0 < 2 ^ i := pow_pos (by norm_num) i
        have hlt1 : 2 ^ i * (2 * b + 1) < k := by rw [hk_eq, pow_succ]; nlinarith
        have hlt2 : 2 ^ (i + 1) * b < k := by rw [hk_eq]; nlinarith [pow_pos (by norm_num : 0 < 2) (i + 1)]
        have hlt3 : 2 ^ i * (4 * b + 1) < k := by rw [hk_eq, pow_succ]; nlinarith
        exact ((continuous_const.mul (ih _ hlt1)).add (continuous_id.mul (ih _ hlt2))).add (ih _ hlt3)

private theorem proof_main : type_of% @OMA.S_mo_403711.main := by
  intro a h0 hodd heven n q
  dsimp only
  set m : ℕ := (4 ^ n - 1) / 3
  have h_two_eq_row : ∀ (n' : ℕ) (q' : ℝ),
      a ((4 ^ n' - 1) / 3) 2 q' = (row n' 0).eval (q' - 1) := by
    intro n' q'
    cases n' with
    | zero =>
      simp [h0, row]
    | succ n' =>
      obtain ⟨hgstep, hgtarg⟩ := g_step_eq a h0 hodd heven 2 q'
      rw [hgtarg n']
      rw [g_zero_eq_vJ (p := 2) (q := q') (by norm_num) (gSeq a 2 q') (fun _ => rfl) hgstep n']
      let w : ℕ → ℝ := fun j => ((j : ℝ) + 1) * ((j : ℝ) * q' + 2) / 2
      have hB : BTrid 2 q' = fun k => w (2 * k) + w (2 * k + 1) := by
        funext k; simp only [BTrid, w]; push_cast; ring
      have hP : (fun k => ATrid 2 q' k * CTrid 2 q' (k + 1)) =
          fun k => w (2 * k + 1) * w (2 * k + 2) := by
        funext k; simp only [ATrid, CTrid, w]; push_cast; ring
      rw [hB, hP, ← stieltjesU_even_odd_vJ w n' 0, stieltjesU_eq_rowVal w (2 * n' + 1) 1]
      have hc1 : 1 ≤ 2 * n' + 1 ∧ (2 * n' + 1 - 1) % 2 = 0 := ⟨by omega, by omega⟩
      have hdiv : (2 * n' + 1 - 1) / 2 = n' := by omega
      simp only [hc1, and_self, ↓reduceIte, hdiv]
      rw [row_eval_eq_rowVal q' (n' + 1) 0]
      simp only [rowVal, zero_add, Finset.range_one, Finset.sum_singleton]
      change rowVal w n' 1 = w 0 * rowVal w n' 1
      have hw0 : w 0 = 1 := by simp [w]
      rw [hw0, one_mul]
  have h_symm_ne : ∀ q' : ℝ, q' ≠ 0 → a m 2 q' = a m q' 2 := by
    intro q' hq'
    cases n with
    | zero =>
      simp [m, h0]
    | succ n' =>
      obtain ⟨hgstep1, hgtarg1⟩ := g_step_eq a h0 hodd heven 2 q'
      obtain ⟨hgstep2, hgtarg2⟩ := g_step_eq a h0 hodd heven q' 2
      have hm_eq : m = (4 ^ (n' + 1) - 1) / 3 := rfl
      rw [hm_eq, hgtarg1 n', hgtarg2 n']
      rw [g_zero_eq_vJ (p := 2) (q := q') (by norm_num) (gSeq a 2 q') (fun _ => rfl) hgstep1 n',
          g_zero_eq_vJ (p := q') (q := 2) hq' (gSeq a q' 2) (fun _ => rfl) hgstep2 n']
      have hB : BTrid 2 q' = BTrid q' 2 := by
        funext k; simp only [BTrid]; ring
      have hP : (fun k => ATrid 2 q' k * CTrid 2 q' (k + 1)) =
          fun k => ATrid q' 2 k * CTrid q' 2 (k + 1) := by
        funext k; simp only [ATrid, CTrid]
        push_cast
        field_simp [hq']
        ring
      rw [hB, hP]
  have h_symm : a m 2 q = a m q 2 := by
    by_cases hq0 : q = 0
    · subst hq0
      have hc1 : Continuous (fun x => a m 2 x) := continuous_a_right a h0 hodd heven 2 m
      have hc2 : Continuous (fun x => a m x 2) := continuous_a_left a h0 hodd heven 2 m
      have ht1 : Filter.Tendsto (fun k : ℕ => a m 2 (1 / ((k : ℝ) + 1))) Filter.atTop (nhds (a m 2 0)) :=
        (hc1.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
      have ht2 : Filter.Tendsto (fun k : ℕ => a m (1 / ((k : ℝ) + 1)) 2) Filter.atTop (nhds (a m 0 2)) :=
        (hc2.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
      have heq_seq : (fun k : ℕ => a m 2 (1 / ((k : ℝ) + 1))) =
          (fun k : ℕ => a m (1 / ((k : ℝ) + 1)) 2) := by
        funext k
        exact h_symm_ne _ (by positivity)
      rw [heq_seq] at ht1
      exact tendsto_nhds_unique ht1 ht2
    · exact h_symm_ne q hq0
  refine ⟨h_symm, ?_⟩
  rw [← h_symm, h_two_eq_row n q, row_eval_eq_sum_T n q]

end OMA.Proof_mo_403711

theorem OMA.solution : type_of% @OMA.S_mo_403711.main :=
  OMA.Proof_mo_403711.proof_main
