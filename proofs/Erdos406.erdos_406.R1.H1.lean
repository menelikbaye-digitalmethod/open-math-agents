import OMAReductions.R_Erdos406_erdos_406_R1

/-!
# Proof of `Erdos406.erdos_406.R1.H1`

We prove that if `m : ℕ` has either at most six nonzero base-3 digits or satisfies `2 * m + 1 = 3 ^ j`,
and `Nat.digits 3 (4 ^ m) ⊆ [0, 1]`, then `m = 0 ∨ m = 1 ∨ m = 4`.

1. Repunit case (`2 * m + 1 = 3 ^ j`): `j = 0, 1, 2` give `m = 0, 1, 4`; `j = 3` gives `m = 13`
   (digit 2 at `3 ^ 10`); and for all `j ≥ 4`, cubing induction proves
   `2 ^ (3 ^ j) ≡ -1 + 3 ^ (j + 1) * 397 [ZMOD 3 ^ (j + 6)]`, whence
   `4 ^ m ≡ (3 ^ (j + 1) - 1) / 2 + 3 ^ (j + 1) * 198 [MOD 3 ^ (j + 6)]`, giving digit `2` at
   position `j + 5` (since `198 / 3 ^ 4 % 3 = 2`).
2. Sparse ternary case (`wt m ≤ 6`): every `m ∉ {0, 1, 4}` has either `m % 3 = 2` (digit 2 at `3 ^ 1`),
   `m % 9 = 7` (digit 2 at `3 ^ 2`), or `m = c + 3 ^ k * r` with `3 ∤ r` and
   `(c, k, wt r)` in `(0, ≥ 1, ≤ 6)`, `(1, ≥ 2, ≤ 5)`, or `(4, ≥ 2, ≤ 4)`.
   - For `k ≥ L - 1` (`L = 48, 29, 19` respectively), an elementary induction proves
     `4 ^ (3 ^ k * r) ≡ 1 + 3 ^ (k + 1) * (A_L * r) [MOD 3 ^ (k + 1 + L)]`, reducing all large `k`
     simultaneously to a single finite base-3 tree search with only additions mod `3 ^ L`.
   - For the finitely many remaining `k`, an exact precomputed-base tree search eliminates every branch.
-/

namespace OMA.E406H1

/-- Number of nonzero base-3 digits of `n`. -/
def wt (n : ℕ) : ℕ := ((Nat.digits 3 n).filter (fun d => d != 0)).length

private lemma wt_succ_div_mod (n : ℕ) :
    wt n = (if n % 3 = 0 then 0 else 1) + wt (n / 3) := by
  by_cases hn : n = 0
  · subst hn; simp [wt]
  · unfold wt
    rw [Nat.digits_def' (by decide : 1 < 3) (Nat.pos_of_ne_zero hn)]
    simp only [List.filter_cons]
    by_cases h0 : n % 3 = 0
    · simp [h0]
    · have hne : (n % 3 != 0) = true := by simp [h0]
      simp [h0, hne, Nat.add_comm]

private lemma wt_mul_three (n : ℕ) : wt (3 * n) = wt n := by
  rw [wt_succ_div_mod (3 * n)]
  simp

private lemma wt_mul_pow_three (k r : ℕ) : wt (3 ^ k * r) = wt r := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, wt_mul_three, ih]

private lemma wt_one_add_pow_three {k r : ℕ} (hk : 1 ≤ k) :
    wt (1 + 3 ^ k * r) = 1 + wt r := by
  have h1 : 1 + 3 ^ k * r = 1 + 3 * (3 ^ (k - 1) * r) := by
    have : 3 ^ k = 3 * 3 ^ (k - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']
    rw [this, mul_assoc]
  rw [h1, wt_succ_div_mod]
  have hmod : (1 + 3 * (3 ^ (k - 1) * r)) % 3 = 1 := by omega
  have hdiv : (1 + 3 * (3 ^ (k - 1) * r)) / 3 = 3 ^ (k - 1) * r := by omega
  rw [hmod, hdiv]
  simp [wt_mul_pow_three]

private lemma wt_four_add_pow_three {k r : ℕ} (hk : 2 ≤ k) :
    wt (4 + 3 ^ k * r) = 2 + wt r := by
  have h1 : 4 + 3 ^ k * r = 1 + 3 * (1 + 3 ^ (k - 1) * r) := by
    have : 3 ^ k = 3 * 3 ^ (k - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k), pow_succ']
    rw [this]; ring
  rw [h1, wt_succ_div_mod]
  have hmod : (1 + 3 * (1 + 3 ^ (k - 1) * r)) % 3 = 1 := by omega
  have hdiv : (1 + 3 * (1 + 3 ^ (k - 1) * r)) / 3 = 1 + 3 ^ (k - 1) * r := by omega
  rw [hmod, hdiv]
  simp only [one_ne_zero, ↓reduceIte]
  rw [wt_one_add_pow_three (by omega)]
  omega

/-- Every base-3 digit of `n` is in `[0, 1]` implies `(n / 3 ^ pos) % 3 ≠ 2`. -/
private lemma digits_div_subset (n : ℕ) : ∀ pos : ℕ, Nat.digits 3 (n / 3 ^ pos) ⊆ Nat.digits 3 n := by
  intro pos
  induction pos with
  | zero => simp
  | succ pos ih =>
    have hdiv : n / 3 ^ (pos + 1) = (n / 3 ^ pos) / 3 := by
      rw [pow_succ, Nat.div_div_eq_div_mul]
    rw [hdiv]
    by_cases hz : n / 3 ^ pos = 0
    · rw [hz, Nat.zero_div, Nat.digits_zero]; exact List.nil_subset _
    · have hsub : Nat.digits 3 ((n / 3 ^ pos) / 3) ⊆ Nat.digits 3 (n / 3 ^ pos) := by
        rw [Nat.digits_def' (by decide : 1 < 3) (Nat.pos_of_ne_zero hz)]
        exact List.subset_cons_self _ _
      exact List.Subset.trans hsub ih

private lemma digit_ne_two {n : ℕ} (h : Nat.digits 3 n ⊆ [0, 1]) (pos : ℕ) :
    (n / 3 ^ pos) % 3 ≠ 2 := by
  by_cases hz : n / 3 ^ pos = 0
  · rw [hz]; decide
  · have hmem : (n / 3 ^ pos) % 3 ∈ Nat.digits 3 (n / 3 ^ pos) := by
      rw [Nat.digits_def' (by decide : 1 < 3) (Nat.pos_of_ne_zero hz)]
      exact List.mem_cons_self
    have hmem' := h (digits_div_subset n pos hmem)
    simp at hmem'
    omega

/-- Basic lifting-the-exponent congruence: `4 ^ (3 ^ k) ≡ 1 [MOD 3 ^ (k + 1)]`. -/
private lemma four_pow_three_pow_modEq_one (k : ℕ) :
    4 ^ (3 ^ k) ≡ 1 [MOD 3 ^ (k + 1)] := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hpos : 1 ≤ 4 ^ (3 ^ k) := Nat.one_le_pow _ _ (by decide)
    have hdvd : 3 ^ (k + 1) ∣ 4 ^ (3 ^ k) - 1 :=
      (Nat.modEq_iff_dvd' hpos).mp ih.symm
    obtain ⟨t, ht⟩ := hdvd
    have heq : 4 ^ (3 ^ k) = 1 + 3 ^ (k + 1) * t := by omega
    have hcube : 4 ^ (3 ^ (k + 1)) = (4 ^ (3 ^ k)) ^ 3 := by
      rw [pow_succ, pow_mul]
    rw [hcube, heq]
    have hexp : (1 + 3 ^ (k + 1) * t) ^ 3 =
        1 + 3 ^ (k + 2) * (t + 3 ^ (k + 1) * t ^ 2 + 3 ^ (2 * k + 1) * t ^ 3) := by
      have h1 : 3 ^ (k + 2) = 3 * 3 ^ (k + 1) := by rw [pow_succ']
      have h2 : 3 ^ (k + 2) * 3 ^ (k + 1) = 3 * (3 ^ (k + 1)) ^ 2 := by
        rw [h1]; ring
      have h3 : 3 ^ (k + 2) * 3 ^ (2 * k + 1) = (3 ^ (k + 1)) ^ 3 := by
        rw [← pow_add, ← pow_mul]; congr 1; omega
      calc (1 + 3 ^ (k + 1) * t) ^ 3
          = 1 + 3 * 3 ^ (k + 1) * t + 3 * (3 ^ (k + 1)) ^ 2 * t ^ 2 + (3 ^ (k + 1)) ^ 3 * t ^ 3 := by ring
        _ = 1 + 3 ^ (k + 2) * t + (3 ^ (k + 2) * 3 ^ (k + 1)) * t ^ 2 + (3 ^ (k + 2) * 3 ^ (2 * k + 1)) * t ^ 3 := by
            rw [← h1, ← h2, ← h3]
        _ = _ := by ring
    rw [hexp, Nat.ModEq, Nat.add_mul_mod_self_left]

/-- If `a ≡ b [MOD M]` and `3 * p ∣ M`, then `(a / p) % 3 = (b / p) % 3`. -/
private lemma digit_eq_of_modEq {a b p M : ℕ} (h : a ≡ b [MOD M]) (hdvd : 3 * p ∣ M) :
    (a / p) % 3 = (b / p) % 3 := by
  have h' : a % (3 * p) = b % (3 * p) := h.of_dvd hdvd
  have ha : (a / p) % 3 = (a % (3 * p)) / p := by
    rw [mul_comm, Nat.mod_mul_right_div_self]
  have hb : (b / p) % 3 = (b % (3 * p)) / p := by
    rw [mul_comm, Nat.mod_mul_right_div_self]
  rw [ha, hb, h']

/- ### Part 1: Repunit case `2 * m + 1 = 3 ^ j` -/

/-- Cubing preserves `-1 + 3 ^ n * B (mod 3 ^ (n + 5))` for `n ≥ 5`. -/
private lemma cube_neg_linear {x : ℤ} {n B : ℕ} (hn : 5 ≤ n)
    (hx : x ≡ -1 + (3 : ℤ) ^ n * B [ZMOD (3 : ℤ) ^ (n + 5)]) :
    x ^ 3 ≡ -1 + (3 : ℤ) ^ (n + 1) * B [ZMOD (3 : ℤ) ^ (n + 1 + 5)] := by
  obtain ⟨C, hC⟩ := Int.modEq_iff_dvd.mp hx.symm
  have hx_eq : x = -1 + (3 : ℤ) ^ n * B + (3 : ℤ) ^ (n + 5) * C := by linarith
  rw [hx_eq]
  apply Int.modEq_iff_dvd.mpr
  have h1 : (3 : ℤ) ^ (n + 1 + 5) ∣ (3 : ℤ) ^ (2 * n + 1) := pow_dvd_pow (3 : ℤ) (by omega)
  have h2 : (3 : ℤ) ^ (n + 1 + 5) ∣ (3 : ℤ) ^ (3 * n) := pow_dvd_pow (3 : ℤ) (by omega)
  have h3 : (3 : ℤ) ^ (n + 1 + 5) ∣ 3 * (3 : ℤ) ^ (n + 5) := by
    rw [show n + 1 + 5 = (n + 5) + 1 by omega, pow_succ']
  have h4 : (3 : ℤ) ^ (n + 1 + 5) ∣ (3 : ℤ) ^ (n + 5) * (3 : ℤ) ^ (n + 5) := by
    rw [← pow_add]; exact pow_dvd_pow (3 : ℤ) (by omega)
  have h5 : (3 : ℤ) ^ (n + 1 + 5) ∣ ((3 : ℤ) ^ (n + 5)) ^ 3 := by
    rw [← pow_mul]; exact pow_dvd_pow (3 : ℤ) (by omega)
  have hexp :
      (-1 + (3 : ℤ) ^ n * B + (3 : ℤ) ^ (n + 5) * C) ^ 3 - (-1 + (3 : ℤ) ^ (n + 1) * B) =
      (3 : ℤ) ^ (2 * n + 1) * (-(B : ℤ) ^ 2) +
      (3 : ℤ) ^ (3 * n) * (B : ℤ) ^ 3 +
      (3 * (3 : ℤ) ^ (n + 5)) * ((-1 + (3 : ℤ) ^ n * B) ^ 2 * C) +
      ((3 : ℤ) ^ (n + 5) * (3 : ℤ) ^ (n + 5)) * (3 * (-1 + (3 : ℤ) ^ n * B) * C ^ 2) +
      ((3 : ℤ) ^ (n + 5)) ^ 3 * C ^ 3 := by
    have hp1 : (3 : ℤ) ^ (n + 1) = 3 * (3 : ℤ) ^ n := by rw [pow_succ']
    have hp2 : (3 : ℤ) ^ (2 * n + 1) = 3 * ((3 : ℤ) ^ n) ^ 2 := by
      rw [← pow_mul, show 2 * n + 1 = n * 2 + 1 by omega, pow_succ']
    have hp3 : (3 : ℤ) ^ (3 * n) = ((3 : ℤ) ^ n) ^ 3 := by
      rw [← pow_mul]; congr 1; omega
    rw [hp1, hp2, hp3]; ring
  rw [← neg_sub, dvd_neg, hexp]
  exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_left h1 _)
    (dvd_mul_of_dvd_left h2 _)) (dvd_mul_of_dvd_left h3 _))
    (dvd_mul_of_dvd_left h4 _)) (dvd_mul_of_dvd_left h5 _)

private lemma two_pow_three_pow_mod (j : ℕ) (hj : 4 ≤ j) :
    ((2 ^ (3 ^ j) : ℕ) : ℤ) ≡ -1 + (3 : ℤ) ^ (j + 1) * 397 [ZMOD (3 : ℤ) ^ (j + 1 + 5)] := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
  clear hj
  induction d with
  | zero =>
    change ((2 ^ (3 ^ 4) : ℕ) : ℤ) ≡ -1 + (3 : ℤ) ^ 5 * 397 [ZMOD (3 : ℤ) ^ 10]
    decide
  | succ d ih =>
    have hcube : ((2 ^ (3 ^ (4 + (d + 1))) : ℕ) : ℤ) = (((2 ^ (3 ^ (4 + d)) : ℕ) : ℤ)) ^ 3 := by
      push_cast
      rw [show 4 + (d + 1) = (4 + d) + 1 by omega, pow_succ, pow_mul]
    rw [hcube]
    have := cube_neg_linear (by omega : 5 ≤ 4 + d + 1) ih
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this

private lemma repunit_case {m j : ℕ} (hj : 2 * m + 1 = 3 ^ j)
    (hg : Nat.digits 3 (4 ^ m) ⊆ [0, 1]) : m = 0 ∨ m = 1 ∨ m = 4 := by
  rcases j with _ | _ | _ | _ | j
  · left; omega
  · right; left; omega
  · right; right; omega
  · exfalso
    have hm13 : m = 13 := by omega
    subst hm13
    have h2 : (4 ^ 13 / 3 ^ 10) % 3 = 2 := by decide
    exact digit_ne_two hg 10 h2
  · exfalso
    have hj4 : 4 ≤ j + 4 := by omega
    have h2pow : 2 * 4 ^ m = 2 ^ (3 ^ (j + 4)) := by
      rw [← hj, pow_succ', show 4 ^ m = 2 ^ (2 * m) by rw [pow_mul]; rfl]
    have hcongr := two_pow_three_pow_mod (j + 4) hj4
    set q := (3 ^ (j + 5) - 1) / 2
    have hq2 : 2 * q + 1 = 3 ^ (j + 5) := by
      have hodd : 3 ^ (j + 5) % 2 = 1 := by
        have h : 3 ^ (j + 5) ≡ 1 ^ (j + 5) [MOD 2] := (by decide : 3 ≡ 1 [MOD 2]).pow _
        simpa [Nat.ModEq] using h
      have hpos : 1 ≤ 3 ^ (j + 5) := Nat.one_le_pow _ _ (by decide)
      omega
    have hqlt : q < 3 ^ (j + 5) := by omega
    have hmul2 : ((2 * (q + 3 ^ (j + 5) * 198) : ℕ) : ℤ) = -1 + (3 : ℤ) ^ (j + 5) * 397 := by
      have h1 : (2 * q : ℤ) + 1 = (3 : ℤ) ^ (j + 5) := by exact_mod_cast hq2
      push_cast; linarith
    have h2mod : (2 * 4 ^ m : ℕ) ≡ 2 * (q + 3 ^ (j + 5) * 198) [MOD 3 ^ (j + 5 + 5)] := by
      rw [← Int.natCast_modEq_iff, h2pow, hmul2]
      simpa [Nat.add_assoc] using hcongr
    have hcop : Nat.Coprime 2 (3 ^ (j + 5 + 5)) :=
      Nat.Coprime.pow_right _ (by decide : Nat.Coprime 2 3)
    have hmod : 4 ^ m ≡ q + 3 ^ (j + 5) * 198 [MOD 3 ^ (j + 5 + 5)] :=
      h2mod.cancel_left_of_coprime hcop.symm
    have hdvd : 3 * 3 ^ (j + 9) ∣ 3 ^ (j + 5 + 5) := by
      rw [← pow_succ' 3 (j + 9)]
    have hdig := digit_eq_of_modEq hmod hdvd
    have hrhs : ((q + 3 ^ (j + 5) * 198) / 3 ^ (j + 9)) % 3 = 2 := by
      have hdiv : (q + 3 ^ (j + 5) * 198) / 3 ^ (j + 9) = 198 / 3 ^ 4 := by
        rw [show j + 9 = (j + 5) + 4 by omega, pow_add 3 (j + 5) 4, ← Nat.div_div_eq_div_mul]
        rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hqlt, zero_add]
      rw [hdiv]; decide
    exact digit_ne_two hg (j + 9) (hdig.trans hrhs)

/- ### Part 2: Linear 3-adic regime for large `k` -/

/-- Cubing preserves the linear approximation `1 + 3 ^ n * A (mod 3 ^ (n + L))` whenever `n ≥ L ≥ 1`. -/
private lemma cube_linear {x n L A : ℕ} (hL : 1 ≤ L) (hn : L ≤ n)
    (hx : x ≡ 1 + 3 ^ n * A [MOD 3 ^ (n + L)]) :
    x ^ 3 ≡ 1 + 3 ^ (n + 1) * A [MOD 3 ^ (n + 1 + L)] := by
  rw [← Int.natCast_modEq_iff] at hx ⊢
  push_cast at hx ⊢
  obtain ⟨B, hB⟩ := Int.modEq_iff_dvd.mp hx.symm
  have hx_eq : (x : ℤ) = 1 + (3 : ℤ) ^ n * A + (3 : ℤ) ^ (n + L) * B := by linarith
  rw [hx_eq]
  apply Int.modEq_iff_dvd.mpr
  have h1 : (3 : ℤ) ^ (n + 1 + L) ∣ (3 : ℤ) ^ (2 * n + 1) :=
    pow_dvd_pow (3 : ℤ) (by omega)
  have h2 : (3 : ℤ) ^ (n + 1 + L) ∣ (3 : ℤ) ^ (3 * n) :=
    pow_dvd_pow (3 : ℤ) (by omega)
  have h3 : (3 : ℤ) ^ (n + 1 + L) ∣ 3 * (3 : ℤ) ^ (n + L) := by
    rw [show n + 1 + L = (n + L) + 1 by omega, pow_succ']
  have h4 : (3 : ℤ) ^ (n + 1 + L) ∣ (3 : ℤ) ^ (n + L) * (3 : ℤ) ^ (n + L) := by
    rw [← pow_add]; exact pow_dvd_pow (3 : ℤ) (by omega)
  have h5 : (3 : ℤ) ^ (n + 1 + L) ∣ ((3 : ℤ) ^ (n + L)) ^ 3 := by
    rw [← pow_mul]; exact pow_dvd_pow (3 : ℤ) (by omega)
  have hexp :
      (1 + (3 : ℤ) ^ n * A + (3 : ℤ) ^ (n + L) * B) ^ 3 - (1 + (3 : ℤ) ^ (n + 1) * A) =
      (3 : ℤ) ^ (2 * n + 1) * (A : ℤ) ^ 2 +
      (3 : ℤ) ^ (3 * n) * (A : ℤ) ^ 3 +
      (3 * (3 : ℤ) ^ (n + L)) * ((1 + (3 : ℤ) ^ n * A) ^ 2 * B) +
      ((3 : ℤ) ^ (n + L) * (3 : ℤ) ^ (n + L)) * (3 * (1 + (3 : ℤ) ^ n * A) * B ^ 2) +
      ((3 : ℤ) ^ (n + L)) ^ 3 * B ^ 3 := by
    have hp1 : (3 : ℤ) ^ (n + 1) = 3 * (3 : ℤ) ^ n := by rw [pow_succ']
    have hp2 : (3 : ℤ) ^ (2 * n + 1) = 3 * ((3 : ℤ) ^ n) ^ 2 := by
      rw [← pow_mul, show 2 * n + 1 = n * 2 + 1 by omega, pow_succ']
    have hp3 : (3 : ℤ) ^ (3 * n) = ((3 : ℤ) ^ n) ^ 3 := by
      rw [← pow_mul]; congr 1; omega
    rw [hp1, hp2, hp3]; ring
  rw [← neg_sub, dvd_neg, hexp]
  exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_left h1 _)
    (dvd_mul_of_dvd_left h2 _)) (dvd_mul_of_dvd_left h3 _))
    (dvd_mul_of_dvd_left h4 _)) (dvd_mul_of_dvd_left h5 _)

/-- Induction on `k ≥ k₀`: `4 ^ (3 ^ k) ≡ 1 + 3 ^ (k + 1) * A [MOD 3 ^ (k + 1 + L)]`. -/
private lemma four_pow_three_pow_linear {k₀ L A : ℕ} (hL : 1 ≤ L) (hk₀ : L ≤ k₀ + 1)
    (hbase : 4 ^ (3 ^ k₀) ≡ 1 + 3 ^ (k₀ + 1) * A [MOD 3 ^ (k₀ + 1 + L)]) :
    ∀ k : ℕ, k₀ ≤ k → 4 ^ (3 ^ k) ≡ 1 + 3 ^ (k + 1) * A [MOD 3 ^ (k + 1 + L)] := by
  intro k hk
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with
  | zero => simpa using hbase
  | succ d ih =>
    have hcube : 4 ^ (3 ^ (k₀ + (d + 1))) = (4 ^ (3 ^ (k₀ + d))) ^ 3 := by
      rw [show k₀ + (d + 1) = (k₀ + d) + 1 by omega, pow_succ, pow_mul]
    rw [hcube]
    have := cube_linear hL (by omega : L ≤ k₀ + d + 1) (ih (by omega))
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this

/-- Power `r` of a linear congruence: `(1 + 3 ^ n * A) ^ r ≡ 1 + 3 ^ n * (A * r) [MOD 3 ^ (n + L)]`. -/
private lemma pow_linear {n L A : ℕ} (hn : L ≤ n) (r : ℕ) :
    (1 + 3 ^ n * A) ^ r ≡ 1 + 3 ^ n * (A * r) [MOD 3 ^ (n + L)] := by
  induction r with
  | zero => simp [Nat.ModEq]
  | succ r ih =>
    rw [pow_succ]
    have hmul := ih.mul_right (1 + 3 ^ n * A)
    refine hmul.trans ?_
    have hexp : (1 + 3 ^ n * (A * r)) * (1 + 3 ^ n * A) =
        1 + 3 ^ n * (A * (r + 1)) + 3 ^ (2 * n) * (A ^ 2 * r) := by
      have : 3 ^ (2 * n) = 3 ^ n * 3 ^ n := by rw [← pow_add]; congr 1; omega
      rw [this]; ring
    rw [hexp]
    have hdvd : 3 ^ (n + L) ∣ 3 ^ (2 * n) * (A ^ 2 * r) :=
      dvd_mul_of_dvd_left (pow_dvd_pow 3 (by omega)) _
    obtain ⟨t, ht⟩ := hdvd
    rw [ht, Nat.ModEq, Nat.add_mul_mod_self_left]

/-- Combined linear congruence for `4 ^ (c + 3 ^ k * r)`. -/
private lemma four_pow_linear_digit {c k₀ k L A r j : ℕ}
    (hL : 1 ≤ L) (hk₀ : L ≤ k₀ + 1) (hk : k₀ ≤ k) (hc : 4 ^ c < 3 ^ (k + 1)) (hj : j < L)
    (hbase : 4 ^ (3 ^ k₀) ≡ 1 + 3 ^ (k₀ + 1) * A [MOD 3 ^ (k₀ + 1 + L)]) :
    (4 ^ (c + 3 ^ k * r) / 3 ^ (k + 1 + j)) % 3 = ((4 ^ c * A * r) / 3 ^ j) % 3 := by
  have h1 := four_pow_three_pow_linear hL hk₀ hbase k hk
  have h2 := (h1.pow r).trans (pow_linear (by omega : L ≤ k + 1) r)
  have h3 : 4 ^ (c + 3 ^ k * r) ≡ 4 ^ c + 3 ^ (k + 1) * (4 ^ c * A * r) [MOD 3 ^ (k + 1 + L)] := by
    rw [pow_add 4 c (3 ^ k * r), pow_mul 4 (3 ^ k) r]
    have hmul := h2.mul_left (4 ^ c)
    have heq : 4 ^ c * (1 + 3 ^ (k + 1) * (A * r)) = 4 ^ c + 3 ^ (k + 1) * (4 ^ c * A * r) := by ring
    rwa [heq] at hmul
  have h4 : 4 ^ (c + 3 ^ k * r) % 3 ^ (k + 1 + L) =
      4 ^ c + 3 ^ (k + 1) * ((4 ^ c * A * r) % 3 ^ L) := by
    rw [Nat.ModEq] at h3
    rw [h3]
    set q := (4 ^ c * A * r) / 3 ^ L
    set rem := (4 ^ c * A * r) % 3 ^ L
    have hdecomp : 4 ^ c * A * r = rem + 3 ^ L * q := by
      have := Nat.div_add_mod (4 ^ c * A * r) (3 ^ L)
      dsimp only [q, rem]
      linarith
    rw [hdecomp]
    have hre : 4 ^ c + 3 ^ (k + 1) * (rem + 3 ^ L * q) =
        (4 ^ c + 3 ^ (k + 1) * rem) + 3 ^ (k + 1 + L) * q := by
      rw [pow_add 3 (k + 1) L]; ring
    rw [hre, Nat.add_mul_mod_self_left]
    apply Nat.mod_eq_of_lt
    have hrem : rem < 3 ^ L := Nat.mod_lt _ (by positivity)
    have hmul : 3 ^ (k + 1) * (rem + 1) ≤ 3 ^ (k + 1) * 3 ^ L := Nat.mul_le_mul_left _ hrem
    rw [pow_add 3 (k + 1) L]
    linarith
  have hdvd : 3 * 3 ^ (k + 1 + j) ∣ 3 ^ (k + 1 + L) := by
    rw [← pow_succ']
    exact pow_dvd_pow 3 (by omega)
  have hdig1 : (4 ^ (c + 3 ^ k * r) / 3 ^ (k + 1 + j)) % 3 =
      ((4 ^ (c + 3 ^ k * r) % 3 ^ (k + 1 + L)) / 3 ^ (k + 1 + j)) % 3 :=
    digit_eq_of_modEq (Nat.mod_modEq _ _).symm hdvd
  rw [hdig1, h4]
  have hdiv : (4 ^ c + 3 ^ (k + 1) * ((4 ^ c * A * r) % 3 ^ L)) / 3 ^ (k + 1 + j) =
      ((4 ^ c * A * r) % 3 ^ L) / 3 ^ j := by
    rw [pow_add 3 (k + 1) j, ← Nat.div_div_eq_div_mul]
    rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hc, zero_add]
  rw [hdiv]
  exact digit_eq_of_modEq (Nat.mod_modEq (4 ^ c * A * r) (3 ^ L)) (by
    rw [← pow_succ']; exact pow_dvd_pow 3 (by omega))

/-- Fast modular exponentiation `4 ^ (3 ^ k) % m`. -/
def pow4ThreePowMod (k m : ℕ) : ℕ :=
  match k with
  | 0 => 4 % m
  | k + 1 =>
    let x := pow4ThreePowMod k m
    ((x * x) % m * x) % m

private lemma pow4ThreePowMod_eq (k m : ℕ) : pow4ThreePowMod k m = 4 ^ (3 ^ k) % m := by
  induction k with
  | zero => simp [pow4ThreePowMod]
  | succ k ih =>
    simp only [pow4ThreePowMod, ih]
    rw [pow_succ, pow_mul]
    have h1 : 4 ^ 3 ^ k % m * (4 ^ 3 ^ k % m) % m ≡ 4 ^ 3 ^ k * 4 ^ 3 ^ k [MOD m] :=
      (Nat.mod_modEq _ _).trans ((Nat.mod_modEq _ _).mul (Nat.mod_modEq _ _))
    have h2 : (4 ^ 3 ^ k % m * (4 ^ 3 ^ k % m) % m) * (4 ^ 3 ^ k % m) % m ≡
        (4 ^ 3 ^ k * 4 ^ 3 ^ k) * 4 ^ 3 ^ k [MOD m] :=
      (Nat.mod_modEq _ _).trans (h1.mul (Nat.mod_modEq _ _))
    have h3 : (4 ^ 3 ^ k * 4 ^ 3 ^ k) * 4 ^ 3 ^ k = (4 ^ 3 ^ k) ^ 3 := by ring
    rw [h3] at h2
    exact (Nat.mod_mod _ _).symm.trans h2

/-- Helper to check the base linear congruence `4 ^ (3 ^ k₀) ≡ 1 + 3 ^ (k₀ + 1) * A [MOD 3 ^ (k₀ + 1 + L)]`. -/
def checkBaseLin (k₀ L A : ℕ) : Bool :=
  let m := 3 ^ (k₀ + 1 + L)
  pow4ThreePowMod k₀ m == (1 + 3 ^ (k₀ + 1) * A) % m

private lemma baseLin_of_check {k₀ L A : ℕ} (h : checkBaseLin k₀ L A = true) :
    4 ^ (3 ^ k₀) ≡ 1 + 3 ^ (k₀ + 1) * A [MOD 3 ^ (k₀ + 1 + L)] := by
  simp only [checkBaseLin, beq_iff_eq] at h
  rw [Nat.ModEq, ← pow4ThreePowMod_eq]
  exact h

/-- Linear base-3 DFS checker: checks that for all `r` with `3 ∤ r` and `wt r ≤ maxW`,
some base-3 digit `j < L` of `mult * r` equals `2`. -/
def checkLinAux (modAll maxW : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, p3, step, v, w =>
    let p3' := 3 * p3
    let step' := (3 * step) % modAll
    let b0 := ((v / p3) % 3 == 2) || checkLinAux modAll maxW fuel p3' step' v w
    if !b0 then false
    else if w < maxW then
      let v1 := (v + step) % modAll
      let b1 := ((v1 / p3) % 3 == 2) || checkLinAux modAll maxW fuel p3' step' v1 (w + 1)
      if !b1 then false
      else
        let v2 := (v1 + step) % modAll
        ((v2 / p3) % 3 == 2) || checkLinAux modAll maxW fuel p3' step' v2 (w + 1)
    else true

def checkLin (mult maxW L : ℕ) : Bool :=
  let modAll := 3 ^ L
  let step0 := mult % modAll
  let v1 := step0
  let v2 := (step0 + step0) % modAll
  let step1 := (3 * step0) % modAll
  let b1 := (v1 % 3 == 2) || checkLinAux modAll maxW (L - 1) 3 step1 v1 1
  let b2 := (v2 % 3 == 2) || checkLinAux modAll maxW (L - 1) 3 step1 v2 1
  b1 && b2

private lemma bool_branch3 {b0 b1 b2 : Bool} {p : Prop} [Decidable p]
    (h : (if !b0 then false else if p then (if !b1 then false else b2) else true) = true) :
    b0 = true ∧ (p → b1 = true ∧ b2 = true) := by
  cases b0
  · simp at h
  · refine ⟨rfl, fun hp => ?_⟩
    simp [hp] at h
    cases b1
    · simp at h
    · exact ⟨rfl, by simpa using h⟩

private lemma checkLinAux_sound {modAll maxW mult : ℕ} :
    ∀ (fuel j rlo q v w : ℕ),
      checkLinAux modAll maxW fuel (3 ^ j) ((mult * 3 ^ j) % modAll) v w = true →
      3 ^ (j + fuel) ∣ modAll →
      v ≡ mult * rlo [MOD modAll] →
      w + wt q ≤ maxW →
      ∃ t < fuel, ((mult * (rlo + 3 ^ j * q)) / 3 ^ (j + t)) % 3 = 2 := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ h; simp [checkLinAux] at h
  | succ fuel ih =>
    intro j rlo q v w hchk hdvd hv hw
    have hsplit : q = q % 3 + 3 * (q / 3) := by omega
    have hwt : wt q = (if q % 3 = 0 then 0 else 1) + wt (q / 3) := wt_succ_div_mod q
    have hdvd_j : 3 * 3 ^ j ∣ modAll := by
      rw [← pow_succ']
      exact dvd_trans (pow_dvd_pow 3 (by omega)) hdvd
    have hdvd_next : 3 ^ ((j + 1) + fuel) ∣ modAll := by
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hdvd
    have hstep_eq : (3 * ((mult * 3 ^ j) % modAll)) % modAll = (mult * 3 ^ (j + 1)) % modAll := by
      rw [pow_succ, ← mul_assoc, mul_comm (mult * 3 ^ j) 3]
      exact Nat.mul_mod_mod 3 (mult * 3 ^ j) modAll
    have hp3_eq : 3 * 3 ^ j = 3 ^ (j + 1) := by rw [pow_succ']
    have hmod_digit : ∀ d : ℕ, mult * (rlo + 3 ^ j * (d + 3 * (q / 3))) ≡
        mult * (rlo + d * 3 ^ j) [MOD (3 * 3 ^ j)] := by
      intro d
      have hexp : mult * (rlo + 3 ^ j * (d + 3 * (q / 3))) =
          mult * (rlo + d * 3 ^ j) + (3 * 3 ^ j) * (mult * (q / 3)) := by ring
      rw [hexp, Nat.ModEq, Nat.add_mul_mod_self_left]
    dsimp only [checkLinAux] at hchk
    obtain ⟨hb0, hrest⟩ := bool_branch3 hchk
    simp only [Bool.or_eq_true, beq_iff_eq] at hb0
    have hq3 : q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2 := by omega
    rcases hq3 with hd0 | hd1 | hd2
    · rcases hb0 with hhit | hrec
      · refine ⟨0, Nat.zero_lt_succ _, ?_⟩
        rw [Nat.add_zero]
        have h1 : (v / 3 ^ j) % 3 = (mult * rlo / 3 ^ j) % 3 := digit_eq_of_modEq hv hdvd_j
        have h2 : (mult * (rlo + 3 ^ j * q) / 3 ^ j) % 3 = (mult * rlo / 3 ^ j) % 3 := by
          conv_lhs => rw [hsplit, hd0]
          simpa using digit_eq_of_modEq (hmod_digit 0) dvd_rfl
        omega
      · rw [hp3_eq, hstep_eq] at hrec
        have hw' : w + wt (q / 3) ≤ maxW := by rw [hwt, hd0] at hw; simpa using hw
        obtain ⟨t, ht, hdig⟩ := ih (j + 1) rlo (q / 3) v w hrec hdvd_next hv hw'
        refine ⟨t + 1, by omega, ?_⟩
        have hqeq : rlo + 3 ^ j * q = rlo + 3 ^ (j + 1) * (q / 3) := by
          rw [pow_succ']; calc rlo + 3 ^ j * q = rlo + 3 ^ j * (0 + 3 * (q / 3)) := by rw [← hd0, ← hsplit]
            _ = _ := by ring
        rw [hqeq, show j + (t + 1) = (j + 1) + t by omega]
        exact hdig
    · have hwlt : w < maxW := by rw [hwt, hd1] at hw; simp at hw; omega
      obtain ⟨hb1, _⟩ := hrest hwlt
      simp only [Bool.or_eq_true, beq_iff_eq] at hb1
      have hv1 : (v + (mult * 3 ^ j) % modAll) % modAll ≡ mult * (rlo + 1 * 3 ^ j) [MOD modAll] := by
        refine (Nat.mod_modEq _ _).trans ?_
        have hadd := hv.add (Nat.mod_modEq (mult * 3 ^ j) modAll)
        simpa [mul_add, one_mul] using hadd
      rcases hb1 with hhit | hrec
      · refine ⟨0, Nat.zero_lt_succ _, ?_⟩
        rw [Nat.add_zero]
        have h1 : ((v + (mult * 3 ^ j) % modAll) % modAll / 3 ^ j) % 3 =
            (mult * (rlo + 1 * 3 ^ j) / 3 ^ j) % 3 := digit_eq_of_modEq hv1 hdvd_j
        have h2 : (mult * (rlo + 3 ^ j * q) / 3 ^ j) % 3 =
            (mult * (rlo + 1 * 3 ^ j) / 3 ^ j) % 3 := by
          conv_lhs => rw [hsplit, hd1]
          exact digit_eq_of_modEq (hmod_digit 1) dvd_rfl
        omega
      · rw [hp3_eq, hstep_eq] at hrec
        have hw' : (w + 1) + wt (q / 3) ≤ maxW := by rw [hwt, hd1] at hw; simp at hw; omega
        obtain ⟨t, ht, hdig⟩ := ih (j + 1) (rlo + 1 * 3 ^ j) (q / 3) _ (w + 1) hrec hdvd_next hv1 hw'
        refine ⟨t + 1, by omega, ?_⟩
        have hqeq : rlo + 3 ^ j * q = (rlo + 1 * 3 ^ j) + 3 ^ (j + 1) * (q / 3) := by
          rw [pow_succ']; calc rlo + 3 ^ j * q = rlo + 3 ^ j * (1 + 3 * (q / 3)) := by rw [← hd1, ← hsplit]
            _ = _ := by ring
        rw [hqeq, show j + (t + 1) = (j + 1) + t by omega]
        exact hdig
    · have hwlt : w < maxW := by rw [hwt, hd2] at hw; simp at hw; omega
      obtain ⟨_, hb2⟩ := hrest hwlt
      simp only [Bool.or_eq_true, beq_iff_eq] at hb2
      set v1 := (v + (mult * 3 ^ j) % modAll) % modAll
      have hv1 : v1 ≡ mult * (rlo + 1 * 3 ^ j) [MOD modAll] := by
        refine (Nat.mod_modEq _ _).trans ?_
        simpa [mul_add, one_mul] using hv.add (Nat.mod_modEq (mult * 3 ^ j) modAll)
      have hv2 : (v1 + (mult * 3 ^ j) % modAll) % modAll ≡ mult * (rlo + 2 * 3 ^ j) [MOD modAll] := by
        refine (Nat.mod_modEq _ _).trans ?_
        have hadd := hv1.add (Nat.mod_modEq (mult * 3 ^ j) modAll)
        have heq : mult * (rlo + 1 * 3 ^ j) + mult * 3 ^ j = mult * (rlo + 2 * 3 ^ j) := by ring
        rwa [heq] at hadd
      rcases hb2 with hhit | hrec
      · refine ⟨0, Nat.zero_lt_succ _, ?_⟩
        rw [Nat.add_zero]
        have h1 : ((v1 + (mult * 3 ^ j) % modAll) % modAll / 3 ^ j) % 3 =
            (mult * (rlo + 2 * 3 ^ j) / 3 ^ j) % 3 := digit_eq_of_modEq hv2 hdvd_j
        have h2 : (mult * (rlo + 3 ^ j * q) / 3 ^ j) % 3 =
            (mult * (rlo + 2 * 3 ^ j) / 3 ^ j) % 3 := by
          conv_lhs => rw [hsplit, hd2]
          exact digit_eq_of_modEq (hmod_digit 2) dvd_rfl
        omega
      · rw [hp3_eq, hstep_eq] at hrec
        have hw' : (w + 1) + wt (q / 3) ≤ maxW := by rw [hwt, hd2] at hw; simp at hw; omega
        obtain ⟨t, ht, hdig⟩ := ih (j + 1) (rlo + 2 * 3 ^ j) (q / 3) _ (w + 1) hrec hdvd_next hv2 hw'
        refine ⟨t + 1, by omega, ?_⟩
        have hqeq : rlo + 3 ^ j * q = (rlo + 2 * 3 ^ j) + 3 ^ (j + 1) * (q / 3) := by
          rw [pow_succ']; calc rlo + 3 ^ j * q = rlo + 3 ^ j * (2 + 3 * (q / 3)) := by rw [← hd2, ← hsplit]
            _ = _ := by ring
        rw [hqeq, show j + (t + 1) = (j + 1) + t by omega]
        exact hdig

private lemma checkLin_sound {mult maxW L : ℕ} (hL : 1 ≤ L)
    (hchk : checkLin mult maxW L = true) {r : ℕ} (hr3 : r % 3 ≠ 0) (hwr : wt r ≤ maxW) :
    ∃ j < L, ((mult * r) / 3 ^ j) % 3 = 2 := by
  simp only [checkLin, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hchk
  obtain ⟨hb1, hb2⟩ := hchk
  have hsplit : r = r % 3 + 3 * (r / 3) := by omega
  have hwt : wt r = 1 + wt (r / 3) := by
    rw [wt_succ_div_mod r]; simp [hr3]
  have hw' : 1 + wt (r / 3) ≤ maxW := by omega
  have h3dvd : 3 ∣ 3 ^ L := dvd_pow_self 3 (by omega)
  have hdvd1 : 3 ^ (1 + (L - 1)) ∣ 3 ^ L := by
    rw [show 1 + (L - 1) = L by omega]
  have hstep1 : (3 * (mult % 3 ^ L)) % 3 ^ L = (mult * 3 ^ 1) % 3 ^ L := by
    rw [pow_one, mul_comm mult 3]; exact Nat.mul_mod_mod 3 mult (3 ^ L)
  have hr12 : r % 3 = 1 ∨ r % 3 = 2 := by omega
  rcases hr12 with hd1 | hd2
  · rcases hb1 with hhit | hrec
    · refine ⟨0, by omega, ?_⟩
      simp only [pow_zero, Nat.div_one]
      have hm1 : mult * r ≡ mult * 1 [MOD 3] := by
        conv_lhs => rw [hsplit, hd1]
        have : mult * (1 + 3 * (r / 3)) = mult * 1 + 3 * (mult * (r / 3)) := by ring
        rw [this, Nat.ModEq, Nat.add_mul_mod_self_left]
      have hm1' : mult * 1 ≡ mult % 3 ^ L [MOD 3] := by
        simpa [mul_one] using (Nat.mod_modEq mult (3 ^ L)).symm.of_dvd h3dvd
      exact Eq.trans (hm1.trans hm1') hhit
    · rw [hstep1] at hrec
      have hv1 : mult % 3 ^ L ≡ mult * 1 [MOD 3 ^ L] := by
        simpa using Nat.mod_modEq mult (3 ^ L)
      obtain ⟨t, ht, hdig⟩ := checkLinAux_sound (L - 1) 1 1 (r / 3) (mult % 3 ^ L) 1
        (by simpa [pow_one] using hrec) hdvd1 hv1 hw'
      refine ⟨1 + t, by omega, ?_⟩
      have hreq : 1 + 3 ^ 1 * (r / 3) = r := by rw [pow_one]; omega
      rw [hreq] at hdig
      exact hdig
  · rcases hb2 with hhit | hrec
    · refine ⟨0, by omega, ?_⟩
      simp only [pow_zero, Nat.div_one]
      have hm2 : mult * r ≡ mult * 2 [MOD 3] := by
        conv_lhs => rw [hsplit, hd2]
        have : mult * (2 + 3 * (r / 3)) = mult * 2 + 3 * (mult * (r / 3)) := by ring
        rw [this, Nat.ModEq, Nat.add_mul_mod_self_left]
      have hm2' : (mult % 3 ^ L + mult % 3 ^ L) % 3 ^ L ≡ mult * 2 [MOD 3 ^ L] := by
        refine (Nat.mod_modEq _ _).trans ?_
        have hadd := (Nat.mod_modEq mult (3 ^ L)).add (Nat.mod_modEq mult (3 ^ L))
        rwa [show mult + mult = mult * 2 by ring] at hadd
      exact Eq.trans (hm2.trans (hm2'.symm.of_dvd h3dvd)) hhit
    · rw [hstep1] at hrec
      have hv2 : (mult % 3 ^ L + mult % 3 ^ L) % 3 ^ L ≡ mult * 2 [MOD 3 ^ L] := by
        refine (Nat.mod_modEq _ _).trans ?_
        have hadd := (Nat.mod_modEq mult (3 ^ L)).add (Nat.mod_modEq mult (3 ^ L))
        rwa [show mult + mult = mult * 2 by ring] at hadd
      obtain ⟨t, ht, hdig⟩ := checkLinAux_sound (L - 1) 1 2 (r / 3) _ 1
        (by simpa [pow_one] using hrec) hdvd1 hv2 hw'
      refine ⟨1 + t, by omega, ?_⟩
      have hreq : 2 + 3 ^ 1 * (r / 3) = r := by rw [pow_one]; omega
      rw [hreq] at hdig
      exact hdig

/-- Combined large-`k` theorem. -/
private lemma large_k_impossible {c k₀ L A maxW k r : ℕ}
    (hL : 1 ≤ L) (hk₀ : L ≤ k₀ + 1) (hk : k₀ ≤ k) (hc : 4 ^ c < 3 ^ (k + 1))
    (hbase : checkBaseLin k₀ L A = true)
    (hlin : checkLin (4 ^ c * A) maxW L = true)
    (hr3 : r % 3 ≠ 0) (hwr : wt r ≤ maxW)
    (hg : Nat.digits 3 (4 ^ (c + 3 ^ k * r)) ⊆ [0, 1]) : False := by
  obtain ⟨j, hjL, hdig⟩ := checkLin_sound hL hlin hr3 hwr
  have h1 := four_pow_linear_digit (c := c) (k₀ := k₀) (k := k) (L := L) (A := A) (r := r) (j := j)
    hL hk₀ hk hc hjL (baseLin_of_check hbase)
  exact digit_ne_two hg (k + 1 + j) (h1.trans hdig)

/- ### Part 3: Exact non-linear tree checker for finite `k` -/

/-- Build list `[b, b^3, b^9, ...]` of length `D` modulo `modAll`. -/
def buildBases (modAll : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | D + 1, b => b :: buildBases modAll D (((b * b) % modAll * b) % modAll)

/-- Exact base-3 DFS checker using precomputed powers `bases`. -/
def checkExactAux (modAll maxW : ℕ) : List ℕ → ℕ → ℕ → ℕ → Bool
  | [], _, _, _ => false
  | b :: bs, p3pos, v, w =>
    let p3pos' := 3 * p3pos
    let b0 := ((v / p3pos) % 3 == 2) || checkExactAux modAll maxW bs p3pos' v w
    if !b0 then false
    else if w < maxW then
      let v1 := (v * b) % modAll
      let b1 := ((v1 / p3pos) % 3 == 2) || checkExactAux modAll maxW bs p3pos' v1 (w + 1)
      if !b1 then false
      else
        let v2 := (v1 * b) % modAll
        ((v2 / p3pos) % 3 == 2) || checkExactAux modAll maxW bs p3pos' v2 (w + 1)
    else true

def checkExact (c k maxW D : ℕ) : Bool :=
  let modAll := 3 ^ (k + 1 + D)
  let b0 := pow4ThreePowMod k modAll
  let v0 := 4 ^ c % modAll
  let v1 := (v0 * b0) % modAll
  let v2 := (v1 * b0) % modAll
  let p3pos := 3 ^ (k + 1)
  let b1 := ((b0 * b0) % modAll * b0) % modAll
  let bs := buildBases modAll (D - 1) b1
  let r1 := ((v1 / p3pos) % 3 == 2) || checkExactAux modAll maxW bs (3 * p3pos) v1 1
  let r2 := ((v2 / p3pos) % 3 == 2) || checkExactAux modAll maxW bs (3 * p3pos) v2 1
  r1 && r2

private lemma checkExactAux_sound {modAll maxW : ℕ} :
    ∀ (D e m q b v w : ℕ),
      checkExactAux modAll maxW (buildBases modAll D b) (3 ^ (e + 1)) v w = true →
      3 ^ (e + 1 + D) ∣ modAll →
      b ≡ 4 ^ (3 ^ e) [MOD modAll] →
      v ≡ 4 ^ m [MOD modAll] →
      w + wt q ≤ maxW →
      ∃ t < D, (4 ^ (m + 3 ^ e * q) / 3 ^ (e + 1 + t)) % 3 = 2 := by
  intro D
  induction D with
  | zero => intro _ _ _ _ _ _ h; simp [buildBases, checkExactAux] at h
  | succ D ih =>
    intro e m q b v w hchk hdvd hb hv hw
    have hsplit : q = q % 3 + 3 * (q / 3) := by omega
    have hwt : wt q = (if q % 3 = 0 then 0 else 1) + wt (q / 3) := wt_succ_div_mod q
    have hdvd_e : 3 * 3 ^ (e + 1) ∣ modAll := by
      rw [← pow_succ']
      exact dvd_trans (pow_dvd_pow 3 (by omega)) hdvd
    have hdvd_next : 3 ^ ((e + 1) + 1 + D) ∣ modAll := by
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hdvd
    have hb_next : ((b * b) % modAll * b) % modAll ≡ 4 ^ (3 ^ (e + 1)) [MOD modAll] := by
      refine (Nat.mod_modEq _ _).trans ?_
      have h1 : (b * b) % modAll * b ≡ (4 ^ 3 ^ e * 4 ^ 3 ^ e) * 4 ^ 3 ^ e [MOD modAll] :=
        ((Nat.mod_modEq _ _).trans (hb.mul hb)).mul hb
      have h2 : (4 ^ 3 ^ e * 4 ^ 3 ^ e) * 4 ^ 3 ^ e = 4 ^ (3 ^ (e + 1)) := by
        rw [pow_succ, pow_mul]; ring
      rwa [h2] at h1
    have hp3_eq : 3 * 3 ^ (e + 1) = 3 ^ ((e + 1) + 1) := by rw [pow_succ' 3 (e + 1)]
    have hmod_digit : ∀ d : ℕ, 4 ^ (m + 3 ^ e * (d + 3 * (q / 3))) ≡
        4 ^ (m + d * 3 ^ e) [MOD (3 * 3 ^ (e + 1))] := by
      intro d
      have hexp : m + 3 ^ e * (d + 3 * (q / 3)) = (m + d * 3 ^ e) + 3 ^ (e + 1) * (q / 3) := by
        rw [pow_succ']; ring
      rw [hexp, pow_add 4 (m + d * 3 ^ e), pow_mul 4 (3 ^ (e + 1))]
      have h1 := (four_pow_three_pow_modEq_one (e + 1)).pow (q / 3)
      rw [one_pow] at h1
      have h2 := h1.mul_left (4 ^ (m + d * 3 ^ e))
      simpa [pow_succ'] using h2
    dsimp only [buildBases, checkExactAux] at hchk
    obtain ⟨hb0, hrest⟩ := bool_branch3 hchk
    simp only [Bool.or_eq_true, beq_iff_eq] at hb0
    have hq3 : q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2 := by omega
    rcases hq3 with hd0 | hd1 | hd2
    · rcases hb0 with hhit | hrec
      · refine ⟨0, Nat.zero_lt_succ _, ?_⟩
        rw [Nat.add_zero]
        have h1 : (v / 3 ^ (e + 1)) % 3 = (4 ^ m / 3 ^ (e + 1)) % 3 := digit_eq_of_modEq hv hdvd_e
        have h2 : (4 ^ (m + 3 ^ e * q) / 3 ^ (e + 1)) % 3 = (4 ^ m / 3 ^ (e + 1)) % 3 := by
          conv_lhs => rw [hsplit, hd0]
          simpa using digit_eq_of_modEq (hmod_digit 0) dvd_rfl
        omega
      · rw [hp3_eq] at hrec
        have hw' : w + wt (q / 3) ≤ maxW := by rw [hwt, hd0] at hw; simpa using hw
        obtain ⟨t, ht, hdig⟩ := ih (e + 1) m (q / 3) _ v w hrec hdvd_next hb_next hv hw'
        refine ⟨t + 1, by omega, ?_⟩
        have hmeq : m + 3 ^ e * q = m + 3 ^ (e + 1) * (q / 3) := by
          rw [pow_succ']; calc m + 3 ^ e * q = m + 3 ^ e * (0 + 3 * (q / 3)) := by rw [← hd0, ← hsplit]
            _ = _ := by ring
        rw [hmeq, show e + 1 + (t + 1) = (e + 1) + 1 + t by omega]
        exact hdig
    · have hwlt : w < maxW := by rw [hwt, hd1] at hw; simp at hw; omega
      obtain ⟨hb1, _⟩ := hrest hwlt
      simp only [Bool.or_eq_true, beq_iff_eq] at hb1
      set v1 := (v * b) % modAll
      have hv1 : v1 ≡ 4 ^ (m + 1 * 3 ^ e) [MOD modAll] := by
        refine (Nat.mod_modEq _ _).trans ?_
        have := hv.mul hb
        simpa [pow_add, one_mul] using this
      rcases hb1 with hhit | hrec
      · refine ⟨0, Nat.zero_lt_succ _, ?_⟩
        rw [Nat.add_zero]
        have h1 : (v1 / 3 ^ (e + 1)) % 3 = (4 ^ (m + 1 * 3 ^ e) / 3 ^ (e + 1)) % 3 :=
          digit_eq_of_modEq hv1 hdvd_e
        have h2 : (4 ^ (m + 3 ^ e * q) / 3 ^ (e + 1)) % 3 =
            (4 ^ (m + 1 * 3 ^ e) / 3 ^ (e + 1)) % 3 := by
          conv_lhs => rw [hsplit, hd1]
          exact digit_eq_of_modEq (hmod_digit 1) dvd_rfl
        omega
      · rw [hp3_eq] at hrec
        have hw' : (w + 1) + wt (q / 3) ≤ maxW := by rw [hwt, hd1] at hw; simp at hw; omega
        obtain ⟨t, ht, hdig⟩ := ih (e + 1) (m + 1 * 3 ^ e) (q / 3) _ v1 (w + 1) hrec hdvd_next hb_next hv1 hw'
        refine ⟨t + 1, by omega, ?_⟩
        have hmeq : m + 3 ^ e * q = (m + 1 * 3 ^ e) + 3 ^ (e + 1) * (q / 3) := by
          rw [pow_succ']; calc m + 3 ^ e * q = m + 3 ^ e * (1 + 3 * (q / 3)) := by rw [← hd1, ← hsplit]
            _ = _ := by ring
        rw [hmeq, show e + 1 + (t + 1) = (e + 1) + 1 + t by omega]
        exact hdig
    · have hwlt : w < maxW := by rw [hwt, hd2] at hw; simp at hw; omega
      obtain ⟨_, hb2⟩ := hrest hwlt
      simp only [Bool.or_eq_true, beq_iff_eq] at hb2
      set v1 := (v * b) % modAll
      set v2 := (v1 * b) % modAll
      have hv1 : v1 ≡ 4 ^ (m + 1 * 3 ^ e) [MOD modAll] := by
        refine (Nat.mod_modEq _ _).trans ?_
        simpa [pow_add, one_mul] using hv.mul hb
      have hv2 : v2 ≡ 4 ^ (m + 2 * 3 ^ e) [MOD modAll] := by
        refine (Nat.mod_modEq _ _).trans ?_
        have h1 := hv1.mul hb
        have heq : 4 ^ (m + 1 * 3 ^ e) * 4 ^ 3 ^ e = 4 ^ (m + 2 * 3 ^ e) := by
          rw [← pow_add]; congr 1; ring
        rwa [heq] at h1
      rcases hb2 with hhit | hrec
      · refine ⟨0, Nat.zero_lt_succ _, ?_⟩
        rw [Nat.add_zero]
        have h1 : (v2 / 3 ^ (e + 1)) % 3 = (4 ^ (m + 2 * 3 ^ e) / 3 ^ (e + 1)) % 3 :=
          digit_eq_of_modEq hv2 hdvd_e
        have h2 : (4 ^ (m + 3 ^ e * q) / 3 ^ (e + 1)) % 3 =
            (4 ^ (m + 2 * 3 ^ e) / 3 ^ (e + 1)) % 3 := by
          conv_lhs => rw [hsplit, hd2]
          exact digit_eq_of_modEq (hmod_digit 2) dvd_rfl
        omega
      · rw [hp3_eq] at hrec
        have hw' : (w + 1) + wt (q / 3) ≤ maxW := by rw [hwt, hd2] at hw; simp at hw; omega
        obtain ⟨t, ht, hdig⟩ := ih (e + 1) (m + 2 * 3 ^ e) (q / 3) _ v2 (w + 1) hrec hdvd_next hb_next hv2 hw'
        refine ⟨t + 1, by omega, ?_⟩
        have hmeq : m + 3 ^ e * q = (m + 2 * 3 ^ e) + 3 ^ (e + 1) * (q / 3) := by
          rw [pow_succ']; calc m + 3 ^ e * q = m + 3 ^ e * (2 + 3 * (q / 3)) := by rw [← hd2, ← hsplit]
            _ = _ := by ring
        rw [hmeq, show e + 1 + (t + 1) = (e + 1) + 1 + t by omega]
        exact hdig

private lemma checkExact_impossible {c k maxW D r : ℕ} (hD : 1 ≤ D)
    (hchk : checkExact c k maxW D = true)
    (hr3 : r % 3 ≠ 0) (hwr : wt r ≤ maxW)
    (hg : Nat.digits 3 (4 ^ (c + 3 ^ k * r)) ⊆ [0, 1]) : False := by
  simp only [checkExact, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hchk
  obtain ⟨hr1, hr2⟩ := hchk
  set modAll := 3 ^ (k + 1 + D)
  set b0 := pow4ThreePowMod k modAll
  set v0 := 4 ^ c % modAll
  set v1 := (v0 * b0) % modAll
  set v2 := (v1 * b0) % modAll
  set b1 := ((b0 * b0) % modAll * b0) % modAll
  have hb0 : b0 ≡ 4 ^ (3 ^ k) [MOD modAll] := by
    rw [show b0 = 4 ^ (3 ^ k) % modAll from pow4ThreePowMod_eq k modAll]
    exact Nat.mod_modEq _ _
  have hv0 : v0 ≡ 4 ^ c [MOD modAll] := Nat.mod_modEq _ _
  have hv1 : v1 ≡ 4 ^ (c + 1 * 3 ^ k) [MOD modAll] := by
    refine (Nat.mod_modEq _ _).trans ?_
    simpa [pow_add, one_mul] using hv0.mul hb0
  have hv2 : v2 ≡ 4 ^ (c + 2 * 3 ^ k) [MOD modAll] := by
    refine (Nat.mod_modEq _ _).trans ?_
    have h1 := hv1.mul hb0
    have heq : 4 ^ (c + 1 * 3 ^ k) * 4 ^ 3 ^ k = 4 ^ (c + 2 * 3 ^ k) := by
      rw [← pow_add]; congr 1; ring
    rwa [heq] at h1
  have hb1 : b1 ≡ 4 ^ (3 ^ (k + 1)) [MOD modAll] := by
    refine (Nat.mod_modEq _ _).trans ?_
    have h1 : (b0 * b0) % modAll * b0 ≡ (4 ^ 3 ^ k * 4 ^ 3 ^ k) * 4 ^ 3 ^ k [MOD modAll] :=
      ((Nat.mod_modEq _ _).trans (hb0.mul hb0)).mul hb0
    have h2 : (4 ^ 3 ^ k * 4 ^ 3 ^ k) * 4 ^ 3 ^ k = 4 ^ (3 ^ (k + 1)) := by
      rw [pow_succ, pow_mul]; ring
    rwa [h2] at h1
  have hdvd_k : 3 * 3 ^ (k + 1) ∣ modAll := by
    rw [← pow_succ']
    exact pow_dvd_pow 3 (by omega)
  have hdvd_next : 3 ^ ((k + 1) + 1 + (D - 1)) ∣ modAll := by
    have : (k + 1) + 1 + (D - 1) = k + 1 + D := by omega
    rw [this]
  have hp3_eq : 3 * 3 ^ (k + 1) = 3 ^ ((k + 1) + 1) := by rw [pow_succ' 3 (k + 1)]
  have hsplit : r = r % 3 + 3 * (r / 3) := by omega
  have hwt : wt r = 1 + wt (r / 3) := by rw [wt_succ_div_mod r]; simp [hr3]
  have hw' : 1 + wt (r / 3) ≤ maxW := by omega
  have hmod_digit : ∀ d : ℕ, 4 ^ (c + 3 ^ k * (d + 3 * (r / 3))) ≡
      4 ^ (c + d * 3 ^ k) [MOD (3 * 3 ^ (k + 1))] := by
    intro d
    have hexp : c + 3 ^ k * (d + 3 * (r / 3)) = (c + d * 3 ^ k) + 3 ^ (k + 1) * (r / 3) := by
      rw [pow_succ']; ring
    rw [hexp, pow_add 4 (c + d * 3 ^ k), pow_mul 4 (3 ^ (k + 1))]
    have h1 := (four_pow_three_pow_modEq_one (k + 1)).pow (r / 3)
    rw [one_pow] at h1
    simpa [pow_succ'] using h1.mul_left (4 ^ (c + d * 3 ^ k))
  have hr12 : r % 3 = 1 ∨ r % 3 = 2 := by omega
  rcases hr12 with hd1 | hd2
  · rcases hr1 with hhit | hrec
    · have h1 : (v1 / 3 ^ (k + 1)) % 3 = (4 ^ (c + 1 * 3 ^ k) / 3 ^ (k + 1)) % 3 :=
        digit_eq_of_modEq hv1 hdvd_k
      have h2 : (4 ^ (c + 3 ^ k * r) / 3 ^ (k + 1)) % 3 =
          (4 ^ (c + 1 * 3 ^ k) / 3 ^ (k + 1)) % 3 := by
        conv_lhs => rw [hsplit, hd1]
        exact digit_eq_of_modEq (hmod_digit 1) dvd_rfl
      exact digit_ne_two hg (k + 1) (by omega)
    · rw [hp3_eq] at hrec
      obtain ⟨t, _, hdig⟩ := checkExactAux_sound (D - 1) (k + 1) (c + 1 * 3 ^ k) (r / 3) b1 v1 1
        hrec hdvd_next hb1 hv1 hw'
      have heq : c + 3 ^ k * r = (c + 1 * 3 ^ k) + 3 ^ (k + 1) * (r / 3) := by
        rw [pow_succ']; calc c + 3 ^ k * r = c + 3 ^ k * (1 + 3 * (r / 3)) := by rw [← hd1, ← hsplit]
          _ = _ := by ring
      rw [← heq] at hdig
      exact digit_ne_two hg ((k + 1) + 1 + t) hdig
  · rcases hr2 with hhit | hrec
    · have h1 : (v2 / 3 ^ (k + 1)) % 3 = (4 ^ (c + 2 * 3 ^ k) / 3 ^ (k + 1)) % 3 :=
        digit_eq_of_modEq hv2 hdvd_k
      have h2 : (4 ^ (c + 3 ^ k * r) / 3 ^ (k + 1)) % 3 =
          (4 ^ (c + 2 * 3 ^ k) / 3 ^ (k + 1)) % 3 := by
        conv_lhs => rw [hsplit, hd2]
        exact digit_eq_of_modEq (hmod_digit 2) dvd_rfl
      exact digit_ne_two hg (k + 1) (by omega)
    · rw [hp3_eq] at hrec
      obtain ⟨t, _, hdig⟩ := checkExactAux_sound (D - 1) (k + 1) (c + 2 * 3 ^ k) (r / 3) b1 v2 1
        hrec hdvd_next hb1 hv2 hw'
      have heq : c + 3 ^ k * r = (c + 2 * 3 ^ k) + 3 ^ (k + 1) * (r / 3) := by
        rw [pow_succ']; calc c + 3 ^ k * r = c + 3 ^ k * (2 + 3 * (r / 3)) := by rw [← hd2, ← hsplit]
          _ = _ := by ring
      rw [← heq] at hdig
      exact digit_ne_two hg ((k + 1) + 1 + t) hdig

/- ### Part 4: Kernel-verified certificates -/

def A48 : ℕ := (pow4ThreePowMod 47 (3 ^ 96) - 1) / 3 ^ 48
def A29 : ℕ := (pow4ThreePowMod 28 (3 ^ 58) - 1) / 3 ^ 29
def A19 : ℕ := (pow4ThreePowMod 18 (3 ^ 38) - 1) / 3 ^ 19

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private lemma cert_base48 : checkBaseLin 47 48 A48 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private lemma cert_base29 : checkBaseLin 28 29 A29 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private lemma cert_base19 : checkBaseLin 18 19 A19 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private lemma cert_lin0 : checkLin (4 ^ 0 * A48) 6 48 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private lemma cert_lin1 : checkLin (4 ^ 1 * A29) 5 29 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private lemma cert_lin4 : checkLin (4 ^ 4 * A19) 4 19 = true := by decide +kernel

def checkRange (c maxW D kLo kHi : ℕ) : Bool :=
  (List.range (kHi - kLo)).all (fun i => checkExact c (kLo + i) maxW D)

private lemma checkRange_get {c maxW D kLo kHi k : ℕ}
    (h : checkRange c maxW D kLo kHi = true) (hlo : kLo ≤ k) (hhi : k < kHi) :
    checkExact c k maxW D = true := by
  simp only [checkRange, List.all_eq_true] at h
  have := h (k - kLo) (List.mem_range.mpr (by omega))
  simpa [show kLo + (k - kLo) = k by omega] using this

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private lemma cert_c4 : checkRange 4 4 26 2 18 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private lemma cert_c1_a : checkRange 1 5 42 2 15 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private lemma cert_c1_b : checkRange 1 5 42 15 28 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private lemma cert_c0_a : checkRange 0 6 53 1 10 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private lemma cert_c0_b : checkRange 0 6 53 10 20 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private lemma cert_c0_c : checkRange 0 6 53 20 30 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private lemma cert_c0_d : checkRange 0 6 53 30 39 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private lemma cert_c0_e : checkRange 0 6 53 39 47 = true := by decide +kernel

/- ### Part 5: Combining all cases -/

/-- Factor out the highest power of 3 dividing a positive natural number. -/
private lemma factor_three_pow {n : ℕ} (hn : 0 < n) :
    ∃ k r : ℕ, n = 3 ^ k * r ∧ r % 3 ≠ 0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h3 : n % 3 = 0
    · have hlt : n / 3 < n := Nat.div_lt_self hn (by decide)
      have hpos : 0 < n / 3 := by omega
      obtain ⟨k, r, heq, hr⟩ := ih (n / 3) hlt hpos
      refine ⟨k + 1, r, ?_, hr⟩
      rw [pow_succ', mul_assoc, ← heq]
      omega
    · exact ⟨0, n, by simp, h3⟩

private lemma mod3_eq_two_impossible {m : ℕ} (hm : m % 3 = 2)
    (hg : Nat.digits 3 (4 ^ m) ⊆ [0, 1]) : False := by
  have h4_3 : 4 ^ 3 ≡ 1 [MOD 9] := by decide
  have hdiv : m = 3 * (m / 3) + 2 := by omega
  have hmod : 4 ^ m ≡ 4 ^ 2 [MOD 9] := by
    conv_lhs => rw [hdiv, pow_add, pow_mul]
    have h := (h4_3.pow (m / 3)).mul_right (4 ^ 2)
    rwa [one_pow, one_mul] at h
  have hdig : (4 ^ m / 3 ^ 1) % 3 = (4 ^ 2 / 3 ^ 1) % 3 := digit_eq_of_modEq hmod (by decide)
  have h2 : (4 ^ 2 / 3 ^ 1) % 3 = 2 := by decide
  exact digit_ne_two hg 1 (hdig.trans h2)

private lemma mod9_eq_seven_impossible {m : ℕ} (hm : m % 9 = 7)
    (hg : Nat.digits 3 (4 ^ m) ⊆ [0, 1]) : False := by
  have h4_9 : 4 ^ 9 ≡ 1 [MOD 27] := by decide
  have hdiv : m = 9 * (m / 9) + 7 := by omega
  have hmod : 4 ^ m ≡ 4 ^ 7 [MOD 27] := by
    conv_lhs => rw [hdiv, pow_add, pow_mul]
    have h := (h4_9.pow (m / 9)).mul_right (4 ^ 7)
    rwa [one_pow, one_mul] at h
  have hdig : (4 ^ m / 3 ^ 2) % 3 = (4 ^ 7 / 3 ^ 2) % 3 := digit_eq_of_modEq hmod (by decide)
  have h2 : (4 ^ 7 / 3 ^ 2) % 3 = 2 := by decide
  exact digit_ne_two hg 2 (hdig.trans h2)

private lemma sparse_case {m : ℕ} (hw : wt m ≤ 6)
    (hg : Nat.digits 3 (4 ^ m) ⊆ [0, 1]) : m = 0 ∨ m = 1 ∨ m = 4 := by
  by_contra hne
  push Not at hne
  obtain ⟨hm0, hm1, hm4⟩ := hne
  have hm3 : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
  rcases hm3 with h0 | h1 | h2
  · obtain ⟨k, r, heq, hr3⟩ := factor_three_pow (Nat.pos_of_ne_zero hm0)
    have hk1 : 1 ≤ k := by
      by_contra hk0
      have : k = 0 := by omega
      subst this; simp at heq; omega
    have hwr : wt r ≤ 6 := by
      rw [heq, wt_mul_pow_three] at hw; exact hw
    have hg' : Nat.digits 3 (4 ^ (0 + 3 ^ k * r)) ⊆ [0, 1] := by simpa [heq] using hg
    by_cases hkl : 47 ≤ k
    · exact large_k_impossible (c := 0) (k₀ := 47) (L := 48) (A := A48) (maxW := 6)
        (by decide) (by decide) hkl (by exact Nat.one_lt_pow (by omega) (by decide))
        cert_base48 cert_lin0 hr3 hwr hg'
    · have hchk : checkExact 0 k 6 53 = true := by
        by_cases h10 : k < 10
        · exact checkRange_get cert_c0_a hk1 h10
        by_cases h20 : k < 20
        · exact checkRange_get cert_c0_b (by omega) h20
        by_cases h30 : k < 30
        · exact checkRange_get cert_c0_c (by omega) h30
        by_cases h39 : k < 39
        · exact checkRange_get cert_c0_d (by omega) h39
        · exact checkRange_get cert_c0_e (by omega) (by omega)
      exact checkExact_impossible (by decide) hchk hr3 hwr hg'
  · have hm9 : m % 9 = 1 ∨ m % 9 = 4 ∨ m % 9 = 7 := by omega
    rcases hm9 with h91 | h94 | h97
    · have hpos : 0 < m - 1 := by omega
      obtain ⟨k, r, heq, hr3⟩ := factor_three_pow hpos
      have hm_eq : m = 1 + 3 ^ k * r := by omega
      have hk2 : 2 ≤ k := by
        by_contra hklt
        have : k = 0 ∨ k = 1 := by omega
        rcases this with rfl | rfl
        · simp at heq; omega
        · simp at heq; omega
      have hwr : wt r ≤ 5 := by
        rw [hm_eq, wt_one_add_pow_three (by omega)] at hw; omega
      have hg' : Nat.digits 3 (4 ^ (1 + 3 ^ k * r)) ⊆ [0, 1] := by simpa [← hm_eq] using hg
      by_cases hkl : 28 ≤ k
      · have h4lt : 4 ^ 1 < 3 ^ (k + 1) := by
          have : 3 ^ 2 ≤ 3 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        exact large_k_impossible (c := 1) (k₀ := 28) (L := 29) (A := A29) (maxW := 5)
          (by decide) (by decide) hkl h4lt cert_base29 cert_lin1 hr3 hwr hg'
      · have hchk : checkExact 1 k 5 42 = true := by
          by_cases h15 : k < 15
          · exact checkRange_get cert_c1_a hk2 h15
          · exact checkRange_get cert_c1_b (by omega) (by omega)
        exact checkExact_impossible (by decide) hchk hr3 hwr hg'
    · have hpos : 0 < m - 4 := by omega
      obtain ⟨k, r, heq, hr3⟩ := factor_three_pow hpos
      have hm_eq : m = 4 + 3 ^ k * r := by omega
      have hk2 : 2 ≤ k := by
        by_contra hklt
        have : k = 0 ∨ k = 1 := by omega
        rcases this with rfl | rfl
        · simp at heq; omega
        · simp at heq; omega
      have hwr : wt r ≤ 4 := by
        rw [hm_eq, wt_four_add_pow_three hk2] at hw; omega
      have hg' : Nat.digits 3 (4 ^ (4 + 3 ^ k * r)) ⊆ [0, 1] := by simpa [← hm_eq] using hg
      by_cases hkl : 18 ≤ k
      · have h4lt : 4 ^ 4 < 3 ^ (k + 1) := by
          have : 3 ^ 6 ≤ 3 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        exact large_k_impossible (c := 4) (k₀ := 18) (L := 19) (A := A19) (maxW := 4)
          (by decide) (by decide) hkl h4lt cert_base19 cert_lin4 hr3 hwr hg'
      · have hchk : checkExact 4 k 4 26 = true := checkRange_get cert_c4 hk2 (by omega)
        exact checkExact_impossible (by decide) hchk hr3 hwr hg'
    · exact mod9_eq_seven_impossible h97 hg
  · exact mod3_eq_two_impossible h2 hg

end OMA.E406H1

theorem OMA.solution : OMA.R_Erdos406_erdos_406_R1.H1 := by
  intro m hm hg
  rcases hm with hsparse | ⟨j, hj⟩
  · exact OMA.E406H1.sparse_case hsparse hg
  · exact OMA.E406H1.repunit_case hj hg
