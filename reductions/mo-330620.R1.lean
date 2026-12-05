import OMAStatements.S_mo_330620
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Ring

/-!
# Reduction `mo-330620.R1` of Per Alexandersson's q-binomial inequality (MO 330620)

Credit: @mwiederrecht

We prove unconditionally in Lean:
1. Full Gaussian binomial algebra for `OMA.S_mo_330620.gaussianBinomial`:
   - Boundary evaluations `G(n, 0) = 1`, `G(n, n) = 1`, and `G(n, r) = 0` for `n < r`.
   - The dual q-Pascal recurrence `G(n + 1, r + 1) = X ^ (n - r) * G(n, r) + G(n, r + 1)`.
   - Binomial symmetry `G(n, n - r) = G(n, r)` for `r ≤ n`.
   - Exact support `[0, r * (n - r)]`, strict positivity on `[0, r * (n - r)]`,
     and full palindromicity `coeff (r * (n - r) - i) = coeff i` for `G(n, r)` and its
     products and powers.
2. The q-Vandermonde coefficientwise lower bound:
   `X ^ (r2 * (n1 - r1)) * G(n1, r1) * G(n2, r2) ≤_q G(n1 + n2, r1 + r2)` for `r1 ≤ n1`.
3. Unconditional resolution of:
   - All boundary cases (`a = 0`, `a = b`, `j = 0`, `j = k`).
   - All divisibility cases `j ∣ k` (including all `j = 1`).
   - All out-of-support degrees and both support endpoints (`i = shift` and
     `i = shift + k * j^2 * a * (b - a)`).
4. Exact structural reductions:
   - Symmetry `a ↔ b - a` reducing to `1 ≤ a` and `2 * a ≤ b`.
   - Scaling by `g = Nat.gcd j k` reducing to `Nat.Coprime j k`.
   - Euclidean shift `k ↦ k + j` (via q-Vandermonde) reducing to the narrow coprime
     strip `2 ≤ j < k < 2 * j`.
   - Palindromic reflection reducing `i` to the strict lower half
     `shift < i` and `2 * i ≤ j * k^2 * a * (b - a)`.

This reduces `OMA.S_mo_330620.main` cleanly to two disjoint, canonical aspect-ratio regimes:
- `H1`: Balanced/compact regime `b - a ≤ a^2 * j * k` (Gaussian / local-CLT regime).
- `H2`: Stretched regime `a^2 * j * k < b - a` (Irwin-Hall / uniform-sum sandwich regime).
-/

namespace OMA.R_mo_330620_R1

open OMA.S_mo_330620

/-- Balanced / compact aspect-ratio regime (`b - a ≤ a^2 * j * k`) on the fully reduced
    coprime strip `2 ≤ j < k < 2 * j` and strict lower-half degree range. -/
def H1 : Prop :=
  ∀ (a b j k : ℕ), 1 ≤ a → 2 * a ≤ b → b - a ≤ a ^ 2 * j * k →
    2 ≤ j → j < k → k < 2 * j → Nat.Coprime j k →
    let shift := a * (b - a) * j * (k - j) * k / 2
    ∀ i : ℕ, shift < i → 2 * i ≤ j * k ^ 2 * a * (b - a) →
      (Polynomial.X ^ shift * gaussianBinomial (j * b) (j * a) ^ k).coeff i ≤
        (gaussianBinomial (k * b) (k * a) ^ j).coeff i

/-- Stretched / Irwin-Hall aspect-ratio regime (`a^2 * j * k < b - a`) on the same fully
    reduced coprime strip and strict lower-half degree range. -/
def H2 : Prop :=
  ∀ (a b j k : ℕ), 1 ≤ a → 2 * a ≤ b → a ^ 2 * j * k < b - a →
    2 ≤ j → j < k → k < 2 * j → Nat.Coprime j k →
    let shift := a * (b - a) * j * (k - j) * k / 2
    ∀ i : ℕ, shift < i → 2 * i ≤ j * k ^ 2 * a * (b - a) →
      (Polynomial.X ^ shift * gaussianBinomial (j * b) (j * a) ^ k).coeff i ≤
        (gaussianBinomial (k * b) (k * a) ^ j).coeff i

/-! ### Part 1: Coefficientwise inequalities for `Polynomial ℕ` -/

lemma coeff_X_pow_mul_eq (p : Polynomial ℕ) (s i : ℕ) :
    (Polynomial.X ^ s * p).coeff i = if s ≤ i then p.coeff (i - s) else 0 := by
  rw [Polynomial.coeff_mul]
  by_cases h : s ≤ i
  · rw [if_pos h, Finset.sum_eq_single (s, i - s)]
    · simp [Polynomial.coeff_X_pow]
    · intro x hx hne
      by_cases hxs : x.1 = s
      · exfalso
        apply hne
        have hsum : x.1 + x.2 = i := Finset.mem_antidiagonal.mp hx
        ext
        · exact hxs
        · omega
      · simp [Polynomial.coeff_X_pow, hxs]
    · intro hmem
      exfalso
      apply hmem
      rw [Finset.mem_antidiagonal]
      omega
  · rw [if_neg h, Finset.sum_eq_zero]
    intro x hx
    have hsum : x.1 + x.2 = i := Finset.mem_antidiagonal.mp hx
    have hne : x.1 ≠ s := by omega
    simp [Polynomial.coeff_X_pow, hne]

lemma coeff_le_add {p₁ q₁ p₂ q₂ : Polynomial ℕ}
    (h₁ : ∀ i, p₁.coeff i ≤ q₁.coeff i) (h₂ : ∀ i, p₂.coeff i ≤ q₂.coeff i) :
    ∀ i, (p₁ + p₂).coeff i ≤ (q₁ + q₂).coeff i := by
  intro i
  simp only [Polynomial.coeff_add]
  exact Nat.add_le_add (h₁ i) (h₂ i)

lemma coeff_le_mul {p₁ q₁ p₂ q₂ : Polynomial ℕ}
    (h₁ : ∀ i, p₁.coeff i ≤ q₁.coeff i) (h₂ : ∀ i, p₂.coeff i ≤ q₂.coeff i) :
    ∀ i, (p₁ * p₂).coeff i ≤ (q₁ * q₂).coeff i := by
  intro i
  simp only [Polynomial.coeff_mul]
  exact Finset.sum_le_sum fun x _ => Nat.mul_le_mul (h₁ x.1) (h₂ x.2)

lemma coeff_le_pow {p q : Polynomial ℕ} (h : ∀ i, p.coeff i ≤ q.coeff i) (m : ℕ) :
    ∀ i, (p ^ m).coeff i ≤ (q ^ m).coeff i := by
  induction m with
  | zero => intro i; simp
  | succ m ih =>
    intro i
    rw [pow_succ, pow_succ]
    exact coeff_le_mul ih h i

/-! ### Part 2: Gaussian binomial algebra, dual Pascal, symmetry, support, and palindromicity -/

lemma gb_zero_right (n : ℕ) : gaussianBinomial n 0 = 1 := by
  cases n <;> rfl

lemma gb_gt (n r : ℕ) (h : n < r) : gaussianBinomial n r = 0 := by
  induction n generalizing r with
  | zero =>
    cases r with
    | zero => omega
    | succ r => rfl
  | succ n ih =>
    cases r with
    | zero => omega
    | succ r =>
      simp only [gaussianBinomial]
      rw [ih r (by omega), ih (r + 1) (by omega)]
      simp

lemma gb_self (n : ℕ) : gaussianBinomial n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [gaussianBinomial]
    rw [ih, gb_gt n (n + 1) (by omega)]
    simp

lemma gb_succ_succ_dual (n r : ℕ) (hr : r ≤ n) :
    gaussianBinomial (n + 1) (r + 1) =
      Polynomial.X ^ (n - r) * gaussianBinomial n r + gaussianBinomial n (r + 1) := by
  induction n generalizing r with
  | zero =>
    have hr0 : r = 0 := by omega
    subst hr0
    simp [gaussianBinomial]
  | succ n ih =>
    cases r with
    | zero =>
      have h1 : gaussianBinomial (n + 2) 1 =
          gaussianBinomial (n + 1) 0 + Polynomial.X ^ 1 * gaussianBinomial (n + 1) 1 := rfl
      have h2 : gaussianBinomial (n + 1) 1 =
          Polynomial.X ^ n * gaussianBinomial n 0 + gaussianBinomial n 1 := ih 0 (Nat.zero_le n)
      have h3 : gaussianBinomial (n + 1) 1 =
          gaussianBinomial n 0 + Polynomial.X ^ 1 * gaussianBinomial n 1 := rfl
      conv_lhs => rw [h1, h2]
      conv_rhs => rw [h3]
      simp only [gb_zero_right, Nat.sub_zero]
      ring
    | succ r =>
      by_cases htop : r + 1 = n + 1
      · have hrn : r = n := by omega
        subst r
        rw [gb_self, gb_self, gb_gt (n + 1) (n + 2) (by omega)]
        simp
      · have hrle : r + 1 ≤ n := by omega
        have hdef : gaussianBinomial (n + 2) (r + 2) =
            gaussianBinomial (n + 1) (r + 1) +
              Polynomial.X ^ (r + 2) * gaussianBinomial (n + 1) (r + 2) := rfl
        have hd1 : gaussianBinomial (n + 1) (r + 1) =
            Polynomial.X ^ (n - r) * gaussianBinomial n r + gaussianBinomial n (r + 1) :=
          ih r (by omega)
        have hd2 : gaussianBinomial (n + 1) (r + 2) =
            Polynomial.X ^ (n - (r + 1)) * gaussianBinomial n (r + 1) +
              gaussianBinomial n (r + 2) :=
          ih (r + 1) hrle
        have hdef1 : gaussianBinomial (n + 1) (r + 1) =
            gaussianBinomial n r + Polynomial.X ^ (r + 1) * gaussianBinomial n (r + 1) := rfl
        have hdef2 : gaussianBinomial (n + 1) (r + 2) =
            gaussianBinomial n (r + 1) + Polynomial.X ^ (r + 2) * gaussianBinomial n (r + 2) := rfl
        have hsub : n + 1 - (r + 1) = n - r := by omega
        have hexp1 : (r + 2) + (n - (r + 1)) = n + 1 := by omega
        have hexp2 : (n - r) + (r + 1) = n + 1 := by omega
        rw [hdef, hsub]
        conv_lhs => rw [hd1, hd2]
        conv_rhs => rw [hdef1, hdef2]
        simp only [mul_add, ← mul_assoc, ← pow_add, hexp1, hexp2]
        ring

lemma gb_symm (n r : ℕ) (hr : r ≤ n) :
    gaussianBinomial n (n - r) = gaussianBinomial n r := by
  induction n generalizing r with
  | zero =>
    have hr0 : r = 0 := by omega
    subst hr0
    rfl
  | succ n ih =>
    by_cases hr0 : r = 0
    · subst hr0; simp [gb_zero_right, gb_self]
    · by_cases hrtop : r = n + 1
      · subst hrtop; simp [gb_zero_right, gb_self]
      · obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr0
        have hr'lt : r' < n := by omega
        have hk : n + 1 - (r' + 1) = (n - r' - 1) + 1 := by omega
        rw [hk, gb_succ_succ_dual n (n - r' - 1) (by omega)]
        have h1 : n - (n - r' - 1) = r' + 1 := by omega
        have h2 : n - r' - 1 = n - (r' + 1) := by omega
        have h3 : n - (r' + 1) + 1 = n - r' := by omega
        rw [h1, h2, h3, ih (r' + 1) (by omega), ih r' (by omega)]
        simp only [gaussianBinomial, add_comm]

lemma gb_coeff_eq_zero_of_gt (n r i : ℕ) (hr : r ≤ n) (hi : r * (n - r) < i) :
    (gaussianBinomial n r).coeff i = 0 := by
  induction n generalizing r i with
  | zero =>
    have hr0 : r = 0 := by omega
    subst hr0
    have hi0 : i ≠ 0 := by omega
    simp [gaussianBinomial, Polynomial.coeff_one, hi0]
  | succ n ih =>
    cases r with
    | zero =>
      have hi0 : i ≠ 0 := by omega
      simp [gb_zero_right, Polynomial.coeff_one, hi0]
    | succ r =>
      by_cases htop : r = n
      · subst htop
        rw [gb_self]
        have hi0 : i ≠ 0 := by omega
        simp [Polynomial.coeff_one, hi0]
      · have hrlt : r < n := by omega
        simp only [gaussianBinomial, Polynomial.coeff_add, coeff_X_pow_mul_eq]
        have hdeg1 : r * (n - r) < i := by
          have : r * (n - r) ≤ (r + 1) * (n + 1 - (r + 1)) := by
            have hsub : n + 1 - (r + 1) = n - r := by omega
            rw [hsub]
            exact Nat.mul_le_mul_right _ (Nat.le_succ r)
          omega
        rw [ih r i (by omega) hdeg1, zero_add]
        split_ifs with hle
        · apply ih (r + 1) (i - (r + 1)) (by omega)
          have hsub1 : n + 1 - (r + 1) = n - r := by omega
          rw [hsub1] at hi
          have hsub2 : (r + 1) * (n - (r + 1)) + (r + 1) = (r + 1) * (n - r) := by
            have hnr : n - r = (n - (r + 1)) + 1 := by omega
            rw [hnr, mul_add, mul_one]
          omega
        · rfl

lemma gb_coeff_pos (n r i : ℕ) (hr : r ≤ n) (hi : i ≤ r * (n - r)) :
    0 < (gaussianBinomial n r).coeff i := by
  induction n generalizing r i with
  | zero =>
    have hr0 : r = 0 := by omega
    subst hr0
    have hi0 : i = 0 := by omega
    subst hi0
    simp [gaussianBinomial]
  | succ n ih =>
    cases r with
    | zero =>
      have hi0 : i = 0 := by omega
      subst hi0
      simp [gb_zero_right]
    | succ r =>
      by_cases htop : r = n
      · subst r
        simp only [Nat.sub_self, mul_zero] at hi
        have hi0 : i = 0 := by omega
        subst hi0
        simp [gb_self]
      · have hrlt : r < n := by omega
        simp only [gaussianBinomial, Polynomial.coeff_add, coeff_X_pow_mul_eq]
        by_cases h1 : i ≤ r * (n - r)
        · exact Nat.add_pos_left (ih r i (by omega) h1) _
        · have hge : r + 1 ≤ i := by
            have : r ≤ r * (n - r) := Nat.le_mul_of_pos_right r (by omega)
            omega
          rw [if_pos hge]
          apply Nat.add_pos_right
          apply ih (r + 1) (i - (r + 1)) (by omega)
          have hsub1 : n + 1 - (r + 1) = n - r := by omega
          rw [hsub1] at hi
          have hsub2 : (r + 1) * (n - (r + 1)) + (r + 1) = (r + 1) * (n - r) := by
            have hnr : n - r = (n - (r + 1)) + 1 := by omega
            rw [hnr, mul_add, mul_one]
          omega

lemma gb_palindromic (n r i : ℕ) (hr : r ≤ n) (hi : i ≤ r * (n - r)) :
    (gaussianBinomial n r).coeff (r * (n - r) - i) = (gaussianBinomial n r).coeff i := by
  induction n generalizing r i with
  | zero =>
    have hr0 : r = 0 := by omega
    subst hr0
    have hi0 : i = 0 := by omega
    subst hi0
    rfl
  | succ n ih =>
    cases r with
    | zero =>
      have hi0 : i = 0 := by omega
      subst hi0
      simp
    | succ r =>
      by_cases htop : r = n
      · subst r
        simp only [Nat.sub_self, mul_zero] at hi
        have hi0 : i = 0 := by omega
        subst hi0
        simp
      · have hrlt : r < n := by omega
        have hsub : n + 1 - (r + 1) = n - r := by omega
        rw [hsub] at hi ⊢
        conv_lhs => rw [gb_succ_succ_dual n r (by omega)]
        conv_rhs => simp only [gaussianBinomial]
        simp only [Polynomial.coeff_add, coeff_X_pow_mul_eq]
        have hD1 : (r + 1) * (n - r) = r * (n - r) + (n - r) := by ring
        have hD2 : (r + 1) * (n - r) = (r + 1) * (n - (r + 1)) + (r + 1) := by
          have hnr : n - r = (n - (r + 1)) + 1 := by omega
          rw [hnr, mul_add, mul_one]
        have ht1 :
            (if n - r ≤ (r + 1) * (n - r) - i then
              (gaussianBinomial n r).coeff ((r + 1) * (n - r) - i - (n - r))
            else 0) = (gaussianBinomial n r).coeff i := by
          by_cases h1 : i ≤ r * (n - r)
          · have hle : n - r ≤ (r + 1) * (n - r) - i := by omega
            have hidx : (r + 1) * (n - r) - i - (n - r) = r * (n - r) - i := by omega
            rw [if_pos hle, hidx, ih r i (by omega) h1]
          · have hlt : ¬ (n - r ≤ (r + 1) * (n - r) - i) := by omega
            rw [if_neg hlt, gb_coeff_eq_zero_of_gt n r i (by omega) (by omega)]
        have ht2 :
            (gaussianBinomial n (r + 1)).coeff ((r + 1) * (n - r) - i) =
              if r + 1 ≤ i then (gaussianBinomial n (r + 1)).coeff (i - (r + 1)) else 0 := by
          by_cases h2 : r + 1 ≤ i
          · rw [if_pos h2]
            have hidx : (r + 1) * (n - r) - i =
                (r + 1) * (n - (r + 1)) - (i - (r + 1)) := by omega
            rw [hidx, ih (r + 1) (i - (r + 1)) (by omega) (by omega)]
          · rw [if_neg h2]
            exact gb_coeff_eq_zero_of_gt n (r + 1) ((r + 1) * (n - r) - i) (by omega) (by omega)
        rw [ht1, ht2]

/-! ### Part 3: Support, strict positivity, and palindromicity for products and powers -/

lemma mul_coeff_eq_zero_of_gt {p q : Polynomial ℕ} {d₁ d₂ : ℕ}
    (hp : ∀ i, d₁ < i → p.coeff i = 0) (hq : ∀ i, d₂ < i → q.coeff i = 0) :
    ∀ i, d₁ + d₂ < i → (p * q).coeff i = 0 := by
  intro i hi
  rw [Polynomial.coeff_mul]
  apply Finset.sum_eq_zero
  intro x hx
  have hsum : x.1 + x.2 = i := Finset.mem_antidiagonal.mp hx
  by_cases h1 : d₁ < x.1
  · rw [hp x.1 h1, zero_mul]
  · rw [hq x.2 (by omega), mul_zero]

lemma pow_coeff_eq_zero_of_gt {p : Polynomial ℕ} {d : ℕ}
    (hp : ∀ i, d < i → p.coeff i = 0) (m : ℕ) :
    ∀ i, m * d < i → (p ^ m).coeff i = 0 := by
  induction m with
  | zero =>
    intro i hi
    have hi0 : i ≠ 0 := by omega
    simp [Polynomial.coeff_one, hi0]
  | succ m ih =>
    intro i hi
    rw [pow_succ]
    apply mul_coeff_eq_zero_of_gt ih hp
    have : (m + 1) * d = m * d + d := by ring
    omega

lemma pow_coeff_pos {p : Polynomial ℕ} {d : ℕ}
    (hp : ∀ i, i ≤ d → 0 < p.coeff i) (m : ℕ) :
    ∀ i, i ≤ m * d → 0 < (p ^ m).coeff i := by
  induction m with
  | zero =>
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    simp
  | succ m ih =>
    intro i hi
    rw [pow_succ, Polynomial.coeff_mul]
    have hmul : (m + 1) * d = m * d + d := by ring
    set b := min i d with hb_def
    have hb1 : b ≤ i := min_le_left i d
    have hb2 : b ≤ d := min_le_right i d
    have ha : i - b ≤ m * d := by
      by_cases hid : i ≤ d
      · have : b = i := min_eq_left hid
        omega
      · have : b = d := min_eq_right (le_of_not_ge hid)
        omega
    have hmem : (i - b, b) ∈ Finset.antidiagonal i := by
      rw [Finset.mem_antidiagonal]; omega
    have hterm : 0 < (p ^ m).coeff (i - b) * p.coeff b :=
      Nat.mul_pos (ih (i - b) ha) (hp b hb2)
    exact lt_of_lt_of_le hterm
      (Finset.single_le_sum (f := fun x : ℕ × ℕ => (p ^ m).coeff x.1 * p.coeff x.2)
        (fun _ _ => Nat.zero_le _) hmem)

/-! ### Part 4: q-Vandermonde lower bound and Euclidean shift `k ↦ k + j` -/

lemma gb_vandermonde_le (n₁ n₂ r₁ r₂ : ℕ) (hr₁ : r₁ ≤ n₁) :
    ∀ i, (Polynomial.X ^ (r₂ * (n₁ - r₁)) * gaussianBinomial n₁ r₁ *
        gaussianBinomial n₂ r₂).coeff i ≤
      (gaussianBinomial (n₁ + n₂) (r₁ + r₂)).coeff i := by
  induction n₁ generalizing r₁ with
  | zero =>
    have hr0 : r₁ = 0 := by omega
    subst hr0
    intro i
    simp [gaussianBinomial]
  | succ n₁ ih =>
    cases r₁ with
    | zero =>
      cases r₂ with
      | zero =>
        intro i
        simp [gb_zero_right]
      | succ r₂ =>
        intro i
        have hstep : gaussianBinomial (n₁ + 1 + n₂) (r₂ + 1) =
            gaussianBinomial (n₁ + n₂) r₂ +
              Polynomial.X ^ (r₂ + 1) * gaussianBinomial (n₁ + n₂) (r₂ + 1) := by
          have heq : n₁ + 1 + n₂ = (n₁ + n₂) + 1 := by omega
          rw [heq]; rfl
        rw [Nat.zero_add, hstep, Polynomial.coeff_add]
        refine le_trans ?_ (Nat.le_add_left _ _)
        have hpoly :
            Polynomial.X ^ ((r₂ + 1) * (n₁ + 1 - 0)) * gaussianBinomial (n₁ + 1) 0 *
                gaussianBinomial n₂ (r₂ + 1) =
              Polynomial.X ^ (r₂ + 1) *
                (Polynomial.X ^ ((r₂ + 1) * (n₁ - 0)) * gaussianBinomial n₁ 0 *
                  gaussianBinomial n₂ (r₂ + 1)) := by
          simp only [gb_zero_right, Nat.sub_zero, mul_one]
          have hexp : (r₂ + 1) * (n₁ + 1) = (r₂ + 1) + (r₂ + 1) * n₁ := by ring
          rw [hexp, pow_add, mul_assoc]
        rw [hpoly]
        have hih := ih 0 (Nat.zero_le n₁)
        rw [Nat.zero_add] at hih
        exact coeff_le_mul (p₁ := Polynomial.X ^ (r₂ + 1)) (fun _ => le_rfl) hih i
    | succ r₁ =>
      intro i
      have hsum_n : n₁ + 1 + n₂ = (n₁ + n₂) + 1 := by omega
      have hsum_r : r₁ + 1 + r₂ = (r₁ + r₂) + 1 := by omega
      rw [hsum_n, hsum_r]
      have hsplit :
          Polynomial.X ^ (r₂ * (n₁ + 1 - (r₁ + 1))) *
              gaussianBinomial (n₁ + 1) (r₁ + 1) * gaussianBinomial n₂ r₂ =
            Polynomial.X ^ (r₂ * (n₁ - r₁)) * gaussianBinomial n₁ r₁ * gaussianBinomial n₂ r₂ +
              Polynomial.X ^ (r₂ * (n₁ - r₁)) *
                (Polynomial.X ^ (r₁ + 1) * gaussianBinomial n₁ (r₁ + 1)) *
                gaussianBinomial n₂ r₂ := by
        have hsub : n₁ + 1 - (r₁ + 1) = n₁ - r₁ := by omega
        rw [hsub]
        simp only [gaussianBinomial]
        ring
      rw [hsplit]
      simp only [gaussianBinomial]
      apply coeff_le_add (ih r₁ (by omega))
      by_cases htop : r₁ = n₁
      · subst r₁
        intro j
        rw [gb_gt n₁ (n₁ + 1) (by omega)]
        simp
      · have hr1le : r₁ + 1 ≤ n₁ := by omega
        intro j
        have hrearr :
            Polynomial.X ^ (r₂ * (n₁ - r₁)) *
                (Polynomial.X ^ (r₁ + 1) * gaussianBinomial n₁ (r₁ + 1)) *
                gaussianBinomial n₂ r₂ =
              Polynomial.X ^ (r₁ + r₂ + 1) *
                (Polynomial.X ^ (r₂ * (n₁ - (r₁ + 1))) * gaussianBinomial n₁ (r₁ + 1) *
                  gaussianBinomial n₂ r₂) := by
          have hexp : r₂ * (n₁ - r₁) + (r₁ + 1) = (r₁ + r₂ + 1) + r₂ * (n₁ - (r₁ + 1)) := by
            have hnr : n₁ - r₁ = (n₁ - (r₁ + 1)) + 1 := by omega
            rw [hnr]; ring
          calc
            Polynomial.X ^ (r₂ * (n₁ - r₁)) *
                (Polynomial.X ^ (r₁ + 1) * gaussianBinomial n₁ (r₁ + 1)) *
                gaussianBinomial n₂ r₂
                = Polynomial.X ^ (r₂ * (n₁ - r₁) + (r₁ + 1)) *
                    gaussianBinomial n₁ (r₁ + 1) * gaussianBinomial n₂ r₂ := by
                  rw [pow_add]; ring
            _ = Polynomial.X ^ ((r₁ + r₂ + 1) + r₂ * (n₁ - (r₁ + 1))) *
                    gaussianBinomial n₁ (r₁ + 1) * gaussianBinomial n₂ r₂ := by
                  rw [hexp]
            _ = Polynomial.X ^ (r₁ + r₂ + 1) *
                  (Polynomial.X ^ (r₂ * (n₁ - (r₁ + 1))) * gaussianBinomial n₁ (r₁ + 1) *
                    gaussianBinomial n₂ r₂) := by
                  rw [pow_add]; ring
        rw [hrearr]
        have hidx : r₁ + 1 + r₂ = r₁ + r₂ + 1 := by omega
        have hih := ih (r₁ + 1) hr1le
        rw [hidx] at hih
        exact coeff_le_mul (fun _ => le_rfl) hih j

lemma even_mul_sub_mul (j k : ℕ) (hjk : j ≤ k) : 2 ∣ j * (k - j) * k := by
  by_cases hj : Even j
  · rcases hj with ⟨t, rfl⟩
    exact ⟨t * (k - (t + t)) * k, by ring⟩
  · by_cases hk : Even k
    · rcases hk with ⟨t, rfl⟩
      exact ⟨j * (t + t - j) * t, by ring⟩
    · have hsub : Even (k - j) := by
        rw [Nat.even_iff] at hj hk ⊢
        omega
      rcases hsub with ⟨t, ht⟩
      refine ⟨j * t * k, ?_⟩
      rw [ht]; ring

lemma step_add_j {a b j k : ℕ} (hab : a ≤ b) (hjk : j ≤ k)
    (h : ∀ i,
      (Polynomial.X ^ (a * (b - a) * j * (k - j) * k / 2) *
          gaussianBinomial (j * b) (j * a) ^ k).coeff i ≤
        (gaussianBinomial (k * b) (k * a) ^ j).coeff i) :
    ∀ i,
      (Polynomial.X ^ (a * (b - a) * j * (k + j - j) * (k + j) / 2) *
          gaussianBinomial (j * b) (j * a) ^ (k + j)).coeff i ≤
        (gaussianBinomial ((k + j) * b) ((k + j) * a) ^ j).coeff i := by
  have hvand : ∀ i,
      (Polynomial.X ^ (a * (b - a) * j * k) *
          gaussianBinomial (k * b) (k * a) * gaussianBinomial (j * b) (j * a)).coeff i ≤
        (gaussianBinomial ((k + j) * b) ((k + j) * a)).coeff i := by
    have hka : k * a ≤ k * b := Nat.mul_le_mul_left k hab
    have h0 := gb_vandermonde_le (k * b) (j * b) (k * a) (j * a) hka
    have hexp : j * a * (k * b - k * a) = a * (b - a) * j * k := by
      rw [← Nat.mul_sub_left_distrib]; ring
    have hb : k * b + j * b = (k + j) * b := by ring
    have ha : k * a + j * a = (k + j) * a := by ring
    simpa only [hexp, hb, ha] using h0
  have hvpow : ∀ i,
      ((Polynomial.X ^ (a * (b - a) * j * k) *
          gaussianBinomial (k * b) (k * a) * gaussianBinomial (j * b) (j * a)) ^ j).coeff i ≤
        (gaussianBinomial ((k + j) * b) ((k + j) * a) ^ j).coeff i :=
    coeff_le_pow hvand j
  have hshift :
      a * (b - a) * j * k * j + a * (b - a) * j * (k - j) * k / 2 =
        a * (b - a) * j * (k + j - j) * (k + j) / 2 := by
    have hd1 : 2 ∣ j * (k - j) * k := even_mul_sub_mul j k hjk
    have hd2 : 2 ∣ a * (b - a) * j * (k - j) * k := by
      rcases hd1 with ⟨t, ht⟩
      exact ⟨a * (b - a) * t, by calc
        a * (b - a) * j * (k - j) * k = a * (b - a) * (j * (k - j) * k) := by ring
        _ = a * (b - a) * (2 * t) := by rw [ht]
        _ = 2 * (a * (b - a) * t) := by ring⟩
    have hd3 : 2 ∣ a * (b - a) * j * (k + j - j) * (k + j) := by
      have hd1' : 2 ∣ j * (k + j - j) * (k + j) := even_mul_sub_mul j (k + j) (by omega)
      rcases hd1' with ⟨t, ht⟩
      exact ⟨a * (b - a) * t, by calc
        a * (b - a) * j * (k + j - j) * (k + j) =
            a * (b - a) * (j * (k + j - j) * (k + j)) := by ring
        _ = a * (b - a) * (2 * t) := by rw [ht]
        _ = 2 * (a * (b - a) * t) := by ring⟩
    have hkj : k + j - j = k := by omega
    have heq2 : 2 * (a * (b - a) * j * k * j) + a * (b - a) * j * (k - j) * k =
        a * (b - a) * j * (k + j - j) * (k + j) := by
      rw [hkj]
      have hk_eq : k = (k - j) + j := by omega
      calc
        2 * (a * (b - a) * j * k * j) + a * (b - a) * j * (k - j) * k
            = a * (b - a) * j * k * ((k - j) + j + j) := by ring
        _ = a * (b - a) * j * k * (k + j) := by rw [← hk_eq]
    omega
  intro i
  refine le_trans ?_ (hvpow i)
  have h1 :
      (Polynomial.X ^ (a * (b - a) * j * k) *
          gaussianBinomial (k * b) (k * a) * gaussianBinomial (j * b) (j * a)) ^ j =
        Polynomial.X ^ (a * (b - a) * j * k * j) *
          gaussianBinomial (k * b) (k * a) ^ j * gaussianBinomial (j * b) (j * a) ^ j := by
    rw [mul_pow, mul_pow, ← pow_mul]
  have h2 :
      Polynomial.X ^ (a * (b - a) * j * (k + j - j) * (k + j) / 2) *
          gaussianBinomial (j * b) (j * a) ^ (k + j) =
        Polynomial.X ^ (a * (b - a) * j * k * j) *
          (Polynomial.X ^ (a * (b - a) * j * (k - j) * k / 2) *
            gaussianBinomial (j * b) (j * a) ^ k) *
          gaussianBinomial (j * b) (j * a) ^ j := by
    rw [← hshift, pow_add, pow_add]
    ring
  rw [h1, h2]
  exact coeff_le_mul (coeff_le_mul (fun _ => le_rfl) h) (fun _ => le_rfl) i

lemma step_add_mul_j {a b j k : ℕ} (hab : a ≤ b) (hjk : j ≤ k) (q : ℕ)
    (h : ∀ i,
      (Polynomial.X ^ (a * (b - a) * j * (k - j) * k / 2) *
          gaussianBinomial (j * b) (j * a) ^ k).coeff i ≤
        (gaussianBinomial (k * b) (k * a) ^ j).coeff i) :
    ∀ i,
      (Polynomial.X ^ (a * (b - a) * j * (k + q * j - j) * (k + q * j) / 2) *
          gaussianBinomial (j * b) (j * a) ^ (k + q * j)).coeff i ≤
        (gaussianBinomial ((k + q * j) * b) ((k + q * j) * a) ^ j).coeff i := by
  induction q with
  | zero => simpa using h
  | succ q ih =>
    have h1 : k + (q + 1) * j = (k + q * j) + j := by ring
    rw [h1]
    exact step_add_j hab (by omega) ih

lemma case_eq {a b j : ℕ} :
    ∀ i,
      (Polynomial.X ^ (a * (b - a) * j * (j - j) * j / 2) *
          gaussianBinomial (j * b) (j * a) ^ j).coeff i ≤
        (gaussianBinomial (j * b) (j * a) ^ j).coeff i := by
  intro i
  simp

lemma case_dvd {a b j k : ℕ} (hab : a ≤ b) (hjk : j ≤ k) (hdvd : j ∣ k) :
    ∀ i,
      (Polynomial.X ^ (a * (b - a) * j * (k - j) * k / 2) *
          gaussianBinomial (j * b) (j * a) ^ k).coeff i ≤
        (gaussianBinomial (k * b) (k * a) ^ j).coeff i := by
  rcases hdvd with ⟨m, rfl⟩
  cases m with
  | zero =>
    have hj0 : j = 0 := by omega
    subst hj0
    intro i; simp [gb_zero_right]
  | succ m =>
    have h1 : j * (m + 1) = j + m * j := by ring
    rw [h1]
    exact step_add_mul_j hab le_rfl m case_eq

/-! ### Part 5: Boundary cases, symmetry `a ↔ b - a`, and GCD scaling -/

lemma case_a_zero (b j k : ℕ) :
    ∀ i,
      (Polynomial.X ^ (0 * (b - 0) * j * (k - j) * k / 2) *
          gaussianBinomial (j * b) (j * 0) ^ k).coeff i ≤
        (gaussianBinomial (k * b) (k * 0) ^ j).coeff i := by
  intro i
  simp [gb_zero_right]

lemma case_a_eq_b (b j k : ℕ) :
    ∀ i,
      (Polynomial.X ^ (b * (b - b) * j * (k - j) * k / 2) *
          gaussianBinomial (j * b) (j * b) ^ k).coeff i ≤
        (gaussianBinomial (k * b) (k * b) ^ j).coeff i := by
  intro i
  simp [gb_self]

lemma case_j_zero (a b k : ℕ) :
    ∀ i,
      (Polynomial.X ^ (a * (b - a) * 0 * (k - 0) * k / 2) *
          gaussianBinomial (0 * b) (0 * a) ^ k).coeff i ≤
        (gaussianBinomial (k * b) (k * a) ^ 0).coeff i := by
  intro i
  simp [gb_zero_right]

lemma symm_a_sub {a b j k : ℕ} (hab : a ≤ b)
    (h : ∀ i,
      (Polynomial.X ^ ((b - a) * (b - (b - a)) * j * (k - j) * k / 2) *
          gaussianBinomial (j * b) (j * (b - a)) ^ k).coeff i ≤
        (gaussianBinomial (k * b) (k * (b - a)) ^ j).coeff i) :
    ∀ i,
      (Polynomial.X ^ (a * (b - a) * j * (k - j) * k / 2) *
          gaussianBinomial (j * b) (j * a) ^ k).coeff i ≤
        (gaussianBinomial (k * b) (k * a) ^ j).coeff i := by
  have h1 : (b - a) * (b - (b - a)) = a * (b - a) := by
    have : b - (b - a) = a := Nat.sub_sub_self hab
    rw [this, mul_comm]
  have h2 : gaussianBinomial (j * b) (j * (b - a)) = gaussianBinomial (j * b) (j * a) := by
    rw [Nat.mul_sub_left_distrib]
    exact gb_symm (j * b) (j * a) (Nat.mul_le_mul_left j hab)
  have h3 : gaussianBinomial (k * b) (k * (b - a)) = gaussianBinomial (k * b) (k * a) := by
    rw [Nat.mul_sub_left_distrib]
    exact gb_symm (k * b) (k * a) (Nat.mul_le_mul_left k hab)
  simpa only [h1, h2, h3] using h

lemma gcd_scale {a b j k g j' k' : ℕ} (hjk' : j' ≤ k')
    (hj : j = g * j') (hk : k = g * k')
    (h : ∀ i,
      (Polynomial.X ^ ((g * a) * (g * b - g * a) * j' * (k' - j') * k' / 2) *
          gaussianBinomial (j' * (g * b)) (j' * (g * a)) ^ k').coeff i ≤
        (gaussianBinomial (k' * (g * b)) (k' * (g * a)) ^ j').coeff i) :
    ∀ i,
      (Polynomial.X ^ (a * (b - a) * j * (k - j) * k / 2) *
          gaussianBinomial (j * b) (j * a) ^ k).coeff i ≤
        (gaussianBinomial (k * b) (k * a) ^ j).coeff i := by
  subst hj; subst hk
  have hpow := coeff_le_pow h g
  have hjb : j' * (g * b) = g * j' * b := by ring
  have hja : j' * (g * a) = g * j' * a := by ring
  have hkb : k' * (g * b) = g * k' * b := by ring
  have hka : k' * (g * a) = g * k' * a := by ring
  have hshift :
      (g * a) * (g * b - g * a) * j' * (k' - j') * k' / 2 * g =
        a * (b - a) * (g * j') * (g * k' - g * j') * (g * k') / 2 := by
    have hd : 2 ∣ j' * (k' - j') * k' := even_mul_sub_mul j' k' hjk'
    rcases hd with ⟨t, ht⟩
    have hsub1 : g * b - g * a = g * (b - a) := (Nat.mul_sub_left_distrib g b a).symm
    have hsub2 : g * k' - g * j' = g * (k' - j') := (Nat.mul_sub_left_distrib g k' j').symm
    rw [hsub1, hsub2]
    have hlhs : (g * a) * (g * (b - a)) * j' * (k' - j') * k' =
        2 * (g ^ 2 * a * (b - a) * t) := by
      calc
        (g * a) * (g * (b - a)) * j' * (k' - j') * k'
            = g ^ 2 * a * (b - a) * (j' * (k' - j') * k') := by ring
        _ = g ^ 2 * a * (b - a) * (2 * t) := by rw [ht]
        _ = 2 * (g ^ 2 * a * (b - a) * t) := by ring
    have hrhs : a * (b - a) * (g * j') * (g * (k' - j')) * (g * k') =
        2 * (g ^ 3 * a * (b - a) * t) := by
      calc
        a * (b - a) * (g * j') * (g * (k' - j')) * (g * k')
            = g ^ 3 * a * (b - a) * (j' * (k' - j') * k') := by ring
        _ = g ^ 3 * a * (b - a) * (2 * t) := by rw [ht]
        _ = 2 * (g ^ 3 * a * (b - a) * t) := by ring
    rw [hlhs, hrhs, Nat.mul_div_right _ (by decide), Nat.mul_div_right _ (by decide)]
    ring
  intro i
  have hi := hpow i
  rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, hjb, hja, hkb, hka, hshift] at hi
  have hkg : k' * g = g * k' := mul_comm k' g
  have hjg : j' * g = g * j' := mul_comm j' g
  simpa only [hkg, hjg] using hi

/-! ### Part 6: Palindromic half-range and endpoint reduction -/

lemma mul_palindromic {p q : Polynomial ℕ} {d₁ d₂ : ℕ}
    (hp0 : ∀ i, d₁ < i → p.coeff i = 0)
    (hq0 : ∀ i, d₂ < i → q.coeff i = 0)
    (hp : ∀ i, i ≤ d₁ → p.coeff (d₁ - i) = p.coeff i)
    (hq : ∀ i, i ≤ d₂ → q.coeff (d₂ - i) = q.coeff i) :
    ∀ i, i ≤ d₁ + d₂ → (p * q).coeff (d₁ + d₂ - i) = (p * q).coeff i := by
  intro i hi
  have hsum_eq : ∀ k,
      (p * q).coeff k =
        ∑ a ∈ Finset.range (d₁ + 1),
          if a ≤ k ∧ k - a ≤ d₂ then p.coeff a * q.coeff (k - a) else 0 := by
    intro k
    rw [Polynomial.coeff_mul]
    have hleft :
        ∑ x ∈ Finset.antidiagonal k, p.coeff x.1 * q.coeff x.2 =
          ∑ x ∈ (Finset.antidiagonal k).filter (fun x => x.1 ≤ d₁ ∧ x.2 ≤ d₂),
            p.coeff x.1 * q.coeff x.2 := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro x hx hnot
      simp only [Finset.mem_filter, hx, true_and, not_and_or, not_le] at hnot
      rcases hnot with h1 | h2
      · rw [hp0 x.1 h1, zero_mul]
      · rw [hq0 x.2 h2, mul_zero]
    rw [hleft, ← Finset.sum_filter (p := fun a => a ≤ k ∧ k - a ≤ d₂)]
    refine Finset.sum_nbij' (fun x => x.1) (fun a => (a, k - a)) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hx
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_range] at ha
      simp only [Finset.mem_filter, Finset.mem_antidiagonal]
      omega
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hx
      ext
      · rfl
      · dsimp; omega
    · intro a _
      rfl
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hx
      have hx2 : x.2 = k - x.1 := by omega
      rw [hx2]
  rw [hsum_eq (d₁ + d₂ - i), hsum_eq i, ← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro a ha
  simp only [Nat.add_sub_cancel]
  have had₁ : a ≤ d₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  have hcond : (d₁ - a ≤ d₁ + d₂ - i ∧ d₁ + d₂ - i - (d₁ - a) ≤ d₂) ↔
      (a ≤ i ∧ i - a ≤ d₂) := by omega
  by_cases h : a ≤ i ∧ i - a ≤ d₂
  · rw [if_pos (hcond.mpr h), if_pos h]
    have hidx : d₁ + d₂ - i - (d₁ - a) = d₂ - (i - a) := by omega
    rw [hidx, hp a had₁, hq (i - a) h.2]
  · rw [if_neg (mt hcond.mp h), if_neg h]

lemma pow_palindromic {p : Polynomial ℕ} {d : ℕ}
    (hp0 : ∀ i, d < i → p.coeff i = 0)
    (hp : ∀ i, i ≤ d → p.coeff (d - i) = p.coeff i) (m : ℕ) :
    ∀ i, i ≤ m * d → (p ^ m).coeff (m * d - i) = (p ^ m).coeff i := by
  induction m with
  | zero =>
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    simp
  | succ m ih =>
    intro i hi
    have hm : (m + 1) * d = m * d + d := by ring
    rw [hm] at hi
    rw [pow_succ, hm]
    exact mul_palindromic (pow_coeff_eq_zero_of_gt hp0 m) hp0 ih hp i hi

lemma reduce_half_and_endpoints {a b j k : ℕ} (hab : a ≤ b) (hjk : j ≤ k)
    (hmid :
      let shift := a * (b - a) * j * (k - j) * k / 2
      ∀ i : ℕ, shift < i → 2 * i ≤ j * k ^ 2 * a * (b - a) →
        (Polynomial.X ^ shift * gaussianBinomial (j * b) (j * a) ^ k).coeff i ≤
          (gaussianBinomial (k * b) (k * a) ^ j).coeff i) :
    let shift := a * (b - a) * j * (k - j) * k / 2
    ∀ i : ℕ,
      (Polynomial.X ^ shift * gaussianBinomial (j * b) (j * a) ^ k).coeff i ≤
        (gaussianBinomial (k * b) (k * a) ^ j).coeff i := by
  dsimp only at hmid ⊢
  set shift := a * (b - a) * j * (k - j) * k / 2 with hshift_def
  set dL := k * (j * a * (j * b - j * a)) with hdL_def
  set dR := j * (k * a * (k * b - k * a)) with hdR_def
  have hdL_eq : dL = k * j ^ 2 * a * (b - a) := by
    rw [hdL_def, ← Nat.mul_sub_left_distrib]; ring
  have hdR_eq : dR = j * k ^ 2 * a * (b - a) := by
    rw [hdR_def, ← Nat.mul_sub_left_distrib]; ring
  have hcenter : 2 * shift + dL = dR := by
    have hd : 2 ∣ j * (k - j) * k := even_mul_sub_mul j k hjk
    rcases hd with ⟨t, ht⟩
    have hmul : a * (b - a) * j * (k - j) * k = 2 * (a * (b - a) * t) := by
      calc
        a * (b - a) * j * (k - j) * k = a * (b - a) * (j * (k - j) * k) := by ring
        _ = a * (b - a) * (2 * t) := by rw [ht]
        _ = 2 * (a * (b - a) * t) := by ring
    have hs2 : 2 * shift = a * (b - a) * j * (k - j) * k := by
      rw [hshift_def, hmul, Nat.mul_div_right _ (by decide)]
    rw [hs2, hdL_eq, hdR_eq]
    have hk_eq : k = (k - j) + j := by omega
    calc
      a * (b - a) * j * (k - j) * k + k * j ^ 2 * a * (b - a)
          = a * (b - a) * j * k * ((k - j) + j) := by ring
      _ = a * (b - a) * j * k * k := by rw [← hk_eq]
      _ = j * k ^ 2 * a * (b - a) := by ring
  have hja : j * a ≤ j * b := Nat.mul_le_mul_left j hab
  have hka : k * a ≤ k * b := Nat.mul_le_mul_left k hab
  have hL0 : ∀ m, dL < m → (gaussianBinomial (j * b) (j * a) ^ k).coeff m = 0 :=
    pow_coeff_eq_zero_of_gt (fun m hm => gb_coeff_eq_zero_of_gt (j * b) (j * a) m hja hm) k
  have hLpal : ∀ m, m ≤ dL →
      (gaussianBinomial (j * b) (j * a) ^ k).coeff (dL - m) =
        (gaussianBinomial (j * b) (j * a) ^ k).coeff m :=
    pow_palindromic (fun m hm => gb_coeff_eq_zero_of_gt (j * b) (j * a) m hja hm)
      (fun m hm => gb_palindromic (j * b) (j * a) m hja hm) k
  have hRpal : ∀ m, m ≤ dR →
      (gaussianBinomial (k * b) (k * a) ^ j).coeff (dR - m) =
        (gaussianBinomial (k * b) (k * a) ^ j).coeff m :=
    pow_palindromic (fun m hm => gb_coeff_eq_zero_of_gt (k * b) (k * a) m hka hm)
      (fun m hm => gb_palindromic (k * b) (k * a) m hka hm) j
  have hRpos : ∀ m, m ≤ dR → 0 < (gaussianBinomial (k * b) (k * a) ^ j).coeff m :=
    pow_coeff_pos (fun m hm => gb_coeff_pos (k * b) (k * a) m hka hm) j
  have hLcoeff0 : (gaussianBinomial (j * b) (j * a) ^ k).coeff 0 = 1 := by
    have hgb0 : (gaussianBinomial (j * b) (j * a)).coeff 0 = 1 := by
      have : ∀ n r, r ≤ n → (gaussianBinomial n r).coeff 0 = 1 := by
        intro n
        induction n with
        | zero =>
          intro r hr
          have hr0 : r = 0 := by omega
          subst hr0
          simp [gaussianBinomial]
        | succ n ih =>
          intro r hr
          cases r with
          | zero => simp [gb_zero_right]
          | succ r =>
            simp only [gaussianBinomial, Polynomial.coeff_add, coeff_X_pow_mul_eq]
            rw [if_neg (by omega), add_zero]
            exact ih r (by omega)
      exact this (j * b) (j * a) hja
    have hpow0 : ∀ (p : Polynomial ℕ) (m : ℕ), (p ^ m).coeff 0 = p.coeff 0 ^ m := by
      intro p m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, pow_succ, Polynomial.coeff_mul, Finset.sum_eq_single (0, 0)]
        · rw [ih]
        · intro x hx hne
          exfalso; apply hne
          have hsum : x.1 + x.2 = 0 := Finset.mem_antidiagonal.mp hx
          ext <;> omega
        · intro hmem; exfalso; apply hmem; simp
    rw [hpow0, hgb0, one_pow]
  intro i
  rw [coeff_X_pow_mul_eq]
  by_cases hlt : i < shift
  · rw [if_neg (by omega)]; exact Nat.zero_le _
  · rw [if_pos (by omega)]
    by_cases hgt : shift + dL < i
    · rw [hL0 (i - shift) (by omega)]; exact Nat.zero_le _
    · by_cases heqL : i = shift
      · subst heqL
        rw [Nat.sub_self, hLcoeff0]
        exact hRpos shift (by omega)
      · by_cases heqR : i = shift + dL
        · subst heqR
          have hsub : shift + dL - shift = dL := by omega
          rw [hsub, ← Nat.sub_zero dL, hLpal 0 (Nat.zero_le _), hLcoeff0]
          exact hRpos (shift + dL) (by omega)
        · by_cases hhalf : 2 * i ≤ dR
          · have h1 := hmid i (by omega) (by rw [← hdR_eq]; exact hhalf)
            rw [coeff_X_pow_mul_eq, if_pos (by omega)] at h1
            exact h1
          · set i' := dR - i with hi'_def
            have hi'lt : shift < i' := by omega
            have hi'half : 2 * i' ≤ j * k ^ 2 * a * (b - a) := by
              rw [← hdR_eq]; omega
            have h1 := hmid i' hi'lt hi'half
            rw [coeff_X_pow_mul_eq, if_pos (by omega)] at h1
            have hR_eq : (gaussianBinomial (k * b) (k * a) ^ j).coeff i' =
                (gaussianBinomial (k * b) (k * a) ^ j).coeff i :=
              hRpal i (by omega)
            have hL_eq : (gaussianBinomial (j * b) (j * a) ^ k).coeff (i' - shift) =
                (gaussianBinomial (j * b) (j * a) ^ k).coeff (i - shift) := by
              have hidx : i' - shift = dL - (i - shift) := by omega
              rw [hidx]
              exact hLpal (i - shift) (by omega)
            rw [hR_eq, hL_eq] at h1
            exact h1

/-! ### Part 7: Assembly of `OMA.S_mo_330620.main` from `H1` and `H2` -/

lemma reduced_coprime_strip (h1 : H1) (h2 : H2)
    {a b j k : ℕ} (ha : 1 ≤ a) (hab : 2 * a ≤ b)
    (hj : 2 ≤ j) (hjk : j < k) (hk2j : k < 2 * j) (hcop : Nat.Coprime j k) :
    let shift := a * (b - a) * j * (k - j) * k / 2
    ∀ i : ℕ,
      (Polynomial.X ^ shift * gaussianBinomial (j * b) (j * a) ^ k).coeff i ≤
        (gaussianBinomial (k * b) (k * a) ^ j).coeff i := by
  apply reduce_half_and_endpoints (by omega) (by omega)
  by_cases hreg : b - a ≤ a ^ 2 * j * k
  · exact h1 a b j k ha hab hreg hj hjk hk2j hcop
  · exact h2 a b j k ha hab (by omega) hj hjk hk2j hcop

lemma reduced_coprime (h1 : H1) (h2 : H2)
    {a b j k : ℕ} (ha : 1 ≤ a) (hab : 2 * a ≤ b)
    (hj : 1 ≤ j) (hjk : j ≤ k) (hcop : Nat.Coprime j k) :
    let shift := a * (b - a) * j * (k - j) * k / 2
    ∀ i : ℕ,
      (Polynomial.X ^ shift * gaussianBinomial (j * b) (j * a) ^ k).coeff i ≤
        (gaussianBinomial (k * b) (k * a) ^ j).coeff i := by
  by_cases hdvd : j ∣ k
  · exact case_dvd (by omega) hjk hdvd
  · have hj2 : 2 ≤ j := by
      by_contra hlt
      have hj1 : j = 1 := by omega
      subst hj1
      exact hdvd (one_dvd k)
    set r := k % j with hr_def
    have hr_pos : 0 < r := Nat.pos_of_ne_zero fun h => hdvd (Nat.dvd_of_mod_eq_zero h)
    have hr_lt : r < j := Nat.mod_lt k (by omega)
    set q := k / j with hq_def
    have hq_pos : 1 ≤ q := Nat.div_pos hjk (by omega)
    have hk_eq : k = (j + r) + (q - 1) * j := by
      have hdiv := Nat.div_add_mod k j
      have hq1 : q = (q - 1) + 1 := by omega
      calc
        k = j * q + r := hdiv.symm
        _ = j * ((q - 1) + 1) + r := by rw [← hq1]
        _ = (j + r) + (q - 1) * j := by ring
    have hcop_r : Nat.Coprime j (j + r) := by
      have h1 : Nat.Coprime j r := by
        rw [hr_def, Nat.Coprime, Nat.gcd_comm, ← Nat.gcd_rec]
        exact hcop
      exact Nat.coprime_self_add_right.mpr h1
    have hbase := reduced_coprime_strip h1 h2 ha hab hj2 (by omega) (by omega) hcop_r
    have hstep := step_add_mul_j (by omega) (le_of_lt (show j < j + r by omega)) (q - 1) hbase
    simpa only [← hk_eq] using hstep

theorem main : H1 → H2 → type_of% @OMA.S_mo_330620.main := by
  intro h1 h2 a b j k hab hjk
  by_cases ha0 : a = 0
  · subst ha0; exact case_a_zero b j k
  · by_cases hab_eq : a = b
    · subst a; exact case_a_eq_b b j k
    · by_cases hj0 : j = 0
      · subst hj0; exact case_j_zero a b k
      · set g := Nat.gcd j k with hg_def
        have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left k (by omega)
        set j' := j / g with hj'_def
        set k' := k / g with hk'_def
        have hj_eq : j = g * j' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left j k)).symm
        have hk_eq : k = g * k' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right j k)).symm
        have hj'_pos : 1 ≤ j' := Nat.pos_of_mul_pos_left (show 0 < g * j' by omega)
        have hjk' : j' ≤ k' := Nat.le_of_mul_le_mul_left (show g * j' ≤ g * k' by omega) hg_pos
        have hcop' : Nat.Coprime j' k' := Nat.coprime_div_gcd_div_gcd hg_pos
        apply gcd_scale hjk' hj_eq hk_eq
        have hga_pos : 1 ≤ g * a := Nat.mul_pos hg_pos (by omega)
        have hga_lt : g * a < g * b := Nat.mul_lt_mul_of_pos_left (by omega) hg_pos
        by_cases hhalf : 2 * (g * a) ≤ g * b
        · exact reduced_coprime h1 h2 hga_pos hhalf hj'_pos hjk' hcop'
        · apply symm_a_sub (le_of_lt hga_lt)
          exact reduced_coprime h1 h2 (by omega) (by omega) hj'_pos hjk' hcop'

end OMA.R_mo_330620_R1
