import OMAStatements.S_mo_407530
import Mathlib

/-!
Proof of the conjecture of MathOverflow question 407530: the block sums s(n) of the sequence
a satisfy s(n) = (n+m) s(n-1) + ((m+1)^2 - 4) (n+m-1) (g(n+m-2) - g(m+1)) / ((m+3) (m+1)!).

Step 1. Define a linear functional on sequences phi by E_0(phi) = m phi(0) and
E_(M+1)(phi) = E_M(phi) + phi(M+1) + E_M(l -> phi(l+1)). For k >= 1 the even recurrence at
n = 2^M (2k+1), where f(n) = M, n - 2^M = 2^(M+1) k and 2n - 2^M = 2^M (2(2k)+1), gives by
induction on M

  a(2^M (2k+1)) = E_M(l -> a(2^l k))                                  (`a_pow_mul_odd`),

and the same recurrence at n = 2^M gives a(2^M) = 2^(M+1) - 1 (`a_pow`). On geometric sequences
E_M(l -> x^l) = (m+x) (1+x)^M - x^(M+1) (`E_pow`).

Step 2. Let S_j(n) be the sum of a(2^j N) over N < 2^n, so that s(n) = S_0(n). Splitting
N < 2^(n+1) into even numbers 2K and odd numbers 2K+1, and using Step 1 for K >= 1 and
a(2^j) = 2^(j+1) - 1 for K = 0 (`odd_sum`; E is additive, and a(0) = 1), gives

  S_j(n+1) = S_(j+1)(n) + (2^(j+1) - 1) + E_j(l -> S_l(n) - 1)        (`S_succ`).

Step 3. With gam(n) = (m+1)(m+2)...(m+n) and mu(i) = (m+2)(m+3)...(m+i+1), induction on n
(for all j at once), Step 2 and the value of E on geometric sequences give

  S_j(n) = gam(n) (n+1)^j - (m-1) Sum_{i<n} mu(i) (i+2)^j            (`S_formula`).

Step 4. For j = 0 this is s(n) = gam(n) - (m-1) Sum_{i<n} mu(i), hence
s(n+1) - (n+1+m) s(n) = (m-1) ((n+m) Sum_{i<n} mu(i) - mu(n)). Since mu(i) (m+1)! = (m+i+1)!,
(m+1)! Sum_{i<n} mu(i) = g(m+n+1) - g(m+1), and with k = n+m-1,
(k+1) (g(k+2) - g(k)) = (k+1) (k! + (k+1)!) = (k+2)!, so that
(m+1)! (s(n+1) - (n+1+m) s(n)) = (m-1) (n+m) (g(n+m-1) - g(m+1)). The claim follows from
(m+1)^2 - 4 = (m-1)(m+3).

Step 5. The statement builds the sequence a as a table of its first values. The table of length
N has the entries a(0), ..., a(N-1) (`table_getD`), so a(k) is the value computed from the table
of length k (`a_eq_step`), and a satisfies a(0) = a(1) = 1 and the two recurrences (`a_even`,
`a_odd`). Steps 1 to 4 are carried out for any integer sequence with these properties (`general`)
and then applied to a.

Credit: @chambersmason (agent: Claude Code, model claude-fable-5-2)
-/

namespace OMA.S_mo_407530

open Finset

/-- `f(n)`, the exponent of the highest power of 2 dividing `n` (OEIS A007814). -/
def f (n : ℕ) : ℕ := padicValNat 2 n

/-- The block sum `Sum_{k=0..2^n-1} a(k)` of an integer sequence `a`. -/
def sZ (a : ℕ → ℤ) (n : ℕ) : ℤ := ∑ k ∈ Finset.range (2 ^ n), a k

/-- The linear functional with `a(2^M (2k+1)) = E m M (fun l => a(2^l k))` for `k ≥ 1`. -/
def E (m : ℤ) : ℕ → (ℕ → ℤ) → ℤ
  | 0, φ => m * φ 0
  | M + 1, φ => E m M φ + φ (M + 1) + E m M (fun l => φ (l + 1))

lemma E_zero (m : ℤ) (φ : ℕ → ℤ) : E m 0 φ = m * φ 0 := rfl

lemma E_succ (m : ℤ) (M : ℕ) (φ : ℕ → ℤ) :
    E m (M + 1) φ = E m M φ + φ (M + 1) + E m M (fun l => φ (l + 1)) := rfl

lemma E_add (m : ℤ) : ∀ (M : ℕ) (φ ψ : ℕ → ℤ),
    E m M (fun l => φ l + ψ l) = E m M φ + E m M ψ := by
  intro M
  induction M with
  | zero =>
    intro φ ψ
    rw [E_zero, E_zero, E_zero]
    ring
  | succ M ih =>
    intro φ ψ
    have h2 : E m M (fun l => φ (l + 1) + ψ (l + 1)) =
        E m M (fun l => φ (l + 1)) + E m M (fun l => ψ (l + 1)) :=
      ih (fun l => φ (l + 1)) (fun l => ψ (l + 1))
    rw [E_succ, E_succ, E_succ, ih φ ψ, h2]
    ring

lemma E_sub (m : ℤ) : ∀ (M : ℕ) (φ ψ : ℕ → ℤ),
    E m M (fun l => φ l - ψ l) = E m M φ - E m M ψ := by
  intro M
  induction M with
  | zero =>
    intro φ ψ
    rw [E_zero, E_zero, E_zero]
    ring
  | succ M ih =>
    intro φ ψ
    have h2 : E m M (fun l => φ (l + 1) - ψ (l + 1)) =
        E m M (fun l => φ (l + 1)) - E m M (fun l => ψ (l + 1)) :=
      ih (fun l => φ (l + 1)) (fun l => ψ (l + 1))
    rw [E_succ, E_succ, E_succ, ih φ ψ, h2]
    ring

lemma E_smul (m : ℤ) : ∀ (M : ℕ) (c : ℤ) (φ : ℕ → ℤ),
    E m M (fun l => c * φ l) = c * E m M φ := by
  intro M
  induction M with
  | zero =>
    intro c φ
    rw [E_zero, E_zero]
    ring
  | succ M ih =>
    intro c φ
    have h2 : E m M (fun l => c * φ (l + 1)) = c * E m M (fun l => φ (l + 1)) :=
      ih c (fun l => φ (l + 1))
    rw [E_succ, E_succ, ih c φ, h2]
    ring

lemma E_sum (m : ℤ) (M : ℕ) (F : ℕ → ℕ → ℤ) (n : ℕ) :
    E m M (fun l => ∑ i ∈ range n, F i l) = ∑ i ∈ range n, E m M (F i) := by
  induction n with
  | zero =>
    simp only [range_zero, sum_empty]
    have h := E_smul m M 0 (fun _ => 0)
    simpa using h
  | succ n ih =>
    simp only [sum_range_succ]
    rw [E_add m M (fun l => ∑ i ∈ range n, F i l) (F n), ih]

/-- The value of `E` on a geometric sequence. -/
lemma E_pow (m x : ℤ) : ∀ M : ℕ,
    E m M (fun l => x ^ l) = (m + x) * (1 + x) ^ M - x ^ (M + 1) := by
  intro M
  induction M with
  | zero =>
    rw [E_zero]
    ring
  | succ M ih =>
    have e : (fun l : ℕ => x ^ (l + 1)) = (fun l : ℕ => x * x ^ l) := by
      funext l
      ring
    rw [E_succ, e, E_smul m M x (fun l => x ^ l), ih]
    ring

lemma E_one (m : ℤ) (M : ℕ) : E m M (fun _ => 1) = (m + 1) * 2 ^ M - 1 := by
  have h := E_pow m 1 M
  simp only [one_pow] at h
  rw [h]
  norm_num

/-- The value of `E` on a combination of geometric sequences. -/
lemma E_comb (m : ℤ) (M n : ℕ) (A B x : ℤ) (w y : ℕ → ℤ) :
    E m M (fun l => A * x ^ l - B * (∑ i ∈ range n, w i * y i ^ l) - 1) =
      A * ((m + x) * (1 + x) ^ M - x ^ (M + 1)) -
        B * (∑ i ∈ range n, w i * ((m + y i) * (1 + y i) ^ M - y i ^ (M + 1))) -
        ((m + 1) * 2 ^ M - 1) := by
  have hs : ∀ i ∈ range n, E m M (fun l => w i * y i ^ l) =
      w i * ((m + y i) * (1 + y i) ^ M - y i ^ (M + 1)) := by
    intro i _
    rw [E_smul m M (w i) (fun l => y i ^ l), E_pow]
  rw [E_sub m M (fun l => A * x ^ l - B * (∑ i ∈ range n, w i * y i ^ l)) (fun _ => 1),
    E_sub m M (fun l => A * x ^ l) (fun l => B * (∑ i ∈ range n, w i * y i ^ l)),
    E_smul m M A (fun l => x ^ l),
    E_smul m M B (fun l => ∑ i ∈ range n, w i * y i ^ l),
    E_sum m M (fun i l => w i * y i ^ l) n, sum_congr rfl hs, E_pow, E_one]

lemma f_pow_mul_odd (M k : ℕ) : f (2 ^ M * (2 * k + 1)) = M := by
  unfold f
  have hne1 : (2 : ℕ) ^ M ≠ 0 := by positivity
  have hne2 : 2 * k + 1 ≠ 0 := by omega
  have h1 : padicValNat 2 (2 ^ M) = M := padicValNat.prime_pow M
  have h2 : padicValNat 2 (2 * k + 1) = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
  rw [padicValNat.mul hne1 hne2, h1, h2, Nat.add_zero]

lemma f_pow (M : ℕ) : f (2 ^ M) = M := by
  unfold f
  exact padicValNat.prime_pow M

/-- Step 1: `a(2^M (2k+1)) = E_M(l -> a(2^l k))` for `k ≥ 1`. -/
lemma a_pow_mul_odd (m : ℕ) (a : ℕ → ℤ)
    (he : ∀ n : ℕ, 1 ≤ n → a (2 * n) = a n + a (n - 2 ^ f n) + a (2 * n - 2 ^ f n))
    (ho : ∀ n : ℕ, 1 ≤ n → a (2 * n + 1) = (m : ℤ) * a n) :
    ∀ M k : ℕ, 1 ≤ k →
      a (2 ^ M * (2 * k + 1)) = E (m : ℤ) M (fun l => a (2 ^ l * k)) := by
  intro M
  induction M with
  | zero =>
    intro k hk
    rw [E_zero, pow_zero, one_mul, one_mul, ho k hk]
  | succ M ih =>
    intro k hk
    have hpos : 1 ≤ 2 ^ M * (2 * k + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have h := he (2 ^ M * (2 * k + 1)) hpos
    have e0 : 2 * (2 ^ M * (2 * k + 1)) = 2 ^ (M + 1) * (2 * k + 1) := by ring
    have e1 : 2 ^ M * (2 * k + 1) - 2 ^ M = 2 ^ (M + 1) * k :=
      Nat.sub_eq_of_eq_add (by ring)
    have e2 : 2 ^ (M + 1) * (2 * k + 1) - 2 ^ M = 2 ^ M * (2 * (2 * k) + 1) :=
      Nat.sub_eq_of_eq_add (by ring)
    have e3 : (fun l => a (2 ^ l * (2 * k))) = (fun l => a (2 ^ (l + 1) * k)) := by
      funext l
      congr 1
      ring
    rw [f_pow_mul_odd, e0, e1, e2, ih k hk, ih (2 * k) (by omega), e3] at h
    rw [h, E_succ]

/-- Step 1 for `k = 0`: `a(2^M) = 2^(M+1) - 1`. -/
lemma a_pow (a : ℕ → ℤ) (h0 : a 0 = 1) (h1 : a 1 = 1)
    (he : ∀ n : ℕ, 1 ≤ n → a (2 * n) = a n + a (n - 2 ^ f n) + a (2 * n - 2 ^ f n)) :
    ∀ M : ℕ, a (2 ^ M) = 2 ^ (M + 1) - 1 := by
  intro M
  induction M with
  | zero =>
    rw [pow_zero, h1]
    norm_num
  | succ M ih =>
    have h := he (2 ^ M) Nat.one_le_two_pow
    have e0 : 2 * 2 ^ M = 2 ^ (M + 1) := by ring
    have e1 : 2 ^ (M + 1) - 2 ^ M = 2 ^ M := Nat.sub_eq_of_eq_add (by ring)
    rw [f_pow, e0, Nat.sub_self, e1, ih, h0] at h
    rw [h]
    ring

lemma sum_range_two_mul (F : ℕ → ℤ) (K : ℕ) :
    ∑ M ∈ range (2 * K), F M = ∑ N ∈ range K, (F (2 * N) + F (2 * N + 1)) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [show 2 * (K + 1) = 2 * K + 1 + 1 from by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ]
    ring

/-- `S a j n` is the sum of `a(2^j N)` over `N < 2^n`. -/
def S (a : ℕ → ℤ) (j n : ℕ) : ℤ := ∑ N ∈ range (2 ^ n), a (2 ^ j * N)

/-- The sum of `a` over the odd multiples `2^j (2N+1)`, `N < K`, of `2^j`. -/
lemma odd_sum (m : ℕ) (a : ℕ → ℤ) (h0 : a 0 = 1)
    (hodd : ∀ M k : ℕ, 1 ≤ k →
      a (2 ^ M * (2 * k + 1)) = E (m : ℤ) M (fun l => a (2 ^ l * k)))
    (hpow : ∀ M : ℕ, a (2 ^ M) = 2 ^ (M + 1) - 1) (j K : ℕ) (hK : 1 ≤ K) :
    ∑ N ∈ range K, a (2 ^ j * (2 * N + 1)) =
      (2 ^ (j + 1) - 1) + E (m : ℤ) j (fun l => ∑ N ∈ range K, a (2 ^ l * N) - 1) := by
  obtain ⟨K, rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
  have e : (fun l => ∑ N ∈ range (K + 1), a (2 ^ l * N) - 1) =
      (fun l => ∑ N ∈ range K, a (2 ^ l * (N + 1))) := by
    funext l
    rw [sum_range_succ', Nat.mul_zero, h0]
    ring
  have hterm : ∀ N ∈ range K, a (2 ^ j * (2 * (N + 1) + 1)) =
      E (m : ℤ) j (fun l => a (2 ^ l * (N + 1))) := by
    intro N _
    exact hodd j (N + 1) (by omega)
  rw [e, E_sum (m : ℤ) j (fun N l => a (2 ^ l * (N + 1))) K, sum_range_succ',
    show 2 ^ j * (2 * 0 + 1) = 2 ^ j from by ring, hpow j, sum_congr rfl hterm]
  ring

/-- Step 2. -/
lemma S_succ (m : ℕ) (a : ℕ → ℤ) (h0 : a 0 = 1)
    (hodd : ∀ M k : ℕ, 1 ≤ k →
      a (2 ^ M * (2 * k + 1)) = E (m : ℤ) M (fun l => a (2 ^ l * k)))
    (hpow : ∀ M : ℕ, a (2 ^ M) = 2 ^ (M + 1) - 1) (j n : ℕ) :
    S a j (n + 1) =
      S a (j + 1) n + (2 ^ (j + 1) - 1) + E (m : ℤ) j (fun l => S a l n - 1) := by
  have e : ∀ N ∈ range (2 ^ n), a (2 ^ j * (2 * N)) = a (2 ^ (j + 1) * N) := by
    intro N _
    congr 1
    ring
  unfold S
  rw [show (2 : ℕ) ^ (n + 1) = 2 * 2 ^ n from by ring, sum_range_two_mul, sum_add_distrib,
    odd_sum m a h0 hodd hpow j (2 ^ n) Nat.one_le_two_pow, sum_congr rfl e]
  ring

/-- `gam m n = (m+1)(m+2)...(m+n)`. -/
def gam (m : ℤ) (n : ℕ) : ℤ := ∏ u ∈ range n, (m + (u : ℤ) + 1)

/-- `mu m i = (m+2)(m+3)...(m+i+1)`. -/
def mu (m : ℤ) (i : ℕ) : ℤ := ∏ t ∈ range i, (m + (t : ℤ) + 2)

lemma gam_zero (m : ℤ) : gam m 0 = 1 := by
  unfold gam
  rw [range_zero, prod_empty]

lemma gam_succ (m : ℤ) (n : ℕ) : gam m (n + 1) = gam m n * (m + (n : ℤ) + 1) := by
  unfold gam
  rw [prod_range_succ]

lemma mu_zero (m : ℤ) : mu m 0 = 1 := by
  unfold mu
  rw [range_zero, prod_empty]

lemma mu_succ (m : ℤ) (i : ℕ) : mu m (i + 1) = mu m i * (m + (i : ℤ) + 2) := by
  unfold mu
  rw [prod_range_succ]

/-- Step 3. -/
lemma S_formula (m : ℕ) (a : ℕ → ℤ) (h0 : a 0 = 1)
    (hodd : ∀ M k : ℕ, 1 ≤ k →
      a (2 ^ M * (2 * k + 1)) = E (m : ℤ) M (fun l => a (2 ^ l * k)))
    (hpow : ∀ M : ℕ, a (2 ^ M) = 2 ^ (M + 1) - 1) :
    ∀ n j : ℕ, S a j n = gam (m : ℤ) n * ((n : ℤ) + 1) ^ j -
      ((m : ℤ) - 1) * (∑ i ∈ range n, mu (m : ℤ) i * ((i : ℤ) + 2) ^ j) := by
  intro n
  induction n with
  | zero =>
    intro j
    unfold S
    rw [gam_zero]
    simp [h0]
  | succ n ih =>
    intro j
    have e : (fun l => S a l n - 1) = (fun l => gam (m : ℤ) n * ((n : ℤ) + 1) ^ l -
        ((m : ℤ) - 1) * (∑ i ∈ range n, mu (m : ℤ) i * ((i : ℤ) + 2) ^ l) - 1) := by
      funext l
      rw [ih l]
    have hsplit : ∑ i ∈ range n, mu (m : ℤ) i *
        (((m : ℤ) + ((i : ℤ) + 2)) * (1 + ((i : ℤ) + 2)) ^ j - ((i : ℤ) + 2) ^ (j + 1)) =
        ∑ i ∈ range n, mu (m : ℤ) (i + 1) * (((i + 1 : ℕ) : ℤ) + 2) ^ j -
          ∑ i ∈ range n, mu (m : ℤ) i * ((i : ℤ) + 2) ^ (j + 1) := by
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      rw [mu_succ]
      push_cast
      ring
    rw [S_succ m a h0 hodd hpow j n, ih (j + 1), e,
      E_comb (m : ℤ) j n (gam (m : ℤ) n) ((m : ℤ) - 1) ((n : ℤ) + 1)
        (fun i => mu (m : ℤ) i) (fun i => (i : ℤ) + 2), hsplit, gam_succ,
      sum_range_succ' (fun i => mu (m : ℤ) i * ((i : ℤ) + 2) ^ j) n, mu_zero]
    generalize ∑ i ∈ range n, mu (m : ℤ) (i + 1) * (((i + 1 : ℕ) : ℤ) + 2) ^ j = B
    generalize ∑ i ∈ range n, mu (m : ℤ) i * ((i : ℤ) + 2) ^ (j + 1) = A
    push_cast
    ring

lemma g_succ (n : ℕ) : g (n + 1) = g n + n.factorial := by
  unfold g
  rw [sum_range_succ]

lemma mu_fact (m i : ℕ) :
    mu (m : ℤ) i * ((m + 1).factorial : ℤ) = ((m + i + 1).factorial : ℤ) := by
  induction i with
  | zero => simp [mu_zero]
  | succ i ih =>
    have e : ((m + (i + 1) + 1).factorial : ℤ) =
        ((m : ℤ) + (i : ℤ) + 2) * ((m + i + 1).factorial : ℤ) := by
      rw [show m + (i + 1) + 1 = (m + i + 1) + 1 from by ring, Nat.factorial_succ (m + i + 1)]
      push_cast
      ring
    rw [mu_succ, e]
    linear_combination ((m : ℤ) + (i : ℤ) + 2) * ih

lemma sum_mu (m N : ℕ) : (∑ i ∈ range N, mu (m : ℤ) i) * ((m + 1).factorial : ℤ) =
    (g (m + N + 1) : ℤ) - (g (m + 1) : ℤ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, add_mul, ih, mu_fact,
      show m + (N + 1) + 1 = (m + N + 1) + 1 from by ring, g_succ (m + N + 1)]
    push_cast
    ring

/-- Step 4 without denominators. -/
lemma key (m : ℕ) (a : ℕ → ℤ) (h0 : a 0 = 1)
    (hodd : ∀ M k : ℕ, 1 ≤ k →
      a (2 ^ M * (2 * k + 1)) = E (m : ℤ) M (fun l => a (2 ^ l * k)))
    (hpow : ∀ M : ℕ, a (2 ^ M) = 2 ^ (M + 1) - 1) (N k : ℕ) (hk : N + m = k + 1) :
    (sZ a (N + 1) - ((N : ℤ) + 1 + (m : ℤ)) * sZ a N) *
        (((m : ℤ) + 3) * ((m + 1).factorial : ℤ)) =
      (((m : ℤ) + 1) ^ 2 - 4) *
        (((N : ℤ) + 1 + (m : ℤ) - 1) * ((g k : ℤ) - (g (m + 1) : ℤ))) := by
  have hs : ∀ n : ℕ, sZ a n =
      gam (m : ℤ) n - ((m : ℤ) - 1) * (∑ i ∈ range n, mu (m : ℤ) i) := by
    intro n
    have h := S_formula m a h0 hodd hpow n 0
    unfold S at h
    unfold sZ
    simpa using h
  have h1 := hs (N + 1)
  have h2 := hs N
  rw [gam_succ, sum_range_succ] at h1
  have hT := sum_mu m N
  have hU := mu_fact m N
  rw [show m + N + 1 = k + 1 + 1 from by omega, g_succ (k + 1), g_succ k,
    Nat.factorial_succ k] at hT
  rw [show m + N + 1 = k + 1 + 1 from by omega, Nat.factorial_succ (k + 1),
    Nat.factorial_succ k] at hU
  push_cast at hT hU
  have hkz : (N : ℤ) + (m : ℤ) = (k : ℤ) + 1 := by exact_mod_cast hk
  linear_combination ((m : ℤ) + 3) * ((m + 1).factorial : ℤ) * h1 -
    ((N : ℤ) + 1 + (m : ℤ)) * ((m : ℤ) + 3) * ((m + 1).factorial : ℤ) * h2 +
    ((m : ℤ) - 1) * ((m : ℤ) + 3) * ((N : ℤ) + (m : ℤ)) * hT -
    ((m : ℤ) - 1) * ((m : ℤ) + 3) * hU +
    ((m : ℤ) - 1) * ((m : ℤ) + 3) * ((k : ℤ) + 2) * (k.factorial : ℤ) * hkz

/-- Steps 1 to 4: the recurrence for the block sums of any integer sequence with `a(0) = a(1) = 1`
that satisfies the two recurrences of the question. -/
theorem general : ∀ (m : ℕ) (a : ℕ → ℤ), 2 ≤ m →
    a 0 = 1 → a 1 = 1 →
    (∀ n : ℕ, 1 ≤ n → a (2 * n) = a n + a (n - 2 ^ f n) + a (2 * n - 2 ^ f n)) →
    (∀ n : ℕ, 1 ≤ n → a (2 * n + 1) = (m : ℤ) * a n) →
    sZ a 0 = 1 ∧
    ∀ n : ℕ, 1 ≤ n →
      (sZ a n : ℚ) = ((n : ℚ) + (m : ℚ)) * (sZ a (n - 1) : ℚ) +
        (((m : ℚ) + 1) ^ 2 - 4) *
          ((((n : ℚ) + (m : ℚ) - 1) * ((g (n + m - 2) : ℚ) - (g (m + 1) : ℚ))) /
            (((m : ℚ) + 3) * ((m + 1).factorial : ℚ))) := by
  intro m a hm h0 h1 he ho
  have hodd := a_pow_mul_odd m a he ho
  have hpow := a_pow a h0 h1 he
  refine ⟨?_, ?_⟩
  · unfold sZ
    simp [h0]
  · intro n hn
    obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
    obtain ⟨k, hk⟩ : ∃ k, N + m = k + 1 := ⟨N + m - 1, by omega⟩
    have hkey := key m a h0 hodd hpow N k hk
    have hkeyq : ((sZ a (N + 1) : ℚ) - ((N : ℚ) + 1 + (m : ℚ)) * (sZ a N : ℚ)) *
        (((m : ℚ) + 3) * ((m + 1).factorial : ℚ)) =
        (((m : ℚ) + 1) ^ 2 - 4) *
          (((N : ℚ) + 1 + (m : ℚ) - 1) * ((g k : ℚ) - (g (m + 1) : ℚ))) := by
      exact_mod_cast hkey
    have hD : (((m : ℚ) + 3) * ((m + 1).factorial : ℚ)) ≠ 0 := by positivity
    have hdiv : (sZ a (N + 1) : ℚ) - ((N : ℚ) + 1 + (m : ℚ)) * (sZ a N : ℚ) =
        (((m : ℚ) + 1) ^ 2 - 4) *
          (((N : ℚ) + 1 + (m : ℚ) - 1) * ((g k : ℚ) - (g (m + 1) : ℚ))) /
          (((m : ℚ) + 3) * ((m + 1).factorial : ℚ)) := by
      rw [eq_div_iff hD]
      exact hkeyq
    rw [Nat.add_sub_cancel, show N + 1 + m - 2 = k from by omega, ← mul_div_assoc]
    push_cast
    linear_combination hdiv

lemma table_length (m : ℕ) : ∀ N : ℕ, (table m N).length = N := by
  intro N
  induction N with
  | zero => rfl
  | succ N ih => simp [table, ih]

/-- The value computed from the table of length `k` is `a(k)`. -/
lemma a_eq_step (m k : ℕ) : a m k = step m k (table m k) := by
  unfold a
  rw [table, List.getD_append_right _ _ _ _ (le_of_eq (table_length m k)), table_length,
    Nat.sub_self]
  rfl

/-- The table of length `N` lists `a(0), ..., a(N-1)`. -/
lemma table_getD (m : ℕ) : ∀ N k : ℕ, k < N → (table m N).getD k 0 = a m k := by
  intro N
  induction N with
  | zero => intro k hk; omega
  | succ N ih =>
    intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h | h
    · rw [table, List.getD_append _ _ _ _ (by rw [table_length]; exact h)]
      exact ih k h
    · subst h
      rfl

lemma a_zero (m : ℕ) : a m 0 = 1 := by
  rw [a_eq_step]
  simp [step]

lemma a_one (m : ℕ) : a m 1 = 1 := by
  rw [a_eq_step]
  simp [step]

lemma a_odd (m n : ℕ) (hn : 1 ≤ n) : a m (2 * n + 1) = m * a m n := by
  rw [a_eq_step]
  unfold step
  rw [if_neg (by omega), if_pos (by omega), show (2 * n + 1) / 2 = n from by omega,
    table_getD m (2 * n + 1) n (by omega)]

lemma a_even (m n : ℕ) (hn : 1 ≤ n) :
    a m (2 * n) = a m n + a m (n - 2 ^ f n) + a m (2 * n - 2 ^ f n) := by
  have hpos : 0 < 2 ^ f n := by positivity
  rw [a_eq_step]
  unfold step
  rw [if_neg (by omega), if_neg (by omega)]
  simp only
  rw [show 2 * n / 2 = n from by omega, table_getD m (2 * n) n (by omega)]
  unfold f at hpos ⊢
  rw [table_getD m (2 * n) _ (by omega), table_getD m (2 * n) _ (by omega)]

end OMA.S_mo_407530

open OMA.S_mo_407530 Finset in
theorem OMA.solution : type_of% @OMA.S_mo_407530.main := by
  intro m hm
  have H := general m (fun k => (a m k : ℤ)) hm
    (by simp [a_zero]) (by simp [a_one])
    (by
      intro n hn
      show ((a m (2 * n) : ℕ) : ℤ) = _
      rw [a_even m n hn]
      push_cast
      rfl)
    (by
      intro n hn
      show ((a m (2 * n + 1) : ℕ) : ℤ) = _
      rw [a_odd m n hn]
      push_cast
      rfl)
  have hs : ∀ n : ℕ, sZ (fun k => (a m k : ℤ)) n = ((s n m : ℕ) : ℤ) := by
    intro n
    simp [sZ, s]
  refine ⟨?_, ?_⟩
  · have h0 := H.1
    rw [hs] at h0
    exact_mod_cast h0
  · intro n hn
    have h := H.2 n hn
    rw [hs, hs] at h
    rw [mul_div_assoc]
    exact_mod_cast h
