import OMAStatements.S_oeis_a391251
import Mathlib.Data.Nat.EvenOddRec

/-!
For an odd index k, evaluating at 2 forces the only possible square witness
to be k². Its linear coefficient must then be twice the linear coefficient
of B k. That coefficient counts changes of bit in the binary expansion of
k/2, starting with a leading zero. Repeated base-64 digits give this count
for every parameter in the four additional square families of K. Dilcher
and H. Tomkins, Square Classes and Divisibility Properties of Stern
Polynomials, Integers 18 (2018), Theorems 4.2–4.4. Their sporadic indices
227 and 349 also fail. The only odd self-square indices in the four families
are 3, 7, and 27. No classification of other indices is assumed in this
calculation.

H1 asks whether these known families, the two sporadics, and the Mersenne
family cover every odd self-square index. H2 is the remaining arithmetic
question about palindromic odd powers of Mersenne numbers.
-/

namespace OMA.R_oeis_a391251_R3

open OMA.S_oeis_a391251 Polynomial

/-- Every odd self-square index belongs to a known Stern square family.
This requires containment only for the self-square identity. -/
def H1 : Prop := ∀ k : ℕ, Odd k → B (k^2) = B k ^ 2 →
  (∃ d : ℕ, k = 2 ^ (d+1) - 1) ∨ k=227 ∨ k=349 ∨
    ∃ t : ℕ, let z : ℤ := 8^t
             let s : ℤ := (-1)^t
             3*(k : ℤ) = z-s ∨ 3*(k : ℤ) = 10*z-s ∨
               3*(k : ℤ) = (z+s)*(4*z-s) ∨ 3*(k : ℤ) = (2*z+s)*(8*z-s)

/-- Classify palindromic odd powers above the leading-digit bound. -/
def H2 : Prop := ∀ n e : ℕ, 2 ≤ n → 2 ≤ e →
  2^n < 2*(2*e-1) → IsBinPal ((2^n-1)^(2*e-1)) →
  (2^n-1)^(2*e-1) = 27 ∨ ∃ d : ℕ, (2^n-1)^(2*e-1) = 2^(d+1)-1

section

private theorem sternEven (n : ℕ) : B (2 * n) = X * B n := by
  cases n with
  | zero => simp [B]
  | succ n =>
    rw [show 2 * (n + 1) = 2 * n + 2 by omega, B]
    simp [show 2 * n + 2 = 2 * (n + 1) by omega]

private theorem sternOdd (n : ℕ) : B (2 * n + 1) = B n + B (n + 1) := by
  cases n with
  | zero => simp [B]
  | succ n =>
    rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega, B]
    simp only [show ¬ ((2 * n + 1 + 2) % 2 = 0) by omega, if_false,
      show (2 * n + 1 + 2) / 2 = n + 1 by omega]

private theorem index_eval_and_constant (n : ℕ) :
    (B n).eval 2 = (n : ℤ) ∧ (B n).coeff 0 = (n % 2 : ℕ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | j
    · simp [B]
    · simp [B]
    · let a := (j + 2) / 2
      have ha : a < j + 2 := by dsimp [a]; omega
      by_cases hp : (j + 2) % 2 = 0
      · have he : j + 2 = 2 * a := by dsimp [a]; omega
        rw [he, sternEven]
        simp [(ih a ha).1]
      · have hb : a + 1 < j + 2 := by dsimp [a]; omega
        have he : j + 2 = 2 * a + 1 := by dsimp [a]; omega
        rw [he, sternOdd]
        simp only [eval_add, (ih a ha).1, (ih (a + 1) hb).1, coeff_add,
          (ih a ha).2, (ih (a + 1) hb).2]
        push_cast
        constructor <;> omega

/-- Appending a bit to the prefix of an odd index adds one precisely when the bit changes. -/
private theorem coeff_bit (n b : ℕ) (hb : b < 2) :
    (B (2 * (2*n+b) + 1)).coeff 1 =
      (B (2*n+1)).coeff 1 + ((n+b)%2 : ℕ) := by
  rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
  · simp only [Nat.add_zero]
    rw [sternOdd (2*n), sternEven, coeff_add, show (1 : ℕ) = 0 + 1 by rfl,
      coeff_X_mul, (index_eval_and_constant n).2]
    ring
  · rw [sternOdd (2*n+1), show 2*n+1+1 = 2*(n+1) by omega, sternEven,
      coeff_add, show (1 : ℕ) = 0 + 1 by rfl, coeff_X_mul, (index_eval_and_constant (n+1)).2]

private theorem member_square {k : ℕ} (mem : InSeq k) : B (k^2) = B k ^ 2 := by
  obtain ⟨_,m,hm⟩ := mem
  have hv := congrArg (Polynomial.eval (2 : ℤ)) hm
  simp only [eval_pow, (index_eval_and_constant m).1, (index_eval_and_constant k).1] at hv
  have idx : m=k^2 := by exact_mod_cast hv
  simpa [idx] using hm

private theorem square_coeff {k : ℕ} (odd : k % 2 = 1) (member : InSeq k) :
    (B (k^2)).coeff 1 = 2 * (B k).coeff 1 := by
  rw [member_square member, pow_two, mul_coeff_one, (index_eval_and_constant k).2, odd]
  push_cast
  ring

/-- Dropping a base-two prefix preserves the change count of a suffix when the boundary bits agree. -/
private theorem same_suffix (f : ℕ → ℤ)
    (bit : ∀ n b, b < 2 → f (2*n+b) = f n + ((n+b)%2 : ℕ))
    (w : ℕ) (p q r : ℕ) (pq : p % 2 = q % 2) (hr : r < 2^w) :
    f (2^w*p+r) - f p = f (2^w*q+r) - f q := by
  induction w generalizing r with
  | zero =>
    have : r = 0 := by simpa using hr
    simp [this]
  | succ w ih =>
    let b := r % 2
    let a := r / 2
    have hbit : b < 2 := by dsimp [b]; omega
    have ha : a < 2^w := by dsimp [a]; rw [pow_succ] at hr; omega
    have H := ih a ha
    have eqn (v : ℕ) : 2^(w+1)*v+r = 2*(2^w*v+a)+b := by
      have : r = 2*a+b := by dsimp [a,b]; omega
      rw [pow_succ, this]; ring
    have hpar : (2^w*p+a+b)%2 = (2^w*q+a+b)%2 := by
      have hmul : 2^w*p%2 = 2^w*q%2 := by
        rw [Nat.mul_mod (2^w) p 2, pq, ← Nat.mul_mod]
      omega
    rw [eqn p, eqn q, bit _ _ hbit, bit _ _ hbit, hpar]
    omega

/-- A short binary recursion evaluates the finite boundary correction in a block of bits. -/
private theorem numeric_score (f : ℕ → ℤ) (zero : f 0 = 0)
    (bit : ∀ n b, b < 2 → f (2*n+b) = f n + ((n+b)%2 : ℕ)) (n : ℕ) :
    f n = Nat.evenOddRec (P := fun _ => ℤ) 0
      (fun m z => z + (m%2 : ℕ)) (fun m z => z + ((m+1)%2 : ℕ)) n := by
  induction n using Nat.evenOddRec with
  | h0 => simpa using zero
  | h_even n ih =>
    have h := bit n 0 (by decide)
    simpa [Nat.evenOddRec_even, ih] using h
  | h_odd n ih =>
    have h := bit n 1 (by decide)
    simpa [Nat.evenOddRec_odd, ih] using h


/-- Read a six-bit digit, or an arbitrary positive number of copies of that digit.
The integer u satisfies 63*u + 1 = 64^j. Appending j further copies of d to
a prefix p therefore gives p*(63*u+1) + d*u. -/
private theorem block_rules (f g : ℕ → ℤ) (zero : f 0 = 0)
    (bit : ∀ n b, b < 2 → f (2*n+b) = f n + ((n+b)%2 : ℕ))
    (values : ∀ n, f n = g n) (j : ℕ) :
    ∃ u : ℕ, 64^j = 63*u+1 ∧
      (∀ {p b : ℕ} {s : ℤ} (d : Fin 64) (c : ℤ), p%2=b ∧ f p=s →
        g (64*b+d) - b = c →
        (64*p+d)%2 = d.val%2 ∧ f (64*p+d) = s+c) ∧
      (∀ {p b : ℕ} {s : ℤ} (d : Fin 64) (c h : ℤ), p%2=b ∧ f p=s →
        g (64*b+d) - b = c → g (64*(d.val%2)+d) - (d.val%2 : ℕ) = h →
        ((64*p+d)*(63*u+1)+d*u)%2 = d.val%2 ∧
          f ((64*p+d)*(63*u+1)+d*u) = s+c+(j : ℤ)*h) := by
  have once {p b : ℕ} {s : ℤ} (d : Fin 64) (c : ℤ)
      (prev : p%2=b ∧ f p=s) (cost : g (64*b+d)-b=c) :
      (64*p+d)%2=d.val%2 ∧ f (64*p+d)=s+c := by
    obtain ⟨hp, hs⟩ := prev
    have h := same_suffix f bit 6 p b d (by omega) (by exact d.isLt)
    norm_num only [Nat.reducePow] at h
    have fb : f b = (b : ℤ) := by
      rcases (by omega : b=0 ∨ b=1) with rfl | rfl
      · simpa using zero
      · have := bit 0 1 (by decide)
        simpa [zero] using this
    rw [fb, values (64*b+d)] at h
    exact ⟨by omega, by omega⟩
  have many (t : ℕ) : ∃ u : ℕ, 64^t=63*u+1 ∧
      ∀ {p : ℕ} {s : ℤ} (d : Fin 64) (h : ℤ),
        p%2=d.val%2 ∧ f p=s → g (64*(d.val%2)+d)-(d.val%2 : ℕ)=h →
        (p*(63*u+1)+d*u)%2=d.val%2 ∧
          f (p*(63*u+1)+d*u)=s+(t : ℤ)*h := by
    induction t with
    | zero =>
      refine ⟨0, by decide, ?_⟩
      intro p s d h prev _
      simpa using prev
    | succ t ih =>
      obtain ⟨u, hu, step⟩ := ih
      refine ⟨64*u+1, by rw [pow_succ, hu]; ring, ?_⟩
      intro p s d h prev hc
      have next := once d h (step d h prev hc) hc
      rw [show p * (63 * (64*u+1) + 1) + d * (64*u+1) =
        64*(p*(63*u+1)+d*u)+d by ring]
      refine ⟨next.1, ?_⟩
      rw [next.2, Nat.cast_succ]; ring
  obtain ⟨u, hu, repeatDigit⟩ := many j
  refine ⟨u, hu, once, ?_⟩
  intro p b s d c h prev hc hh
  exact repeatDigit d h (once d c prev hc) hh

private theorem reject_words {f : ℕ → ℤ}
    (interpret : ∀ n, f n = (B (2*n+1)).coeff 1)
    {k v w b₁ b₂ : ℕ} {c₁ c₂ : ℤ}
    (left : v%2=b₁ ∧ f v=c₁) (right : w%2=b₂ ∧ f w=c₂)
    (root : k=2*v+1) (square : (2*v+1)^2=2*w+1) (gap : c₂ ≠ 2*c₁) :
    ¬ InSeq k := by
  rintro mem
  have odd : k%2=1 := by omega
  have h := square_coeff odd mem
  rw [root, square, ← interpret w, ← interpret v, left.2, right.2] at h
  exact gap h

/- For parameters 2*j+4 and 2*j+5 the first coefficient already rules out
all four additional square classes from Dilcher and Tomkins, Theorems 4.2–4.4.
The blocks below read the base-64 digits of k/2 and k²/2 from left to right.
The operation one appends one digit, and copies appends j+1 copies. -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem large_cases (k j : ℕ) (family :
    (let z : ℤ := 4096 * 64^j
     3*(k : ℤ) = z-1 ∨ 3*(k : ℤ) = 10*z-1 ∨
       3*(k : ℤ) = (z+1)*(4*z-1) ∨ 3*(k : ℤ) = (2*z+1)*(8*z-1)) ∨
    (let z : ℤ := 32768 * 64^j
     3*(k : ℤ) = z-(-1) ∨ 3*(k : ℤ) = 10*z-(-1) ∨
       3*(k : ℤ) = (z+(-1))*(4*z-(-1)) ∨ 3*(k : ℤ) = (2*z+(-1))*(8*z-(-1)))
    ) : ¬ InSeq k := by
  let f (n : ℕ) : ℤ := (B (2*n+1)).coeff 1
  let g : ℕ → ℤ := Nat.evenOddRec (P := fun _ => ℤ) 0
    (fun m z => z + (m%2 : ℕ)) (fun m z => z + ((m+1)%2 : ℕ))
  have zero : f 0=0 := by norm_num [f, B, Polynomial.coeff_one]
  have bit : ∀ n b, b<2 → f (2*n+b) = f n + ((n+b)%2 : ℕ) := coeff_bit
  obtain ⟨u, hu, one, copies⟩ := block_rules f g zero bit (numeric_score f zero bit) j
  have hz : (64 : ℤ)^j = 63*(u : ℤ)+1 := by exact_mod_cast hu
  dsimp only at family
  rw [hz] at family
  have start : (0 : ℕ)%2=0 ∧ f 0=0 := ⟨rfl, zero⟩
  have root {v : ℕ} (e : 3*(k : ℤ) = 3*(2*(v : ℤ)+1)) : k=2*v+1 := by
    exact_mod_cast (by linarith : (k : ℤ)=2*(v : ℤ)+1)
  rcases family with (hk | hk | hk | hk) | (hk | hk | hk | hk)
  · have a1 := one ⟨10, by decide⟩ 4 start (by decide)
    have a2 := copies ⟨42, by decide⟩ 6 6 a1 (by decide) (by decide)
    have b1 := one ⟨3, by decide⟩ 1 start (by decide)
    have b2 := copies ⟨35, by decide⟩ 2 2 b1 (by decide) (by decide)
    have b3 := one ⟨28, by decide⟩ 3 b2 (by decide)
    have b4 := copies ⟨28, by decide⟩ 2 2 b3 (by decide) (by decide)
    apply reject_words (f := f) (fun _ => rfl) a2 b4
    · apply root
      rw [hk]
      push_cast
      ring
    · ring
    · omega
  · have a1 := one ⟨1, by decide⟩ 1 start (by decide)
    have a2 := one ⟨42, by decide⟩ 5 a1 (by decide)
    have a3 := copies ⟨42, by decide⟩ 6 6 a2 (by decide) (by decide)
    have b1 := one ⟨5, by decide⟩ 3 start (by decide)
    have b2 := copies ⟨35, by decide⟩ 2 2 b1 (by decide) (by decide)
    have b3 := one ⟨34, by decide⟩ 3 b2 (by decide)
    have b4 := one ⟨28, by decide⟩ 2 b3 (by decide)
    have b5 := copies ⟨28, by decide⟩ 2 2 b4 (by decide) (by decide)
    apply reject_words (f := f) (fun _ => rfl) a3 b5
    · apply root
      rw [hk]
      push_cast
      ring
    · ring
    · omega
  · have a1 := copies ⟨42, by decide⟩ 6 6 start (by decide) (by decide)
    have a2 := one ⟨43, by decide⟩ 5 a1 (by decide)
    have a3 := one ⟨10, by decide⟩ 5 a2 (by decide)
    have a4 := copies ⟨42, by decide⟩ 6 6 a3 (by decide) (by decide)
    have b1 := copies ⟨56, by decide⟩ 2 2 start (by decide) (by decide)
    have b2 := one ⟨58, by decide⟩ 4 b1 (by decide)
    have b3 := one ⟨14, by decide⟩ 2 b2 (by decide)
    have b4 := copies ⟨14, by decide⟩ 2 2 b3 (by decide) (by decide)
    have b5 := one ⟨17, by decide⟩ 3 b4 (by decide)
    have b6 := copies ⟨49, by decide⟩ 2 2 b5 (by decide) (by decide)
    have b7 := one ⟨28, by decide⟩ 3 b6 (by decide)
    have b8 := copies ⟨28, by decide⟩ 2 2 b7 (by decide) (by decide)
    apply reject_words (f := f) (fun _ => rfl) a4 b8
    · apply root
      rw [hk]
      push_cast
      ring
    · ring
    · omega
  · have a1 := one ⟨2, by decide⟩ 2 start (by decide)
    have a2 := copies ⟨42, by decide⟩ 6 6 a1 (by decide) (by decide)
    have a3 := one ⟨43, by decide⟩ 5 a2 (by decide)
    have a4 := one ⟨42, by decide⟩ 5 a3 (by decide)
    have a5 := copies ⟨42, by decide⟩ 6 6 a4 (by decide) (by decide)
    have b1 := one ⟨14, by decide⟩ 2 start (by decide)
    have b2 := copies ⟨14, by decide⟩ 2 2 b1 (by decide) (by decide)
    have b3 := one ⟨24, by decide⟩ 2 b2 (by decide)
    have b4 := copies ⟨56, by decide⟩ 2 2 b3 (by decide) (by decide)
    have b5 := one ⟨57, by decide⟩ 3 b4 (by decide)
    have b6 := copies ⟨7, by decide⟩ 2 2 b5 (by decide) (by decide)
    have b7 := one ⟨6, by decide⟩ 3 b6 (by decide)
    have b8 := one ⟨28, by decide⟩ 2 b7 (by decide)
    have b9 := copies ⟨28, by decide⟩ 2 2 b8 (by decide) (by decide)
    apply reject_words (f := f) (fun _ => rfl) a5 b9
    · apply root
      rw [hk]
      push_cast
      ring
    · ring
    · omega
  · have a1 := one ⟨1, by decide⟩ 1 start (by decide)
    have a2 := one ⟨21, by decide⟩ 6 a1 (by decide)
    have a3 := copies ⟨21, by decide⟩ 6 6 a2 (by decide) (by decide)
    have b1 := one ⟨3, by decide⟩ 1 start (by decide)
    have b2 := copies ⟨35, by decide⟩ 2 2 b1 (by decide) (by decide)
    have b3 := one ⟨36, by decide⟩ 3 b2 (by decide)
    have b4 := one ⟨28, by decide⟩ 2 b3 (by decide)
    have b5 := copies ⟨28, by decide⟩ 2 2 b4 (by decide) (by decide)
    apply reject_words (f := f) (fun _ => rfl) a3 b5
    · apply root
      rw [hk]
      push_cast
      ring
    · ring
    · omega
  · have a1 := one ⟨13, by decide⟩ 3 start (by decide)
    have a2 := one ⟨21, by decide⟩ 6 a1 (by decide)
    have a3 := copies ⟨21, by decide⟩ 6 6 a2 (by decide) (by decide)
    have b1 := one ⟨5, by decide⟩ 3 start (by decide)
    have b2 := one ⟨35, by decide⟩ 2 b1 (by decide)
    have b3 := copies ⟨35, by decide⟩ 2 2 b2 (by decide) (by decide)
    have b4 := one ⟨44, by decide⟩ 3 b3 (by decide)
    have b5 := one ⟨28, by decide⟩ 2 b4 (by decide)
    have b6 := copies ⟨28, by decide⟩ 2 2 b5 (by decide) (by decide)
    apply reject_words (f := f) (fun _ => rfl) a3 b6
    · apply root
      rw [hk]
      push_cast
      ring
    · ring
    · omega
  · have a1 := one ⟨42, by decide⟩ 6 start (by decide)
    have a2 := copies ⟨42, by decide⟩ 6 6 a1 (by decide) (by decide)
    have a3 := one ⟨38, by decide⟩ 4 a2 (by decide)
    have a4 := one ⟨42, by decide⟩ 6 a3 (by decide)
    have a5 := copies ⟨42, by decide⟩ 6 6 a4 (by decide) (by decide)
    have b1 := one ⟨56, by decide⟩ 2 start (by decide)
    have b2 := copies ⟨56, by decide⟩ 2 2 b1 (by decide) (by decide)
    have b3 := one ⟨46, by decide⟩ 4 b2 (by decide)
    have b4 := one ⟨14, by decide⟩ 2 b3 (by decide)
    have b5 := copies ⟨14, by decide⟩ 2 2 b4 (by decide) (by decide)
    have b6 := one ⟨17, by decide⟩ 3 b5 (by decide)
    have b7 := copies ⟨49, by decide⟩ 2 2 b6 (by decide) (by decide)
    have b8 := one ⟨52, by decide⟩ 3 b7 (by decide)
    have b9 := one ⟨28, by decide⟩ 2 b8 (by decide)
    have b10 := copies ⟨28, by decide⟩ 2 2 b9 (by decide) (by decide)
    apply reject_words (f := f) (fun _ => rfl) a5 b10
    · apply root
      rw [hk]
      push_cast
      ring
    · ring
    · omega
  · have a1 := one ⟨2, by decide⟩ 2 start (by decide)
    have a2 := one ⟨42, by decide⟩ 6 a1 (by decide)
    have a3 := copies ⟨42, by decide⟩ 6 6 a2 (by decide) (by decide)
    have a4 := one ⟨34, by decide⟩ 4 a3 (by decide)
    have a5 := one ⟨42, by decide⟩ 6 a4 (by decide)
    have a6 := copies ⟨42, by decide⟩ 6 6 a5 (by decide) (by decide)
    have b1 := one ⟨14, by decide⟩ 2 start (by decide)
    have b2 := copies ⟨14, by decide⟩ 2 2 b1 (by decide) (by decide)
    have b3 := one ⟨12, by decide⟩ 2 b2 (by decide)
    have b4 := one ⟨56, by decide⟩ 2 b3 (by decide)
    have b5 := copies ⟨56, by decide⟩ 2 2 b4 (by decide) (by decide)
    have b6 := one ⟨57, by decide⟩ 3 b5 (by decide)
    have b7 := one ⟨7, by decide⟩ 2 b6 (by decide)
    have b8 := copies ⟨7, by decide⟩ 2 2 b7 (by decide) (by decide)
    have b9 := one ⟨12, by decide⟩ 3 b8 (by decide)
    have b10 := one ⟨28, by decide⟩ 2 b9 (by decide)
    have b11 := copies ⟨28, by decide⟩ 2 2 b10 (by decide) (by decide)
    apply reject_words (f := f) (fun _ => rfl) a6 b11
    · apply root
      rw [hk]
      push_cast
      ring
    · ring
    · omega

private theorem remaining_small (k : ℕ) (hk :
    k=21 ∨ k=213 ∨ k=5525 ∨ k=21973 ∨ k=171 ∨ k=1707 ∨
    k=349013 ∨ k=1397077 ∨ k=325 ∨ k=227 ∨ k=349) : ¬ InSeq k := by
  let f (n : ℕ) : ℤ := (B (2*n+1)).coeff 1
  let g : ℕ → ℤ := Nat.evenOddRec (P := fun _ => ℤ) 0
    (fun m z => z + (m%2 : ℕ)) (fun m z => z + ((m+1)%2 : ℕ))
  have zero : f 0=0 := by norm_num [f, B, Polynomial.coeff_one]
  have values (n : ℕ) : f n=g n := numeric_score f zero coeff_bit n
  have test (l : ℕ) (h1 : 2*(l/2)+1=l) (h2 : 2*(l^2/2)+1=l^2)
      (bad : g (l^2/2) ≠ 2*g (l/2)) : ¬ InSeq l := by
    intro member
    have e := square_coeff (k:=l) (by omega) member
    have cv (n : ℕ) (hn : 2*(n/2)+1=n) : (B n).coeff 1=g (n/2) := by
      calc (B n).coeff 1 = f (n/2) := by change (B n).coeff 1=(B (2*(n/2)+1)).coeff 1; rw [hn]
           _ = _ := values _
    rw [cv l h1, cv (l^2) h2] at e
    exact bad e
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact test _ (by decide) (by decide) (by decide)

private theorem reject77 : ¬ InSeq 77 := by
  let v (n : ℕ) : ℤ := (B n).eval 1
  have even (n : ℕ) : v (2*n) = v n := by simp [v, sternEven]
  have odd (n : ℕ) : v (2*n+1) = v n + v (n+1) := by simp [v, sternOdd]
  have checks : v 5929 = 225 ∧ v 77 = 17 := by
    simp only [show v 5929 = v 2964 + v 2965 from odd 2964,
      show v 2965 = v 1482 + v 1483 from odd 1482,
      show v 2964 = v 1482 from even 1482,
      show v 1483 = v 741 + v 742 from odd 741,
      show v 1482 = v 741 from even 741,
      show v 742 = v 371 from even 371,
      show v 741 = v 370 + v 371 from odd 370,
      show v 371 = v 185 + v 186 from odd 185,
      show v 370 = v 185 from even 185,
      show v 186 = v 93 from even 93,
      show v 185 = v 92 + v 93 from odd 92,
      show v 93 = v 46 + v 47 from odd 46,
      show v 92 = v 46 from even 46,
      show v 77 = v 38 + v 39 from odd 38,
      show v 47 = v 23 + v 24 from odd 23,
      show v 46 = v 23 from even 23,
      show v 39 = v 19 + v 20 from odd 19,
      show v 38 = v 19 from even 19,
      show v 24 = v 12 from even 12,
      show v 23 = v 11 + v 12 from odd 11,
      show v 20 = v 10 from even 10,
      show v 19 = v 9 + v 10 from odd 9,
      show v 12 = v 6 from even 6,
      show v 11 = v 5 + v 6 from odd 5,
      show v 10 = v 5 from even 5,
      show v 9 = v 4 + v 5 from odd 4,
      show v 6 = v 3 from even 3,
      show v 5 = v 2 + v 3 from odd 2,
      show v 4 = v 2 from even 2,
      show v 3 = v 1 + v 2 from odd 1,
      show v 2 = v 1 from even 1,
      show v 1 = 1 by simp [v, B]]
    norm_num
  intro mem
  have h := congrArg (Polynomial.eval (1 : ℤ)) (member_square mem)
  rw [eval_pow] at h
  change v 5929 = v 77 ^ 2 at h
  rw [checks.1, checks.2] at h
  norm_num at h

/-- Across the four additional families, only the odd indices 3, 7, and 27
can satisfy the self-square identity. -/
theorem four_class_survivors (k t : ℕ) (ho : Odd k) (mem : InSeq k)
    (ht : let z : ℤ := 8^t
          let s : ℤ := (-1)^t
          3*(k : ℤ) = z-s ∨ 3*(k : ℤ) = 10*z-s ∨
       3*(k : ℤ) = (z+s)*(4*z-s) ∨ 3*(k : ℤ) = (2*z+s)*(8*z-s)) :
    k=3 ∨ k=7 ∨ k=27 := by
  dsimp only at ht
  by_cases small : t < 4
  · have pos : 0 < k := mem.1
    have mod2 : k%2=1 := by obtain ⟨x,hx⟩ := ho; omega
    have tiny : k=3 ∨ k=7 ∨ k=27 ∨ k=77 ∨ k=21 ∨ k=213 ∨ k=5525 ∨ k=21973 ∨
        k=171 ∨ k=1707 ∨ k=349013 ∨ k=1397077 ∨ k=325 := by
      interval_cases t <;> norm_num at ht <;> omega
    rcases tiny with good | good | good | he | rest
    · exact Or.inl good
    · exact Or.inr (Or.inl good)
    · exact Or.inr (Or.inr good)
    · exact False.elim (reject77 (he ▸ mem))
    · exact False.elim (remaining_small k (by tauto) mem)
  · let j := (t-4)/2
    have form : t=2*j+4 ∨ t=2*j+5 := by dsimp [j]; omega
    apply False.elim
    apply large_cases k j _ mem
    rcases form with he | he
    · left
      rw [he, pow_add, pow_mul, pow_add, pow_mul] at ht
      norm_num at ht
      simpa only [mul_comm (4096 : ℤ) _] using ht
    · right
      rw [he, pow_add, pow_mul, pow_add, pow_mul] at ht
      norm_num at ht
      simpa only [mul_comm (32768 : ℤ) _, sub_neg_eq_add] using ht

-- uses note #561717
/- The Mersenne and palindrome lemmas below, together with the final set identity,
adapt the proofs accompanying that note in reduction R1. -/

private theorem scaled (d m : ℕ) : B (2 ^ d * m) = X ^ d * B m := by
  induction d with
  | zero => simp
  | succ d ih => rw [pow_succ', mul_assoc, sternEven, ih, pow_succ', mul_assoc]

private theorem nextMersenne (d : ℕ) :
    B (2 ^ (d + 1) - 1) = B (2 ^ d - 1) + X ^ d := by
  have hp : 0 < 2 ^ d := by positivity
  rw [pow_succ', show 2 * 2 ^ d - 1 = 2 * (2 ^ d - 1) + 1 by omega,
    sternOdd, Nat.sub_add_cancel hp]
  have := scaled d 1
  simpa [show B 1 = 1 by rw [B]] using congrArg (B (2 ^ d - 1) + ·) this

private theorem mersenneStep (d : ℕ) :
    B (2 ^ (d + 1) - 1) = X * B (2 ^ d - 1) + 1 := by
  induction d with
  | zero => norm_num [B]
  | succ d ih =>
    calc
      _ = B (2 ^ (d+1) - 1) + X^(d+1) := nextMersenne (d+1)
      _ = (X * B (2^d-1) + 1) + X^d * X := by rw [ih, pow_succ X d]
      _ = X * (B (2^d-1) + X^d) + 1 := by ring
      _ = _ := by rw [nextMersenne d]

private theorem scaledSucc (d m : ℕ) :
    B (2 ^ d * m + 1) = B (2 ^ d - 1) * B m + B (m + 1) := by
  induction d with
  | zero => simp [B]
  | succ d ih =>
    rw [pow_succ', mul_assoc, sternOdd, scaled, ih, ← pow_succ', nextMersenne]
    ring

private theorem mersenneSquare (d : ℕ) :
    B ((2 ^ (d + 1) - 1) ^ 2) = B (2 ^ (d + 1) - 1) ^ 2 := by
  let p := 2 ^ d
  have hp : 0 < p := by dsimp [p]; positivity
  have hpow : 2 ^ (d+1) = 2*p := pow_succ' 2 d
  have hsub : 2*p-1 = 2*(p-1)+1 := by omega
  have heq : (2 ^ (d+1)-1)^2 = 2 ^ (d+1) * (2*(p-1)) + 1 := by
    rw [hpow, hsub, show 2*p = 2*(p-1)+2 by omega]
    ring
  rw [heq, scaledSucc, sternEven, ← hsub, ← hpow]
  have h := mersenneStep d
  change B (2 ^ (d+1)-1) = X * B (p-1) + 1 at h
  rw [h]
  ring

private theorem digitsMersenne (n : ℕ) :
    Nat.digits 2 (2 ^ n - 1) = List.replicate n 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp : 0 < 2^n := by positivity
    rw [pow_succ', show 2*2^n-1 = 1+2*(2^n-1) by omega,
      Nat.digits_add 2 (by decide) 1 _ (by decide) (Or.inl (by decide)),
      ih, List.replicate_succ]

private theorem powerLoss (a j : ℕ) :
    (a+1)^(j+1) ≤ a^(j+1) + (j+1)*(a+1)^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc
      (a+1)^(j+1+1) = (a+1)^(j+1)*(a+1) := pow_succ _ _
      _ ≤ (a^(j+1)+(j+1)*(a+1)^j)*(a+1) := Nat.mul_le_mul_right _ ih
      _ = a^(j+1+1) + (j+1)*(a+1)^(j+1) + a^(j+1) := by ring
      _ ≤ a^(j+1+1) + (j+1)*(a+1)^(j+1) + (a+1)^(j+1) := by
        gcongr
        omega
      _ = _ := by ring

private theorem oddResidue (v t : ℕ) :
    ∃ q : ℕ, (v+1)^(2*t+1) = v+1 + (v+2)*q := by
  induction t with
  | zero => exact ⟨0, by simp⟩
  | succ t ih =>
    obtain ⟨q, hq⟩ := ih
    refine ⟨q*(v+1)^2 + v*(v+1), ?_⟩
    rw [show 2*(t+1)+1 = (2*t+1)+2 by omega, pow_add, hq]
    ring

/-- An odd Mersenne power ending in n ones cannot also begin in n ones
when the exponent is at least two and at most half of 2^n. -/
private theorem palindromeBound (n j : ℕ) (hn : 2 ≤ n) (hj : 0 < j)
    (ho : Odd (j+1)) (hp : IsBinPal ((2^n-1)^(j+1))) :
    2^n < 2*(j+1) := by
  by_contra! hsmall
  let a := 2^n-1
  have hb : 2 ≤ 2^n := le_trans (by decide : 2 ≤ 2^2)
    (Nat.pow_le_pow_right (by decide) hn)
  have ha : a+1 = 2^n := by dsimp [a]; omega
  have ha' : 0 < a := by dsimp [a]; omega
  have hbase : a < 2^n := by omega
  obtain ⟨t, ht⟩ := ho
  obtain ⟨q, hq⟩ := oddResidue (a-1) t
  rw [show a-1+1 = a by omega, show a-1+2 = 2^n by omega,
    show 2*t+1 = j+1 by omega] at hq
  have dlen : (Nat.digits 2 a).length = n := by simp only [a, digitsMersenne, List.length_replicate]
  have digitSplit : (Nat.digits 2 a) ++ Nat.digits 2 q = Nat.digits 2 (a^(j+1)) := by
    rw [Nat.digits_append_digits (by decide), dlen, ← hq]
  have hlow : 2^(n*(j+1)) ≤ 2*a^(j+1) := by
    have h₁ := powerLoss a j
    rw [ha] at h₁
    have h₂ := Nat.mul_le_mul_right ((2^n)^j) hsmall
    rw [pow_succ] at h₁
    rw [pow_mul, pow_succ]
    nlinarith only [h₁,h₂]
  have fullLength : n*(j+1) ≤ (Nat.digits 2 (a^(j+1))).length := by
    by_contra! hlen
    have h₁ := Nat.lt_base_pow_length_digits (m := a^(j+1)) (by decide : 1 < 2)
    have h₂ := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_of_lt hlen)
    rw [pow_succ] at h₂
    omega
  rw [← digitSplit, List.length_append, dlen, Nat.mul_add, Nat.mul_one] at fullLength
  have tailLength : n*j ≤ (Nat.digits 2 q).length := by omega
  change Nat.digits 2 (a^(j+1)) = (Nat.digits 2 (a^(j+1))).reverse at hp
  rw [← digitSplit, List.reverse_append] at hp
  have hd : (Nat.digits 2 a).reverse = Nat.digits 2 a := by
    simp only [a, digitsMersenne, List.reverse_replicate]
  rw [hd, digitSplit] at hp
  have highBlock := congrArg (Nat.ofDigits 2) hp
  rw [Nat.ofDigits_digits, Nat.ofDigits_append, List.length_reverse,
    Nat.ofDigits_digits] at highBlock
  have floor : (2^n)^j * a ≤ a^(j+1) := by
    rw [← pow_mul]
    have bound := Nat.mul_le_mul_right a (Nat.pow_le_pow_right (by decide : 0 < 2) tailLength)
    omega
  have strict := Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left hbase (by omega : j ≠ 0)) ha'
  rw [pow_succ] at floor
  omega

private theorem square27 : B (27^2) = B 27 ^ 2 := by
  change B 729 = B 27 ^ 2
  simp only [show B 729 = B 364 + B 365 from sternOdd 364,
    show B 365 = B 182 + B 183 from sternOdd 182,
    show B 364 = X * B 182 from sternEven 182,
    show B 183 = B 91 + B 92 from sternOdd 91,
    show B 182 = X * B 91 from sternEven 91,
    show B 92 = X * B 46 from sternEven 46,
    show B 91 = B 45 + B 46 from sternOdd 45,
    show B 46 = X * B 23 from sternEven 23,
    show B 45 = B 22 + B 23 from sternOdd 22,
    show B 27 = B 13 + B 14 from sternOdd 13,
    show B 23 = B 11 + B 12 from sternOdd 11,
    show B 22 = X * B 11 from sternEven 11,
    show B 14 = X * B 7 from sternEven 7,
    show B 13 = B 6 + B 7 from sternOdd 6,
    show B 12 = X * B 6 from sternEven 6,
    show B 11 = B 5 + B 6 from sternOdd 5,
    show B 7 = B 3 + B 4 from sternOdd 3,
    show B 6 = X * B 3 from sternEven 3,
    show B 5 = B 2 + B 3 from sternOdd 2,
    show B 4 = X * B 2 from sternEven 2,
    show B 3 = B 1 + B 2 from sternOdd 1,
    show B 2 = X * B 1 from sternEven 1,
    show B 1 = 1 by rw [B]]
  ring

/-- These four unbounded families and the two sporadic roots are completely decided. -/
theorem known_family_membership (k : ℕ) (ho : Odd k)
    (family : k=227 ∨ k=349 ∨ ∃ t : ℕ,
      let z : ℤ := 8^t
      let s : ℤ := (-1)^t
      3*(k : ℤ) = z-s ∨ 3*(k : ℤ) = 10*z-s ∨
        3*(k : ℤ) = (z+s)*(4*z-s) ∨ 3*(k : ℤ) = (2*z+s)*(8*z-s)) :
    InSeq k ↔ k=3 ∨ k=7 ∨ k=27 := by
  constructor
  · intro mem
    rcases family with h227 | h349 | ⟨t,ht⟩
    · exact (remaining_small k (by tauto) mem).elim
    · exact (remaining_small k (by tauto) mem).elim
    · exact four_class_survivors k t ho mem ht
  · rintro (rfl | rfl | rfl)
    · exact ⟨by decide, 3^2, mersenneSquare 1⟩
    · exact ⟨by decide, 7^2, mersenneSquare 2⟩
    · exact ⟨by decide, 27^2, square27⟩

end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a391251.main := by
  intro classes powers
  have squares (k : ℕ) (ho : Odd k) (he : B (k^2) = B k ^ 2) :
      k=27 ∨ ∃ d : ℕ, k=2^(d+1)-1 := by
    have pos : 1 ≤ k := by obtain ⟨i,hi⟩ := ho; omega
    have mem : InSeq k := ⟨pos, k^2, he⟩
    rcases classes k ho he with hm | family
    · exact Or.inr hm
    · rcases (known_family_membership k ho family).mp mem with h3 | h7 | h27
      · exact Or.inr ⟨1, h3⟩
      · exact Or.inr ⟨2, h7⟩
      · exact Or.inl h27
  have mOdd (d : ℕ) : Odd (2^(d+1)-1) := by
    refine ⟨2^d-1, ?_⟩
    have hp : 0 < 2^d := by positivity
    rw [pow_succ']
    omega
  have mPal (d : ℕ) : IsBinPal (2^(d+1)-1) := by
    unfold IsBinPal
    rw [digitsMersenne, List.reverse_replicate]
  have p27 : IsBinPal 27 := by unfold IsBinPal; decide
  ext k
  change (InSeq k ∧ Odd k) ↔ IsBinPal k ∧ ∃ n e : ℕ, 1 ≤ n ∧ 1 ≤ e ∧
    k = (2 ^ n - 1) ^ (2 * e - 1)
  constructor
  · rintro ⟨member, ho⟩
    rcases squares k ho (member_square member) with rfl | ⟨d, rfl⟩
    · exact ⟨p27, 2, 2, by decide, by decide, by decide⟩
    · exact ⟨mPal d, d+1, 1, by omega, by decide, by simp⟩
  · rintro ⟨hp, n, e, hn, he, rfl⟩
    have known : (2^n-1)^(2*e-1) = 27 ∨ ∃ d : ℕ,
        (2^n-1)^(2*e-1) = 2^(d+1)-1 := by
      by_cases h : n = 1
      · subst n; exact Or.inr ⟨0, by norm_num⟩
      by_cases j : e = 1
      · subst e; exact Or.inr ⟨n-1, by simp [Nat.sub_add_cancel hn]⟩
      have heq : 2*e-1 = (2*e-2)+1 := by omega
      have hb := palindromeBound n (2*e-2) (by omega) (by omega)
        (show Odd (2*e-2+1) from ⟨e-1, by omega⟩) (heq ▸ hp)
      exact powers n e (by omega) (by omega) (by omega) hp
    rcases known with hs | ⟨d, hs⟩
    · rw [hs]; exact ⟨⟨by decide, 27^2, square27⟩, by decide⟩
    · rw [hs]
      have hp' : 0 < 2^d := by positivity
      exact ⟨⟨by rw [pow_succ']; omega, _, mersenneSquare d⟩, mOdd d⟩

end OMA.R_oeis_a391251_R3
