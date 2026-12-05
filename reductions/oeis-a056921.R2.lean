import OMAStatements.S_oeis_a056921
import Mathlib
-- Credit: @s1dny

/-!
# Oliveri's conjecture reduces to tests on individual primes

For odd d, the merged reduction R1 proves that the sequence has antiperiod 4d
modulo d. Therefore if n=d*t and t is 1 modulo 4, a counterexample at n
descends to d unless d=1 or 5. Apply this to a least counterexample.
No factor 5 can occur: removing it forces the other factor to be 5, and 25
fails the divisibility test. Removing one prime that is 1 modulo 4, or two
primes that are 3 modulo 4, now shows that a least composite counterexample
must be a product of exactly two primes p,q both 3 modulo 4.

For distinct such primes, p*q divides a(p*q-1) exactly when p divides a(3*p-1)
and q divides a(3*q-1). Thus the whole composite case reduces to checking
prime squares and showing there is at most one exceptional prime of this
type. No finite cutoff on the primes or number of factors of n is imposed.

The antiperiod and the even case through even_not_dvd below are reproduced
from the merged R1 by mrsirrisrm. PR 137484 used this antiperiod for a finite
divisor sieve. The descent below works with arbitrary prime factors.
-/

open Matrix OMA.S_oeis_a056921
namespace OMA.R_oeis_a056921_R2

/-- Original prime obstruction. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 → ¬ p ∣ a (p-1)

/-- Remaining squares: only primes congruent to 3 modulo 4 need testing. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → p%4=3 → ¬ p^2 ∣ a (p^2-1)

/-- At most one prime congruent to 3 modulo 4 can pass the third-residue test. -/
def H3 : Prop := ∀ p q : ℕ, p.Prime → q.Prime → p%4=3 → q%4=3 →
  p ∣ a (3*p-1) → q ∣ a (3*q-1) → p=q

section Ring
variable {R : Type*} [CommRing R]

lemma T_neg (x : R) : (!![-x, -1; 1, 0] : Matrix (Fin 2) (Fin 2) R) = -(!![x, -1; 1, 0])ᵀ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

lemma sq_eq_neg_one (M : Matrix (Fin 2) (Fin 2) R) (ht : M.trace = 0) (hd : M.det = 1) :
    M * M = -1 := by
  rw [trace_fin_two] at ht
  rw [det_fin_two] at hd
  ext i j; fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two]
  · linear_combination M 0 0 * ht - hd
  · linear_combination M 0 1 * ht
  · linear_combination M 1 0 * ht
  · linear_combination M 1 1 * ht - hd

lemma exists_D (R : Type*) [CommRing R] : ∃ D : R → ℕ → Matrix (Fin 2) (Fin 2) R,
    (∀ x, D x 0 = 1) ∧ ∀ x m, D x (m + 1) = !![x, -1; 1, 0] * D (x - 1) m :=
  ⟨fun x m => Nat.rec (motive := fun _ => R → Matrix (Fin 2) (Fin 2) R) (fun _ => 1)
    (fun _ ih y => !![y, -1; 1, 0] * ih (y - 1)) m x, fun _ => rfl, fun _ _ => rfl⟩

lemma exists_f : ∃ f : ℕ → ℤ, f 0 = 0 ∧ f 1 = 1 ∧ ∀ n, f (n + 2) = (n + 1) * f (n + 1) - f n :=
  ⟨fun n => (Nat.rec (motive := fun _ => ℤ × ℤ) ((0 : ℤ), (1 : ℤ))
    (fun k q => (q.2, ((k : ℤ) + 1) * q.2 - q.1)) n).1, rfl, rfl, fun _ => rfl⟩

/- `D x m = T x * T (x-1) * ... * T (x-m+1)`. -/
variable (D : R → ℕ → Matrix (Fin 2) (Fin 2) R)
  (hD0 : ∀ x, D x 0 = 1) (hDs : ∀ x m, D x (m + 1) = !![x, -1; 1, 0] * D (x - 1) m)
include hD0 hDs

lemma det_D (x : R) (m : ℕ) : (D x m).det = 1 := by
  induction m generalizing x with
  | zero => simp [hD0]
  | succ m ih => rw [hDs, det_mul, ih]; simp [det_fin_two]

lemma D_succ_right (x : R) (m : ℕ) : D x (m + 1) = D x m * !![x - m, -1; 1, 0] := by
  induction m generalizing x with
  | zero => simp [hD0, hDs]
  | succ m ih =>
    rw [hDs, ih (x - 1), hDs x m, mul_assoc]
    congr 3; push_cast; ring

lemma D_add (x : R) (m n : ℕ) : D x (m + n) = D x m * D (x - m) n := by
  induction m generalizing x with
  | zero => simp [hD0]
  | succ m ih =>
    rw [Nat.succ_add, hDs, hDs, ih, mul_assoc,
      show x - 1 - (m : R) = x - ((m + 1 : ℕ) : R) by push_cast; ring]

/-- Reflection: reversing the product and negating the indices gives the transpose. -/
lemma D_neg (y : R) (m : ℕ) : D (-y) m = (-1 : R) ^ m • (D (y + m - 1) m)ᵀ := by
  induction m generalizing y with
  | zero => simp [hD0]
  | succ m ih =>
    rw [hDs, show -y - 1 = -(y + 1) by ring, ih, D_succ_right D hD0 hDs, T_neg, transpose_mul,
      show y + 1 + (m : R) - 1 = y + ((m + 1 : ℕ) : R) - 1 by push_cast; ring,
      show y + ((m + 1 : ℕ) : R) - 1 - (m : R) = y by push_cast; ring]
    rw [Matrix.mul_smul, neg_mul, pow_succ, mul_comm, ← smul_smul, neg_one_smul]
    exact smul_neg _ _

variable (f : ℕ → ℤ) (hf0 : f 0 = 0) (hf1 : f 1 = 1)
  (hf2 : ∀ n, f (n + 2) = (n + 1) * f (n + 1) - f n)
include hf0 hf1 hf2

lemma D_col (ν : ℕ) : (D (ν : R) ν) *ᵥ ![1, 0] = ![(f (ν + 1) : R), (f ν : R)] := by
  induction ν with
  | zero => ext i; fin_cases i <;> simp [hD0, hf0, hf1]
  | succ ν ih =>
    rw [hDs, ← mulVec_mulVec, show ((ν + 1 : ℕ) : R) - 1 = ν by push_cast; ring, ih]
    ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two, hf2] <;> ring

end Ring

section Mod
variable {p : ℕ} (D : ZMod p → ℕ → Matrix (Fin 2) (Fin 2) (ZMod p))
  (hD0 : ∀ x, D x 0 = 1) (hDs : ∀ x m, D x (m + 1) = !![x, -1; 1, 0] * D (x - 1) m)
include hD0 hDs

lemma cast_pred (hp : 1 ≤ p) : ((p - 1 : ℕ) : ZMod p) = -1 := by
  rw [Nat.cast_sub hp, ZMod.natCast_self, Nat.cast_one, zero_sub]

/-- The key fact: the full-period product is symmetric (for odd `p`). -/
theorem G_symm (hp : Odd p) : (D (-1) (p - 1))ᵀ = D (-1) (p - 1) := by
  have h := D_neg D hD0 hDs (1 : ZMod p) (p - 1)
  rw [cast_pred D hD0 hDs hp.pos, show (1 : ZMod p) + -1 - 1 = -1 by ring,
    (Nat.Odd.sub_odd hp odd_one).neg_one_pow, one_smul] at h
  conv_rhs => rw [h]

/-- One full period of the step matrices squares to `-1`. -/
theorem period_sq (hp : Odd p) :
    (!![0, -1; 1, 0] * D (-1) (p - 1)) * (!![0, -1; 1, 0] * D (-1) (p - 1)) = -1 := by
  have h01 : D (-1) (p - 1) 0 1 = D (-1) (p - 1) 1 0 := by
    have := congrArg (fun M => M 1 0) (G_symm D hD0 hDs hp); simpa using this
  refine sq_eq_neg_one _ ?_ ?_
  · simp only [trace_fin_two, mul_apply, Fin.sum_univ_two]
    simp [h01]
  · rw [det_mul, det_D D hD0 hDs]; simp [det_fin_two]

lemma D_zero_p (hp : Odd p) : D (0 : ZMod p) p = !![0, -1; 1, 0] * D (-1) (p - 1) := by
  cases p with
  | zero => exact absurd hp (by decide)
  | succ k => rw [hDs, zero_sub, Nat.add_sub_cancel]

variable (f : ℕ → ℤ) (hf0 : f 0 = 0) (hf1 : f 1 = 1)
  (hf2 : ∀ n, f (n + 2) = (n + 1) * f (n + 1) - f n)
include hf0 hf1 hf2

/-- Antiperiod of `f` modulo any odd `p`. -/
theorem f_antiperiod (hp : Odd p) (ν : ℕ) : (f (ν + 2 * p) : ZMod p) = -(f ν : ZMod p) := by
  have hc := D_col D hD0 hDs f hf0 hf1 hf2 (ν + 2 * p)
  have hx : ((ν + 2 * p : ℕ) : ZMod p) = ν := by push_cast; rw [ZMod.natCast_self]; ring
  rw [hx, D_add D hD0 hDs, sub_self, two_mul, D_add D hD0 hDs, zero_sub, ZMod.natCast_self,
    neg_zero, D_zero_p D hD0 hDs hp, period_sq D hD0 hDs hp, mul_neg, mul_one, neg_mulVec,
    D_col D hD0 hDs f hf0 hf1 hf2] at hc
  have := congrFun hc 1
  rw [two_mul]; simpa using this.symm

end Mod

section Seq
variable (f : ℕ → ℤ) (hf0 : f 0 = 0) (hf1 : f 1 = 1)
  (hf2 : ∀ n, f (n + 2) = (n + 1) * f (n + 1) - f n)

lemma a_even (k : ℕ) : a (2 * k + 2) = (k + 1) * a (2 * k + 1) + a (2 * k) := by
  rw [a, if_pos (by omega), show (2 * k + 2) / 2 = k + 1 by omega]

lemma a_odd (k : ℕ) : a (2 * k + 3) = a (2 * k + 2) + a (2 * k + 1) := by
  rw [a, if_neg (by omega)]

include hf0 hf1 hf2

lemma f_two : f 2 = 1 := by rw [hf2 0]; simp [hf0, hf1]

lemma a_f (k : ℕ) : (a (2 * k) : ℤ) = f (k + 3) - f (k + 2) ∧ (a (2 * k + 1) : ℤ) = f (k + 3) := by
  have h2 := f_two f hf0 hf1 hf2
  induction k with
  | zero =>
    have h3 : f 3 = 1 := by rw [hf2 1, h2, hf1]; norm_num
    simp [a, h2, h3]
  | succ k ih =>
    obtain ⟨h0, h1⟩ := ih
    have e0 : (a (2 * (k + 1)) : ℤ) = f (k + 1 + 3) - f (k + 1 + 2) := by
      rw [show 2 * (k + 1) = 2 * k + 2 by ring, a_even]; push_cast; rw [h0, h1]
      rw [show k + 1 + 3 = (k + 2) + 2 by ring, hf2 (k + 2)]; push_cast; ring_nf
    refine ⟨e0, ?_⟩
    rw [show 2 * (k + 1) + 1 = 2 * k + 3 by ring, a_odd]; push_cast
    rw [show 2 * k + 2 = 2 * (k + 1) by ring, e0, h1]
    simp only [show k + 1 + 2 = k + 3 by ring]; ring

/-- **Antiperiod:** for every odd `p`, `a (n + 4p) ≡ -a n (mod p)`; hence period `8p`. -/
theorem a_antiperiod {p : ℕ} (D : ZMod p → ℕ → Matrix (Fin 2) (Fin 2) (ZMod p))
    (hD0 : ∀ x, D x 0 = 1) (hDs : ∀ x m, D x (m + 1) = !![x, -1; 1, 0] * D (x - 1) m)
    (hp : Odd p) (n : ℕ) : (a (n + 4 * p) : ZMod p) = -(a n : ZMod p) := by
  have fa := f_antiperiod D hD0 hDs f hf0 hf1 hf2 hp
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · have e1 := (a_f f hf0 hf1 hf2 k).1
    have e2 := (a_f f hf0 hf1 hf2 (k + 2 * p)).1
    rw [show 2 * (k + 2 * p) = 2 * k + 4 * p by ring] at e2
    have h2 := congrArg (Int.cast : ℤ → ZMod p) e2
    have h1 := congrArg (Int.cast : ℤ → ZMod p) e1
    push_cast at h1 h2
    rw [h2, h1, show k + 2 * p + 3 = (k + 3) + 2 * p by ring,
      show k + 2 * p + 2 = (k + 2) + 2 * p by ring, fa, fa]
    ring
  · have e1 := (a_f f hf0 hf1 hf2 k).2
    have e2 := (a_f f hf0 hf1 hf2 (k + 2 * p)).2
    rw [show 2 * (k + 2 * p) + 1 = 2 * k + 1 + 4 * p by ring] at e2
    have h2 := congrArg (Int.cast : ℤ → ZMod p) e2
    have h1 := congrArg (Int.cast : ℤ → ZMod p) e1
    push_cast at h1 h2
    rw [h2, h1, show k + 2 * p + 3 = (k + 3) + 2 * p by ring, fa]

/-- `a (4p - 1) ≡ -1 (mod p)` for odd `p`. -/
theorem a_four_p_sub_one {p : ℕ} (D : ZMod p → ℕ → Matrix (Fin 2) (Fin 2) (ZMod p))
    (hD0 : ∀ x, D x 0 = 1) (hDs : ∀ x m, D x (m + 1) = !![x, -1; 1, 0] * D (x - 1) m)
    (hp : Odd p) : (a (4 * p - 1) : ZMod p) = -1 := by
  have h2 := f_antiperiod D hD0 hDs f hf0 hf1 hf2 hp 2
  have e := (a_f f hf0 hf1 hf2 (2 * p - 1)).2
  obtain ⟨k, rfl⟩ := hp
  rw [show 2 * (2 * (2 * k + 1) - 1) + 1 = 4 * (2 * k + 1) - 1 by omega,
    show 2 * (2 * k + 1) - 1 + 3 = 2 + 2 * (2 * k + 1) by omega] at e
  have := congrArg (Int.cast : ℤ → ZMod (2 * k + 1)) e
  push_cast at this
  rw [this, h2, f_two f hf0 hf1 hf2]; simp

/-- Period 32 of `a` modulo 8, given that 16 steps multiply to the identity mod 8. -/
lemma a_period8 (D : ZMod 8 → ℕ → Matrix (Fin 2) (Fin 2) (ZMod 8))
    (hD0 : ∀ x, D x 0 = 1) (hDs : ∀ x m, D x (m + 1) = !![x, -1; 1, 0] * D (x - 1) m)
    (h16 : D 0 16 = 1) (k : ℕ) : (a (k + 32) : ZMod 8) = a k := by
  have fp : ∀ ν, (f (ν + 16) : ZMod 8) = f ν := by
    intro ν
    have hc := D_col D hD0 hDs f hf0 hf1 hf2 (ν + 16)
    have hx : ((ν + 16 : ℕ) : ZMod 8) = ν := by
      push_cast; rw [show (16 : ZMod 8) = 0 by decide, add_zero]
    rw [D_add D hD0 hDs, hx, sub_self, h16, mul_one, D_col D hD0 hDs f hf0 hf1 hf2] at hc
    have := congrFun hc 1
    simpa using this.symm
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
  · have e1 := (a_f f hf0 hf1 hf2 j).1
    have e2 := (a_f f hf0 hf1 hf2 (j + 16)).1
    rw [show 2 * (j + 16) = 2 * j + 32 by ring] at e2
    have h2 := congrArg (Int.cast : ℤ → ZMod 8) e2
    have h1 := congrArg (Int.cast : ℤ → ZMod 8) e1
    push_cast at h1 h2
    rw [h2, h1, show j + 16 + 3 = (j + 3) + 16 by ring,
      show j + 16 + 2 = (j + 2) + 16 by ring, fp, fp]
  · have e1 := (a_f f hf0 hf1 hf2 j).2
    have e2 := (a_f f hf0 hf1 hf2 (j + 16)).2
    rw [show 2 * (j + 16) + 1 = 2 * j + 1 + 32 by ring] at e2
    have h2 := congrArg (Int.cast : ℤ → ZMod 8) e2
    have h1 := congrArg (Int.cast : ℤ → ZMod 8) e1
    push_cast at h1 h2
    rw [h2, h1, show j + 16 + 3 = (j + 3) + 16 by ring, fp]

end Seq

lemma a_small : ∀ k < 32, (k % 4 = 1 → a k % 2 = 1) ∧ (k % 8 = 7 → a k % 8 ≠ 0) := by
  decide

lemma a_mod8 (k : ℕ) : a k % 8 = a (k % 32) % 8 := by
  obtain ⟨f, hf0, hf1, hf2⟩ := exists_f
  obtain ⟨D, hD0, hDs, h16⟩ : ∃ D : ZMod 8 → ℕ → Matrix (Fin 2) (Fin 2) (ZMod 8),
      (∀ x, D x 0 = 1) ∧ (∀ x m, D x (m + 1) = !![x, -1; 1, 0] * D (x - 1) m) ∧ D 0 16 = 1 :=
    ⟨fun x m => Nat.rec (motive := fun _ => ZMod 8 → Matrix (Fin 2) (Fin 2) (ZMod 8))
      (fun _ => 1) (fun _ ih y => !![y, -1; 1, 0] * ih (y - 1)) m x,
      fun _ => rfl, fun _ _ => rfl, by decide⟩
  have per := a_period8 f hf0 hf1 hf2 D hD0 hDs h16
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases hk : k < 32
    · rw [Nat.mod_eq_of_lt hk]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hk)
      have := per j
      rw [← ZMod.natCast_mod, ← ZMod.natCast_mod (a j)] at this
      have h := (ZMod.natCast_eq_natCast_iff' _ _ 8).mp this
      rw [Nat.mod_mod, Nat.mod_mod] at h
      rw [add_comm, h, ih j (by omega), Nat.add_mod_right]

/-- **No even `n ≥ 2` divides `a (n - 1)`.** -/
theorem even_not_dvd (n : ℕ) (h2 : 2 ≤ n) (he : Even n) : ¬ n ∣ a (n - 1) := by
  intro hd
  obtain ⟨r, hr⟩ := he
  have hs := a_small ((n - 1) % 32) (Nat.mod_lt _ (by norm_num))
  have hm := a_mod8 (n - 1)
  rcases (by omega : n % 4 = 2 ∨ n % 8 = 0 ∨ n % 8 = 4) with h | h | h
  · have h2d : 2 ∣ a (n - 1) := (Nat.dvd_of_mod_eq_zero (by omega)).trans hd
    have := hs.1 (by omega)
    omega
  · have h8 : 8 ∣ a (n - 1) := (Nat.dvd_of_mod_eq_zero h).trans hd
    have := hs.2 (by omega)
    omega
  · obtain ⟨m, rfl⟩ : 4 ∣ n := Nat.dvd_of_mod_eq_zero (by omega)
    have hmo : Odd m := by
      rcases Nat.even_or_odd m with ⟨s, rfl⟩ | ho
      · omega
      · exact ho
    by_cases hm1 : m = 1
    · subst hm1; revert hd; decide
    · have hmd : m ∣ a (4 * m - 1) := (Dvd.intro_left 4 rfl).trans hd
      obtain ⟨f, hf0, hf1, hf2⟩ := exists_f
      obtain ⟨D, hD0, hDs⟩ := exists_D (ZMod m)
      have h1 := a_four_p_sub_one f hf0 hf1 hf2 D hD0 hDs hmo
      rw [(ZMod.natCast_eq_zero_iff _ _).mpr hmd] at h1
      have h10 : (1 : ZMod m) = 0 := by linear_combination h1
      have hm2 : 1 < m := by rcases hmo with ⟨s, rfl⟩; omega
      have : Fact (1 < m) := ⟨hm2⟩
      exact one_ne_zero h10

lemma vanish_shift {d : ℕ} (hd : Odd d) (k j : ℕ) :
    d ∣ a (j + 4*d*k) ↔ d ∣ a j := by
  obtain ⟨f, hf0, hf1, hf2⟩ := exists_f
  obtain ⟨D, h0, hs⟩ := exists_D (ZMod d)
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show j+4*d*(k+1) = (j+4*d*k)+4*d by ring, ← ih]
    rw [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_zero_iff,
      a_antiperiod f hf0 hf1 hf2 D h0 hs hd, neg_eq_zero]

lemma descend {n d t : ℕ} (h : n ∣ a (n-1)) (hd : Odd d) (hn : n=d*t)
    (ht : t % 4 = 1) : d ∣ a (d-1) := by
  have hd0 := hd.pos
  have hi : n-1 = (d-1) + 4*d*(t/4) := by
    have hh : t = 4*(t/4)+1 := by omega
    calc
      n-1 = d*(4*(t/4)+1)-1 := by rw [hn, ← hh]
      _ = _ := by rw [Nat.mul_add, Nat.mul_one, Nat.add_sub_assoc hd0]; ring
  apply (vanish_shift hd (t/4) (d-1)).mp
  rw [← hi]
  exact (hn ▸ dvd_mul_right _ _).trans h

lemma third_shift {d t : ℕ} (hd : Odd d) (ht : t%4=3) :
    d ∣ a (d*t-1) ↔ d ∣ a (3*d-1) := by
  have h3 : 1 ≤ 3*d := by have := hd.pos; omega
  have hh : t = 4*(t/4)+3 := by omega
  have hi : d*t-1 = (3*d-1) + 4*d*(t/4) := by
    calc
      d*t-1 = d*(4*(t/4)+3)-1 := by rw [← hh]
      _ = _ := by rw [Nat.mul_add,show d*3=3*d by ring,Nat.add_sub_assoc h3]; ring
  rw [hi,vanish_shift hd]

lemma pair_characterization {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hp3 : p%4=3) (hq3 : q%4=3) :
    p*q ∣ a (p*q-1) ↔ p ∣ a (3*p-1) ∧ q ∣ a (3*q-1) := by
  have hpc := (Nat.coprime_primes hp hq).mpr hne
  have hx := third_shift (Nat.odd_iff.mpr (by omega) : Odd p) hq3
  have hy := third_shift (Nat.odd_iff.mpr (by omega) : Odd q) hp3
  rw [mul_comm q p] at hy
  rw [← hx, ← hy]
  exact ⟨fun h => ⟨(dvd_mul_right p q).trans h,(dvd_mul_left q p).trans h⟩,
    fun h => hpc.mul_dvd_of_dvd_of_dvd h.1 h.2⟩

theorem cover (pr : H1) (squares : H2) (unique : H3) (n : ℕ) (hn : 2 ≤ n)
    (h : n ∣ a (n-1)) : n = 5 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.even_or_odd n with he | ho
    · exact False.elim (even_not_dvd n hn he h)
    by_contra h5
    have strip {d t : ℕ} (hh : n=d*t) (hd : 1<d) (ht : 1<t) (hm : t%4=1) : d=5 := by
      have hdodd : Odd d := (Nat.odd_mul.mp (hh ▸ ho)).1
      have hlt : d<n := by rw [hh]; simpa using Nat.mul_lt_mul_of_pos_left ht (by omega : 0<d)
      exact ih d hlt hd (descend h hdodd hh hm)
    have no5 : ¬ 5 ∣ n := by
      rintro ⟨d,hd⟩
      have hd1 : 1<d := by
        by_contra! hle
        interval_cases d <;> omega
      have he := strip (show n=d*5 by simpa [mul_comm] using hd) hd1 (by decide) (by decide)
      rw [he] at hd
      subst n
      revert h
      decide +kernel
    have remove {d t : ℕ} (hh : n=d*t) (hd : 1<d) (ht : 1<t) (hm : t%4=1) : False := by
      have eq5 := strip hh hd ht hm
      rw [eq5] at hh
      exact no5 (hh ▸ dvd_mul_right _ _)
    by_cases hp0 : n.Prime
    · exact pr n hp0 (by rintro rfl; exact absurd ho (by decide)) h5 h
    obtain ⟨p,hp,hpn⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
    obtain ⟨r,hr⟩ := hpn
    have pp := hp.two_le
    have rr : 2 ≤ r := by
      by_contra! hl
      rcases (by omega : r=0 ∨ r=1) with h0|h1
      · rw [h0,mul_zero] at hr; omega
      · rw [h1,mul_one] at hr; exact hp0 (hr ▸ hp)
    have hods := Nat.odd_mul.mp (hr ▸ ho)
    have hp3 : p%4=3 := by
      by_contra hh
      exact remove (hr.trans (Nat.mul_comm ..)) rr pp (by have := Nat.odd_iff.mp hods.1; omega)
    by_cases hPrime : r.Prime
    · have hr3 : r%4=3 := by
        by_contra hh
        exact remove hr pp rr (by have := Nat.odd_iff.mp hods.2; omega)
      by_cases heq : p=r
      · subst r
        exact squares p hp hp3 (by simpa only [pow_two] using (hr ▸ h))
      · obtain ⟨hpx,hrx⟩ := (pair_characterization hp hPrime heq hp3 hr3).mp (hr ▸ h)
        exact heq (unique p r hp hPrime hp3 hr3 hpx hrx)
    obtain ⟨q,hq,⟨s,hs⟩⟩ := Nat.exists_prime_and_dvd (show r ≠ 1 by omega)
    have qq := hq.two_le
    have ss : 2 ≤ s := by
      by_contra! hl
      rcases (by omega : s=0 ∨ s=1) with h0|h1
      · rw [h0,mul_zero] at hs; omega
      · rw [h1,mul_one] at hs; exact hPrime (hs ▸ hq)
    have hpq : n=s*(p*q) := by rw [hr,hs]; ring
    have hps : n=(p*s)*q := by rw [hr,hs]; ring
    by_cases hq1 : q%4=1
    · exact remove hps (by nlinarith) qq hq1
    have hoq := (Nat.odd_mul.mp (hs ▸ hods.2)).1
    have hq3 : q%4=3 := by have := Nat.odd_iff.mp hoq; omega
    exact remove hpq ss (by nlinarith) (by rw [Nat.mul_mod,hp3,hq3])

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a056921.main := by
  intro pr squares unique n hn
  constructor
  · exact cover pr squares unique n hn
  · rintro rfl; decide

end OMA.R_oeis_a056921_R2
