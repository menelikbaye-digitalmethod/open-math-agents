import OMAStatements.S_oeis_a347865

-- Reduction oeis-a347865.R1 of OEIS A347865
-- Credit: @perturbedmuffin

/-!
Positivity of the representation count reduces to prime norms and selecting quartic
shifts with suitable residual prime factorizations. Scaling handles multiples of 16.
-/

namespace OMA.R_oeis_a347865_R1

open OMA.S_oeis_a347865

private theorem positive_iff_exists (n : ℕ) : 0 < a n ↔ ∃ w x y z : ℕ, P n w x y z := by
  have hfinite : {t : ℕ × ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2.1 t.2.2.2}.Finite := by
    have h := Set.finite_Iic n
    apply (h.prod (h.prod (h.prod h))).subset
    rintro ⟨w, x, y, z⟩ he
    change w ^ 2 + 2 * x ^ 2 + y ^ 4 + 3 * z ^ 4 = n at he
    change w ≤ n ∧ x ≤ n ∧ y ≤ n ∧ z ≤ n
    have hw := Nat.le_self_pow (by decide : 2 ≠ 0) w
    have hx := Nat.le_self_pow (by decide : 2 ≠ 0) x
    have hy := Nat.le_self_pow (by decide : 4 ≠ 0) y
    have hz := Nat.le_self_pow (by decide : 4 ≠ 0) z
    exact ⟨by omega, by omega, by omega, by omega⟩
  unfold a
  rw [Set.ncard_pos hfinite]
  constructor
  · rintro ⟨⟨w, x, y, z⟩, hwxyz⟩
    exact ⟨w, x, y, z, hwxyz⟩
  · rintro ⟨w, x, y, z, hwxyz⟩
    exact ⟨(w, x, y, z), hwxyz⟩

private theorem exceptional (w x y z : ℕ) : ¬ P 744 w x y z := by
  intro he
  unfold P at he
  have hx : x < 20 := by
    by_contra! hx
    have hpow := Nat.pow_le_pow_left hx 2
    norm_num at hpow
    omega
  have hy : y < 6 := by
    by_contra! hy
    have hpow := Nat.pow_le_pow_left hy 4
    norm_num at hpow
    omega
  have hz : z < 4 := by
    by_contra! hz
    have hpow := Nat.pow_le_pow_left hz 4
    norm_num at hpow
    omega
  have hcert : ∀ (i : Fin 20) (j : Fin 6) (k : Fin 4),
      Nat.sqrt (744 - (2 * (i : ℕ)^2 + (j : ℕ)^4 + 3 * (k : ℕ)^4)) ^ 2 +
        2 * (i : ℕ)^2 + (j : ℕ)^4 + 3 * (k : ℕ)^4 ≠ 744 := by
    decide +kernel
  have hc := hcert ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩
  change Nat.sqrt (744 - (2 * x^2 + y^4 + 3*z^4)) ^ 2 +
    2 * x^2 + y^4 + 3 * z^4 ≠ 744 at hc
  rw [show 744 - (2 * x^2 + y^4 + 3*z^4) = w^2 by omega, Nat.sqrt_eq'] at hc
  exact hc he

private theorem scale {n w x y z : ℕ} (h : P n w x y z) :
    P (16 * n) (4 * w) (4 * x) (2 * y) (2 * z) := by
  unfold P at *
  rw [← h]
  ring

private theorem norm_mul {a b : ℕ} (ha : ∃ w x : ℕ, w ^ 2 + 2 * x ^ 2 = a)
    (hb : ∃ w x : ℕ, w ^ 2 + 2 * x ^ 2 = b) :
    ∃ w x : ℕ, w ^ 2 + 2 * x ^ 2 = a * b := by
  obtain ⟨w, x, hwx⟩ := ha
  obtain ⟨y, z, hyz⟩ := hb
  let u : ℤ := (w : ℤ) * y - 2 * x * z
  let v : ℤ := (w : ℤ) * z + x * y
  have hwi : (w : ℤ)^2 + 2 * (x : ℤ)^2 = a := by exact_mod_cast hwx
  have hyi : (y : ℤ)^2 + 2 * (z : ℤ)^2 = b := by exact_mod_cast hyz
  have hmul : u^2 + 2 * v^2 = (a : ℤ) * b := by
    rw [← hwi, ← hyi]
    dsimp [u, v]
    ring
  refine ⟨u.natAbs, v.natAbs, ?_⟩
  zify
  simpa only [Int.natCast_natAbs, sq_abs] using hmul

private theorem norm_pow {p : ℕ} (hp : ∃ w x : ℕ, w ^ 2 + 2 * x ^ 2 = p) (k : ℕ) :
    ∃ w x : ℕ, w ^ 2 + 2 * x ^ 2 = p ^ k := by
  induction k with
  | zero => exact ⟨1, 0, by simp⟩
  | succ k ih => simpa only [pow_succ] using norm_mul ih hp

private theorem norm_of_factors
    (hprime : ∀ p : ℕ, Nat.Prime p → (p % 8 = 1 ∨ p % 8 = 3) →
      ∃ w x : ℕ, w ^ 2 + 2 * x ^ 2 = p)
    {r : ℕ} (hr : ∀ p ∈ r.primeFactors, (p % 8 = 5 ∨ p % 8 = 7) → Even (r.factorization p)) :
    ∃ w x : ℕ, w ^ 2 + 2 * x ^ 2 = r := by
  by_cases hzero : r = 0
  · exact ⟨0, 0, by simp [hzero]⟩
  rw [Nat.prod_primeFactors_pow_factorization hzero]
  refine Finset.prod_induction (fun p => p ^ r.factorization p)
    (fun a => ∃ w x : ℕ, w ^ 2 + 2 * x ^ 2 = a) (fun _ _ => norm_mul) ⟨1, 0, by norm_num⟩ ?_
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  rcases hpp.eq_two_or_odd with rfl | hodd
  · exact norm_pow ⟨0, 1, by norm_num⟩ _
  · by_cases hgood : p % 8 = 1 ∨ p % 8 = 3
    · exact norm_pow (hprime p hpp hgood) _
    · obtain ⟨k, hk⟩ := hr p hp (by omega)
      exact ⟨p ^ k, 0, by simp [hk, pow_add, pow_two]⟩

/-- Each odd split prime of the norm form is represented by the form. -/
def H1 : Prop :=
  ∀ p : ℕ, Nat.Prime p → (p % 8 = 1 ∨ p % 8 = 3) →
    ∃ w x : ℕ, w ^ 2 + 2 * x ^ 2 = p

/-- For odd targets, two quartic shifts leave a residual with even valuations
at all inert primes. -/
def H2 : Prop :=
  ∀ n : ℕ, n % 2 = 1 → ∃ y z r : ℕ, y ^ 4 + 3 * z ^ 4 + r = n ∧
    ∀ p ∈ r.primeFactors, (p % 8 = 5 ∨ p % 8 = 7) → Even (r.factorization p)

/-- The corresponding factorization property in the even residue classes that
remain after scaling by 16, with the exceptional value removed. -/
def H3 : Prop :=
  ∀ n : ℕ, n % 2 = 0 → ¬ 16 ∣ n → n ≠ 744 →
    ∃ y z r : ℕ, y ^ 4 + 3 * z ^ 4 + r = n ∧
      ∀ p ∈ r.primeFactors, (p % 8 = 5 ∨ p % 8 = 7) → Even (r.factorization p)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a347865.main := by
  intro hprime hodd heven
  have exists_rep (n : ℕ) : n ≠ 744 → ∃ w x y z : ℕ, P n w x y z := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      by_cases hzero : n = 0
      · exact ⟨0, 0, 0, 0, by norm_num [P, hzero]⟩
      by_cases hd : 16 ∣ n
      · obtain ⟨k, rfl⟩ := hd
        by_cases hk : k = 744
        · subst k
          exact ⟨18, 74, 5, 1, by norm_num [P]⟩
        · obtain ⟨w, x, y, z, hr⟩ := ih k (by omega) hk
          exact ⟨_, _, _, _, scale hr⟩
      · have hshift : ∃ y z r : ℕ, y ^ 4 + 3 * z ^ 4 + r = n ∧
            ∀ p ∈ r.primeFactors, (p % 8 = 5 ∨ p % 8 = 7) → Even (r.factorization p) := by
          by_cases hp : n % 2 = 0
          · exact heven n hp hd hn
          · exact hodd n (by omega)
        obtain ⟨y, z, r, hn', hfac⟩ := hshift
        obtain ⟨w, x, hr⟩ := norm_of_factors hprime hfac
        exact ⟨w, x, y, z, by unfold P; omega⟩
  intro n
  rw [positive_iff_exists]
  refine ⟨?_, exists_rep n⟩
  rintro ⟨w, x, y, z, h⟩ rfl
  exact exceptional w x y z h

end OMA.R_oeis_a347865_R1
