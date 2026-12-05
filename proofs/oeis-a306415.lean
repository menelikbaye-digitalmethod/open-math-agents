import OMAStatements.S_oeis_a306415
import Mathlib

/-!
Proof of the conjecture in OEIS A306415.

Write m(m+1) = b^2 * a with a squarefree. Then T(j)*T(m) is a square iff j(j+1) = a*s^2 for
some s, iff (2j+1, s) solves the Pell equation x^2 - 4a*y^2 = 1. All such solutions with
x, y >= 0 are the powers e^p of the fundamental solution e; write J(p) for the j of e^p.
J is strictly increasing, every k = J(p) with p >= 1 has the same class, so
A179682(J p) = J(p+1), and squaring gives A033996(J p) = 4 J(p)(J(p)+1) = J(2p).
Hence J(p) is in the sequence iff p + 1 <> 2p, i.e. p >= 2. A member m = J(n), n >= 2, is
A033996(J(n/2)) for n even and A179682(J(n-1)) with J(n-1) a member for n odd.
-/

namespace A306415Proof

open OMA.S_oeis_a306415

lemma two_T (j : ℕ) : 2 * T j = j * (j + 1) := by
  unfold T
  exact Nat.mul_div_cancel' (Nat.even_mul_succ_self j).two_dvd

lemma isSquare_four (X : ℕ) : IsSquare (4 * X) ↔ IsSquare X := by
  constructor
  · rintro ⟨r, hr⟩
    have h2 : 2 ∣ r := by
      have : 2 ∣ r * r := ⟨2 * X, by rw [← hr]; ring⟩
      exact (Nat.Prime.dvd_mul Nat.prime_two).mp this |>.elim id id
    obtain ⟨t, rfl⟩ := h2
    exact ⟨t, by nlinarith⟩
  · rintro ⟨r, hr⟩
    exact ⟨2 * r, by rw [hr]; ring⟩

/-- Square classes: for k(k+1) = c^2 a with a squarefree, T(j)T(k) is a square iff
j(j+1) = a s^2. -/
lemma cl {a c k : ℕ} (ha : Squarefree a) (hc : c ≠ 0) (hk : k * (k + 1) = c ^ 2 * a) (j : ℕ) :
    IsSquare (T j * T k) ↔ ∃ s : ℕ, j * (j + 1) = a * s ^ 2 := by
  have ha0 : a ≠ 0 := by rintro rfl; exact not_squarefree_zero ha
  have h4 : 4 * (T j * T k) = j * (j + 1) * (c ^ 2 * a) := by
    rw [← hk, ← two_T, ← two_T]; ring
  rw [← isSquare_four, h4]
  constructor
  · rintro ⟨r, hr⟩
    have hcr : c ^ 2 ∣ r ^ 2 := ⟨j * (j + 1) * a, by rw [sq r, ← hr]; ring⟩
    obtain ⟨r', rfl⟩ := (Nat.pow_dvd_pow_iff two_ne_zero).mp hcr
    have hr2 : j * (j + 1) * a = r' * r' := by
      have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
      apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hc2)
      rw [show c ^ 2 * (j * (j + 1) * a) = j * (j + 1) * (c ^ 2 * a) by ring, hr]; ring
    have har : a ∣ r' ^ 2 := ⟨j * (j + 1), by rw [sq, ← hr2]; ring⟩
    obtain ⟨u, rfl⟩ := (ha.dvd_pow_iff_dvd two_ne_zero).mp har
    refine ⟨u, ?_⟩
    apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero ha0)
    rw [show a * (j * (j + 1)) = j * (j + 1) * a by ring, hr2]; ring
  · rintro ⟨s, hs⟩
    exact ⟨a * s * c, by rw [hs]; ring⟩

/-- The Pell solution attached to j with j(j+1) = a s^2. -/
def solOf (a j s : ℕ) (h : j * (j + 1) = a * s ^ 2) : Pell.Solution₁ (4 * (a : ℤ)) :=
  Pell.Solution₁.mk (2 * (j : ℤ) + 1) (s : ℤ) (by
    have h' : (j : ℤ) * (j + 1) = a * s ^ 2 := by exact_mod_cast h
    linear_combination 4 * h')

lemma solOf_x (a j s : ℕ) (h : j * (j + 1) = a * s ^ 2) : (solOf a j s h).x = 2 * (j : ℤ) + 1 :=
  Pell.Solution₁.x_mk _ _ _

lemma solOf_y (a j s : ℕ) (h : j * (j + 1) = a * s ^ 2) : (solOf a j s h).y = (s : ℤ) :=
  Pell.Solution₁.y_mk _ _ _

lemma jOf_spec {a : ℕ} (sol : Pell.Solution₁ (4 * (a : ℤ))) (hx : 0 < sol.x) (hy : 0 ≤ sol.y) :
    ∃ j : ℕ, sol.x = 2 * (j : ℤ) + 1 ∧ j * (j + 1) = a * (sol.y.toNat) ^ 2 := by
  have hp := sol.prop_x
  rcases Int.even_or_odd' sol.x with ⟨t, ht | ht⟩
  · exfalso
    have h4 : (4 : ℤ) ∣ 1 := ⟨t * t - a * sol.y ^ 2, by rw [ht] at hp; linear_combination -hp⟩
    norm_num at h4
  · have ht0 : 0 ≤ t := by omega
    refine ⟨t.toNat, ?_, ?_⟩
    · rw [Int.toNat_of_nonneg ht0, ht]
    · have hyy : ((sol.y.toNat : ℕ) : ℤ) = sol.y := Int.toNat_of_nonneg hy
      have htt : ((t.toNat : ℕ) : ℤ) = t := Int.toNat_of_nonneg ht0
      have : ((t.toNat * (t.toNat + 1) : ℕ) : ℤ) = ((a * sol.y.toNat ^ 2 : ℕ) : ℤ) := by
        push_cast
        rw [hyy, htt]
        rw [ht] at hp
        have h4 : (4 : ℤ) * (t * (t + 1)) = 4 * (a * sol.y ^ 2) := by linear_combination hp
        linear_combination mul_left_cancel₀ (by norm_num : (4 : ℤ) ≠ 0) h4
      exact_mod_cast this

section fund

variable {a : ℕ} {ε : Pell.Solution₁ (4 * (a : ℤ))} (hε : Pell.IsFundamental ε)
include hε

lemma y_nonneg (p : ℕ) : 0 ≤ (ε ^ p).y := by
  have := hε.y_strictMono.monotone (show (0 : ℤ) ≤ p by positivity)
  simpa using this

lemma y_pos (p : ℕ) (hp : 1 ≤ p) : 0 < (ε ^ p).y := by
  have := hε.y_strictMono (show (0 : ℤ) < p by exact_mod_cast hp)
  simpa using this

lemma x_lt (p q : ℕ) (hpq : p < q) : (ε ^ p).x < (ε ^ q).x := by
  have hy := hε.y_strictMono (show (p : ℤ) < q by exact_mod_cast hpq)
  simp only [zpow_natCast] at hy
  have h0 := y_nonneg hε p
  have hxp := Pell.Solution₁.x_pow_pos hε.x_pos p
  have hxq := Pell.Solution₁.x_pow_pos hε.x_pos q
  have ep := (ε ^ p).prop_x
  have eq := (ε ^ q).prop_x
  have hD : (0 : ℤ) < 4 * a := hε.d_pos
  by_contra hc
  push Not at hc
  have h1 : (ε ^ p).y ^ 2 < (ε ^ q).y ^ 2 := by nlinarith
  have h2 : (ε ^ q).x ^ 2 ≤ (ε ^ p).x ^ 2 := by nlinarith
  nlinarith

/-- J p: the j attached to ε^p. -/
noncomputable def J (ε : Pell.Solution₁ (4 * (a : ℤ))) (p : ℕ) : ℕ := (((ε ^ p).x - 1) / 2).toNat

omit hε in
lemma J_spec' (p : ℕ) (hx : 0 < (ε ^ p).x) (hy : 0 ≤ (ε ^ p).y) :
    (ε ^ p).x = 2 * (J ε p : ℤ) + 1 ∧ J ε p * (J ε p + 1) = a * ((ε ^ p).y.toNat) ^ 2 := by
  obtain ⟨j, hj1, hj2⟩ := jOf_spec (ε ^ p) hx hy
  have : J ε p = j := by
    unfold J
    rw [hj1]
    simp
  rw [this]
  exact ⟨hj1, hj2⟩

lemma J_spec (p : ℕ) :
    (ε ^ p).x = 2 * (J ε p : ℤ) + 1 ∧ J ε p * (J ε p + 1) = a * ((ε ^ p).y.toNat) ^ 2 :=
  J_spec' p (Pell.Solution₁.x_pow_pos hε.x_pos p) (y_nonneg hε p)

lemma J_strictMono : StrictMono (J ε) := by
  intro p q hpq
  have h := x_lt hε p q hpq
  rw [(J_spec hε p).1, (J_spec hε q).1] at h
  omega

lemma J_double (p : ℕ) : J ε (2 * p) = 4 * J ε p * (J ε p + 1) := by
  have h1 := (J_spec hε (2 * p)).1
  have h2 := (J_spec hε p).1
  have hp := (ε ^ p).prop_x
  rw [pow_mul', sq, Pell.Solution₁.x_mul] at h1
  have h3 : (2 : ℤ) * J ε (2 * p) = 2 * (4 * J ε p * (J ε p + 1)) := by
    linear_combination (-1 : ℤ) * h1 + (-1 : ℤ) * hp +
      2 * ((ε ^ p).x + 2 * (J ε p : ℤ) + 1) * h2
  have : (J ε (2 * p) : ℤ) = 4 * J ε p * (J ε p + 1) :=
    mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) h3
  exact_mod_cast this

lemma J_of_class (j s : ℕ) (h : j * (j + 1) = a * s ^ 2) : ∃ q, j = J ε q := by
  obtain ⟨q, hq⟩ := hε.eq_pow_of_nonneg (a := solOf a j s h)
    (by rw [solOf_x]; positivity) (by rw [solOf_y]; positivity)
  refine ⟨q, ?_⟩
  have := congrArg Pell.Solution₁.x hq
  rw [solOf_x, (J_spec hε q).1] at this
  omega

lemma A179682_J (p : ℕ) (hp : 1 ≤ p) (ha : Squarefree a) :
    A179682 (J ε p) = J ε (p + 1) := by
  have hc : (ε ^ p).y.toNat ≠ 0 := by
    have := y_pos hε p hp
    omega
  have hk : J ε p * (J ε p + 1) = ((ε ^ p).y.toNat) ^ 2 * a := by
    rw [(J_spec hε p).2]; ring
  have hcl := cl ha hc hk
  have hmem : J ε (p + 1) ∈ {k : ℕ | J ε p < k ∧ IsSquare (T k * T (J ε p))} :=
    ⟨J_strictMono hε (Nat.lt_succ_self p), (hcl _).2 ⟨_, (J_spec hε (p + 1)).2⟩⟩
  apply le_antisymm (Nat.sInf_le hmem)
  apply le_csInf ⟨_, hmem⟩
  rintro b ⟨hb1, hb2⟩
  obtain ⟨s, hs⟩ := (hcl b).1 hb2
  obtain ⟨q, rfl⟩ := J_of_class hε b s hs
  have : p < q := (J_strictMono hε).lt_iff_lt.mp hb1
  exact (J_strictMono hε).monotone (by omega)

lemma A033996_J (p : ℕ) : A033996 (J ε p) = J ε (2 * p) := by
  rw [J_double hε]
  unfold A033996
  have := two_T (J ε p)
  linarith

lemma inSeq_J (p : ℕ) (hp : 1 ≤ p) (ha : Squarefree a) : InSeq (J ε p) ↔ p ≠ 1 := by
  unfold InSeq
  rw [A179682_J hε p hp ha, A033996_J hε]
  rw [(J_strictMono hε).injective.ne_iff]
  omega

end fund

end A306415Proof

open A306415Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a306415.main := by
  intro m hm
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · left; exact ⟨0, by decide⟩
  obtain ⟨a, b, hab, ha⟩ := Nat.sq_mul_squarefree (m * (m + 1))
  have hb : b ≠ 0 := by
    rintro rfl
    simp at hab
    omega
  have hmab : m * (m + 1) = a * b ^ 2 := by rw [← hab]; ring
  let sm := solOf a m b hmab
  have hx1 : 1 < sm.x := by
    show 1 < (solOf a m b hmab).x
    rw [solOf_x]; omega
  obtain ⟨ε, hε⟩ := Pell.IsFundamental.exists_of_not_isSquare
    (Pell.Solution₁.d_pos_of_one_lt_x hx1) (Pell.Solution₁.d_nonsquare_of_one_lt_x hx1)
  obtain ⟨n, hn⟩ := hε.eq_pow_of_nonneg (a := sm) (by omega)
    (by show 0 ≤ (solOf a m b hmab).y; rw [solOf_y]; positivity)
  have hJn : J ε n = m := by
    have := congrArg Pell.Solution₁.x hn
    rw [show sm.x = 2 * (m : ℤ) + 1 from solOf_x a m b hmab, (J_spec hε n).1] at this
    omega
  have hn1 : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · exfalso
      have := congrArg Pell.Solution₁.x hn
      rw [pow_zero, Pell.Solution₁.x_one] at this
      omega
    · exact h
  rw [← hJn] at hm ⊢
  have hn2 : n ≠ 1 := (inSeq_J hε n hn1 ha).mp hm
  rcases Nat.even_or_odd' n with ⟨r, rfl | rfl⟩
  · left
    exact ⟨J ε r, (A033996_J hε r).symm⟩
  · right
    refine ⟨J ε (2 * r), (inSeq_J hε (2 * r) (by omega) ha).mpr (by omega), ?_⟩
    rw [A179682_J hε (2 * r) (by omega) ha]
