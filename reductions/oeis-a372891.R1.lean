import OMAStatements.S_oeis_a372891
import Mathlib

/-!
# Residue classes and initial conditions for A372891

For primes outside 1 modulo 8, the odd part of the Euler exponent makes
the tail accessible from concrete small residues. The class 3 modulo 8
is excluded. The class 5 modulo 8 has a square at -3 and starts its
periodic quadratic-residue test at F_2, forcing 13 modulo 24.
The class 7 modulo 8 includes F_0 and F_1 in its periodic residue test,
forcing 71 or 119 modulo 120. In this last class, multiplying the
earlier Fermat residues gives that 2^(2^k)-1 is a square for each k.
Thus 2^(2^k+1) cannot be 1, since it would make -1 a square.

Credit the standard Fermat-period method presented by Müller (JIS 10 (2007), Article 07.9.4), and the desk note 604204 by
@walterreade for the 3 modulo 8 obstruction. The two narrower residue
classes and the inverse-power obstruction are the additional restrictions.
-/


namespace AntiEliteTail

private theorem odd_mod_period (h : ℕ) (ho : Odd h) (N : ℕ) :
    ∃ k ≥ N, ∃ d, Odd d ∧ 2^k = 1+h*d := by
  have ht : 0 < h.totient := Nat.totient_pos.mpr (by rcases ho with ⟨a,ha⟩; omega)
  let k := h.totient * (N+1)
  have hk : N < k := by
    have := Nat.mul_le_mul_right (N+1) (show 1 ≤ h.totient by omega)
    dsimp [k]
    omega
  have he := (Nat.ModEq.pow_totient ho.coprime_two_left).pow (N+1)
  rw [← pow_mul, one_pow] at he
  change 2^k ≡ 1 [MOD h] at he
  obtain ⟨d, hd⟩ := he.symm.dvd'
  have hp : 0 < 2^k := by positivity
  have hh : 2^k = 1 + h*d := by omega
  have hEven : 2 ∣ 2^k := dvd_pow_self _ (by omega : k ≠ 0)
  have hdOdd : Odd d := by
    by_contra hd
    have ev : 2 ∣ h*d := dvd_mul_of_dvd_right (even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hd)) h
    omega
  exact ⟨k,hk.le,d,hdOdd,hh⟩

private theorem two_euler {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    (p % 8 = 3 ∨ p % 8 = 5) → (2 : ZMod p) ^ (p/2) = -1 := by
  intro hr
  have h := legendreSym.eq_pow p 2
  rw [legendreSym.at_two hp, ZMod.χ₈_nat_eq_if_mod_eight] at h
  have hm : p % 2 = 1 := (Nat.Prime.mod_two_eq_one_iff_ne_two Fact.out).mpr hp
  rcases hr with hr | hr <;> simpa [hr, hm] using h.symm

private theorem two_euler_seven {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (hr : p % 8 = 7) :
    (2 : ZMod p) ^ (p/2) = 1 := by
  have h := legendreSym.eq_pow p 2
  rw [legendreSym.at_two hp, ZMod.χ₈_nat_eq_if_mod_eight] at h
  have hm : p % 2 = 1 := (Nat.Prime.mod_two_eq_one_iff_ne_two Fact.out).mpr hp
  simpa [hr, hm] using h.symm

private theorem cast_fermat {p i : ℕ} : (Nat.fermatNumber i : ZMod p) = (2 : ZMod p)^(2^i) + 1 := by
  simp [Nat.fermatNumber]

theorem no_three {p : ℕ} [Fact p.Prime] (hr : p % 8 = 3)
    (he : ∃ N, ∀ n ≥ N, IsSquare (Nat.fermatNumber n : ZMod p)) : False := by
  have hp : p ≠ 2 := by omega
  let h := p / 2
  have ho : Odd h := Nat.odd_iff.mpr (by dsimp [h]; omega)
  obtain ⟨N,hN⟩ := he
  obtain ⟨k,hk,d,hd,hkd⟩ := odd_mod_period h ho N
  have fe := hN k hk
  have hpow : (2 : ZMod p)^h = -1 := two_euler hp (Or.inl hr)
  have ha : (Nat.fermatNumber k : ZMod p) = -1 := by
    rw [cast_fermat,hkd,pow_add,pow_mul,hpow,hd.neg_one_pow]
    ring
  rw [ha] at fe
  exact (ZMod.exists_sq_eq_neg_one_iff.mp fe) (by omega)

theorem five_minus_three {p : ℕ} [Fact p.Prime] (hr : p % 8 = 5)
    (he : ∃ N, ∀ n ≥ N, IsSquare (Nat.fermatNumber n : ZMod p)) : IsSquare (-3 : ZMod p) := by
  have hp : p ≠ 2 := by omega
  let h := p / 4
  have ho : Odd h := Nat.odd_iff.mpr (by dsimp [h]; omega)
  obtain ⟨N,hN⟩ := he
  obtain ⟨k,hk,d,hd,hkd⟩ := odd_mod_period h ho N
  have fe := hN (k+1) (by omega)
  have half : p/2 = 2*h := by dsimp [h]; omega
  have hpow : (2 : ZMod p)^(2*h) = -1 := by
    rw [← half]
    exact two_euler hp (Or.inr hr)
  have ha : (Nat.fermatNumber (k+1) : ZMod p) = -3 := by
    rw [cast_fermat,pow_succ,hkd,show (1+h*d)*2 = 2+(2*h)*d by ring,
      pow_add,pow_mul,hpow,hd.neg_one_pow]
    ring
  rwa [ha] at fe

theorem seven_all_square {p : ℕ} [Fact p.Prime] (hr : p % 8 = 7)
    (he : ∃ N, ∀ n ≥ N, IsSquare (Nat.fermatNumber n : ZMod p)) :
    ∀ i, IsSquare (Nat.fermatNumber i : ZMod p) := by
  have hp : p ≠ 2 := by omega
  let h := p / 2
  have ho : Odd h := Nat.odd_iff.mpr (by dsimp [h]; omega)
  obtain ⟨N,hN⟩ := he
  obtain ⟨k,hk,d,hd,hkd⟩ := odd_mod_period h ho N
  have hpow : (2 : ZMod p)^h = 1 := two_euler_seven hp hr
  intro i
  have fe := hN (k+i) (by omega)
  have ha : (Nat.fermatNumber (k+i) : ZMod p) = (Nat.fermatNumber i : ZMod p) := by
    rw [cast_fermat,cast_fermat,pow_add (2:ℕ),hkd,show (1+h*d)*2^i = 2^i + h*(d*2^i) by ring,
      pow_add,pow_mul,hpow,one_pow,mul_one]
  rwa [ha] at fe

theorem seven_no_inverse {p : ℕ} [Fact p.Prime] (hr : p % 8 = 7)
    (he : ∃ N, ∀ n ≥ N, IsSquare (Nat.fermatNumber n : ZMod p)) :
    ∀ k, (2 : ZMod p)^(2^k+1) ≠ 1 := by
  have hs := seven_all_square hr he
  have hh (k : ℕ) : IsSquare ((2 : ZMod p)^(2^k)-1) := by
    induction k with
    | zero =>
      refine ⟨1, ?_⟩
      norm_num
    | succ k ih =>
      have hk := hs k
      rw [cast_fermat] at hk
      rw [pow_succ (2:ℕ),pow_mul]
      rw [show ((2 : ZMod p)^(2^k))^2 - 1 =
        ((2 : ZMod p)^(2^k)-1)*((2 : ZMod p)^(2^k)+1) by ring]
      exact ih.mul hk
  intro k hk
  have hs2 : IsSquare (2 : ZMod p) := (ZMod.exists_sq_eq_two_iff (by omega)).mpr (Or.inr hr)
  have hn := hs2.mul (hh k)
  rw [mul_sub, ← pow_succ', hk, mul_one, show (1:ZMod p)-2 = -1 by ring] at hn
  exact (ZMod.exists_sq_eq_neg_one_iff.mp hn) (by omega)

theorem five_all_tail {p : ℕ} [Fact p.Prime] (hr : p % 8 = 5)
    (he : ∃ N, ∀ n ≥ N, IsSquare (Nat.fermatNumber n : ZMod p)) :
    ∀ i ≥ 2, IsSquare (Nat.fermatNumber i : ZMod p) := by
  have hp : p ≠ 2 := by omega
  let h := p / 4
  have ho : Odd h := Nat.odd_iff.mpr (by dsimp [h]; omega)
  obtain ⟨N,hN⟩ := he
  obtain ⟨k,hk,d,hd,hkd⟩ := odd_mod_period h ho N
  have half : p/2 = 2*h := by dsimp [h]; omega
  have hpow : (2 : ZMod p)^(2*h) = -1 := by
    rw [← half]
    exact two_euler hp (Or.inr hr)
  have hfour : (2 : ZMod p)^(4*h) = 1 := by
    rw [show 4*h = (2*h)*2 by omega, pow_mul, hpow]
    ring
  intro i hi
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi
  have fe := hN (k+(2+j)) (by omega)
  have ha : (Nat.fermatNumber (k+(2+j)) : ZMod p) = (Nat.fermatNumber (2+j) : ZMod p) := by
    rw [cast_fermat,cast_fermat,pow_add (2:ℕ),hkd,pow_add (2:ℕ) 2 j]
    norm_num only
    have hv : (2 : ZMod p)^((4*h)*(d*2^j)) = 1 := by rw [pow_mul,hfour,one_pow]
    rw [show (1+h*d)*(4*2^j) = 4*2^j + (4*h)*(d*2^j) by ring,
      pow_add (2 : ZMod p),hv,mul_one]
  rwa [ha] at fe

private theorem legendreThree {p : ℕ} (hp : p.Prime) (hbig : 3 < p) :
    @legendreSym 3 ⟨by decide⟩ (p : ℤ) = if p % 3 = 1 then 1 else -1 := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hmod : p % 3 ≠ 0 := by
    intro hz
    have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero hz
    have := hp.eq_one_or_self_of_dvd 3 hd
    omega
  rw [legendreSym.mod 3, ← Int.natCast_mod]
  have ht : legendreSym 3 2 = -1 := by
    rw [legendreSym.at_two (by decide), ZMod.χ₈_nat_eq_if_mod_eight]
    decide
  rcases (show p % 3 = 1 ∨ p % 3 = 2 by omega) with h | h <;> simp [h, ht]

theorem five_residue {p : ℕ} [Fact p.Prime] (hbig : 3 < p) (hr : p % 8 = 5)
    (he : ∃ N, ∀ n ≥ N, IsSquare (Nat.fermatNumber n : ZMod p)) : p % 24 = 13 := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hp : p ≠ 2 := by omega
  have hz : (3 : ZMod p) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 3 p).mp h
    exact (not_le_of_gt hbig) (Nat.le_of_dvd (by decide) hd)
  have hs : IsSquare (3 : ZMod p) := by
    have hf := five_minus_three hr he
    have hn : IsSquare (-1 : ZMod p) := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
    rw [show (3 : ZMod p) = (-1)*(-3) by ring]
    exact hn.mul hf
  have hl : legendreSym p 3 = 1 := (legendreSym.eq_one_iff p (by simpa using hz)).2 (by simpa using hs)
  have hq : legendreSym 3 p = legendreSym p 3 :=
    legendreSym.quadratic_reciprocity_one_mod_four (p := p) (q := 3) (by omega) (by decide)
  rw [hl,legendreThree Fact.out hbig] at hq
  by_cases h : p % 3 = 1
  · omega
  · simp [h] at hq

theorem seven_residue {p : ℕ} [Fact p.Prime] (hbig : 3 < p) (hr : p % 8 = 7)
    (he : ∃ N, ∀ n ≥ N, IsSquare (Nat.fermatNumber n : ZMod p)) : p % 24 = 23 := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hz : (3 : ZMod p) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 3 p).mp h
    exact (not_le_of_gt hbig) (Nat.le_of_dvd (by decide) hd)
  have hs : IsSquare (3 : ZMod p) := by
    have hh := seven_all_square hr he 0
    rw [cast_fermat] at hh
    norm_num at hh
    exact hh
  have hl : legendreSym p 3 = 1 := (legendreSym.eq_one_iff p (by simpa using hz)).2 (by simpa using hs)
  have hq : legendreSym 3 p = -legendreSym p 3 :=
    legendreSym.quadratic_reciprocity_three_mod_four (p := p) (q := 3) (by omega) (by decide)
  rw [hl,legendreThree Fact.out hbig] at hq
  have hmod : p % 3 ≠ 0 := by
    intro hz
    have := (Fact.out : p.Prime).eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero hz)
    omega
  by_cases h : p % 3 = 1
  · simp [h] at hq
  · omega

theorem seven_residue120 {p : ℕ} [Fact p.Prime] (hbig : 5 < p) (hr : p % 8 = 7)
    (he : ∃ N, ∀ n ≥ N, IsSquare (Nat.fermatNumber n : ZMod p)) :
    p % 120 = 71 ∨ p % 120 = 119 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hz : (5 : ZMod p) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 5 p).mp h
    exact (not_le_of_gt hbig) (Nat.le_of_dvd (by decide) hd)
  have hs : IsSquare (5 : ZMod p) := by
    have hh := seven_all_square hr he 1
    rw [cast_fermat] at hh
    norm_num at hh
    exact hh
  have hl : legendreSym p 5 = 1 := (legendreSym.eq_one_iff p (by simpa using hz)).2 (by simpa using hs)
  have hq : legendreSym p 5 = legendreSym 5 p :=
    legendreSym.quadratic_reciprocity_one_mod_four (p := 5) (q := p) (by decide) (by omega)
  rw [hl, eq_comm] at hq
  have hpw := legendreSym.eq_pow 5 (p : ℤ)
  rw [hq] at hpw
  have hre : ∀ a : ZMod 5, a^2=1 → a.val=1 ∨ a.val=4 := by decide
  have hm5 := hre (p : ZMod 5) (by simpa using hpw.symm)
  simp only [ZMod.val_natCast] at hm5
  have hm24 := seven_residue (by omega : 3 < p) hr he
  omega

theorem no_fermat_factor {p : ℕ} (hp : p.Prime) (hl : 5 < p) (h8 : p % 8 ≠ 1) :
    ∀ m, ¬ p ∣ Nat.fermatNumber m := by
  intro m hd
  by_cases hm : m ≤ 1
  · interval_cases m <;> norm_num [Nat.fermatNumber] at hd <;>
      exact (not_le_of_gt hl) (le_trans (Nat.le_of_dvd (by decide) hd) (by decide))
  · obtain ⟨k,hk⟩ := Nat.fermat_primeFactors_one_lt m p (by omega) hp hd
    have hdiv : 8 ∣ 2^(m+2) := pow_dvd_pow 2 (by omega : 3 ≤ m+2)
    have ht : 8 ∣ k * 2^(m+2) := dvd_mul_of_dvd_right hdiv k
    have hmod := Nat.mod_eq_zero_of_dvd ht
    apply h8
    rw [hk,Nat.add_mod,hmod]

end AntiEliteTail

namespace OMA.R_oeis_a372891_R1

open OMA.S_oeis_a372891 AntiEliteTail

/-- The 5 modulo 8 branch with its stronger residue and an exact tail origin. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 97 ≤ p → p % 24 = 13 →
  ¬ (∀ i ≥ 2, IsSquare (Nat.fermatNumber i : ZMod p))

/-- The 7 modulo 8 branch, with a stronger residue and no inverse-power index. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 97 ≤ p → (p % 120 = 71 ∨ p % 120 = 119) →
  (∀ k, (2 : ZMod p)^(2^k+1) ≠ 1) →
  ¬ (∀ i, IsSquare (Nat.fermatNumber i : ZMod p))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a372891.main := by
  intro h1 h2 p hp hlarge he _
  let : Fact p.Prime := ⟨hp⟩
  have ho := (Nat.Prime.mod_two_eq_one_iff_ne_two hp).mpr (by omega)
  rcases (show p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 by omega) with
    h | h | h | h
  · exact h
  · exact (no_three h he).elim
  · exact (h1 p hp hlarge (five_residue (by omega) h he) (five_all_tail h he)).elim
  · exact (h2 p hp hlarge (seven_residue120 (by omega) h he)
      (seven_no_inverse h he) (seven_all_square h he)).elim

/-- The two restricted branches are also necessary for the original claim. -/
theorem converse (hh : type_of% @OMA.S_oeis_a372891.main) : H1 ∧ H2 := by
  constructor
  · intro p hp hlarge hr htail
    have hbad : p % 8 ≠ 1 := by omega
    exact hbad (hh p hp hlarge ⟨2,htail⟩ (no_fermat_factor hp (by omega) hbad))
  · intro p hp hlarge hr _ hall
    have hbad : p % 8 ≠ 1 := by omega
    exact hbad (hh p hp hlarge ⟨0,fun i _ => hall i⟩ (no_fermat_factor hp (by omega) hbad))

end OMA.R_oeis_a372891_R1
