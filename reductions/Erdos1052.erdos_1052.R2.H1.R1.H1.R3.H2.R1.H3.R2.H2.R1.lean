import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3_H2_R1_H3_R2
import Mathlib

/-!
# Exterior contributions from primes shared by the seed and odd shifts

The seed supplies one copy of each counted prime. The odd shifts from
counted primes of size at least 17 contribute at most two powers of 2
each. Internal valuation capacities then bound the product of these
counted primes by the square of its exterior odd part. The two bounds
concern the simple destinations, which contribute one copy each, and
the repeated destinations outside the large counted set.
-/

-- Credit: @cfopuser
-- Uses: #51428, #68544, #92431, #99358, desk note #227114

open scoped BigOperators

open scoped BigOperators

namespace OMA.SeedOnceExteriorAdapter

theorem shift_valuation {n : ℕ} (s : Finset ℕ) (p : ℕ) :
    (∏ q ∈ s, (1 + q ^ n.factorization q)).factorization p =
      ∑ q ∈ s, (1 + q ^ n.factorization q).factorization p := by
  refine Finset.induction_on s ?_ ?_
  · simp
  · intro q s hq ih
    have hne : ∏ r ∈ s, (1 + r ^ n.factorization r) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun _ _ => by positivity
    rw [Finset.prod_insert hq, Finset.sum_insert hq,
      Nat.factorization_mul (by positivity) hne, Finsupp.add_apply, ih]

theorem seed_once_valuation_and_capacity {n p : ℕ} {T : Finset ℕ} (hn : n ≠ 0)
    (hprod : ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) = 2 * n)
    (htwo : 2 ∈ n.primeFactors) (hp : p.Prime) (hp2 : p ≠ 2)
    (hseed : (1 + 2 ^ n.factorization 2).factorization p = 1)
    (hQ : p ∣ ∏ q ∈ n.primeFactors.erase 2, (1 + q ^ n.factorization q))
    (hT : T ⊆ n.primeFactors.erase 2) :
    p ∈ n.primeFactors ∧ 2 ≤ n.factorization p ∧
      (∑ q ∈ T, (1 + q ^ n.factorization q).factorization p) ≤ n.factorization p - 1 := by
  let Q := ∏ q ∈ n.primeFactors.erase 2, (1 + q ^ n.factorization q)
  have hQ0 : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => by positivity
  have hnot : ¬ p ∣ 2 := fun hd => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
  have hbal : (1 + 2 ^ n.factorization 2) * Q = 2 * n := by
    rw [← hprod]
    simpa only [Q, mul_comm] using
      (Finset.prod_erase_mul n.primeFactors (fun q => 1 + q ^ n.factorization q) htwo)
  have hval : 1 + Q.factorization p = n.factorization p := by
    have h := congrArg (fun m : ℕ => m.factorization p) hbal
    simpa only [Nat.factorization_mul (by positivity : 1 + 2 ^ n.factorization 2 ≠ 0) hQ0,
      Nat.factorization_mul (by decide : 2 ≠ 0) hn, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnot, zero_add, hseed] using h
  have hqpos := hp.factorization_pos_of_dvd hQ0 hQ
  have hpVal : 2 ≤ n.factorization p := by omega
  have hpd : p ∣ n := (hp.dvd_iff_one_le_factorization hn).mpr (by omega)
  have hc : (∑ q ∈ T, (1 + q ^ n.factorization q).factorization p) ≤ Q.factorization p := by
    dsimp only [Q]
    rw [shift_valuation]
    exact Finset.sum_le_sum_of_subset hT
  exact ⟨Nat.mem_primeFactors.mpr ⟨hp, hpd, hn⟩, hpVal, by omega⟩

theorem shift_product_odd_support {n p : ℕ} {T : Finset ℕ} (hn : n ≠ 0)
    (hprod : ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) = 2 * n)
    (hT : T ⊆ n.primeFactors) (hp2 : p ≠ 2)
    (hp : p ∈ (∏ q ∈ T, (1 + q ^ n.factorization q)).primeFactors) :
    p ∈ n.primeFactors := by
  obtain ⟨hprime, hd, _⟩ := Nat.mem_primeFactors.mp hp
  have hd' := hd.trans (Finset.prod_dvd_prod_of_subset _ _ _ hT)
  rw [hprod] at hd'
  exact Nat.mem_primeFactors.mpr ⟨hprime,
    (hprime.dvd_mul.mp hd').resolve_left (fun h =>
      hp2 ((Nat.prime_dvd_prime_iff_eq hprime Nat.prime_two).mp h)), hn⟩

theorem small_prime_product {U : Finset ℕ} (hU : ∀ p ∈ U, p.Prime ∧ p ≤ 16) :
    ∏ p ∈ U, p ≤ Nat.factorial 16 := by
  have hsub : U ⊆ (Nat.factorial 16).primeFactors := by
    intro p hp
    obtain ⟨hpp, hp16⟩ := hU p hp
    exact Nat.mem_primeFactors.mpr ⟨hpp, Nat.dvd_factorial hpp.pos hp16,
      (Nat.factorial_pos 16).ne'⟩
  have hprod : ∏ p ∈ (Nat.factorial 16).primeFactors, p ^ (Nat.factorial 16).factorization p =
      Nat.factorial 16 := by
    rw [← Nat.support_factorization]
    exact Nat.factorization_prod_pow_eq_self (Nat.factorial_pos 16).ne'
  have hpoint : (∏ p ∈ U, p) ∣ ∏ p ∈ U, p ^ (Nat.factorial 16).factorization p := by
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    exact dvd_pow_self p ((hU p hp).1.factorization_pos_of_dvd
      (Nat.factorial_pos 16).ne' (Nat.dvd_factorial (hU p hp).1.pos (hU p hp).2)).ne'
  have htotal := hpoint.trans (Finset.prod_dvd_prod_of_subset _ _ _ hsub)
  rw [hprod] at htotal
  exact Nat.le_of_dvd (Nat.factorial_pos 16) htotal

end OMA.SeedOnceExteriorAdapter

open scoped BigOperators

namespace OMA.SeedOnceExterior

private theorem factorization_prod_at {T : Finset ℕ} {f : ℕ → ℕ}
    (hf : ∀ q ∈ T, f q ≠ 0) (p : ℕ) :
    (∏ q ∈ T, f q).factorization p = ∑ q ∈ T, (f q).factorization p := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert q T hq ih =>
    have hT : ∀ r ∈ T, f r ≠ 0 := fun r hr => hf r (Finset.mem_insert_of_mem hr)
    rw [Finset.prod_insert hq, Finset.sum_insert hq,
      Nat.factorization_mul (hf q (Finset.mem_insert_self q T)) (Finset.prod_ne_zero_iff.mpr hT),
      Finsupp.add_apply, ih hT]

private theorem two_pow_sum {T : Finset ℕ} (d : ℕ → ℕ) :
    (2 : ℕ)^(∑ q ∈ T, d q) = ∏ q ∈ T, (2 : ℕ)^d q := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert q T hq ih => rw [Finset.sum_insert hq, Finset.prod_insert hq, pow_add, ih]

/-- The exterior is the part of a nonzero mass supported outside the selected primes and 2. -/
theorem split_exterior_multiplicities {M : ℕ} {T : Finset ℕ} (hM : M ≠ 0) (hTwo : 2 ∉ T) :
    M = 2^M.factorization 2 * (∏ p ∈ T, p^M.factorization p) *
      (∏ p ∈ M.primeFactors.filter (fun p => p ≠ 2 ∧ p ∉ T), p^M.factorization p) := by
  classical
  let f (p : ℕ) := p^M.factorization p
  let U := M.primeFactors.filter (fun p => p ≠ 2)
  let I := U.filter (fun p => p ∈ T)
  let O := M.primeFactors.filter (fun p => p ≠ 2 ∧ p ∉ T)
  have hZero {p : ℕ} (h : p ∉ M.primeFactors) : M.factorization p = 0 := by
    by_cases hh : M.factorization p = 0
    · exact hh
    · have hm : p ∈ M.factorization.support := Finsupp.mem_support_iff.mpr hh
      rw [Nat.support_factorization] at hm
      exact (h hm).elim
  have h2Part : ∏ p ∈ M.primeFactors.filter (fun p => p = 2), f p = 2^M.factorization 2 := by
    by_cases hm : 2 ∈ M.primeFactors
    · have he : M.primeFactors.filter (fun p => p = 2) = {2} := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨And.right, fun hp => ⟨hp.symm ▸ hm,hp⟩⟩
      rw [he, Finset.prod_singleton]
    · have he : M.primeFactors.filter (fun p => p = 2) = ∅ := by
        apply Finset.not_nonempty_iff_eq_empty.mp
        rintro ⟨p,hp⟩
        obtain ⟨hpm, rfl⟩ := Finset.mem_filter.mp hp
        exact hm hpm
      rw [he, Finset.prod_empty, hZero hm, pow_zero]
  have hProd : ∏ p ∈ M.primeFactors, f p = M := by
    have h : M.factorization.prod (· ^ ·) = M := by
      first
      | exact Nat.prod_factorization_pow_eq_self hM
      | exact Nat.factorization_prod_pow_eq_self hM
    rwa [Finsupp.prod, Nat.support_factorization] at h
  have hFirst : 2^M.factorization 2 * (∏ p ∈ U, f p) = M := by
    have h := Finset.prod_filter_mul_prod_filter_not M.primeFactors (fun p => p = 2) f
    rw [h2Part,hProd] at h
    exact h
  have hI : I ⊆ T := fun p hp => (Finset.mem_filter.mp hp).2
  have hIProd : ∏ p ∈ I, f p = ∏ p ∈ T, f p := by
    apply Finset.prod_subset hI
    intro p hp hno
    have hM' : p ∉ M.primeFactors := by
      intro hm
      have hp2 : p ≠ 2 := fun h => hTwo (h ▸ hp)
      exact hno (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hm,hp2⟩,hp⟩)
    simp only [f,hZero hM',pow_zero]
  have hO : U.filter (fun p => p ∉ T) = O := by
    ext p
    simp only [U,O,Finset.mem_filter,and_assoc]
  have hSecond : (∏ p ∈ T, f p) * (∏ p ∈ O, f p) = ∏ p ∈ U, f p := by
    have h := Finset.prod_filter_mul_prod_filter_not U (fun p => p ∈ T) f
    change (∏ p ∈ I, f p) * (∏ p ∈ U.filter (fun p => p ∉ T), f p) = _ at h
    rwa [hIProd,hO] at h
  change M = 2^M.factorization 2 * (∏ p ∈ T, f p) * (∏ p ∈ O, f p)
  rw [Nat.mul_assoc,hSecond,hFirst]

private theorem target_prod_le_exterior_sq_of_factor {T : Finset ℕ} {e : ℕ → ℕ} {D : ℕ}
    (hP : ∀ q ∈ T, 17 ≤ q ∧ 1 ≤ e q)
    (hFac : let M := ∏ q ∈ T, (1+q^e q);
      M = 2^M.factorization 2 * (∏ q ∈ T, q^M.factorization q) * D)
    (hTwo : let M := ∏ q ∈ T, (1+q^e q); 2^M.factorization 2 ≤ 4^T.card)
    (hCap : let M := ∏ q ∈ T, (1+q^e q); ∀ q ∈ T, M.factorization q ≤ e q-1) :
    (∏ q ∈ T, q) ≤ D^2 := by
  let M := ∏ q ∈ T, (1+q^e q)
  let A := ∏ q ∈ T, q
  let C := ∏ q ∈ T, q^(e q-1)
  change M = 2^M.factorization 2 * (∏ q ∈ T, q^M.factorization q) * D at hFac
  change 2^M.factorization 2 ≤ 4^T.card at hTwo
  change ∀ q ∈ T, M.factorization q ≤ e q-1 at hCap
  have hA0 : 0 < A := Finset.prod_pos fun q hq => (show 0 < 17 by decide).trans_le (hP q hq).1
  have hC0 : 0 < C := Finset.prod_pos fun q hq => pow_pos ((show 0 < 17 by decide).trans_le (hP q hq).1) _
  have hAC : A*C = ∏ q ∈ T, q^e q := by
    dsimp [A,C]
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro q hq
    calc
      _ = q^(1+(e q-1)) := by rw [pow_add,pow_one]
      _ = _ := by rw [Nat.add_sub_of_le (hP q hq).2]
  have hAM : A*C ≤ M := by
    rw [hAC]
    exact Finset.prod_le_prod (fun q _ => Nat.zero_le _) (fun q _ => by omega)
  have hIC : (∏ q ∈ T, q^M.factorization q) ≤ C := by
    apply Finset.prod_le_prod (fun q _ => Nat.zero_le _)
    intro q hq
    exact pow_le_pow_right₀ ((show 1 ≤ 17 by decide).trans (hP q hq).1) (hCap q hq)
  have hAL : A ≤ 4^T.card*D := by
    have h : A*C ≤ (4^T.card*D)*C := calc
      A*C ≤ M := hAM
      _ = _ := hFac
      _ ≤ (4^T.card*C)*D := Nat.mul_le_mul_right D (Nat.mul_le_mul hTwo hIC)
      _ = _ := by ring
    exact Nat.le_of_mul_le_mul_right h hC0
  have hTwoSq : (4^T.card)^2 ≤ A := by
    rw [←pow_mul,Nat.mul_comm T.card 2,pow_mul,show (4 : ℕ)^2=16 by decide]
    have h := Finset.prod_le_prod (s := T) (f := fun _ => (16 : ℕ))
      (g := fun q => q) (fun _ _ => Nat.zero_le _) (fun q hq => (show 16 ≤ 17 by decide).trans (hP q hq).1)
    simpa only [Finset.prod_const] using h
  have hAS : A*A ≤ D^2*A := by
    calc
      A*A = A^2 := by rw [pow_two]
      _ ≤ (4^T.card*D)^2 := Nat.pow_le_pow_left hAL 2
      _ = (4^T.card)^2*D^2 := by rw [mul_pow]
      _ ≤ A*D^2 := Nat.mul_le_mul_right _ hTwoSq
      _ = _ := Nat.mul_comm _ _
  exact Nat.le_of_mul_le_mul_right hAS hA0

/-- Every selected once-seeded core factor is covered collectively by the
square of the odd exterior product of their shifts. -/
theorem target_prod_le_exterior_sq {T : Finset ℕ} {e : ℕ → ℕ}
    (hP : ∀ q ∈ T, q.Prime ∧ 17 ≤ q) (hE : ∀ q ∈ T, 1 ≤ e q)
    (hCapacity : ∀ p ∈ T, (∑ q ∈ T, (1+q^e q).factorization p) ≤ e p-1)
    (hTwo : ∀ q ∈ T, 2^(1+q^e q).factorization 2 ≤ 4) :
    let M := ∏ q ∈ T, (1+q^e q)
    (∏ q ∈ T, q) ≤ (∏ p ∈ M.primeFactors.filter (fun p => p ≠ 2 ∧ p ∉ T), p^M.factorization p)^2 := by
  let f (q : ℕ) := 1+q^e q
  let M := ∏ q ∈ T, f q
  let D := ∏ p ∈ M.primeFactors.filter (fun p => p ≠ 2 ∧ p ∉ T), p^M.factorization p
  have hT0 : 2 ∉ T := fun h => by have := (hP 2 h).2; omega
  have hf (q : ℕ) : f q ≠ 0 := by dsimp [f]; positivity
  have hM := Finset.prod_ne_zero_iff.mpr (fun q (_ : q ∈ T) => hf q)
  have hFac := split_exterior_multiplicities hM hT0
  have hPow : 2^M.factorization 2 ≤ (4 : ℕ)^T.card := by
    dsimp only [M]
    rw [factorization_prod_at (fun q _ => hf q), two_pow_sum]
    have h := Finset.prod_le_prod (s := T) (f := fun q => (2 : ℕ)^(f q).factorization 2)
      (g := fun _ => (4 : ℕ)) (fun q _ => Nat.zero_le _) hTwo
    simpa only [Finset.prod_const] using h
  have hCap (q : ℕ) (hq : q ∈ T) : M.factorization q ≤ e q-1 := by
    dsimp only [M]
    rw [factorization_prod_at (fun q _ => hf q)]
    exact hCapacity q hq
  exact target_prod_le_exterior_sq_of_factor (D := D) (fun q hq => ⟨(hP q hq).2,hE q hq⟩) hFac hPow hCap

end OMA.SeedOnceExterior

namespace OMA.SeedOnceExterior

theorem seed_prime_not_seven_mod_eight {a p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : p ∣ (2 : ℕ)^a+1) : p%8 ≠ 7 := by
  letI : Fact p.Prime := ⟨hp⟩
  intro hp8
  have hCast : (↑((2 : ℕ)^a+1) : ZMod p) = 0 := by
    obtain ⟨c,hc⟩ := hd
    rw [hc, Nat.cast_mul, ZMod.natCast_self, zero_mul]
  push_cast at hCast
  have hPow : (2 : ZMod p)^a = -1 := eq_neg_of_add_eq_zero_left hCast
  have hSq : IsSquare (2 : ZMod p) := (ZMod.exists_sq_eq_two_iff hp2).mpr (Or.inr hp8)
  have hMinus := hSq.pow a
  rw [hPow] at hMinus
  exact (ZMod.exists_sq_eq_neg_one_iff.mp hMinus) (by omega)

/-- A shift from any odd binary-seed prime has two-part at most four. -/
theorem seed_shift_two_part_le_four {a p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : p ∣ (2 : ℕ)^a+1) : (2 : ℕ)^(1+p^e).factorization 2 ≤ 4 := by
  have hNo7 := seed_prime_not_seven_mod_eight hp hp2 hd
  have hOdd := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have hResidues : p%8=1 ∨ p%8=3 ∨ p%8=5 := by omega
  have hSquare : p^2%8=1 := by
    rw [Nat.pow_mod]
    rcases hResidues with h | h | h <;> rw [h]
  have hEven (k : ℕ) : p^(2*k)%8=1 := by
    rw [pow_mul, Nat.pow_mod, hSquare, one_pow, show (1 : ℕ)%8=1 by decide]
  have hOddPow (k : ℕ) : p^(2*k+1)%8=p%8 := by
    rw [pow_succ, Nat.mul_mod, hEven, one_mul, Nat.mod_mod]
  have hPow7 : p^e%8 ≠ 7 := by
    by_cases he : e%2=0
    · have he' : e=2*(e/2) := by omega
      rw [he',hEven]
      decide
    · have he' : e=2*(e/2)+1 := by omega
      rw [he',hOddPow]
      exact hNo7
  have hDiv : ¬ (2 : ℕ)^3 ∣ 1+p^e := by
    intro hh
    have hMod := Nat.mod_eq_zero_of_dvd (show 8 ∣ 1+p^e from hh)
    rw [Nat.add_mod] at hMod
    have hBound := Nat.mod_lt (p^e) (by decide : 0 < 8)
    omega
  have hVal : (1+p^e).factorization 2 ≤ 2 := by
    have hNo := (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity : 1+p^e ≠ 0)).not.mp hDiv
    omega
  exact pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) hVal

end OMA.SeedOnceExterior

open scoped BigOperators

namespace OMA.SeedOnceExterior

theorem simple_exterior_product_eq_filter {n M : ℕ} {S : Finset ℕ}
    (hn : n ≠ 0) (hM : M ≠ 0) (hD : M ∣ 2 * n)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ n.factorization p = 1) :
    (∏ p ∈ S, p ^ M.factorization p) = ∏ p ∈ S.filter (fun p => p ∣ M), p := by
  classical
  have hval (p : ℕ) (hp : p ∈ S) : M.factorization p ≤ 1 := by
    obtain ⟨hprime, hp2, hsimple⟩ := hS p hp
    have hnot : ¬ p ∣ 2 := fun h =>
      hp2 ((Nat.prime_dvd_prime_iff_eq hprime Nat.prime_two).mp h)
    have hle := (Nat.factorization_le_iff_dvd hM (mul_ne_zero (by decide) hn)).mpr hD p
    simpa only [Nat.factorization_mul (by decide : 2 ≠ 0) hn, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnot, zero_add, hsimple] using hle
  symm
  calc
    (∏ p ∈ S.filter (fun p => p ∣ M), p) =
        ∏ p ∈ S.filter (fun p => p ∣ M), p ^ M.factorization p := by
      apply Finset.prod_congr rfl
      intro p hp
      obtain ⟨hpS, hpD⟩ := Finset.mem_filter.mp hp
      have hpPos := (hS p hpS).1.factorization_pos_of_dvd hM hpD
      have hpLe := hval p hpS
      have hpVal : M.factorization p = 1 := by omega
      rw [hpVal, pow_one]
    _ = ∏ p ∈ S, p ^ M.factorization p := by
      apply Finset.prod_subset (Finset.filter_subset _ _)
      intro p hp hnF
      have hpD : ¬ p ∣ M := fun hd => hnF (Finset.mem_filter.mpr ⟨hp, hd⟩)
      rw [Nat.factorization_eq_zero_of_not_dvd hpD, pow_zero]

end OMA.SeedOnceExterior

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3_H2_R1_H3_R2_H2_R1

def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 0 < padicValNat 2 n → 2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let z := 2 ^ n.factorization 2 + 1
    let Q := ∏ q ∈ n.primeFactors.erase 2, (1 + q ^ n.factorization q)
    let P := z.primeFactors.filter (fun p => z.factorization p = 1 ∧ p ∣ Q)
    let T := P.filter (fun p => 17 ≤ p)
    let M := ∏ q ∈ T, (1 + q ^ n.factorization q)
    4 ≤ S.card → 3 ≤ n.factorization 2 → S.card + R.card ≤ n.factorization 2 + 1 →
    z ∣ n / 2 ^ n.factorization 2 →
    (∀ q ∈ R, q ^ n.factorization q ∣
      (1 + 2 ^ n.factorization 2) * (∏ r ∈ R.erase q, (1 + r ^ n.factorization r)) * (∏ p ∈ S, (1 + p))) →
    (∏ p ∈ S.filter (fun p => p ∣ M), p) ≤ B

def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 0 < padicValNat 2 n → 2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let z := 2 ^ n.factorization 2 + 1
    let Q := ∏ q ∈ n.primeFactors.erase 2, (1 + q ^ n.factorization q)
    let P := z.primeFactors.filter (fun p => z.factorization p = 1 ∧ p ∣ Q)
    let T := P.filter (fun p => 17 ≤ p)
    let M := ∏ q ∈ T, (1 + q ^ n.factorization q)
    4 ≤ S.card → 3 ≤ n.factorization 2 → S.card + R.card ≤ n.factorization 2 + 1 →
    z ∣ n / 2 ^ n.factorization 2 →
    (∀ q ∈ R, q ^ n.factorization q ∣
      (1 + 2 ^ n.factorization 2) * (∏ r ∈ R.erase q, (1 + r ^ n.factorization r)) * (∏ p ∈ S, (1 + p))) →
    (∏ p ∈ R \ T, p ^ M.factorization p) ≤ B

open OMA.SeedOnceExteriorAdapter
open OMA.SeedOnceExterior (target_prod_le_exterior_sq seed_shift_two_part_le_four
  simple_exterior_product_eq_filter)
open OMA.R_Erdos1052_erdos_1052_R2 (sum_udiv_of_isUnitaryPerfect sum_udiv_eq_prod)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3_H2_R1_H3_R2.H2 := by
  classical
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨Nat.factorial 16 * (A * B) ^ 2, ?_⟩
  intro n hn heven hseedOdd
  dsimp only
  intro hS4 ha hcard hseedDvd hrepeated
  let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  let z := 2 ^ n.factorization 2 + 1
  let Q := ∏ q ∈ n.primeFactors.erase 2, (1 + q ^ n.factorization q)
  let P := z.primeFactors.filter (fun p => z.factorization p = 1 ∧ p ∣ Q)
  let T := P.filter (fun p => 17 ≤ p)
  let M := ∏ q ∈ T, (1 + q ^ n.factorization q)
  let E := M.primeFactors.filter (fun p => p ≠ 2 ∧ p ∉ T)
  change (∏ p ∈ P, p) ≤ _
  have hn0 := hn.2.ne'
  have hbal := (sum_udiv_eq_prod hn0).symm.trans (sum_udiv_of_isUnitaryPerfect hn).2
  have htwo : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, (Nat.prime_two.dvd_iff_one_le_factorization hn0).mpr (by omega), hn0⟩
  have hTinfo (p : ℕ) (hp : p ∈ T) : p ∈ P ∧ 17 ≤ p := Finset.mem_filter.mp hp
  have hPinfo (p : ℕ) (hp : p ∈ P) : p.Prime ∧ p ∣ z ∧ z.factorization p = 1 ∧ p ∣ Q := by
    obtain ⟨hpf, hval, hd⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpp, hpd, _⟩ := Nat.mem_primeFactors.mp hpf
    exact ⟨hpp, hpd, hval, hd⟩
  have hTseed (p : ℕ) (hp : p ∈ T) := hPinfo p (hTinfo p hp).1
  have hTodd (p : ℕ) (hp : p ∈ T) : p ≠ 2 := by have := (hTinfo p hp).2; omega
  have hTseedVal (p : ℕ) (hp : p ∈ T) : (1 + 2 ^ n.factorization 2).factorization p = 1 := by
    simpa only [z, add_comm] using (hTseed p hp).2.2.1
  have hTsub : T ⊆ n.primeFactors.erase 2 := by
    intro q hq
    have hqbase := seed_once_valuation_and_capacity hn0 hbal htwo (hTseed q hq).1
      (hTodd q hq) (hTseedVal q hq) (hTseed q hq).2.2.2 (T := ∅) (Finset.empty_subset _)
    exact Finset.mem_erase.mpr ⟨hTodd q hq, hqbase.1⟩
  have hTvaluation (p : ℕ) (hp : p ∈ T) : p ∈ n.primeFactors ∧ 2 ≤ n.factorization p ∧
      (∑ q ∈ T, (1 + q ^ n.factorization q).factorization p) ≤ n.factorization p - 1 := by
    exact seed_once_valuation_and_capacity hn0 hbal htwo (hTseed p hp).1
      (hTodd p hp) (hTseedVal p hp) (hTseed p hp).2.2.2 hTsub
  have hcut : (∏ p ∈ T, p) ≤ (∏ p ∈ E, p ^ M.factorization p) ^ 2 :=
    target_prod_le_exterior_sq (T := T) (e := n.factorization)
      (fun p hp => ⟨(hTseed p hp).1, (hTinfo p hp).2⟩)
      (fun p hp => le_trans (by decide : 1 ≤ 2) (hTvaluation p hp).2.1)
      (fun p hp => (hTvaluation p hp).2.2)
      (fun p hp => seed_shift_two_part_le_four (hTseed p hp).1 (hTodd p hp) (hTseed p hp).2.1)
  have hEsub : E ⊆ S ∪ (R \ T) := by
    intro p hp
    obtain ⟨hpM, hp2, hpT⟩ := Finset.mem_filter.mp hp
    have hpN := shift_product_odd_support hn0 hbal
      (fun q hq => (hTvaluation q hq).1) hp2 hpM
    by_cases hpe : n.factorization p = 1
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpN, hp2, hpe⟩)
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr
        ⟨Finset.mem_filter.mpr ⟨hpN, hp2, hpe⟩, hpT⟩)
  have hDis : Disjoint S (R \ T) := by
    refine Finset.disjoint_left.mpr ?_
    intro p hpS hpR
    exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hpR).1).2.2
      (Finset.mem_filter.mp hpS).2.2
  have hM0 : M ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => by positivity
  have hMd : M ∣ 2 * n := by
    rw [← hbal]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (hTsub.trans (Finset.erase_subset _ _))
  have hSprod : (∏ p ∈ S, p ^ M.factorization p) = (∏ p ∈ S.filter (fun p => p ∣ M), p) :=
    simple_exterior_product_eq_filter hn0 hM0 hMd (fun p hp => by
      obtain ⟨hpN, hp2, hpe⟩ := Finset.mem_filter.mp hp
      exact ⟨Nat.prime_of_mem_primeFactors hpN, hp2, hpe⟩)
  have hEbound : ∏ p ∈ E, p ^ M.factorization p ≤ A * B := by
    have hpos : 0 < ∏ p ∈ S ∪ (R \ T), p ^ M.factorization p := by
      apply Finset.prod_pos
      intro p hp
      rcases Finset.mem_union.mp hp with hpS | hpR
      · exact pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hpS).1).pos _
      · exact pow_pos (Nat.prime_of_mem_primeFactors
          (Finset.mem_filter.mp (Finset.mem_sdiff.mp hpR).1).1).pos _
    have hcover := Nat.le_of_dvd hpos
      (Finset.prod_dvd_prod_of_subset _ _ (fun p => p ^ M.factorization p) hEsub)
    rw [Finset.prod_union hDis, hSprod] at hcover
    exact hcover.trans (Nat.mul_le_mul
      (hA n hn heven hseedOdd hS4 ha hcard hseedDvd hrepeated)
      (hB n hn heven hseedOdd hS4 ha hcard hseedDvd hrepeated))
  have hPT : T ⊆ P := fun p hp => (hTinfo p hp).1
  have hsmall : (∏ p ∈ P \ T, p) ≤ Nat.factorial 16 := by
    apply small_prime_product
    intro p hp
    obtain ⟨hpP, hpT⟩ := Finset.mem_sdiff.mp hp
    have hlt : ¬ 17 ≤ p := fun h => hpT (Finset.mem_filter.mpr ⟨hpP, h⟩)
    exact ⟨(hPinfo p hpP).1, by omega⟩
  rw [← Finset.prod_sdiff hPT]
  exact Nat.mul_le_mul hsmall (hcut.trans (Nat.pow_le_pow_left hEbound 2))

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3_H2_R1_H3_R2_H2_R1
