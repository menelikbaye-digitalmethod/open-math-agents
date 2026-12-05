import OMAStatements.S_oeis_a364512
import Mathlib

/-!
Proof of the A364512 supercongruence (modulus p^(3*r)): a(n) = C(6n,3n) C(6n,n), and for p ≥ 5,
N = p^r, m = p^(r-1): C(aN, bN) ≡ C(am, bm) mod N^3 (the Jacobsthal-type congruence needed here).
Route: (cN)! = PF(cN) p^(cm) (cm)! with PF the p-free part; PF over a block of length N shifted by
a multiple of N is congruent to PF(N) mod N^3. The block lemma uses the pairing u, -u of units mod N
(squared product) and the vanishing of the sum of inverse squares of units mod N (multiply by 2).
-/

open Finset

namespace A364512H

theorem sum_sq_units (N : ℕ) [NeZero N] (h2 : IsUnit (2 : ZMod N)) (h3 : IsUnit (3 : ZMod N)) :
    ∑ u : (ZMod N)ˣ, ((u : ZMod N)) ^ 2 = 0 := by
  obtain ⟨g, hg⟩ := h2
  have h : ∑ u : (ZMod N)ˣ, (((g * u : (ZMod N)ˣ)) : ZMod N) ^ 2 =
      ∑ u : (ZMod N)ˣ, ((u : ZMod N)) ^ 2 :=
    Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun _ => rfl)
  simp only [Units.val_mul, hg, mul_pow, ← Finset.mul_sum] at h
  have h' : (3 : ZMod N) * ∑ u : (ZMod N)ˣ, ((u : ZMod N)) ^ 2 = 0 := by
    linear_combination h
  exact (h3.mul_right_eq_zero).mp h'

theorem sum_inv_sq_units (N : ℕ) [NeZero N] (h2 : IsUnit (2 : ZMod N)) (h3 : IsUnit (3 : ZMod N)) :
    ∑ u : (ZMod N)ˣ, (((u⁻¹ : (ZMod N)ˣ)) : ZMod N) ^ 2 = 0 := by
  rw [← sum_sq_units N h2 h3]
  exact Fintype.sum_equiv (Equiv.inv _) _ _ (fun _ => rfl)

theorem prod_one_add {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι) (D : R)
    (hD : D ^ 2 = 0) (w : ι → R) :
    ∏ i ∈ s, (1 + D * w i) = 1 + D * ∑ i ∈ s, w i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha, ih]
    linear_combination (w a * ∑ i ∈ s, w i) * hD

theorem prod_c_add {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι) (D z : R)
    (hD : D ^ 2 = 0) (c c' : ι → R) (hc : ∀ i ∈ s, D * (c i * c' i - 1) = 0) :
    ∏ i ∈ s, (c i + D * z) = (∏ i ∈ s, c i) * (1 + D * (z * ∑ i ∈ s, c' i)) := by
  have : ∀ i ∈ s, c i + D * z = c i * (1 + D * (z * c' i)) := by
    intro i hi
    linear_combination (-z) * hc i hi
  rw [prod_congr rfl this, prod_mul_distrib, prod_one_add s D hD, ← mul_sum]

theorem bridge (N p : ℕ) [NeZero N] (hcop : ∀ k, Nat.Coprime k N ↔ ¬ p ∣ k) (X : ℤ) :
    ∏ k ∈ range N, (if p ∣ k then (1 : ℤ) else X + k) =
      ∏ u : (ZMod N)ˣ, (X + ((u : ZMod N).val : ℤ)) := by
  rw [prod_ite, prod_const_one, one_mul]
  symm
  refine prod_bij (fun u _ => (u : ZMod N).val) ?_ ?_ ?_ ?_
  · intro u _
    simp only [mem_filter, mem_range]
    exact ⟨ZMod.val_lt _, (hcop _).mp (ZMod.val_coe_unit_coprime u)⟩
  · intro u _ w _ h
    exact Units.ext (ZMod.val_injective N h)
  · intro k hk
    simp only [mem_filter, mem_range] at hk
    refine ⟨ZMod.unitOfCoprime k ((hcop k).mpr hk.2), mem_univ _, ?_⟩
    simp [ZMod.coe_unitOfCoprime, ZMod.val_natCast, Nat.mod_eq_of_lt hk.1]
  · intro u _
    rfl

theorem refl_sq (N : ℕ) [NeZero N] [Fact (1 < N)] (X : ℤ) :
    (∏ u : (ZMod N)ˣ, (X + ((u : ZMod N).val : ℤ))) ^ 2 =
      ∏ u : (ZMod N)ˣ, ((X + ((u : ZMod N).val : ℤ)) * (X + N - ((u : ZMod N).val : ℤ))) := by
  rw [prod_mul_distrib, sq]
  congr 1
  refine Fintype.prod_equiv (Equiv.neg _) _ _ ?_
  intro u
  haveI : NeZero (u : ZMod N) := ⟨u.ne_zero⟩
  simp only [Equiv.neg_apply, Units.val_neg]
  rw [ZMod.val_neg_of_ne_zero, Nat.cast_sub (ZMod.val_lt _).le]
  ring

theorem sq_step (N : ℕ) [NeZero N] [Fact (1 < N)] (h2 : IsUnit (2 : ZMod N))
    (h3 : IsUnit (3 : ZMod N)) (t : ℤ) :
    ((N : ℤ) ^ 3) ∣ (∏ u : (ZMod N)ˣ, ((N : ℤ) * t + ((u : ZMod N).val : ℤ))) ^ 2 -
      (∏ u : (ZMod N)ˣ, (((u : ZMod N).val : ℤ))) ^ 2 := by
  have e0 := refl_sq N ((N : ℤ) * t)
  have e1 := refl_sq N 0
  simp only [zero_add] at e1
  rw [e0, e1]
  have hN : (N : ℤ) ^ 3 = ((N ^ 3 : ℕ) : ℤ) := by push_cast; ring
  rw [hN, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  set R := ZMod (N ^ 3)
  have hN3 : (N : R) ^ 3 = 0 := by
    have : ((N ^ 3 : ℕ) : R) = 0 := ZMod.natCast_self _
    exact_mod_cast this
  let v : (ZMod N)ˣ → ℤ := fun u => ((u : ZMod N).val : ℤ)
  let w : (ZMod N)ˣ → ℤ := fun u => (((u⁻¹ : (ZMod N)ˣ) : ZMod N).val : ℤ)
  let c : (ZMod N)ˣ → ℤ := fun u => v u * (N - v u)
  let c' : (ZMod N)ˣ → ℤ := fun u => -(w u) ^ 2
  have hcc : ∀ u, ∃ k : ℤ, c u * c' u - 1 = N * k := by
    intro u
    have : ((c u * c' u - 1 : ℤ) : ZMod N) = 0 := by
      simp only [c, c', v, w]
      push_cast
      simp only [ZMod.natCast_self, ZMod.natCast_zmod_val]
      linear_combination (↑u * ↑u⁻¹ + 1 : ZMod N) * (Units.mul_inv u)
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp this
    exact ⟨k, hk⟩
  have hsum : ∃ k : ℤ, ∑ u, c' u = N * k := by
    have : ((∑ u, c' u : ℤ) : ZMod N) = 0 := by
      simp only [c', w]
      push_cast
      simp only [ZMod.natCast_zmod_val, sum_neg_distrib, neg_eq_zero]
      exact sum_inv_sq_units N h2 h3
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp this
    exact ⟨k, hk⟩
  have hD : ((N : R) ^ 2) ^ 2 = 0 := by
    linear_combination (N : R) * hN3
  have hc : ∀ u ∈ (univ : Finset (ZMod N)ˣ),
      (N : R) ^ 2 * ((c u : R) * (c' u : R) - 1) = 0 := by
    intro u _
    obtain ⟨k, hk⟩ := hcc u
    have := congrArg (Int.cast : ℤ → R) hk
    push_cast at this
    rw [this]
    linear_combination (k : R) * hN3
  have hprod := prod_c_add (univ : Finset (ZMod N)ˣ) ((N : R) ^ 2) ((t : R) ^ 2 + t) hD
    (fun u => (c u : R)) (fun u => (c' u : R)) hc
  obtain ⟨k, hk⟩ := hsum
  have hk' := congrArg (Int.cast : ℤ → R) hk
  rw [Int.cast_sum, Int.cast_mul, Int.cast_natCast] at hk'
  rw [hk'] at hprod
  push_cast
  have f0 : ∀ u : (ZMod N)ˣ, ((N : R) * t + (((u : ZMod N).val : ℕ) : R)) *
      ((N : R) * t + N - (((u : ZMod N).val : ℕ) : R)) = (c u : R) + (N : R) ^ 2 * ((t : R) ^ 2 + t) := by
    intro u; simp only [c, v]; push_cast; ring
  have f1 : ∀ u : (ZMod N)ˣ, ((((u : ZMod N).val : ℕ) : R)) *
      ((N : R) - (((u : ZMod N).val : ℕ) : R)) = (c u : R) := by
    intro u; simp only [c, v]; push_cast; ring
  rw [prod_congr rfl (fun u _ => f0 u), prod_congr rfl (fun u _ => f1 u), hprod]
  linear_combination (∏ u : (ZMod N)ˣ, (c u : R)) * ((t : R) ^ 2 + t) * (k : R) * hN3

theorem key (N p : ℕ) [NeZero N] [Fact (1 < N)] (hp : p.Prime) (hp5 : 5 ≤ p) (hpN : p ∣ N)
    (hcop : ∀ k, Nat.Coprime k N ↔ ¬ p ∣ k) (t : ℤ) :
    ((N : ℤ) ^ 3) ∣ (∏ u : (ZMod N)ˣ, ((N : ℤ) * t + ((u : ZMod N).val : ℤ))) -
      ∏ u : (ZMod N)ˣ, (((u : ZMod N).val : ℤ)) := by
  have h2 : IsUnit (2 : ZMod N) := by
    have := (ZMod.unitOfCoprime 2 ((hcop 2).mpr (fun h => by
      have := Nat.le_of_dvd (by norm_num) h; omega))).isUnit
    simpa [ZMod.coe_unitOfCoprime] using this
  have h3 : IsUnit (3 : ZMod N) := by
    have := (ZMod.unitOfCoprime 3 ((hcop 3).mpr (fun h => by
      have := Nat.le_of_dvd (by norm_num) h; omega))).isUnit
    simpa [ZMod.coe_unitOfCoprime] using this
  set A := ∏ u : (ZMod N)ˣ, ((N : ℤ) * t + ((u : ZMod N).val : ℤ))
  set B := ∏ u : (ZMod N)ˣ, (((u : ZMod N).val : ℤ))
  have hsq : ((N : ℤ) ^ 3) ∣ (A - B) * (A + B) := by
    have := sq_step N h2 h3 t
    rw [show (A - B) * (A + B) = A ^ 2 - B ^ 2 by ring]
    exact this
  have hAB : (N : ℤ) ∣ A - B := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [A, B]
    push_cast
    simp [ZMod.natCast_self]
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hB : ¬ (p : ℤ) ∣ B := by
    intro h
    obtain ⟨u, _, hu⟩ := (Prime.dvd_finset_prod_iff hpZ _).mp h
    exact (hcop _).mp (ZMod.val_coe_unit_coprime u) (Int.natCast_dvd_natCast.mp hu)
  have hAB' : ¬ (p : ℤ) ∣ A + B := by
    intro h
    have h1 : (p : ℤ) ∣ A - B := dvd_trans (Int.natCast_dvd_natCast.mpr hpN) hAB
    have h22 : (p : ℤ) ∣ 2 * B := by
      have := dvd_sub h h1
      rw [show A + B - (A - B) = 2 * B by ring] at this
      exact this
    rcases hpZ.dvd_or_dvd h22 with h4 | h4
    · have : p ∣ 2 := by exact_mod_cast h4
      have := Nat.le_of_dvd (by norm_num) this; omega
    · exact hB h4
  have hcopZ : IsCoprime ((N : ℤ) ^ 3) (A + B) := by
    apply IsCoprime.pow_left
    rw [Int.isCoprime_iff_gcd_eq_one]
    have hc := (hcop (A + B).natAbs).mpr (fun h => hAB' (Int.natCast_dvd.mpr h))
    rw [Int.gcd, Int.natAbs_natCast]
    exact Nat.Coprime.symm hc
  exact hcopZ.dvd_of_dvd_mul_right hsq

def PF (p n : ℕ) : ℕ := ∏ j ∈ range n, (if p ∣ j + 1 then 1 else j + 1)
def PM (p n : ℕ) : ℕ := ∏ j ∈ range n, (if p ∣ j + 1 then j + 1 else 1)

theorem fact_eq (p n : ℕ) : n.factorial = PF p n * PM p n := by
  rw [Nat.factorial_eq_prod_range_add_one, PF, PM, ← prod_mul_distrib]
  refine prod_congr rfl (fun j _ => ?_)
  split_ifs <;> simp

theorem PM_mul (p : ℕ) (hp : 0 < p) (M : ℕ) : PM p (p * M) = p ^ M * M.factorial := by
  induction M with
  | zero => simp [PM]
  | succ M ih =>
    rw [PM, show p * (M + 1) = p * M + p by ring, prod_range_add, ← PM, ih]
    have : ∏ x ∈ range p, (if p ∣ p * M + x + 1 then p * M + x + 1 else 1) = p * (M + 1) := by
      obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
      rw [prod_range_succ, prod_eq_one]
      · rw [if_pos ⟨M + 1, by ring⟩]; ring
      · intro x hx
        rw [mem_range] at hx
        rw [if_neg]
        intro h
        rw [add_assoc, Nat.dvd_add_right (dvd_mul_right _ _)] at h
        have := Nat.le_of_dvd (by omega) h
        omega
    rw [this, Nat.factorial_succ, pow_succ]
    ring

theorem PF_not_dvd (p n : ℕ) (hp : p.Prime) : ¬ p ∣ PF p n := by
  intro h
  rw [PF] at h
  obtain ⟨j, _, hj⟩ := (Prime.dvd_finsetProd_iff (Nat.prime_iff.mp hp) _).mp h
  split_ifs at hj with h1
  · exact hp.one_lt.ne' (Nat.dvd_one.mp hj)
  · exact h1 hj

theorem block_eq (N p : ℕ) [NeZero N] (hpN : p ∣ N)
    (hcop : ∀ k, Nat.Coprime k N ↔ ¬ p ∣ k) (a : ℕ) :
    ((∏ x ∈ range N, (if p ∣ a * N + x + 1 then 1 else a * N + x + 1) : ℕ) : ℤ) =
      ∏ u : (ZMod N)ˣ, ((N : ℤ) * (a : ℤ) + ((u : ZMod N).val : ℤ)) := by
  rw [← bridge N p hcop]
  push_cast
  let g : ℕ → ℤ := fun k => if p ∣ k then (1 : ℤ) else (N : ℤ) * a + k
  have hg : ∀ x, (if p ∣ a * N + x + 1 then (1 : ℤ) else (a : ℤ) * N + x + 1) = g (x + 1) := by
    intro x
    simp only [g]
    have hd : p ∣ a * N + x + 1 ↔ p ∣ x + 1 := by
      rw [add_assoc]; exact Nat.dvd_add_right (dvd_mul_of_dvd_right hpN _)
    by_cases h : p ∣ x + 1
    · rw [if_pos (hd.mpr h), if_pos h]
    · rw [if_neg (mt hd.mp h), if_neg h]; push_cast; ring
  simp only [hg]
  have e1 := prod_range_succ' g N
  have e2 := prod_range_succ g N
  have g0 : g 0 = 1 := by simp [g]
  have gN : g N = 1 := by simp [g, hpN]
  rw [g0, mul_one] at e1
  rw [gN, mul_one] at e2
  rw [← e1, e2]

theorem PF_succ (p N a : ℕ) : PF p ((a + 1) * N) =
    PF p (a * N) * ∏ x ∈ range N, (if p ∣ a * N + x + 1 then 1 else a * N + x + 1) := by
  rw [PF, show (a + 1) * N = a * N + N by ring, prod_range_add, ← PF]

theorem PF_mod (N p : ℕ) [NeZero N] [Fact (1 < N)] (hp : p.Prime) (hp5 : 5 ≤ p) (hpN : p ∣ N)
    (hcop : ∀ k, Nat.Coprime k N ↔ ¬ p ∣ k) (a : ℕ) :
    ((PF p (a * N) : ℕ) : ℤ) ≡ ((PF p N : ℕ) : ℤ) ^ a [ZMOD (N : ℤ) ^ 3] := by
  have hK : ((PF p N : ℕ) : ℤ) = ∏ u : (ZMod N)ˣ, (((u : ZMod N).val : ℤ)) := by
    have := block_eq N p hpN hcop 0
    simp only [zero_mul, zero_add, Nat.cast_zero, mul_zero] at this
    rw [← this, PF]
  induction a with
  | zero => simp [PF]
  | succ a ih =>
    rw [PF_succ, Nat.cast_mul, pow_succ ((PF p N : ℕ) : ℤ) a]
    refine Int.ModEq.mul ih ?_
    rw [block_eq N p hpN hcop a, hK]
    exact (Int.modEq_iff_dvd.mpr (key N p hp hp5 hpN hcop a)).symm

theorem binom (N m p : ℕ) [NeZero N] [Fact (1 < N)] (hp : p.Prime) (hp5 : 5 ≤ p)
    (hNm : N = p * m) (hcop : ∀ k, Nat.Coprime k N ↔ ¬ p ∣ k) (a b : ℕ) (hb : b ≤ a) :
    ((Nat.choose (a * N) (b * N) : ℕ) : ℤ) ≡ ((Nat.choose (a * m) (b * m) : ℕ) : ℤ)
      [ZMOD (N : ℤ) ^ 3] := by
  have hpN : p ∣ N := ⟨m, hNm⟩
  have F : ∀ c, (((c * N).factorial : ℕ) : ℤ) =
      (PF p (c * N) : ℤ) * (p : ℤ) ^ (c * m) * ((c * m).factorial : ℤ) := by
    intro c
    rw [fact_eq p (c * N), show PM p (c * N) = PM p (p * (c * m)) by rw [hNm]; ring_nf,
      PM_mul p hp.pos]
    push_cast; ring
  have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.mul_le_mul_right N hb)
  have h0 := Nat.choose_mul_factorial_mul_factorial (Nat.mul_le_mul_right m hb)
  rw [← Nat.sub_mul] at h1 h0
  have h1' := congrArg (Nat.cast : ℕ → ℤ) h1
  have h0' := congrArg (Nat.cast : ℕ → ℤ) h0
  push_cast at h1' h0'
  rw [F, F, F] at h1'
  have hpow : (p : ℤ) ^ (a * m) = (p : ℤ) ^ (b * m) * (p : ℤ) ^ ((a - b) * m) := by
    rw [← pow_add, ← Nat.add_mul, Nat.add_sub_cancel' hb]
  rw [hpow, ← h0'] at h1'
  set C1 := ((Nat.choose (a * N) (b * N) : ℕ) : ℤ)
  set C0 := ((Nat.choose (a * m) (b * m) : ℕ) : ℤ)
  have hX : (p : ℤ) ^ (b * m) * (p : ℤ) ^ ((a - b) * m) * ((b * m).factorial : ℤ) *
      (((a - b) * m).factorial : ℤ) ≠ 0 := by
    have := hp.pos
    positivity
  have hid : C1 * (PF p (b * N) : ℤ) * (PF p ((a - b) * N) : ℤ) = C0 * (PF p (a * N) : ℤ) := by
    apply mul_right_cancel₀ hX
    linear_combination h1'
  set K := ((PF p N : ℕ) : ℤ)
  have hb' := PF_mod N p hp hp5 hpN hcop b
  have hab' := PF_mod N p hp hp5 hpN hcop (a - b)
  have ha' := PF_mod N p hp hp5 hpN hcop a
  have e : C1 * K ^ a ≡ C0 * K ^ a [ZMOD (N : ℤ) ^ 3] := by
    have hKa : K ^ a = K ^ b * K ^ (a - b) := by rw [← pow_add, Nat.add_sub_cancel' hb]
    calc C1 * K ^ a = C1 * (K ^ b * K ^ (a - b)) := by rw [hKa]
      _ ≡ C1 * ((PF p (b * N) : ℤ) * (PF p ((a - b) * N) : ℤ)) [ZMOD (N : ℤ) ^ 3] :=
          Int.ModEq.mul_left _ (Int.ModEq.mul hb'.symm hab'.symm)
      _ = C0 * (PF p (a * N) : ℤ) := by rw [← hid]; ring
      _ ≡ C0 * K ^ a [ZMOD (N : ℤ) ^ 3] := Int.ModEq.mul_left _ ha'
  have hcK : IsCoprime ((N : ℤ) ^ 3) (K ^ a) := by
    apply IsCoprime.pow
    exact Nat.isCoprime_iff_coprime.mpr ((hcop _).mpr (PF_not_dvd p N hp)).symm
  rw [Int.modEq_iff_dvd] at e ⊢
  apply hcK.dvd_of_dvd_mul_right
  rw [show (C0 - C1) * K ^ a = C0 * K ^ a - C1 * K ^ a by ring]
  exact e

theorem a_eq (n : ℕ) : OMA.S_oeis_a364512.a n = Nat.choose (6 * n) (3 * n) * Nat.choose (6 * n) n := by
  unfold OMA.S_oeis_a364512.a
  have h1 := Nat.choose_mul_factorial_mul_factorial (show 3 * n ≤ 6 * n by omega)
  have h2 := Nat.choose_mul_factorial_mul_factorial (show n ≤ 6 * n by omega)
  rw [show 6 * n - 3 * n = 3 * n by omega] at h1
  rw [show 6 * n - n = 5 * n by omega] at h2
  apply Nat.div_eq_of_eq_mul_left (by positivity)
  rw [sq]
  nth_rewrite 1 [← h1]
  rw [← h2]
  ring

end A364512H

theorem OMA.solution : type_of% @OMA.S_oeis_a364512.main := by
  intro p n r hp hp5 hn hr
  haveI : NeZero (p ^ r) := ⟨(pow_pos hp.pos r).ne'⟩
  haveI : Fact (1 < p ^ r) := ⟨Nat.one_lt_pow hr.ne' hp.one_lt⟩
  have hNm : p ^ r = p * p ^ (r - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hcop : ∀ k, Nat.Coprime k (p ^ r) ↔ ¬ p ∣ k := by
    intro k
    rw [Nat.coprime_pow_right_iff hr, Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
  have e1 := A364512H.binom (p ^ r) (p ^ (r - 1)) p hp hp5 hNm hcop (6 * n) (3 * n) (by omega)
  have e2 := A364512H.binom (p ^ r) (p ^ (r - 1)) p hp hp5 hNm hcop (6 * n) n (by omega)
  have e := Int.ModEq.mul e1 e2
  rw [A364512H.a_eq, A364512H.a_eq, Nat.modEq_iff_dvd]
  rw [Int.modEq_iff_dvd] at e
  have hm : ((p ^ (3 * r) : ℕ) : ℤ) = ((p ^ r : ℕ) : ℤ) ^ 3 := by
    push_cast; rw [← pow_mul, mul_comm]
  rw [hm]
  push_cast at e ⊢
  convert e using 2 <;> ring_nf
