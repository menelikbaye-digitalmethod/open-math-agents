import OMAStatements.S_oeis_a372394

/-!
# Truncated Jacobi-symbol determinants

The two determinant conclusions are due to Guo Li and Xiaojun Yan,
Theorem 1.1(f), arXiv:2608.08509. The proof below uses an elementary
Dickson polynomial substitution for the quarter-coefficient vanishings.
It then constructs prime-field and integral kernel vectors and uses CRT.

Sources:
* https://oeis.org/A372394
* https://arxiv.org/abs/2608.08509
-/

section

namespace TruncatedJacobi

open Polynomial Finset

variable {R : Type*} [CommRing R]

private noncomputable def W (d : ℕ) : R[X] :=
  (1 + X ^ 2) * (1 - X ^ 2) ^ d

private noncomputable def pullback (P : R[X]) (B : ℕ) : R[X] :=
  (1 + X ^ 2) * MvPolynomial.aeval ![1 - X ^ 2, X] (P.homogenize B)

private theorem pullback_sum (P : R[X]) (B : ℕ) (hB : P.natDegree ≤ B) :
    pullback P B =
      ∑ d ∈ P.support, C (P.coeff d) * (X ^ (B - d) * W d) := by
  unfold pullback
  conv_lhs => rw [P.as_sum_support_C_mul_X_pow]
  simp only [homogenize_finsetSum, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have h := (le_natDegree_of_mem_supp d hd).trans hB
  simp only [homogenize_C_mul, homogenize_X_pow h, map_mul, map_pow,
    MvPolynomial.aeval_C, MvPolynomial.aeval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  simp [Polynomial.algebraMap_apply]
  unfold W
  ring

private theorem coeff_X_derivative (P : R[X]) (k : ℕ) :
    (X * P.derivative).coeff k = (k : R) * P.coeff k := by
  cases k with
  | zero => simp
  | succ k => simp [coeff_derivative, mul_comm]

private theorem W_derivative_identity (d : ℕ) :
    C ((d + 1 : ℕ) : R) * W d =
      C ((d + 1 : ℕ) : R) * (1 - X ^ 2) ^ (d + 1) -
        X * (derivative ((1 - X ^ 2) ^ (d + 1) : R[X])) := by
  have hd : derivative (1 - X ^ 2 : R[X]) = -(C (2 : R) * X) := by
    rw [derivative_sub, derivative_one, derivative_X_sq, zero_sub]
  rw [derivative_pow_succ, hd, pow_succ, W]
  simp only [Nat.cast_succ, Polynomial.C_ofNat]
  ring

private theorem coeff_W_vanishes (p d N : ℕ) [Fact p.Prime] (hN : N ≤ d)
    (hmod : p ∣ N + 1) (hnot : ¬p ∣ d + 1) :
    (W (R := ZMod p) d).coeff (d - N) = 0 := by
  have hd : (((d + 1 : ℕ) : ZMod p)) ≠ 0 := by
    exact fun he => hnot ((CharP.cast_eq_zero_iff (ZMod p) p (d + 1)).1 he)
  have hcast : (((N + 1 : ℕ) : ZMod p)) = 0 :=
    (CharP.cast_eq_zero_iff (ZMod p) p _).2 hmod
  have hs : (d - N) + (N + 1) = d + 1 := by omega
  have heq : (((d - N : ℕ) : ZMod p)) = (((d + 1 : ℕ) : ZMod p)) := by
    have h := congrArg (fun k : ℕ => (k : ZMod p)) hs
    simpa only [Nat.cast_add (d - N) (N + 1), hcast, add_zero] using h
  have h := congrArg (fun Q : (ZMod p)[X] => Q.coeff (d - N))
    (W_derivative_identity (R := ZMod p) d)
  simp only [coeff_C_mul, coeff_sub, coeff_X_derivative, heq, sub_self] at h
  exact (mul_eq_zero.mp h).resolve_left hd

private theorem coeff_pullback (p B N : ℕ) [Fact p.Prime] (P : (ZMod p)[X])
    (hB : P.natDegree ≤ B) (hN : N ≤ B) (hmod : p ∣ N + 1)
    (huniq : ∀ d ∈ P.support, N ≤ d → p ∣ d + 1 → d = N) :
    (pullback P B).coeff (B - N) = P.coeff N := by
  rw [pullback_sum _ _ hB, finsetSum_coeff, Finset.sum_eq_single N]
  · simp only [coeff_C_mul, coeff_X_pow_mul', le_refl, if_pos, Nat.sub_self]
    simp [W, coeff_zero_eq_eval_zero]
  · intro d hd hne
    have hBd : d ≤ B := (le_natDegree_of_mem_supp d hd).trans hB
    simp only [coeff_C_mul, coeff_X_pow_mul']
    by_cases hNd : N ≤ d
    · have he : B - d ≤ B - N := by omega
      have hdN : B - N - (B - d) = d - N := by omega
      rw [if_pos he, hdN, coeff_W_vanishes p d N hNd hmod
        (fun h => hne (huniq d hd hNd h)), mul_zero]
    · rw [if_neg (by omega), mul_zero]
  · intro h
    rw [notMem_support_iff.mp h]
    simp

noncomputable def jacobiQuadratic : R[X] := X ^ 2 + C 5 * X + C 5

private noncomputable def dickson5 : R[X] := X ^ 5 + C 5 * X ^ 3 + C 5 * X

private theorem jacobiQuadratic_degree : (jacobiQuadratic (R := R)).natDegree ≤ 2 := by
  unfold jacobiQuadratic
  compute_degree

private theorem dickson5_degree : (dickson5 (R := R)).natDegree ≤ 5 := by
  unfold dickson5
  compute_degree

private theorem dickson5_expand : dickson5 (R := R) = X * expand R 2 jacobiQuadratic := by
  simp only [dickson5, jacobiQuadratic, map_add, map_mul, map_pow, expand_X, expand_C]
  ring

private theorem homogenize_pow_le (P : R[X]) (D M : ℕ) (hD : P.natDegree ≤ D) :
    (P ^ M).homogenize (D * M) = (P.homogenize D) ^ M := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [pow_succ, Nat.mul_succ, homogenize_mul _ _ _ hD, ih, pow_succ]
    exact by simpa [mul_comm] using natDegree_pow_le_of_le M hD

private theorem dickson5_pullback :
    MvPolynomial.aeval (R := R) ![1 - X ^ 2, (X : R[X])] (dickson5.homogenize 5) = 1 - X ^ 10 := by
  unfold dickson5
  simp only [homogenize_add, homogenize_C_mul,
    homogenize_X_pow (by decide : 5 ≤ 5), homogenize_X_pow (by decide : 3 ≤ 5),
    homogenize_X (by decide : 5 ≠ 0)]
  simp [Polynomial.C_ofNat]
  ring

private noncomputable def gatePolynomial (M t : ℕ) : R[X] := X ^ t * dickson5 ^ M

private theorem gate_degree (M t : ℕ) : (gatePolynomial (R := R) M t).natDegree ≤ t + 5 * M := by
  unfold gatePolynomial
  apply natDegree_mul_le.trans
  exact Nat.add_le_add (natDegree_X_pow_le t) 
    (by simpa [mul_comm] using natDegree_pow_le_of_le M (dickson5_degree (R := R)))

private theorem gate_expand (M t : ℕ) :
    gatePolynomial (R := R) M t = X ^ (t + M) * expand R 2 (jacobiQuadratic ^ M) := by
  rw [gatePolynomial, dickson5_expand, mul_pow, map_pow, pow_add, mul_assoc]

private theorem coeff_gatePolynomial (M t d : ℕ) :
    (gatePolynomial (R := R) M t).coeff d =
      if t + M ≤ d then
        if 2 ∣ d - (t + M) then (jacobiQuadratic (R := R) ^ M).coeff ((d - (t + M)) / 2) else 0
      else 0 := by
  rw [gate_expand, coeff_X_pow_mul', coeff_expand (by decide : 0 < 2)]

private theorem gate_pullback (M t : ℕ) :
    pullback (gatePolynomial (R := R) M t) (t + 5 * M) =
      ((1 + X ^ 2) * (1 - X ^ 2) ^ t) * (1 - X ^ 10) ^ M := by
  rw [pullback, gatePolynomial, homogenize_mul _ _ (natDegree_X_pow_le t) 
    (by simpa [mul_comm] using natDegree_pow_le_of_le M (dickson5_degree (R := R))),
    homogenize_X_pow le_rfl, homogenize_pow_le _ _ _ dickson5_degree]
  simp only [Nat.sub_self, pow_zero, mul_one, map_mul, map_pow,
    MvPolynomial.aeval_X, Matrix.cons_val_zero, dickson5_pullback, mul_assoc]

private theorem coeff_sparse (M d : ℕ) (h : ¬10 ∣ d) :
    (((1 - X ^ 10 : R[X]) ^ M).coeff d) = 0 := by
  have he : (1 - X ^ 10 : R[X]) ^ M = expand R 10 ((1 - X) ^ M) := by
    simp [expand_X]
  rw [he, coeff_expand (by decide : 0 < 10), if_neg h]

private theorem coeff_pullback_zero (M t d : ℕ) (ht : t ≤ 1)
    (h0 : ¬10 ∣ d) (h1 : ¬10 ∣ d - (2 + 2 * t)) :
    (pullback (gatePolynomial (R := R) M t) (t + 5 * M)).coeff d = 0 := by
  rw [gate_pullback]
  obtain rfl | rfl : t = 0 ∨ t = 1 := by omega
  · simp only [pow_zero, mul_one, add_mul, one_mul, coeff_add,
      coeff_X_pow_mul', coeff_sparse _ _ h0, zero_add]
    split_ifs
    · exact coeff_sparse _ _ (by simpa using h1)
    · rfl
  · have he : (1 + X ^ 2 : R[X]) * (1 - X ^ 2) = 1 - X ^ 4 := by ring
    rw [pow_one, he, sub_mul, one_mul, coeff_sub, coeff_X_pow_mul', coeff_sparse _ _ h0]
    split_ifs
    · rw [coeff_sparse _ _ (by simpa using h1), sub_zero]
    · simp

private theorem gate_at_odd_index_zero (M t d : ℕ) (h : (M + t) % 2 = 0)
    (hd : d % 2 = 1) : (gatePolynomial (R := R) M t).coeff d = 0 := by
  rw [coeff_gatePolynomial]
  split_ifs with hle hdiv
  · obtain ⟨k,hk⟩ := hdiv
    omega
  · rfl
  · rfl

private theorem coeff_gate_one (p : ℕ) [Fact p.Prime] (hp : 5 < p)
    (hc : p % 20 = 11 ∨ p % 20 = 13 ∨ p % 20 = 17 ∨ p % 20 = 19) :
    (jacobiQuadratic (R := ZMod p) ^ ((p - 1) / 2)).coeff (p / 4) = 0 := by
  let M := (p - 1) / 2
  let t := M % 2
  let B := t + 5 * M
  let N := p - 1
  let P := gatePolynomial (R := ZMod p) M t
  have hM : 2 * M + 1 = p := by dsimp [M]; omega
  have ht : t ≤ 1 := by dsimp [t]; omega
  have hB : P.natDegree ≤ B := gate_degree M t
  have hN : N ≤ B := by dsimp [N,B]; omega
  have hmod : p ∣ N + 1 := ⟨1, by dsimp [N]; omega⟩
  have hu : ∀ d ∈ P.support, N ≤ d → p ∣ d + 1 → d = N := by
    intro d hd hNd hpd
    have hBd := (le_natDegree_of_mem_supp d hd).trans hB
    obtain ⟨k,hk⟩ := hpd
    have hkpos : 0 < k := by
      by_contra! hz
      rw [Nat.eq_zero_of_le_zero hz, mul_zero] at hk
      omega
    have hkb : k ≤ 2 := by
      by_contra! h
      have hf := Nat.mul_le_mul_left p (show 3 ≤ k by omega)
      dsimp [B] at hBd
      omega
    obtain rfl | rfl : k = 1 ∨ k = 2 := by omega
    · dsimp [N]; omega
    · exfalso
      have hpmod : (M + t) % 2 = 0 := by dsimp [t]; omega
      have hdmod : d % 2 = 1 := by omega
      exact (mem_support_iff.mp hd) (gate_at_odd_index_zero M t d hpmod hdmod)
  have he0 : ¬10 ∣ B - N := by
    intro he
    obtain ⟨k,hk⟩ := he
    dsimp [B,N,t,M] at hk
    omega
  have he1 : ¬10 ∣ (B - N) - (2 + 2 * t) := by
    intro he
    obtain ⟨k,hk⟩ := he
    dsimp [B,N,t,M] at hk
    omega
  have hz := (coeff_pullback p B N P hB hN hmod hu).symm.trans
    (coeff_pullback_zero (R := ZMod p) M t (B - N) ht he0 he1)
  change (gatePolynomial M t).coeff N = 0 at hz
  rw [coeff_gatePolynomial, if_pos (by dsimp [N,t]; omega), 
    if_pos (by exact ⟨p / 4, by dsimp [N,t,M]; omega⟩)] at hz
  have he : (N - (t + M)) / 2 = p / 4 := by dsimp [N,t,M]; omega
  rwa [he] at hz

private theorem coeff_gate_two (p : ℕ) [Fact p.Prime] (hp : 5 < p)
    (hc : p % 20 = 11 ∨ p % 20 = 13 ∨ p % 20 = 17 ∨ p % 20 = 19) :
    (jacobiQuadratic (R := ZMod p) ^ ((p - 1) / 2)).coeff (p - 1 - p / 4) = 0 := by
  let M := (p - 1) / 2
  let t := 1 - M % 2
  let B := t + 5 * M
  let N := 2 * p - 1
  let P := gatePolynomial (R := ZMod p) M t
  have hM : 2 * M + 1 = p := by dsimp [M]; omega
  have ht : t ≤ 1 := by dsimp [t]; omega
  have hB : P.natDegree ≤ B := gate_degree M t
  have hN : N ≤ B := by dsimp [N,B]; omega
  have hmod : p ∣ N + 1 := ⟨2, by dsimp [N]; omega⟩
  have hu : ∀ d ∈ P.support, N ≤ d → p ∣ d + 1 → d = N := by
    intro d hd hNd hpd
    have hBd := (le_natDegree_of_mem_supp d hd).trans hB
    obtain ⟨k,hk⟩ := hpd
    have hklt : k ≤ 2 := by
      by_contra! h
      have hf := Nat.mul_le_mul_left p (show 3 ≤ k by omega)
      dsimp [B] at hBd
      omega
    have hf := Nat.mul_le_mul_left p hklt
    dsimp [N] at hNd ⊢
    omega
  have he0 : ¬10 ∣ B - N := by
    intro he
    obtain ⟨k,hk⟩ := he
    dsimp [B,N,t,M] at hk
    omega
  have he1 : ¬10 ∣ (B - N) - (2 + 2 * t) := by
    intro he
    obtain ⟨k,hk⟩ := he
    dsimp [B,N,t,M] at hk
    omega
  have hz := (coeff_pullback p B N P hB hN hmod hu).symm.trans
    (coeff_pullback_zero (R := ZMod p) M t (B - N) ht he0 he1)
  change (gatePolynomial M t).coeff N = 0 at hz
  rw [coeff_gatePolynomial, if_pos (by dsimp [N,t]; omega),
    if_pos (by exact ⟨p - 1 - p / 4, by dsimp [N,t,M]; omega⟩)] at hz
  have he : (N - (t + M)) / 2 = p - 1 - p / 4 := by dsimp [N,t,M]; omega
  rwa [he] at hz

/-- The two quarter coefficients vanish in the four inert congruence classes. -/
theorem quarter_coefficients_zero (p : ℕ) [Fact p.Prime] (hp : 5 < p)
    (h : p % 20 = 11 ∨ p % 20 = 13 ∨ p % 20 = 17 ∨ p % 20 = 19) :
    (jacobiQuadratic (R := ZMod p) ^ ((p - 1) / 2)).coeff (p / 4) = 0 ∧
      (jacobiQuadratic (R := ZMod p) ^ ((p - 1) / 2)).coeff (p - 1 - p / 4) = 0 :=
  ⟨coeff_gate_one p hp h, coeff_gate_two p hp h⟩

end TruncatedJacobi

end

section

namespace TruncatedJacobi

open Finset Polynomial Matrix

def primeFull (p : ℕ) : Matrix (ZMod p) (ZMod p) ℤ := fun i j =>
  jacobiSym (((i.val : ℤ) ^ 2 + 5 * (i.val : ℤ) * (j.val : ℤ) + 5 * (j.val : ℤ) ^ 2)) p

private theorem q_degree {R : Type*} [CommRing R] :
    (jacobiQuadratic (R := R)).natDegree ≤ 2 := by
  unfold jacobiQuadratic
  compute_degree

private theorem homogenize_quad_power {R : Type*} [CommRing R] (M : ℕ) :
    ((jacobiQuadratic (R := R)) ^ M).homogenize (2 * M) =
      (jacobiQuadratic.homogenize 2) ^ M := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [pow_succ, Nat.mul_succ, homogenize_mul _ _ _ q_degree, ih, pow_succ]
    simpa [mul_comm] using natDegree_pow_le_of_le M (q_degree (R := R))

private theorem quadratic_power_expansion {R : Type*} [CommRing R] (M : ℕ) (x y : R) :
    (x ^ 2 + 5 * x * y + 5 * y ^ 2) ^ M =
      ∑ u ∈ (jacobiQuadratic ^ M : R[X]).support,
        (jacobiQuadratic ^ M : R[X]).coeff u * x ^ u * y ^ (2 * M - u) := by
  let P := (jacobiQuadratic (R := R)) ^ M
  have hdeg : P.natDegree ≤ 2 * M := by
    dsimp [P]
    simpa [mul_comm] using natDegree_pow_le_of_le M (q_degree (R := R))
  have hpoly : (jacobiQuadratic (R := R)).homogenize 2 =
      (MvPolynomial.X 0)^2 + MvPolynomial.C 5 * MvPolynomial.X 0 * MvPolynomial.X 1 +
        MvPolynomial.C 5 * (MvPolynomial.X 1)^2 := by
    unfold jacobiQuadratic
    simp only [homogenize_add, homogenize_C_mul, homogenize_X_pow (le_refl 2),
      homogenize_X (by decide : 2 ≠ 0), homogenize_C]
    norm_num
    ring
  calc
    _ = MvPolynomial.eval ![x,y] (P.homogenize (2 * M)) := by
      dsimp [P]
      rw [homogenize_quad_power, map_pow, hpoly]
      simp <;> ring
    _ = _ := by
      conv_lhs => rw [P.as_sum_support_C_mul_X_pow]
      simp only [homogenize_finsetSum, map_sum]
      change _ = ∑ u ∈ P.support, P.coeff u * x ^ u * y ^ (2*M-u)
      apply sum_congr rfl
      intro u hu
      have hud := (le_natDegree_of_mem_supp u hu).trans hdeg
      simp only [homogenize_C_mul, homogenize_X_pow hud, map_mul, map_pow,
        MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring

private theorem field_sum_pow (p e : ℕ) [Fact p.Prime] (he : e ≠ 0) :
    (∑ x : ZMod p, x ^ e) = if p - 1 ∣ e then -1 else 0 := by
  classical
  let φ : (ZMod p)ˣ ↪ ZMod p := ⟨fun x => x, Units.val_injective⟩
  have hmap : univ.map φ = univ \ {0} := by
    ext x
    simpa only [mem_map, mem_univ, Function.Embedding.coeFn_mk, true_and, mem_sdiff,
      mem_singleton, φ] using! (isUnit_iff_ne_zero (a := x))
  calc
    (∑ x : ZMod p, x ^ e) = ∑ x ∈ univ \ {(0 : ZMod p)}, x ^ e := by
      rw [← sum_sdiff ({0} : Finset (ZMod p)).subset_univ, sum_singleton, zero_pow he, add_zero]
    _ = ∑ x : (ZMod p)ˣ, (x ^ e : ZMod p) := by simp [φ, ← hmap, univ.sum_map φ]
    _ = _ := by rw [FiniteField.sum_pow_units, ZMod.card]

private theorem primeFull_entry (p : ℕ) [Fact p.Prime] (i j : ZMod p) :
    (primeFull p i j : ZMod p) = (i ^ 2 + 5 * i * j + 5 * j ^ 2) ^ (p / 2) := by
  rw [primeFull, ← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_pow]
  push_cast
  simp

private theorem pow_mem_kernel (p s : ℕ) [Fact p.Prime]
    (hodd : p % 2 = 1) (hs : 0 < s) (hs' : s < p - 1)
    (hcoeff : ((jacobiQuadratic (R := ZMod p)) ^ ((p - 1)/2)).coeff s = 0) :
    (primeFull p).map (Int.castRingHom (ZMod p)) *ᵥ (fun x => x ^ s) = 0 := by
  classical
  let M := (p - 1) / 2
  let P := (jacobiQuadratic (R := ZMod p)) ^ M
  have hpM : p / 2 = M := by dsimp [M]; omega
  have hm : 2 * M = p - 1 := by dsimp [M]; omega
  have hdeg : P.natDegree ≤ 2 * M := by
    dsimp [P]
    simpa [mul_comm] using natDegree_pow_le_of_le M (q_degree (R := ZMod p))
  ext x
  change (∑ y : ZMod p, (primeFull p x y : ZMod p) * y ^ s) = 0
  simp only [primeFull_entry, hpM]
  simp_rw [quadratic_power_expansion, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro u hu
  change (∑ y : ZMod p, ((P.coeff u * x^u) * y^(2*M-u))*y^s) = 0
  have hpoint (y : ZMod p) : ((P.coeff u * x^u) * y^(2*M-u))*y^s =
      (P.coeff u * x^u) * y^(2*M-u+s) := by rw [mul_assoc, ← pow_add]
  simp_rw [hpoint]
  rw [← Finset.mul_sum, field_sum_pow p (2*M-u+s) (by omega)]
  by_cases he : u = s
  · simp only [he, P, M, hcoeff, zero_mul]
  · have hud := (le_natDegree_of_mem_supp u hu).trans hdeg
    have hnot : ¬ p - 1 ∣ 2 * M - u + s := by
      rintro ⟨k,hk⟩
      have hkpos : 0 < k := by
        by_contra! h
        rw [Nat.eq_zero_of_le_zero h, mul_zero] at hk
        omega
      have hk1 : k ≤ 1 := by
        by_contra! h
        have hmul := Nat.mul_le_mul_left (p-1) h
        omega
      have hke : k = 1 := by omega
      rw [hke, mul_one] at hk
      exact he (by omega)
    simp [hnot]

private theorem powDiff_ne_zero (p s t : ℕ) [Fact p.Prime] (hst : s < t) (htp : t < p) :
    (fun x : ZMod p => x ^ s - x ^ t) ≠ 0 := by
  classical
  intro hf
  let P : (ZMod p)[X] := X ^ s - X ^ t
  have hP : P ≠ 0 := by
    intro h
    have hc := congrArg (fun f : (ZMod p)[X] => f.coeff s) h
    simpa [P, coeff_X_pow, hst.ne, hst.ne.symm] using hc
  have hb : (univ : Finset (ZMod p)).val ⊆ P.roots := by
    intro x hx
    apply (mem_roots hP).2
    simpa [P, IsRoot] using congrFun hf x
  have hcard := card_le_degree_of_subset_roots hb
  rw [card_univ, ZMod.card] at hcard
  have hdeg : P.natDegree ≤ t := by
    apply (natDegree_sub_le _ _).trans
    exact max_le (le_trans (natDegree_X_pow_le s) hst.le) (natDegree_X_pow_le t)
  omega

def quarterVector (p : ℕ) (x : ZMod p) : ZMod p := x ^ (p / 4) - x ^ (p - 1 - p / 4)

theorem quarterVector_kernel (p : ℕ) [Fact p.Prime] (hp : 5 < p)
    (hc : p % 20 = 11 ∨ p % 20 = 13 ∨ p % 20 = 17 ∨ p % 20 = 19) :
    quarterVector p ≠ 0 ∧ quarterVector p 0 = 0 ∧ quarterVector p 1 = 0 ∧
      quarterVector p (-1) = 0 ∧
      (primeFull p).map (Int.castRingHom (ZMod p)) *ᵥ quarterVector p = 0 := by
  unfold quarterVector
  let s := p / 4
  let t := p - 1 - s
  have hspos : 0 < s := by dsimp [s]; omega
  have hst : s < t := by dsimp [s,t]; omega
  have ht : t < p - 1 := by dsimp [s,t]; omega
  have hodd : p % 2 = 1 := by omega
  obtain ⟨hs0, ht0⟩ := quarter_coefficients_zero p hp hc
  have hks := pow_mem_kernel p s hodd hspos (hst.trans ht) hs0
  have hkt := pow_mem_kernel p t hodd (hspos.trans hst) ht ht0
  refine ⟨powDiff_ne_zero p s t hst (by omega), ?_, by simp, ?_, ?_⟩
  · change (0 : ZMod p)^s - 0^t = 0
    simp [zero_pow hspos.ne', zero_pow (hspos.trans hst).ne']
  · have htpar : t = s + 2 * ((t - s)/2) := by dsimp [t,s]; omega
    have hpow : (-1 : ZMod p)^t = (-1)^s := by
      rw [htpar, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
    change (-1 : ZMod p)^s - (-1)^t = 0
    rw [hpow,sub_self]
  · exact (Matrix.mulVec_sub _ _ _).trans (by rw [hks,hkt,sub_self])

theorem prime_modular_kernel (p : ℕ) [Fact p.Prime] (hp : 5 < p)
    (hc : p % 20 = 11 ∨ p % 20 = 13 ∨ p % 20 = 17 ∨ p % 20 = 19) :
    ∃ v : ZMod p → ZMod p, v ≠ 0 ∧ v 0 = 0 ∧ v 1 = 0 ∧ v (-1) = 0 ∧
      (primeFull p).map (Int.castRingHom (ZMod p)) *ᵥ v = 0 :=
  ⟨quarterVector p, quarterVector_kernel p hp hc⟩

end TruncatedJacobi

end

section

namespace TruncatedJacobi

open Finset Matrix

private def signedLift {p : ℕ} (c z : ZMod p) : ℤ :=
  if z = c then 1 else if z = -c then -1 else 0

private theorem quartic_lift (p : ℕ) [Fact p.Prime] (c z : ZMod p)
    (hz : z = 0 ∨ z ^ 4 = 1) (hc : c ^ 2 = -1) (h2 : (2 : ZMod p) ≠ 0) :
    (2*c) * (signedLift c z : ZMod p) = z - z ^ 3 := by
  have hc0 : c ≠ 0 := by
    intro h
    rw [h] at hc
    simpa using hc
  have hc1 : c ≠ 1 := by
    intro h
    rw [h, one_pow] at hc
    apply h2
    linear_combination hc
  have hcn1 : c ≠ -1 := by
    intro h
    rw [h, neg_one_sq] at hc
    apply h2
    linear_combination hc
  have hnc : -c ≠ c := by
    intro h
    have hh : 2*c = 0 := by linear_combination -h
    exact (mul_ne_zero h2 hc0) hh
  have hc3 : c ^ 3 = -c := by
    rw [show 3 = 2 + 1 by decide, pow_add, hc, pow_one, neg_one_mul]
  rcases hz with rfl | hz
  · simp [signedLift, hc0, hc0.symm]
  have hprod : ((z-1)*(z+1))*((z-c)*(z+c)) = 0 := by
    calc
      _ = z ^ 4 - 1 - (z^2-1)*(c^2+1) := by ring
      _ = 0 := by rw [hz,hc]; ring
  rcases mul_eq_zero.mp hprod with hz01 | hzoc
  · rcases mul_eq_zero.mp hz01 with hz1 | hzn1
    · have h : z = 1 := sub_eq_zero.mp hz1
      subst z
      simp [signedLift, hc1.symm, show (1 : ZMod p) ≠ -c by
        intro h; exact hcn1 (by linear_combination h)]
    · have h : z = -1 := by linear_combination hzn1
      subst z
      simp [signedLift, hcn1.symm, show (-1 : ZMod p) ≠ -c by
        intro h; exact hc1 (by linear_combination h)] <;> norm_num
  · rcases mul_eq_zero.mp hzoc with hzc | hznc
    · have h : z = c := sub_eq_zero.mp hzc
      subst z
      simp [signedLift, hc3] <;> ring
    · have h : z = -c := by linear_combination hznc
      subst z
      have hnegcube : (-c)^3 = c := by
        calc
          (-c)^3 = -(c^3) := by ring
          _ = c := by rw [hc3, neg_neg]
      simp only [signedLift, if_neg hnc, if_true, Int.cast_neg, Int.cast_one, hnegcube]
      ring

private theorem cast_zero_small (p : ℕ) (a : ℤ) (hz : (a : ZMod p) = 0)
    (ha : |a| < (p : ℤ)) : a = 0 :=
  Int.eq_zero_of_abs_lt_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).1 hz) ha

private theorem jacobi_abs_le_one (x : ℤ) (p : ℕ) :
    |jacobiSym x p| ≤ 1 := Int.abs_le_one_iff.2 (jacobiSym.trichotomy x p)

theorem prime_integral_kernel (p : ℕ) [Fact p.Prime] (hp : 5 < p)
    (hc : p % 20 = 13 ∨ p % 20 = 17) :
    ∃ v : ZMod p → ℤ, v ≠ 0 ∧ v 0 = 0 ∧ v 1 = 0 ∧ v (-1) = 0 ∧
      primeFull p *ᵥ v = 0 := by
  classical
  let s := p / 4
  have hs : 0 < s := by dsimp [s]; omega
  have h4 : 4 * s = p - 1 := by dsimp [s]; omega
  have h3 : 3 * s = p - 1 - p / 4 := by dsimp [s]; omega
  have hc4 : p % 4 = 1 := by omega
  obtain ⟨c,hcSq⟩ :=
    (ZMod.exists_sq_eq_neg_one_iff (p := p)).2 (by omega : p % 4 ≠ 3)
  have hc2 : c ^ 2 = -1 := by simpa [pow_two] using hcSq.symm
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 2 := (CharP.cast_eq_zero_iff (ZMod p) p 2).1 h
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  have hscale : (2*c : ZMod p) ≠ 0 := by
    refine mul_ne_zero h2 ?_
    intro he
    rw [he] at hc2
    simpa using hc2
  let v : ZMod p → ℤ := fun x => signedLift c (x^s)
  have hcast (x : ZMod p) : (2*c) * (v x : ZMod p) = quarterVector p x := by
    have hpow : x^(p-1-p/4) = (x^s)^3 := by
      rw [← h3, Nat.mul_comm 3 s, pow_mul]
    change (2*c) * (signedLift c (x^s) : ZMod p) = x^s - x^(p-1-p/4)
    rw [hpow]
    apply quartic_lift p c (x^s) _ hc2 h2
    by_cases hx : x = 0
    · left
      simp [hx,zero_pow hs.ne']
    · right
      rw [← pow_mul, Nat.mul_comm, h4]
      exact ZMod.pow_card_sub_one_eq_one hx
  have habs (x : ZMod p) : |v x| ≤ 1 := by
    dsimp [v, signedLift]
    split_ifs <;> norm_num
  have hinert : p % 20 = 11 ∨ p % 20 = 13 ∨ p % 20 = 17 ∨ p % 20 = 19 := by omega
  obtain ⟨hnz,hw0,hw1,hwn1,hkw⟩ := quarterVector_kernel p hp hinert
  have hvzero (x : ZMod p) (hx : quarterVector p x = 0) : v x = 0 := by
    have hz := (hcast x).trans hx
    refine cast_zero_small p _ ((mul_eq_zero.mp hz).resolve_left hscale) ?_
    exact lt_of_le_of_lt (habs x) (by exact_mod_cast (show 1 < p by omega))
  have hv0 := hvzero 0 hw0
  refine ⟨v, ?_, hv0, hvzero 1 hw1, hvzero (-1) hwn1, ?_⟩
  · intro he
    apply hnz
    funext x
    rw [← hcast, he]
    simp
  · ext i
    change (∑ j : ZMod p, primeFull p i j * v j) = 0
    let a := ∑ j : ZMod p, primeFull p i j * v j
    have hz : (a : ZMod p) = 0 := by
      apply (mul_eq_zero.mp ?_).resolve_left hscale
      dsimp [a]
      push_cast
      rw [Finset.mul_sum]
      simp_rw [mul_left_comm (2*c), hcast]
      exact congrFun hkw i
    have hb : |a| < (p : ℤ) := by
      have he : (∑ j ∈ univ.erase (0 : ZMod p), primeFull p i j * v j) = a := by
        dsimp [a]
        simpa [hv0] using (Finset.sum_erase_add (univ : Finset (ZMod p))
          (fun j : ZMod p => primeFull p i j * v j) (Finset.mem_univ (0 : ZMod p)))
      calc
        |a| = |∑ j ∈ univ.erase (0 : ZMod p), primeFull p i j * v j| := congrArg abs he.symm
        _ ≤ ∑ j ∈ univ.erase (0 : ZMod p), |primeFull p i j * v j| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ univ.erase (0 : ZMod p), (1 : ℤ) := by
          apply Finset.sum_le_sum
          intro j _
          rw [abs_mul]
          have h1 := jacobi_abs_le_one (((i.val : ℤ)^2 + 5 * (i.val : ℤ) * (j.val : ℤ) +
            5 * (j.val : ℤ)^2)) p
          exact (mul_le_mul h1 (habs j) (abs_nonneg _) (by norm_num)).trans (by simp)
        _ < (p : ℤ) := by
          simp [Finset.card_erase_of_mem, ZMod.card]
          omega
    exact cast_zero_small p a hz hb

end TruncatedJacobi

end

section

namespace TruncatedJacobi

def InertProgression (p : ℕ) : Prop :=
  p % 20 = 11 ∨ p % 20 = 13 ∨ p % 20 = 17 ∨ p % 20 = 19

private theorem jacobi_five_value (r : ℕ) (hr : r < 5) :
    jacobiSym (r : ℤ) 5 =
      if r = 0 then 0 else if r = 1 ∨ r = 4 then 1 else -1 := by
  interval_cases r <;> decide +kernel

private theorem jacobi_neg_five_formula (m : ℕ) (hodd : Odd m) :
    jacobiSym (-5) m =
      (if m % 4 = 1 then 1 else -1) * jacobiSym (((m % 5 : ℕ) : ℤ)) 5 := by
  have hmod2 := Nat.odd_iff.mp hodd
  have hrec : jacobiSym (5 : ℤ) m = jacobiSym (m : ℤ) 5 :=
    jacobiSym.quadratic_reciprocity_one_mod_four (a := 5) (by decide) hodd
  have hmod5 : jacobiSym (m : ℤ) 5 = jacobiSym (((m % 5 : ℕ) : ℤ)) 5 := by
    rw [jacobiSym.mod_left (m : ℤ) 5]
    congr 1
  rw [show (-5 : ℤ) = (-1) * 5 by norm_num, jacobiSym.mul_left,
    jacobiSym.at_neg_one hodd, ZMod.χ₄_nat_eq_if_mod_four, if_neg (by omega), hrec, hmod5]

theorem jacobi_neg_five_iff (m : ℕ) (hodd : Odd m) :
    jacobiSym (-5) m = -1 ↔ InertProgression m := by
  rw [jacobi_neg_five_formula m hodd, jacobi_five_value _ (Nat.mod_lt _ (by decide))]
  have hodd2 := Nat.odd_iff.mp hodd
  unfold InertProgression
  have h5lt : m % 5 < 5 := Nat.mod_lt _ (by decide)
  have htable : m % 5 = 0 ∨ m % 5 = 1 ∨ m % 5 = 2 ∨ m % 5 = 3 ∨ m % 5 = 4 := by omega
  by_cases h4 : m % 4 = 1
  · rw [if_pos h4]
    rcases htable with h5 | h5 | h5 | h5 | h5 <;> norm_num [h5] <;> omega
  · rw [if_neg h4]
    rcases htable with h5 | h5 | h5 | h5 | h5 <;> norm_num [h5] <;> omega

theorem odd_prime_divisor {p m : ℕ} (hpp : p.Prime) (hpm : p ∣ m)
    (hmodd : Odd m) : Odd p := by
  rcases hpp.eq_two_or_odd' with rfl | hpodd
  · exact False.elim ((Nat.not_even_iff_odd.2 hmodd) (even_iff_two_dvd.2 hpm))
  · exact hpodd

theorem inert_prime_divisor {m : ℕ} (hyp : InertProgression m) :
    ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ 5 < p ∧ InertProgression p := by
  have hmodd : Odd m := by
    rw [Nat.odd_iff]
    unfold InertProgression at hyp
    omega
  obtain ⟨p,hpp,hpm,hJ⟩ :=
    jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one ((jacobi_neg_five_iff m hmodd).2 hyp)
  have hpProg := (jacobi_neg_five_iff p (odd_prime_divisor hpp hpm hmodd)).1 hJ
  have hlarge : 5 < p := by unfold InertProgression at hpProg; omega
  exact ⟨p,hpp,hpm,hlarge,hpProg⟩

theorem prime_mod4_one_of_sum_squares {p m : ℕ} [Fact p.Prime]
    (hpodd : Odd p) (hpm : p ∣ m) (hsq : ∃ x y : ℕ, m = x^2 + y^2)
    (hnsq : ¬p*p ∣ m) : p % 4 = 1 := by
  by_contra h4
  have hpmod := Nat.odd_iff.mp hpodd
  have hJ : jacobiSym (-1) p = -1 := by
    rw [jacobiSym.at_neg_one hpodd, ZMod.χ₄_nat_eq_if_mod_four, if_neg (by omega), if_neg h4]
  obtain ⟨x,y,rfl⟩ := hsq
  have hz : (p : ℤ) ∣ (x : ℤ)^2 - (-1)*(y : ℤ)^2 := by
    have hz' : (p : ℤ) ∣ ((x^2 + y^2 : ℕ) : ℤ) := by exact_mod_cast hpm
    convert hz' using 1
    push_cast
    ring
  obtain ⟨hx',hy'⟩ := jacobiSym.prime_dvd_of_eq_neg_one hJ hz
  have hx : p ∣ x := by exact_mod_cast hx'
  have hy : p ∣ y := by exact_mod_cast hy'
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact hnsq ⟨a^2+b^2, by ring⟩

end TruncatedJacobi

end

section

open Finset Matrix

namespace TruncatedJacobi

def numerator (i j : ℕ) : ℤ :=
  (i : ℤ)^2 + 5*(i : ℤ)*(j : ℤ) + 5*(j : ℤ)^2

def full (m : ℕ) : Matrix (ZMod m) (ZMod m) ℤ :=
  fun i j => jacobiSym (numerator i.val j.val) m

def truncated (m : ℕ) : Matrix (Fin (m-3)) (Fin (m-3)) ℤ :=
  fun i j => jacobiSym (numerator (i.val+2) (j.val+2)) m

private theorem shift_val {m : ℕ} (hm : 3 ≤ m) (i : Fin (m-3)) :
    (((i.val+2 : ℕ) : ZMod m)).val = i.val+2 := by
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt]
  have hi := i.isLt
  omega

private def shift {m : ℕ} (hm : 3 ≤ m) : Fin (m-3) ↪ ZMod m :=
  ⟨fun i => ((i.val+2 : ℕ) : ZMod m), fun i j h => by
    apply Fin.ext
    have hh := congrArg ZMod.val h
    rw [shift_val hm i,shift_val hm j] at hh
    omega⟩

private theorem exists_shift_eq {m : ℕ} [NeZero m] (hm : 3 ≤ m) (j : ZMod m)
    (hj0 : j ≠ 0) (hj1 : j ≠ 1) (hjn : j ≠ -1) : ∃ i, shift hm i = j := by
  have hv := ZMod.natCast_zmod_val j
  have hlt := ZMod.val_lt j
  have h0 : j.val ≠ 0 := by
    intro h
    apply hj0
    rw [h] at hv
    simpa only [Nat.cast_zero,Nat.cast_one] using hv.symm
  have h1 : j.val ≠ 1 := by
    intro h
    apply hj1
    rw [h] at hv
    simpa only [Nat.cast_zero,Nat.cast_one] using hv.symm
  have hneg : (-1 : ZMod m).val = m-1 := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne m)
    subst m
    exact ZMod.val_neg_one k
  have hn : j.val ≠ m-1 := by
    intro h
    apply hjn
    rw [← h] at hneg
    simpa only [Nat.cast_zero,Nat.cast_one] using hv.symm.trans ((congrArg (fun k : ℕ => (k : ZMod m)) hneg).symm.trans
      (ZMod.natCast_zmod_val (-1 : ZMod m)))
  let i : Fin (m-3) := ⟨j.val-2,by omega⟩
  refine ⟨i,?_⟩
  change (((j.val-2+2 : ℕ) : ZMod m)) = j
  rw [show j.val-2+2 = j.val by omega]
  exact hv

/-- A full kernel vector vanishing at the three removed coordinates
certifies singularity of the truncated matrix over an integral domain. -/
theorem det_map_truncated_eq_zero_of_full_kernel {m : ℕ} [NeZero m] (hm : 3 ≤ m)
    {R : Type*} [CommRing R] [IsDomain R] (v : ZMod m → R) (hv : v ≠ 0)
    (hzero : v 0 = 0) (hone : v 1 = 0) (hneg : v (-1) = 0)
    (hker : (full m).map (Int.castRingHom R) *ᵥ v = 0) :
    ((truncated m).map (Int.castRingHom R)).det = 0 := by
  classical
  let e := shift hm
  let u (i : Fin (m-3)) := v (e i)
  have hz (j : ZMod m) (h : j ∉ (Finset.univ : Finset (Fin (m-3))).map e) :
      v j = 0 := by
    by_cases hj0 : j = 0
    · simpa [hj0] using hzero
    by_cases hj1 : j = 1
    · simpa [hj1] using hone
    by_cases hjn : j = -1
    · simpa [hjn] using hneg
    obtain ⟨i,hi⟩ := exists_shift_eq hm j hj0 hj1 hjn
    exact (h (mem_map.mpr ⟨i,mem_univ _,hi⟩)).elim
  have hu : u ≠ 0 := by
    intro h
    apply hv
    funext j
    by_cases hj : j ∈ (Finset.univ : Finset (Fin (m-3))).map e
    · obtain ⟨i,_,rfl⟩ := mem_map.mp hj
      exact congrFun h i
    · exact hz j hj
  have hMat (i j : Fin (m-3)) : truncated m i j = full m (e i) (e j) := by
    change jacobiSym (numerator (i.val+2) (j.val+2)) m =
      jacobiSym (numerator (((i.val+2 : ℕ) : ZMod m).val)
        (((j.val+2 : ℕ) : ZMod m).val)) m
    rw [shift_val hm i,shift_val hm j]
  have hk : (truncated m).map (Int.castRingHom R) *ᵥ u = 0 := by
    funext i
    let f (j : ZMod m) := (full m (e i) j : R) * v j
    have hr : (∑ j, f j) = 0 := congrFun hker (e i)
    change (∑ j : Fin (m-3), (truncated m i j : R) * u j) = 0
    simp_rw [hMat]
    change (∑ j : Fin (m-3), f (e j)) = 0
    rw [← Finset.sum_map, Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => by
      change (full m (e i) j : R) * v j = 0
      rw [hz j hj,mul_zero])]
    exact hr
  by_contra hd
  exact hu (Matrix.eq_zero_of_mulVec_eq_zero hd hk)

private theorem cast_numerator (p i j : ℕ) :
    (numerator i j : ZMod p) =
      (i : ZMod p)^2 + 5*(i : ZMod p)*(j : ZMod p) + 5*(j : ZMod p)^2 := by
  simp [numerator]

/-- The full Jacobi matrix factors entrywise in the CRT indices. -/
theorem full_crt {p b : ℕ} [NeZero p] [NeZero b] [NeZero (p*b)]
    (hc : p.Coprime b) (i j : ZMod (p*b)) :
    full (p*b) i j = full p (ZMod.chineseRemainder hc i).1 (ZMod.chineseRemainder hc j).1 *
      full b (ZMod.chineseRemainder hc i).2 (ZMod.chineseRemainder hc j).2 := by
  let e := ZMod.chineseRemainder hc
  let ep := (RingHom.fst (ZMod p) (ZMod b)).comp e.toRingHom
  let eb := (RingHom.snd (ZMod p) (ZMod b)).comp e.toRingHom
  have hp (a : ZMod (p*b)) : (e a).1 = (a.val : ZMod p) := by
    calc
      (e a).1 = ep a := rfl
      _ = ep (a.val : ZMod (p*b)) := congrArg ep (ZMod.natCast_zmod_val a).symm
      _ = _ := map_natCast ep a.val
  have hb (a : ZMod (p*b)) : (e a).2 = (a.val : ZMod b) := by
    calc
      (e a).2 = eb a := rfl
      _ = eb (a.val : ZMod (p*b)) := congrArg eb (ZMod.natCast_zmod_val a).symm
      _ = _ := map_natCast eb a.val
  have hp' : jacobiSym (numerator i.val j.val) p =
      jacobiSym (numerator (e i).1.val (e j).1.val) p := by
    apply jacobiSym.mod_left'
    apply (ZMod.intCast_eq_intCast_iff' _ _ p).mp
    rw [cast_numerator,cast_numerator,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,hp,hp]
  have hb' : jacobiSym (numerator i.val j.val) b =
      jacobiSym (numerator (e i).2.val (e j).2.val) b := by
    apply jacobiSym.mod_left'
    apply (ZMod.intCast_eq_intCast_iff' _ _ b).mp
    rw [cast_numerator,cast_numerator,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,hb,hb]
  change jacobiSym (numerator i.val j.val) (p*b) =
    jacobiSym (numerator (e i).1.val (e j).1.val) p *
      jacobiSym (numerator (e i).2.val (e j).2.val) b
  rw [jacobiSym.mul_right,hp',hb']

/-- Extend a nonzero full kernel vector on the first CRT factor by zero
off the second-coordinate zero fiber. The three removed entries vanish. -/
theorem exists_full_mul_kernel_of_left {p b : ℕ} [NeZero p] [NeZero b] [NeZero (p*b)]
    (hc : p.Coprime b) (hb : 1 < b) {R : Type*} [CommRing R]
    (v : ZMod p → R) (hv : v ≠ 0) (hv0 : v 0 = 0)
    (hker : (full p).map (Int.castRingHom R) *ᵥ v = 0) :
    ∃ w : ZMod (p*b) → R, w ≠ 0 ∧ w 0 = 0 ∧ w 1 = 0 ∧ w (-1) = 0 ∧
      (full (p*b)).map (Int.castRingHom R) *ᵥ w = 0 := by
  classical
  letI : Fact (1 < b) := ⟨hb⟩
  let e := ZMod.chineseRemainder hc
  let w (i : ZMod (p*b)) : R := if (e i).2 = 0 then v (e i).1 else 0
  have hw : w ≠ 0 := by
    intro h
    apply hv
    funext a
    have ha := congrFun h (e.symm (a,0))
    simpa [w] using ha
  refine ⟨w,hw,by simp [w,hv0],by simp [w],by simp [w],?_⟩
  funext i
  let f (a : ZMod p) := (full p (e i).1 a : R)
  let g (d : ZMod b) := (full b (e i).2 d : R)
  have hs : (∑ j : ZMod (p*b), (full (p*b) i j : R) * w j) =
      ∑ y : ZMod p × ZMod b, (f y.1 * g y.2) * (if y.2 = 0 then v y.1 else 0) := by
    apply Fintype.sum_equiv e.toEquiv
    intro j
    rw [full_crt hc i j,Int.cast_mul]
    rfl
  change (∑ j : ZMod (p*b), (full (p*b) i j : R) * w j) = 0
  rw [hs,Fintype.sum_prod_type]
  have hinner (a : ZMod p) :
      (∑ d : ZMod b, (f a * g d) * (if d = 0 then v a else 0)) =
        (f a * g 0) * v a := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro d _ hd
      simp [hd]
    · simp
  simp_rw [hinner]
  have he : (∑ a : ZMod p, (f a * g 0) * v a) = g 0 * ∑ a, f a * v a := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    ring
  rw [he,show (∑ a, f a * v a) = 0 from congrFun hker (e i).1,mul_zero]

end TruncatedJacobi

end

section

namespace TruncatedJacobi

open Finset Matrix

/-- The periodically repeated rows force singularity when a square divides
the denominator. The period can be taken to be p times the remaining factor. -/
theorem det_truncated_eq_zero_of_square_factor (p c : ℕ)
    (hp : 2 ≤ p) (hc : 0 < c) (hm : 7 ≤ p*p*c) :
    (truncated (p*p*c)).det = 0 := by
  let d := p*c
  let m := p*p*c
  have hd0 : 0 < d := Nat.mul_pos (by omega) hc
  have h2 : 2*d ≤ m := by
    change 2*(p*c) ≤ p*p*c
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ hp
  have hd : d < m-3 := by omega
  let i : Fin (m-3) := ⟨0,by omega⟩
  let j : Fin (m-3) := ⟨d,hd⟩
  have hij : i ≠ j := by
    intro h
    have hv : 0 = d := congrArg Fin.val h
    omega
  apply Matrix.det_zero_of_row_eq hij
  funext k
  let x := k.val+2
  change jacobiSym (numerator 2 x) m = jacobiSym (numerator (d+2) x) m
  have hdiff : numerator (d+2) x - numerator 2 x =
      (d : ℤ) * ((d : ℤ) + 4 + 5 * (x : ℤ)) := by
    unfold numerator
    push_cast
    ring
  have hval (q : ℕ) (hq : q ∣ d) :
      jacobiSym (numerator 2 x) q = jacobiSym (numerator (d+2) x) q := by
    apply jacobiSym.mod_left'
    apply Int.modEq_iff_dvd.mpr
    rw [hdiff]
    exact (Int.natCast_dvd_natCast.mpr hq).trans (dvd_mul_right _ _)
  have hpdiv : p ∣ d := dvd_mul_right p c
  have hcdiv : c ∣ d := dvd_mul_left c p
  change jacobiSym (numerator 2 x) (p*p*c) =
    jacobiSym (numerator (d+2) x) (p*p*c)
  have hpp : p*p ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  have hp0 : p ≠ 0 := by omega
  rw [jacobiSym.mul_right' _ hpp hc.ne',jacobiSym.mul_right' _ hpp hc.ne',
    jacobiSym.mul_right' _ hp0 hp0,jacobiSym.mul_right' _ hp0 hp0,hval p hpdiv,hval c hcdiv]

/-- A kernel at a coprime factor produces a zero determinant after truncation
even when the remaining factor is one. -/
theorem det_map_truncated_eq_zero_of_coprime_factor {p b : ℕ} [NeZero p]
    (hp : 3 ≤ p) (hb : 0 < b) (hc : p.Coprime b)
    {R : Type*} [CommRing R] [IsDomain R] (v : ZMod p → R) (hv : v ≠ 0)
    (hv0 : v 0 = 0) (hv1 : v 1 = 0) (hvn : v (-1) = 0)
    (hker : (full p).map (Int.castRingHom R) *ᵥ v = 0) :
    ((truncated (p*b)).map (Int.castRingHom R)).det = 0 := by
  letI : NeZero b := ⟨hb.ne'⟩
  letI : NeZero (p*b) := ⟨Nat.mul_ne_zero (NeZero.ne p) (NeZero.ne b)⟩
  by_cases h1 : b = 1
  · subst b
    rw [Nat.mul_one]
    exact det_map_truncated_eq_zero_of_full_kernel hp v hv hv0 hv1 hvn hker
  · obtain ⟨w,hw,w0,w1,wn,wker⟩ :=
      exists_full_mul_kernel_of_left hc (by omega) v hv hv0 hker
    have hm : 3 ≤ p*b := by
      have h := Nat.mul_le_mul_left p (show 1 ≤ b by omega)
      omega
    exact det_map_truncated_eq_zero_of_full_kernel hm w hw w0 w1 wn wker

theorem det_truncated_eq_zero_of_coprime_factor {p b : ℕ} [NeZero p]
    (hp : 3 ≤ p) (hb : 0 < b) (hc : p.Coprime b) (v : ZMod p → ℤ) (hv : v ≠ 0)
    (hv0 : v 0 = 0) (hv1 : v 1 = 0) (hvn : v (-1) = 0)
    (hker : full p *ᵥ v = 0) :
    (truncated (p*b)).det = 0 := by
  have hpmap : (full p).map (Int.castRingHom ℤ) = full p := by
    ext i j
    simp
  have htmap : (truncated (p*b)).map (Int.castRingHom ℤ) = truncated (p*b) := by
    ext i j
    simp
  have hk : (full p).map (Int.castRingHom ℤ) *ᵥ v = 0 := by
    rw [hpmap]
    exact hker
  have h := det_map_truncated_eq_zero_of_coprime_factor hp hb hc v hv hv0 hv1 hvn hk
  rw [htmap] at h
  exact h

theorem gcd_truncated_ne_one_of_coprime_factor {p b : ℕ} [Fact p.Prime]
    (hp : 3 ≤ p) (hb : 0 < b) (hc : p.Coprime b) (v : ZMod p → ZMod p) (hv : v ≠ 0)
    (hv0 : v 0 = 0) (hv1 : v 1 = 0) (hvn : v (-1) = 0)
    (hker : (full p).map (Int.castRingHom (ZMod p)) *ᵥ v = 0) :
    Int.gcd (truncated (p*b)).det (p*b : ℕ) ≠ 1 := by
  have hz := det_map_truncated_eq_zero_of_coprime_factor hp hb hc v hv hv0 hv1 hvn hker
  change ((Int.castRingHom (ZMod p)).mapMatrix (truncated (p*b))).det = 0 at hz
  rw [← RingHom.map_det] at hz
  have hpD := (ZMod.intCast_zmod_eq_zero_iff_dvd (truncated (p*b)).det p).mp hz
  have hg : p ∣ Int.gcd (truncated (p*b)).det (p*b : ℕ) := by
    apply Nat.dvd_gcd (Int.natCast_dvd.mp hpD)
    change p ∣ ((p*b : ℕ) : ℤ).natAbs
    rw [Int.natAbs_natCast]
    exact dvd_mul_right p b
  intro h
  rw [h] at hg
  exact (by omega : p ≠ 1) (Nat.dvd_one.mp hg)

/-- Exact reindexing to the catalogue's integer-entry expression. -/
theorem det_truncated_odd (n : ℕ) :
    (truncated (2*n+1)).det =
      (Matrix.of fun i j : Fin (2*n-2) =>
        jacobiSym (((i : ℤ)+2)^2 + 5*((i : ℤ)+2)*((j : ℤ)+2) + 5*((j : ℤ)+2)^2)
          (2*n+1)).det := by
  let h : 2*n-2 = (2*n+1)-3 := by omega
  let e := finCongr h
  have he : (truncated (2*n+1)).submatrix e e =
      Matrix.of (fun i j : Fin (2*n-2) =>
        jacobiSym (((i : ℤ)+2)^2 + 5*((i : ℤ)+2)*((j : ℤ)+2) + 5*((j : ℤ)+2)^2)
          (2*n+1)) := by
    ext i j
    simp [truncated,numerator,e]
  rw [← he, Matrix.det_submatrix_equiv_self]

end TruncatedJacobi

end

section

namespace TruncatedJacobi

open Matrix

private theorem primeFull_eq_full (p : ℕ) : primeFull p = full p := rfl

private theorem det_zero_of_repeated_prime {m : ℕ} (hm : 7 ≤ m)
    (h : ∃ p : ℕ, p.Prime ∧ p*p ∣ m) : (truncated m).det = 0 := by
  obtain ⟨p,hp,b,rfl⟩ := h
  have hb : 0 < b := by
    by_contra! h
    have he : b = 0 := by omega
    simp [he] at hm
  exact det_truncated_eq_zero_of_square_factor p b hp.two_le hb hm

private theorem cofactor_properties {p b m : ℕ} (hpp : p.Prime) (hm : 0 < m)
    (hmb : m = p*b) (hnsq : ¬∃ q : ℕ, q.Prime ∧ q*q ∣ m) :
    0 < b ∧ p.Coprime b := by
  constructor
  · by_contra! h
    have hz : b = 0 := by omega
    simp [hz] at hmb
    omega
  · apply hpp.coprime_iff_not_dvd.2
    intro hb
    apply hnsq
    refine ⟨p,hpp,?_⟩
    rw [hmb]
    exact Nat.mul_dvd_mul_left p hb

theorem determinant_eq_zero_in_sum_of_squares_case (m : ℕ)
    (hh : m % 20 = 13 ∨ m % 20 = 17) (hs : ∃ x y : ℕ, m = x^2+y^2) :
    (truncated m).det = 0 := by
  have hm : 7 ≤ m := by omega
  by_cases hsq : ∃ p : ℕ, p.Prime ∧ p*p ∣ m
  · exact det_zero_of_repeated_prime hm hsq
  · have hmProg : InertProgression m := by unfold InertProgression; omega
    have hmOdd : Odd m := Nat.odd_iff.2 (by omega)
    obtain ⟨p,hpp,hpm,hp,hhp⟩ := inert_prime_divisor hmProg
    letI : Fact p.Prime := ⟨hpp⟩
    have hpodd := odd_prime_divisor hpp hpm hmOdd
    have hp4 := prime_mod4_one_of_sum_squares hpodd hpm hs (fun h => hsq ⟨p,hpp,h⟩)
    have hprog : p % 20 = 13 ∨ p % 20 = 17 := by unfold InertProgression at hhp; omega
    obtain ⟨v,hv,hv0,hv1,hvn,hker⟩ := prime_integral_kernel p hp hprog
    rw [primeFull_eq_full] at hker
    obtain ⟨b,hb⟩ := hpm
    obtain ⟨hb0,hbc⟩ := cofactor_properties hpp (by omega) hb hsq
    rw [hb]
    exact det_truncated_eq_zero_of_coprime_factor (by omega) hb0 hbc v hv hv0 hv1 hvn hker

theorem determinant_gcd_ne_one_in_other_case (m : ℕ)
    (hh : m % 20 = 11 ∨ m % 20 = 19) :
    Int.gcd (truncated m).det (m : ℤ) ≠ 1 := by
  have hm : 7 ≤ m := by omega
  by_cases hsq : ∃ p : ℕ, p.Prime ∧ p*p ∣ m
  · rw [det_zero_of_repeated_prime hm hsq, Int.gcd_zero_left, Int.natAbs_natCast]
    omega
  · have hmProg : InertProgression m := by unfold InertProgression; omega
    obtain ⟨p,hpp,hpm,hp,hprog⟩ := inert_prime_divisor hmProg
    letI : Fact p.Prime := ⟨hpp⟩
    obtain ⟨v,hv,hv0,hv1,hvn,hker⟩ := prime_modular_kernel p hp hprog
    rw [primeFull_eq_full] at hker
    obtain ⟨b,hb⟩ := hpm
    obtain ⟨hb0,hbc⟩ := cofactor_properties hpp (by omega) hb hsq
    rw [hb]
    exact gcd_truncated_ne_one_of_coprime_factor (by omega) hb0 hbc v hv hv0 hv1 hvn hker

private theorem catalogue_det (n : ℕ) : (truncated (2*n+1)).det = OMA.S_oeis_a372394.a n :=
  det_truncated_odd n

end TruncatedJacobi

theorem OMA.solution : type_of% @OMA.S_oeis_a372394.main := by
  constructor
  · intro n hn hmod hs
    rw [← TruncatedJacobi.catalogue_det]
    exact TruncatedJacobi.determinant_eq_zero_in_sum_of_squares_case (2*n+1) (by omega) hs
  · intro n hn hmod
    rw [← TruncatedJacobi.catalogue_det]
    exact TruncatedJacobi.determinant_gcd_ne_one_in_other_case (2*n+1) (by omega)

end
