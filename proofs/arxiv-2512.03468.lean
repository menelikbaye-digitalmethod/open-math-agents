import OMAStatements.S_arxiv_2512_03468
import Mathlib

open OMA.S_arxiv_2512_03468

private def M (P Q : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![P, -Q; 1, 0]

private lemma mat2_ch (N : Matrix (Fin 2) (Fin 2) ℤ) :
    N ^ 2 = N.trace • N - N.det • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
  rw [sq]
  ext i j
  rcases i with ⟨i, hi⟩
  rcases j with ⟨j, hj⟩
  interval_cases i <;> interval_cases j <;>
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.one_apply,
      smul_eq_mul, Matrix.trace, Matrix.diag_apply, Matrix.det_fin_two, Fin.sum_univ_two,
      Fin.zero_eta, Fin.mk_one, Fin.reduceEq, ite_true, ite_false] <;> ring

private lemma M_det (P Q : ℤ) : (M P Q).det = Q := by
  simp [M, Matrix.det_fin_two]

private lemma M_trace (P Q : ℤ) : (M P Q).trace = P := by
  simp [M, Matrix.trace]

private lemma trace_pow_eq_V (N : Matrix (Fin 2) (Fin 2) ℤ) (r : ℕ) :
    (N ^ r).trace = V N.trace N.det r := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    rcases r with _ | _ | r
    · simp [V, Matrix.trace]
    · simp [V]
    · have hpow : N ^ (r + 2) = N ^ r * N ^ 2 := by rw [pow_add]
      rw [hpow, mat2_ch N, mul_sub, mul_smul_comm, mul_smul_comm, mul_one, ← pow_succ]
      simp only [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, V]
      rw [ih (r + 1) (by omega), ih r (by omega)]

private lemma V_eq_trace (P Q : ℤ) (n : ℕ) : V P Q n = (M P Q ^ n).trace := by
  have h := trace_pow_eq_V (M P Q) n
  rw [M_trace, M_det] at h
  exact h.symm

private lemma V_mul (P Q : ℤ) (m r : ℕ) : V P Q (m * r) = V (V P Q m) (Q ^ m) r := by
  rw [V_eq_trace P Q (m * r), pow_mul, trace_pow_eq_V, ← V_eq_trace, Matrix.det_pow, M_det]

private lemma V_prime_mod (A B : ℤ) (p : ℕ) (hp : p.Prime) :
    Int.ModEq p (V A B p) A := by
  have hfact : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.intCast_eq_intCast_iff]
  let a : ZMod p := A
  let b : ZMod p := B
  let f : Polynomial (ZMod p) := Polynomial.X ^ 2 - Polynomial.C a * Polynomial.X + Polynomial.C b
  have hdeg : f.natDegree = 2 := by
    dsimp [f]
    compute_degree!
  have hf0 : f ≠ 0 := by
    intro h
    rw [h, Polynomial.natDegree_zero] at hdeg
    omega
  let pb := AdjoinRoot.powerBasis hf0
  have hdim : Module.finrank (ZMod p) (AdjoinRoot f) = 2 := by
    rw [PowerBasis.finrank pb, AdjoinRoot.powerBasis_dim, hdeg]
  have hnt : Nontrivial (AdjoinRoot f) := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    have hz : Module.finrank (ZMod p) (AdjoinRoot f) = 0 := Module.finrank_zero_of_subsingleton
    omega
  have inj : Function.Injective (AdjoinRoot.of f) := by
    rw [← AdjoinRoot.algebraMap_eq]
    exact RingHom.injective (algebraMap (ZMod p) (AdjoinRoot f))
  have hchar : CharP (AdjoinRoot f) p := (RingHom.charP_iff_charP (AdjoinRoot.of f) p).mp inferInstance
  apply inj
  let α : AdjoinRoot f := AdjoinRoot.root f
  let β : AdjoinRoot f := AdjoinRoot.of f a - α
  have hroot : α ^ 2 = AdjoinRoot.of f a * α - AdjoinRoot.of f b := by
    have h0 := AdjoinRoot.eval₂_root f
    dsimp [f] at h0
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_pow,
      Polynomial.eval₂_X, Polynomial.eval₂_mul, Polynomial.eval₂_C] at h0
    exact sub_eq_zero.mp (by linear_combination h0)
  have hαβ : α + β = AdjoinRoot.of f a := by dsimp [β]; ring
  have hβ2 : β ^ 2 = AdjoinRoot.of f a * β - AdjoinRoot.of f b := by
    dsimp [β]; linear_combination hroot
  have hV : ∀ m : ℕ, AdjoinRoot.of f (V A B m : ZMod p) = α ^ m + β ^ m := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      rcases m with _ | _ | m
      · simp only [V, Int.cast_ofNat, map_ofNat, pow_zero]
        ring
      · simp [V, hαβ, a]
      · have ih1 := ih (m + 1) (by omega)
        have ih0 := ih m (by omega)
        simp only [V, Int.cast_sub, Int.cast_mul, map_sub, map_mul]
        change AdjoinRoot.of f a * AdjoinRoot.of f (V A B (m + 1) : ZMod p) -
            AdjoinRoot.of f b * AdjoinRoot.of f (V A B m : ZMod p) = α ^ (m + 2) + β ^ (m + 2)
        rw [ih1, ih0]
        have hαm : α ^ (m + 2) = α ^ m * α ^ 2 := by rw [pow_add]
        have hβm : β ^ (m + 2) = β ^ m * β ^ 2 := by rw [pow_add]
        have hα1 : α ^ (m + 1) = α ^ m * α := by rw [pow_succ]
        have hβ1 : β ^ (m + 1) = β ^ m * β := by rw [pow_succ]
        rw [hαm, hβm, hα1, hβ1, hroot, hβ2]
        ring
  rw [hV p, ← add_pow_char α β p, hαβ, ← map_pow, ZMod.pow_card]

private lemma mat_pow_expand (X Δ : Matrix (Fin 2) (Fin 2) ℤ) (c : ℤ) (m : ℕ) :
    ∃ R : Matrix (Fin 2) (Fin 2) ℤ,
      (X + c • Δ) ^ m = X ^ m + c • (∑ i ∈ Finset.range m, X ^ i * Δ * X ^ (m - 1 - i)) +
        c ^ 2 • R := by
  induction m with
  | zero =>
    refine ⟨0, ?_⟩
    simp
  | succ m ih =>
    rcases ih with ⟨R, hR⟩
    refine ⟨R * (X + c • Δ) + (∑ i ∈ Finset.range m, X ^ i * Δ * X ^ (m - 1 - i)) * Δ, ?_⟩
    have hsum : (∑ i ∈ Finset.range m, X ^ i * Δ * X ^ (m - 1 - i)) * X + X ^ m * Δ =
        ∑ i ∈ Finset.range (m + 1), X ^ i * Δ * X ^ (m - i) := by
      rw [Finset.sum_mul, Finset.sum_range_succ]
      congr 1
      · apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mem_range] at hi
        have hexp : m - 1 - i + 1 = m - i := by omega
        rw [mul_assoc, mul_assoc, ← pow_succ, hexp, ← mul_assoc]
      · simp
    calc (X + c • Δ) ^ (m + 1)
        = (X + c • Δ) ^ m * (X + c • Δ) := pow_succ _ m
      _ = (X ^ m + c • (∑ i ∈ Finset.range m, X ^ i * Δ * X ^ (m - 1 - i)) + c ^ 2 • R) *
            (X + c • Δ) := by rw [hR]
      _ = X ^ (m + 1) + c • ((∑ i ∈ Finset.range m, X ^ i * Δ * X ^ (m - 1 - i)) * X + X ^ m * Δ) +
            c ^ 2 • (R * (X + c • Δ) + (∑ i ∈ Finset.range m, X ^ i * Δ * X ^ (m - 1 - i)) * Δ) := by
          rw [pow_succ X m]
          simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
          module
      _ = X ^ (m + 1) + c • (∑ i ∈ Finset.range (m + 1), X ^ i * Δ * X ^ (m + 1 - 1 - i)) +
            c ^ 2 • (R * (X + c • Δ) + (∑ i ∈ Finset.range m, X ^ i * Δ * X ^ (m - 1 - i)) * Δ) := by
          rw [hsum]
          rfl

private lemma V_lift (A A' B B' : ℤ) (p k : ℕ) (hk : 1 ≤ k)
    (hA : Int.ModEq ((p : ℤ) ^ k) A' A) (hB : Int.ModEq ((p : ℤ) ^ k) B' B) :
    Int.ModEq ((p : ℤ) ^ (k + 1)) (V A' B' p) (V A B p) := by
  rcases Int.modEq_iff_dvd.mp hA.symm with ⟨u, hu⟩
  rcases Int.modEq_iff_dvd.mp hB.symm with ⟨v, hv⟩
  have hA' : A' = A + (p : ℤ) ^ k * u := by linarith
  have hB' : B' = B + (p : ℤ) ^ k * v := by linarith
  let Δ : Matrix (Fin 2) (Fin 2) ℤ := !![u, -v; 0, 0]
  have hM : M A' B' = M A B + ((p : ℤ) ^ k) • Δ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M, Δ, hA', hB']; ring
  rcases mat_pow_expand (M A B) Δ ((p : ℤ) ^ k) p with ⟨R, hR⟩
  have htr : (∑ i ∈ Finset.range p, M A B ^ i * Δ * M A B ^ (p - 1 - i)).trace =
      (p : ℤ) * (Δ * M A B ^ (p - 1)).trace := by
    rw [Matrix.trace_sum]
    have hconst : ∀ i ∈ Finset.range p,
        (M A B ^ i * Δ * M A B ^ (p - 1 - i)).trace = (Δ * M A B ^ (p - 1)).trace := by
      intro i hi
      rw [Finset.mem_range] at hi
      have hexp : p - 1 - i + i = p - 1 := by omega
      rw [mul_assoc, Matrix.trace_mul_comm, mul_assoc, ← pow_add, hexp, Matrix.trace_mul_comm]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [V_eq_trace A' B' p, V_eq_trace A B p, hM, hR]
  simp only [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
  rw [htr, Int.modEq_iff_dvd]
  have hdvd1 : (p : ℤ) ^ (k + 1) ∣ (p : ℤ) ^ k * ((p : ℤ) * (Δ * M A B ^ (p - 1)).trace) := by
    refine ⟨(Δ * M A B ^ (p - 1)).trace, ?_⟩
    rw [pow_succ]
    ring
  have hdvd2 : (p : ℤ) ^ (k + 1) ∣ ((p : ℤ) ^ k) ^ 2 * R.trace := by
    have hle : k + 1 ≤ 2 * k := by omega
    have hp2 : (p : ℤ) ^ (k + 1) ∣ (p : ℤ) ^ (2 * k) := pow_dvd_pow (p : ℤ) hle
    rw [← pow_mul, mul_comm k 2]
    exact dvd_mul_of_dvd_left hp2 R.trace
  have hsub : (M A B ^ p).trace - ((M A B ^ p).trace +
      (p : ℤ) ^ k * ((p : ℤ) * (Δ * M A B ^ (p - 1)).trace) + ((p : ℤ) ^ k) ^ 2 * R.trace) =
      -((p : ℤ) ^ k * ((p : ℤ) * (Δ * M A B ^ (p - 1)).trace) + ((p : ℤ) ^ k) ^ 2 * R.trace) := by ring
  rw [hsub]
  exact dvd_neg.mpr (dvd_add hdvd1 hdvd2)

private lemma pow_mod_pow (Q : ℤ) (p k n : ℕ) (hp : p.Prime) (hk : 1 ≤ k) (hn : 0 < n) :
    Int.ModEq ((p : ℤ) ^ k) (Q ^ (p ^ k * n)) (Q ^ (p ^ (k - 1) * n)) := by
  have hk_cast : ((p : ℤ) ^ k) = ((p ^ k : ℕ) : ℤ) := by norm_cast
  rw [hk_cast, ← ZMod.intCast_eq_intCast_iff]
  by_cases hd : (p : ℤ) ∣ Q
  · have hk_le : k ≤ p ^ (k - 1) * n := by
      have h2 : k ≤ 2 ^ (k - 1) := by
        rcases k with _ | k
        · omega
        · exact Nat.lt_pow_self (by decide : 1 < 2)
      have hp2 : 2 ^ (k - 1) ≤ p ^ (k - 1) := Nat.pow_le_pow_left hp.two_le (k - 1)
      calc k ≤ 2 ^ (k - 1) := h2
        _ ≤ p ^ (k - 1) := hp2
        _ ≤ p ^ (k - 1) * n := Nat.le_mul_of_pos_right _ hn
    have hk_le2 : k ≤ p ^ k * n := by
      calc k ≤ p ^ (k - 1) * n := hk_le
        _ ≤ p ^ k * n := Nat.mul_le_mul_right n (Nat.pow_le_pow_right hp.pos (Nat.sub_le k 1))
    have hd1 : ((p : ℤ) ^ k) ∣ Q ^ (p ^ k * n) :=
      dvd_trans (pow_dvd_pow (p : ℤ) hk_le2) (pow_dvd_pow_of_dvd hd _)
    have hd2 : ((p : ℤ) ^ k) ∣ Q ^ (p ^ (k - 1) * n) :=
      dvd_trans (pow_dvd_pow (p : ℤ) hk_le) (pow_dvd_pow_of_dvd hd _)
    have hz1 : ((Q ^ (p ^ k * n) : ℤ) : ZMod (p ^ k)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by exact_mod_cast hd1)
    have hz2 : ((Q ^ (p ^ (k - 1) * n) : ℤ) : ZMod (p ^ k)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by exact_mod_cast hd2)
    simp only [Int.cast_pow] at hz1 hz2 ⊢
    rw [hz1, hz2]
  · have hnat_ndvd : ¬ p ∣ Q.natAbs := fun h => hd (Int.natCast_dvd.mpr h)
    have hcop_nat : Q.natAbs.Coprime (p ^ k) :=
      (hp.coprime_iff_not_dvd.mpr hnat_ndvd).symm.pow_right k
    have hcop : IsCoprime Q ((p : ℤ) ^ k) := Int.isCoprime_iff_nat_coprime.mpr hcop_nat
    rcases hcop with ⟨u, v, huv⟩
    have hmul1 : (Q : ZMod (p ^ k)) * (u : ZMod (p ^ k)) = 1 := by
      have h := congr_arg (Int.castRingHom (ZMod (p ^ k))) huv
      have hpz : (Int.castRingHom (ZMod (p ^ k))) ((p : ℤ) ^ k) = 0 := by
        rw [map_pow, map_natCast, ← Nat.cast_pow, ZMod.natCast_self]
      simp only [map_add, map_mul, map_one, hpz, mul_zero, add_zero] at h
      change (u : ZMod (p ^ k)) * (Q : ZMod (p ^ k)) = 1 at h
      linear_combination h
    have hunit : IsUnit (Q : ZMod (p ^ k)) := isUnit_iff_exists_inv.mpr ⟨(u : ZMod (p ^ k)), hmul1⟩
    rcases hunit with ⟨uQ, huQ⟩
    have htot : (Q : ZMod (p ^ k)) ^ (p ^ k).totient = 1 := by
      rw [← huQ, ← Units.val_pow_eq_pow_val, ZMod.pow_totient, Units.val_one]
    have htot_eq : (p ^ k).totient = p ^ (k - 1) * (p - 1) := Nat.totient_prime_pow hp hk
    have hsplit : p ^ k * n = p ^ (k - 1) * n + (p ^ k).totient * n := by
      rw [htot_eq]
      have hk1 : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
      calc p ^ k * n = p ^ ((k - 1) + 1) * n := by rw [← hk1]
        _ = (p ^ (k - 1) * p) * n := by rw [pow_succ]
        _ = (p ^ (k - 1) * (1 + (p - 1))) * n := by
            have := hp.one_lt
            congr 2; omega
        _ = p ^ (k - 1) * n + (p ^ (k - 1) * (p - 1)) * n := by ring
    simp only [Int.cast_pow]
    rw [hsplit, pow_add]
    nth_rw 2 [pow_mul]
    rw [htot, one_pow, mul_one]

theorem OMA.solution : type_of% @OMA.S_arxiv_2512_03468.main := by
  intro P Q p k n hp hn
  induction k with
  | zero =>
    simp only [zero_add, pow_one, pow_zero, one_mul]
    rw [mul_comm p n, V_mul P Q n p]
    exact V_prime_mod (V P Q n) (Q ^ n) p hp
  | succ k ih =>
    have h1 : p ^ (k + 1 + 1) * n = (p ^ (k + 1) * n) * p := by rw [pow_succ]; ring
    have h2 : p ^ (k + 1) * n = (p ^ k * n) * p := by rw [pow_succ]; ring
    conv_lhs => rw [h1, V_mul]
    conv_rhs => rw [h2, V_mul]
    have hQ : Int.ModEq ((p : ℤ) ^ (k + 1)) (Q ^ (p ^ (k + 1) * n)) (Q ^ (p ^ k * n)) :=
      pow_mod_pow Q p (k + 1) n hp (by omega) hn
    exact V_lift (V P Q (p ^ k * n)) (V P Q (p ^ (k + 1) * n)) (Q ^ (p ^ k * n))
      (Q ^ (p ^ (k + 1) * n)) p (k + 1) (by omega) ih hQ
