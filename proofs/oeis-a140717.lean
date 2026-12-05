import OMAStatements.S_oeis_a140717

/-!
# Proof of OEIS A140717

Proves Mikhail Kurkov's triangular update identities for `peakStatistic` (A140717, `r = 1`) and
`area` (A227543, `r = 2`), as well as the antidiagonal identity matching the continued fraction
`A227309`.
-/

namespace A140717Proof

open OMA.S_oeis_a140717

private abbrev PQ := Polynomial ℚ
private abbrev PS := PowerSeries PQ

private noncomputable def scalePS (a : PQ) : PS →+* PS where
  toFun f := PowerSeries.mk fun n => a ^ n * PowerSeries.coeff n f
  map_one' := by
    refine PowerSeries.ext fun n => ?_
    cases n <;> simp
  map_mul' f g := by
    refine PowerSeries.ext fun n => ?_
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_mul]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y => PowerSeries.coeff x f * PowerSeries.coeff y g)]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y => a ^ x * PowerSeries.coeff x f * (a ^ y * PowerSeries.coeff y g))]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    have hpow : a ^ n = a ^ k * a ^ (n - k) := by
      rw [← pow_add, show k + (n - k) = n by omega]
    rw [hpow]
    ring
  map_zero' := by
    refine PowerSeries.ext fun n => ?_
    simp
  map_add' f g := by
    refine PowerSeries.ext fun n => ?_
    simp [mul_add]

@[simp]
private lemma coeff_scalePS (a : PQ) (f : PS) (n : ℕ) :
    PowerSeries.coeff n (scalePS a f) = a ^ n * PowerSeries.coeff n f := by
  simp [scalePS]

@[simp]
private lemma scalePS_C (a c : PQ) : scalePS a (PowerSeries.C c) = PowerSeries.C c := by
  refine PowerSeries.ext fun n => ?_
  cases n <;> simp

@[simp]
private lemma scalePS_X (a : PQ) :
    scalePS a (PowerSeries.X : PS) = PowerSeries.C a * PowerSeries.X := by
  refine PowerSeries.ext fun n => ?_
  rcases n with _ | _ | n <;> simp [PowerSeries.coeff_X]

private lemma invOfUnit_one_mul {R : Type*} [CommRing R] {f : PowerSeries R}
    (hf : PowerSeries.constantCoeff f = 1) :
    PowerSeries.invOfUnit f 1 * f = 1 :=
  PowerSeries.invOfUnit_mul f 1 (by simp [hf])

private lemma mul_invOfUnit_one {R : Type*} [CommRing R] {f : PowerSeries R}
    (hf : PowerSeries.constantCoeff f = 1) :
    f * PowerSeries.invOfUnit f 1 = 1 :=
  PowerSeries.mul_invOfUnit f 1 (by simp [hf])

private lemma eq_of_cf_aux {R : Type*} [CommRing R] {A A' U U' : PowerSeries R}
    (hU : (1 - PowerSeries.X * A) * U = 1)
    (hU' : (1 - PowerSeries.X * A') * U' = 1)
    {n : ℕ} (hA : ∀ k < n, PowerSeries.coeff k A = PowerSeries.coeff k A') :
    PowerSeries.coeff n U = PowerSeries.coeff n U' := by
  have hrec : ∀ (B V : PowerSeries R) (m : ℕ), (1 - PowerSeries.X * B) * V = 1 →
      PowerSeries.coeff m V = if m = 0 then 1 else
        ∑ k ∈ Finset.range m, PowerSeries.coeff k B * PowerSeries.coeff (m - 1 - k) V := by
    intro B V m hV
    have hm := congrArg (PowerSeries.coeff m) hV
    rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_one] at hm
    cases m with
    | zero =>
      rw [if_pos rfl, PowerSeries.coeff_zero_X_mul, sub_zero] at hm
      rw [if_pos rfl, hm]
    | succ m =>
      rw [if_neg (Nat.succ_ne_zero m), PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun x y => PowerSeries.coeff x B * PowerSeries.coeff y V)] at hm
      have hm' := sub_eq_zero.mp hm
      rw [if_neg (Nat.succ_ne_zero m), hm']
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Nat.add_sub_cancel]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [hrec A U n hU, hrec A' U' n hU']
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      rw [hA k hk, ih (m - k) (by omega) (fun j hj => hA j (by omega))]

/-! ### Part 1: Master series `E r s` and identities (E1), (E2) -/

private noncomputable def E_coeff (r s : ℕ) : ℕ → PQ
  | 0 => 1
  | 1 => 1 + Polynomial.X ^ s
  | n + 2 => (1 + Polynomial.X ^ s) * E_coeff r s (n + 1) +
      Polynomial.X ^ (r + s) * (Finset.range (n + 1)).attach.sum fun k =>
        have _hk : k.1 < n + 2 := Nat.lt_trans (Finset.mem_range.mp k.2) (by omega)
        E_coeff r s k.1 * (Polynomial.X ^ (r * (n - k.1)) * E_coeff r s (n - k.1))
termination_by n => n

private lemma E_coeff_zero (r s : ℕ) : E_coeff r s 0 = 1 := by
  rw [E_coeff]

private lemma E_coeff_one (r s : ℕ) : E_coeff r s 1 = 1 + Polynomial.X ^ s := by
  rw [E_coeff]

private lemma E_coeff_succ_succ (r s n : ℕ) :
    E_coeff r s (n + 2) = (1 + Polynomial.X ^ s) * E_coeff r s (n + 1) +
      Polynomial.X ^ (r + s) * ∑ k ∈ Finset.range (n + 1),
        E_coeff r s k * (Polynomial.X ^ (r * (n - k)) * E_coeff r s (n - k)) := by
  rw [E_coeff]
  congr 2
  exact Finset.sum_attach (Finset.range (n + 1)) fun k =>
    E_coeff r s k * (Polynomial.X ^ (r * (n - k)) * E_coeff r s (n - k))

private noncomputable def E (r s : ℕ) : PS := PowerSeries.mk (E_coeff r s)

@[simp]
private lemma coeff_zero_E (r s : ℕ) : PowerSeries.coeff 0 (E r s) = 1 := by
  simp [E, E_coeff_zero]

@[simp]
private lemma constantCoeff_E (r s : ℕ) : PowerSeries.constantCoeff (E r s) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact coeff_zero_E r s

private lemma E_spec (r s : ℕ) :
    (1 - PowerSeries.C (1 + Polynomial.X ^ s) * PowerSeries.X) * E r s =
      1 + PowerSeries.C (Polynomial.X ^ (r + s)) * PowerSeries.X ^ 2 *
        E r s * scalePS (Polynomial.X ^ r) (E r s) := by
  refine PowerSeries.ext fun m => ?_
  rcases m with _ | _ | n
  · rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul,
      mul_zero, sub_zero, map_add, PowerSeries.coeff_one, if_pos rfl, mul_assoc, mul_assoc,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
      if_neg (by decide : ¬ (2 ≤ 0)), mul_zero, add_zero]
    simp [E, E_coeff_zero]
  · rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      map_add, PowerSeries.coeff_one, if_neg (by omega), zero_add, mul_assoc, mul_assoc,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
      if_neg (by decide : ¬ (2 ≤ 1)), mul_zero, add_zero]
    simp only [E, PowerSeries.coeff_mk, E_coeff_zero, E_coeff_one, mul_one]
    ring
  · have hmul : PowerSeries.coeff n (E r s * scalePS (Polynomial.X ^ r) (E r s)) =
        ∑ k ∈ Finset.range (n + 1),
          E_coeff r s k * (Polynomial.X ^ (r * (n - k)) * E_coeff r s (n - k)) := by
      rw [PowerSeries.coeff_mul]
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun x y => PowerSeries.coeff x (E r s) * PowerSeries.coeff y (scalePS (Polynomial.X ^ r) (E r s)))]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [E, pow_mul]
    rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul]
    rw [map_add, PowerSeries.coeff_one, if_neg (by omega), zero_add, mul_assoc,
      mul_assoc, PowerSeries.coeff_C_mul]
    have hpow : PowerSeries.coeff (n + 2)
        (PowerSeries.X ^ 2 * (E r s * scalePS (Polynomial.X ^ r) (E r s))) =
        PowerSeries.coeff n (E r s * scalePS (Polynomial.X ^ r) (E r s)) := by
      rw [PowerSeries.coeff_X_pow_mul']
      simp
    rw [hpow, hmul]
    simp only [E, PowerSeries.coeff_mk, E_coeff_succ_succ]
    ring

private lemma E_unique {r s : ℕ} {F : PS}
    (hF : (1 - PowerSeries.C (1 + Polynomial.X ^ s) * PowerSeries.X) * F =
      1 + PowerSeries.C (Polynomial.X ^ (r + s)) * PowerSeries.X ^ 2 *
        F * scalePS (Polynomial.X ^ r) F) :
    F = E r s := by
  refine PowerSeries.ext fun m => ?_
  induction m using Nat.strong_induction_on with
  | h m ih =>
    have hmF := congrArg (PowerSeries.coeff m) hF
    have hmE := congrArg (PowerSeries.coeff m) (E_spec r s)
    rcases m with _ | _ | n
    · rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_zero_X_mul, mul_zero, sub_zero, map_add, PowerSeries.coeff_one,
        if_pos rfl, mul_assoc, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
        if_neg (by decide : ¬ (2 ≤ 0)), mul_zero, add_zero] at hmF hmE
      rw [hmF, hmE]
    · rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_succ_X_mul, map_add, PowerSeries.coeff_one, if_neg (by omega),
        zero_add, mul_assoc, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
        if_neg (by decide : ¬ (2 ≤ 1)), mul_zero, add_zero] at hmF hmE
      have h0 : PowerSeries.coeff 0 F = PowerSeries.coeff 0 (E r s) := ih 0 (by omega)
      rw [← sub_add_cancel (PowerSeries.coeff 1 F) _, hmF, h0, ← hmE, sub_add_cancel]
    · rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_succ_X_mul] at hmF hmE
      rw [map_add, PowerSeries.coeff_one, if_neg (by omega), zero_add,
        mul_assoc, mul_assoc, PowerSeries.coeff_C_mul] at hmF hmE
      have hpowF : PowerSeries.coeff (n + 2)
          (PowerSeries.X ^ 2 * (F * scalePS (Polynomial.X ^ r) F)) =
          PowerSeries.coeff n (F * scalePS (Polynomial.X ^ r) F) := by
        rw [PowerSeries.coeff_X_pow_mul']
        simp
      have hpowE : PowerSeries.coeff (n + 2)
          (PowerSeries.X ^ 2 * (E r s * scalePS (Polynomial.X ^ r) (E r s))) =
          PowerSeries.coeff n (E r s * scalePS (Polynomial.X ^ r) (E r s)) := by
        rw [PowerSeries.coeff_X_pow_mul']
        simp
      rw [hpowF] at hmF
      rw [hpowE] at hmE
      have hprod : PowerSeries.coeff n (F * scalePS (Polynomial.X ^ r) F) =
          PowerSeries.coeff n (E r s * scalePS (Polynomial.X ^ r) (E r s)) := by
        rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
        rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y => PowerSeries.coeff x F * PowerSeries.coeff y (scalePS (Polynomial.X ^ r) F))]
        rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y => PowerSeries.coeff x (E r s) * PowerSeries.coeff y (scalePS (Polynomial.X ^ r) (E r s)))]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.mem_range] at hk
        simp only [coeff_scalePS]
        rw [ih k (by omega), ih (n - k) (by omega)]
      have hprev : PowerSeries.coeff (n + 1) F = PowerSeries.coeff (n + 1) (E r s) :=
        ih (n + 1) (by omega)
      rw [← sub_add_cancel (PowerSeries.coeff (n + 2) F) _, hmF, hprev, hprod, ← hmE,
        sub_add_cancel]

private lemma E_companion (r s : ℕ) :
    (1 - PowerSeries.C (Polynomial.X ^ s) * PowerSeries.X *
        (1 + PowerSeries.X * E r (s + r))) *
      (1 + PowerSeries.C (Polynomial.X ^ s) * PowerSeries.X * E r s) = 1 := by
  let W : PS := PowerSeries.X
  let q : PS := PowerSeries.C (Polynomial.X ^ s)
  let p : PS := PowerSeries.C (Polynomial.X ^ r)
  let H : PS := 1 + q * W * E r s
  let Hs : PS := scalePS (Polynomial.X ^ r) H
  have hHs : Hs = 1 + p * q * W * scalePS (Polynomial.X ^ r) (E r s) := by
    dsimp [Hs, H, q, p, W]
    rw [map_add, map_one, map_mul, map_mul, scalePS_C, scalePS_X]
    ring
  have hE1 : (1 - (1 + q) * W) * E r s =
      1 + p * q * W ^ 2 * E r s * scalePS (Polynomial.X ^ r) (E r s) := by
    have h := E_spec r s
    have h1 : PowerSeries.C (1 + Polynomial.X ^ s) = 1 + q := by rw [map_add, map_one]
    have h2 : PowerSeries.C (Polynomial.X ^ (r + s)) = p * q := by rw [pow_add, map_mul]
    rw [h1, h2] at h
    exact h
  have hKH : (1 - W * Hs - q * W) * H = 1 - W * Hs := by
    rw [hHs]
    change (1 - W * (1 + p * q * W * scalePS (Polynomial.X ^ r) (E r s)) - q * W) *
      (1 + q * W * E r s) = 1 - W * (1 + p * q * W * scalePS (Polynomial.X ^ r) (E r s))
    generalize E r s = es at hE1 ⊢
    generalize scalePS (Polynomial.X ^ r) es = esc at hE1 ⊢
    linear_combination (q * W) * hE1
  have hcHs : PowerSeries.constantCoeff (1 - W * Hs) = 1 := by
    rw [map_sub, map_one, map_mul, show PowerSeries.constantCoeff W = 0 from
      PowerSeries.constantCoeff_X, zero_mul, sub_zero]
  let K : PS := PowerSeries.invOfUnit (1 - W * Hs) 1
  have hK1 : K * (1 - W * Hs) = 1 := invOfUnit_one_mul hcHs
  have hK2 : (1 - W * Hs) * K = 1 := mul_invOfUnit_one hcHs
  have hKH' : (1 - q * W * K) * H = 1 := by
    calc (1 - q * W * K) * H
        = (1 - q * W * K) * H * ((1 - W * Hs) * K) := by rw [hK2, mul_one]
      _ = ((1 - W * Hs) * H - q * W * (K * (1 - W * Hs)) * H) * K := by ring
      _ = ((1 - W * Hs - q * W) * H) * K := by rw [hK1]; ring
      _ = (1 - W * Hs) * K := by rw [hKH]
      _ = 1 := hK2
  have hcK : PowerSeries.constantCoeff K = 1 := by
    have h := congrArg PowerSeries.constantCoeff hK1
    rwa [map_mul, map_one, hcHs, mul_one] at h
  let D' : PS := PowerSeries.mk fun n => PowerSeries.coeff (n + 1) K
  have hKD' : K = 1 + W * D' := by
    have hsub := PowerSeries.sub_const_eq_X_mul_shift K
    rw [hcK, map_one] at hsub
    exact sub_eq_iff_eq_add'.mp hsub
  have hD'eq : D' = Hs * K := by
    apply PowerSeries.X_mul_cancel
    change W * D' = W * (Hs * K)
    calc W * D' = K - 1 := by rw [hKD']; ring
      _ = K - (1 - W * Hs) * K := by rw [hK2]
      _ = W * (Hs * K) := by ring
  have hsc : (1 - p * q * W * scalePS (Polynomial.X ^ r) K) * Hs = 1 := by
    have h := congrArg (scalePS (Polynomial.X ^ r)) hKH'
    dsimp only [Hs, W, p, q] at h ⊢
    simp only [map_sub, map_one, map_mul, scalePS_C, scalePS_X] at h
    generalize scalePS (Polynomial.X ^ r) H = hs at h ⊢
    generalize scalePS (Polynomial.X ^ r) K = ks at h ⊢
    linear_combination h
  have hD'1 : (1 - p * q * W * scalePS (Polynomial.X ^ r) K) * D' = 1 + W * D' := by
    calc (1 - p * q * W * scalePS (Polynomial.X ^ r) K) * D'
        = ((1 - p * q * W * scalePS (Polynomial.X ^ r) K) * Hs) * K := by rw [hD'eq]; ring
      _ = K := by rw [hsc, one_mul]
      _ = 1 + W * D' := hKD'
  have hscK : scalePS (Polynomial.X ^ r) K = 1 + p * W * scalePS (Polynomial.X ^ r) D' := by
    rw [hKD', map_add, map_one, map_mul, scalePS_X]
  have hD'E : D' = E r (s + r) := by
    apply E_unique
    have hpq : PowerSeries.C (Polynomial.X ^ (r + (s + r))) = p * p * q := by
      dsimp [p, q]
      rw [← map_mul, ← map_mul, ← pow_add, ← pow_add, show r + r + s = r + (s + r) by omega]
    have h1pq : PowerSeries.C (1 + Polynomial.X ^ (s + r)) = 1 + p * q := by
      dsimp [p, q]
      rw [map_add, map_one, ← map_mul, ← pow_add, add_comm r s]
    rw [hpq, h1pq]
    change (1 - (1 + p * q) * W) * D' =
      1 + p * p * q * W ^ 2 * D' * scalePS (Polynomial.X ^ r) D'
    rw [hscK] at hD'1
    generalize scalePS (Polynomial.X ^ r) D' = d'sc at hD'1 ⊢
    generalize D' = d' at hD'1 ⊢
    linear_combination hD'1
  rw [← hD'E, ← hKD']
  exact hKH'

/-! ### Part 2: Kurkov's `algorithm r m` equals `E r 1` coefficients -/

private noncomputable def triA (r : ℕ) : ℕ → ℕ → PQ
  | 0, _ => 0
  | 1, _ => 1
  | i + 1, j =>
      if _h : i < j then
        triA r i j + Polynomial.X *
          (∑ k ∈ Finset.Icc i (j - 1), Polynomial.X ^ (r * (k - i)) * triA r i k)
      else 0

private noncomputable def triU (r i j : ℕ) : PQ :=
  ∑ k ∈ Finset.Icc i j, Polynomial.X ^ (r * (k - i)) * triA r i k

private lemma triU_self (r i : ℕ) : triU r i i = triA r i i := by
  simp [triU]

private lemma triU_succ (r i j : ℕ) (hij : i ≤ j) :
    triU r i (j + 1) = triU r i j + Polynomial.X ^ (r * (j + 1 - i)) * triA r i (j + 1) := by
  simp only [triU]
  rw [show Finset.Icc i (j + 1) = insert (j + 1) (Finset.Icc i j) by
    ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega]
  rw [Finset.sum_insert (by simp)]
  ring

private lemma triA_succ (r i j : ℕ) (hi : 1 ≤ i) (hij : i < j) :
    triA r (i + 1) j = triA r i j + Polynomial.X * triU r i (j - 1) := by
  rcases i with _ | i
  · omega
  · simp [triA, hij, triU]

private lemma triA_one (r j : ℕ) : triA r 1 j = 1 := by
  simp [triA]

private lemma range'_concat (s l : ℕ) :
    List.range' s (l + 1) = List.range' s l ++ [s + l] := by
  induction l generalizing s with
  | zero => simp
  | succ l ih =>
    rw [List.range'_succ, ih (s + 1), ← List.cons_append, ← List.range'_succ,
      show s + 1 + l = s + (l + 1) by omega]

private lemma pairStep_ne {r i j x : ℕ} {v : ℕ → PQ} (hxi : x ≠ i) (hxj : x ≠ j) :
    pairStep r i j v x = v x := by
  simp [pairStep, Function.update_of_ne hxi, Function.update_of_ne hxj]

private lemma pairStep_first {r i j : ℕ} {v : ℕ → PQ} (hij : i < j) :
    pairStep r i j v i = v i + Polynomial.X ^ (r * (j - i)) * v j := by
  simp [pairStep, Function.update_of_ne (by omega : i ≠ j)]

private lemma pairStep_second {r i j : ℕ} {v : ℕ → PQ} :
    pairStep r i j v j = Polynomial.X * v i + v j := by
  simp [pairStep]

private lemma inner_fold_inv (r m i : ℕ) (hi : 1 ≤ i) (_him : i < m)
    (v₀ : ℕ → PQ) (hv₀ : ∀ j, i ≤ j → j ≤ m → v₀ j = triA r i j)
    (l : ℕ) (hl : i + l ≤ m) :
    let v := (List.range' (i + 1) l).foldl (fun v j => pairStep r i j v) v₀
    v i = triU r i (i + l) ∧
      (∀ j, i + 1 ≤ j → j ≤ i + l → v j = triA r (i + 1) j) ∧
      (∀ j, i + l < j → j ≤ m → v j = triA r i j) := by
  induction l with
  | zero =>
    simp only [List.range'_zero, List.foldl_nil, add_zero, triU_self]
    refine ⟨hv₀ i (le_refl i) (by omega), fun j h1 h2 => by omega, ?_⟩
    intro j hj1 hj2
    exact hv₀ j (by omega) hj2
  | succ l ih =>
    have ih' := ih (by omega)
    rcases ih' with ⟨hvi, hvdone, hvrem⟩
    rw [range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil]
    refine ⟨?_, ?_, ?_⟩
    · rw [pairStep_first (by omega), hvi, hvrem (i + 1 + l) (by omega) (by omega),
        show i + (l + 1) = i + l + 1 by omega, triU_succ r i (i + l) (by omega),
        show i + 1 + l = i + l + 1 by omega]
    · intro j hj1 hj2
      by_cases hjeq : j = i + 1 + l
      · subst hjeq
        rw [pairStep_second, hvi, hvrem (i + 1 + l) (by omega) (by omega),
          triA_succ r i (i + 1 + l) hi (by omega), show i + 1 + l - 1 = i + l by omega]
        ring
      · rw [pairStep_ne (by omega) hjeq]
        exact hvdone j hj1 (by omega)
    · intro j hj1 hj2
      rw [pairStep_ne (by omega) (by omega)]
      exact hvrem j (by omega) hj2

private lemma outer_fold_inv (r m k : ℕ) (hk : k ≤ m - 1) :
    let s := (List.range' 1 k).foldl
      (fun (s : (ℕ → PQ) × (ℕ → PQ)) i =>
        let v := (List.range' (i + 1) (m - i)).foldl (fun v j => pairStep r i j v) s.1
        (v, Function.update s.2 (i + 1) (v (i + 1))))
      (fun _ => 1, fun _ => 1)
    (∀ j, k + 1 ≤ j → j ≤ m → s.1 j = triA r (k + 1) j) ∧
      (∀ n, 1 ≤ n → n ≤ k + 1 → s.2 n = triA r n n) := by
  induction k with
  | zero =>
    simp only [List.range'_zero, List.foldl_nil, zero_add]
    refine ⟨fun j _ _ => (triA_one r j).symm, fun n hn1 hn2 => ?_⟩
    have hn : n = 1 := by omega
    subst hn
    exact (triA_one r 1).symm
  | succ k ih =>
    have hm1 : 1 ≤ m := by omega
    have ih' := ih (by omega)
    rcases ih' with ⟨hs1, hs2⟩
    rw [range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil,
      show 1 + k = k + 1 by omega]
    have hinner := inner_fold_inv r m (k + 1) (by omega) (by omega) _ hs1 (m - (k + 1)) (by omega)
    rcases hinner with ⟨_, hvdone, _⟩
    have hadd : k + 1 + (m - (k + 1)) = m := by omega
    rw [hadd] at hvdone
    refine ⟨?_, ?_⟩
    · intro j hj1 hj2
      exact hvdone j hj1 hj2
    · intro n hn1 hn2
      dsimp only
      by_cases hne : n = k + 2
      · subst hne
        rw [show k + 1 + 1 = k + 2 by omega, Function.update_self]
        exact hvdone (k + 2) (by omega) (by omega)
      · rw [show k + 1 + 1 = k + 2 by omega, Function.update_of_ne hne]
        exact hs2 n hn1 (by omega)

private lemma algorithm_eq_triA {r m n : ℕ} (hn : 0 < n) (hnm : n ≤ m) :
    algorithm r m n = triA r n n := by
  unfold algorithm
  exact (outer_fold_inv r m (m - 1) (le_refl _)).2 n hn (by omega)

private noncomputable def C_seq (r d : ℕ) : PS :=
  PowerSeries.mk fun i => triA r (i + 1) (i + 1 + d)

@[simp]
private lemma constantCoeff_C_seq (r d : ℕ) : PowerSeries.constantCoeff (C_seq r d) = 1 := by
  simp [C_seq, triA_one]

private lemma C_seq_zero_eq (r : ℕ) :
    (1 - PowerSeries.C Polynomial.X * PowerSeries.X) * C_seq r 0 = 1 + PowerSeries.X * C_seq r 1 := by
  refine PowerSeries.ext fun i => ?_
  cases i with
  | zero =>
    simp [C_seq, sub_mul, triA_one]
  | succ i =>
    rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul, map_add, PowerSeries.coeff_one,
      if_neg (by omega), zero_add, PowerSeries.coeff_succ_X_mul]
    simp only [C_seq, PowerSeries.coeff_mk, add_zero]
    rw [triA_succ r (i + 1) (i + 2) (by omega) (by omega), show i + 2 - 1 = i + 1 by omega,
      triU_self]
    ring

private lemma C_seq_succ_eq (r d : ℕ) (hd : 1 ≤ d) :
    C_seq r d - C_seq r (d - 1) = PowerSeries.X * (C_seq r (d + 1) - C_seq r d) +
      PowerSeries.C (Polynomial.X ^ (1 + r * d)) * PowerSeries.X * C_seq r d := by
  refine PowerSeries.ext fun i => ?_
  cases i with
  | zero =>
    simp [C_seq, triA_one]
  | succ i =>
    simp only [map_sub, map_add, PowerSeries.coeff_succ_X_mul,
      mul_assoc, PowerSeries.coeff_C_mul]
    simp only [C_seq, PowerSeries.coeff_mk]
    have h1 := triA_succ r (i + 1) (i + 2 + d) (by omega) (by omega)
    have h2 := triA_succ r (i + 1) (i + 2 + (d - 1)) (by omega) (by omega)
    rw [show i + 2 + d - 1 = i + 1 + d by omega] at h1
    rw [show i + 2 + (d - 1) - 1 = i + d by omega, show i + 2 + (d - 1) = i + 1 + d by omega] at h2
    have hu := triU_succ r (i + 1) (i + d) (by omega)
    rw [show i + d + 1 - (i + 1) = d by omega, show i + d + 1 = i + 1 + d by omega] at hu
    rw [show i + 1 + 1 + d = i + 2 + d by omega,
      show i + 1 + 1 + (d - 1) = i + 1 + d by omega,
      show i + 1 + (d + 1) = i + 2 + d by omega]
    rw [h1, h2, hu, pow_add, pow_one]
    ring

private noncomputable def R_seq (r d : ℕ) : PS :=
  C_seq r (d + 1) * PowerSeries.invOfUnit (C_seq r d) 1

@[simp]
private lemma constantCoeff_R_seq (r d : ℕ) : PowerSeries.constantCoeff (R_seq r d) = 1 := by
  simp [R_seq]

private lemma R_seq_cf_zero (r : ℕ) :
    (1 - PowerSeries.X * (PowerSeries.C Polynomial.X + R_seq r 0)) * C_seq r 0 = 1 := by
  have h := C_seq_zero_eq r
  have hinv := invOfUnit_one_mul (constantCoeff_C_seq r 0)
  calc (1 - PowerSeries.X * (PowerSeries.C Polynomial.X + R_seq r 0)) * C_seq r 0
      = (1 - PowerSeries.C Polynomial.X * PowerSeries.X) * C_seq r 0 -
          PowerSeries.X * C_seq r 1 * (PowerSeries.invOfUnit (C_seq r 0) 1 * C_seq r 0) := by
        dsimp [R_seq]; ring
    _ = 1 + PowerSeries.X * C_seq r 1 - PowerSeries.X * C_seq r 1 * 1 := by rw [h, hinv]
    _ = 1 := by ring

private lemma R_seq_cf_succ (r d : ℕ) (hd : 1 ≤ d) :
    (1 - PowerSeries.X * (-1 + PowerSeries.C (Polynomial.X ^ (1 + r * d)) + R_seq r d)) *
      R_seq r (d - 1) = 1 := by
  have h := C_seq_succ_eq r d hd
  have hinvd := invOfUnit_one_mul (constantCoeff_C_seq r d)
  have hinvdm := invOfUnit_one_mul (constantCoeff_C_seq r (d - 1))
  have hdm : d - 1 + 1 = d := by omega
  have hmul : (1 + PowerSeries.X - PowerSeries.C (Polynomial.X ^ (1 + r * d)) * PowerSeries.X) *
      C_seq r d - PowerSeries.X * C_seq r (d + 1) = C_seq r (d - 1) := by
    linear_combination h
  calc (1 - PowerSeries.X * (-1 + PowerSeries.C (Polynomial.X ^ (1 + r * d)) + R_seq r d)) *
        R_seq r (d - 1)
      = ((1 + PowerSeries.X - PowerSeries.C (Polynomial.X ^ (1 + r * d)) * PowerSeries.X) *
          C_seq r d - PowerSeries.X * C_seq r (d + 1) *
          (PowerSeries.invOfUnit (C_seq r d) 1 * C_seq r d)) *
          PowerSeries.invOfUnit (C_seq r (d - 1)) 1 := by
        dsimp [R_seq]; rw [hdm]; ring
    _ = C_seq r (d - 1) * PowerSeries.invOfUnit (C_seq r (d - 1)) 1 := by
        rw [hinvd, mul_one, hmul]
    _ = 1 := by rw [mul_comm, hinvdm]

private noncomputable def R'_seq (r d : ℕ) : PS :=
  1 + PowerSeries.C (Polynomial.X ^ (1 + r * (d + 1))) * PowerSeries.X *
    scalePS (Polynomial.X ^ r) (E r (1 + r * d))

private lemma R'_seq_cf_zero (r : ℕ) :
    (1 - PowerSeries.X * (PowerSeries.C Polynomial.X + R'_seq r 0)) * E r 1 = 1 := by
  have h := E_spec r 1
  dsimp [R'_seq]
  have hpow1 : PowerSeries.C (1 + (Polynomial.X : PQ) ^ 1) = 1 + PowerSeries.C Polynomial.X := by
    simp
  have hpow2 : PowerSeries.C ((Polynomial.X : PQ) ^ (r + 1)) =
      PowerSeries.C (Polynomial.X ^ (1 + r * 1)) := by
    rw [mul_one, add_comm]
  rw [hpow1] at h
  rw [hpow2] at h
  generalize E r 1 = e1 at h ⊢
  generalize scalePS (Polynomial.X ^ r) e1 = e1s at h ⊢
  linear_combination h

private lemma R'_seq_cf_succ (r d : ℕ) (hd : 1 ≤ d) :
    (1 - PowerSeries.X * (-1 + PowerSeries.C (Polynomial.X ^ (1 + r * d)) + R'_seq r d)) *
      R'_seq r (d - 1) = 1 := by
  have hc := congrArg (scalePS (Polynomial.X ^ r)) (E_companion r (1 + r * (d - 1)))
  simp only [map_mul, map_sub, map_add, map_one, scalePS_C, scalePS_X] at hc
  have h1 : 1 + r * (d - 1) + r = 1 + r * d := by
    have : r * (d - 1) + r = r * d := by
      cases d with
      | zero => omega
      | succ d' => simp [mul_add]
    omega
  have h2 : 1 + r * (d - 1 + 1) = 1 + r * d := by rw [Nat.sub_add_cancel hd]
  have h3 : (PowerSeries.C (Polynomial.X ^ (1 + r * (d - 1))) : PS) *
      (PowerSeries.C (Polynomial.X ^ r) * PowerSeries.X) =
      PowerSeries.C (Polynomial.X ^ (1 + r * d)) * PowerSeries.X := by
    rw [← mul_assoc, ← map_mul, ← pow_add, h1]
  have h4 : PowerSeries.C (Polynomial.X ^ (1 + r * d)) * PowerSeries.X *
      (1 + PowerSeries.C (Polynomial.X ^ r) * PowerSeries.X *
        scalePS (Polynomial.X ^ r) (E r (1 + r * d))) =
      PowerSeries.X * (-1 + PowerSeries.C (Polynomial.X ^ (1 + r * d)) + R'_seq r d) := by
    dsimp [R'_seq]
    have hpow : (Polynomial.X : PQ) ^ (1 + r * d) * Polynomial.X ^ r =
        Polynomial.X ^ (1 + r * (d + 1)) := by
      rw [← pow_add, show 1 + r * d + r = 1 + r * (d + 1) by ring]
    calc PowerSeries.C (Polynomial.X ^ (1 + r * d)) * PowerSeries.X *
          (1 + PowerSeries.C (Polynomial.X ^ r) * PowerSeries.X *
            scalePS (Polynomial.X ^ r) (E r (1 + r * d)))
        = PowerSeries.C (Polynomial.X ^ (1 + r * d)) * PowerSeries.X +
            (PowerSeries.C (Polynomial.X ^ (1 + r * d)) * PowerSeries.C (Polynomial.X ^ r)) *
              PowerSeries.X ^ 2 * scalePS (Polynomial.X ^ r) (E r (1 + r * d)) := by ring
      _ = PowerSeries.C (Polynomial.X ^ (1 + r * d)) * PowerSeries.X +
            PowerSeries.C (Polynomial.X ^ (1 + r * (d + 1))) *
              PowerSeries.X ^ 2 * scalePS (Polynomial.X ^ r) (E r (1 + r * d)) := by
          rw [← map_mul, hpow]
      _ = PowerSeries.X * (-1 + PowerSeries.C (Polynomial.X ^ (1 + r * d)) +
            (1 + PowerSeries.C (Polynomial.X ^ (1 + r * (d + 1))) * PowerSeries.X *
              scalePS (Polynomial.X ^ r) (E r (1 + r * d)))) := by ring
  dsimp [R'_seq]
  rw [h2]
  rw [h1, h3] at hc
  rw [h4] at hc
  exact hc

private lemma C_seq_zero_eq_E (r : ℕ) : C_seq r 0 = E r 1 := by
  have hR : ∀ n d : ℕ, PowerSeries.coeff n (R_seq r d) = PowerSeries.coeff n (R'_seq r d) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro d
      refine eq_of_cf_aux (R_seq_cf_succ r (d + 1) (by omega))
        (R'_seq_cf_succ r (d + 1) (by omega)) fun k hk => ?_
      simp only [map_add, ih k hk]
  refine PowerSeries.ext fun n => ?_
  refine eq_of_cf_aux (R_seq_cf_zero r) (R'_seq_cf_zero r) fun k _ => ?_
  simp only [map_add, hR k 0]

/-! ### Part 3: Dyck paths for `area` and `peakStatistic` -/

private lemma height_append_left {u v : List Bool} {i : ℕ} (hi : i ≤ u.length) :
    height (u ++ v) i = height u i := by
  simp [height, List.take_append_of_le_length hi]

private lemma height_append_right (u v : List Bool) (j : ℕ) :
    height (u ++ v) (u.length + j) = height u u.length + height v j := by
  have htake : (u ++ v).take (u.length + j) = u ++ v.take j := by
    induction u with
    | nil => simp
    | cons b u ih => simp [Nat.succ_add, ih]
  simp only [height, htake, List.take_length, List.map_append, List.sum_append]

private lemma height_cons_succ (b : Bool) (u : List Bool) (i : ℕ) :
    height (b :: u) (i + 1) = (if b then (1 : ℤ) else -1) + height u i := by
  simp [height]

private lemma height_succ_le (w : List Bool) (i : ℕ) (hi : i < w.length) :
    height w (i + 1) = height w i + (if w[i] then (1 : ℤ) else -1) := by
  simp only [height, List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some,
    List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil,
    add_zero]

private lemma height_ge_length (w : List Bool) {i : ℕ} (hi : w.length ≤ i) :
    height w i = height w w.length := by
  simp [height, List.take_of_length_le hi]

private lemma height_parity (w : List Bool) (i : ℕ) (hi : i ≤ w.length) :
    (height w i + (i : ℤ)) % 2 = 0 := by
  induction i with
  | zero => simp [height]
  | succ i ih =>
    rw [height_succ_le w i (by omega)]
    have hih := ih (by omega)
    cases w[i] <;> omega

private lemma even_length_of_isDyck {w : List Bool} (hw : isDyck w) :
    ∃ k : ℕ, w.length = 2 * k := by
  have hp := height_parity w w.length (le_refl _)
  rw [hw.1, zero_add] at hp
  exact ⟨w.length / 2, by omega⟩

private lemma count_true_of_height_zero {w : List Bool} {k : ℕ} (hl : w.length = 2 * k)
    (hh : height w w.length = 0) : w.count true = k := by
  have hsum : ∀ u : List Bool, height u u.length = (u.count true : ℤ) - (u.count false : ℤ) := by
    intro u
    induction u with
    | nil => simp [height]
    | cons b u ih =>
      simp only [List.length_cons] at ih ⊢
      rw [height_cons_succ, ih]
      cases b <;> simp <;> omega
  have htot : ∀ u : List Bool, u.count true + u.count false = u.length := by
    intro u
    induction u with
    | nil => simp
    | cons b u ih => cases b <;> simp <;> omega
  have h1 := hsum w
  have h2 := htot w
  rw [hh] at h1
  omega

private lemma isDyck_nil : isDyck [] := by
  simp [isDyck, height]

private lemma isDyck_wrap_append {A B : List Bool} (hA : isDyck A) (hB : isDyck B) :
    isDyck (true :: A ++ false :: B) := by
  constructor
  · rw [show (true :: A ++ false :: B).length = 1 + A.length + 1 + B.length by simp; omega]
    rw [show 1 + A.length + 1 + B.length = (true :: A).length + (false :: B).length by simp; omega]
    rw [height_append_right (true :: A) (false :: B) (false :: B).length]
    rw [show (true :: A).length = A.length + 1 by simp, height_cons_succ, hA.1,
      show (false :: B).length = B.length + 1 by simp, height_cons_succ, hB.1]
    norm_num
  · intro i
    rcases i with _ | i
    · simp [height]
    · by_cases hi : i ≤ A.length
      · rw [show true :: A ++ false :: B = (true :: A) ++ (false :: B) by rfl]
        rw [height_append_left (by simp; omega), height_cons_succ]
        simp only [↓reduceIte]
        have := hA.2 i
        omega
      · have hj : ∃ j, i = A.length + 1 + j := ⟨i - (A.length + 1), by omega⟩
        rcases hj with ⟨j, rfl⟩
        rw [show true :: A ++ false :: B = (true :: A) ++ (false :: B) by rfl]
        rw [show A.length + 1 + j + 1 = (true :: A).length + (j + 1) by simp; omega]
        rw [height_append_right (true :: A) (false :: B) (j + 1)]
        rw [show (true :: A).length = A.length + 1 by simp, height_cons_succ, hA.1,
          height_cons_succ]
        simp only [↓reduceIte, Bool.false_eq_true]
        have := hB.2 j
        omega

private lemma exists_first_return {w : List Bool} (hw : isDyck w) (hlen : 0 < w.length) :
    ∃ A B : List Bool, w = true :: A ++ false :: B ∧ isDyck A ∧ isDyck B := by
  rcases w with _ | ⟨b, rest⟩
  · simp at hlen
  have hb : b = true := by
    have h1 := hw.2 1
    rw [height_cons_succ] at h1
    cases b <;> simp_all [height]
  subst hb
  set w := true :: rest
  set S : Finset ℕ := (Finset.Icc 1 w.length).filter (fun i => height w i = 0)
  have hmem : w.length ∈ S := by
    simp [S, hw.1, show 1 ≤ w.length by simp [w]]
  have hS : S.Nonempty := ⟨w.length, hmem⟩
  set m := S.min' hS
  have hm_mem : m ∈ S := Finset.min'_mem S hS
  simp only [S, Finset.mem_filter, Finset.mem_Icc] at hm_mem
  have hm1 : 1 ≤ m := hm_mem.1.1
  have hmlen : m ≤ w.length := hm_mem.1.2
  have hm0 : height w m = 0 := hm_mem.2
  have hpos : ∀ i, 1 ≤ i → i < m → 0 < height w i := by
    intro i hi1 him
    have hi_nmem : i ∉ S := fun h => (Finset.min'_le S i h).not_gt him
    simp only [S, Finset.mem_filter, Finset.mem_Icc, not_and] at hi_nmem
    have hge := hw.2 i
    have hne : height w i ≠ 0 := hi_nmem ⟨hi1, by omega⟩
    omega
  have hm2 : 2 ≤ m := by
    by_contra hm_lt
    have hm_eq : m = 1 := by omega
    rw [hm_eq] at hm0
    simp [w, height] at hm0
  have hwm_false : w[m - 1] = false := by
    have hprev := hpos (m - 1) (by omega) (by omega)
    have hstep := height_succ_le w (m - 1) (by omega)
    rw [show m - 1 + 1 = m by omega, hm0] at hstep
    rcases hget : w[m - 1] with _ | _
    · rfl
    · rw [hget] at hstep
      simp only [↓reduceIte] at hstep
      omega
  set A := rest.take (m - 2)
  set B := w.drop m
  have hAlen : A.length = m - 2 := by
    simp [A, w] at *
    omega
  have hwsplit : w = true :: A ++ false :: B := by
    have hrest : rest = A ++ [w[m - 1]] ++ B := by
      have h1 : rest = A ++ rest.drop (m - 2) := (List.take_append_drop _ _).symm
      have hdrop2 : rest.drop (m - 2) = w[m - 1] :: B := by
        have hdrop_eq : rest.drop (m - 2) = w.drop (m - 1) := by
          rw [show w = true :: rest from rfl, show m - 1 = (m - 2) + 1 by omega]
          rfl
        rw [hdrop_eq, List.drop_eq_getElem_cons (by omega)]
        simp [B, show m - 1 + 1 = m by omega]
      calc rest = A ++ rest.drop (m - 2) := h1
        _ = A ++ w[m - 1] :: B := by rw [hdrop2]
        _ = A ++ [w[m - 1]] ++ B := by simp
    rw [show w = true :: rest from rfl, hrest, hwm_false]
    simp
  have hpre : height (true :: A ++ [false]) (true :: A ++ [false]).length = 0 := by
    have hlen_pre : (true :: A ++ [false]).length = m := by simp [hAlen]; omega
    have hwtake : w.take m = true :: A ++ [false] := by
      rw [hwsplit, show true :: A ++ false :: B = (true :: A ++ [false]) ++ B by simp,
        ← hlen_pre, List.take_append_of_le_length (le_refl _), List.take_length]
    rw [hlen_pre, ← hm0]
    unfold height
    rw [← hwtake, List.take_take, min_self]
  refine ⟨A, B, hwsplit, ?_, ?_⟩
  · constructor
    · have h1 : height w (A.length + 1) = 1 + height A A.length := by
        rw [hwsplit, show true :: A ++ false :: B = (true :: A) ++ (false :: B) by rfl]
        rw [height_append_left (by simp), height_cons_succ]
        simp only [↓reduceIte]
      have hm_eq : A.length + 1 = m - 1 := by omega
      rw [hm_eq] at h1
      have hstep := height_succ_le w (m - 1) (by omega)
      rw [show m - 1 + 1 = m by omega, hm0, hwm_false] at hstep
      simp only [Bool.false_eq_true, ↓reduceIte] at hstep
      omega
    · intro i
      by_cases hi : i ≤ A.length
      · have h1 : height w (i + 1) = 1 + height A i := by
          rw [hwsplit, show true :: A ++ false :: B = (true :: A) ++ (false :: B) by rfl]
          rw [height_append_left (by simp; omega), height_cons_succ]
          simp only [↓reduceIte]
        have hp := hpos (i + 1) (by omega) (by omega)
        omega
      · rw [height_ge_length A (by omega)]
        have h1 : height w (A.length + 1) = 1 + height A A.length := by
          rw [hwsplit, show true :: A ++ false :: B = (true :: A) ++ (false :: B) by rfl]
          rw [height_append_left (by simp), height_cons_succ]
          simp only [↓reduceIte]
        have hm_eq : A.length + 1 = m - 1 := by omega
        rw [hm_eq] at h1
        have hp := hpos (m - 1) (by omega) (by omega)
        omega
  · constructor
    · have h1 : height w w.length = height (true :: A ++ false :: B) (m + B.length) := by
        rw [← hwsplit, show m + B.length = w.length by simp [B]; omega]
      rw [hw.1] at h1
      rw [show true :: A ++ false :: B = (true :: A ++ [false]) ++ B by simp,
        show m = (true :: A ++ [false]).length by simp [hAlen]; omega,
        height_append_right, hpre, zero_add] at h1
      exact h1.symm
    · intro j
      have h1 : height w (m + j) = height (true :: A ++ false :: B) (m + j) := by rw [hwsplit]
      rw [show true :: A ++ false :: B = (true :: A ++ [false]) ++ B by simp,
        show m = (true :: A ++ [false]).length by simp [hAlen]; omega,
        height_append_right, hpre, zero_add] at h1
      have hge := hw.2 (m + j)
      rw [show m + j = (true :: A ++ [false]).length + j by simp [hAlen]; omega, h1] at hge
      exact hge

private lemma wrap_append_inj {A₁ B₁ A₂ B₂ : List Bool}
    (hA₁ : isDyck A₁) (hA₂ : isDyck A₂)
    (heq : true :: A₁ ++ false :: B₁ = true :: A₂ ++ false :: B₂) :
    A₁ = A₂ ∧ B₁ = B₂ := by
  have hlen : A₁.length = A₂.length := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have h1 : height (true :: A₁ ++ false :: B₁) (A₁.length + 2) = 0 := by
        rw [show true :: A₁ ++ false :: B₁ = (true :: A₁ ++ [false]) ++ B₁ by simp]
        rw [show A₁.length + 2 = (true :: A₁ ++ [false]).length by simp]
        rw [height_append_left (le_refl _)]
        rw [show (true :: A₁ ++ [false]).length = (true :: A₁).length + 1 by simp]
        rw [height_succ_le _ _ (by simp), show (true :: A₁ ++ [false])[(true :: A₁).length] = false by simp]
        rw [height_append_left (le_refl _), show (true :: A₁).length = A₁.length + 1 by simp,
          height_cons_succ, hA₁.1]
        norm_num
      have h2 : height (true :: A₂ ++ false :: B₂) (A₁.length + 2) ≥ 1 := by
        rw [show true :: A₂ ++ false :: B₂ = (true :: A₂) ++ (false :: B₂) by rfl]
        rw [height_append_left (by simp; omega), height_cons_succ]
        simp only [↓reduceIte]
        have := hA₂.2 (A₁.length + 1)
        omega
      rw [heq] at h1
      omega
    · have h1 : height (true :: A₂ ++ false :: B₂) (A₂.length + 2) = 0 := by
        rw [show true :: A₂ ++ false :: B₂ = (true :: A₂ ++ [false]) ++ B₂ by simp]
        rw [show A₂.length + 2 = (true :: A₂ ++ [false]).length by simp]
        rw [height_append_left (le_refl _)]
        rw [show (true :: A₂ ++ [false]).length = (true :: A₂).length + 1 by simp]
        rw [height_succ_le _ _ (by simp), show (true :: A₂ ++ [false])[(true :: A₂).length] = false by simp]
        rw [height_append_left (le_refl _), show (true :: A₂).length = A₂.length + 1 by simp,
          height_cons_succ, hA₂.1]
        norm_num
      have h2 : height (true :: A₁ ++ false :: B₁) (A₂.length + 2) ≥ 1 := by
        rw [show true :: A₁ ++ false :: B₁ = (true :: A₁) ++ (false :: B₁) by rfl]
        rw [height_append_left (by simp; omega), height_cons_succ]
        simp only [↓reduceIte]
        have := hA₁.2 (A₂.length + 1)
        omega
      rw [← heq] at h1
      omega
  have hcons := (List.cons.inj heq).2
  have hA := List.append_inj_left hcons hlen
  have hB' := List.append_inj_right hcons hlen
  exact ⟨hA, (List.cons.inj hB').2⟩

private lemma area_wrap_append {A B : List Bool} (hA : isDyck A) (_hB : isDyck B) :
    area (true :: A ++ false :: B) = area A + A.count true + area B := by
  set w := true :: A ++ false :: B
  have hlen : w.length = 1 + A.length + 1 + B.length := by simp [w]; omega
  unfold area
  rw [hlen]
  rw [show 1 + A.length + 1 + B.length = 1 + (A.length + (1 + B.length)) by omega,
    Finset.sum_range_add, Finset.range_one, Finset.sum_singleton]
  have h0 : (if w[0]? = some true then (height w 0).toNat else 0) = 0 := by
    simp [w, height]
  rw [h0, zero_add, Finset.sum_range_add, Finset.sum_range_add, Finset.range_one,
    Finset.sum_singleton]
  have hmid : (if w[1 + (A.length + 0)]? = some true then
      (height w (1 + (A.length + 0))).toNat else 0) = 0 := by
    have hwf : w[1 + (A.length + 0)]? = some false := by
      rw [show 1 + (A.length + 0) = (true :: A).length by simp; omega,
        show w = (true :: A) ++ (false :: B) by rfl,
        List.getElem?_append_right (le_refl _), Nat.sub_self]
      rfl
    rw [hwf]
    simp
  rw [hmid, zero_add]
  have hA_sum : (∑ x ∈ Finset.range A.length,
      if w[1 + x]? = some true then (height w (1 + x)).toNat else 0) =
      (∑ x ∈ Finset.range A.length,
        if A[x]? = some true then (height A x).toNat else 0) + A.count true := by
    have hcount : A.count true = ∑ x ∈ Finset.range A.length, if A[x]? = some true then 1 else 0 := by
      have hcnt : ∀ u : List Bool,
          u.count true = ∑ x ∈ Finset.range u.length, if u[x]? = some true then 1 else 0 := by
        intro u
        induction u with
        | nil => simp
        | cons b u ih =>
          rw [List.length_cons, Finset.sum_range_succ']
          simp only [List.getElem?_cons_zero, List.getElem?_cons_succ]
          rw [← ih]
          cases b <;> simp
      exact hcnt A
    rw [hcount, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.mem_range] at hx
    have hget : w[1 + x]? = A[x]? := by
      rw [show w = true :: (A ++ false :: B) by rfl, show 1 + x = x + 1 by omega,
        List.getElem?_cons_succ, List.getElem?_append_left hx]
    have hh : height w (1 + x) = 1 + height A x := by
      rw [show w = (true :: A) ++ (false :: B) by rfl,
        height_append_left (by simp; omega), show 1 + x = x + 1 by omega, height_cons_succ]
      simp only [↓reduceIte]
    rw [hget, hh]
    have hnn := hA.2 x
    cases hAx : A[x]? with
    | none => simp
    | some b =>
      cases b
      · simp
      · simp only [↓reduceIte]
        omega
  have hB_sum : (∑ x ∈ Finset.range B.length,
      if w[1 + (A.length + (1 + x))]? = some true then
        (height w (1 + (A.length + (1 + x)))).toNat else 0) =
      ∑ x ∈ Finset.range B.length,
        if B[x]? = some true then (height B x).toNat else 0 := by
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.mem_range] at hx
    have hget : w[1 + (A.length + (1 + x))]? = B[x]? := by
      rw [show w = (true :: A ++ [false]) ++ B by simp [w],
        show 1 + (A.length + (1 + x)) = (true :: A ++ [false]).length + x by simp; omega,
        List.getElem?_append_right (Nat.le_add_right _ _)]
      simp
    have hh : height w (1 + (A.length + (1 + x))) = height B x := by
      rw [show w = (true :: A ++ [false]) ++ B by simp [w],
        show 1 + (A.length + (1 + x)) = (true :: A ++ [false]).length + x by simp; omega,
        height_append_right]
      have hpre : height (true :: A ++ [false]) (true :: A ++ [false]).length = 0 := by
        rw [show (true :: A ++ [false]).length = (true :: A).length + 1 by simp,
          height_succ_le _ _ (by simp),
          show (true :: A ++ [false])[(true :: A).length] = false by simp,
          height_append_left (le_refl _), show (true :: A).length = A.length + 1 by simp,
          height_cons_succ, hA.1]
        norm_num
      rw [hpre, zero_add]
    rw [hget, hh]
  rw [hA_sum, hB_sum]

private def peakStat (d : ℕ) (w : List Bool) : ℕ :=
  ∑ i ∈ Finset.range w.length,
    if w[i]? = some true ∧ w[i + 1]? = some false then (height w i).toNat + d else 0

private lemma peakStat_zero_eq : peakStat 0 = peakStatistic := by
  ext w
  simp [peakStat, peakStatistic]

private lemma peakStat_wrap_append_nil (d : ℕ) (B : List Bool) :
    peakStat d (true :: false :: B) = d + peakStat d B := by
  set w := true :: false :: B
  unfold peakStat
  rw [show w.length = 2 + B.length by simp [w]; omega, Finset.sum_range_add,
    Finset.sum_range_succ, Finset.sum_range_one]
  have h0 : (if w[0]? = some true ∧ w[1]? = some false then (height w 0).toNat + d else 0) = d := by
    simp [w, height]
  have h1 : (if w[1]? = some true ∧ w[2]? = some false then (height w 1).toNat + d else 0) = 0 := by
    simp [w]
  rw [h0, h1, add_zero]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  have hget1 : w[2 + x]? = B[x]? := by simp [w, add_comm 2 x]
  have hget2 : w[2 + x + 1]? = B[x + 1]? := by simp [w, show 2 + x + 1 = x + 1 + 2 by omega]
  have hh : height w (2 + x) = height B x := by
    rw [show w = [true, false] ++ B by rfl, show 2 + x = [true, false].length + x by rfl,
      height_append_right]
    simp [height]
  rw [hget1, hget2, hh]

private lemma isDyck_head_true {A : List Bool} (hA : isDyck A) (hpos : 0 < A.length) :
    A[0]? = some true := by
  rcases A with _ | ⟨b, rest⟩
  · simp at hpos
  have h1 := hA.2 1
  rw [height_cons_succ] at h1
  cases b <;> simp_all [height]

private lemma isDyck_last_false {A : List Bool} (hA : isDyck A) (hpos : 0 < A.length) :
    A[A.length - 1]? = some false := by
  have hstep := height_succ_le A (A.length - 1) (by omega)
  rw [show A.length - 1 + 1 = A.length by omega, hA.1] at hstep
  have hge := hA.2 (A.length - 1)
  rw [List.getElem?_eq_getElem (by omega)]
  cases h : A[A.length - 1]
  · rfl
  · rw [h] at hstep
    simp only [↓reduceIte] at hstep
    omega

private lemma peakStat_wrap_append_cons (d : ℕ) {A B : List Bool} (hA : isDyck A) (_hB : isDyck B)
    (hpos : 0 < A.length) :
    peakStat d (true :: A ++ false :: B) = peakStat (d + 1) A + peakStat d B := by
  set w := true :: A ++ false :: B
  have hlen : w.length = 1 + (A.length + (1 + B.length)) := by simp [w]; omega
  unfold peakStat
  rw [hlen, Finset.sum_range_add, Finset.range_one, Finset.sum_singleton]
  have h0 : (if w[0]? = some true ∧ w[1]? = some false then (height w 0).toNat + d else 0) = 0 := by
    have hw1 : w[1]? = some true := by
      rw [show w = true :: (A ++ false :: B) by rfl, List.getElem?_cons_succ,
        List.getElem?_append_left hpos]
      exact isDyck_head_true hA hpos
    simp [hw1]
  rw [h0, zero_add, Finset.sum_range_add, Finset.sum_range_add, Finset.range_one,
    Finset.sum_singleton]
  have hmid : (if w[1 + (A.length + 0)]? = some true ∧ w[1 + (A.length + 0) + 1]? = some false then
      (height w (1 + (A.length + 0))).toNat + d else 0) = 0 := by
    have hwf : w[1 + (A.length + 0)]? = some false := by
      rw [show 1 + (A.length + 0) = (true :: A).length by simp; omega,
        show w = (true :: A) ++ (false :: B) by rfl,
        List.getElem?_append_right (le_refl _), Nat.sub_self]
      rfl
    rw [hwf]
    simp
  rw [hmid, zero_add]
  have hA_sum : (∑ x ∈ Finset.range A.length,
      if w[1 + x]? = some true ∧ w[1 + x + 1]? = some false then
        (height w (1 + x)).toNat + d else 0) =
      ∑ x ∈ Finset.range A.length,
        if A[x]? = some true ∧ A[x + 1]? = some false then
          (height A x).toNat + (d + 1) else 0 := by
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.mem_range] at hx
    have hget1 : w[1 + x]? = A[x]? := by
      rw [show w = true :: (A ++ false :: B) by rfl, show 1 + x = x + 1 by omega,
        List.getElem?_cons_succ, List.getElem?_append_left hx]
    have hh : height w (1 + x) = 1 + height A x := by
      rw [show w = (true :: A) ++ (false :: B) by rfl,
        height_append_left (by simp; omega), show 1 + x = x + 1 by omega, height_cons_succ]
      simp only [↓reduceIte]
    have hnn := hA.2 x
    by_cases hlast : x = A.length - 1
    · subst hlast
      have hlastf := isDyck_last_false hA hpos
      rw [hget1, hlastf]
      simp
    · have hx1 : x + 1 < A.length := by omega
      have hget2 : w[1 + x + 1]? = A[x + 1]? := by
        rw [show w = true :: (A ++ false :: B) by rfl, show 1 + x + 1 = (x + 1) + 1 by omega,
          List.getElem?_cons_succ, List.getElem?_append_left hx1]
      rw [hget1, hget2, hh]
      have hto : (1 + height A x).toNat + d = (height A x).toNat + (d + 1) := by omega
      simp [hto]
  have hB_sum : (∑ x ∈ Finset.range B.length,
      if w[1 + (A.length + (1 + x))]? = some true ∧
          w[1 + (A.length + (1 + x)) + 1]? = some false then
        (height w (1 + (A.length + (1 + x)))).toNat + d else 0) =
      ∑ x ∈ Finset.range B.length,
        if B[x]? = some true ∧ B[x + 1]? = some false then
          (height B x).toNat + d else 0 := by
    refine Finset.sum_congr rfl fun x _ => ?_
    have hpre_eq : w = (true :: A ++ [false]) ++ B := by simp [w]
    have hget1 : w[1 + (A.length + (1 + x))]? = B[x]? := by
      rw [hpre_eq, show 1 + (A.length + (1 + x)) = (true :: A ++ [false]).length + x by simp; omega,
        List.getElem?_append_right (Nat.le_add_right _ _)]
      simp
    have hget2 : w[1 + (A.length + (1 + x)) + 1]? = B[x + 1]? := by
      rw [hpre_eq, show 1 + (A.length + (1 + x)) + 1 =
          (true :: A ++ [false]).length + (x + 1) by simp; omega,
        List.getElem?_append_right (Nat.le_add_right _ _)]
      simp
    have hh : height w (1 + (A.length + (1 + x))) = height B x := by
      rw [hpre_eq, show 1 + (A.length + (1 + x)) = (true :: A ++ [false]).length + x by simp; omega,
        height_append_right]
      have hpre0 : height (true :: A ++ [false]) (true :: A ++ [false]).length = 0 := by
        rw [show (true :: A ++ [false]).length = (true :: A).length + 1 by simp,
          height_succ_le _ _ (by simp),
          show (true :: A ++ [false])[(true :: A).length] = false by simp,
          height_append_left (le_refl _), show (true :: A).length = A.length + 1 by simp,
          height_cons_succ, hA.1]
        norm_num
      rw [hpre0, zero_add]
    rw [hget1, hget2, hh]
  rw [hA_sum, hB_sum]

private noncomputable def dyckJoin {n k : ℕ} (hk : k ≤ n)
    (A : Fin (2 * k) → Bool) (B : Fin (2 * (n - k)) → Bool) :
    Fin (2 * (n + 1)) → Bool :=
  fun i =>
    (true :: List.ofFn A ++ false :: List.ofFn B)[i.val]'(by
      simp only [List.cons_append, List.length_cons, List.length_append, List.length_ofFn]
      omega)

private lemma ofFn_dyckJoin {n k : ℕ} (hk : k ≤ n)
    (A : Fin (2 * k) → Bool) (B : Fin (2 * (n - k)) → Bool) :
    List.ofFn (dyckJoin hk A B) = true :: List.ofFn A ++ false :: List.ofFn B := by
  refine List.ext_getElem (by simp; omega) fun i hi1 hi2 => ?_
  rw [List.getElem_ofFn]
  rfl

section
open Classical

private lemma dyck_sum_decomp (n : ℕ) (f : List Bool → PQ) :
    (∑ w : Fin (2 * (n + 1)) → Bool,
      if isDyck (List.ofFn w) then f (List.ofFn w) else 0) =
    ∑ k ∈ Finset.range (n + 1),
      ∑ A : Fin (2 * k) → Bool, ∑ B : Fin (2 * (n - k)) → Bool,
        if isDyck (List.ofFn A) ∧ isDyck (List.ofFn B) then
          f (true :: List.ofFn A ++ false :: List.ofFn B)
        else 0 := by
  let L : Finset (Fin (2 * (n + 1)) → Bool) :=
    Finset.univ.filter (fun w => isDyck (List.ofFn w))
  let R : Finset (Σ k : Fin (n + 1), (Fin (2 * k.val) → Bool) × (Fin (2 * (n - k.val)) → Bool)) :=
    Finset.univ.filter (fun x => isDyck (List.ofFn x.2.1) ∧ isDyck (List.ofFn x.2.2))
  have hL : (∑ w : Fin (2 * (n + 1)) → Bool,
      if isDyck (List.ofFn w) then f (List.ofFn w) else 0) =
      ∑ w ∈ L, f (List.ofFn w) := by
    rw [Finset.sum_filter]
  have hR : (∑ k ∈ Finset.range (n + 1),
      ∑ A : Fin (2 * k) → Bool, ∑ B : Fin (2 * (n - k)) → Bool,
        if isDyck (List.ofFn A) ∧ isDyck (List.ofFn B) then
          f (true :: List.ofFn A ++ false :: List.ofFn B)
        else 0) =
      ∑ x ∈ R, f (true :: List.ofFn x.2.1 ++ false :: List.ofFn x.2.2) := by
    rw [Finset.sum_filter]
    rw [Fintype.sum_sigma, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Fintype.sum_prod_type]
  rw [hL, hR]
  symm
  refine Finset.sum_bij (fun x _ => dyckJoin (Nat.lt_succ_iff.mp x.1.isLt) x.2.1 x.2.2)
    ?_ ?_ ?_ ?_
  · intro x hx
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp only [L, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [ofFn_dyckJoin]
    exact isDyck_wrap_append hx.1 hx.2
  · intro x₁ hx₁ x₂ hx₂ heq
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
    have hof := congrArg List.ofFn heq
    rw [ofFn_dyckJoin, ofFn_dyckJoin] at hof
    have hpair := wrap_append_inj hx₁.1 hx₂.1 hof
    have hk : x₁.1 = x₂.1 := by
      ext
      have hlen := congrArg List.length hpair.1
      simp only [List.length_ofFn] at hlen
      omega
    rcases x₁ with ⟨k₁, A₁, B₁⟩
    rcases x₂ with ⟨k₂, A₂, B₂⟩
    dsimp only at hk
    subst hk
    have hA : A₁ = A₂ := List.ofFn_injective hpair.1
    have hB : B₁ = B₂ := List.ofFn_injective hpair.2
    subst hA hB
    rfl
  · intro w hw
    simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    obtain ⟨A, B, hsplit, hA, hB⟩ := exists_first_return hw (by simp)
    obtain ⟨k, hAlen⟩ := even_length_of_isDyck hA
    have hlen_w : (List.ofFn w).length = 2 * (n + 1) := by simp; omega
    have hlen_split : (true :: A ++ false :: B).length = 2 * k + 2 + B.length := by
      simp [hAlen]; omega
    rw [← hsplit, hlen_w] at hlen_split
    have hk_le : k ≤ n := by omega
    have hBlen : B.length = 2 * (n - k) := by omega
    let A' : Fin (2 * k) → Bool := fun i => A[i.val]'(by omega)
    let B' : Fin (2 * (n - k)) → Bool := fun i => B[i.val]'(by omega)
    have hA' : List.ofFn A' = A := by
      refine List.ext_getElem (by simp [hAlen]) fun i hi1 hi2 => by simp [A']
    have hB' : List.ofFn B' = B := by
      refine List.ext_getElem (by simp [hBlen]) fun i hi1 hi2 => by simp [B']
    refine ⟨⟨⟨k, Nat.lt_succ_of_le hk_le⟩, A', B'⟩, ?_, ?_⟩
    · simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hA', hB']
      exact ⟨hA, hB⟩
    · apply List.ofFn_injective
      rw [ofFn_dyckJoin, hA', hB', ← hsplit]
  · intro x _
    rw [ofFn_dyckJoin]

private lemma row_zero (s : List Bool → ℕ) (hs : s [] = 0) : row s 0 = 1 := by
  unfold row
  have huniq : ∀ w : Fin (2 * 0) → Bool, w = Fin.elim0 := fun w =>
    funext fun i => (Nat.not_lt_zero _ (by have := i.isLt; omega)).elim
  rw [Finset.sum_eq_single Fin.elim0]
  · have hnil : List.ofFn (Fin.elim0 : Fin (2 * 0) → Bool) = [] := by simp
    rw [hnil, if_pos isDyck_nil, hs, pow_zero]
  · intro w _ hne
    exact (hne (huniq w)).elim
  · intro h
    exact (h (Finset.mem_univ _)).elim

private lemma row_area_succ (n : ℕ) :
    row area (n + 1) =
      ∑ k ∈ Finset.range (n + 1), row area k * (Polynomial.X ^ k * row area (n - k)) := by
  unfold row
  rw [dyck_sum_decomp n (fun w => Polynomial.X ^ area w)]
  refine Finset.sum_congr rfl fun k _ => ?_
  trans (∑ A : Fin (2 * k) → Bool,
      if isDyck (List.ofFn A) then Polynomial.X ^ area (List.ofFn A) else 0) *
      (Polynomial.X ^ k * ∑ B : Fin (2 * (n - k)) → Bool,
        if isDyck (List.ofFn B) then Polynomial.X ^ area (List.ofFn B) else 0)
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun B _ => ?_
    by_cases hA : isDyck (List.ofFn A) <;> by_cases hB : isDyck (List.ofFn B)
    · simp only [hA, hB, and_self, ↓reduceIte]
      rw [area_wrap_append hA hB]
      have hcnt : (List.ofFn A).count true = k :=
        count_true_of_height_zero (by simp) hA.1
      rw [hcnt, pow_add, pow_add]
      ring
    · simp [hA, hB]
    · simp [hA, hB]
    · simp [hA, hB]
  · rfl

private lemma area_PS_algebra {G D : PS}
    (hG_rec : G = 1 + PowerSeries.X * G * scalePS Polynomial.X G)
    (hGD : G = 1 + PowerSeries.X * D) :
    D = E 2 1 := by
  have hGs : scalePS Polynomial.X G = 1 + PowerSeries.C Polynomial.X * PowerSeries.X *
      scalePS Polynomial.X G * scalePS (Polynomial.X ^ 2) G := by
    have h := congrArg (scalePS Polynomial.X) hG_rec
    simp only [map_add, map_one, map_mul, scalePS_X] at h
    have hsc2 : scalePS Polynomial.X (scalePS Polynomial.X G) = scalePS (Polynomial.X ^ 2) G := by
      refine PowerSeries.ext fun n => ?_
      simp only [coeff_scalePS]
      ring
    rw [hsc2] at h
    exact h
  have hGs2 : scalePS (Polynomial.X ^ 2) G = 1 + PowerSeries.C (Polynomial.X ^ 2) *
      PowerSeries.X * scalePS (Polynomial.X ^ 2) D := by
    have h := congrArg (scalePS (Polynomial.X ^ 2)) hGD
    simp only [map_add, map_one, map_mul, scalePS_X] at h
    exact h
  have hD_eq : D = G * scalePS Polynomial.X G := by
    apply PowerSeries.X_mul_cancel
    calc PowerSeries.X * D = G - 1 := (sub_eq_iff_eq_add'.mpr hGD).symm
      _ = PowerSeries.X * (G * scalePS Polynomial.X G) := by linear_combination hG_rec
  have hDG : D = G + PowerSeries.C Polynomial.X * PowerSeries.X * D * scalePS (Polynomial.X ^ 2) G := by
    calc D = G * scalePS Polynomial.X G := hD_eq
      _ = G * (1 + PowerSeries.C Polynomial.X * PowerSeries.X *
          scalePS Polynomial.X G * scalePS (Polynomial.X ^ 2) G) := by conv_lhs => rw [hGs]
      _ = G + PowerSeries.C Polynomial.X * PowerSeries.X * (G * scalePS Polynomial.X G) *
          scalePS (Polynomial.X ^ 2) G := by ring
      _ = G + PowerSeries.C Polynomial.X * PowerSeries.X * D * scalePS (Polynomial.X ^ 2) G := by
          rw [← hD_eq]
  apply E_unique
  have hC1 : PowerSeries.C (1 + (Polynomial.X : PQ) ^ 1) = 1 + PowerSeries.C Polynomial.X := by simp
  have hC3 : PowerSeries.C ((Polynomial.X : PQ) ^ (2 + 1)) =
      PowerSeries.C Polynomial.X * PowerSeries.C (Polynomial.X ^ 2) := by
    rw [← map_mul, pow_succ']
  rw [hC1, hC3]
  rw [hGs2, hGD] at hDG
  linear_combination hDG

private lemma area_eq_E21 :
    PowerSeries.mk (fun n => row area (n + 1)) = E 2 1 := by
  let G : PS := PowerSeries.mk (row area)
  let D : PS := PowerSeries.mk (fun n => row area (n + 1))
  have hG_rec : G = 1 + PowerSeries.X * G * scalePS Polynomial.X G := by
    have hmul : PowerSeries.X * G * scalePS Polynomial.X G =
        PowerSeries.X * (scalePS Polynomial.X G * G) := by ring
    rw [hmul]
    refine PowerSeries.ext fun n => ?_
    cases n with
    | zero =>
      simp [G, row_zero area (by simp [area])]
    | succ n =>
      rw [map_add, PowerSeries.coeff_one, if_neg (by omega), zero_add,
        PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y =>
          PowerSeries.coeff x (scalePS Polynomial.X G) * PowerSeries.coeff y G)]
      simp only [G, PowerSeries.coeff_mk, coeff_scalePS]
      rw [row_area_succ n]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
  have hGD : G = 1 + PowerSeries.X * D := by
    refine PowerSeries.ext fun n => ?_
    cases n with
    | zero => simp [G, row_zero area (by simp [area])]
    | succ n => simp [G, D]
  exact area_PS_algebra hG_rec hGD

private lemma rowPeak_succ (d n : ℕ) :
    row (peakStat d) (n + 1) =
      Polynomial.X ^ d * row (peakStat d) n +
      ∑ k ∈ Finset.range n,
        row (peakStat (d + 1)) (k + 1) * row (peakStat d) (n - (k + 1)) := by
  unfold row
  rw [dyck_sum_decomp n (fun w => Polynomial.X ^ peakStat d w)]
  rw [Finset.sum_range_succ']
  rw [add_comm]
  congr 1
  · have huniq : ∀ A : Fin (2 * 0) → Bool, A = Fin.elim0 := fun A =>
      funext fun i => (Nat.not_lt_zero _ (by have := i.isLt; omega)).elim
    rw [Finset.sum_eq_single Fin.elim0]
    · simp only [Nat.sub_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl fun B _ => ?_
      have hnil : List.ofFn (Fin.elim0 : Fin (2 * 0) → Bool) = [] := by simp
      rw [hnil]
      simp only [isDyck_nil, true_and, List.singleton_append]
      by_cases hB : isDyck (List.ofFn B)
      · rw [if_pos hB, if_pos hB, peakStat_wrap_append_nil, pow_add]
      · rw [if_neg hB, if_neg hB, mul_zero]
    · intro A _ hne
      exact (hne (huniq A)).elim
    · intro h
      exact (h (Finset.mem_univ _)).elim
  · refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    trans (∑ A : Fin (2 * (k + 1)) → Bool,
        if isDyck (List.ofFn A) then Polynomial.X ^ peakStat (d + 1) (List.ofFn A) else 0) *
        ∑ B : Fin (2 * (n - (k + 1))) → Bool,
          if isDyck (List.ofFn B) then Polynomial.X ^ peakStat d (List.ofFn B) else 0
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun B _ => ?_
      by_cases hA : isDyck (List.ofFn A) <;> by_cases hB : isDyck (List.ofFn B)
      · simp only [hA, hB, and_self, ↓reduceIte]
        rw [peakStat_wrap_append_cons d hA hB (by simp), pow_add]
      · simp only [hB, and_false, ↓reduceIte, mul_zero]
      · simp only [hA, false_and, ↓reduceIte, zero_mul]
      · simp only [hA, false_and, ↓reduceIte, zero_mul]
    · rfl

end

private noncomputable def H_dyck (d : ℕ) : PS :=
  PowerSeries.mk (row (peakStat d))

@[simp]
private lemma constantCoeff_H_dyck (d : ℕ) : PowerSeries.constantCoeff (H_dyck d) = 1 := by
  simp [H_dyck, row_zero (peakStat d) (by simp [peakStat])]

private lemma H_dyck_cf (d : ℕ) :
    (1 - PowerSeries.X * (-1 + PowerSeries.C (Polynomial.X ^ d) + H_dyck (d + 1))) *
      H_dyck d = 1 := by
  have heq : H_dyck d = 1 + PowerSeries.X * PowerSeries.C (Polynomial.X ^ d) * H_dyck d +
      PowerSeries.X * (H_dyck (d + 1) - 1) * H_dyck d := by
    refine PowerSeries.ext fun m => ?_
    cases m with
    | zero =>
      simp [H_dyck, row_zero (peakStat d) (by simp [peakStat])]
    | succ n =>
      rw [map_add, map_add, PowerSeries.coeff_one, if_neg (by omega),
        zero_add, mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul,
        mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y => PowerSeries.coeff x (H_dyck (d + 1) - 1) * PowerSeries.coeff y (H_dyck d))]
      simp only [H_dyck, PowerSeries.coeff_mk]
      rw [Finset.sum_range_succ']
      have hc0 : PowerSeries.coeff 0 (PowerSeries.mk (row (peakStat (d + 1))) - 1) = 0 := by
        simp [row_zero (peakStat (d + 1)) (by simp [peakStat])]
      rw [hc0, zero_mul, add_zero]
      have hrest : (∑ x ∈ Finset.range n,
          PowerSeries.coeff (x + 1) (PowerSeries.mk (row (peakStat (d + 1))) - 1) *
            row (peakStat d) (n - (x + 1))) =
          ∑ k ∈ Finset.range n,
            row (peakStat (d + 1)) (k + 1) * row (peakStat d) (n - (k + 1)) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        simp
      rw [hrest]
      exact rowPeak_succ d n
  generalize H_dyck d = hd at heq ⊢
  generalize H_dyck (d + 1) = hd1 at heq ⊢
  linear_combination heq

private noncomputable def J_seq : ℕ → PS
  | 0 => 1 + PowerSeries.X * C_seq 1 0
  | 1 => C_seq 1 0 * PowerSeries.invOfUnit (1 + PowerSeries.X * C_seq 1 0) 1
  | d + 2 => R_seq 1 d

private lemma J_seq_cf (d : ℕ) :
    (1 - PowerSeries.X * (-1 + PowerSeries.C (Polynomial.X ^ d) + J_seq (d + 1))) *
      J_seq d = 1 := by
  have hc0 : PowerSeries.constantCoeff (1 + PowerSeries.X * C_seq 1 0) = 1 := by simp
  have hinv := invOfUnit_one_mul hc0
  rcases d with _ | _ | d
  · simp only [J_seq, pow_zero, map_one, neg_add_cancel, zero_add]
    generalize C_seq 1 0 = c at hinv ⊢
    generalize PowerSeries.invOfUnit (1 + PowerSeries.X * c) 1 = u at hinv ⊢
    calc (1 - PowerSeries.X * (c * u)) * (1 + PowerSeries.X * c)
        = (1 + PowerSeries.X * c) - PowerSeries.X * c * (u * (1 + PowerSeries.X * c)) := by ring
      _ = 1 + PowerSeries.X * c - PowerSeries.X * c * 1 := by rw [hinv]
      _ = 1 := by ring
  · simp only [J_seq]
    have hR := R_seq_cf_zero 1
    generalize C_seq 1 0 = c at hinv hR ⊢
    generalize R_seq 1 0 = r0 at hR ⊢
    generalize PowerSeries.invOfUnit (1 + PowerSeries.X * c) 1 = u at hinv ⊢
    have hX : (Polynomial.X : PQ) ^ 1 = Polynomial.X := pow_one _
    rw [hX]
    calc (1 - PowerSeries.X * (-1 + PowerSeries.C Polynomial.X + r0)) * (c * u)
        = (PowerSeries.X * c + (1 - PowerSeries.X * (PowerSeries.C Polynomial.X + r0)) * c) * u := by
          ring
      _ = (PowerSeries.X * c + 1) * u := by rw [hR]
      _ = u * (1 + PowerSeries.X * c) := by ring
      _ = 1 := hinv
  · simp only [J_seq]
    have hR := R_seq_cf_succ 1 (d + 1) (by omega)
    rw [show 1 + 1 * (d + 1) = d + 2 by omega, show d + 1 - 1 = d by omega] at hR
    exact hR

private lemma H_dyck_zero_eq : H_dyck 0 = 1 + PowerSeries.X * C_seq 1 0 := by
  have hJ : ∀ n d : ℕ, PowerSeries.coeff n (J_seq d) = PowerSeries.coeff n (H_dyck d) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro d
      refine eq_of_cf_aux (J_seq_cf d) (H_dyck_cf d) fun k hk => ?_
      simp only [map_add, ih k hk]
  change H_dyck 0 = J_seq 0
  refine PowerSeries.ext fun n => ?_
  exact (hJ n 0).symm

/-! ### Part 4: Antidiagonal identity matching `fraction` -/

private noncomputable def evalShift (a : ℕ) : PS →+* PowerSeries ℚ where
  toFun f := PowerSeries.mk fun N =>
    ∑ n ∈ Finset.range (N / (a + 1) + 1),
      (PowerSeries.coeff n f).coeff (N - (a + 1) * n)
  map_one' := by
    refine PowerSeries.ext fun N => ?_
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_one]
    cases N with
    | zero => simp
    | succ N =>
      rw [if_neg (by omega), Finset.sum_eq_zero]
      intro n _
      rcases n with _ | n
      · simp only [↓reduceIte, mul_zero, Nat.sub_zero]
        simp [Polynomial.coeff_one]
      · simp
  map_zero' := by
    refine PowerSeries.ext fun N => ?_
    simp
  map_add' f g := by
    refine PowerSeries.ext fun N => ?_
    simp [Finset.sum_add_distrib]
  map_mul' f g := by
    refine PowerSeries.ext fun N => ?_
    simp only [PowerSeries.coeff_mk]
    conv_rhs =>
      rw [PowerSeries.coeff_mul]
      simp only [PowerSeries.coeff_mk]
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun u v =>
        (∑ n ∈ Finset.range (u / (a + 1) + 1), (PowerSeries.coeff n f).coeff (u - (a + 1) * n)) *
        (∑ n ∈ Finset.range (v / (a + 1) + 1), (PowerSeries.coeff n g).coeff (v - (a + 1) * n)))]
    have hpoly_sum : ∀ (m : ℕ) (p : ℕ → PQ) (c : ℕ),
        (∑ k ∈ Finset.range m, p k).coeff c = ∑ k ∈ Finset.range m, (p k).coeff c := by
      intro m p c
      induction m with
      | zero => simp
      | succ m ih => simp [Finset.sum_range_succ, ih]
    have hexp : ∀ n ∈ Finset.range (N / (a + 1) + 1),
        (PowerSeries.coeff n (f * g)).coeff (N - (a + 1) * n) =
        ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (N - (a + 1) * n + 1),
          (PowerSeries.coeff k f).coeff j *
            (PowerSeries.coeff (n - k) g).coeff (N - (a + 1) * n - j) := by
      intro n _
      rw [PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y => PowerSeries.coeff x f * PowerSeries.coeff y g),
        hpoly_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Polynomial.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun x y => (PowerSeries.coeff k f).coeff x * (PowerSeries.coeff (n - k) g).coeff y)]
    rw [Finset.sum_congr rfl hexp]
    let Lset := (Finset.range (N / (a + 1) + 1)).sigma fun n =>
      (Finset.range (n + 1)).sigma fun _ => Finset.range (N - (a + 1) * n + 1)
    let Rset := (Finset.range (N + 1)).sigma fun u =>
      (Finset.range (u / (a + 1) + 1)).sigma fun _ => Finset.range ((N - u) / (a + 1) + 1)
    have hL_eq : (∑ n ∈ Finset.range (N / (a + 1) + 1),
        ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (N - (a + 1) * n + 1),
          (PowerSeries.coeff k f).coeff j *
            (PowerSeries.coeff (n - k) g).coeff (N - (a + 1) * n - j)) =
        ∑ z ∈ Lset, (PowerSeries.coeff z.2.1 f).coeff z.2.2 *
          (PowerSeries.coeff (z.1 - z.2.1) g).coeff (N - (a + 1) * z.1 - z.2.2) := by
      simp only [Lset, Finset.sum_sigma]
    have hR_eq : (∑ u ∈ Finset.range (N + 1),
        (∑ x ∈ Finset.range (u / (a + 1) + 1), (PowerSeries.coeff x f).coeff (u - (a + 1) * x)) *
        (∑ y ∈ Finset.range ((N - u) / (a + 1) + 1),
          (PowerSeries.coeff y g).coeff (N - u - (a + 1) * y))) =
        ∑ z ∈ Rset, (PowerSeries.coeff z.2.1 f).coeff (z.1 - (a + 1) * z.2.1) *
          (PowerSeries.coeff z.2.2 g).coeff (N - z.1 - (a + 1) * z.2.2) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      simp only [Rset, Finset.sum_sigma]
    rw [hL_eq, hR_eq]
    refine Finset.sum_bij (fun z _ => (⟨(a + 1) * z.2.1 + z.2.2, ⟨z.2.1, z.1 - z.2.1⟩⟩ :
        (Σ _ : ℕ, Σ _ : ℕ, ℕ))) ?_ ?_ ?_ ?_
    · rintro ⟨n, k, j⟩ hz
      simp only [Lset, Finset.mem_sigma, Finset.mem_range] at hz
      rcases hz with ⟨hn, hk, hj⟩
      have hn_le : (a + 1) * n ≤ N := by
        rw [mul_comm]
        exact (Nat.le_div_iff_mul_le (by omega : 0 < a + 1)).mp (Nat.lt_succ_iff.mp hn)
      have hmul1 : (a + 1) * k ≤ (a + 1) * n :=
        Nat.mul_le_mul_left (a + 1) (Nat.lt_succ_iff.mp hk)
      have hmul2 : (a + 1) * (n - k) = (a + 1) * n - (a + 1) * k :=
        Nat.mul_sub_left_distrib (a + 1) n k
      simp only [Rset, Finset.mem_sigma, Finset.mem_range]
      refine ⟨by omega, ?_, ?_⟩
      · exact Nat.lt_succ_of_le
          ((Nat.le_div_iff_mul_le (by omega : 0 < a + 1)).mpr (by rw [mul_comm]; omega))
      · exact Nat.lt_succ_of_le
          ((Nat.le_div_iff_mul_le (by omega : 0 < a + 1)).mpr (by rw [mul_comm, hmul2]; omega))
    · rintro ⟨n₁, k₁, j₁⟩ hz₁ ⟨n₂, k₂, j₂⟩ hz₂ heq
      simp only [Lset, Finset.mem_sigma, Finset.mem_range] at hz₁ hz₂
      have hsum : (a + 1) * k₁ + j₁ = (a + 1) * k₂ + j₂ := congrArg Sigma.fst heq
      have hk : k₁ = k₂ := congrArg (fun p : (Σ _ : ℕ, Σ _ : ℕ, ℕ) => p.2.1) heq
      have hsub : n₁ - k₁ = n₂ - k₂ := congrArg (fun p : (Σ _ : ℕ, Σ _ : ℕ, ℕ) => p.2.2) heq
      subst hk
      have hn' : n₁ = n₂ := by omega
      subst hn'
      have hj' : j₁ = j₂ := by omega
      subst hj'
      rfl
    · rintro ⟨u, x, y⟩ hw
      simp only [Rset, Finset.mem_sigma, Finset.mem_range] at hw
      rcases hw with ⟨hu, hx, hy⟩
      have hx_le : (a + 1) * x ≤ u := by
        rw [mul_comm]
        exact (Nat.le_div_iff_mul_le (by omega : 0 < a + 1)).mp (Nat.lt_succ_iff.mp hx)
      have hy_le : (a + 1) * y ≤ N - u := by
        rw [mul_comm]
        exact (Nat.le_div_iff_mul_le (by omega : 0 < a + 1)).mp (Nat.lt_succ_iff.mp hy)
      have hsum_le : (a + 1) * x + (a + 1) * y ≤ N := by omega
      have hmul_sum : (x + y) * (a + 1) ≤ N := by
        rw [add_mul, mul_comm x, mul_comm y]
        exact hsum_le
      have h1 : (a + 1) * x + (u - (a + 1) * x) = u := by omega
      have h2 : x + y - x = y := by omega
      refine ⟨⟨x + y, x, u - (a + 1) * x⟩, ?_, ?_⟩
      · simp only [Lset, Finset.mem_sigma, Finset.mem_range]
        refine ⟨Nat.lt_succ_of_le
          ((Nat.le_div_iff_mul_le (by omega : 0 < a + 1)).mpr hmul_sum), by omega, ?_⟩
        rw [mul_add]; omega
      · simp [h1, h2]
    · intro z hz
      simp only [Lset, Finset.mem_sigma, Finset.mem_range] at hz
      rcases hz with ⟨hn, hk, hj⟩
      have hn_le : (a + 1) * z.1 ≤ N := by
        rw [mul_comm]
        exact (Nat.le_div_iff_mul_le (Nat.succ_pos a)).mp (Nat.lt_succ_iff.mp hn)
      have hsub1 : (a + 1) * z.2.1 + z.2.2 - (a + 1) * z.2.1 = z.2.2 := by omega
      have hsub2 : N - ((a + 1) * z.2.1 + z.2.2) - (a + 1) * (z.1 - z.2.1) =
          N - (a + 1) * z.1 - z.2.2 := by
        rw [Nat.mul_sub_left_distrib]
        have : (a + 1) * z.2.1 ≤ (a + 1) * z.1 :=
          Nat.mul_le_mul_left (a + 1) (Nat.lt_succ_iff.mp hk)
        omega
      rw [hsub1, hsub2]

private lemma evalShift_C_X_pow (a k : ℕ) :
    evalShift a (PowerSeries.C (Polynomial.X ^ k)) = PowerSeries.X ^ k := by
  refine PowerSeries.ext fun N => ?_
  simp only [evalShift, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    PowerSeries.coeff_mk, PowerSeries.coeff_X_pow]
  rw [Finset.sum_eq_single 0]
  · simp [eq_comm]
  · intro n _ hne
    rw [PowerSeries.coeff_C, if_neg hne, Polynomial.coeff_zero]
  · intro h
    simp at h

private lemma evalShift_X (a : ℕ) :
    evalShift a (PowerSeries.X : PS) = PowerSeries.X ^ (a + 1) := by
  refine PowerSeries.ext fun N => ?_
  simp only [evalShift, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    PowerSeries.coeff_mk, PowerSeries.coeff_X_pow]
  by_cases hN : N = a + 1
  · subst hN
    rw [Finset.sum_eq_single 1]
    · simp
    · intro n _ hne
      simp [PowerSeries.coeff_X, hne]
    · intro h
      simp at h
  · rw [if_neg hN, Finset.sum_eq_zero]
    intro n hn
    rw [Finset.mem_range] at hn
    by_cases hn1 : n = 1
    · subst hn1
      have hle : a + 1 ≤ N := by
        have h1 : 1 ≤ N / (a + 1) := by omega
        simpa using (Nat.le_div_iff_mul_le (Nat.succ_pos a)).mp h1
      rw [PowerSeries.coeff_X, if_pos rfl, Polynomial.coeff_one]
      split_ifs with h
      · exfalso; omega
      · rfl
    · simp [PowerSeries.coeff_X, hn1]

private lemma evalShift_scalePS_X (a : ℕ) (f : PS) :
    evalShift a (scalePS Polynomial.X f) = evalShift (a + 1) f := by
  refine PowerSeries.ext fun N => ?_
  simp only [evalShift, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    PowerSeries.coeff_mk, coeff_scalePS, Polynomial.coeff_X_pow_mul']
  have hsplit : ∀ n, (if n ≤ N - (a + 1) * n then
        (PowerSeries.coeff n f).coeff (N - (a + 1) * n - n) else 0) =
      if (a + 2) * n ≤ N then (PowerSeries.coeff n f).coeff (N - (a + 2) * n) else 0 := by
    intro n
    have hmul : (a + 2) * n = (a + 1) * n + n := by ring
    rw [hmul]
    by_cases h : (a + 1) * n + n ≤ N
    · have h1 : n ≤ N - (a + 1) * n := by omega
      rw [if_pos h1, if_pos h, show N - (a + 1) * n - n = N - ((a + 1) * n + n) by omega]
    · have h1 : ¬ (n ≤ N - (a + 1) * n) := by
        intro hle
        rcases eq_or_ne n 0 with rfl | hn0
        · simp at h
        · omega
      rw [if_neg h1, if_neg h]
  simp_rw [hsplit]
  have hsub : Finset.range (N / (a + 2) + 1) ⊆ Finset.range (N / (a + 1) + 1) := by
    intro n hn
    rw [Finset.mem_range] at hn ⊢
    have hle : n * (a + 2) ≤ N :=
      (Nat.le_div_iff_mul_le (Nat.succ_pos (a + 1))).mp (Nat.lt_succ_iff.mp hn)
    have hle1 : n * (a + 1) ≤ N := by nlinarith
    exact Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (Nat.succ_pos a)).mpr hle1)
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mem_range] at hn
    have hle : (a + 2) * n ≤ N := by
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le (Nat.succ_pos (a + 1))).mp (Nat.lt_succ_iff.mp hn)
    rw [if_pos hle]
  · intro n _ hnot
    rw [Finset.mem_range] at hnot
    have hgt : ¬ ((a + 2) * n ≤ N) := by
      intro hle
      rw [mul_comm] at hle
      exact hnot (Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (Nat.succ_pos (a + 1))).mpr hle))
    rw [if_neg hgt]

private lemma fraction_eq_antidiag (N : ℕ) :
    (∑ n ∈ Finset.range (N + 1), (row peakStatistic n).coeff (N - n)) =
      PowerSeries.coeff N (fraction (N + 1) 0) := by
  let G : PS := 1 + PowerSeries.X * E 1 1
  have hGs : G = H_dyck 0 := by
    rw [H_dyck_zero_eq, C_seq_zero_eq_E]
  have hcG : PowerSeries.constantCoeff (1 - PowerSeries.C Polynomial.X * PowerSeries.X *
      scalePS Polynomial.X G) = 1 := by
    simp
  let B : PS := PowerSeries.invOfUnit (1 - PowerSeries.C Polynomial.X * PowerSeries.X *
    scalePS Polynomial.X G) 1
  have hB : (1 - PowerSeries.C Polynomial.X * PowerSeries.X * scalePS Polynomial.X G) * B = 1 :=
    mul_invOfUnit_one hcG
  have hGB : (1 - PowerSeries.X * B) * G = 1 := by
    have hE := E_spec 1 1
    have hGs_def : scalePS Polynomial.X G = 1 + PowerSeries.C Polynomial.X * PowerSeries.X *
        scalePS Polynomial.X (E 1 1) := by
      dsimp [G]
      simp
    have hGE : (1 - PowerSeries.C Polynomial.X * PowerSeries.X * scalePS Polynomial.X G) *
        E 1 1 = G := by
      rw [hGs_def]
      have h1 : (1 - PowerSeries.C (1 + Polynomial.X ^ 1) * PowerSeries.X) * E 1 1 =
          1 + PowerSeries.C (Polynomial.X ^ (1 + 1)) * PowerSeries.X ^ 2 *
            E 1 1 * scalePS (Polynomial.X ^ 1) (E 1 1) := hE
      simp only [pow_one, map_add, map_one] at h1
      have hpow : PowerSeries.C ((Polynomial.X : PQ) ^ 2) = PowerSeries.C Polynomial.X ^ 2 := by
        rw [map_pow]
      rw [hpow] at h1
      dsimp [G]
      generalize E 1 1 = e1 at h1 ⊢
      generalize scalePS Polynomial.X e1 = e1s at h1 ⊢
      linear_combination h1
    have hEB : E 1 1 = B * G := by
      calc E 1 1 = 1 * E 1 1 := (one_mul _).symm
        _ = (B * (1 - PowerSeries.C Polynomial.X * PowerSeries.X * scalePS Polynomial.X G)) *
            E 1 1 := by rw [mul_comm B _, hB]
        _ = B * ((1 - PowerSeries.C Polynomial.X * PowerSeries.X * scalePS Polynomial.X G) *
            E 1 1) := by ring
        _ = B * G := by rw [hGE]
    dsimp [G] at hEB ⊢
    generalize E 1 1 = e1 at hEB ⊢
    generalize B = b at hEB ⊢
    linear_combination PowerSeries.X * hEB
  let fSeq : ℕ → PowerSeries ℚ := fun d =>
    if d % 2 = 0 then evalShift (d / 2) G else evalShift (d / 2) B
  have hfSeq : ∀ d : ℕ,
      (1 - PowerSeries.X ^ (1 + (d + 1) / 2) * fSeq (d + 1)) * fSeq d = 1 := by
    intro d
    rcases Nat.even_or_odd d with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · have h1 : (a + a) % 2 = 0 := by omega
      have h2 : (a + a + 1) % 2 ≠ 0 := by omega
      have hd1 : (a + a) / 2 = a := by omega
      have hd2 : (a + a + 1) / 2 = a := by omega
      simp only [fSeq, h1, ↓reduceIte, h2, hd1, hd2]
      rw [show 1 + a = a + 1 by omega]
      have h := congrArg (evalShift a) hGB
      simpa [evalShift_X] using h
    · have h1 : (2 * a + 1) % 2 ≠ 0 := by omega
      have h2 : (2 * a + 1 + 1) % 2 = 0 := by omega
      have hd1 : (2 * a + 1) / 2 = a := by omega
      have hd2 : (2 * a + 1 + 1) / 2 = a + 1 := by omega
      simp only [fSeq, h1, ↓reduceIte, h2, hd1, hd2]
      rw [show 1 + (a + 1) = a + 2 by omega]
      have h := congrArg (evalShift a) hB
      simp only [map_mul, map_sub, map_one, evalShift_scalePS_X] at h
      have hcx : evalShift a (PowerSeries.C Polynomial.X) = PowerSeries.X := by
        simpa using evalShift_C_X_pow a 1
      rw [hcx, evalShift_X, ← pow_succ', show a + 1 + 1 = a + 2 by omega] at h
      exact h
  have hfrac_cf : ∀ m d : ℕ,
      (1 - PowerSeries.X ^ (1 + (d + 1) / 2) * fraction m (d + 1)) * fraction (m + 1) d = 1 := by
    intro m d
    simp only [fraction]
    have hc : PowerSeries.constantCoeff
        (1 - PowerSeries.X ^ (1 + (d + 1) / 2) * fraction m (d + 1)) = 1 := by
      simp [PowerSeries.constantCoeff_X]
    exact PowerSeries.mul_inv_cancel _ (by rw [hc]; exact one_ne_zero)
  have hmatch : ∀ m d k : ℕ, k < m →
      PowerSeries.coeff k (fSeq d) = PowerSeries.coeff k (fraction m d) := by
    intro m
    induction m with
    | zero => intro _ _ hk; omega
    | succ m ih =>
      intro d k hk
      have heq_rhs : ∀ j < k, PowerSeries.coeff j
          (PowerSeries.X ^ ((d + 1) / 2) * fSeq (d + 1)) =
          PowerSeries.coeff j (PowerSeries.X ^ ((d + 1) / 2) * fraction m (d + 1)) := by
        intro j hj
        rw [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul']
        split_ifs with hle
        · exact ih (d + 1) (j - (d + 1) / 2) (by omega)
        · rfl
      have h1 : (1 - PowerSeries.X * (PowerSeries.X ^ ((d + 1) / 2) * fSeq (d + 1))) *
          fSeq d = 1 := by
        have := hfSeq d
        rw [pow_add, pow_one] at this
        simpa [mul_assoc] using this
      have h2 : (1 - PowerSeries.X * (PowerSeries.X ^ ((d + 1) / 2) * fraction m (d + 1))) *
          fraction (m + 1) d = 1 := by
        have := hfrac_cf m d
        rw [pow_add, pow_one] at this
        simpa [mul_assoc] using this
      exact eq_of_cf_aux h1 h2 heq_rhs
  have hN := hmatch (N + 1) 0 N (Nat.lt_succ_self N)
  have hf0 : PowerSeries.coeff N (fSeq 0) =
      ∑ n ∈ Finset.range (N + 1), (row peakStatistic n).coeff (N - n) := by
    simp only [fSeq, Nat.zero_mod, ↓reduceIte, Nat.zero_div]
    rw [hGs]
    simp only [evalShift, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      PowerSeries.coeff_mk, zero_add, Nat.div_one, one_mul, H_dyck, peakStat_zero_eq]
  rw [← hf0]
  exact hN

end A140717Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a140717.main := by
  refine ⟨fun n m hn hnm => ⟨?_, ?_⟩, A140717Proof.fraction_eq_antidiag⟩
  · rw [A140717Proof.algorithm_eq_triA hn hnm]
    have h1 := congrArg (PowerSeries.coeff n) A140717Proof.H_dyck_zero_eq
    rcases n with _ | n
    · omega
    · simp only [A140717Proof.H_dyck, PowerSeries.coeff_mk, A140717Proof.peakStat_zero_eq,
        map_add, PowerSeries.coeff_one, Nat.add_eq_zero_iff, one_ne_zero,
        and_false, ↓reduceIte, zero_add, PowerSeries.coeff_succ_X_mul, A140717Proof.C_seq,
        add_zero] at h1
      exact h1.symm
  · rw [A140717Proof.algorithm_eq_triA hn hnm]
    have h1 := congrArg (PowerSeries.coeff (n - 1)) A140717Proof.area_eq_E21
    have h2 := congrArg (PowerSeries.coeff (n - 1)) (A140717Proof.C_seq_zero_eq_E 2)
    rcases n with _ | n
    · omega
    · simp only [Nat.add_sub_cancel, PowerSeries.coeff_mk, A140717Proof.C_seq, add_zero] at h1 h2
      rw [← h2] at h1
      exact h1.symm
