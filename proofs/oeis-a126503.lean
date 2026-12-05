import OMAStatements.S_oeis_a126503

namespace OMA.A126503
open OMA.S_oeis_a126503 Finset PowerSeries

private def adv : (Fin 8 → ℤ) →ₗ[ℤ] (Fin 8 → ℤ) where
  toFun f d := ∑ e : Fin 8, (if adjOk d e then 1 else 0) * f e
  map_add' f g := by ext d; simp [mul_add, sum_add_distrib]
  map_smul' z f := by ext d; simp [mul_sum, mul_left_comm]

private def cnt : ℕ → Fin 8 → ℤ
  | 0 => fun _ => 1
  | n + 1 => adv (cnt n)

private lemma sumH {n : ℕ} (f : (Fin (n + 1) → Fin 8) → ℤ) :
    ∑ x, f x = ∑ d : Fin 8, ∑ y : Fin n → Fin 8, f (Fin.cons d y) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n + 1) => Fin 8)) f]; exact Fintype.sum_prod_type _

private lemma cf_eq (n : ℕ) (d : Fin 8) :
    (∑ x : Fin n → Fin 8, if (List.ofFn (Fin.cons d x)).IsChain adjOk then (1 : ℤ) else 0) = cnt n d := by
  induction n generalizing d with
  | zero => simp [cnt]
  | succ n ih =>
    rw [sumH]
    change _ = ∑ e : Fin 8, (if adjOk d e then 1 else 0) * cnt n e
    refine sum_congr rfl fun e _ => ?_
    simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.isChain_cons_cons]
    by_cases h : adjOk d e <;> simp [h, ← ih e]

private lemma a_succ (n : ℕ) : (a (n + 1) : ℤ) = ∑ d, cnt n d := by
  simp only [a, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [sumH]
  refine sum_congr rfl fun d _ => (cf_eq n d).symm ▸ sum_congr rfl fun x _ => if_congr ?_ rfl rfl
  simp only [isValid, List.isChain_iff_getElem, List.length_ofFn, List.getElem_ofFn]
  exact ⟨fun h i hi => h ⟨i, by omega⟩, fun h i => h i.val (by have := i.isLt; omega)⟩

private lemma a0 : a 0 = 1 := by decide +kernel

private def rel (n : ℕ) : Fin 8 → ℤ :=
  cnt (n + 4) + (-6 : ℤ) • cnt (n + 3) + (-5 : ℤ) • cnt (n + 2) + (3 : ℤ) • cnt (n + 1) + (2 : ℤ) • cnt n

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private lemma vrec : ∀ n, rel n = 0
  | 0 => by ext d; fin_cases d <;> decide +kernel
  | n + 1 => by
    have h := congrArg adv (vrec n)
    simpa only [rel, map_add, map_smul, map_zero, ← show ∀ k, cnt (k + 1) = adv (cnt k) from fun _ => rfl] using h

private lemma shifted (m : ℕ) :
    (a (m + 5) : ℤ) - 6 * a (m + 4) - 5 * a (m + 3) + 3 * a (m + 2) + 2 * a (m + 1) = 0 := by
  have h := congrArg (fun v : Fin 8 → ℤ => ∑ d, v d) (vrec m)
  simp only [rel, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
    sum_add_distrib, ← mul_sum, ← a_succ, sum_const_zero] at h
  linear_combination h

private lemma c_mul (s : ℚ⟦X⟧) (c : ℚ) (n j : ℕ) :
    coeff n (s * (C c * X ^ j)) = if j ≤ n then c * coeff (n - j) s else 0 := by
  rw [← mul_assoc, coeff_mul_X_pow', coeff_mul_C]; split_ifs <;> ring

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem sol : type_of% @OMA.S_oeis_a126503.main := by
  refine ⟨?_, ?_⟩
  · have hD : ((1 - 6 * X - 5 * X ^ 2 + 3 * X ^ 3 + 2 * X ^ 4) : ℚ⟦X⟧) =
        C 1 * X ^ 0 + C (-6) * X ^ 1 + C (-5) * X ^ 2 + C 3 * X ^ 3 + C 2 * X ^ 4 := by
      simp only [map_neg, map_ofNat, map_one]; ring
    have hN : (1 + 2 * X - X ^ 2 - X ^ 3 : ℚ⟦X⟧) =
        C 1 * X ^ 0 + C 2 * X ^ 1 + C (-1) * X ^ 2 + C (-1) * X ^ 3 := by
      simp only [map_neg, map_ofNat, map_one]; ring
    have ar : ∀ n, (a (n + 1) : ℚ) = ((∑ d, cnt n d : ℤ) : ℚ) := fun n => by exact_mod_cast a_succ n
    rw [hD, hN]; ext n
    simp only [mul_add, map_add, c_mul, coeff_C_mul_X_pow, coeff_mk]
    by_cases hn : n ≤ 4
    · interval_cases n <;> simp only [a0, ar] <;> decide +kernel
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
      have h : (a (m + 5) : ℚ) - 6 * a (m + 4) - 5 * a (m + 3) + 3 * a (m + 2) + 2 * a (m + 1) = 0 := by
        exact_mod_cast shifted m
      simp (disch := omega) only [if_pos, if_neg, show m + 5 - 1 = m + 4 by omega,
        show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      linear_combination h
  · intro n hn
    by_cases hs : n = 4
    · subst n; simp only [a0, a_succ] <;> decide +kernel
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    have h := shifted m
    simp only [show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega,
      show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
    linear_combination h

end OMA.A126503

theorem OMA.solution : type_of% @OMA.S_oeis_a126503.main := OMA.A126503.sol
