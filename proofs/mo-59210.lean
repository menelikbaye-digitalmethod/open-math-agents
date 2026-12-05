import OMAStatements.S_mo_59210
import Mathlib

/-!
# The ideal `(2^k, 2^(k-1) x, …, x^k)` needs `k + 1` generators

Let `T g = (g_i * 2^i mod 2^(k+1))` for `i ≤ k`, where `g_i` are the coefficients of `g`.

* Every `g` in the ideal has `2^(k-b) ∣ g_b` for all `b` (`coeff_dvd`), so `2 * T g = 0`.
* For `g` in the ideal and any `r`, `T (r g) = r_0 * T g`: the other terms of the product carry a
  factor `2^(k+1)`. Hence `T (r g)` is `T g` if `r_0` is odd and `0` otherwise.
* If `s` generates the ideal, then for every choice `v` of signs in `{0, 1}^(k+1)` the element
  `∑ v_i 2^(k-i) x^i` is `∑ r_j s_j`, so its image `(v_i 2^k)_i` under `T` is the sum of `T s_j`
  over a subset of `s`. The `2^(k+1)` images are distinct, so there are at least `2^(k+1)`
  subsets of `s`.
-/

namespace OMA.B59210

open OMA.S_mo_59210 Polynomial

theorem coeff_dvd (k : ℕ) (g : ℤ[X]) (hg : g ∈ I k) :
    ∀ b : ℕ, (2 : ℤ) ^ (k - b) ∣ g.coeff b := by
  unfold I at hg
  refine Submodule.span_induction (p := fun g _ => ∀ b : ℕ, (2 : ℤ) ^ (k - b) ∣ g.coeff b)
    ?_ ?_ ?_ ?_ hg
  · intro x hx b
    obtain ⟨i, rfl⟩ := hx
    rw [coeff_C_mul_X_pow]
    split_ifs with h
    · subst h
      exact dvd_rfl
    · exact dvd_zero _
  · intro b
    simp
  · intro x y _ _ hx hy b
    rw [coeff_add]
    exact dvd_add (hx b) (hy b)
  · intro r x _ hx b
    rw [smul_eq_mul, coeff_mul]
    apply Finset.dvd_sum
    intro p hp
    have hp' : p.1 + p.2 = b := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    exact Dvd.dvd.mul_left (dvd_trans (pow_dvd_pow 2 (by omega)) (hx p.2)) _

end OMA.B59210

open OMA.S_mo_59210 OMA.B59210 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_59210.main := by
  intro k s hs
  classical
  obtain ⟨T, hT⟩ : ∃ T : ℤ[X] → Fin (k + 1) → ZMod (2 ^ (k + 1)),
      ∀ g i, T g i = (((g.coeff (i : ℕ)) * 2 ^ (i : ℕ) : ℤ) : ZMod (2 ^ (k + 1))) :=
    ⟨fun g i => (((g.coeff (i : ℕ)) * 2 ^ (i : ℕ) : ℤ) : ZMod (2 ^ (k + 1))), fun _ _ => rfl⟩
  have hTadd : ∀ g h, T (g + h) = T g + T h := by
    intro g h
    funext i
    rw [Pi.add_apply, hT, hT, hT, coeff_add]
    push_cast
    ring
  have hTzero : T 0 = 0 := by
    funext i
    rw [hT]
    simp
  have hTsum : ∀ (u : Finset ℤ[X]) (F : ℤ[X] → ℤ[X]),
      T (∑ j ∈ u, F j) = ∑ j ∈ u, T (F j) := by
    intro u F
    induction u using Finset.induction_on with
    | empty => simp [hTzero]
    | insert a u ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hTadd, ih]
  have hP : ∀ g ∈ I k, ∀ b : ℕ, (2 : ℤ) ^ (k - b) ∣ g.coeff b := fun g hg => coeff_dvd k g hg
  have hpow0 : ((2 : ZMod (2 ^ (k + 1))) ^ (k + 1)) = 0 := by
    exact_mod_cast ZMod.natCast_self (2 ^ (k + 1))
  have h2 : ∀ g ∈ I k, ∀ i, (2 : ZMod (2 ^ (k + 1))) * T g i = 0 := by
    intro g hg i
    rw [hT]
    obtain ⟨m, hm⟩ := hP g hg i
    have hi : (i : ℕ) ≤ k := Nat.lt_succ_iff.mp i.isLt
    have e : (2 : ℤ) * (g.coeff (i : ℕ) * 2 ^ (i : ℕ)) = (2 : ℤ) ^ (k + 1) * m := by
      rw [hm]
      have hpw : (2 : ℤ) ^ (k + 1) = 2 * (2 ^ (k - (i : ℕ)) * 2 ^ (i : ℕ)) := by
        rw [← pow_add, ← pow_succ']
        congr 1
        omega
      rw [hpw]
      ring
    have e2 : ((2 * (g.coeff (i : ℕ) * 2 ^ (i : ℕ)) : ℤ) : ZMod (2 ^ (k + 1))) = 0 := by
      rw [e]
      push_cast
      rw [hpow0, zero_mul]
    push_cast at e2 ⊢
    exact e2
  have hmul : ∀ g ∈ I k, ∀ (r : ℤ[X]) i,
      T (r * g) i = ((r.coeff 0 : ℤ) : ZMod (2 ^ (k + 1))) * T g i := by
    intro g hg r i
    have hi : (i : ℕ) ≤ k := Nat.lt_succ_iff.mp i.isLt
    rw [hT, hT]
    have hdvd : ((2 ^ (k + 1) : ℕ) : ℤ) ∣
        r.coeff 0 * (g.coeff (i : ℕ) * 2 ^ (i : ℕ)) - (r * g).coeff (i : ℕ) * 2 ^ (i : ℕ) := by
      rw [coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a c => r.coeff a * g.coeff c),
        Finset.sum_range_succ']
      simp only [Nat.sub_zero]
      have hre : r.coeff 0 * (g.coeff (i : ℕ) * 2 ^ (i : ℕ)) -
          (∑ a ∈ Finset.range (i : ℕ), r.coeff (a + 1) * g.coeff ((i : ℕ) - (a + 1)) +
            r.coeff 0 * g.coeff (i : ℕ)) * 2 ^ (i : ℕ) =
          -(∑ a ∈ Finset.range (i : ℕ),
            r.coeff (a + 1) * (g.coeff ((i : ℕ) - (a + 1)) * 2 ^ (i : ℕ))) := by
        rw [add_mul, Finset.sum_mul]
        simp only [mul_assoc]
        ring
      rw [hre, dvd_neg]
      apply Finset.dvd_sum
      intro a ha
      have ha' : a < (i : ℕ) := Finset.mem_range.mp ha
      apply Dvd.dvd.mul_left
      have hd := hP g hg ((i : ℕ) - (a + 1))
      push_cast
      calc (2 : ℤ) ^ (k + 1) ∣ 2 ^ (k - ((i : ℕ) - (a + 1))) * 2 ^ (i : ℕ) := by
            rw [← pow_add]
            exact pow_dvd_pow 2 (by omega)
        _ ∣ g.coeff ((i : ℕ) - (a + 1)) * 2 ^ (i : ℕ) := mul_dvd_mul_right hd _
    rw [← Int.cast_mul, ZMod.intCast_eq_intCast_iff_dvd_sub]
    exact hdvd
  have hodd : ∀ g ∈ I k, ∀ (r : ℤ[X]), T (r * g) = if Odd (r.coeff 0) then T g else 0 := by
    intro g hg r
    rcases Int.even_or_odd' (r.coeff 0) with ⟨q, hq | hq⟩
    · have hne : ¬ Odd (r.coeff 0) := by
        rw [hq]
        exact Int.not_odd_iff_even.mpr (even_two_mul q)
      rw [if_neg hne]
      funext i
      rw [hmul g hg r i, hq, Pi.zero_apply]
      push_cast
      calc ((2 : ZMod (2 ^ (k + 1))) * (q : ZMod (2 ^ (k + 1)))) * T g i
          = (q : ZMod (2 ^ (k + 1))) * (2 * T g i) := by ring
        _ = 0 := by rw [h2 g hg i, mul_zero]
    · have ho : Odd (r.coeff 0) := ⟨q, hq⟩
      rw [if_pos ho]
      funext i
      rw [hmul g hg r i, hq]
      push_cast
      calc ((2 : ZMod (2 ^ (k + 1))) * (q : ZMod (2 ^ (k + 1))) + 1) * T g i
          = (q : ZMod (2 ^ (k + 1))) * (2 * T g i) + T g i := by ring
        _ = T g i := by rw [h2 g hg i, mul_zero, zero_add]
  have hsI : ∀ j ∈ s, j ∈ I k := by
    intro j hj
    rw [← hs]
    exact Ideal.subset_span (Finset.mem_coe.mpr hj)
  have hgen : ∀ i : Fin (k + 1), C ((2 : ℤ) ^ (k - (i : ℕ))) * X ^ (i : ℕ) ∈ I k :=
    fun i => Ideal.subset_span ⟨i, rfl⟩
  have key : ∀ v : Fin (k + 1) → Bool, ∃ u ∈ s.powerset,
      ∑ j ∈ u, T j = fun i => if v i then (2 : ZMod (2 ^ (k + 1))) ^ k else 0 := by
    intro v
    have hmem : (∑ i : Fin (k + 1),
        if v i then C ((2 : ℤ) ^ (k - (i : ℕ))) * X ^ (i : ℕ) else 0) ∈ I k := by
      apply Ideal.sum_mem
      intro i _
      split_ifs
      · exact hgen i
      · exact Ideal.zero_mem _
    have hmem' := hmem
    rw [← hs] at hmem'
    obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.mp hmem'
    refine ⟨s.filter (fun j => Odd ((f j).coeff 0)),
      Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩
    have e1 : T (∑ j ∈ s, f j • j) =
        ∑ j ∈ s.filter (fun j => Odd ((f j).coeff 0)), T j := by
      rw [hTsum, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro j hj
      rw [smul_eq_mul, hodd j (hsI j hj)]
    rw [← e1, hf]
    funext i
    rw [hT]
    have hc : (∑ i' : Fin (k + 1),
        if v i' then C ((2 : ℤ) ^ (k - (i' : ℕ))) * X ^ (i' : ℕ) else 0).coeff (i : ℕ) =
        if v i then (2 : ℤ) ^ (k - (i : ℕ)) else 0 := by
      rw [finset_sum_coeff, Finset.sum_eq_single i]
      · split_ifs with h
        · rw [coeff_C_mul_X_pow, if_pos rfl]
        · simp
      · intro b _ hb
        split_ifs with h
        · rw [coeff_C_mul_X_pow, if_neg]
          intro hcon
          exact hb (Fin.ext hcon.symm)
        · simp
      · intro h
        exact absurd (Finset.mem_univ i) h
    rw [hc]
    have hi : (i : ℕ) ≤ k := Nat.lt_succ_iff.mp i.isLt
    split_ifs with h
    · have hpw : (2 : ℤ) ^ (k - (i : ℕ)) * 2 ^ (i : ℕ) = 2 ^ k := by
        rw [← pow_add]
        congr 1
        omega
      rw [hpw]
      push_cast
      rfl
    · simp
  choose Φ hΦ1 hΦ2 using key
  have hne : (2 : ZMod (2 ^ (k + 1))) ^ k ≠ 0 := by
    intro h0
    have h1 : ((2 ^ k : ℕ) : ZMod (2 ^ (k + 1))) = 0 := by exact_mod_cast h0
    rw [ZMod.natCast_eq_zero_iff] at h1
    have h3 := Nat.le_of_dvd (by positivity) h1
    have h4 : 2 ^ k < 2 ^ (k + 1) := Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self k)
    omega
  have hinj : Function.Injective Φ := by
    intro v v' hvv
    have h1 := hΦ2 v
    have h2' := hΦ2 v'
    rw [hvv] at h1
    have h3 := h1.symm.trans h2'
    funext i
    have h4 := congrFun h3 i
    cases hv : v i <;> cases hv' : v' i <;> simp [hv, hv', hne, hne.symm] at h4 ⊢
  have hcard := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin (k + 1) → Bool)))
    (t := s.powerset) Φ (fun v _ => hΦ1 v) hinj.injOn
  have hc2 : Fintype.card (Fin (k + 1) → Bool) = 2 ^ (k + 1) := by simp
  rw [Finset.card_univ, Finset.card_powerset, hc2] at hcard
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp hcard
