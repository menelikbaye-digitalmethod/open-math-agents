import FormalConjectures.ErdosProblems.«454»
import Mathlib.NumberTheory.Chebyshev

/-!
Pomerance's supporting-line argument for the prime number graph (Theorem 2.1),
<https://math.dartmouth.edu/~carlp/PDF/paper19.pdf>.
Shortening of the exact proof originally credited to @Genbox.
-/

open Filter


private lemma eventually_mul_le_nth_prime (c : ℕ) :
    ∀ᶠ n in atTop, c * n ≤ n.nth Nat.Prime := by
  have hp : Tendsto (fun n : ℕ => (n.nth Nat.Prime : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop
  let K := Real.log 4 + 1
  filter_upwards [hp.eventually (Chebyshev.eventually_primeCounting_le (ε := 1) one_pos),
    (Real.tendsto_log_atTop.comp hp).eventually_ge_atTop (max 1 ((c : ℝ) * K))] with n hπ hlog
  simp only [Function.comp_apply] at hlog
  set p := n.nth Nat.Prime
  simp only [Nat.floor_natCast] at hπ
  have hcount : n ≤ p.primeCounting :=
    (Nat.primeCounting'_nth_eq n).ge.trans (Nat.monotone_primeCounting' (Nat.le_succ _))
  have hpos : 0 < Real.log p := zero_lt_one.trans_le ((le_max_left _ _).trans hlog)
  exact_mod_cast calc
    (c : ℝ) * n ≤ c * (K * p / Real.log p) := by grw [hcount, hπ]
    _ = ((c : ℝ) * K) * p / Real.log p := by ring
    _ ≤ p := (div_le_iff₀ hpos).2 <| by
      rw [mul_comm (p : ℝ)]
      exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hlog) (Nat.cast_nonneg _)

private lemma odd_nth_prime {n : ℕ} (hn : 0 < n) : Odd (n.nth Nat.Prime) :=
  (Nat.prime_nth_prime n).odd_of_ne_two (by have := Nat.add_two_le_nth_prime n; omega)

theorem OMA.solution : type_of% @Erdos454.erdos_454.variants.two_le_limsup := by
  have prime_eq : (Prime : ℕ → Prop) = Nat.Prime := funext fun _ => propext Nat.prime_iff.symm
  simp only [prime_eq]
  refine le_limsup_of_frequently_le' (frequently_atTop.mpr fun N => ?_)
  let M := max N 1
  let c := (M + 1).nth Nat.Prime + 1
  let g (n : ℕ) : ℤ := n.nth Nat.Prime - (c : ℤ) * ((n : ℤ) - M)
  have hg : Tendsto g atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ tendsto_natCast_atTop_atTop
    filter_upwards [eventually_mul_le_nth_prime (c + 1)] with n hn
    zify at hn
    dsimp [g]
    nlinarith only [hn, mul_nonneg (Int.natCast_nonneg c) (Int.natCast_nonneg M)]
  have ex : ∃ n, ∀ j, g n ≤ g j :=
    (Nat.cofinite_eq_atTop ▸ hg).exists_forall_le
  classical
  let n := Nat.find ex
  have hmin := Nat.find_spec ex
  have hfirst {j : ℕ} (hj : j < n) : g n < g j :=
    lt_of_le_of_ne (hmin j) fun h => Nat.find_min ex hj (fun k => h ▸ hmin k)
  have hneg : g n < 0 := (hmin (M + 1)).trans_lt (by simp [g, c])
  have hn : M < n := by
    by_contra! h
    have hle : (n : ℤ) ≤ M := by exact_mod_cast h
    have hmul := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg c) (sub_nonpos.mpr hle)
    exact hneg.not_ge (sub_nonneg.mpr (hmul.trans (Int.natCast_nonneg _)))
  have hn1 : 1 < n := (le_max_right _ _).trans_lt hn
  refine ⟨n, (le_max_left _ _).trans hn.le, ?_⟩
  have hgap : 2 * n.nth Nat.Prime + 2 ≤ Erdos454.f n := by
    simp only [Erdos454.f, if_neg hn1.not_ge, prime_eq]
    have : Nonempty {i : Fin n // 0 < (i : ℕ)} := ⟨⟨⟨1, hn1⟩, Nat.one_pos⟩⟩
    refine le_ciInf fun ⟨⟨j, hjn⟩, hj0⟩ => ?_
    change 0 < j at hj0
    have hleft := hfirst (show n - j < n by omega)
    have hright := hmin (n + j)
    dsimp [g] at hleft hright
    rw [Int.natCast_sub (by omega : j ≤ n)] at hleft
    have hmid : (2 : ℤ) * (n.nth Nat.Prime : ℤ) <
        ((n - j).nth Nat.Prime : ℤ) + ((n + j).nth Nat.Prime : ℤ) := by
      linarith only [hleft, hright]
    obtain ⟨d, hd⟩ :=
      (odd_nth_prime (show 0 < n + j by omega)).add_odd (odd_nth_prime (show 0 < n - j by omega))
    change 2 * n.nth Nat.Prime + 2 ≤ (n + j).nth Nat.Prime + (n - j).nth Nat.Prime
    omega
  exact_mod_cast (show 2 ≤ Erdos454.f n - 2 * n.nth Nat.Prime by omega)

