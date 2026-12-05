import FormalConjectures.Wikipedia.GoldbachConjecture
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

-- Reduction GoldbachConjecture.goldbach.R3 of Goldbach's conjecture
-- Credit: @AB6162

/-!
# Goldbach from a single 30% lower bound for the weighted count

For even `N`, let `T(N) = ∑_{x<N} Λ(x)Λ(N-x)` and let `bad(N)` be the part of this sum in
which `x` or `N-x` is not prime.  The prime-power contribution is bounded by
`bad(N) ≤ 2 log N * P(N)`, where `P(N)` is the sum of `Λ` over the proper prime powers.
Splitting the fibres of `q = p^k` at `p ≤ N^{1/3}` and using Chebyshev's `θ(x) ≤ log 4 · x`
gives `P(N) ≤ (N^{1/3}/2+1) log N + log 4 · √N`; the elementary bound `log N ≤ 2 N^{1/6}`
then yields `bad(N) ≤ (3/10)N` for `N > 50000`.

* `H1` is the single open input: `T(N) > (3/10)N` for every even `N > 50000`.  It is a weaker
  quantitative demand than the R2 route: the weighted prime count of R2 is a sub-sum of `T`,
  and R2's `H2` and `H3` were designed to give it a lower bound of `0.3N`.  Asymptotically,
  `T(N) = N * S(N) + O(N^{1-omega+eps})` is Theorem 1.1 of Gou-Wang-Xu (arXiv 2611.18825),
  conditional on GRH for Dirichlet L-functions and on the Ratios Conjecture `RC_D(omega_D)`.
  GRH is now a theorem (`DirichletLNonvanishingRightOfHalf`, Alpoge/Claude, Lean-verified; see
  the Waterloo page linked in `.agent_memory/SOURCES.md`); `RC_D(omega_D)` remains open.
* `H2` is the finite check up to `50000`, already proved by `GoldbachConjecture.goldbach.R2.H1`.
-/

namespace OMA.R_GoldbachConjecture_goldbach_R3

open Finset ArithmeticFunction
open scoped BigOperators

private noncomputable def Lam (n : ℕ) : ℝ := ArithmeticFunction.vonMangoldt n

private noncomputable def T (n : ℕ) : ℝ :=
  ∑ x ∈ Finset.Icc 1 (n - 1), Lam x * Lam (n - x)

private noncomputable def good (n : ℕ) : ℝ :=
  ∑ x ∈ (Finset.Icc 1 (n - 1)).filter (fun x => Nat.Prime x ∧ Nat.Prime (n - x)),
    Lam x * Lam (n - x)

private noncomputable def bad (n : ℕ) : ℝ :=
  ∑ x ∈ (Finset.Icc 1 (n - 1)).filter (fun x => ¬ (Nat.Prime x ∧ Nat.Prime (n - x))),
    Lam x * Lam (n - x)

private noncomputable def Q (n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter (fun q => IsPrimePow q ∧ ¬ Nat.Prime q)

private noncomputable def P (n : ℕ) : ℝ := ∑ q ∈ Q n, Lam q

private noncomputable def cbrt (n : ℕ) : ℕ := Nat.floor ((n : ℝ) ^ (1 / 3 : ℝ))

private noncomputable def Sbound (n : ℕ) : ℝ :=
  (cbrt n / 2 + 1 : ℕ) * Real.log n + Real.log 4 * (Nat.sqrt n : ℝ)

lemma T_eq_good_add_bad (n : ℕ) : T n = good n + bad n := by
  unfold T good bad
  rw [Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (n - 1))
    (fun x => Nat.Prime x ∧ Nat.Prime (n - x))
    (fun x => Lam x * Lam (n - x))]

lemma card_odd_le_half (x : ℕ) :
    ((Finset.Icc 2 x).filter (fun p => p = 2 ∨ p % 2 = 1)).card ≤ x / 2 + 1 := by
  have hsub : (Finset.Icc 2 x).filter (fun p => p = 2 ∨ p % 2 = 1) ⊆
      insert 2 ((Finset.Icc 1 (x / 2)).image (fun j => 2 * j + 1)) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_image] at hp ⊢
    rcases hp.2 with rfl | hodd
    · exact Or.inl rfl
    · right
      refine ⟨p / 2, ⟨by omega, by omega⟩, by omega⟩
  calc ((Finset.Icc 2 x).filter (fun p => p = 2 ∨ p % 2 = 1)).card
      ≤ (insert 2 ((Finset.Icc 1 (x / 2)).image (fun j => 2 * j + 1))).card :=
        Finset.card_le_card hsub
    _ ≤ ((Finset.Icc 1 (x / 2)).image (fun j => 2 * j + 1)).card + 1 :=
        Finset.card_insert_le (2 : ℕ) _
    _ ≤ (Finset.Icc 1 (x / 2)).card + 1 :=
        Nat.add_le_add_right Finset.card_image_le 1
    _ = x / 2 + 1 := by simp

lemma card_prime_le_half (x : ℕ) :
    ((Finset.Icc 2 x).filter Nat.Prime).card ≤ x / 2 + 1 := by
  refine (Finset.card_le_card ?_).trans (card_odd_le_half x)
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
  exact ⟨hp.1, hp.2.eq_two_or_odd⟩


lemma fiber_le (n p : ℕ) (hp : Nat.Prime p) (hp2 : p ^ 2 ≤ n) :
    (∑ m ∈ ((Finset.Icc 1 n).filter (fun q => IsPrimePow q ∧ ¬ Nat.Prime q)).filter
        (fun m => Nat.minFac m = p), Lam m) ≤
      ((Nat.log p n - 1 : ℕ) : ℝ) * Real.log p := by
  classical
  let M := (Finset.Icc 1 n).filter (fun q => IsPrimePow q ∧ ¬ Nat.Prime q)
  have hfib_sub : M.filter (fun m => Nat.minFac m = p) ⊆
      (Finset.Icc 2 (Nat.log p n)).image (fun k => p ^ k) := by
    intro m hm
    simp only [M, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image] at hm ⊢
    obtain ⟨⟨⟨_, hmn⟩, hpp, hnp⟩, hmf⟩ := hm
    obtain ⟨q, k, hq, hk, rfl⟩ := (isPrimePow_nat_iff _).mp hpp
    have hqmf : Nat.minFac (q ^ k) = q := by
      rw [Nat.pow_minFac (by omega), hq.minFac_eq]
    rw [hqmf] at hmf
    subst hmf
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have hk1 : k = 1 := by omega
      subst hk1
      simp only [pow_one] at hnp
      exact hnp hq
    have hkle : k ≤ Nat.log q n := Nat.le_log_of_pow_le hq.one_lt hmn
    exact ⟨k, ⟨hk2, hkle⟩, rfl⟩
  have hK2 : 2 ≤ Nat.log p n := Nat.le_log_of_pow_le hp.one_lt hp2
  calc (∑ m ∈ M.filter (fun m => Nat.minFac m = p), Lam m)
      ≤ ∑ m ∈ (Finset.Icc 2 (Nat.log p n)).image (fun k => p ^ k), Lam m :=
        Finset.sum_le_sum_of_subset_of_nonneg hfib_sub (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    _ ≤ ∑ k ∈ Finset.Icc 2 (Nat.log p n), Lam (p ^ k) :=
        Finset.sum_image_le_of_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    _ = ∑ _k ∈ Finset.Icc 2 (Nat.log p n), Real.log (p : ℝ) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        simp only [Finset.mem_Icc] at hk
        simp only [Lam]
        rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega),
          ArithmeticFunction.vonMangoldt_apply_prime hp]
    _ = ((Finset.Icc 2 (Nat.log p n)).card : ℝ) * Real.log (p : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = ((Nat.log p n - 1 : ℕ) : ℝ) * Real.log (p : ℝ) := by
        have hcard : (Finset.Icc 2 (Nat.log p n)).card = Nat.log p n - 1 := by
          rw [Nat.card_Icc]
          omega
        rw [hcard]

lemma bad_le (n : ℕ) (hn : 2 ≤ n) : bad n ≤ 2 * Real.log n * P n := by
  classical
  let bs := (Finset.Icc 1 (n - 1)).filter (fun x => ¬ (Nat.Prime x ∧ Nat.Prime (n - x)))
  have hbad : bad n = ∑ x ∈ bs, Lam x * Lam (n - x) := rfl
  let sP := bs.filter (fun x => Nat.Prime x)
  let sN := bs.filter (fun x => ¬ Nat.Prime x)
  have hsplit : (∑ x ∈ bs, Lam x * Lam (n - x)) =
      (∑ x ∈ sP, Lam x * Lam (n - x)) + (∑ x ∈ sN, Lam x * Lam (n - x)) :=
    (Finset.sum_filter_add_sum_filter_not bs (fun x => Nat.Prime x)
      (fun x => Lam x * Lam (n - x))).symm
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hnonprime : (∑ x ∈ sN, Lam x * Lam (n - x)) ≤ Real.log n * P n := by
    have hpt : (∑ x ∈ sN, Lam x * Lam (n - x)) ≤
        Real.log n * (∑ x ∈ sN, Lam x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x hx => ?_
      rw [Finset.mem_filter] at hx
      obtain ⟨hxbs, hxnp⟩ := hx
      rw [Finset.mem_filter] at hxbs
      obtain ⟨hxIcc, _⟩ := hxbs
      rw [Finset.mem_Icc] at hxIcc
      have hlog : Lam (n - x) ≤ Real.log n := by
        refine ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log ?_ ?_)
        · exact_mod_cast (by omega : 0 < n - x)
        · exact_mod_cast (by omega : n - x ≤ n)
      calc Lam x * Lam (n - x) ≤ Lam x * Real.log n :=
            mul_le_mul_of_nonneg_left hlog ArithmeticFunction.vonMangoldt_nonneg
        _ = Real.log n * Lam x := by ring
    have hsum_le : (∑ x ∈ sN, Lam x) ≤ P n := by
      have hsub : (sN.filter (fun x => Lam x ≠ 0)) ⊆ Q n := by
        intro x hx
        rw [Finset.mem_filter] at hx
        obtain ⟨hxN, hxlam⟩ := hx
        rw [Finset.mem_filter] at hxN
        obtain ⟨hxbs, hxnp⟩ := hxN
        rw [Finset.mem_filter] at hxbs
        obtain ⟨hxIcc, _⟩ := hxbs
        rw [Finset.mem_Icc] at hxIcc
        rw [Q, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨hxIcc.1, by omega⟩,
          ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hxlam, hxnp⟩
      have heq : (∑ x ∈ sN, Lam x) = ∑ x ∈ sN.filter (fun x => Lam x ≠ 0), Lam x := by
        rw [← Finset.sum_filter_add_sum_filter_not sN (fun x => Lam x ≠ 0)]
        have hz : (∑ x ∈ sN.filter (fun x => ¬ (Lam x ≠ 0)), Lam x) = 0 := by
          refine Finset.sum_eq_zero fun x hx => ?_
          rw [Finset.mem_filter] at hx
          simpa using hx.2
        rw [hz, add_zero]
      rw [heq]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    exact hpt.trans (mul_le_mul_of_nonneg_left hsum_le hlog_nn)
  have hprime : (∑ x ∈ sP, Lam x * Lam (n - x)) ≤ Real.log n * P n := by
    have hpt : (∑ x ∈ sP, Lam x * Lam (n - x)) ≤
        Real.log n * (∑ x ∈ sP, Lam (n - x)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x hx => ?_
      rw [Finset.mem_filter] at hx
      obtain ⟨hxbs, hxp⟩ := hx
      rw [Finset.mem_filter] at hxbs
      obtain ⟨hxIcc, _⟩ := hxbs
      rw [Finset.mem_Icc] at hxIcc
      have hle : Lam x ≤ Real.log n := by
        refine ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log ?_ ?_)
        · exact_mod_cast (by omega : 0 < x)
        · exact_mod_cast (by omega : x ≤ n)
      calc Lam x * Lam (n - x) ≤ Real.log n * Lam (n - x) :=
            mul_le_mul_of_nonneg_right hle ArithmeticFunction.vonMangoldt_nonneg
        _ = Real.log n * Lam (n - x) := rfl
    have hsum_le : (∑ x ∈ sP, Lam (n - x)) ≤ P n := by
      let t := (sP.filter (fun x => Lam (n - x) ≠ 0)).image (fun x => n - x)
      have hinj : Set.InjOn (fun x => n - x) ((sP.filter (fun x => Lam (n - x) ≠ 0)) : Set ℕ) := by
        intro a ha b hb hab
        rw [Finset.mem_coe, Finset.mem_filter] at ha hb
        obtain ⟨hasP, _⟩ := ha
        obtain ⟨hbsP, _⟩ := hb
        rw [Finset.mem_filter] at hasP hbsP
        obtain ⟨habs, _⟩ := hasP
        obtain ⟨hbbs, _⟩ := hbsP
        rw [Finset.mem_filter] at habs hbbs
        obtain ⟨haIcc, _⟩ := habs
        obtain ⟨hbIcc, _⟩ := hbbs
        rw [Finset.mem_Icc] at haIcc hbIcc
        change n - a = n - b at hab
        omega
      have hsub : t ⊆ Q n := by
        intro y hy
        dsimp only [t] at hy
        rw [Finset.mem_image] at hy
        obtain ⟨x, hx, rfl⟩ := hy
        rw [Finset.mem_filter] at hx
        obtain ⟨hxP, hxlam⟩ := hx
        rw [Finset.mem_filter] at hxP
        obtain ⟨hxbs, hxp⟩ := hxP
        rw [Finset.mem_filter] at hxbs
        obtain ⟨hxIcc, hbadp⟩ := hxbs
        rw [Finset.mem_Icc] at hxIcc
        have hnpx : ¬ Nat.Prime (n - x) := by
          intro h
          exact hbadp ⟨hxp, h⟩
        rw [Q, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨by omega, by omega⟩,
          ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hxlam, hnpx⟩
      have heq : (∑ x ∈ sP, Lam (n - x)) =
          ∑ x ∈ sP.filter (fun x => Lam (n - x) ≠ 0), Lam (n - x) := by
        rw [← Finset.sum_filter_add_sum_filter_not sP (fun x => Lam (n - x) ≠ 0)]
        have hz : (∑ x ∈ sP.filter (fun x => ¬ (Lam (n - x) ≠ 0)), Lam (n - x)) = 0 := by
          refine Finset.sum_eq_zero fun x hx => ?_
          rw [Finset.mem_filter] at hx
          simpa using hx.2
        rw [hz, add_zero]
      rw [heq]
      calc (∑ x ∈ sP.filter (fun x => Lam (n - x) ≠ 0), Lam (n - x))
          = ∑ y ∈ t, Lam y := by
              dsimp only [t]
              rw [Finset.sum_image]
              intro a ha b hb hab
              exact hinj ha hb hab
        _ ≤ P n := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    exact hpt.trans (mul_le_mul_of_nonneg_left hsum_le hlog_nn)
  rw [hbad, hsplit]
  calc (∑ x ∈ sP, Lam x * Lam (n - x)) + (∑ x ∈ sN, Lam x * Lam (n - x))
      ≤ Real.log n * P n + Real.log n * P n := add_le_add hprime hnonprime
    _ = 2 * Real.log n * P n := by ring

lemma P_le_Sbound (n : ℕ) (hn : 1 ≤ n) :
    P n ≤ Sbound n := by
  classical
  let M := (Finset.Icc 1 n).filter (fun q => IsPrimePow q ∧ ¬ Nat.Prime q)
  let B := (Finset.Icc 2 (Nat.sqrt n)).filter Nat.Prime
  have hP : P n = ∑ m ∈ M, Lam m := rfl
  have hmaps : ∀ m ∈ M, Nat.minFac m ∈ B := by
    intro m hm
    simp only [M, B, Finset.mem_filter, Finset.mem_Icc] at hm ⊢
    obtain ⟨⟨hm1, hmn⟩, hpp, hnp⟩ := hm
    obtain ⟨q, k, hq, hk, rfl⟩ := (isPrimePow_nat_iff _).mp hpp
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have hk1 : k = 1 := by omega
      subst hk1
      simp only [pow_one] at hnp
      exact hnp hq
    have hmf : Nat.minFac (q ^ k) = q := by
      rw [Nat.pow_minFac (by omega), hq.minFac_eq]
    rw [hmf]
    have hpsq : q * q ≤ n := by
      calc q * q = q ^ 2 := (sq q).symm
        _ ≤ q ^ k := Nat.pow_le_pow_right hq.pos hk2
        _ ≤ n := hmn
    have hple : q ≤ Nat.sqrt n := Nat.le_sqrt.mpr hpsq
    exact ⟨⟨hq.two_le, hple⟩, hq⟩
  rw [hP, ← Finset.sum_fiberwise_of_maps_to hmaps]
  have hsum_split :
      (∑ p ∈ B, ∑ m ∈ M.filter (fun m => Nat.minFac m = p), Lam m) =
      (∑ p ∈ B.filter (fun p => p ≤ cbrt n), ∑ m ∈ M.filter (fun m => Nat.minFac m = p), Lam m) +
      (∑ p ∈ B.filter (fun p => ¬ p ≤ cbrt n), ∑ m ∈ M.filter (fun m => Nat.minFac m = p), Lam m) := by
    exact (Finset.sum_filter_add_sum_filter_not B (fun p => p ≤ cbrt n)
      (fun p => ∑ m ∈ M.filter (fun m => Nat.minFac m = p), Lam m)).symm
  rw [hsum_split]
  have hB1 : (∑ p ∈ B.filter (fun p => p ≤ cbrt n),
      ∑ m ∈ M.filter (fun m => Nat.minFac m = p), Lam m) ≤
      (cbrt n / 2 + 1 : ℕ) * Real.log n := by
    have hcard : (B.filter (fun p => p ≤ cbrt n)).card ≤ cbrt n / 2 + 1 := by
      refine (Finset.card_le_card ?_).trans (card_prime_le_half (cbrt n))
      intro p hp
      rw [Finset.mem_filter] at hp ⊢
      obtain ⟨hpB, hp_le⟩ := hp
      rw [Finset.mem_filter] at hpB
      obtain ⟨hpIcc, hpprime⟩ := hpB
      rw [Finset.mem_Icc] at hpIcc ⊢
      exact ⟨⟨hpIcc.1, hp_le⟩, hpprime⟩
    calc (∑ p ∈ B.filter (fun p => p ≤ cbrt n),
        ∑ m ∈ M.filter (fun m => Nat.minFac m = p), Lam m)
        ≤ ∑ p ∈ B.filter (fun p => p ≤ cbrt n), Real.log n := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpB : p ∈ B := (Finset.mem_filter.mp hp).1
          have hp_le : p ≤ cbrt n := (Finset.mem_filter.mp hp).2
          rw [Finset.mem_filter] at hpB
          obtain ⟨hpIcc, hpprime⟩ := hpB
          rw [Finset.mem_Icc] at hpIcc
          have hp2 : p ^ 2 ≤ n := by
            calc p ^ 2 ≤ (Nat.sqrt n) ^ 2 := Nat.pow_le_pow_left hpIcc.2 2
              _ = Nat.sqrt n * Nat.sqrt n := by rw [pow_two]
              _ ≤ n := Nat.sqrt_le n
          have hfib := fiber_le n p hpprime hp2
          refine hfib.trans ?_
          have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpprime.one_le)
          have hK : ((Nat.log p n - 1 : ℕ) : ℝ) ≤ (Nat.log p n : ℝ) := by
            exact_mod_cast Nat.sub_le (Nat.log p n) 1
          refine (mul_le_mul_of_nonneg_right hK hlogp_nn).trans ?_
          have hpK : p ^ Nat.log p n ≤ n := Nat.pow_log_le_self p (by omega)
          calc (Nat.log p n : ℝ) * Real.log (p : ℝ) = Real.log ((p : ℝ) ^ Nat.log p n) := by
                rw [Real.log_pow]
            _ ≤ Real.log (n : ℝ) := by
                refine Real.log_le_log ?_ ?_
                · exact pow_pos (by exact_mod_cast hpprime.pos) _
                · exact_mod_cast hpK
      _ = (B.filter (fun p => p ≤ cbrt n)).card * Real.log n := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (cbrt n / 2 + 1 : ℕ) * Real.log n := by
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (Real.log_nonneg (by exact_mod_cast hn))
  have hB2 : (∑ p ∈ B.filter (fun p => ¬ p ≤ cbrt n),
      ∑ m ∈ M.filter (fun m => Nat.minFac m = p), Lam m) ≤ Real.log 4 * (Nat.sqrt n : ℝ) := by
    calc (∑ p ∈ B.filter (fun p => ¬ p ≤ cbrt n),
        ∑ m ∈ M.filter (fun m => Nat.minFac m = p), Lam m)
        ≤ ∑ p ∈ B.filter (fun p => ¬ p ≤ cbrt n), Real.log (p : ℝ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpB : p ∈ B := (Finset.mem_filter.mp hp).1
          have hp_gt : cbrt n < p := by
            have := (Finset.mem_filter.mp hp).2
            simpa using this
          rw [Finset.mem_filter] at hpB
          obtain ⟨hpIcc, hpprime⟩ := hpB
          rw [Finset.mem_Icc] at hpIcc
          have hp2 : p ^ 2 ≤ n := by
            calc p ^ 2 ≤ (Nat.sqrt n) ^ 2 := Nat.pow_le_pow_left hpIcc.2 2
              _ = Nat.sqrt n * Nat.sqrt n := by rw [pow_two]
              _ ≤ n := Nat.sqrt_le n
          have hK2 : 2 ≤ Nat.log p n := Nat.le_log_of_pow_le hpprime.one_lt hp2
          have hn_lt : n < p ^ 3 := by
            have hfloor : (cbrt n : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
              unfold cbrt
              exact Nat.floor_le (by positivity)
            have hnext : (n : ℝ) ^ (1 / 3 : ℝ) < (cbrt n : ℝ) + 1 := by
              unfold cbrt
              exact Nat.lt_floor_add_one _
            have hp_gt_real : (cbrt n : ℝ) + 1 ≤ (p : ℝ) := by
              exact_mod_cast Nat.succ_le_of_lt hp_gt
            have hbase : (n : ℝ) ^ (1 / 3 : ℝ) < (p : ℝ) := lt_of_lt_of_le hnext hp_gt_real
            have hcube : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = (n : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
              norm_num
            have hp3 : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) < (p : ℝ) ^ (3 : ℕ) :=
              pow_lt_pow_left₀ hbase (by positivity) (by norm_num)
            rw [hcube] at hp3
            exact_mod_cast hp3
          have hK3 : Nat.log p n < 3 := by
            rw [Nat.log_lt_iff_lt_pow hpprime.one_lt (by omega)]
            exact hn_lt
          have hKeq : Nat.log p n = 2 := by omega
          have hfib := fiber_le n p hpprime hp2
          rw [hKeq] at hfib
          simpa using hfib
      _ ≤ Chebyshev.theta (Nat.sqrt n) := by
          rw [Chebyshev.theta_eq_sum_primesLE_log]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
          · intro p hp
            rw [Finset.mem_filter] at hp
            obtain ⟨hpB, _⟩ := hp
            rw [Finset.mem_filter] at hpB
            obtain ⟨hpIcc, hpprime⟩ := hpB
            rw [Finset.mem_Icc] at hpIcc
            exact Nat.mem_primesLE.mpr ⟨hpIcc.2, hpprime⟩
          · intro p hp _
            exact Real.log_nonneg (by exact_mod_cast (Nat.Prime.one_le (Nat.prime_of_mem_primesLE hp)))
      _ ≤ Real.log 4 * (Nat.sqrt n : ℝ) :=
          Chebyshev.theta_le_log4_mul_x (by positivity)
  calc (∑ p ∈ B.filter (fun p => p ≤ cbrt n), ∑ m ∈ M.filter (fun m => Nat.minFac m = p), Lam m) +
        (∑ p ∈ B.filter (fun p => ¬ p ≤ cbrt n), ∑ m ∈ M.filter (fun m => Nat.minFac m = p), Lam m)
      ≤ (cbrt n / 2 + 1 : ℕ) * Real.log n + Real.log 4 * (Nat.sqrt n : ℝ) := add_le_add hB1 hB2
    _ = Sbound n := rfl

lemma log_four_le : Real.log 4 ≤ (3 : ℝ) / 2 := by
  rw [Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 4)]
  have h1 := Real.exp_one_gt_d9
  have h2 : (Real.exp ((3 : ℝ) / 2)) ^ 2 = Real.exp 3 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have h3 : Real.exp 3 = (Real.exp 1) ^ 3 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have h1c : (16 : ℝ) < (Real.exp 1) ^ 3 := by
    have hpow : (2.7 : ℝ) ^ 3 < (Real.exp 1) ^ 3 :=
      pow_lt_pow_left₀ (by linarith : (2.7 : ℝ) < Real.exp 1) (by norm_num) (by norm_num)
    norm_num at hpow ⊢
    linarith
  have hsq : (4 : ℝ) ^ 2 ≤ (Real.exp ((3 : ℝ) / 2)) ^ 2 := by
    rw [h2, h3]
    nlinarith [h1c]
  have hpos : 0 ≤ Real.exp ((3 : ℝ) / 2) := (Real.exp_pos _).le
  nlinarith [hsq, hpos]

lemma log_six_le : Real.log 6 ≤ 2 := by
  rw [Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 6)]
  have h1 := Real.exp_one_gt_d9
  have h2 : Real.exp 2 = (Real.exp 1) ^ 2 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [h2]
  nlinarith [h1, Real.exp_pos 1]

lemma log_le_two_rpow (n : ℕ) (hn : 50000 ≤ n) :
    Real.log (n : ℝ) ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / 6) := by
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  set u : ℝ := (n : ℝ) ^ ((1 : ℝ) / 6) with hu
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hnpos _
  have hu6 : u ^ 6 = (n : ℝ) := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hnpos.le]
    norm_num
  have hu_ge : 6 ≤ u := by
    by_contra hlt
    push Not at hlt
    have h6 : u ^ 6 < (6 : ℝ) ^ 6 := pow_lt_pow_left₀ hlt hu_pos.le (by norm_num)
    rw [hu6] at h6
    norm_num at h6
    have hnR : (50000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hlog_u : Real.log u ≤ u / 3 := by
    have hlog6 : Real.log 6 ≤ 2 := log_six_le
    have hsplit : Real.log u = Real.log 6 + Real.log (u / 6) := by
      have h6ne : (6 : ℝ) ≠ 0 := by norm_num
      have hune : u / 6 ≠ 0 := by positivity
      have := Real.log_mul h6ne hune
      rw [mul_div_cancel₀ u h6ne] at this
      exact this
    have hlog : Real.log (u / 6) ≤ u / 6 - 1 := Real.log_le_sub_one_of_pos (by positivity)
    linarith
  have hlog_n : Real.log (n : ℝ) = 6 * Real.log u := by
    rw [← hu6, Real.log_pow]
    norm_num
  rw [hlog_n]
  nlinarith

lemma bad_le_three_tenths (n : ℕ) (hn : 50000 < n) : bad n ≤ (3 : ℝ) / 10 * n := by
  have hn' : 50000 ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
  have hb := bad_le n hn2
  have hP := P_le_Sbound n hn1
  have hbP : bad n ≤ 2 * Real.log n * Sbound n := by
    refine hb.trans ?_
    exact mul_le_mul_of_nonneg_left hP (by positivity)
  set w : ℝ := (n : ℝ) ^ ((1 : ℝ) / 6) with hw
  have hw_pos : 0 < w := Real.rpow_pos_of_pos hnpos _
  have hw6 : w ^ 6 = (n : ℝ) := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul hnpos.le]
    norm_num
  have hw_ge : 6 ≤ w := by
    by_contra hlt
    push Not at hlt
    have h6 : w ^ 6 < (6 : ℝ) ^ 6 := pow_lt_pow_left₀ hlt hw_pos.le (by norm_num)
    rw [hw6] at h6
    norm_num at h6
    have hnR : (50000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn'
    linarith
  have hw2 : w ^ 2 = (n : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul hnpos.le]
    norm_num
  have hw3 : w ^ 3 = (n : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul hnpos.le]
    norm_num
  have hcbrt : ((cbrt n / 2 + 1 : ℕ) : ℝ) ≤ w ^ 2 / 2 + 1 := by
    have hfloor : (cbrt n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 3) := by
      unfold cbrt
      exact Nat.floor_le (by positivity)
    have hdiv : ((cbrt n / 2 : ℕ) : ℝ) ≤ (cbrt n : ℝ) / 2 := Nat.cast_div_le
    have hcast : ((cbrt n / 2 + 1 : ℕ) : ℝ) = ((cbrt n / 2 : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [hcast, hw2]
    linarith
  have hsqrt : (Nat.sqrt n : ℝ) ≤ w ^ 3 := by
    have hsq : ((Nat.sqrt n : ℝ)) ^ 2 ≤ (n : ℝ) := by
      have h := Nat.sqrt_le n
      have hcast : (Nat.sqrt n : ℝ) * (Nat.sqrt n : ℝ) ≤ (n : ℝ) := by exact_mod_cast h
      simpa [pow_two] using hcast
    have hsqrt_nn : 0 ≤ (Nat.sqrt n : ℝ) := by positivity
    have hsqrt_eq : ((Nat.sqrt n : ℝ) ^ 2) ^ ((1 : ℝ) / 2) = (Nat.sqrt n : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    have hsqrt_le : (Nat.sqrt n : ℝ) ≤ ((n : ℝ)) ^ ((1 : ℝ) / 2) := by
      rw [← hsqrt_eq]
      exact Real.rpow_le_rpow (by positivity) hsq (by norm_num)
    rw [hw3]
    exact hsqrt_le
  have hS : Sbound n ≤ (w ^ 2 / 2 + 1) * Real.log n + Real.log 4 * w ^ 3 := by
    unfold Sbound
    refine add_le_add ?_ ?_
    · exact mul_le_mul_of_nonneg_right hcbrt hlog_nn
    · exact mul_le_mul_of_nonneg_left hsqrt (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4))
  have hlogw : Real.log (n : ℝ) ≤ 2 * w := by
    simpa [hw] using log_le_two_rpow n hn'
  have hS2 : Sbound n ≤ (w ^ 2 / 2 + 1) * (2 * w) + Real.log 4 * w ^ 3 := by
    refine hS.trans ?_
    have hcoef : 0 ≤ w ^ 2 / 2 + 1 := by positivity
    have h1 : (w ^ 2 / 2 + 1) * Real.log n ≤ (w ^ 2 / 2 + 1) * (2 * w) :=
      mul_le_mul_of_nonneg_left hlogw hcoef
    linarith
  have hprod : 2 * Real.log n * Sbound n ≤
      (4 * w) * ((w ^ 2 / 2 + 1) * (2 * w) + Real.log 4 * w ^ 3) := by
    have hleft : 2 * Real.log n ≤ 4 * w := by linarith
    have hSnn : 0 ≤ Sbound n := by
      unfold Sbound
      exact add_nonneg (mul_nonneg (by positivity) hlog_nn)
        (mul_nonneg (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)) (by positivity))
    exact mul_le_mul hleft hS2 hSnn (by positivity)
  have hpoly : (4 * w) * ((w ^ 2 / 2 + 1) * (2 * w) + Real.log 4 * w ^ 3) ≤ (3 : ℝ) / 10 * w ^ 6 := by
    have hlog4 : Real.log 4 ≤ (3 : ℝ) / 2 := log_four_le
    have hw2ge : (36 : ℝ) ≤ w ^ 2 := by nlinarith [hw_ge, hw_pos]
    have hpoly2 : 10 * w ^ 4 + 8 * w ^ 2 ≤ (3 : ℝ) / 10 * w ^ 6 := by
      nlinarith [hw2ge, sq_nonneg (w ^ 2 - 36)]
    have hcoef : 4 * Real.log 4 ≤ 6 := by linarith
    nlinarith [hpoly2, hcoef, sq_nonneg w]
  have hmain : 2 * Real.log n * Sbound n ≤ (3 : ℝ) / 10 * n := by
    refine hprod.trans ?_
    refine hpoly.trans ?_
    rw [hw6]
  exact hbP.trans hmain


def H1 : Prop :=
  ∀ n : ℕ, 50000 < n → Even n → (3 : ℝ) / 10 * n < T n

def H2 : Prop :=
  ∀ n : ℕ, 2 < n → Even n → n ≤ 50000 →
    ∃ p q, Prime p ∧ Prime q ∧ n = p + q


theorem goldbach_of_count (n : ℕ) (hn : 50000 < n)
    (hT : (3 : ℝ) / 10 * n < T n) : ∃ p q, Prime p ∧ Prime q ∧ n = p + q := by
  have hbad : bad n ≤ (3 : ℝ) / 10 * n := bad_le_three_tenths n hn
  have hsplit := T_eq_good_add_bad n
  have hgood : 0 < good n := by linarith
  let s := (Finset.Icc 1 (n - 1)).filter (fun x => Nat.Prime x ∧ Nat.Prime (n - x))
  have hs : 0 < ∑ x ∈ s, Lam x * Lam (n - x) := hgood
  have hne : s.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.sum_empty] at hs
    exact lt_irrefl 0 hs
  obtain ⟨x, hx⟩ := hne
  rw [Finset.mem_filter] at hx
  obtain ⟨hxIcc, hxp, hxq⟩ := hx
  rw [Finset.mem_Icc] at hxIcc
  exact ⟨x, n - x, Nat.prime_iff.mp hxp, Nat.prime_iff.mp hxq, by omega⟩

theorem main : H1 → H2 → type_of% @GoldbachConjecture.goldbach := by
  intro h1 h2 n hn he
  by_cases hle : n ≤ 50000
  · exact h2 n hn he hle
  · have hbig : 50000 < n := by omega
    exact goldbach_of_count n hbig (h1 n hbig he)

end OMA.R_GoldbachConjecture_goldbach_R3
