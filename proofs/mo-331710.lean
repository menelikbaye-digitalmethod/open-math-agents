import OMAStatements.S_mo_331710
import Mathlib

open Polynomial
open OMA.S_mo_331710

namespace OMA_mo_331710

/-- In `ℤ[X]`, a nonconstant monic polynomial has arbitrarily large prime divisors of its values. -/
private lemma exists_prime_dvd_eval (g : Polynomial ℤ) (hg_monic : g.Monic) (hdeg : 1 ≤ g.natDegree)
    (B : ℕ) : ∃ (p : ℕ) (m : ℤ), B < p ∧ Nat.Prime p ∧ (p : ℤ) ∣ g.eval m := by
  by_cases hc0 : g.coeff 0 = 0
  · obtain ⟨p, hpB, hp⟩ := Nat.exists_infinite_primes (B + 1)
    refine ⟨p, 0, by omega, hp, ?_⟩
    rw [← Polynomial.coeff_zero_eq_eval_zero, hc0]
    exact dvd_zero _
  · set c : ℤ := g.coeff 0
    have hc_ne : c ≠ 0 := hc0
    -- Write g = C c + X * g₁
    have hX : Polynomial.X ∣ g - Polynomial.C c := by
      rw [Polynomial.X_dvd_iff]
      simp [c]
    obtain ⟨g₁, hg₁⟩ := hX
    have hg_eq : ∀ x : ℤ, g.eval x = c + x * g₁.eval x := by
      intro x
      have := congrArg (fun q : Polynomial ℤ => q.eval x) hg₁
      simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul,
        Polynomial.eval_X] at this
      linarith
    -- For k = (B.factorial : ℤ) * n, g(k * c) = c * (1 + k * g₁(k * c)).
    -- Since g is monic of degree ≥ 1, |g(x)| → ∞, so for large n we have |1 + k * g₁(k * c)| ≥ 2.
    have hne_const : ∃ n : ℕ, 2 ≤ (1 + ((B.factorial : ℤ) * n) * g₁.eval ((B.factorial : ℤ) * n * c)).natAbs := by
      -- Since g is nonconstant over ℤ, g(x) takes each of {0, c, -c} at most finitely many times.
      let S : Finset ℤ := {0, c, -c}
      let roots : Finset ℤ := (g - Polynomial.C 0).roots.toFinset ∪
        (g - Polynomial.C c).roots.toFinset ∪ (g - Polynomial.C (-c)).roots.toFinset
      let step : ℤ := (B.factorial : ℤ) * c
      have hstep_ne : step ≠ 0 := mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero B) hc_ne
      have hinj : Function.Injective (fun n : ℕ => (n : ℤ) * step) := by
        intro a b hab
        exact Nat.cast_injective (mul_right_cancel₀ hstep_ne hab)
      have hinf : (Set.range (fun n : ℕ => (n : ℤ) * step)).Infinite :=
        Set.infinite_range_of_injective hinj
      obtain ⟨_, ⟨n, rfl⟩, hnotmem⟩ := hinf.exists_notMem_finset roots
      refine ⟨n, ?_⟩
      set k : ℤ := (B.factorial : ℤ) * n
      set q : ℤ := 1 + k * g₁.eval (k * c)
      have hkc : k * c = (n : ℤ) * step := by dsimp [k, step]; ring
      have hg_val : g.eval (k * c) = c * q := by
        rw [hg_eq (k * c)]
        dsimp [q]
        ring
      have hnot0 : q ≠ 0 := by
        intro hq0
        have hroot : g.eval ((n : ℤ) * step) = 0 := by rw [← hkc, hg_val, hq0, mul_zero]
        apply hnotmem
        rw [Finset.mem_union, Finset.mem_union]
        left; left
        rw [Multiset.mem_toFinset, Polynomial.mem_roots (by
          intro h0
          have h1 : (g - Polynomial.C 0).natDegree = g.natDegree := by simp
          rw [h0, Polynomial.natDegree_zero] at h1
          omega)]
        simp [Polynomial.IsRoot, hroot]
      have hnot1 : q ≠ 1 := by
        intro hq1
        have hroot : (g - Polynomial.C c).eval ((n : ℤ) * step) = 0 := by
          simp [← hkc, hg_val, hq1]
        apply hnotmem
        rw [Finset.mem_union, Finset.mem_union]
        left; right
        rw [Multiset.mem_toFinset, Polynomial.mem_roots (by
          intro h0
          have h1 : (g - Polynomial.C c).natDegree = g.natDegree := by
            rw [Polynomial.natDegree_sub_C]
          rw [h0, Polynomial.natDegree_zero] at h1
          omega)]
        exact hroot
      have hnotm1 : q ≠ -1 := by
        intro hqm1
        have hroot : (g - Polynomial.C (-c)).eval ((n : ℤ) * step) = 0 := by
          simp [← hkc, hg_val, hqm1]
        apply hnotmem
        rw [Finset.mem_union]
        right
        rw [Multiset.mem_toFinset, Polynomial.mem_roots (by
          intro h0
          have h1 : (g - Polynomial.C (-c)).natDegree = g.natDegree := by
            rw [Polynomial.natDegree_sub_C]
          rw [h0, Polynomial.natDegree_zero] at h1
          omega)]
        exact hroot
      omega
    obtain ⟨n, hn⟩ := hne_const
    set k : ℤ := (B.factorial : ℤ) * n
    set q : ℤ := 1 + k * g₁.eval (k * c)
    set p : ℕ := q.natAbs.minFac
    have hp : Nat.Prime p := Nat.minFac_prime (by omega)
    have hp_dvd_q : (p : ℤ) ∣ q := by
      have h1 : p ∣ q.natAbs := Nat.minFac_dvd q.natAbs
      exact Int.natCast_dvd.mpr h1
    have hpB : B < p := by
      by_contra hle
      push Not at hle
      have hp_dvd_fact : (p : ℤ) ∣ (B.factorial : ℤ) :=
        Int.natCast_dvd_natCast.mpr (Nat.dvd_factorial hp.pos hle)
      have hp_dvd_k : (p : ℤ) ∣ k := dvd_mul_of_dvd_left hp_dvd_fact _
      have hp_dvd_prod : (p : ℤ) ∣ k * g₁.eval (k * c) := dvd_mul_of_dvd_left hp_dvd_k _
      have hp_dvd_1 : (p : ℤ) ∣ 1 := by
        have : (1 : ℤ) = q - k * g₁.eval (k * c) := by dsimp [q]; ring
        rw [this]
        exact dvd_sub hp_dvd_q hp_dvd_prod
      have hp1 : p ∣ 1 := Int.natCast_dvd_natCast.mp hp_dvd_1
      exact hp.not_dvd_one hp1
    refine ⟨p, k * c, hpB, hp, ?_⟩
    have hg_val : g.eval (k * c) = c * q := by
      rw [hg_eq (k * c)]
      dsimp [q]
      ring
    rw [hg_val]
    exact dvd_mul_of_dvd_right hp_dvd_q c

/-- Clearing denominators of a polynomial over `ℚ` yields an integer polynomial. -/
private lemma exists_int_poly_mul (q : Polynomial ℚ) :
    ∃ (M : ℕ) (q' : Polynomial ℤ), 0 < M ∧
      q'.map (algebraMap ℤ ℚ) = Polynomial.C (M : ℚ) * q := by
  let denoms : Finset ℕ := q.support.image (fun i => (q.coeff i).den)
  let M : ℕ := ∏ d ∈ denoms, d
  have hM_pos : 0 < M := by
    refine Finset.prod_pos fun d hd => ?_
    rcases Finset.mem_image.mp hd with ⟨i, _, rfl⟩
    exact (q.coeff i).pos
  have hdiv : ∀ i : ℕ, ∃ z : ℤ, (z : ℚ) = (M : ℚ) * q.coeff i := by
    intro i
    by_cases hi : i ∈ q.support
    · have hden : (q.coeff i).den ∣ M :=
        Finset.dvd_prod_of_mem _ (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
      obtain ⟨k, hk⟩ := hden
      refine ⟨(q.coeff i).num * (k : ℤ), ?_⟩
      have hmul : (M : ℚ) * q.coeff i = ((q.coeff i).num : ℚ) * (k : ℚ) := by
        have hq : ((q.coeff i).den : ℚ) * q.coeff i = ((q.coeff i).num : ℚ) := by
          have := Rat.num_div_den (q.coeff i)
          have hden_ne : ((q.coeff i).den : ℚ) ≠ 0 := by exact_mod_cast (q.coeff i).pos.ne'
          calc ((q.coeff i).den : ℚ) * q.coeff i
              = ((q.coeff i).den : ℚ) * (((q.coeff i).num : ℚ) / ((q.coeff i).den : ℚ)) := by rw [this]
            _ = ((q.coeff i).num : ℚ) := mul_div_cancel₀ _ hden_ne
        rw [hk]
        push_cast
        calc ((q.coeff i).den : ℚ) * (k : ℚ) * q.coeff i
            = (k : ℚ) * (((q.coeff i).den : ℚ) * q.coeff i) := by ring
          _ = ((q.coeff i).num : ℚ) * (k : ℚ) := by rw [hq]; ring
      rw [hmul]
      push_cast
      rfl
    · rw [Polynomial.notMem_support_iff.mp hi, mul_zero]
      exact ⟨0, by simp⟩
  choose z hz using hdiv
  let q' : Polynomial ℤ := ∑ i ∈ q.support, Polynomial.monomial i (z i)
  refine ⟨M, q', hM_pos, ?_⟩
  ext i
  simp only [q', Polynomial.coeff_map, Polynomial.coeff_C_mul, Polynomial.finset_sum_coeff,
    Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  by_cases hi : i ∈ q.support
  · simp [hi, hz i]
  · simp [hi, Polynomial.notMem_support_iff.mp hi]

/-- Every element of a number field has a nonzero natural multiple that is integral over `ℤ`. -/
private lemma exists_pos_nat_mul_integral {K : Type} [Field K] [NumberField K] (x : K) :
    ∃ (c : ℕ), 0 < c ∧ IsIntegral ℤ ((c : K) * x) := by
  have hint : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
  obtain ⟨M, q', hM_pos, hq'⟩ := exists_int_poly_mul (minpoly ℚ x)
  have hM_ne : (M : ℚ) ≠ 0 := by exact_mod_cast hM_pos.ne'
  set d : ℕ := (minpoly ℚ x).natDegree
  have hq'_deg : q'.natDegree = d := by
    have h1 : (q'.map (algebraMap ℤ ℚ)).natDegree = q'.natDegree :=
      Polynomial.natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ ℚ) _
    rw [← h1, hq', Polynomial.natDegree_C_mul hM_ne]
  have hq'_lc : q'.coeff d = (M : ℤ) := by
    have h1 : ((q'.coeff d : ℤ) : ℚ) = (M : ℚ) := by
      have h2 := congrArg (fun p => p.coeff d) hq'
      simp only [Polynomial.coeff_map, Polynomial.coeff_C_mul, eq_intCast] at h2
      have hmon : (minpoly ℚ x).coeff d = 1 := (minpoly.monic hint).coeff_natDegree
      rw [hmon, mul_one] at h2
      exact h2
    exact_mod_cast h1
  -- The polynomial P(Y) = ∑ j ≤ d, q'.coeff j * M^(d - 1 - j) * Y^j (for j < d) + Y^d is monic
  -- and vanishes at M * x!
  let P : Polynomial ℤ :=
    Polynomial.X ^ d + ∑ j ∈ Finset.range d, Polynomial.C (q'.coeff j * (M : ℤ) ^ (d - 1 - j)) * Polynomial.X ^ j
  have hP_monic : P.Monic := by
    have hlt : (∑ j ∈ Finset.range d, Polynomial.C (q'.coeff j * (M : ℤ) ^ (d - 1 - j)) * Polynomial.X ^ j).degree <
        (Polynomial.X ^ d : Polynomial ℤ).degree := by
      rw [Polynomial.degree_X_pow, Polynomial.degree_lt_iff_coeff_zero]
      intro m hm
      rw [Polynomial.finsetSum_coeff]
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [Polynomial.coeff_C_mul_X_pow, if_neg (by have := Finset.mem_range.mp hj; omega)]
    exact (Polynomial.monic_X_pow d).add_of_left hlt
  have hP_eval : Polynomial.aeval ((M : K) * x) P = 0 := by
    have hroot : Polynomial.aeval x (minpoly ℚ x) = 0 := minpoly.aeval ℚ x
    have hq'_root : Polynomial.aeval x q' = 0 := by
      have hmap : Polynomial.aeval x (q'.map (algebraMap ℤ ℚ)) = Polynomial.aeval x q' := by
        rw [Polynomial.aeval_map_algebraMap]
      rw [← hmap, hq', map_mul, hroot, mul_zero]
    -- Show M^(d - 1) * aeval x q' = aeval (M * x) P
    have hd_pos : 0 < d := minpoly.natDegree_pos hint
    have hsum_q' : Polynomial.aeval x q' = ∑ j ∈ Finset.range (d + 1), (q'.coeff j : K) * x ^ j := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range' (f := algebraMap ℤ K) (n := d + 1)
        (by rw [hq'_deg]; omega)]
      simp
    have hmul_eq : (M : K) ^ (d - 1) * Polynomial.aeval x q' = Polynomial.aeval ((M : K) * x) P := by
      rw [hsum_q', Finset.sum_range_succ, mul_add, Finset.mul_sum]
      simp only [P, map_add, map_pow, Polynomial.aeval_X, map_sum, map_mul, Polynomial.aeval_C,
        eq_intCast, map_intCast, map_natCast]
      rw [add_comm]
      congr 1
      · rw [hq'_lc, mul_pow]
        have hpow : (M : K) ^ (d - 1) * (M : K) = (M : K) ^ d := by
          rw [← pow_succ, Nat.sub_add_cancel hd_pos]
        push_cast
        calc (M : K) ^ (d - 1) * ((M : K) * x ^ d)
            = ((M : K) ^ (d - 1) * (M : K)) * x ^ d := by ring
          _ = (M : K) ^ d * x ^ d := by rw [hpow]
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hjd : j < d := Finset.mem_range.mp hj
        rw [mul_pow]
        push_cast
        have hexp : d - 1 - j + j = d - 1 := by omega
        calc (M : K) ^ (d - 1) * ((q'.coeff j : K) * x ^ j)
            = (q'.coeff j : K) * (M : K) ^ (d - 1 - j + j) * x ^ j := by rw [hexp]; ring
          _ = (q'.coeff j : K) * (M : K) ^ (d - 1 - j) * ((M : K) ^ j * x ^ j) := by rw [pow_add]; ring
    rw [← hmul_eq, hq'_root, mul_zero]
  exact ⟨M, hM_pos, ⟨P, hP_monic, hP_eval⟩⟩

/-- Given a monic `f ∈ ℤ[X]` irreducible over `ℚ` and a bound `B`, there is a prime `p > B`
modulo which `f` has `f.natDegree` distinct roots in `ZMod p`. -/
private lemma exists_prime_splitting_poly (f : Polynomial ℤ) (hf_monic : f.Monic)
    (hf_irr : Irreducible (f.map (algebraMap ℤ ℚ))) (B : ℕ) :
    ∃ (p : ℕ), B < p ∧ Nat.Prime p ∧
      ∃ a : Fin f.natDegree → ZMod p, Function.Injective a ∧
        ∀ i, (f.map (Int.castRingHom (ZMod p))).eval (a i) = 0 := by
  classical
  set d : ℕ := f.natDegree
  let fQ : Polynomial ℚ := f.map (algebraMap ℤ ℚ)
  have hfQ_deg : fQ.natDegree = d :=
    Polynomial.natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ ℚ) f
  -- Splitting field L of fQ over ℚ
  let L := fQ.SplittingField
  haveI : NumberField L :=
    { to_charZero := inferInstance
      to_finiteDimensional := inferInstance }
  obtain ⟨β₀, hβ₀⟩ := Field.exists_primitive_element ℚ L
  obtain ⟨mβ, hmβ_pos, hβ_int⟩ := exists_pos_nat_mul_integral β₀
  let β : L := (mβ : L) * β₀
  have hβ_adjoin : IntermediateField.adjoin ℚ ({β} : Set L) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have hy : y ∈ IntermediateField.adjoin ℚ ({β₀} : Set L) := hβ₀.symm ▸ trivial
    have hβ₀_mem : β₀ ∈ IntermediateField.adjoin ℚ ({β} : Set L) := by
      have hβ_mem : β ∈ IntermediateField.adjoin ℚ ({β} : Set L) :=
        IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton β)
      have hm_mem : algebraMap ℚ L (mβ : ℚ)⁻¹ ∈ IntermediateField.adjoin ℚ ({β} : Set L) :=
        IntermediateField.algebraMap_mem _ (mβ : ℚ)⁻¹
      have heq : β₀ = algebraMap ℚ L (mβ : ℚ)⁻¹ * β := by
        dsimp [β]
        have hm_ne : (mβ : L) ≠ 0 := by exact_mod_cast hmβ_pos.ne'
        rw [← mul_assoc]
        have : algebraMap ℚ L (mβ : ℚ)⁻¹ * (mβ : L) = 1 := by
          rw [map_inv₀, map_natCast, inv_mul_cancel₀ hm_ne]
        rw [this, one_mul]
      rw [heq]
      exact mul_mem hm_mem hβ_mem
    exact (IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hβ₀_mem)) hy
  let g : Polynomial ℤ := minpoly ℤ β
  have hg_monic : g.Monic := minpoly.monic hβ_int
  have hg_map : g.map (algebraMap ℤ ℚ) = minpoly ℚ β :=
    (minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hβ_int).symm
  have hg_deg : 1 ≤ g.natDegree := by
    have h1 : g.natDegree = (minpoly ℚ β).natDegree := by
      rw [← hg_map, Polynomial.natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ ℚ)]
    rw [h1]
    exact minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral β)
  -- The d distinct roots of fQ in L
  have hsplits : (fQ.map (algebraMap ℚ L)).Splits := Polynomial.SplittingField.splits fQ
  have hsep : fQ.Separable := hf_irr.separable
  have hnodup : (fQ.map (algebraMap ℚ L)).roots.Nodup := Polynomial.nodup_roots hsep.map
  have hcard_roots : (fQ.map (algebraMap ℚ L)).roots.card = d := by
    rw [← Polynomial.Splits.natDegree_eq_card_roots hsplits,
      Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ L).injective, hfQ_deg]
  let rootsFinset : Finset L := (fQ.map (algebraMap ℚ L)).roots.toFinset
  have hroots_card : rootsFinset.card = d := by
    rw [Multiset.toFinset_card_of_nodup hnodup, hcard_roots]
  let rootEquiv : Fin d ≃ rootsFinset := (Fintype.equivFinOfCardEq (by simp [hroots_card])).symm
  let r : Fin d → L := fun i => (rootEquiv i).1
  have hr_inj : Function.Injective r := fun i j hij => rootEquiv.injective (Subtype.ext hij)
  have hr_root : ∀ i : Fin d, Polynomial.aeval (r i) f = 0 := by
    intro i
    have hmem : r i ∈ (fQ.map (algebraMap ℚ L)).roots :=
      Multiset.mem_toFinset.mp (rootEquiv i).2
    have hev : (fQ.map (algebraMap ℚ L)).eval (r i) = 0 :=
      (Polynomial.mem_roots (Polynomial.map_ne_zero hf_irr.ne_zero)).mp hmem
    have h1 : Polynomial.aeval (r i) (f.map (algebraMap ℤ ℚ)) = Polynomial.aeval (r i) f :=
      Polynomial.aeval_map_algebraMap ℚ (r i) f
    rw [← h1, Polynomial.aeval_def, ← Polynomial.eval_map]
    exact hev
  -- Write each r i = Hi(β) / Mi, then clear to a single M1
  have hr_poly : ∀ i : Fin d, ∃ (Mi : ℕ) (Hi : Polynomial ℤ), 0 < Mi ∧
      (Mi : L) * r i = Polynomial.aeval β Hi := by
    intro i
    have hy : r i ∈ (IntermediateField.adjoin ℚ ({β} : Set L)).toSubalgebra := hβ_adjoin.symm ▸ trivial
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic β),
      Algebra.adjoin_singleton_eq_range_aeval] at hy
    obtain ⟨q, hq⟩ := hy
    change Polynomial.aeval β q = r i at hq
    obtain ⟨Mi, Hi, hMi, hHi⟩ := exists_int_poly_mul q
    refine ⟨Mi, Hi, hMi, ?_⟩
    have h1 : Polynomial.aeval β (Hi.map (algebraMap ℤ ℚ)) = Polynomial.aeval β Hi :=
      Polynomial.aeval_map_algebraMap ℚ β Hi
    rw [← h1, hHi, map_mul, Polynomial.aeval_C, hq]
    simp
  choose Mi Hi hMi hHi using hr_poly
  let M1 : ℕ := ∏ i : Fin d, Mi i
  have hM1_pos : 0 < M1 := Finset.prod_pos fun i _ => hMi i
  let H : Fin d → Polynomial ℤ := fun i =>
    let qi : ℕ := M1 / Mi i
    Polynomial.C (qi : ℤ) * Hi i
  have hH_eq : ∀ i : Fin d, (M1 : L) * r i = Polynomial.aeval β (H i) := by
    intro i
    have hdvd : Mi i ∣ M1 := Finset.dvd_prod_of_mem Mi (Finset.mem_univ i)
    dsimp [H]
    rw [map_mul, Polynomial.aeval_C, ← hHi i, ← mul_assoc]
    congr 1
    have hq_eq : ((M1 : ℤ) / (Mi i : ℤ)) * (Mi i : ℤ) = (M1 : ℤ) :=
      Int.ediv_mul_cancel (Int.natCast_dvd_natCast.mpr hdvd)
    have hq_L := congrArg (Int.cast : ℤ → L) hq_eq
    rw [Int.cast_mul, Int.cast_natCast, Int.cast_natCast] at hq_L
    rw [eq_intCast]
    exact hq_L.symm
  -- For each i, P i is divisible by g in ℤ[X]
  let P : Fin d → Polynomial ℤ := fun i =>
    ∑ j ∈ Finset.range (d + 1), Polynomial.C (f.coeff j * (M1 : ℤ) ^ (d - j)) * (H i) ^ j
  have hP_dvd : ∀ i : Fin d, g ∣ P i := by
    intro i
    have hP_zero : Polynomial.aeval β (P i) = 0 := by
      have h1 : Polynomial.aeval β (P i) = (M1 : L) ^ d * Polynomial.aeval (r i) f := by
        conv_rhs =>
          rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range' (f := algebraMap ℤ L) (n := d + 1)
            (by omega)]
        rw [Finset.mul_sum]
        simp only [P, map_sum, map_mul, map_pow, Polynomial.aeval_C, eq_intCast, map_intCast,
          map_natCast]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [← hH_eq i, mul_pow]
        have hexp : d - j + j = d := by omega
        calc (f.coeff j : L) * (M1 : L) ^ (d - j) * ((M1 : L) ^ j * r i ^ j)
            = (M1 : L) ^ (d - j + j) * ((f.coeff j : L) * r i ^ j) := by rw [pow_add]; ring
          _ = (M1 : L) ^ d * ((f.coeff j : L) * r i ^ j) := by rw [hexp]
      rw [h1, hr_root i, mul_zero]
    -- Use g.map ℚ = minpoly ℚ β and Gauss/monicity to get g ∣ P i in ℤ[X]
    have hdvdQ : (minpoly ℚ β) ∣ (P i).map (algebraMap ℤ ℚ) := by
      refine minpoly.dvd ℚ β ?_
      rw [Polynomial.aeval_map_algebraMap]
      exact hP_zero
    rw [← hg_map] at hdvdQ
    have hrem : ((P i) %ₘ g).map (algebraMap ℤ ℚ) = 0 := by
      rw [Polynomial.map_modByMonic _ hg_monic]
      exact Polynomial.modByMonic_eq_zero_iff_dvd (hg_monic.map _) |>.mpr hdvdQ
    have hrem0 : (P i) %ₘ g = 0 :=
      Polynomial.map_injective (algebraMap ℤ ℚ) (FaithfulSMul.algebraMap_injective ℤ ℚ) (by simpa using hrem)
    exact (Polynomial.modByMonic_eq_zero_iff_dvd hg_monic).mp hrem0
  -- For each i ≠ j, U * g + V * (H i - H j) = C Mij in ℤ[X]
  have hcop_pair : ∀ i j : Fin d, i ≠ j → ∃ (Mij : ℕ) (U V : Polynomial ℤ), 0 < Mij ∧
      U * g + V * (H i - H j) = Polynomial.C (Mij : ℤ) := by
    intro i j hij
    have hne : Polynomial.aeval β (H i - H j) ≠ 0 := by
      rw [map_sub, ← hH_eq i, ← hH_eq j, ← mul_sub]
      exact mul_ne_zero (by exact_mod_cast hM1_pos.ne') (sub_ne_zero.mpr (fun h => hij (hr_inj h)))
    have hndvd : ¬ (minpoly ℚ β) ∣ ((H i - H j).map (algebraMap ℤ ℚ)) := by
      intro hdvd
      apply hne
      obtain ⟨q, hq⟩ := hdvd
      have h1 : Polynomial.aeval β ((H i - H j).map (algebraMap ℤ ℚ)) = Polynomial.aeval β (H i - H j) :=
        Polynomial.aeval_map_algebraMap ℚ β (H i - H j)
      rw [← h1, hq, map_mul, minpoly.aeval, zero_mul]
    have hcop : IsCoprime (minpoly ℚ β) ((H i - H j).map (algebraMap ℤ ℚ)) :=
      (minpoly.irreducible (Algebra.IsIntegral.isIntegral β)).coprime_iff_not_dvd.mpr hndvd
    obtain ⟨U₀, V₀, hUV⟩ := hcop
    obtain ⟨Mu, U₁, hMu, hU₁⟩ := exists_int_poly_mul U₀
    obtain ⟨Mv, V₁, hMv, hV₁⟩ := exists_int_poly_mul V₀
    refine ⟨Mu * Mv, Polynomial.C (Mv : ℤ) * U₁, Polynomial.C (Mu : ℤ) * V₁,
      Nat.mul_pos hMu hMv, ?_⟩
    apply Polynomial.map_injective (algebraMap ℤ ℚ) (FaithfulSMul.algebraMap_injective ℤ ℚ)
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hg_map, hU₁, hV₁]
    have h1 : Polynomial.C ((algebraMap ℤ ℚ) (Mv : ℤ)) * (Polynomial.C (Mu : ℚ) * U₀) * minpoly ℚ β +
        Polynomial.C ((algebraMap ℤ ℚ) (Mu : ℤ)) * (Polynomial.C (Mv : ℚ) * V₀) * Polynomial.map (algebraMap ℤ ℚ) (H i - H j) =
        Polynomial.C ((algebraMap ℤ ℚ) ((Mu * Mv : ℕ) : ℤ)) * (U₀ * minpoly ℚ β + V₀ * Polynomial.map (algebraMap ℤ ℚ) (H i - H j)) := by
      simp only [eq_intCast, Int.cast_natCast, Nat.cast_mul, map_mul]
      ring
    rw [h1, hUV, mul_one]
  have hMpair : ∃ M_pair : ℕ, ∀ i j : Fin d, i ≠ j → ∃ (Mij : ℕ) (U V : Polynomial ℤ),
      0 < Mij ∧ Mij ≤ M_pair ∧ U * g + V * (H i - H j) = Polynomial.C (Mij : ℤ) := by
    let pairs : Finset (Fin d × Fin d) := Finset.univ.filter fun p => p.1 ≠ p.2
    have hex : ∀ p : pairs, ∃ (Mij : ℕ) (U V : Polynomial ℤ), 0 < Mij ∧
        U * g + V * (H p.1.1 - H p.1.2) = Polynomial.C (Mij : ℤ) := fun p =>
      hcop_pair p.1.1 p.1.2 (Finset.mem_filter.mp p.2).2
    choose Mij U V hMij hUV using hex
    refine ⟨Finset.univ.sup Mij, fun i j hij => ?_⟩
    let p : pairs := ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩⟩
    exact ⟨Mij p, U p, V p, hMij p, Finset.le_sup (Finset.mem_univ p), hUV p⟩
  obtain ⟨M_pair, hM_pair⟩ := hMpair
  let B' : ℕ := max B (max M1 M_pair)
  obtain ⟨p, m, hpB', hp, hpgm⟩ := exists_prime_dvd_eval g hg_monic hg_deg B'
  haveI : Fact p.Prime := ⟨hp⟩
  have hpB : B < p := lt_of_le_of_lt (le_max_left _ _) hpB'
  have hp_M1 : M1 < p := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hpB'
  have hp_Mpair : M_pair < p := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hpB'
  have hM1_ne_p : (M1 : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hM1_pos hp_M1
  let a : Fin d → ZMod p := fun i => (M1 : ZMod p)⁻¹ * (((H i).eval m : ℤ) : ZMod p)
  have ha_inj : Function.Injective a := by
    intro i j hij
    by_contra hne
    obtain ⟨Mij, U, V, hMij_pos, hMij_le, hUV⟩ := hM_pair i j hne
    have hMij_ne : (Mij : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt hMij_pos (lt_of_le_of_lt hMij_le hp_Mpair)
    have hev := congrArg (fun q : Polynomial ℤ => ((q.eval m : ℤ) : ZMod p)) hUV
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
      Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_natCast] at hev
    have hgm0 : ((g.eval m : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hpgm
    have hHij : (((H i).eval m : ℤ) : ZMod p) = (((H j).eval m : ℤ) : ZMod p) :=
      mul_left_cancel₀ (inv_ne_zero hM1_ne_p) hij
    rw [hgm0, mul_zero, zero_add, hHij, sub_self, mul_zero] at hev
    exact hMij_ne hev.symm
  let fp : Polynomial (ZMod p) := f.map (Int.castRingHom (ZMod p))
  have hfp_deg : fp.natDegree = d := hf_monic.natDegree_map (Int.castRingHom (ZMod p))
  have ha_root : ∀ i : Fin d, fp.eval (a i) = 0 := by
    intro i
    obtain ⟨Q, hQ⟩ := hP_dvd i
    have hPm0 : (((P i).eval m : ℤ) : ZMod p) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd, hQ, Polynomial.eval_mul]
      exact dvd_mul_of_dvd_left hpgm _
    have hPm_eq : (((P i).eval m : ℤ) : ZMod p) = (M1 : ZMod p) ^ d * fp.eval (a i) := by
      conv_rhs => rw [Polynomial.eval_eq_sum_range' (n := d + 1) (by omega)]
      rw [Finset.mul_sum]
      simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
        fp, Polynomial.coeff_map, eq_intCast]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      dsimp [a]
      rw [mul_pow]
      have hpow : (M1 : ZMod p) ^ d * (M1 : ZMod p)⁻¹ ^ j = (M1 : ZMod p) ^ (d - j) := by
        have : (M1 : ZMod p) ^ d = (M1 : ZMod p) ^ (d - j) * (M1 : ZMod p) ^ j := by
          rw [← pow_add, Nat.sub_add_cancel hjd]
        rw [this, mul_assoc, ← mul_pow, mul_inv_cancel₀ hM1_ne_p, one_pow, mul_one]
      have hterm : (f.coeff j : ZMod p) * (M1 : ZMod p) ^ (d - j) * (((H i).eval m : ℤ) : ZMod p) ^ j =
          (M1 : ZMod p) ^ d * ((f.coeff j : ZMod p) * ((M1 : ZMod p)⁻¹ ^ j *
            (((H i).eval m : ℤ) : ZMod p) ^ j)) := by
        rw [← hpow]; ring
      simpa [Polynomial.eval_intCast, Polynomial.eval_natCast] using hterm
    rw [hPm_eq] at hPm0
    exact (mul_eq_zero.mp hPm0).resolve_left (pow_ne_zero d hM1_ne_p)
  exact ⟨p, hpB, hp, a, ha_inj, ha_root⟩

/-- For any number field `K` and any bound `B`, there exists a prime `p > B` that splits completely in `K`. -/
private lemma exists_splitsCompletely_gt (K : Type) [Field K] [NumberField K] (B : ℕ) :
    ∃ p : ℕ, B < p ∧ Nat.Prime p ∧ SplitsCompletely K p := by
  let d : ℕ := Module.finrank ℚ K
  -- Step 1: Primitive element α ∈ integralClosure ℤ K with ℚ(α) = K
  obtain ⟨α₀, hα₀⟩ := Field.exists_primitive_element ℚ K
  obtain ⟨mα, hmα_pos, hα_int⟩ := exists_pos_nat_mul_integral α₀
  let α : K := (mα : K) * α₀
  let αO : integralClosure ℤ K := ⟨α, hα_int⟩
  have hα_adjoin : IntermediateField.adjoin ℚ ({α} : Set K) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have hy : y ∈ IntermediateField.adjoin ℚ ({α₀} : Set K) := hα₀.symm ▸ trivial
    have hα₀_mem : α₀ ∈ IntermediateField.adjoin ℚ ({α} : Set K) := by
      have hα_mem : α ∈ IntermediateField.adjoin ℚ ({α} : Set K) :=
        IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton α)
      have hm_mem : algebraMap ℚ K (mα : ℚ)⁻¹ ∈ IntermediateField.adjoin ℚ ({α} : Set K) :=
        IntermediateField.algebraMap_mem _ (mα : ℚ)⁻¹
      have heq : α₀ = algebraMap ℚ K (mα : ℚ)⁻¹ * α := by
        dsimp [α]
        have hm_ne : (mα : K) ≠ 0 := by exact_mod_cast hmα_pos.ne'
        rw [← mul_assoc]
        have : algebraMap ℚ K (mα : ℚ)⁻¹ * (mα : K) = 1 := by
          rw [map_inv₀, map_natCast, inv_mul_cancel₀ hm_ne]
        rw [this, one_mul]
      rw [heq]
      exact mul_mem hm_mem hα_mem
    have hsub : IntermediateField.adjoin ℚ ({α₀} : Set K) ≤ IntermediateField.adjoin ℚ ({α} : Set K) :=
      IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hα₀_mem)
    exact hsub hy
  -- Minimal polynomial f ∈ ℤ[X] of α
  let f : Polynomial ℤ := minpoly ℤ α
  have hf_monic : f.Monic := minpoly.monic hα_int
  have hf_map : f.map (algebraMap ℤ ℚ) = minpoly ℚ α :=
    (minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hα_int).symm
  have hf_deg : f.natDegree = d := by
    have h1 : f.natDegree = (minpoly ℚ α).natDegree := by
      rw [← hf_map, Polynomial.natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ ℚ)]
    rw [h1, ← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral α), hα_adjoin]
    exact IntermediateField.topEquiv.toLinearEquiv.finrank_eq
  -- Step 2: M_idx > 0 such that ∀ y ∈ 𝒪_K, ∃ q : ℤ[X], M_idx * y = q(α)
  have hM_idx_ex : ∃ M_idx : ℕ, 0 < M_idx ∧ ∀ y : integralClosure ℤ K,
      ∃ q : Polynomial ℤ, (M_idx : K) * (y : K) = Polynomial.aeval α q := by
    have hpoly_K : ∀ y : K, ∃ q : Polynomial ℚ, Polynomial.aeval α q = y := by
      intro y
      have hy : y ∈ (IntermediateField.adjoin ℚ ({α} : Set K)).toSubalgebra := hα_adjoin.symm ▸ trivial
      rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic α),
        Algebra.adjoin_singleton_eq_range_aeval] at hy
      exact hy
    haveI : Module.Finite ℤ (integralClosure ℤ K) :=
      inferInstanceAs (Module.Finite ℤ (NumberField.RingOfIntegers K))
    obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := ℤ) (M := integralClosure ℤ K)
    have hgen : ∀ s : S, ∃ (Ms : ℕ) (qs : Polynomial ℤ), 0 < Ms ∧
        (Ms : K) * (s.1 : K) = Polynomial.aeval α qs := by
      intro s
      obtain ⟨q, hq⟩ := hpoly_K (s.1 : K)
      obtain ⟨Ms, qs, hMs, hqs⟩ := exists_int_poly_mul q
      refine ⟨Ms, qs, hMs, ?_⟩
      have h1 : Polynomial.aeval α (qs.map (algebraMap ℤ ℚ)) = Polynomial.aeval α qs :=
        Polynomial.aeval_map_algebraMap ℚ α qs
      rw [← h1, hqs, map_mul, Polynomial.aeval_C, hq]
      simp
    choose Ms qs hMs hqs using hgen
    let M_idx : ℕ := ∏ s : S, Ms s
    have hM_pos : 0 < M_idx := Finset.prod_pos fun s _ => hMs s
    refine ⟨M_idx, hM_pos, fun y => ?_⟩
    have hy_mem : y ∈ Submodule.span ℤ (S : Set (integralClosure ℤ K)) := hS.symm ▸ trivial
    refine Submodule.span_induction (hx := hy_mem) ?_ ?_ ?_ ?_
    · intro s hs
      let s' : S := ⟨s, hs⟩
      obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem Ms (Finset.mem_univ s')
      refine ⟨Polynomial.C (k : ℤ) * qs s', ?_⟩
      rw [map_mul, Polynomial.aeval_C, ← hqs s']
      have hM_eq : (M_idx : K) = (Ms s' : K) * (k : K) := by
        dsimp [M_idx]; exact_mod_cast hk
      rw [hM_eq, eq_intCast, Int.cast_natCast]
      ring
    · exact ⟨0, by simp⟩
    · rintro y₁ y₂ _ _ ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩
      exact ⟨q₁ + q₂, by simp [mul_add, hq₁, hq₂]⟩
    · rintro a y₁ _ ⟨q₁, hq₁⟩
      refine ⟨Polynomial.C a * q₁, ?_⟩
      change (M_idx : K) * (a • (y₁ : K)) = Polynomial.aeval α (Polynomial.C a * q₁)
      rw [zsmul_eq_mul, map_mul, Polynomial.aeval_C, eq_intCast, ← hq₁]
      ring
  obtain ⟨M_idx, hM_idx_pos, hM_idx⟩ := hM_idx_ex
  -- Step 3: Get a prime p > max B M_idx modulo which f has d distinct roots in ZMod p
  have hf_irr : Irreducible (f.map (algebraMap ℤ ℚ)) := by
    rw [hf_map]; exact minpoly.irreducible (Algebra.IsIntegral.isIntegral α)
  obtain ⟨p, hp_gt, hp, a₀, ha₀_inj, ha₀_root⟩ :=
    exists_prime_splitting_poly f hf_monic hf_irr (max B M_idx)
  haveI : Fact p.Prime := ⟨hp⟩
  have hpB : B < p := lt_of_le_of_lt (le_max_left _ _) hp_gt
  have hp_Midx : M_idx < p := lt_of_le_of_lt (le_max_right _ _) hp_gt
  have hMidx_ne_p : (M_idx : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hM_idx_pos hp_Midx
  let a : Fin d → ZMod p := fun i => a₀ (Fin.cast hf_deg.symm i)
  have ha_inj : Function.Injective a := fun i j hij =>
    (Fin.cast_injective hf_deg.symm) (ha₀_inj hij)
  let fp : Polynomial (ZMod p) := f.map (Int.castRingHom (ZMod p))
  have hfp_monic : fp.Monic := hf_monic.map _
  have hfp_deg : fp.natDegree = d := by
    rw [hf_monic.natDegree_map (Int.castRingHom (ZMod p)), hf_deg]
  have ha_root : ∀ i : Fin d, fp.eval (a i) = 0 := fun i => ha₀_root (Fin.cast hf_deg.symm i)
  -- Step 8: fp = ∏ i, (X - C (a i)), so any q ∈ (ZMod p)[X] vanishing on all a i is divisible by fp
  have hfp_dvd_of_roots : ∀ qp : Polynomial (ZMod p), (∀ i : Fin d, qp.eval (a i) = 0) → fp ∣ qp := by
    intro qp hqp
    have hprod_dvd_fp : (∏ i : Fin d, (Polynomial.X - Polynomial.C (a i))) ∣ fp := by
      refine Finset.prod_dvd_of_coprime ?_ fun i _ => Polynomial.dvd_iff_isRoot.mpr (ha_root i)
      intro i _ j _ hij
      exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (IsUnit.mk0 _ (sub_ne_zero.mpr (fun h => hij (ha_inj h))))
    have hprod_monic : (∏ i : Fin d, (Polynomial.X - Polynomial.C (a i))).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C (a i)
    have hprod_deg : (∏ i : Fin d, (Polynomial.X - Polynomial.C (a i))).natDegree = d := by
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C _)]
      simp
    have hfp_eq : fp = ∏ i : Fin d, (Polynomial.X - Polynomial.C (a i)) := by
      obtain ⟨u, hu⟩ := hprod_dvd_fp
      have hu_ne : u ≠ 0 := fun h => by
        rw [h, mul_zero] at hu
        exact hfp_monic.ne_zero hu
      have hu_deg : u.natDegree = 0 := by
        have hdeg_eq := congrArg Polynomial.natDegree hu
        rw [hfp_deg, Polynomial.natDegree_mul hprod_monic.ne_zero hu_ne, hprod_deg] at hdeg_eq
        omega
      have hu_lc : u.leadingCoeff = 1 := by
        have hlc := congrArg Polynomial.leadingCoeff hu
        rw [hfp_monic.leadingCoeff, Polynomial.leadingCoeff_mul, hprod_monic.leadingCoeff, one_mul] at hlc
        exact hlc.symm
      have hu1 : u = 1 := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hu_deg]
        have : u.coeff 0 = 1 := by simpa [Polynomial.leadingCoeff, hu_deg] using hu_lc
        simp [this]
      rw [hu, hu1, mul_one]
    rw [hfp_eq]
    refine Finset.prod_dvd_of_coprime ?_ fun i _ => Polynomial.dvd_iff_isRoot.mpr (hqp i)
    intro i _ j _ hij
    exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (IsUnit.mk0 _ (sub_ne_zero.mpr (fun h => hij (ha_inj h))))
  -- Helper: if aeval α q = 0 for q ∈ ℤ[X], then f ∣ q in ℤ[X]
  have hf_dvd_of_aeval : ∀ q : Polynomial ℤ, Polynomial.aeval α q = 0 → f ∣ q := by
    intro q hq
    have hdvdQ : (minpoly ℚ α) ∣ q.map (algebraMap ℤ ℚ) := by
      refine minpoly.dvd ℚ α ?_
      rw [Polynomial.aeval_map_algebraMap]
      exact hq
    rw [← hf_map] at hdvdQ
    have hrem : (q %ₘ f).map (algebraMap ℤ ℚ) = 0 := by
      rw [Polynomial.map_modByMonic _ hf_monic]
      exact (Polynomial.modByMonic_eq_zero_iff_dvd (hf_monic.map _)).mpr hdvdQ
    have hrem0 : q %ₘ f = 0 :=
      Polynomial.map_injective (algebraMap ℤ ℚ) (FaithfulSMul.algebraMap_injective ℤ ℚ) (by simpa using hrem)
    exact (Polynomial.modByMonic_eq_zero_iff_dvd hf_monic).mp hrem0
  -- Step 9: Build the surjective ring hom ψ : 𝒪_K →+* (Fin d → ZMod p) with ker ψ = Ideal.span {p}
  have hψ_well : ∀ (y : integralClosure ℤ K) (q₁ q₂ : Polynomial ℤ),
      (M_idx : K) * (y : K) = Polynomial.aeval α q₁ →
      (M_idx : K) * (y : K) = Polynomial.aeval α q₂ →
      ∀ i : Fin d, (q₁.map (Int.castRingHom (ZMod p))).eval (a i) =
        (q₂.map (Int.castRingHom (ZMod p))).eval (a i) := by
    intro y q₁ q₂ h1 h2 i
    have hdiff : Polynomial.aeval α (q₁ - q₂) = 0 := by rw [map_sub, ← h1, ← h2, sub_self]
    obtain ⟨s, hs⟩ := hf_dvd_of_aeval (q₁ - q₂) hdiff
    have hev := congrArg (fun r : Polynomial ℤ => (r.map (Int.castRingHom (ZMod p))).eval (a i)) hs
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.eval_sub, Polynomial.eval_mul] at hev
    change (q₁.map (Int.castRingHom (ZMod p))).eval (a i) -
      (q₂.map (Int.castRingHom (ZMod p))).eval (a i) = fp.eval (a i) * _ at hev
    rw [ha_root i, zero_mul] at hev
    exact sub_eq_zero.mp hev
  let ψFun : integralClosure ℤ K → (Fin d → ZMod p) := fun y i =>
    (M_idx : ZMod p)⁻¹ * (((hM_idx y).choose.map (Int.castRingHom (ZMod p))).eval (a i))
  have hψ_eq : ∀ (y : integralClosure ℤ K) (q : Polynomial ℤ),
      (M_idx : K) * (y : K) = Polynomial.aeval α q →
      ∀ i : Fin d, ψFun y i = (M_idx : ZMod p)⁻¹ * ((q.map (Int.castRingHom (ZMod p))).eval (a i)) := by
    intro y q hq i
    dsimp [ψFun]
    rw [hψ_well y (hM_idx y).choose q (hM_idx y).choose_spec hq i]
  let ψ : integralClosure ℤ K →+* (Fin d → ZMod p) :=
    { toFun := ψFun
      map_one' := by
        ext i
        rw [hψ_eq 1 (Polynomial.C (M_idx : ℤ)) (by simp)]
        simp [inv_mul_cancel₀ hMidx_ne_p]
      map_mul' := by
        intro x y
        ext i
        obtain ⟨qx, hqx⟩ := hM_idx x
        obtain ⟨qy, hqy⟩ := hM_idx y
        obtain ⟨qxy, hqxy⟩ := hM_idx (x * y)
        have hmul : (M_idx : K) * ((M_idx : K) * ((x * y : integralClosure ℤ K) : K)) =
            Polynomial.aeval α (qx * qy) := by
          rw [map_mul, ← hqx, ← hqy]
          push_cast
          ring
        have hmul2 : (M_idx : K) * ((M_idx : K) * ((x * y : integralClosure ℤ K) : K)) =
            Polynomial.aeval α (Polynomial.C (M_idx : ℤ) * qxy) := by
          rw [map_mul, Polynomial.aeval_C, ← hqxy]
          simp
        have hdiff : Polynomial.aeval α (qx * qy - Polynomial.C (M_idx : ℤ) * qxy) = 0 := by
          rw [map_sub, ← hmul, ← hmul2, sub_self]
        obtain ⟨s, hs⟩ := hf_dvd_of_aeval _ hdiff
        have hev := congrArg (fun r : Polynomial ℤ => (r.map (Int.castRingHom (ZMod p))).eval (a i)) hs
        simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_natCast,
          Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_natCast,
          map_natCast] at hev
        change (qx.map _).eval (a i) * (qy.map _).eval (a i) - (M_idx : ZMod p) * (qxy.map _).eval (a i) =
          fp.eval (a i) * _ at hev
        rw [ha_root i, zero_mul] at hev
        have heq := sub_eq_zero.mp hev
        simp only [Pi.mul_apply]
        rw [hψ_eq x qx hqx i, hψ_eq y qy hqy i, hψ_eq (x * y) qxy hqxy i]
        calc (M_idx : ZMod p)⁻¹ * (qxy.map (Int.castRingHom (ZMod p))).eval (a i)
            = (M_idx : ZMod p)⁻¹ * (((M_idx : ZMod p)⁻¹ * (M_idx : ZMod p)) * (qxy.map (Int.castRingHom (ZMod p))).eval (a i)) := by
              rw [inv_mul_cancel₀ hMidx_ne_p, one_mul]
          _ = (M_idx : ZMod p)⁻¹ * ((M_idx : ZMod p)⁻¹ * ((M_idx : ZMod p) * (qxy.map (Int.castRingHom (ZMod p))).eval (a i))) := by
              ring
          _ = (M_idx : ZMod p)⁻¹ * ((M_idx : ZMod p)⁻¹ * ((qx.map _).eval (a i) * (qy.map _).eval (a i))) := by
              rw [← heq]
          _ = ((M_idx : ZMod p)⁻¹ * (qx.map _).eval (a i)) * ((M_idx : ZMod p)⁻¹ * (qy.map _).eval (a i)) := by
              ring
      map_zero' := by
        ext i
        rw [hψ_eq 0 0 (by simp)]
        simp
      map_add' := by
        intro x y
        ext i
        obtain ⟨qx, hqx⟩ := hM_idx x
        obtain ⟨qy, hqy⟩ := hM_idx y
        simp only [Pi.add_apply]
        rw [hψ_eq (x + y) (qx + qy) (by simp [mul_add, hqx, hqy]) i, hψ_eq x qx hqx i, hψ_eq y qy hqy i]
        simp only [Polynomial.map_add, Polynomial.eval_add]
        ring }
  have hψ_surj : Function.Surjective ψ := by
    intro v
    -- Build Lagrange interpolation polynomial in (ZMod p)[X], then lift to ℤ[X]
    let Lp : Polynomial (ZMod p) :=
      ∑ j : Fin d, Polynomial.C (v j) *
        ∏ i ∈ Finset.univ.erase j,
          Polynomial.C ((a j - a i)⁻¹) * (Polynomial.X - Polynomial.C (a i))
    let q : Polynomial ℤ :=
      ∑ k ∈ Finset.range (Lp.natDegree + 1), Polynomial.C ((Lp.coeff k).val : ℤ) * Polynomial.X ^ k
    have hq_map : q.map (Int.castRingHom (ZMod p)) = Lp := by
      ext k
      simp only [q, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_pow, Polynomial.map_X, Polynomial.finsetSum_coeff,
        Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_ite_eq]
      by_cases hk : k < Lp.natDegree + 1
      · simp [hk]
      · simp [hk, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : Lp.natDegree < k)]
    have hq_eval : ∀ i : Fin d, (q.map (Int.castRingHom (ZMod p))).eval (a i) = v i := by
      intro i
      rw [hq_map]
      simp only [Lp, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X]
      rw [Finset.sum_eq_single i]
      · have hprod1 : ∏ k ∈ Finset.univ.erase i, (a i - a k)⁻¹ * (a i - a k) = 1 :=
          Finset.prod_eq_one fun k hk =>
            inv_mul_cancel₀ (sub_ne_zero.mpr (fun h => (Finset.mem_erase.mp hk).1 (ha_inj h.symm)))
        rw [hprod1, mul_one]
      · intro j _ hji
        have hprod0 : ∏ k ∈ Finset.univ.erase j, (a j - a k)⁻¹ * (a i - a k) = 0 :=
          Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji.symm, Finset.mem_univ i⟩) (by simp)
        rw [hprod0, mul_zero]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    let y : integralClosure ℤ K := Polynomial.aeval αO q
    refine ⟨y, ?_⟩
    ext i
    have hy_eq : (M_idx : K) * (y : K) = Polynomial.aeval α (Polynomial.C (M_idx : ℤ) * q) := by
      have hy_val : (y : K) = Polynomial.aeval α q := by
        change (integralClosure ℤ K).val (Polynomial.aeval αO q) = Polynomial.aeval α q
        rw [← Polynomial.aeval_algHom_apply (integralClosure ℤ K).val αO q]
        rfl
      rw [hy_val, map_mul, Polynomial.aeval_C]
      simp
    change ψFun y i = v i
    rw [hψ_eq y (Polynomial.C (M_idx : ℤ) * q) hy_eq i]
    simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_natCast,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_natCast, map_natCast, hq_eval i]
    rw [← mul_assoc, inv_mul_cancel₀ hMidx_ne_p, one_mul]
  have hψ_ker : RingHom.ker ψ = Ideal.span ({(p : integralClosure ℤ K)} : Set (integralClosure ℤ K)) := by
    apply le_antisymm
    · intro y hy
      rw [RingHom.mem_ker] at hy
      obtain ⟨q, hq⟩ := hM_idx y
      have hq_roots : ∀ i : Fin d, (q.map (Int.castRingHom (ZMod p))).eval (a i) = 0 := by
        intro i
        have h0 : ψ y i = 0 := congrFun hy i
        change ψFun y i = 0 at h0
        rw [hψ_eq y q hq i] at h0
        exact (mul_eq_zero.mp h0).resolve_left (inv_ne_zero hMidx_ne_p)
      obtain ⟨sp, hsp⟩ := hfp_dvd_of_roots _ hq_roots
      -- Lift sp to s ∈ ℤ[X], then q - f * s has all coeffs divisible by p, so q = f * s + p * t
      let s : Polynomial ℤ :=
        ∑ k ∈ Finset.range (sp.natDegree + 1), Polynomial.C ((sp.coeff k).val : ℤ) * Polynomial.X ^ k
      have hs_map : s.map (Int.castRingHom (ZMod p)) = sp := by
        ext k
        simp only [s, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
          Polynomial.map_pow, Polynomial.map_X, Polynomial.finsetSum_coeff,
          Polynomial.coeff_C_mul_X_pow]
        rw [Finset.sum_ite_eq]
        by_cases hk : k < sp.natDegree + 1
        · simp [hk]
        · simp [hk, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : sp.natDegree < k)]
      have hrem_zero : (q - f * s).map (Int.castRingHom (ZMod p)) = 0 := by
        rw [Polynomial.map_sub, Polynomial.map_mul, hs_map]
        change q.map (Int.castRingHom (ZMod p)) - fp * sp = 0
        rw [hsp, sub_self]
      have hdiv_p : ∀ k : ℕ, (p : ℤ) ∣ (q - f * s).coeff k := by
        intro k
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        have := congrArg (fun r => r.coeff k) hrem_zero
        rw [Polynomial.coeff_map, Polynomial.coeff_zero] at this
        exact this
      let t : Polynomial ℤ :=
        ∑ k ∈ Finset.range ((q - f * s).natDegree + 1),
          Polynomial.C (((q - f * s).coeff k) / (p : ℤ)) * Polynomial.X ^ k
      have hq_fs_pt : q - f * s = Polynomial.C (p : ℤ) * t := by
        ext k
        rw [Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
        simp_rw [Polynomial.coeff_C_mul_X_pow]
        rw [Finset.sum_ite_eq]
        by_cases hk : k < (q - f * s).natDegree + 1
        · simp only [Finset.mem_range, hk, ↓reduceIte]
          exact (Int.mul_ediv_cancel' (hdiv_p k)).symm
        · simp only [Finset.mem_range, hk, ↓reduceIte, mul_zero]
          exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      -- Evaluate at α: M_idx * y = p * aeval αO t in 𝒪_K
      have hMy : (M_idx : integralClosure ℤ K) * y = (p : integralClosure ℤ K) * Polynomial.aeval αO t := by
        apply Subtype.ext
        have h1 : ((Polynomial.aeval αO t : integralClosure ℤ K) : K) = Polynomial.aeval α t := by
          change (integralClosure ℤ K).val (Polynomial.aeval αO t) = Polynomial.aeval α t
          rw [← Polynomial.aeval_algHom_apply (integralClosure ℤ K).val αO t]; rfl
        change (integralClosure ℤ K).val ((M_idx : integralClosure ℤ K) * y) =
          (integralClosure ℤ K).val ((p : integralClosure ℤ K) * Polynomial.aeval αO t)
        rw [map_mul, map_mul, map_natCast, map_natCast]
        change (M_idx : K) * (y : K) = (p : K) * ((Polynomial.aeval αO t : integralClosure ℤ K) : K)
        rw [h1, hq]
        have h2 := congrArg (Polynomial.aeval α) hq_fs_pt
        simp only [map_sub, map_mul, Polynomial.aeval_C] at h2
        rw [eq_intCast, Int.cast_natCast] at h2
        have hf0 : Polynomial.aeval α f = 0 := minpoly.aeval ℤ α
        rw [hf0, zero_mul, sub_zero] at h2
        exact h2
      -- Since Nat.Coprime M_idx p, y ∈ Ideal.span {p}
      have hcop : Nat.Coprime M_idx p :=
        (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hM_idx_pos hp_Midx)).symm
      have hbez : (M_idx : ℤ) * Nat.gcdA M_idx p + (p : ℤ) * Nat.gcdB M_idx p = 1 := by
        have := Nat.gcd_eq_gcd_ab M_idx p
        rw [hcop.gcd_eq_one] at this
        simpa using this.symm
      have hy_eq : y = (p : integralClosure ℤ K) *
          ((Nat.gcdA M_idx p : integralClosure ℤ K) * Polynomial.aeval αO t +
           (Nat.gcdB M_idx p : integralClosure ℤ K) * y) := by
        have hbezO : ((M_idx : integralClosure ℤ K) * (Nat.gcdA M_idx p : integralClosure ℤ K) +
            (p : integralClosure ℤ K) * (Nat.gcdB M_idx p : integralClosure ℤ K)) = 1 := by
          exact_mod_cast hbez
        calc y = 1 * y := (one_mul y).symm
          _ = ((M_idx : integralClosure ℤ K) * (Nat.gcdA M_idx p : integralClosure ℤ K) +
              (p : integralClosure ℤ K) * (Nat.gcdB M_idx p : integralClosure ℤ K)) * y := by
              rw [hbezO]
          _ = (Nat.gcdA M_idx p : integralClosure ℤ K) * ((M_idx : integralClosure ℤ K) * y) +
              (p : integralClosure ℤ K) * ((Nat.gcdB M_idx p : integralClosure ℤ K) * y) := by ring
          _ = (p : integralClosure ℤ K) *
              ((Nat.gcdA M_idx p : integralClosure ℤ K) * Polynomial.aeval αO t +
               (Nat.gcdB M_idx p : integralClosure ℤ K) * y) := by rw [hMy]; ring
      rw [Ideal.mem_span_singleton]
      exact ⟨_, hy_eq⟩
    · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
      ext i
      simp
  refine ⟨p, hpB, hp, ?_⟩
  unfold SplitsCompletely
  rw [← hψ_ker]
  exact ⟨RingHom.quotientKerEquivOfSurjective hψ_surj⟩

/-- If `z ∈ 𝒪_K` is nonzero, it is not divisible by arbitrarily high powers of a prime `p`. -/
private lemma exists_not_pow_dvd {K : Type} [Field K] [NumberField K]
    (p : ℕ) (hp : Nat.Prime p) (z : integralClosure ℤ K) (hz : z ≠ 0) :
    ∃ k : ℕ, ¬ ((p : integralClosure ℤ K) ^ k ∣ z) := by
  have hz_int : IsIntegral ℤ (z : K) := z.2
  have hzK : (z : K) ≠ 0 := fun h => hz (Subtype.ext h)
  let μ : Polynomial ℤ := minpoly ℤ (z : K)
  have hμ_c0 : μ.coeff 0 ≠ 0 := by
    have hirr : Irreducible (minpoly ℚ (z : K)) :=
      minpoly.irreducible (Algebra.IsIntegral.isIntegral (z : K))
    have hmap : μ.map (algebraMap ℤ ℚ) = minpoly ℚ (z : K) :=
      (minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hz_int).symm
    intro hc0
    have h0 : (minpoly ℚ (z : K)).coeff 0 = 0 := by
      rw [← hmap, Polynomial.coeff_map, hc0, map_zero]
    have hX : Polynomial.X ∣ minpoly ℚ (z : K) := by
      rw [Polynomial.X_dvd_iff, h0]
    obtain ⟨q, hq⟩ := hX
    have h0' := congrArg (Polynomial.aeval (z : K)) hq
    simp only [minpoly.aeval, map_mul, Polynomial.aeval_X] at h0'
    have hq0 : Polynomial.aeval (z : K) q = 0 := (mul_eq_zero.mp h0'.symm).resolve_left hzK
    have hdeg : q.natDegree < (minpoly ℚ (z : K)).natDegree := by
      have hq_ne : q ≠ 0 := fun h => by
        rw [h, mul_zero] at hq
        exact (minpoly.ne_zero (Algebra.IsIntegral.isIntegral (z : K))) hq
      rw [hq, Polynomial.natDegree_X_mul hq_ne]
      omega
    have hdvd := minpoly.dvd ℚ (z : K) hq0
    have hq_ne : q ≠ 0 := fun h => by
      rw [h, mul_zero] at hq
      exact (minpoly.ne_zero (Algebra.IsIntegral.isIntegral (z : K))) hq
    have hle := Polynomial.natDegree_le_of_dvd hdvd hq_ne
    omega
  -- Write μ = C (μ.coeff 0) + X * μ₁
  obtain ⟨μ₁, hμ₁⟩ := Polynomial.X_dvd_iff.mpr (show (μ - Polynomial.C (μ.coeff 0)).coeff 0 = 0 by simp)
  have hcz_dvd : z ∣ (μ.coeff 0 : integralClosure ℤ K) := by
    refine ⟨-Polynomial.aeval z μ₁, ?_⟩
    apply Subtype.ext
    have h1 : ((Polynomial.aeval z μ₁ : integralClosure ℤ K) : K) = Polynomial.aeval (z : K) μ₁ := by
      change (integralClosure ℤ K).val (Polynomial.aeval z μ₁) = Polynomial.aeval (z : K) μ₁
      rw [← Polynomial.aeval_algHom_apply (integralClosure ℤ K).val z μ₁]; rfl
    change (integralClosure ℤ K).val (μ.coeff 0 : integralClosure ℤ K) =
      (integralClosure ℤ K).val (z * -Polynomial.aeval z μ₁)
    rw [map_intCast, map_mul, map_neg]
    change (μ.coeff 0 : K) = (z : K) * -((Polynomial.aeval z μ₁ : integralClosure ℤ K) : K)
    rw [h1]
    have h2 := congrArg (Polynomial.aeval (z : K)) hμ₁
    have hμ0 : Polynomial.aeval (z : K) μ = 0 := minpoly.aeval ℤ (z : K)
    simp only [map_sub, hμ0, Polynomial.aeval_C, map_mul, Polynomial.aeval_X] at h2
    rw [eq_intCast] at h2
    linear_combination -h2
  -- Choose k = (μ.coeff 0).natAbs + 1; if p^k ∣ z then p^k ∣ μ.coeff 0 in ℤ, impossible
  refine ⟨(μ.coeff 0).natAbs + 1, fun hdvd => ?_⟩
  have hpk_cz : (p : integralClosure ℤ K) ^ ((μ.coeff 0).natAbs + 1) ∣ (μ.coeff 0 : integralClosure ℤ K) :=
    hdvd.trans hcz_dvd
  obtain ⟨w, hw⟩ := hpk_cz
  have hw_rat : (w : K) = (((μ.coeff 0 : ℚ) / (p : ℚ) ^ ((μ.coeff 0).natAbs + 1)) : ℚ) := by
    have hwK := congrArg (integralClosure ℤ K).val hw
    rw [map_intCast, map_mul, map_pow, map_natCast] at hwK
    change (μ.coeff 0 : K) = (p : K) ^ ((μ.coeff 0).natAbs + 1) * (w : K) at hwK
    have hp_ne : ((p : K) ^ ((μ.coeff 0).natAbs + 1)) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
    push_cast
    rw [eq_div_iff hp_ne, mul_comm]
    exact hwK.symm
  -- (μ.coeff 0 : ℚ) / p^k is integral over ℤ, hence an integer!
  have hint_q : IsIntegral ℤ ((μ.coeff 0 : ℚ) / (p : ℚ) ^ ((μ.coeff 0).natAbs + 1)) := by
    have h1 : IsIntegral ℤ (algebraMap ℚ K ((μ.coeff 0 : ℚ) / (p : ℚ) ^ ((μ.coeff 0).natAbs + 1))) := by
      have : algebraMap ℚ K ((μ.coeff 0 : ℚ) / (p : ℚ) ^ ((μ.coeff 0).natAbs + 1)) = (w : K) := by
        simpa using hw_rat.symm
      rw [this]
      exact w.2
    exact (isIntegral_algebraMap_iff (algebraMap ℚ K).injective).mp h1
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint_q
  have hdvdZ : ((p : ℤ) ^ ((μ.coeff 0).natAbs + 1)) ∣ μ.coeff 0 := by
    refine ⟨m, ?_⟩
    have hm' : (m : ℚ) * (p : ℚ) ^ ((μ.coeff 0).natAbs + 1) = (μ.coeff 0 : ℚ) := by
      have hp_ne : ((p : ℚ) ^ ((μ.coeff 0).natAbs + 1)) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
      rw [eq_intCast, eq_div_iff hp_ne] at hm
      exact hm
    have : (p : ℤ) ^ ((μ.coeff 0).natAbs + 1) * m = μ.coeff 0 := by
      exact_mod_cast (by rw [mul_comm]; exact hm' : ((p : ℤ) ^ ((μ.coeff 0).natAbs + 1) * m : ℚ) = (μ.coeff 0 : ℚ))
    exact this.symm
  have hdvdN : p ^ ((μ.coeff 0).natAbs + 1) ∣ (μ.coeff 0).natAbs := by
    have := Int.natAbs_dvd_natAbs.mpr hdvdZ
    simpa [Int.natAbs_pow] using this
  have hle : p ^ ((μ.coeff 0).natAbs + 1) ≤ (μ.coeff 0).natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hμ_c0) hdvdN
  have hlt : (μ.coeff 0).natAbs < p ^ ((μ.coeff 0).natAbs + 1) :=
    lt_trans (Nat.lt_succ_self _) (Nat.lt_pow_self hp.one_lt)
  omega

/-- Lifting the exponent in a commutative ring `R`: if `B = C + p^k * u` with `k ≥ 2`, then for all
`m`, `B^(p^m) ≡ C^(p^m) + p^(k+m) * C^(p^m - 1) * u (mod p^(k+m+1))`. -/
private lemma lte_ring {R : Type*} [CommRing R] (p k : ℕ) (hp : Nat.Prime p) (hk : 2 ≤ k)
    (B C u : R) (hBC : B = C + (p : R) ^ k * u) :
    ∀ m : ℕ, ∃ w : R,
      B ^ (p ^ m) = C ^ (p ^ m) + (p : R) ^ (k + m) * (C ^ (p ^ m - 1) * u) +
        (p : R) ^ (k + m + 1) * w := by
  intro m
  induction m with
  | zero =>
    refine ⟨0, ?_⟩
    simp [hBC]
  | succ m ih =>
    obtain ⟨w, hw⟩ := ih
    set t : R := C ^ (p ^ m - 1) * u + (p : R) * w
    have hstep : B ^ (p ^ m) = C ^ (p ^ m) + (p : R) ^ (k + m) * t := by
      rw [hw]
      dsimp [t]
      rw [pow_succ]
      ring
    have hpow : B ^ (p ^ (m + 1)) = (C ^ (p ^ m) + (p : R) ^ (k + m) * t) ^ p := by
      rw [pow_succ, pow_mul, hstep]
    rw [hpow, add_pow]
    have hp_ge2 : 2 ≤ p := hp.two_le
    -- Split off j = 0 and j = 1 from ∑ j ∈ range (p + 1)
    have hsplit : ∑ j ∈ Finset.range (p + 1),
        (C ^ (p ^ m)) ^ j * ((p : R) ^ (k + m) * t) ^ (p - j) * (p.choose j : R) =
        ∑ j ∈ Finset.range (p + 1),
        ((p : R) ^ (k + m) * t) ^ j * (C ^ (p ^ m)) ^ (p - j) * (p.choose j : R) := by
      rw [← add_pow, add_comm, add_pow]
    rw [hsplit]
    have hrange : p + 1 = 2 + (p - 1) := by omega
    rw [hrange, Finset.sum_range_add]
    have h01 : ∑ j ∈ Finset.range 2,
        ((p : R) ^ (k + m) * t) ^ j * (C ^ (p ^ m)) ^ (p - j) * (p.choose j : R) =
        C ^ (p ^ (m + 1)) + (p : R) ^ (k + m + 1) * (C ^ (p ^ (m + 1) - 1) * u) +
        (p : R) ^ (k + m + 1 + 1) * (C ^ (p ^ m * (p - 1)) * w) := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
        pow_one, Nat.choose_one_right]
      have hC1 : (C ^ (p ^ m)) ^ p = C ^ (p ^ (m + 1)) := by rw [← pow_mul, ← pow_succ]
      have hC2 : (C ^ (p ^ m)) ^ (p - 1) * C ^ (p ^ m - 1) = C ^ (p ^ (m + 1) - 1) := by
        rw [← pow_mul, ← pow_add]
        congr 1
        have hpm_pos : 1 ≤ p ^ m := Nat.one_le_pow m p hp.pos
        have : p ^ m * (p - 1) + (p ^ m - 1) = p ^ m * p - 1 := by
          zify [hp.one_le, hpm_pos, show 1 ≤ p ^ m * p from Nat.mul_pos hpm_pos hp.pos]
          ring
        rw [this, ← pow_succ]
      rw [hC1]
      dsimp [t]
      have hterm1 : (p : R) ^ (k + m) * (C ^ (p ^ m - 1) * u + (p : R) * w) *
          (C ^ (p ^ m)) ^ (p - 1) * (p : R) =
          (p : R) ^ (k + m + 1) * (C ^ (p ^ (m + 1) - 1) * u) +
          (p : R) ^ (k + m + 1 + 1) * (C ^ (p ^ m * (p - 1)) * w) := by
        have hp1 : (p : R) ^ (k + m) * (p : R) = (p : R) ^ (k + m + 1) := (pow_succ _ _).symm
        rw [← hC2, ← pow_mul]
        calc (p : R) ^ (k + m) * (C ^ (p ^ m - 1) * u + (p : R) * w) *
              C ^ (p ^ m * (p - 1)) * (p : R)
            = ((p : R) ^ (k + m) * (p : R)) * (C ^ (p ^ m * (p - 1)) * C ^ (p ^ m - 1) * u) +
              ((p : R) ^ (k + m) * (p : R)) * (p : R) * (C ^ (p ^ m * (p - 1)) * w) := by ring
          _ = (p : R) ^ (k + m + 1) * (C ^ (p ^ m * (p - 1)) * C ^ (p ^ m - 1) * u) +
              (p : R) ^ (k + m + 1 + 1) * (C ^ (p ^ m * (p - 1)) * w) := by rw [hp1, ← pow_succ]
      rw [hterm1]
      ring
    -- Every term in the tail j = 2 + i has factor (p^(k+m))^(2+i) which is divisible by p^(k+m+2)
    have htail : ∃ w₂ : R,
        ∑ i ∈ Finset.range (p - 1),
          ((p : R) ^ (k + m) * t) ^ (2 + i) * (C ^ (p ^ m)) ^ (p - (2 + i)) * (p.choose (2 + i) : R) =
        (p : R) ^ (k + m + 1 + 1) * w₂ := by
      refine ⟨∑ i ∈ Finset.range (p - 1),
        (p : R) ^ ((k + m) * (2 + i) - (k + m + 2)) * t ^ (2 + i) *
          (C ^ (p ^ m)) ^ (p - (2 + i)) * (p.choose (2 + i) : R), ?_⟩
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_pow, ← pow_mul]
      have hexp : k + m + 1 + 1 + ((k + m) * (2 + i) - (k + m + 2)) = (k + m) * (2 + i) := by
        have hge : k + m + 2 ≤ (k + m) * (2 + i) := by nlinarith
        omega
      calc (p : R) ^ ((k + m) * (2 + i)) * t ^ (2 + i) * (C ^ (p ^ m)) ^ (p - (2 + i)) * (p.choose (2 + i) : R)
          = (p : R) ^ (k + m + 1 + 1 + ((k + m) * (2 + i) - (k + m + 2))) *
              t ^ (2 + i) * (C ^ (p ^ m)) ^ (p - (2 + i)) * (p.choose (2 + i) : R) := by rw [hexp]
        _ = (p : R) ^ (k + m + 1 + 1) * ((p : R) ^ ((k + m) * (2 + i) - (k + m + 2)) *
              t ^ (2 + i) * (C ^ (p ^ m)) ^ (p - (2 + i)) * (p.choose (2 + i) : R)) := by rw [pow_add]; ring
    obtain ⟨w₂, hw₂⟩ := htail
    refine ⟨C ^ (p ^ m * (p - 1)) * w + w₂, ?_⟩
    rw [h01, hw₂]
    ring

end OMA_mo_331710

theorem OMA.solution : type_of% @OMA.S_mo_331710.main := by
  intro K _ _ x hx hcong
  -- Step 1: Write x = b / c with b ∈ 𝒪_K, b ≠ 0, c ∈ ℕ⁺
  obtain ⟨c, hc_pos, hb_int⟩ := OMA_mo_331710.exists_pos_nat_mul_integral x
  let b : integralClosure ℤ K := ⟨(c : K) * x, hb_int⟩
  have hb_ne : b ≠ 0 := by
    intro h0
    have hK : (c : K) * x = 0 := congrArg Subtype.val h0
    exact hx ((mul_eq_zero.mp hK).resolve_left (by exact_mod_cast hc_pos.ne'))
  -- Step 2: Get a nonzero constant term c0 ∈ ℤ of minpoly ℤ b so b * b' = c0 in 𝒪_K
  let μb : Polynomial ℤ := minpoly ℤ (b : K)
  have hμb_c0 : μb.coeff 0 ≠ 0 := by
    have hirr : Irreducible (minpoly ℚ (b : K)) :=
      minpoly.irreducible (Algebra.IsIntegral.isIntegral (b : K))
    have hmap : μb.map (algebraMap ℤ ℚ) = minpoly ℚ (b : K) :=
      (minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hb_int).symm
    intro h0
    have h0' : (minpoly ℚ (b : K)).coeff 0 = 0 := by rw [← hmap, Polynomial.coeff_map, h0, map_zero]
    obtain ⟨q, hq⟩ := Polynomial.X_dvd_iff.mpr h0'
    have hq_ne : q ≠ 0 := fun h => by
      rw [h, mul_zero] at hq
      exact minpoly.ne_zero (Algebra.IsIntegral.isIntegral (b : K)) hq
    have h1 := congrArg (Polynomial.aeval (b : K)) hq
    simp only [minpoly.aeval, map_mul, Polynomial.aeval_X] at h1
    have hq0 : Polynomial.aeval (b : K) q = 0 :=
      (mul_eq_zero.mp h1.symm).resolve_left (fun h => hb_ne (Subtype.ext h))
    have hle := Polynomial.natDegree_le_of_dvd (minpoly.dvd ℚ (b : K) hq0) hq_ne
    rw [hq, Polynomial.natDegree_X_mul hq_ne] at hle
    omega
  obtain ⟨μb₁, hμb₁⟩ := Polynomial.X_dvd_iff.mpr
    (show (μb - Polynomial.C (μb.coeff 0)).coeff 0 = 0 by simp)
  have hb_mul : b * (-Polynomial.aeval b μb₁) = (μb.coeff 0 : integralClosure ℤ K) := by
    apply Subtype.ext
    have h1 : ((Polynomial.aeval b μb₁ : integralClosure ℤ K) : K) = Polynomial.aeval (b : K) μb₁ := by
      change (integralClosure ℤ K).val (Polynomial.aeval b μb₁) = Polynomial.aeval (b : K) μb₁
      rw [← Polynomial.aeval_algHom_apply (integralClosure ℤ K).val b μb₁]; rfl
    change (integralClosure ℤ K).val (b * -Polynomial.aeval b μb₁) =
      (integralClosure ℤ K).val (μb.coeff 0 : integralClosure ℤ K)
    rw [map_mul, map_neg, map_intCast]
    change (b : K) * -((Polynomial.aeval b μb₁ : integralClosure ℤ K) : K) = (μb.coeff 0 : K)
    rw [h1]
    have h2 := congrArg (Polynomial.aeval (b : K)) hμb₁
    have hμ0 : Polynomial.aeval (b : K) μb = 0 := minpoly.aeval ℤ (b : K)
    simp only [map_sub, hμ0, Polynomial.aeval_C, map_mul, Polynomial.aeval_X] at h2
    rw [eq_intCast] at h2
    linear_combination h2
  -- Step 3: Pick a prime p > max c (μb.coeff 0).natAbs that splits completely in K
  obtain ⟨p, hp_gt, hp, hsplit⟩ :=
    OMA_mo_331710.exists_splitsCompletely_gt K (max c (μb.coeff 0).natAbs)
  have hp_c : c < p := lt_of_le_of_lt (le_max_left _ _) hp_gt
  have hp_c0 : (μb.coeff 0).natAbs < p := lt_of_le_of_lt (le_max_right _ _) hp_gt
  -- Helper: if p^M ∣ (t : 𝒪_K) * z for t : ℕ with ¬ p ∣ t, then p^M ∣ z
  have hcancel_nat : ∀ (M t : ℕ) (z : integralClosure ℤ K), ¬ p ∣ t →
      (p : integralClosure ℤ K) ^ M ∣ (t : integralClosure ℤ K) * z →
      (p : integralClosure ℤ K) ^ M ∣ z := by
    intro M t z hpt hdvd
    have hcop : Nat.Coprime (p ^ M) t := (hp.coprime_iff_not_dvd.mpr hpt).pow_left M
    have hbez : ((p ^ M : ℕ) : ℤ) * Nat.gcdA (p ^ M) t + (t : ℤ) * Nat.gcdB (p ^ M) t = 1 := by
      have := Nat.gcd_eq_gcd_ab (p ^ M) t
      rw [hcop.gcd_eq_one] at this
      simpa using this.symm
    obtain ⟨w, hw⟩ := hdvd
    refine ⟨(Nat.gcdA (p ^ M) t : integralClosure ℤ K) * z + (Nat.gcdB (p ^ M) t : integralClosure ℤ K) * w, ?_⟩
    have hbezO : ((p : integralClosure ℤ K) ^ M * (Nat.gcdA (p ^ M) t : integralClosure ℤ K) +
        (t : integralClosure ℤ K) * (Nat.gcdB (p ^ M) t : integralClosure ℤ K)) = 1 := by
      exact_mod_cast hbez
    calc z = 1 * z := (one_mul z).symm
      _ = ((p : integralClosure ℤ K) ^ M * (Nat.gcdA (p ^ M) t : integralClosure ℤ K) +
          (t : integralClosure ℤ K) * (Nat.gcdB (p ^ M) t : integralClosure ℤ K)) * z := by rw [hbezO]
      _ = (p : integralClosure ℤ K) ^ M * ((Nat.gcdA (p ^ M) t : integralClosure ℤ K) * z) +
          (Nat.gcdB (p ^ M) t : integralClosure ℤ K) * ((t : integralClosure ℤ K) * z) := by ring
      _ = (p : integralClosure ℤ K) ^ M *
          ((Nat.gcdA (p ^ M) t : integralClosure ℤ K) * z + (Nat.gcdB (p ^ M) t : integralClosure ℤ K) * w) := by
          rw [hw]; ring
  -- Helper: if p^M ∣ b^e * z, then p^M ∣ z
  have hcancel_b : ∀ (M e : ℕ) (z : integralClosure ℤ K),
      (p : integralClosure ℤ K) ^ M ∣ b ^ e * z → (p : integralClosure ℤ K) ^ M ∣ z := by
    intro M e z hdvd
    have hdvd2 : (p : integralClosure ℤ K) ^ M ∣ (μb.coeff 0 : integralClosure ℤ K) ^ e * z := by
      have hmul : (μb.coeff 0 : integralClosure ℤ K) ^ e * z =
          (-Polynomial.aeval b μb₁) ^ e * (b ^ e * z) := by
        rw [← hb_mul, mul_pow]; ring
      rw [hmul]
      exact dvd_mul_of_dvd_right hdvd _
    have hcop_base : ¬ p ∣ (μb.coeff 0).natAbs :=
      Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr hμb_c0) hp_c0
    have hcop_pow : ¬ p ∣ (μb.coeff 0).natAbs ^ e := fun h => hcop_base (hp.dvd_of_dvd_pow h)
    have hdvd3 : (p : integralClosure ℤ K) ^ M ∣ (((μb.coeff 0).natAbs ^ e : ℕ) : integralClosure ℤ K) * z := by
      rcases Int.natAbs_eq (μb.coeff 0) with hpos | hneg
      · have h1 : (((μb.coeff 0).natAbs : ℕ) : integralClosure ℤ K) = (μb.coeff 0 : integralClosure ℤ K) := by
          have : (μb.coeff 0 : integralClosure ℤ K) = (((μb.coeff 0).natAbs : ℤ) : integralClosure ℤ K) := by
            rw [← hpos]
          rw [this, Int.cast_natCast]
        rw [Nat.cast_pow, h1]
        exact hdvd2
      · have h1 : (((μb.coeff 0).natAbs : ℕ) : integralClosure ℤ K) = -(μb.coeff 0 : integralClosure ℤ K) := by
          have : (μb.coeff 0 : integralClosure ℤ K) = -(((μb.coeff 0).natAbs : ℤ) : integralClosure ℤ K) := by
            conv_lhs => rw [hneg]
            rw [Int.cast_neg]
          rw [this, Int.cast_natCast, neg_neg]
        have h2 : (((μb.coeff 0).natAbs ^ e : ℕ) : integralClosure ℤ K) * z =
            (-1 : integralClosure ℤ K) ^ e * ((μb.coeff 0 : integralClosure ℤ K) ^ e * z) := by
          rw [Nat.cast_pow, h1, ← mul_assoc, ← mul_pow]
          simp
        rw [h2]
        exact dvd_mul_of_dvd_right hdvd2 _
    exact hcancel_nat M ((μb.coeff 0).natAbs ^ e) z hcop_pow hdvd3
  -- Step 4: Set B = b^(p-1), C = c^(p-1) in 𝒪_K; prove p^(2n) ∣ B^(p^(n-1)) - C^(p^(n-1)) for all n ≥ 1
  let B : integralClosure ℤ K := b ^ (p - 1)
  let C : integralClosure ℤ K := (c : integralClosure ℤ K) ^ (p - 1)
  have hdiv_all : ∀ n : ℕ, 0 < n →
      (p : integralClosure ℤ K) ^ (2 * n) ∣ (B ^ (p ^ (n - 1)) - C ^ (p ^ (n - 1))) := by
    intro n hn
    obtain ⟨a, d, hpd, heq⟩ := hcong p hp hsplit n hn
    -- Multiply heq by c^(p^n) in K, lift to 𝒪_K
    have hO : (d : integralClosure ℤ K) *
        (b ^ (p ^ (n - 1)) * (C ^ (p ^ (n - 1)) - B ^ (p ^ (n - 1)))) =
        (p : integralClosure ℤ K) ^ (2 * n) * ((c : integralClosure ℤ K) ^ (p ^ n) * a) := by
      apply Subtype.ext
      have hpn : p ^ (n - 1) + (p - 1) * p ^ (n - 1) = p ^ n := by
        have h1 : p ^ (n - 1) + (p - 1) * p ^ (n - 1) = p * p ^ (n - 1) := by
          zify [hp.one_le]; ring
        rw [h1, ← pow_succ', Nat.sub_add_cancel hn]
      have hxb : (b : K) = (c : K) * x := rfl
      have hmul_c := congrArg (fun u : K => (c : K) ^ (p ^ n) * u) heq
      change (integralClosure ℤ K).val ((d : integralClosure ℤ K) *
        (b ^ (p ^ (n - 1)) * (C ^ (p ^ (n - 1)) - B ^ (p ^ (n - 1))))) =
        (integralClosure ℤ K).val ((p : integralClosure ℤ K) ^ (2 * n) * ((c : integralClosure ℤ K) ^ (p ^ n) * a))
      simp only [B, C, map_mul, map_pow, map_sub, map_natCast]
      change (d : K) * ((b : K) ^ (p ^ (n - 1)) * (((c : K) ^ (p - 1)) ^ (p ^ (n - 1)) - ((b : K) ^ (p - 1)) ^ (p ^ (n - 1)))) =
        (p : K) ^ (2 * n) * ((c : K) ^ (p ^ n) * algebraMap (integralClosure ℤ K) K a)
      have hlhs : (c : K) ^ (p ^ n) * ((d : K) * (x ^ (p ^ (n - 1)) - x ^ (p ^ n))) =
          (d : K) * ((b : K) ^ (p ^ (n - 1)) * (((c : K) ^ (p - 1)) ^ (p ^ (n - 1)) - ((b : K) ^ (p - 1)) ^ (p ^ (n - 1)))) := by
        rw [hxb, ← pow_mul, ← pow_mul, mul_pow, mul_pow]
        have h1 : (c : K) ^ (p ^ n) * x ^ (p ^ (n - 1)) =
            (c : K) ^ (p ^ (n - 1)) * x ^ (p ^ (n - 1)) * (c : K) ^ ((p - 1) * p ^ (n - 1)) := by
          rw [← hpn, pow_add]; ring
        have h2 : (c : K) ^ (p ^ n) * x ^ (p ^ n) =
            (c : K) ^ (p ^ (n - 1)) * x ^ (p ^ (n - 1)) *
              ((c : K) ^ ((p - 1) * p ^ (n - 1)) * x ^ ((p - 1) * p ^ (n - 1))) := by
          rw [← hpn, pow_add, pow_add]; ring
        calc (c : K) ^ (p ^ n) * ((d : K) * (x ^ (p ^ (n - 1)) - x ^ (p ^ n)))
            = (d : K) * ((c : K) ^ (p ^ n) * x ^ (p ^ (n - 1)) - (c : K) ^ (p ^ n) * x ^ (p ^ n)) := by ring
          _ = (d : K) * ((c : K) ^ (p ^ (n - 1)) * x ^ (p ^ (n - 1)) * (c : K) ^ ((p - 1) * p ^ (n - 1)) -
              (c : K) ^ (p ^ (n - 1)) * x ^ (p ^ (n - 1)) *
              ((c : K) ^ ((p - 1) * p ^ (n - 1)) * x ^ ((p - 1) * p ^ (n - 1)))) := by rw [h1, h2]
          _ = (d : K) * ((c : K) ^ (p ^ (n - 1)) * x ^ (p ^ (n - 1)) *
              ((c : K) ^ ((p - 1) * p ^ (n - 1)) - (c : K) ^ ((p - 1) * p ^ (n - 1)) * x ^ ((p - 1) * p ^ (n - 1)))) := by ring
      rw [← hlhs, hmul_c]
      ring
    have hdvd1 : (p : integralClosure ℤ K) ^ (2 * n) ∣
        (d : integralClosure ℤ K) * (b ^ (p ^ (n - 1)) * (C ^ (p ^ (n - 1)) - B ^ (p ^ (n - 1)))) :=
      ⟨(c : integralClosure ℤ K) ^ (p ^ n) * a, hO⟩
    have hdvd2 := hcancel_nat (2 * n) d _ hpd hdvd1
    have hdvd3 := hcancel_b (2 * n) (p ^ (n - 1)) _ hdvd2
    have hneg : B ^ (p ^ (n - 1)) - C ^ (p ^ (n - 1)) = -(C ^ (p ^ (n - 1)) - B ^ (p ^ (n - 1))) := by ring
    rw [hneg]
    exact dvd_neg.mpr hdvd3
  -- Step 5: Show B = C via LTE, hence x^(p - 1) = 1
  have hBC : B = C := by
    by_contra hne
    have hdiff_ne : B - C ≠ 0 := sub_ne_zero.mpr hne
    obtain ⟨kmax, hkmax⟩ := OMA_mo_331710.exists_not_pow_dvd p hp (B - C) hdiff_ne
    -- Let k be the largest exponent with p^k ∣ B - C
    classical
    have hex_ndvd : ∃ j : ℕ, ¬ ((p : integralClosure ℤ K) ^ j ∣ B - C) := ⟨kmax, hkmax⟩
    let k : ℕ := Nat.find hex_ndvd - 1
    have hfind_pos : 0 < Nat.find hex_ndvd := by
      by_contra h0
      have h0' : Nat.find hex_ndvd = 0 := by omega
      have := Nat.find_spec hex_ndvd
      rw [h0', pow_zero] at this
      exact this (one_dvd _)
    have hfind_ge3 : 3 ≤ Nat.find hex_ndvd := by
      by_contra hlt
      have hle2 : Nat.find hex_ndvd ≤ 2 := by omega
      have hdiv2 : (p : integralClosure ℤ K) ^ 2 ∣ B - C := by
        simpa using hdiv_all 1 (by norm_num)
      have hdiv_find : (p : integralClosure ℤ K) ^ (Nat.find hex_ndvd) ∣ B - C :=
        (pow_dvd_pow _ hle2).trans hdiv2
      exact Nat.find_spec hex_ndvd hdiv_find
    have hk_ge2 : 2 ≤ k := by dsimp [k]; omega
    have hk_dvd : (p : integralClosure ℤ K) ^ k ∣ B - C := by
      by_contra hnot
      have := Nat.find_min hex_ndvd (by dsimp [k]; omega : k < Nat.find hex_ndvd)
      exact this hnot
    have hk_succ_ndvd : ¬ ((p : integralClosure ℤ K) ^ (k + 1) ∣ B - C) := by
      have : k + 1 = Nat.find hex_ndvd := by dsimp [k]; omega
      rw [this]
      exact Nat.find_spec hex_ndvd
    obtain ⟨u, hu⟩ := hk_dvd
    have hBC_u : B = C + (p : integralClosure ℤ K) ^ k * u := by
      have : B - C = (p : integralClosure ℤ K) ^ k * u := hu
      linear_combination this
    have hu_ndvd : ¬ ((p : integralClosure ℤ K) ∣ u) := by
      intro ⟨v, hv⟩
      apply hk_succ_ndvd
      refine ⟨v, ?_⟩
      rw [hu, hv, pow_succ]
      ring
    -- Apply LTE at m = k - 1 (so n = k, 2n = 2k = k + m + 1)
    obtain ⟨w, hw⟩ := OMA_mo_331710.lte_ring p k hp hk_ge2 B C u hBC_u (k - 1)
    have hdiv_k : (p : integralClosure ℤ K) ^ (2 * k) ∣ (B ^ (p ^ (k - 1)) - C ^ (p ^ (k - 1))) :=
      hdiv_all k (by omega)
    have h2k : 2 * k = k + (k - 1) + 1 := by omega
    rw [h2k] at hdiv_k
    have hdvd_term : (p : integralClosure ℤ K) ^ (k + (k - 1) + 1) ∣
        (p : integralClosure ℤ K) ^ (k + (k - 1)) * (C ^ (p ^ (k - 1) - 1) * u) := by
      have hrew : (p : integralClosure ℤ K) ^ (k + (k - 1)) * (C ^ (p ^ (k - 1) - 1) * u) =
          (B ^ (p ^ (k - 1)) - C ^ (p ^ (k - 1))) - (p : integralClosure ℤ K) ^ (k + (k - 1) + 1) * w := by
        linear_combination -hw
      rw [hrew]
      exact dvd_sub hdiv_k (dvd_mul_right _ _)
    obtain ⟨q, hq⟩ := hdvd_term
    have hp_dvd_Cu : (p : integralClosure ℤ K) ∣ C ^ (p ^ (k - 1) - 1) * u := by
      refine ⟨q, ?_⟩
      have hne0 : (p : integralClosure ℤ K) ^ (k + (k - 1)) ≠ 0 :=
        pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
      apply mul_left_cancel₀ hne0
      calc (p : integralClosure ℤ K) ^ (k + (k - 1)) * (C ^ (p ^ (k - 1) - 1) * u)
          = (p : integralClosure ℤ K) ^ (k + (k - 1) + 1) * q := hq
        _ = (p : integralClosure ℤ K) ^ (k + (k - 1)) * ((p : integralClosure ℤ K) * q) := by
            rw [pow_succ]; ring
    -- Since p ∤ c, p ∤ c ^ ((p - 1) * (p^(k-1) - 1)), so p ∣ u, contradiction!
    have hpc : ¬ p ∣ c := Nat.not_dvd_of_pos_of_lt hc_pos hp_c
    have hpc_pow : ¬ p ∣ c ^ ((p - 1) * (p ^ (k - 1) - 1)) := fun h => hpc (hp.dvd_of_dvd_pow h)
    have hC_pow : C ^ (p ^ (k - 1) - 1) = ((c ^ ((p - 1) * (p ^ (k - 1) - 1)) : ℕ) : integralClosure ℤ K) := by
      dsimp [C]
      rw [← pow_mul]
      push_cast
      rfl
    rw [hC_pow] at hp_dvd_Cu
    have hp_dvd_u : (p : integralClosure ℤ K) ^ 1 ∣ u :=
      hcancel_nat 1 (c ^ ((p - 1) * (p ^ (k - 1) - 1))) u hpc_pow (by simpa using hp_dvd_Cu)
    exact hu_ndvd (by simpa using hp_dvd_u)
  refine ⟨p - 1, by have := hp.two_le; omega, ?_⟩
  have hBC_K := congrArg (integralClosure ℤ K).val hBC
  simp only [B, C, map_pow, map_natCast] at hBC_K
  change ((c : K) * x) ^ (p - 1) = (c : K) ^ (p - 1) at hBC_K
  rw [mul_pow] at hBC_K
  have hc_ne : (c : K) ^ (p - 1) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hc_pos.ne')
  exact mul_left_cancel₀ hc_ne (by rw [hBC_K, mul_one])
