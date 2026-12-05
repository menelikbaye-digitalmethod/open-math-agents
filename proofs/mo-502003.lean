import OMAStatements.S_mo_502003

namespace OMA.Mo502003Proof

open OMA.S_mo_502003

lemma mem_mul {A : Set ℕ} {m n : ℕ} :
    m * n ∈ otimes A ↔ m ∈ otimes A ∧ n ∈ otimes A := by
  change (0 < m * n ∧ _) ↔ (0 < m ∧ _) ∧ (0 < n ∧ _)
  constructor
  · rintro ⟨h, H⟩
    have hm : 0 < m := Nat.pos_of_mul_pos_right h
    have hn : 0 < n := Nat.pos_of_mul_pos_left h
    exact ⟨⟨hm, fun p hp hd => H p hp (dvd_mul_of_dvd_left hd n)⟩,
      ⟨hn, fun p hp hd => H p hp (dvd_mul_of_dvd_right hd m)⟩⟩
  · rintro ⟨⟨hm, Hm⟩, hn, Hn⟩
    exact ⟨Nat.mul_pos hm hn, fun p hp hd => (hp.dvd_mul.mp hd).elim (Hm p hp) (Hn p hp)⟩

lemma prime_mem {A : Set ℕ} {p : ℕ} (hp : p.Prime) : p ∈ otimes A ↔ p ∈ A := by
  constructor
  · exact fun h => h.2 p hp dvd_rfl
  · exact fun h => ⟨hp.pos, fun q hq hqp => ((hp.eq_one_or_self_of_dvd q hqp).resolve_left hq.ne_one) ▸ h⟩

lemma summable_of_prime_bound (f : ℕ →*₀ ℝ) (g : ℕ → ℝ)
    (hf : ∀ n, 0 ≤ f n) (hg : ∀ n, 0 ≤ g n) (hs : Summable g)
    (hsmall : ∀ p : ℕ, p.Prime → f p < 1)
    (hbound : ∀ p : ℕ, p.Prime → (1 - f p)⁻¹ ≤ 1 + g p) : Summable f := by
  classical
  apply summable_of_sum_range_le (c := Real.exp (∑' n, g n)) hf
  intro N
  have hnorm {p : ℕ} (hp : p.Prime) : ‖f.toMonoidHom p‖ < 1 := by
    change ‖f p‖ < 1
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hf p)] using hsmall p hp
  have hsum := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
    (f := f.toMonoidHom) hnorm N).2
  have hi : HasSum ((Nat.smoothNumbers N).indicator (fun n => f n))
      (∏ p ∈ N.primesBelow, (1 - f p)⁻¹) := hasSum_subtype_iff_indicator.mp hsum
  calc
    ∑ n ∈ Finset.range N, f n =
        ∑ n ∈ Finset.range N, (Nat.smoothNumbers N).indicator (fun k => f k) n := by
      apply Finset.sum_congr rfl
      intro n hn
      by_cases hz : n = 0
      · subst n
        simp [Set.indicator]
      · rw [Set.indicator_of_mem (Nat.mem_smoothNumbers_of_lt (Nat.pos_of_ne_zero hz)
          (Finset.mem_range.mp hn))]
    _ ≤ ∏ p ∈ N.primesBelow, (1 - f p)⁻¹ :=
      sum_le_hasSum _ (fun n _ => Set.indicator_nonneg (fun k _ => hf k) _) hi
    _ ≤ ∏ p ∈ N.primesBelow, (1 + g p) := by
      apply Finset.prod_le_prod
      · exact fun p hp => inv_nonneg.mpr (sub_nonneg.mpr (hsmall p (Nat.prime_of_mem_primesBelow hp)).le)
      · exact fun p hp => hbound p (Nat.prime_of_mem_primesBelow hp)
    _ ≤ Real.exp (∑ p ∈ N.primesBelow, g p) := Real.prod_one_add_le_exp_sum _ hg
    _ ≤ Real.exp (∑' n, g n) := Real.exp_le_exp.mpr (hs.sum_le_tsum _ (fun n _ => hg n))

end OMA.Mo502003Proof

open OMA.S_mo_502003 OMA.Mo502003Proof

theorem OMA.solution : type_of% @OMA.S_mo_502003.main := by
  classical
  intro A hA hprime a s ha hlt hs
  have hs0 : 0 < s := lt_trans zero_lt_one hs
  let F (n : ℕ) : ℝ := (a ^ ArithmeticFunction.cardFactors n / (n : ℝ)) ^ s
  let f : ℕ →*₀ ℝ := {
    toFun := (otimes A).indicator F
    map_zero' := by simp [Set.indicator, otimes]
    map_one' := by
      have h : 1 ∈ otimes A := ⟨Nat.zero_lt_one, fun p hp hd => (hp.not_dvd_one hd).elim⟩
      simp [Set.indicator_of_mem h, F]
    map_mul' := by
      intro m n
      by_cases hm : m ∈ otimes A <;> by_cases hn : n ∈ otimes A
      · rw [Set.indicator_of_mem (mem_mul.mpr ⟨hm, hn⟩), Set.indicator_of_mem hm, Set.indicator_of_mem hn]
        dsimp only [F]
        rw [ArithmeticFunction.cardFactors_mul hm.1.ne' hn.1.ne', Nat.cast_mul, pow_add,
          mul_div_mul_comm, Real.mul_rpow (by positivity) (by positivity)]
      all_goals simp [Set.indicator, mem_mul, hm, hn]
  }
  have hf (n : ℕ) : 0 ≤ f n := by
    change 0 ≤ (otimes A).indicator F n
    exact Set.indicator_nonneg (fun k _ => by dsimp [F]; positivity) n
  have fp {p : ℕ} (hp : p.Prime) :
      f p = if p ∈ A then (a / (p : ℝ)) ^ s else 0 := by
    change (otimes A).indicator F p = _
    simp [Set.indicator, prime_mem hp, F, ArithmeticFunction.cardFactors_apply_prime hp]
  let m := Nat.find hA
  have hm : m ∈ A := Nat.find_spec hA
  have hm0 : (0 : ℝ) < m := ha.trans (hlt m hm)
  let r := (a / (m : ℝ)) ^ s
  have hr : r < 1 := Real.rpow_lt_one (by positivity) ((div_lt_one hm0).mpr (hlt m hm)) hs0
  have hfr (p : ℕ) (hp : p.Prime) : f p ≤ r := by
    rw [fp hp]
    split_ifs with h
    · have hmp : m ≤ p := Nat.find_min' hA h
      exact Real.rpow_le_rpow (by positivity)
        (div_le_div_of_nonneg_left ha.le hm0 (by exact_mod_cast hmp)) hs0.le
    · exact Real.rpow_nonneg (by positivity) _
  let g (n : ℕ) : ℝ := (a ^ s / (1 - r)) * ((n : ℝ) ^ s)⁻¹
  have hd : 0 < 1 - r := sub_pos.mpr hr
  have hg (n : ℕ) : 0 ≤ g n := by dsimp [g]; positivity
  have hgs : Summable g := (Real.summable_nat_rpow_inv.mpr hs).mul_left _
  have hbound (p : ℕ) (hp : p.Prime) : (1 - f p)⁻¹ ≤ 1 + g p := by
    have hd' : 0 < 1 - f p := sub_pos.mpr ((hfr p hp).trans_lt hr)
    calc
      (1 - f p)⁻¹ = 1 + f p / (1 - f p) := by field_simp; ring
      _ ≤ 1 + f p / (1 - r) := by
        exact add_le_add_right (div_le_div_of_nonneg_left (hf p) hd (sub_le_sub_left (hfr p hp) 1)) 1
      _ ≤ 1 + g p := by
        apply add_le_add_right
        rw [fp hp]
        split_ifs with h
        · rw [Real.div_rpow ha.le (Nat.cast_nonneg _)]
          dsimp [g]
          simp only [div_eq_mul_inv]
          apply le_of_eq
          ac_rfl
        · simpa using hg p
  have hsum := summable_of_prime_bound f g hf hg hgs
    (fun p hp => (hfr p hp).trans_lt hr) hbound
  have hnorm : Summable (fun n => ‖f n‖) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hf _)] using hsum
  have hprod := EulerProduct.eulerProduct_completely_multiplicative_hasProd hnorm
  refine ⟨∑' n, f n, ?_, ?_⟩
  · let i (p : A) : Nat.Primes := ⟨p.val, hprime _ p.property⟩
    have inj : Function.Injective i := fun x y h => Subtype.ext (congrArg (fun p : Nat.Primes => p.val) h)
    have hi (p : Nat.Primes) (h : p ∉ Set.range i) : (1 - f p.val)⁻¹ = 1 := by
      have h' : p.val ∉ A := fun hp => h ⟨⟨p.val, hp⟩, Subtype.ext rfl⟩
      simp [fp p.property, h']
    have H := (inj.hasProd_iff hi).mpr hprod
    have heq : ((fun p : Nat.Primes => (1 - f p.val)⁻¹) ∘ i) =
        fun p : A => 1 / (1 - (a / (p : ℝ)) ^ s) := by
      funext p
      change (1 - f p.val)⁻¹ = _
      simp [fp (hprime _ p.property), p.property, one_div]
    exact heq ▸ H
  · have H : HasSum ((otimes A).indicator F) (∑' n, f n) := hsum.hasSum
    exact hasSum_subtype_iff_indicator.mpr H
