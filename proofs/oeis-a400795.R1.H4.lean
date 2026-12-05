import OMAReductions.R_oeis_a400795_R1
import Mathlib

/-!
# Proof of oeis-a400795.R1.H4

Zero density of positive integers n having no odd prime witness q <= n dividing n + 1
with gcd(q - 1, 2n + 1) = 1, via Dirichlet's theorem in AP (LSeries lower bound),
Brun-Titchmarsh (Selberg sieve), and Chebyshev's second-moment inequality.
-/

/- Selberg sieve and Brun–Titchmarsh adapted under Apache-2.0 from @senamakel, Artin parts.i.R1.H2, PrimeNumberTheoremAnd and artin-grh. -/
section
noncomputable section
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.omega
open Nat ArithmeticFunction Finset
namespace ArithmeticFunction.IsMultiplicative
variable {R:Type*}
end ArithmeticFunction.IsMultiplicative
namespace Aux
theorem sum_over_dvd_ite {α:Type _} [Ring α] {P:ℕ} (hP:P ≠ 0) {n:ℕ} (hn:n ∣ P)
   {f:ℕ → α}:∑ d ∈ n.divisors, f d = ∑ d ∈ P.divisors, if d ∣ n then f d else 0 :=
 by
 rw [←Finset.sum_filter, Nat.divisors_filter_dvd_of_dvd hP hn]
theorem moebius_inv_dvd_lower_bound (l m:ℕ) (hm:Squarefree m) :
   (∑ d ∈ m.divisors, if l ∣ d then (μ d:ℤ) else 0) = if l = m then (μ l:ℤ) else 0 := by
 have hm_pos:0 < m := Nat.pos_of_ne_zero hm.ne_zero
 revert hm
 revert m
 apply (ArithmeticFunction.sum_eq_iff_sum_smul_moebius_eq_on
   {n | Squarefree n} (fun _ _ => Squarefree.squarefree_of_dvd)).mpr
 intro m hm_pos hm
 rw [sum_divisorsAntidiagonal' (f:= fun x y => μ x • if l=y then μ l else 0)]
 by_cases hl:l ∣ m
 · rw [if_pos hl, sum_eq_single l]
   · have hmul:m / l * l = m := Nat.div_mul_cancel hl
     rw [if_pos rfl, smul_eq_mul, ←isMultiplicative_moebius.map_mul_of_coprime,
       hmul]
     apply coprime_of_squarefree_mul; rw [hmul]; exact hm
   · intro d _ hdl; rw [if_neg hdl.symm, smul_zero]
   · intro h; rw[mem_divisors] at h; exfalso; exact h ⟨hl, (Nat.ne_of_lt hm_pos).symm⟩
 · rw [if_neg hl, sum_eq_zero]; intro d hd
   rw [if_neg, smul_zero]
   by_contra h; rw [←h] at hd; exact hl (dvd_of_mem_divisors hd)
theorem moebius_inv_dvd_lower_bound' {P:ℕ} (hP:Squarefree P) (l m:ℕ) (hm:m ∣ P) :
   (∑ d ∈ P.divisors, if l ∣ d ∧ d ∣ m then μ d else 0) = if l = m then μ l else 0 := by
 rw [←moebius_inv_dvd_lower_bound _ _ (Squarefree.squarefree_of_dvd hm hP),
   sum_over_dvd_ite hP.ne_zero hm]
 simp_rw[ite_and, ←sum_filter, filter_comm]
theorem moebius_inv_dvd_lower_bound_real {P:ℕ} (hP:Squarefree P) (l m:ℕ) (hm:m ∣ P) :
   (∑ d ∈ P.divisors, if l ∣ d ∧ d ∣ m then (μ d:ℝ) else 0) =
     if l = m then (μ l:ℝ) else 0 := by
 norm_cast
 apply moebius_inv_dvd_lower_bound' hP l m hm
theorem inv_sub_antitoneOn_gt
   {R:Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] (c:R) :
   AntitoneOn (fun x:R ↦ (x-c)⁻¹) (Set.Ioi c) := by
 refine antitoneOn_iff_forall_lt.mpr ?_
 intro a ha b hb hab
 rw [Set.mem_Ioi] at ha hb
 gcongr
theorem inv_sub_antitoneOn_Icc
   {R:Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
   (a b c:R) (ha:c < a) :
   AntitoneOn (fun x ↦ (x-c)⁻¹) (Set.Icc a b) := by
 by_cases hab:a ≤ b
 · exact inv_sub_antitoneOn_gt c |>.mono <| (Set.Icc_subset_Ioi_iff hab).mpr ha
 · simp [hab, Set.Subsingleton.antitoneOn]
theorem inv_antitoneOn_Icc {R:Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
   (a b:R) (ha:0 < a) :
   AntitoneOn (fun x ↦ x⁻¹) (Set.Icc a b) := by
 convert inv_sub_antitoneOn_Icc a b 0 ha; ring
theorem log_add_one_le_sum_inv (n:ℕ) :
   Real.log ↑(n+1) ≤ ∑ d ∈ Finset.Icc 1 n, (d:ℝ)⁻¹ := by
 calc _ = ∫ x in (1)..↑(n+1), x⁻¹ := ?_
      _ = ∫ x in (1:ℕ)..↑(n+1), x⁻¹ := ?_
      _ ≤ _ := ?_
 · rw[integral_inv (by simp[(show ¬ (1:ℝ) ≤ 0 by norm_num)] )]; congr; ring
 · norm_num
 · apply AntitoneOn.integral_le_sum_Ico (by norm_num)
   apply inv_antitoneOn_Icc
   norm_num
theorem log_le_sum_inv (y:ℝ) (hy:1 ≤ y) :
   Real.log y ≤ ∑ d ∈ Finset.Icc 1 (⌊y⌋₊), (d:ℝ)⁻¹ := by
 calc _ ≤ Real.log ↑(Nat.floor y + 1) := ?_
      _ ≤ _ := ?_
 · gcongr
   apply (le_ceil y).trans
   norm_cast
   exact ceil_le_floor_add_one y
 · apply log_add_one_le_sum_inv
theorem sum_inv_le_log (n:ℕ) (hn:1 ≤ n) :
   ∑ d ∈ Finset.Icc 1 n, (d:ℝ)⁻¹ ≤ 1 + Real.log ↑n :=
 by
 rw [← Finset.sum_erase_add (Icc 1 n) _ (by simp [hn]:1 ∈ Icc 1 n), add_comm]
 gcongr
 · norm_num
 simp only [Icc_erase_left]
 calc
   ∑ d ∈ Ico 2 (n + 1), (d:ℝ)⁻¹ = ∑ d ∈ Ico 2 (n + 1), (↑(d + 1) - 1)⁻¹ := ?_
   _ ≤ ∫ x in (2).. ↑(n + 1), (x - 1)⁻¹  := ?_
   _ = Real.log ↑n := ?_
 · congr; norm_num;
 · apply @AntitoneOn.sum_le_integral_Ico 2 (n + 1) fun x:ℝ => (x - 1)⁻¹
   · linarith [hn]
   apply inv_sub_antitoneOn_Icc; norm_num
 rw [intervalIntegral.integral_comp_sub_right _ 1, integral_inv]
 · norm_num
 norm_num; simp[hn, show (0:ℝ) < 1 by norm_num]
theorem sum_inv_le_log_real (y:ℝ) (hy:1 ≤ y) :
   ∑ d ∈ Finset.Icc 1 (⌊y⌋₊), (d:ℝ)⁻¹ ≤ 1 + Real.log y := by
 trans (1 + Real.log (⌊y⌋₊))
 · apply sum_inv_le_log (⌊y⌋₊)
   apply le_floor; norm_cast
 gcongr
 · norm_cast; apply Nat.lt_of_succ_le; apply le_floor; norm_cast
 · apply floor_le; linarith
theorem sum_pow_cardDistinctFactors_div_self_le_log_pow {P k:ℕ} (x:ℝ) (hx:1 ≤ x)
   (hP:Squarefree P) :
   (∑ d ∈ P.divisors, if d ≤ x then (k:ℝ) ^ (ω d) / (d:ℝ) else (0:ℝ))
   ≤ (1 + Real.log x) ^ k := by
 have hx_pos:0 < x := by
   linarith
 calc
   _ = ∑ d ∈ P.divisors,
         ∑ a ∈ Fintype.piFinset fun _i:Fin k => P.divisors,
           if ∏ i, a i = d ∧ d ∣ P then if ↑d ≤ x then (d:ℝ)⁻¹ else 0 else 0 := ?_
   _ = ∑ a ∈ Fintype.piFinset fun _i:Fin k => P.divisors,
         if ∏ i, a i ∣ P then if ↑(∏ i, a i) ≤ x then ∏ i, (a i:ℝ)⁻¹ else 0 else 0 := ?_
   _ ≤ ∑ a ∈ Fintype.piFinset fun _i:Fin k => P.divisors,
         if ↑(∏ i, a i) ≤ x then ∏ i, (a i:ℝ)⁻¹ else 0 := ?_
   _ ≤ ∑ a ∈ Fintype.piFinset fun _i:Fin k => P.divisors,
         ∏ i, if ↑(a i) ≤ x then (a i:ℝ)⁻¹ else 0 := ?_
   _ = ∏ _i:Fin k, ∑ d ∈ P.divisors, if ↑d ≤ x then (d:ℝ)⁻¹ else 0 := by rw [prod_univ_sum]
   _ = (∑ d ∈ P.divisors, if ↑d ≤ x then (d:ℝ)⁻¹ else 0) ^ k := by
     rw [prod_const, Finset.card_fin]
   _ ≤ (1 + Real.log x) ^ k := ?_
 · apply sum_congr rfl; intro d hd
   rw [mem_divisors] at hd
   simp_rw [ite_and];
   rw [← sum_filter, Finset.sum_const, ← finMulAntidiag_eq_piFinset_divisors_filter hd.1 hd.2,
     card_finMulAntidiag_of_squarefree <| hP.squarefree_of_dvd hd.1, if_pos hd.1]
   simp only [div_eq_mul_inv, nsmul_eq_mul, cast_pow, mul_ite, mul_zero]
 · rw [sum_comm]; apply sum_congr rfl; intro a _; rw [sum_eq_single (∏ i, a i)]
   · apply if_ctx_congr _ _ (fun _ => rfl)
     · rw [Iff.comm, iff_and_self]; exact fun _ => rfl
     · intro; rw [cast_prod, ← prod_inv_distrib]
   · exact fun d _ hd_ne ↦ if_neg fun h => hd_ne.symm h.1
   · exact fun h ↦ if_neg fun h' => h (mem_divisors.mpr ⟨h'.2, hP.ne_zero⟩)
 · apply sum_le_sum; intro a _
   by_cases h:(∏ i, a i ∣ P)
   · rw [if_pos h]
   rw [if_neg h]
   split_ifs with h'
   · apply prod_nonneg; intro i _; norm_num
   · rfl
 · apply sum_le_sum; intro a ha
   split_ifs with h
   · gcongr with i hi
     rw [if_pos]
     apply le_trans _ h
     norm_cast
     rw [←prod_erase_mul (a:=i) (h:= hi)]
     apply Nat.le_mul_of_pos_left
     rw [Fintype.mem_piFinset] at ha
     apply prod_pos; intro j _; apply pos_of_mem_divisors (ha j)
   · apply prod_nonneg; intro j _
     split_ifs
     · norm_num
     · rfl
 · rw [←sum_filter]
   gcongr
   trans (∑ d ∈ Icc 1 (floor x), (d:ℝ)⁻¹)
   · apply sum_le_sum_of_subset_of_nonneg
     · intro d; rw[mem_filter, mem_Icc]
       intro hd
       constructor
       · rw [Nat.succ_le_iff]; exact pos_of_mem_divisors hd.1
       · rw [le_floor_iff hx_pos.le]
         exact hd.2
     · norm_num
   apply sum_inv_le_log_real
   linarith
theorem sum_pow_cardDistinctFactors_le_self_mul_log_pow {P h:ℕ} (x:ℝ) (hx:1 ≤ x)
   (hP:Squarefree P) :
   (∑ d ∈ P.divisors, if ↑d ≤ x then (h:ℝ) ^ ω d else (0:ℝ)) ≤
     x * (1 + Real.log x) ^ h := by
 trans (∑ d ∈ P.divisors, x * if ↑d ≤ x then (h:ℝ) ^ ω d / d else (0:ℝ))
 · simp_rw [mul_ite, mul_zero, ←sum_filter]
   gcongr with i hi
   rw [div_eq_mul_inv, mul_comm _ (i:ℝ)⁻¹, ←mul_assoc]
   trans (1*(h:ℝ)^ω i)
   · rw [one_mul]
   gcongr
   rw [mem_filter] at hi
   rw [←div_eq_mul_inv]
   apply one_le_div (by norm_cast; apply Nat.pos_of_mem_divisors hi.1) |>.mpr hi.2
 rw [←mul_sum];
 gcongr
 apply sum_pow_cardDistinctFactors_div_self_le_log_pow x hx hP
end Aux
end
end

section
noncomputable section
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius
open Finset Real Nat Aux BoundingSieve
namespace SelbergSieve
variable (s:BoundingSieve)
section UpperBoundSieve
structure UpperBoundSieve where mk ::
 μPlus:ℕ → ℝ
 hμPlus:IsUpperMoebius μPlus
instance ubToμPlus:CoeFun UpperBoundSieve fun _ => ℕ → ℝ where coe ub := ub.μPlus
end UpperBoundSieve
section SieveLemmas
theorem siftedSum_le_mainSum_errSum_of_UpperBoundSieve (μPlus:UpperBoundSieve) :
   siftedSum (s := s) ≤ s.totalMass * mainSum (s := s) μPlus + errSum (s := s) μPlus := by
 apply siftedSum_le_mainSum_errSum_of_upperMoebius _ μPlus.hμPlus
end SieveLemmas
section LambdaSquared
private theorem lambdaSquared_eq_zero_of_support_wlog {w:ℕ → ℝ} {y:ℝ}
   (hw:∀ (d:ℕ), ¬d ^ 2 ≤ y → w d = 0)
   {d:ℕ} (hd:¬↑d ≤ y) (d1:ℕ) (d2:ℕ) (h:d = Nat.lcm d1 d2) (hle:d1 ≤ d2) :
   w d1 * w d2 = 0 := by
 rw [hw d2, mul_zero]
 by_contra hyp; apply hd
 apply le_trans _ hyp
 norm_cast
 calc _ ≤ (d1.lcm d2) := by rw [h]
     _ ≤ (d1*d2) := Nat.div_le_self _ _
     _ ≤ _       := ?_
 · rw [sq]; gcongr
theorem lambdaSquared_eq_zero_of_support (w:ℕ → ℝ) (y:ℝ)
   (hw:∀ d:ℕ, ¬d ^ 2 ≤ y → w d = 0) (d:ℕ) (hd:¬d ≤ y) :
   lambdaSquared w d = 0 := by
 dsimp only [lambdaSquared]
 by_cases hy:0 ≤ y
 swap
 · push Not at hd hy
   have:∀ d':ℕ, w d' = 0 := by
     intro d'; apply hw
     have:(0:ℝ) ≤ (d') ^ 2 := by norm_num
     linarith
   apply sum_eq_zero; intro d1 _
   apply sum_eq_zero; intro d2 _
   rw [this d1, this d2]
   simp only [mul_zero, ite_self]
 apply sum_eq_zero; intro d1 _
 apply sum_eq_zero; intro d2 _
 split_ifs with h
 swap
 · rfl
 rcases Nat.le_or_le d1 d2 with hle | hle
 · apply lambdaSquared_eq_zero_of_support_wlog hw hd d1 d2 h hle
 · rw [mul_comm]
   apply lambdaSquared_eq_zero_of_support_wlog hw hd d2 d1
     (Nat.lcm_comm d1 d2 ▸ h) hle
end LambdaSquared
end SelbergSieve
end
end

section
noncomputable section
open scoped BigOperators Classical SelbergSieve ArithmeticFunction.Moebius ArithmeticFunction.omega
open Finset Real Nat SelbergSieve.UpperBoundSieve ArithmeticFunction SelbergSieve BoundingSieve
namespace SelbergSieve
variable (s:SelbergSieve)
@[simp]
def selbergBoundingSum:ℝ :=
 ∑ l ∈ divisors s.prodPrimes, if l ^ 2 ≤ s.level then s.selbergTerms l else 0
theorem selbergBoundingSum_pos :
   0 < s.selbergBoundingSum := by
 dsimp only [selbergBoundingSum]
 rw [← sum_filter]
 apply sum_pos;
 · intro l hl
   rw [mem_filter, mem_divisors] at hl
   · apply BoundingSieve.selbergTerms_pos (hl.1.1)
 · simp_rw [Finset.Nonempty, mem_filter]; use 1
   constructor
   · apply one_mem_divisors.mpr prodPrimes_ne_zero
   rw [cast_one, one_pow]
   exact s.one_le_level
theorem selbergBoundingSum_ne_zero:s.selbergBoundingSum ≠ 0 := by
 apply _root_.ne_of_gt
 exact s.selbergBoundingSum_pos
theorem selbergBoundingSum_nonneg:0 ≤ s.selbergBoundingSum := _root_.le_of_lt s.selbergBoundingSum_pos
def selbergWeights:ℕ → ℝ := fun d =>
 if d ∣ s.prodPrimes then
   (s.nu d)⁻¹ * s.selbergTerms d * μ d * s.selbergBoundingSum⁻¹ *
     ∑ m ∈ divisors s.prodPrimes, if (d * m) ^ 2 ≤ s.level ∧ m.Coprime d then s.selbergTerms m else 0
 else 0
theorem selbergWeights_eq_zero_of_not_dvd {d:ℕ} (hd:¬ d ∣ s.prodPrimes) :
   s.selbergWeights d = 0 := by
 rw [selbergWeights, if_neg hd]
theorem selbergWeights_eq_zero (d:ℕ) (hd:¬d ^ 2 ≤ s.level) :
   s.selbergWeights d = 0 := by
 dsimp only [selbergWeights]
 split_ifs with h
 · rw [mul_eq_zero_of_right _]
   apply Finset.sum_eq_zero
   refine fun m hm => if_neg ?_
   intro hyp
   have:(d^2:ℝ) ≤ (d*m)^2 := by
     norm_cast;
     refine Nat.pow_le_pow_left ?h 2
     exact Nat.le_mul_of_pos_right _ (Nat.pos_of_mem_divisors hm)
   linarith [hyp.1]
 · rfl
theorem selbergWeights_mul_mu_nonneg (d:ℕ) (hdP:d ∣ s.prodPrimes) :
   0 ≤ s.selbergWeights d * μ d := by
 dsimp only [selbergWeights]
 rw [if_pos hdP, mul_assoc]
 trans ((μ d :ℝ)^2 * (s.nu d)⁻¹ * s.selbergTerms d * s.selbergBoundingSum⁻¹ * ∑ m ∈ divisors s.prodPrimes,
         if (d * m) ^ 2 ≤ s.level ∧ Coprime m d then s.selbergTerms m else 0)
 swap
 · apply le_of_eq; ring
 refine mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ?_ ?_) ?_) ?_) ?_
 · apply sq_nonneg
 · exact inv_nonneg.mpr (le_of_lt <| nu_pos_of_dvd_prodPrimes hdP)
 · exact le_of_lt <| BoundingSieve.selbergTerms_pos hdP
 · exact inv_nonneg.mpr s.selbergBoundingSum_nonneg
 apply sum_nonneg; intro m hm
 split_ifs with h
 · exact le_of_lt <| BoundingSieve.selbergTerms_pos (dvd_of_mem_divisors hm)
 · rfl
lemma sum_mul_subst (k n:ℕ) {f:ℕ → ℝ} (h:∀ l, l ∣ n → ¬ k ∣ l → f l = 0) :
     ∑ l ∈ n.divisors, f l
   = ∑ m ∈ n.divisors, if k*m ∣ n then f (k*m) else 0 := by
 by_cases hn: n = 0
 · simp [hn]
 by_cases hkn:k ∣ n
 swap
 · rw [sum_eq_zero, sum_eq_zero]
   · rintro m _
     rw [if_neg]
     rintro h
     apply hkn
     exact (Nat.dvd_mul_right k m).trans h
   · intro l hl; apply h l (dvd_of_mem_divisors hl)
     apply fun hkl => hkn <| hkl.trans (dvd_of_mem_divisors hl)
 trans (∑ l ∈ n.divisors, ∑ m ∈ n.divisors, if l=k*m then f l else 0)
 · rw [sum_congr rfl]; intro l hl
   by_cases hkl:k ∣ l
   swap
   · rw [h l (dvd_of_mem_divisors hl) hkl, sum_eq_zero];
     intro m _; rw [ite_id]
   rw [sum_eq_single (l/k)]
   · rw[if_pos]; rw [Nat.mul_div_cancel' hkl]
   · intro m _ hmlk
     apply if_neg; revert hmlk; contrapose!; intro hlkm
     rw [hlkm, mul_comm, Nat.mul_div_cancel];
     apply Nat.pos_of_dvd_of_pos hkn (Nat.pos_of_ne_zero hn)
   · contrapose!; intro _
     rw [mem_divisors]
     exact ⟨Trans.trans (Nat.div_dvd_of_dvd hkl) (dvd_of_mem_divisors hl), hn⟩
 · rw [sum_comm, sum_congr rfl]; intro m _
   split_ifs with hdvd
   · rw [sum_ite_eq_of_mem']
     simp only [mem_divisors, hdvd, ne_eq, hn, not_false_eq_true, and_self]
   · apply sum_eq_zero; intro l hl
     apply if_neg;
     rintro rfl
     simp only [mem_divisors, ne_eq] at hl
     exact hdvd hl.1
theorem selbergWeights_eq_dvds_sum (d:ℕ) :
   s.nu d * s.selbergWeights d =
     s.selbergBoundingSum⁻¹ * μ d *
       ∑ l ∈ divisors s.prodPrimes, if d ∣ l ∧ l ^ 2 ≤ s.level then s.selbergTerms l else 0 := by
 by_cases h_dvd:d ∣ s.prodPrimes
 swap
 · dsimp only [selbergWeights]; rw [if_neg h_dvd]
   rw [sum_eq_zero]
   · ring
   intro l hl; rw [mem_divisors] at hl
   rw [if_neg]; push Not; intro h
   exfalso; exact h_dvd (dvd_trans h hl.left)
 dsimp only [selbergWeights]
 rw [if_pos h_dvd]
 repeat rw [mul_sum]
 apply symm
 rw [sum_mul_subst d s.prodPrimes]
 · apply sum_congr rfl
   intro m hm
   rw [mul_ite_zero, ←ite_and, mul_ite_zero, mul_ite_zero]
   apply if_ctx_congr _ _ fun _ => rfl
   · rw [coprime_comm]
     constructor
     · intro h
       push_cast at h
       exact ⟨h.2.2, coprime_of_squarefree_mul
         <| Squarefree.squarefree_of_dvd h.1 s.prodPrimes_squarefree⟩
     · intro h
       push_cast
       exact ⟨ Coprime.mul_dvd_of_dvd_of_dvd h.2 h_dvd (dvd_of_mem_divisors hm),
         Nat.dvd_mul_right d m, h.1⟩
   · intro h
     trans ((s.nu d)⁻¹ * (s.nu d) * s.selbergTerms d * μ d / s.selbergBoundingSum * s.selbergTerms m)
     · rw [inv_mul_cancel₀ (nu_ne_zero h_dvd),
         (BoundingSieve.selbergTerms_isMultiplicative (s := s.toBoundingSieve)).map_mul_of_coprime <| coprime_comm.mp h.2]
       ring
     ring
 · intro l _ hdl
   rw [if_neg, mul_zero]
   push Not; intro h; contradiction
theorem selbergWeights_diagonalisation (l:ℕ) (hl:l ∈ divisors s.prodPrimes) :
   (∑ d ∈ divisors s.prodPrimes, if l ∣ d then s.nu d * s.selbergWeights d else 0) =
     if l ^ 2 ≤ s.level then s.selbergTerms l * μ l * s.selbergBoundingSum⁻¹ else 0 := by
 calc
   (∑ d ∈ divisors s.prodPrimes, if l ∣ d then s.nu d * s.selbergWeights d else 0) =
       ∑ d ∈ divisors s.prodPrimes, ∑ k ∈ divisors s.prodPrimes,
         if l ∣ d ∧ d ∣ k ∧ k ^ 2 ≤ s.level then s.selbergTerms k * s.selbergBoundingSum⁻¹ * (μ d:ℝ) else 0 := by
     apply sum_congr rfl; intro d _
     rw [selbergWeights_eq_dvds_sum, ← boole_mul, mul_sum, mul_sum]
     apply sum_congr rfl; intro k _
     rw [mul_ite_zero, ite_zero_mul_ite_zero]
     apply if_ctx_congr Iff.rfl _ (fun _ => rfl);
     intro _; ring
   _ = ∑ k ∈ divisors s.prodPrimes, if k ^ 2 ≤ s.level then
           (∑ d ∈ divisors s.prodPrimes, if l ∣ d ∧ d ∣ k then (μ d:ℝ) else 0) * s.selbergTerms k * s.selbergBoundingSum⁻¹
         else 0 := by
     rw [sum_comm]; apply sum_congr rfl; intro k _
     apply symm
     rw [← boole_mul, sum_mul, sum_mul, mul_sum, sum_congr rfl]
     intro d _
     rw [ite_zero_mul, ite_zero_mul, ite_zero_mul, one_mul, ←ite_and]
     apply if_ctx_congr _ _ (fun _ => rfl)
     · tauto
     intro _; ring
   _ = if l ^ 2 ≤ s.level then s.selbergTerms l * μ l * s.selbergBoundingSum⁻¹ else 0 := by
     rw [← sum_ite_eq_of_mem' (divisors s.prodPrimes) l (fun _ => if l^2 ≤ s.level then s.selbergTerms l * μ l * s.selbergBoundingSum⁻¹ else 0) hl]
     apply sum_congr rfl; intro k hk
     rw [Aux.moebius_inv_dvd_lower_bound_real s.prodPrimes_squarefree l _ (dvd_of_mem_divisors hk),
       ←ite_and, ite_zero_mul, ite_zero_mul, ← ite_and]
     apply if_ctx_congr _ _ fun _ => rfl
     · rw [and_comm, eq_comm]; apply and_congr_right
       intro heq; rw [heq]
     · intro h; rw [h.1]; ring
def selbergMuPlus:ℕ → ℝ :=
 lambdaSquared s.selbergWeights
theorem weight_one_of_selberg:s.selbergWeights 1 = 1 := by
 dsimp only [selbergWeights]
 rw [if_pos (one_dvd s.prodPrimes), s.nu_mult.left, (BoundingSieve.selbergTerms_isMultiplicative (s := s.toBoundingSieve)).map_one]
 simp only [inv_one, mul_one, isUnit_one, IsUnit.squarefree, moebius_apply_of_squarefree,
   cardFactors_one, _root_.pow_zero, Int.cast_one, selbergBoundingSum, one_mul,
   coprime_one_right_eq_true, and_true, cast_one]
 rw [inv_mul_cancel₀]
 convert! s.selbergBoundingSum_ne_zero
theorem selbergμPlus_eq_zero (d:ℕ) (hd:¬d ≤ s.level):s.selbergMuPlus d = 0 := by
 apply lambdaSquared_eq_zero_of_support _ s.level _ d hd
 apply s.selbergWeights_eq_zero
def selbergUbSieve:UpperBoundSieve :=
 ⟨s.selbergMuPlus, BoundingSieve.upperMoebius_lambdaSquared s.selbergWeights (s.weight_one_of_selberg)⟩
theorem mainSum_eq_diag_quad_form :
   mainSum (s := s.toBoundingSieve) s.selbergMuPlus =
     ∑ l ∈ divisors s.prodPrimes,
       1 / s.selbergTerms l *
         (∑ d ∈ divisors s.prodPrimes, if l ∣ d then s.nu d * s.selbergWeights d else 0) ^ 2 :=
 by simpa only [one_div,selbergMuPlus] using s.toBoundingSieve.mainSum_lambdaSquared_eq_sum_mul_sum_sq s.selbergWeights
theorem selberg_bound_simple_mainSum :
   mainSum (s := s.toBoundingSieve) s.selbergMuPlus = s.selbergBoundingSum⁻¹ := by
 rw [mainSum_eq_diag_quad_form]
 trans (∑ l ∈ divisors s.prodPrimes, (if l ^ 2 ≤ s.level then s.selbergTerms l * (s.selbergBoundingSum⁻¹) ^ 2 else 0))
 · apply sum_congr rfl; intro l hl
   rw [s.selbergWeights_diagonalisation l hl, ite_pow, zero_pow two_ne_zero, mul_ite_zero]
   apply if_congr Iff.rfl _ rfl
   trans (1/s.selbergTerms l * s.selbergTerms l * s.selbergTerms l * (μ l:ℝ)^2  * (s.selbergBoundingSum⁻¹) ^ 2)
   · ring
   norm_cast; rw [moebius_sq_eq_one_of_squarefree <| squarefree_of_mem_divisors_prodPrimes hl]
   rw [one_div_mul_cancel <| _root_.ne_of_gt <| BoundingSieve.selbergTerms_pos <| dvd_of_mem_divisors hl]
   ring
 conv => {lhs; congr; {skip}; {ext i; rw [← ite_zero_mul]}}
 dsimp only [selbergBoundingSum]
 rw [←sum_mul, sq, ←mul_assoc, mul_inv_cancel₀]
 · ring
 · apply _root_.ne_of_gt; apply selbergBoundingSum_pos
lemma eq_gcd_mul_of_dvd_of_coprime {k d m:ℕ} (hkd:k ∣ d) (hmd:Coprime m d) (hk:k ≠ 0) :
   k = d.gcd (k*m) := by
 obtain ⟨r, hr⟩ := hkd
 have hrdvd:r ∣ d := by use k; rw [mul_comm]; exact hr
 apply symm; rw [hr, Nat.gcd_mul_left, mul_eq_left₀ hk, Nat.gcd_comm]
 apply Coprime.coprime_dvd_right hrdvd hmd
private lemma _helper {k m d:ℕ} (hkd:k ∣ d) (hk:k ∈ divisors s.prodPrimes) (hm:m ∈ divisors s.prodPrimes) :
   k * m ∣ s.prodPrimes ∧ k = Nat.gcd d (k * m) ∧ (k * m) ^ 2 ≤ s.level ↔
   (k * m) ^ 2 ≤ s.level ∧ Coprime m d := by
 constructor
 · intro h
   constructor
   · exact h.2.2
   · obtain ⟨r, hr⟩ := hkd
     rw [hr, Nat.gcd_mul_left, eq_comm, mul_eq_left₀ (by rintro rfl; simp at hk ⊢)] at h
     rw [hr, coprime_comm]; apply Coprime.mul_left
     · apply coprime_of_squarefree_mul <| Squarefree.squarefree_of_dvd h.1 s.prodPrimes_squarefree
     · exact h.2.1
 · intro h
   constructor
   · apply Nat.Coprime.mul_dvd_of_dvd_of_dvd
     · rw [coprime_comm]; exact Coprime.coprime_dvd_right hkd h.2
     · exact dvd_of_mem_divisors hk
     · exact dvd_of_mem_divisors hm
   constructor
   · exact eq_gcd_mul_of_dvd_of_coprime hkd h.2 (by rintro rfl; simp at hk ⊢)
   · exact h.1
theorem selbergBoundingSum_ge {d:ℕ} (hdP:d ∣ s.prodPrimes) :
   s.selbergBoundingSum ≥ s.selbergWeights d * ↑(μ d) * s.selbergBoundingSum := by
 calc
 _ = (∑ k ∈ divisors s.prodPrimes, ∑ l ∈ divisors s.prodPrimes, if k = d.gcd l ∧ l ^ 2 ≤ s.level then s.selbergTerms l else 0) := by
   dsimp only [selbergBoundingSum]
   rw [sum_comm, sum_congr rfl]; intro l _
   simp_rw [ite_and]
   rw [sum_ite_eq_of_mem']
   · rw [mem_divisors]
     exact ⟨(Nat.gcd_dvd_left d l).trans (hdP), prodPrimes_ne_zero⟩
 _ = (∑ k ∈ divisors s.prodPrimes,
         if k ∣ d then
           s.selbergTerms k * ∑ m ∈ divisors s.prodPrimes, if (k * m) ^ 2 ≤ s.level ∧ m.Coprime d then s.selbergTerms m else 0
         else 0) := by
   apply sum_congr rfl; intro k hk
   rw [mul_sum]
   split_ifs with hkd
   swap
   · rw [sum_eq_zero]; intro l _
     rw [if_neg]
     push Not; intro h; exfalso
     rw [h] at hkd
     exact hkd <| Nat.gcd_dvd_left d l
   rw [sum_mul_subst k s.prodPrimes, sum_congr rfl]
   · intro m hm
     rw [mul_ite_zero, ← ite_and]
     apply if_ctx_congr _ _ fun _ => rfl
     · exact_mod_cast s._helper hkd hk hm
     · intro h
       apply (BoundingSieve.selbergTerms_isMultiplicative (s := s.toBoundingSieve)).map_mul_of_coprime
       rw [gcd_comm]; apply h.2.coprime_dvd_right hkd
   · intro l _ hkl; apply if_neg
     push Not; intro h; exfalso
     rw [h] at hkl; exact hkl (Nat.gcd_dvd_right d l)
 _ ≥ (∑ k ∈ divisors s.prodPrimes, if k ∣ d
         then s.selbergTerms k * ∑ m ∈ divisors s.prodPrimes, if (d * m) ^ 2 ≤ s.level ∧ m.Coprime d then s.selbergTerms m else 0
         else 0 ) := by
   apply sum_le_sum; intro k _
   split_ifs with hkd
   swap
   · rfl
   apply mul_le_mul le_rfl _ _ (le_of_lt <| BoundingSieve.selbergTerms_pos <| hkd.trans hdP)
   · apply sum_le_sum; intro m hm
     split_ifs with h h' h'
     · rfl
     · exfalso; apply h'
       refine ⟨?_, h.2⟩
       · trans ((d*m)^2:ℝ)
         · norm_cast; gcongr
           refine Nat.le_of_dvd ?_ hkd
           apply Nat.pos_of_ne_zero; apply ne_zero_of_dvd_ne_zero prodPrimes_ne_zero hdP
         exact h.1
     · refine le_of_lt <| BoundingSieve.selbergTerms_pos <| dvd_of_mem_divisors hm
     · rfl
   apply sum_nonneg; intro m hm
   split_ifs
   · apply le_of_lt <| BoundingSieve.selbergTerms_pos <| dvd_of_mem_divisors hm
   · rfl
 _ = _ := by
   conv => enter [1, 2, k]; rw [← ite_zero_mul]
   rw [←sum_mul, BoundingSieve.sum_divisors_selbergTerms_eq_selbergTerms_mul_nu_inv hdP]
   trans (s.selbergBoundingSum * s.selbergBoundingSum⁻¹ * (μ d:ℝ)^2 * (s.nu d)⁻¹ * s.selbergTerms d * (∑ m ∈ divisors s.prodPrimes, if (d*m) ^ 2 ≤ s.level ∧
     Coprime m d then s.selbergTerms m else 0))
   · rw [mul_inv_cancel₀, ←Int.cast_pow, moebius_sq_eq_one_of_squarefree]
     · ring
     · exact Squarefree.squarefree_of_dvd hdP s.prodPrimes_squarefree
     · exact _root_.ne_of_gt <| s.selbergBoundingSum_pos
   dsimp only [selbergWeights]; rw [if_pos hdP]
   ring
theorem selberg_bound_weights (d:ℕ):|s.selbergWeights d| ≤ 1 := by
 by_cases hdP:d ∣ s.prodPrimes
 swap
 · rw [s.selbergWeights_eq_zero_of_not_dvd hdP]; simp only [zero_le_one, abs_zero]
 have:1*s.selbergBoundingSum ≥ s.selbergWeights d * ↑(μ d) * s.selbergBoundingSum := by
   rw[one_mul]
   exact s.selbergBoundingSum_ge hdP
 replace this:s.selbergWeights d * μ d ≤ 1 := by
   apply le_of_mul_le_mul_of_pos_right this (s.selbergBoundingSum_pos)
 convert this using 1
 rw [← abs_of_nonneg <| s.selbergWeights_mul_mu_nonneg d hdP,
   abs_mul, ←Int.cast_abs, abs_moebius_eq_one_of_squarefree <|
   (s.prodPrimes_squarefree.squarefree_of_dvd hdP), Int.cast_one, mul_one]
theorem selberg_bound_muPlus (n:ℕ) (hn:n ∈ divisors s.prodPrimes) :
   |s.selbergMuPlus n| ≤ (3:ℝ) ^ ω n := by
 let f:ℕ → ℕ → ℝ := fun x z:ℕ => if n = x.lcm z then 1 else 0
 dsimp only [selbergMuPlus, lambdaSquared]
 calc
   |∑ d1 ∈ n.divisors, ∑ d2 ∈ n.divisors, if n = d1.lcm d2 then s.selbergWeights d1 * s.selbergWeights d2 else 0| ≤
       ∑ d1 ∈ n.divisors, |∑ d2 ∈ n.divisors, if n = d1.lcm d2 then s.selbergWeights d1 * s.selbergWeights d2 else 0| := ?_
   _ ≤ ∑ d1 ∈ n.divisors, ∑ d2 ∈ n.divisors, |if n = d1.lcm d2 then s.selbergWeights d1 * s.selbergWeights d2 else 0| := ?_
   _ ≤ ∑ d1 ∈ n.divisors, ∑ d2 ∈ n.divisors, f d1 d2 := ?_
   _ = (n.divisors ×ˢ n.divisors).sum fun p => f p.fst p.snd := ?_
   _ = Finset.card ((n.divisors ×ˢ n.divisors).filter fun p:ℕ × ℕ => n = p.fst.lcm p.snd) := ?_
   _ = (3:ℕ) ^ ω n := ?_
   _ = (3:ℝ) ^ ω n := ?_
 · apply abs_sum_le_sum_abs
 · gcongr; apply abs_sum_le_sum_abs
 · gcongr with d1 _ d2
   rw [apply_ite abs, abs_zero, abs_mul]
   simp only [f]
   by_cases h:n = d1.lcm d2
   · rw [if_pos h, if_pos h]
     exact (mul_le_of_le_one_left (abs_nonneg <| s.selbergWeights d2) (s.selberg_bound_weights d1)).trans
       (s.selberg_bound_weights d2)
   rw [if_neg h, if_neg h]
 · rw [← Finset.sum_product']
 · rw [← sum_filter, Finset.sum_const, smul_one_eq_cast]
 · norm_cast
   simp [← card_pair_lcm_eq (squarefree_of_mem_divisors_prodPrimes hn), eq_comm]
 norm_num
theorem selberg_bound_simple_errSum :
   errSum (s := s.toBoundingSieve) s.selbergMuPlus ≤
     ∑ d ∈ divisors s.prodPrimes, if (d:ℝ) ≤ s.level then (3:ℝ) ^ ω d * |(BoundingSieve.rem (s := s.toBoundingSieve)) d| else 0 := by
 dsimp only [errSum]
 gcongr with d hd
 split_ifs with h
 · apply mul_le_mul _ le_rfl (abs_nonneg <| (BoundingSieve.rem (s := s.toBoundingSieve)) d) (pow_nonneg _ <| ω d)
   · apply s.selberg_bound_muPlus d hd
   · norm_num
 · rw [s.selbergμPlus_eq_zero d h, abs_zero, zero_mul]
theorem selberg_bound_simple :
   siftedSum (s := s.toBoundingSieve) ≤
     s.totalMass / s.selbergBoundingSum +
       ∑ d ∈ divisors s.prodPrimes, if (d:ℝ) ≤ s.level then (3:ℝ) ^ ω d * |(BoundingSieve.rem (s := s.toBoundingSieve)) d| else 0 := by
 let μPlus := s.selbergUbSieve
 calc
   siftedSum ≤ s.totalMass * mainSum μPlus + errSum μPlus :=
     siftedSum_le_mainSum_errSum_of_UpperBoundSieve _ μPlus
   _ ≤ _ := ?_
 gcongr
 · erw [s.selberg_bound_simple_mainSum, div_eq_mul_inv]
 · apply s.selberg_bound_simple_errSum
end SelbergSieve
end
end

section
open scoped Nat ArithmeticFunction BigOperators Classical ArithmeticFunction.zeta
 ArithmeticFunction.omega
open BoundingSieve SelbergSieve
noncomputable section
namespace Sieve
lemma prodDistinctPrimes_squarefree (s:Finset ℕ) (h:∀ p ∈ s, p.Prime) :
   Squarefree (∏ p ∈ s, p) := by
 refine Iff.mpr Nat.squarefree_iff_prime_squarefree ?_
 intro p hp; by_contra h_dvd
 by_cases hps:p ∈ s
 · rw [←Finset.mul_prod_erase (a:=p) (h := hps), mul_dvd_mul_iff_left (Nat.Prime.ne_zero hp)]
     at h_dvd
   obtain ⟨q, hq⟩ := hp.prime.exists_mem_finset_dvd h_dvd
   rw [Finset.mem_erase] at hq
   exact hq.1.1 <| symm <| (Nat.prime_dvd_prime_iff_eq hp (h q hq.1.2)).mp hq.2
 · have:p ∣ ∏ p ∈ s, p := Trans.trans (dvd_mul_right p p) h_dvd
   obtain ⟨q, hq⟩ := hp.prime.exists_mem_finset_dvd this
   have heq:p = q := by
     rw [←Nat.prime_dvd_prime_iff_eq hp (h q hq.1)]
     exact hq.2
   rw [heq] at hps; exact hps hq.1
def CompletelyMultiplicative (f:ArithmeticFunction ℝ):Prop :=
 f 1 = 1 ∧ ∀ a b, f (a*b) = f a * f b
namespace CompletelyMultiplicative
open ArithmeticFunction
theorem zeta:CompletelyMultiplicative ζ := by
 unfold CompletelyMultiplicative
 simp_rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, one_ne_zero, ite_false,
   mul_eq_zero, Nat.cast_ite, Nat.cast_one, CharP.cast_eq_zero, mul_ite, mul_zero, mul_one,
   true_and, ← ite_or, or_comm, implies_true]
theorem id:CompletelyMultiplicative ArithmeticFunction.id := by
   constructor <;> simp
theorem pmul (f g:ArithmeticFunction ℝ) (hf:CompletelyMultiplicative f)
   (hg:CompletelyMultiplicative g) :
   CompletelyMultiplicative (ArithmeticFunction.pmul f g) := by
 constructor
 · rw [pmul_apply, hf.1, hg.1, mul_one]
 intro a b
 simp_rw [pmul_apply, hf.2, hg.2]; ring
theorem pdiv {f g:ArithmeticFunction ℝ} (hf:CompletelyMultiplicative f)
   (hg:CompletelyMultiplicative g) :
   CompletelyMultiplicative (ArithmeticFunction.pdiv f g) := by
 constructor
 · rw [pdiv_apply, hf.1, hg.1, div_one]
 intro a b
 simp_rw [pdiv_apply, hf.2, hg.2]; ring
theorem isMultiplicative {f:ArithmeticFunction ℝ} (hf:CompletelyMultiplicative f) :
   ArithmeticFunction.IsMultiplicative f :=
 ⟨hf.1, fun _ => hf.2 _ _⟩
theorem apply_pow (f:ArithmeticFunction ℝ) (hf:CompletelyMultiplicative f) (a n:ℕ) :
   f (a^n) = f a ^ n := by
 induction n with
 | zero => simp_rw [pow_zero, hf.1]
 | succ n' ih => simp_rw [pow_succ, hf.2, ih]
end CompletelyMultiplicative
theorem prod_factors_one_div_compMult_ge (M:ℕ) (f:ArithmeticFunction ℝ)
   (hf:CompletelyMultiplicative f) (hf_nonneg:∀ n, 0 ≤ f n) (d:ℕ) (hd:Squarefree d)
   (hf_size:∀ n, n.Prime → n ∣ d → f n < 1) :
   f d * ∏ p ∈ d.primeFactors, 1 / (1 - f p)
   ≥ ∏ p ∈ d.primeFactors, ∑ n ∈ Finset.Icc 1 M, f (p^n) := by
 calc f d * ∏ p ∈ d.primeFactors, 1 / (1 - f p)
   = ∏ p ∈ d.primeFactors, f p / (1 - f p)                 := by
       conv => { lhs; congr; rw [←Nat.prod_primeFactors_of_squarefree hd] }
       rw [hf.isMultiplicative.map_prod_of_subset_primeFactors _ _ subset_rfl,
         ←Finset.prod_mul_distrib]
       simp_rw[one_div, div_eq_mul_inv]
 _ ≥ ∏ p ∈ d.primeFactors, ∑ n ∈ Finset.Icc 1 M, (f p)^n  := by
   gcongr with p hp
   · exact fun p _ => Finset.sum_nonneg fun n _ => pow_nonneg (hf_nonneg p) n
   rw [Nat.mem_primeFactors_of_ne_zero hd.ne_zero] at hp
   rw [← Finset.Ico_add_one_right_eq_Icc, geom_sum_Ico,
     ← mul_div_mul_left (c := (-1:ℝ)) (f p ^ (M + 1) - f p ^ 1)]
   · gcongr
     · apply hf_nonneg
     · linarith [hf_size p hp.1 hp.2]
     · rw [pow_one]
       have:0 ≤ f p ^ (M + 1) := by
         apply pow_nonneg
         apply hf_nonneg
       linarith only [this]
     · linarith only
   · norm_num
   · apply ne_of_lt <| hf_size p hp.1 hp.2
   · apply Nat.succ_le_iff.mpr (Nat.succ_pos _)
 _ = ∏ p ∈ d.primeFactors, ∑ n ∈ Finset.Icc 1 M, f (p^n)  := by
    simp_rw [hf.apply_pow]
theorem prod_factors_sum_pow_compMult (M:ℕ) (hM:M ≠ 0) (f:ArithmeticFunction ℝ)
   (hf:CompletelyMultiplicative f) (d:ℕ) (hd:Squarefree d) :
   ∏ p ∈ d.primeFactors, ∑ n ∈ Finset.Icc 1 M, f (p^n)
   = ∑ m ∈ (d^M).divisors.filter (d ∣ ·), f m := by
 rw [Finset.prod_sum]
 let i:(a:_) → (ha:a ∈ Finset.pi d.primeFactors fun p => Finset.Icc 1 M) → ℕ :=
   fun a _ => ∏ p ∈ d.primeFactors.attach, p.1 ^ (a p p.2)
 have hfact_i:∀ a ha,
     ∀ p , Nat.factorization (i a ha) p = if hp:p ∈ d.primeFactors then a p hp else 0 := by
   intro a ha p
   by_cases hp:p ∈ d.primeFactors
   · rw [dif_pos hp, Nat.factorization_prod, Finset.sum_apply',
       Finset.sum_eq_single ⟨p, hp⟩, Nat.factorization_pow, Finsupp.smul_apply,
       Nat.Prime.factorization_self (Nat.prime_of_mem_primeFactorsList <| List.mem_toFinset.mp hp)]
     · ring
     · intro q _ hq
       rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_zero]; right
       apply Nat.factorization_eq_zero_of_not_dvd
       rw [Nat.Prime.dvd_iff_eq, ← exists_eq_subtype_mk_iff]
       · push Not
         exact fun _ => hq
       · exact Nat.prime_of_mem_primeFactorsList <| List.mem_toFinset.mp q.2
       · exact (Nat.prime_of_mem_primeFactorsList <| List.mem_toFinset.mp hp).ne_one
     · intro h
       exfalso
       exact h (Finset.mem_attach _ _)
     · exact fun q _ => pow_ne_zero _ (ne_of_gt (Nat.pos_of_mem_primeFactorsList
         (List.mem_toFinset.mp q.2)))
   · rw [dif_neg hp]
     by_cases hpp:p.Prime
     swap
     · apply Nat.factorization_eq_zero_of_not_prime _ hpp
     apply Nat.factorization_eq_zero_of_not_dvd
     intro hp_dvd
     obtain ⟨⟨q, hq⟩, _, hp_dvd_pow⟩ := Prime.exists_mem_finset_dvd hpp.prime hp_dvd
     apply hp
     rw [Nat.mem_primeFactors]
     constructor
     · exact hpp
     refine ⟨?_, hd.ne_zero⟩
     trans q
     · apply Nat.Prime.dvd_of_dvd_pow hpp hp_dvd_pow
     · apply Nat.dvd_of_mem_primeFactorsList <| List.mem_toFinset.mp hq
 have hi_ne_zero:∀ (a:_) (ha:a ∈ Finset.pi d.primeFactors fun _p => Finset.Icc 1 M),
     i a ha ≠ 0 := by
   intro a ha
   erw [Finset.prod_ne_zero_iff]
   exact fun p _ => pow_ne_zero _ (ne_of_gt (Nat.pos_of_mem_primeFactorsList
     (List.mem_toFinset.mp p.property)))
 have hi:∀ (a:_) (ha:a ∈ Finset.pi d.primeFactors fun _p => Finset.Icc 1 M),
     i a ha ∈ (d^M).divisors.filter (d ∣ ·) := by
   intro a ha
   rw [Finset.mem_filter, Nat.mem_divisors, ←Nat.factorization_le_iff_dvd hd.ne_zero
     (hi_ne_zero a ha),← Nat.factorization_le_iff_dvd (hi_ne_zero a ha) (pow_ne_zero _ hd.ne_zero)]
   constructor; constructor
   · rw [Finsupp.le_iff]; intro p _
     rw [hfact_i a ha]
     by_cases hp:p ∈ d.primeFactors
     · rw [dif_pos hp]
       rw [Nat.factorization_pow, Finsupp.smul_apply]
       simp_rw [Finset.mem_pi, Finset.mem_Icc] at ha
       trans (M • 1)
       · norm_num
         exact (ha p hp).2
       · gcongr
         rw [Nat.mem_primeFactors_of_ne_zero hd.ne_zero] at hp
         rw [←Nat.Prime.dvd_iff_one_le_factorization hp.1 hd.ne_zero]
         exact hp.2
     · rw [dif_neg hp]; norm_num
   · apply pow_ne_zero _ hd.ne_zero
   · rw [Finsupp.le_iff]; intro p hp
     rw [Nat.support_factorization] at hp
     rw [hfact_i a ha]
     rw [dif_pos hp]
     trans 1
     · exact hd.natFactorization_le_one p
     simp_rw [Finset.mem_pi, Finset.mem_Icc] at ha
     exact (ha p hp).1
 have h:∀ (a:_) (ha:a ∈ Finset.pi d.primeFactors fun _p => Finset.Icc 1 M),
     ∏ p ∈ d.primeFactors.attach, f (p.1 ^ (a p p.2)) = f (i a ha) := by
   intro a ha
   apply symm
   apply hf.isMultiplicative.map_prod
   intro x _ y _ hxy
   simp_rw [Finset.mem_pi, Finset.mem_Icc, Nat.succ_le_iff] at ha
   apply (Nat.coprime_pow_left_iff (ha x x.2).1 ..).mpr
   apply (Nat.coprime_pow_right_iff (ha y y.2).1 ..).mpr
   have hxp := Nat.prime_of_mem_primeFactorsList (List.mem_toFinset.mp x.2)
   rw [Nat.Prime.coprime_iff_not_dvd hxp]
   rw [Nat.prime_dvd_prime_iff_eq hxp <| Nat.prime_of_mem_primeFactorsList
     (List.mem_toFinset.mp y.2)]
   exact fun hc => hxy (Subtype.ext hc)
 have i_inj:∀ a ha b hb, i a ha = i b hb → a = b := by
   intro a ha b hb hiab
   apply_fun Nat.factorization at hiab
   ext p hp
   obtain hiabp := DFunLike.ext_iff.mp hiab p
   rw [hfact_i a ha, hfact_i b hb, dif_pos hp, dif_pos hp] at hiabp
   exact hiabp
 have i_surj:∀ (b:ℕ), b ∈ (d^M).divisors.filter (d ∣ ·) → ∃ a ha, i a ha = b := by
   intro b hb
   have h:(fun p _ => b.factorization p) ∈ Finset.pi d.primeFactors fun p => Finset.Icc 1 M := by
     rw [Finset.mem_pi]; intro p hp
     rw [Finset.mem_Icc]
     rw [Finset.mem_filter] at hb
     have hb_ne_zero:b ≠ 0 := ne_of_gt <| Nat.pos_of_mem_divisors hb.1
     have hpp:p.Prime := Nat.prime_of_mem_primeFactors hp
     constructor
     · rw [←Nat.Prime.dvd_iff_one_le_factorization hpp hb_ne_zero]
       · exact Trans.trans (Nat.dvd_of_mem_primeFactors hp) hb.2
     · rw [Nat.mem_divisors] at hb
       trans Nat.factorization (d^M) p
       · exact (Nat.factorization_le_iff_dvd hb_ne_zero hb.left.right).mpr hb.left.left p
       rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
       have:d.factorization p ≤ 1 := by
         apply hd.natFactorization_le_one
       exact (mul_le_iff_le_one_right (Nat.pos_of_ne_zero hM)).mpr this
   use (fun p _ => Nat.factorization b p)
   use h
   apply Nat.eq_of_factorization_eq
   · apply hi_ne_zero _ h
   · exact ne_of_gt <| Nat.pos_of_mem_divisors (Finset.mem_filter.mp hb).1
   intro p
   rw [hfact_i (fun p _ => (Nat.factorization b) p) h p]
   rw [Finset.mem_filter, Nat.mem_divisors] at hb
   by_cases hp:p ∈ d.primeFactors
   · rw [dif_pos hp]
   · rw [dif_neg hp, eq_comm, Nat.factorization_eq_zero_iff, ←or_assoc]
     rw [Nat.mem_primeFactors] at hp
     left
     push Not at hp
     by_cases hpp:p.Prime
     · right; intro h
       apply absurd (hp hpp)
       push Not
       exact ⟨hpp.dvd_of_dvd_pow (h.trans hb.1.1), hd.ne_zero⟩
     · left; exact hpp
 exact Finset.sum_bij i hi i_inj i_surj h
theorem prod_primes_dvd_of_dvd (P:ℕ) {s:Finset ℕ} (h:∀ p ∈ s, p ∣ P) (h':∀ p ∈ s, p.Prime) :
   ∏ p ∈ s, p ∣ P := by
 simp_rw [Nat.prime_iff] at h'
 apply Finset.prod_primes_dvd _ h' h
lemma sqrt_le_self (x:ℝ) (hx:1 ≤ x):Real.sqrt x ≤ x := by
 refine Iff.mpr Real.sqrt_le_iff ?_
 constructor
 · linarith
 refine le_self_pow₀ hx ?right.h
 norm_num
lemma Nat.squarefree_dvd_pow (a b N:ℕ) (ha:Squarefree a) (hab:a ∣ b ^ N):a ∣ b := by
 by_cases hN:N=0
 · rw [hN, pow_zero, Nat.dvd_one] at hab
   rw [hab]; simp
 rw [Squarefree.dvd_pow_iff_dvd ha hN] at hab
 exact hab
open ArithmeticFunction
theorem selbergBoundingSum_ge_sum_div_coprime (s:SelbergSieve) (q:ℕ)
   (hP:∀ p:ℕ, p.Prime → (p:ℝ) ≤ s.level → ¬ p ∣ q → p ∣ s.prodPrimes)
   (hnu:CompletelyMultiplicative s.nu) (hnu_nonneg:∀ n, 0 ≤ s.nu n)
   (hnu_lt:∀ p, p.Prime → p ∣ s.prodPrimes → s.nu p < 1) :
   s.selbergBoundingSum ≥ ∑ m ∈ (Finset.Icc 1 (Nat.floor <| Real.sqrt s.level)).filter
     (fun m => m.Coprime q), s.nu m := by
 unfold selbergBoundingSum
 calc ∑ l ∈ s.prodPrimes.divisors, (if l ^ 2 ≤ s.level then s.toBoundingSieve.selbergTerms l else 0)
    ≥ ∑ l ∈ s.prodPrimes.divisors.filter (fun (l:ℕ) => l^2 ≤ s.level),
       ∑ m ∈ (l^(Nat.floor s.level)).divisors.filter (l ∣ ·), s.nu m         := ?_
  _ ≥ ∑ m ∈ (Finset.Icc 1 (Nat.floor <| Real.sqrt s.level)).filter
         (fun m => m.Coprime q), s.nu m := ?_
 · rw [←Finset.sum_filter]; apply Finset.sum_le_sum; intro l hl
   rw [Finset.mem_filter, Nat.mem_divisors] at hl
   have hlsq:Squarefree l := Squarefree.squarefree_of_dvd hl.1.1 s.prodPrimes_squarefree
   trans (∏ p ∈ l.primeFactors, ∑ n ∈ Finset.Icc 1 (Nat.floor s.level), s.nu (p^n))
   · rw [prod_factors_sum_pow_compMult (Nat.floor s.level) _ s.nu]
     · exact hnu
     · exact hlsq
     · rw [ne_eq, Nat.floor_eq_zero, not_lt]
       exact s.one_le_level
   rw [BoundingSieve.selbergTerms_apply l]
   simp_rw [← one_div]
   apply prod_factors_one_div_compMult_ge _ _ hnu _ _ hlsq
   · intro p hpp hpl
     apply hnu_lt p hpp (Trans.trans hpl hl.1.1)
   · exact hnu_nonneg
 rw [←Finset.sum_biUnion]
 · apply Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => hnu_nonneg _)
   intro m hm'
   rw [Finset.mem_filter] at hm'
   obtain ⟨hm, hmq⟩ := hm'
   have hprod_pos:0 < (∏ p ∈ m.primeFactors, p) := by
     apply Finset.prod_pos;
     intro p hp; exact Nat.pos_of_mem_primeFactorsList <| List.mem_toFinset.mp hp
   have hprod_ne_zero: (∏ p ∈ m.primeFactors, p) ^ ⌊s.level⌋₊ ≠ 0 := by
     apply pow_ne_zero; apply ne_of_gt; apply hprod_pos
   rw [Finset.mem_biUnion]; simp_rw [Finset.mem_filter, Nat.mem_divisors]
   rw [Finset.mem_Icc, Nat.le_floor_iff] at hm
   · have hm_ne_zero:m ≠ 0 := by
       exact ne_of_gt <| Nat.succ_le_iff.mp hm.1
     use ∏ p ∈ m.primeFactors, p
     constructor; constructor; constructor
     · apply prod_primes_dvd_of_dvd <;> intro p hp
       · refine hP p (Nat.prime_of_mem_primeFactors hp) ?_ ?_
         · trans (m:ℝ)
           · exact_mod_cast Nat.le_of_mem_primeFactors hp
           trans (Real.sqrt s.level)
           · exact hm.2
           apply sqrt_le_self s.level s.one_le_level
         · intro hpq
           have hcop:p.Coprime q := hmq.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp)
           exact (Nat.prime_of_mem_primeFactors hp).one_lt.ne' (hcop.eq_one_of_dvd hpq)
       exact Nat.prime_of_mem_primeFactors hp
     · exact prodPrimes_ne_zero
     · rw [←Real.sqrt_le_sqrt_iff (by linarith only [s.one_le_level]), Real.sqrt_sq]
       · trans (m:ℝ)
         · norm_cast; apply Nat.le_of_dvd (Nat.succ_le_iff.mp hm.1)
           exact Nat.prod_primeFactors_dvd m
         exact hm.2
       apply le_of_lt; norm_cast
     constructor; constructor
     · rw [←Nat.factorization_le_iff_dvd _ hprod_ne_zero, Nat.factorization_pow]
       · intro p
         have hy_mul_prod_nonneg :
             0 ≤ ⌊s.level⌋₊ * (Nat.factorization (∏ p ∈ m.primeFactors, p)) p := by
           apply mul_nonneg
           · apply Nat.le_floor; norm_cast; linarith only [s.one_le_level]
           · norm_num
         trans (Nat.factorization m) p * 1
         · rw [mul_one]
         rw [Finsupp.smul_apply, smul_eq_mul]
         by_cases hpp:p.Prime
         swap
         · rw [Nat.factorization_eq_zero_of_not_prime _ hpp, zero_mul]; exact hy_mul_prod_nonneg
         by_cases hpdvd:p ∣ m
         swap
         · rw [Nat.factorization_eq_zero_of_not_dvd hpdvd, zero_mul]; exact hy_mul_prod_nonneg
         apply mul_le_mul
         · trans m
           · apply le_of_lt <| Nat.factorization_lt _ _
             apply hm_ne_zero
           apply Nat.le_floor
           refine le_trans hm.2 ?_
           apply sqrt_le_self _ s.one_le_level
         · rw [←Nat.Prime.pow_dvd_iff_le_factorization hpp <| ne_of_gt hprod_pos, pow_one]
           apply Finset.dvd_prod_of_mem
           rw [Nat.mem_primeFactors]
           exact ⟨hpp, hpdvd, hm_ne_zero⟩
         · norm_num
         · norm_num
       exact hm_ne_zero
     · exact hprod_ne_zero
     · exact Nat.prod_primeFactors_dvd m
   · apply Real.sqrt_nonneg
 · intro i hi j hj hij t hti htj x hx
   simp only [Finset.bot_eq_empty, Finset.notMem_empty]
   specialize hti hx
   specialize htj hx
   simp_rw [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at *
   have h:∀ i j {n}, i ∣ s.prodPrimes → i ∣ x → x ∣ j ^ n → i ∣ j := by
     intro i j n hiP hix hij
     apply Nat.squarefree_dvd_pow i j n (squarefree_of_dvd_prodPrimes hiP)
     exact Trans.trans hix hij
   have hidvdj:i ∣ j := by
     apply h i j hi.1.1 hti.2 htj.1.1
   have hjdvdi:j ∣ i := by
     apply h j i hj.1.1 htj.2 hti.1.1
   exact hij <| Nat.dvd_antisymm hidvdj hjdvdi
theorem rem_sum_le_of_const_of_dvd (s:SelbergSieve) (C:ℝ)
   (hrem:∀ d ∈ s.prodPrimes.divisors, |rem (s := s.toBoundingSieve) d| ≤ C) :
   ∑ d ∈ s.prodPrimes.divisors,
       (if (d:ℝ) ≤ s.level then (3:ℝ) ^ ω d * |rem (s := s.toBoundingSieve) d| else 0)
     ≤ C * s.level * (1+Real.log s.level)^3 := by
 rw [←Finset.sum_filter]
 trans (∑ d ∈  Finset.filter (fun d:ℕ => ↑d ≤ s.level) (s.prodPrimes.divisors),  3 ^ ω d * C )
 · gcongr with d hd
   rw [Finset.mem_filter] at hd
   exact hrem d hd.1
 rw [←Finset.sum_mul, mul_comm, mul_assoc]
 gcongr
 · have h1:1 ∈ s.prodPrimes.divisors := Nat.one_mem_divisors.mpr prodPrimes_ne_zero
   linarith [abs_nonneg <| rem (s := s.toBoundingSieve) 1, hrem 1 h1]
 rw [Finset.sum_filter]
 apply Aux.sum_pow_cardDistinctFactors_le_self_mul_log_pow (hx := s.one_le_level)
 apply prodPrimes_squarefree
end Sieve
end
end

section
open Finset Sieve SelbergSieve BoundingSieve
open scoped Nat ArithmeticFunction ArithmeticFunction.zeta ArithmeticFunction.omega
noncomputable section
namespace Artin.BrunTitchmarsh
theorem sum_inv_coprime_ge (q N:ℕ) :
   ((q.totient:ℝ) / q) * ∑ m ∈ Icc 1 N, (m:ℝ)⁻¹ ≤
     ∑ m ∈ (Icc 1 N).filter (fun m => m.Coprime q), (m:ℝ)⁻¹ := by
 induction q using Nat.recOnPrimePow generalizing N with
 | zero =>
   simp only [Nat.totient_zero, CharP.cast_eq_zero, zero_div, zero_mul]
   exact sum_nonneg fun _ _ => by positivity
 | one => simp
 | prime_pow_mul a p n hp hpa hn ih =>
   have ha:a ≠ 0 := by rintro rfl; exact hpa (dvd_zero p)
   have hp0:(0:ℝ) < p := by exact_mod_cast hp.pos
   set T := (Icc 1 N).filter (fun m => m.Coprime a) with hT
   have hsplit:∑ m ∈ T, (m:ℝ)⁻¹ =
       ∑ m ∈ (Icc 1 N).filter (fun m => m.Coprime (p ^ n * a)), (m:ℝ)⁻¹ +
         ∑ m ∈ T.filter (fun m => p ∣ m), (m:ℝ)⁻¹ := by
     rw [← sum_filter_not_add_sum_filter T (fun m => p ∣ m), hT, filter_filter]
     congr 2
     ext m
     simp only [mem_filter, Nat.coprime_mul_iff_right, Nat.coprime_pow_right_iff hn,
       Nat.coprime_comm (m := p), Nat.Prime.coprime_iff_not_dvd hp]
     tauto
   have hmult:∑ m ∈ T.filter (fun m => p ∣ m), (m:ℝ)⁻¹ ≤ (p:ℝ)⁻¹ * ∑ m ∈ T, (m:ℝ)⁻¹ := by
     have hsub:T.filter (fun m => p ∣ m) ⊆ T.image (fun m => p * m) := by
       intro m hm
       simp only [hT, mem_filter, mem_Icc] at hm
       obtain ⟨⟨⟨h1, hN⟩, hcop⟩, k, rfl⟩ := hm
       refine mem_image.mpr ⟨k, ?_, rfl⟩
       simp only [hT, mem_filter, mem_Icc]
       have hk:1 ≤ k := by
         rcases Nat.eq_zero_or_pos k with h | h
         · rw [h, mul_zero] at h1; omega
         · exact h
       refine ⟨⟨hk, ?_⟩, hcop.coprime_dvd_left (dvd_mul_left k p)⟩
       nlinarith [hp.two_le]
     calc ∑ m ∈ T.filter (fun m => p ∣ m), (m:ℝ)⁻¹
         ≤ ∑ m ∈ T.image (fun m => p * m), (m:ℝ)⁻¹ :=
           sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
       _ = ∑ m ∈ T, ((p * m:ℕ):ℝ)⁻¹ := by
           rw [sum_image]
           intro i _ j _ hij
           exact Nat.eq_of_mul_eq_mul_left hp.pos hij
       _ = (p:ℝ)⁻¹ * ∑ m ∈ T, (m:ℝ)⁻¹ := by
           rw [mul_sum]
           refine sum_congr rfl fun m _ => ?_
           push_cast
           rw [mul_inv]
   have htot:((p ^ n * a).totient:ℝ) / ((p ^ n * a:ℕ):ℝ) =
       (1 - (p:ℝ)⁻¹) * ((a.totient:ℝ) / a) := by
     have hcop:(p ^ n).Coprime a :=
       Nat.Coprime.pow_left n ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpa)
     rw [Nat.totient_mul hcop, Nat.totient_prime_pow hp hn]
     have hp1:(((p - 1:ℕ)):ℝ) = p - 1 := by
       rw [Nat.cast_sub hp.one_lt.le]; simp
     have ha0:(a:ℝ) ≠ 0 := by exact_mod_cast ha
     obtain ⟨k, rfl⟩:∃ k, n = k + 1 := ⟨n - 1, by omega⟩
     push_cast
     rw [hp1]
     field_simp
     ring
   have hB := ih N
   have hH:0 ≤ ∑ m ∈ Icc 1 N, (m:ℝ)⁻¹ := sum_nonneg fun _ _ => by positivity
   have hpinv:(p:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hp.one_lt.le)
   rw [htot]
   calc (1 - (p:ℝ)⁻¹) * ((a.totient:ℝ) / a) * ∑ m ∈ Icc 1 N, (m:ℝ)⁻¹
       = (1 - (p:ℝ)⁻¹) * (((a.totient:ℝ) / a) * ∑ m ∈ Icc 1 N, (m:ℝ)⁻¹) := by ring
     _ ≤ (1 - (p:ℝ)⁻¹) * ∑ m ∈ T, (m:ℝ)⁻¹ :=
         mul_le_mul_of_nonneg_left hB (by linarith)
     _ ≤ _ := by linarith
def sievePrimes (q:ℕ) (z:ℝ):Finset ℕ :=
 (range (⌊z⌋₊ + 1)).filter fun p => p.Prime ∧ ¬ p ∣ q
def sieveProd (q:ℕ) (z:ℝ):ℕ := ∏ p ∈ sievePrimes q z, p
lemma sieveProd_squarefree (q:ℕ) (z:ℝ):Squarefree (sieveProd q z) :=
 prodDistinctPrimes_squarefree _ fun _ hp => (mem_filter.mp hp).2.1
lemma coprime_sieveProd (q:ℕ) (z:ℝ):(sieveProd q z).Coprime q :=
 Nat.Coprime.prod_left fun _ hp =>
   (Nat.Prime.coprime_iff_not_dvd (mem_filter.mp hp).2.1).mpr (mem_filter.mp hp).2.2
lemma dvd_sieveProd {q p:ℕ} {z:ℝ} (hp:p.Prime) (hpz:(p:ℝ) ≤ z) (hpq:¬ p ∣ q) :
   p ∣ sieveProd q z := by
 apply dvd_prod_of_mem
 simp only [sievePrimes, mem_filter, mem_range]
 refine ⟨Nat.lt_succ_of_le (Nat.le_floor hpz), hp, hpq⟩
lemma coprime_sieveProd_of_lt {q p:ℕ} {z:ℝ} (hp:p.Prime) (hpz:⌊z⌋₊ < p) :
   (sieveProd q z).Coprime p :=
 Nat.Coprime.prod_left fun r hr => by
   simp only [sievePrimes, mem_filter, mem_range] at hr
   exact (Nat.coprime_primes hr.2.1 hp).mpr (by omega)
def apSieve (q:ℕ) (x z:ℝ) (hz:1 ≤ z):SelbergSieve where
 support := (range (⌊x⌋₊ + 1)).filter (· ≡ 1 [MOD q])
 prodPrimes := sieveProd q z
 prodPrimes_squarefree := sieveProd_squarefree q z
 weights := fun _ => 1
 weights_nonneg := fun _ => zero_le_one
 totalMass := x / q
 nu := (ζ:ArithmeticFunction ℝ).pdiv .id
 nu_mult := by arith_mult
 nu_pos_of_prime := fun p hp _ => by
   simp [if_neg hp.ne_zero, Nat.pos_of_ne_zero hp.ne_zero]
 nu_lt_one_of_prime := fun p hp _ => by
   simp only [ArithmeticFunction.pdiv_apply, ArithmeticFunction.natCoe_apply,
     ArithmeticFunction.zeta_apply, hp.ne_zero, ↓reduceIte, Nat.cast_one,
     ArithmeticFunction.id_apply, one_div]
   apply inv_lt_one_of_one_lt₀
   exact_mod_cast hp.one_lt
 level := z
 one_le_level := hz
lemma apSieve_nu_apply {d:ℕ} (hd:d ≠ 0) :
   ((ζ:ArithmeticFunction ℝ).pdiv .id) d = (d:ℝ)⁻¹ := by
 simp [hd]
lemma card_filter_modEq_one_dvd (q d M:ℕ) (hq:0 < q) (hd:0 < d) (hcop:q.Coprime d) :
   ∃ e:ℕ, e ≤ 1 ∧
     ((range M).filter (fun n => n ≡ 1 [MOD q] ∧ d ∣ n)).card = M / (q * d) + e := by
 have hcrt := (Nat.chineseRemainder hcop 1 0).prop
 set c := (Nat.chineseRemainder hcop 1 0:ℕ)
 have hset:(range M).filter (fun n => n ≡ 1 [MOD q] ∧ d ∣ n) =
     (range M).filter (· ≡ c [MOD q * d]) := by
   ext n
   simp only [mem_filter]
   constructor
   · rintro ⟨h1, h2, h3⟩
     exact ⟨h1, Nat.chineseRemainder_modEq_unique hcop h2 (Nat.modEq_zero_iff_dvd.mpr h3)⟩
   · rintro ⟨h1, h2⟩
     exact ⟨h1, (h2.of_mul_right d).trans hcrt.1,
       Nat.modEq_zero_iff_dvd.mp ((h2.of_mul_left q).trans hcrt.2)⟩
 rw [hset, ← Nat.count_eq_card_filter_range, Nat.count_modEq_card _ (Nat.mul_pos hq hd)]
 exact ⟨_, by split_ifs <;> simp, rfl⟩
lemma abs_rem_apSieve_le (q:ℕ) (hq:0 < q) (x z:ℝ) (hx:0 ≤ x) (hz:1 ≤ z) {d:ℕ}
   (hd:d ∈ (sieveProd q z).divisors) :
   |rem (s := (apSieve q x z hz).toBoundingSieve) d| ≤ 2 := by
 have hd0:d ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors hd)
 have hcop:q.Coprime d :=
   ((coprime_sieveProd q z).coprime_dvd_left (Nat.dvd_of_mem_divisors hd)).symm
 obtain ⟨e, he, hcard⟩ := card_filter_modEq_one_dvd q d (⌊x⌋₊ + 1) hq (Nat.pos_of_ne_zero hd0) hcop
 have hmult:multSum (s := (apSieve q x z hz).toBoundingSieve) d =
     (((⌊x⌋₊ + 1) / (q * d) + e:ℕ):ℝ) := by
   rw [← hcard]
   simp only [multSum, apSieve, sum_filter, ← sum_boole]
   refine sum_congr rfl fun n _ => ?_
   by_cases h1:n ≡ 1 [MOD q] <;> by_cases h2:d ∣ n <;> simp [h1, h2]
 rw [rem, hmult]
 simp only [apSieve, apSieve_nu_apply hd0]
 set M := ⌊x⌋₊ + 1
 set r := M / (q * d)
 set D:ℝ := (q:ℝ) * d
 have hD1:(1:ℝ) ≤ D := by
   have:1 ≤ q * d := Nat.mul_pos hq (Nat.pos_of_ne_zero hd0)
   simp only [D]; exact_mod_cast this
 have hD:(0:ℝ) < D := by linarith
 have hdiv := Nat.div_add_mod M (q * d)
 have hmod := Nat.mod_lt M (Nat.mul_pos hq (Nat.pos_of_ne_zero hd0))
 have hMR:(M:ℝ) = D * r + ((M % (q * d):ℕ):ℝ) := by
   simp only [D, r]; exact_mod_cast hdiv.symm
 have hmodR:((M % (q * d):ℕ):ℝ) < D := by simp only [D]; exact_mod_cast hmod
 have hmod0:(0:ℝ) ≤ ((M % (q * d):ℕ):ℝ) := Nat.cast_nonneg _
 have hxM:x < M := by simp only [M]; push_cast; exact Nat.lt_floor_add_one x
 have hMx:(M:ℝ) ≤ x + 1 := by simp only [M]; push_cast; linarith [Nat.floor_le hx]
 have heq:(d:ℝ)⁻¹ * (x / q) = x / D := by
   simp only [D]; field_simp
 rw [heq]
 have hlo:(r:ℝ) - 1 ≤ x / D := by
   rw [le_div_iff₀ hD]; nlinarith
 have hhi:x / D ≤ r + 1 := by
   rw [div_le_iff₀ hD]; nlinarith
 have he':(e:ℝ) ≤ 1 := by exact_mod_cast he
 have he0:(0:ℝ) ≤ e := Nat.cast_nonneg e
 push_cast
 rw [abs_le]
 constructor <;> linarith
def primeCountAP (q:ℕ) (x:ℝ):ℕ :=
 ((range (⌊x⌋₊ + 1)).filter fun p => p.Prime ∧ p ≡ 1 [MOD q]).card
lemma one_add_log_pow_four_le {t:ℝ} (ht:1 ≤ t) :
   (1 + Real.log t) ^ 4 ≤ 6561 * Real.sqrt t := by
 have ht0:0 ≤ t := by linarith
 have h8:Real.log t ≤ t ^ (1 / 8:ℝ) / (1 / 8) := Real.log_le_rpow_div ht0 (by norm_num)
 have h1:1 ≤ t ^ (1 / 8:ℝ) := Real.one_le_rpow ht (by norm_num)
 have hlog:0 ≤ Real.log t := Real.log_nonneg ht
 have h9:1 + Real.log t ≤ 9 * t ^ (1 / 8:ℝ) := by linarith
 have hpow:(t ^ (1 / 8:ℝ)) ^ 4 = Real.sqrt t := by
   rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ht0]
   norm_num
 calc (1 + Real.log t) ^ 4 ≤ (9 * t ^ (1 / 8:ℝ)) ^ 4 := by
       gcongr
   _ = 6561 * Real.sqrt t := by rw [mul_pow, hpow]; norm_num
theorem primeCountAP_le (q:ℕ) (hq:1 ≤ q) (x:ℝ) (hqx:(q:ℝ) < x) :
   (primeCountAP q x:ℝ) ≤ 20000 * x / (q.totient * Real.log (x / q)) := by
 classical
 have hq0:(0:ℝ) < q := by exact_mod_cast hq
 have hx0:0 < x := by linarith
 set t := x / q with ht_def
 have ht1:1 < t := by rw [ht_def, lt_div_iff₀ hq0]; linarith
 have hlogt:0 < Real.log t := Real.log_pos ht1
 set z := Real.sqrt t with hz_def
 have hz1:1 ≤ z := by rw [hz_def, Real.one_le_sqrt]; linarith
 have hlogz:Real.log z = Real.log t / 2 := by
   rw [hz_def, Real.log_sqrt (by linarith)]
 have hphi:(0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
 have hphiq:(q.totient:ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
 set s := apSieve q x z hz1 with hs
 have h1:(primeCountAP q x:ℝ) ≤ siftedSum (s := s.toBoundingSieve) + z := by
   have hsift:siftedSum (s := s.toBoundingSieve) =
       (((range (⌊x⌋₊ + 1)).filter (· ≡ 1 [MOD q])).filter
         (fun n => (sieveProd q z).Coprime n)).card := by
     simp only [siftedSum, hs, apSieve]
     rw [← sum_boole, sum_filter]
   have hsub:(range (⌊x⌋₊ + 1)).filter (fun p => p.Prime ∧ p ≡ 1 [MOD q]) ⊆
       (((range (⌊x⌋₊ + 1)).filter (· ≡ 1 [MOD q])).filter
         (fun n => (sieveProd q z).Coprime n)) ∪ Icc 1 ⌊z⌋₊ := by
     intro p hp
     simp only [mem_filter] at hp
     obtain ⟨hpx, hp, hp1⟩ := hp
     rw [mem_union]
     by_cases hpz:p ≤ ⌊z⌋₊
     · right; exact mem_Icc.mpr ⟨hp.one_lt.le, hpz⟩
     · left
       simp only [mem_filter]
       exact ⟨⟨hpx, hp1⟩, coprime_sieveProd_of_lt hp (by omega)⟩
   rw [hsift, primeCountAP]
   calc (((range (⌊x⌋₊ + 1)).filter (fun p => p.Prime ∧ p ≡ 1 [MOD q])).card:ℝ)
       ≤ ((((range (⌊x⌋₊ + 1)).filter (· ≡ 1 [MOD q])).filter
         (fun n => (sieveProd q z).Coprime n)) ∪ Icc 1 ⌊z⌋₊).card := by
         exact_mod_cast card_le_card hsub
     _ ≤ ((((range (⌊x⌋₊ + 1)).filter (· ≡ 1 [MOD q])).filter
         (fun n => (sieveProd q z).Coprime n)).card:ℝ) + (Icc 1 ⌊z⌋₊).card := by
         exact_mod_cast card_union_le _ _
     _ ≤ _ := by
         gcongr
         rw [Nat.card_Icc, Nat.add_sub_cancel]
         exact Nat.floor_le (by linarith)
 have h2 := SelbergSieve.selberg_bound_simple s
 have h3:∑ d ∈ Nat.divisors (s.prodPrimes), (if (d:ℝ) ≤ s.level then
     (3:ℝ) ^ ω d * |rem (s := s.toBoundingSieve) d| else 0) ≤ 2 * z * (1 + Real.log z) ^ 3 :=
   rem_sum_le_of_const_of_dvd s 2 fun d hd => abs_rem_apSieve_le q hq x z hx0.le hz1 hd
 have hnu_eq:s.nu = (ζ:ArithmeticFunction ℝ).pdiv .id := rfl
 have h4:((q.totient:ℝ) / q) * (Real.log t / 4) ≤ s.selbergBoundingSum := by
   have hS := selbergBoundingSum_ge_sum_div_coprime s q
     (fun p hp hpz hpq => dvd_sieveProd hp hpz hpq)
     (by rw [hnu_eq]; exact CompletelyMultiplicative.zeta.pdiv CompletelyMultiplicative.id)
     (fun n => by
       rw [hnu_eq]
       by_cases h:n = 0 <;> simp [h])
     (fun p hp _ => s.nu_lt_one_of_prime p hp (by assumption))
   have hlev:s.level = z := rfl
   rw [hlev] at hS
   have hsqz:1 ≤ Real.sqrt z := by rw [Real.one_le_sqrt]; exact hz1
   have hsum:∑ m ∈ (Icc 1 ⌊Real.sqrt z⌋₊).filter (fun m => m.Coprime q), s.nu m =
       ∑ m ∈ (Icc 1 ⌊Real.sqrt z⌋₊).filter (fun m => m.Coprime q), (m:ℝ)⁻¹ := by
     refine sum_congr rfl fun m hm => ?_
     have:m ≠ 0 := by
       simp only [mem_filter, mem_Icc] at hm; omega
     rw [hnu_eq, apSieve_nu_apply this]
   have hlog := Aux.log_le_sum_inv (Real.sqrt z) hsqz
   have hlogsq:Real.log (Real.sqrt z) = Real.log t / 4 := by
     rw [Real.log_sqrt (by linarith), hlogz]; ring
   have hcop := sum_inv_coprime_ge q ⌊Real.sqrt z⌋₊
   have hfrac:0 ≤ (q.totient:ℝ) / q := by positivity
   calc ((q.totient:ℝ) / q) * (Real.log t / 4)
       = ((q.totient:ℝ) / q) * Real.log (Real.sqrt z) := by rw [hlogsq]
     _ ≤ ((q.totient:ℝ) / q) * ∑ d ∈ Icc 1 ⌊Real.sqrt z⌋₊, (d:ℝ)⁻¹ :=
         mul_le_mul_of_nonneg_left hlog hfrac
     _ ≤ _ := hcop
     _ = _ := hsum.symm
     _ ≤ _ := hS
 have hX:s.totalMass = x / q := rfl
 have h5:s.totalMass / s.selbergBoundingSum ≤ 4 * x / (q.totient * Real.log t) := by
   rw [hX]
   have hpos:0 < ((q.totient:ℝ) / q) * (Real.log t / 4) := by positivity
   calc x / q / s.selbergBoundingSum ≤ x / q / (((q.totient:ℝ) / q) * (Real.log t / 4)) :=
         div_le_div_of_nonneg_left (by positivity) hpos h4
     _ = 4 * x / (q.totient * Real.log t) := by
         field_simp
 have h6:2 * z * (1 + Real.log z) ^ 3 + z ≤ 19683 * x / (q.totient * Real.log t) := by
   have hlz:Real.log z ≤ Real.log t := by rw [hlogz]; linarith
   have hlz0:0 ≤ Real.log z := Real.log_nonneg hz1
   have hA:1 ≤ (1 + Real.log z) ^ 3 := one_le_pow₀ (by linarith)
   have hz0:0 ≤ z := by linarith
   have hstep:2 * z * (1 + Real.log z) ^ 3 + z ≤ 3 * z * (1 + Real.log t) ^ 3 := by
     have:(1 + Real.log z) ^ 3 ≤ (1 + Real.log t) ^ 3 := by gcongr
     nlinarith
   have hzz:z * z = t := Real.mul_self_sqrt (by linarith)
   have hkey:3 * z * (1 + Real.log t) ^ 3 * Real.log t ≤ 19683 * t := by
     have h4' := one_add_log_pow_four_le ht1.le
     have hB:(1 + Real.log t) ^ 3 * Real.log t ≤ (1 + Real.log t) ^ 4 := by
       rw [pow_succ]
       have:0 ≤ (1 + Real.log t) ^ 3 := by positivity
       nlinarith
     calc 3 * z * (1 + Real.log t) ^ 3 * Real.log t
         = 3 * z * ((1 + Real.log t) ^ 3 * Real.log t) := by ring
       _ ≤ 3 * z * (6561 * z) :=
           mul_le_mul_of_nonneg_left (hB.trans h4') (by positivity)
       _ = 19683 * t := by rw [← hzz]; ring
   have htx:19683 * t / Real.log t ≤ 19683 * x / (q.totient * Real.log t) := by
     rw [div_le_div_iff₀ (by positivity) (by positivity)]
     have hxq:x / q * q.totient ≤ x := by
       rw [div_mul_eq_mul_div, div_le_iff₀ hq0]; nlinarith
     have h19:0 ≤ 19683 * Real.log t := by positivity
     rw [ht_def] at h19 ⊢
     nlinarith [mul_le_mul_of_nonneg_right hxq h19]
   calc 2 * z * (1 + Real.log z) ^ 3 + z ≤ 3 * z * (1 + Real.log t) ^ 3 := hstep
     _ ≤ 19683 * t / Real.log t := by rw [le_div_iff₀ hlogt]; exact hkey
     _ ≤ _ := htx
 calc (primeCountAP q x:ℝ) ≤ siftedSum (s := s.toBoundingSieve) + z := h1
   _ ≤ s.totalMass / s.selbergBoundingSum + 2 * z * (1 + Real.log z) ^ 3 + z := by
       have:s.level = z := rfl
       simp only [this] at h2 h3
       linarith
   _ ≤ 4 * x / (q.totient * Real.log t) + 19683 * x / (q.totient * Real.log t) := by
       linarith
   _ ≤ 20000 * x / (q.totient * Real.log t) := by
       rw [← add_div]
       gcongr
       linarith
end Artin.BrunTitchmarsh
end
end

noncomputable section
namespace OMA.A400795.H4

open Finset Filter Real Nat MeasureTheory intervalIntegral
open scoped Classical Topology

/-! ### Module 1: Prime reciprocal sums in AP 1 mod r via Brun-Titchmarsh + Abel summation -/

lemma sum_Ioc_antitone_le_integral {g : ℝ → ℝ} (Y N : ℕ) (hYN : Y ≤ N)
    (hg : AntitoneOn g (Set.Icc (Y : ℝ) N)) :
    ∑ k ∈ Ioc Y N, g k ≤ ∫ x in (Y : ℝ)..N, g x := by
  rw [← Finset.Ico_add_one_add_one_eq_Ioc, ← Finset.sum_Ico_add' (fun x : ℕ => g (x : ℝ)) Y N 1]
  exact hg.sum_le_integral_Ico hYN

lemma sum_Ioc_inv_sq_le (Y N : ℕ) (hY : 1 ≤ Y) (hYN : Y ≤ N) :
    ∑ k ∈ Ioc Y N, ((k : ℝ) ^ 2)⁻¹ ≤ (Y : ℝ)⁻¹ := by
  have hY0 : (0 : ℝ) < Y := by exact_mod_cast hY
  have hant : AntitoneOn (fun x : ℝ => (x ^ 2)⁻¹) (Set.Icc (Y : ℝ) N) := by
    refine antitoneOn_iff_forall_lt.mpr fun a ha b hb hab => ?_
    have ha0 : 0 < a := lt_of_lt_of_le hY0 ha.1
    gcongr
  have hI := sum_Ioc_antitone_le_integral Y N hYN hant
  have hderiv : ∀ x ∈ Set.uIcc (Y : ℝ) N,
      HasDerivAt (fun t : ℝ => -t⁻¹) ((x ^ 2)⁻¹) x := by
    intro x hx
    rw [Set.uIcc_of_le (Nat.cast_le.mpr hYN)] at hx
    have hx0 : x ≠ 0 := (lt_of_lt_of_le hY0 hx.1).ne'
    exact (hasDerivAt_inv hx0).neg.congr_deriv (by ring)
  have hint : IntervalIntegrable (fun x : ℝ => (x ^ 2)⁻¹) volume (Y : ℝ) N := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (Nat.cast_le.mpr hYN)]
    refine ContinuousOn.inv₀ (continuousOn_pow 2) fun x hx => ?_
    exact pow_ne_zero 2 (lt_of_lt_of_le hY0 hx.1).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint] at hI
  have hN0 : (0 : ℝ) ≤ (N : ℝ)⁻¹ := by positivity
  linarith

lemma sum_Ioc_rpow_neg_three_halves_le (Y N : ℕ) (hY : 1 ≤ Y) (hYN : Y ≤ N) :
    ∑ k ∈ Ioc Y N, (k : ℝ) ^ (-3 / 2 : ℝ) ≤ 2 / Real.sqrt Y := by
  have hY0 : (0 : ℝ) < Y := by exact_mod_cast hY
  have hant : AntitoneOn (fun x : ℝ => x ^ (-3 / 2 : ℝ)) (Set.Icc (Y : ℝ) N) := by
    refine antitoneOn_iff_forall_lt.mpr fun a ha b hb hab => ?_
    have ha0 : 0 < a := lt_of_lt_of_le hY0 ha.1
    exact Real.rpow_le_rpow_of_nonpos ha0 hab.le (by norm_num)
  have hI := sum_Ioc_antitone_le_integral Y N hYN hant
  have hderiv : ∀ x ∈ Set.uIcc (Y : ℝ) N,
      HasDerivAt (fun t : ℝ => -2 * t ^ (-1 / 2 : ℝ)) (x ^ (-3 / 2 : ℝ)) x := by
    intro x hx
    rw [Set.uIcc_of_le (Nat.cast_le.mpr hYN)] at hx
    have hx0 : x ≠ 0 := (lt_of_lt_of_le hY0 hx.1).ne'
    refine ((Real.hasDerivAt_rpow_const (p := (-1 / 2 : ℝ)) (Or.inl hx0)).const_mul (-2)).congr_deriv ?_
    have hexp : (-1 / 2 : ℝ) - 1 = -3 / 2 := by norm_num
    rw [hexp]
    ring
  have hint : IntervalIntegrable (fun x : ℝ => x ^ (-3 / 2 : ℝ)) volume (Y : ℝ) N := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (Nat.cast_le.mpr hYN)]
    refine ContinuousOn.rpow_const continuousOn_id fun x hx => Or.inl ?_
    exact (lt_of_lt_of_le hY0 hx.1).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint] at hI
  have hN0 : 0 ≤ (N : ℝ) ^ (-1 / 2 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg N) _
  have hYsqrt : (Y : ℝ) ^ (-1 / 2 : ℝ) = (Real.sqrt Y)⁻¹ := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (Nat.cast_nonneg Y),
      ← Real.sqrt_eq_rpow]
  have hsub : ∑ k ∈ Ioc Y N, (k : ℝ) ^ (-3 / 2 : ℝ) ≤ 2 * (Y : ℝ) ^ (-1 / 2 : ℝ) := by
    linarith
  calc ∑ k ∈ Ioc Y N, (k : ℝ) ^ (-3 / 2 : ℝ)
      ≤ 2 * (Y : ℝ) ^ (-1 / 2 : ℝ) := hsub
    _ = 2 / Real.sqrt Y := by rw [hYsqrt, div_eq_mul_inv]

lemma sum_inv_primes_one_mod_le_sq (r N : ℕ) (hr : r.Prime) :
    ∑ q ∈ (Ioc r (min (r ^ 2) N)).filter (fun q => q.Prime ∧ q ≡ 1 [MOD r]), (q : ℝ)⁻¹ ≤
      (1 + Real.log r) / r := by
  set S := (Ioc r (min (r ^ 2) N)).filter (fun q => q.Prime ∧ q ≡ 1 [MOD r])
  have hsub : S ⊆ (Icc 1 r).image (fun m => m * r + 1) := by
    intro q hq
    simp only [S, mem_filter, mem_Ioc] at hq
    obtain ⟨⟨hrq, hqmin⟩, _, hmod⟩ := hq
    have hdvd : r ∣ q - 1 := (Nat.modEq_iff_dvd' (le_of_lt (hr.one_lt.trans hrq))).mp hmod.symm
    obtain ⟨m, hm⟩ := hdvd
    have hq1 : 1 ≤ q := le_of_lt (hr.one_lt.trans hrq)
    have hqeq : q = m * r + 1 := by
      have : q - 1 = m * r := by rw [hm, mul_comm]
      omega
    have hm1 : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with rfl | hmpos
      · simp at hqeq; have := hr.one_lt; omega
      · exact hmpos
    have hmr : m ≤ r := by
      have hqle : m * r + 1 ≤ r ^ 2 := hqeq ▸ hqmin.trans (min_le_left _ _)
      have hlt : m * r < r * r := by rw [← sq]; omega
      exact le_of_lt (Nat.lt_of_mul_lt_mul_right hlt)
    exact mem_image.mpr ⟨m, mem_Icc.mpr ⟨hm1, hmr⟩, hqeq.symm⟩
  calc ∑ q ∈ S, (q : ℝ)⁻¹
      ≤ ∑ q ∈ (Icc 1 r).image (fun m => m * r + 1), (q : ℝ)⁻¹ :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ = ∑ m ∈ Icc 1 r, ((m * r + 1 : ℕ) : ℝ)⁻¹ := by
        rw [sum_image]
        intro a _ b _ hab
        dsimp only at hab
        exact Nat.eq_of_mul_eq_mul_right hr.pos (Nat.add_right_cancel hab)
    _ ≤ ∑ m ∈ Icc 1 r, ((m : ℝ) * r)⁻¹ := by
        refine sum_le_sum fun m hm => ?_
        have hm1 : 1 ≤ m := (mem_Icc.mp hm).1
        have hpos : (0 : ℝ) < (m : ℝ) * r := by positivity [hr.pos]
        exact inv_anti₀ hpos (by push_cast; linarith)
    _ = (r : ℝ)⁻¹ * ∑ m ∈ Icc 1 r, (m : ℝ)⁻¹ := by
        rw [mul_sum]
        refine sum_congr rfl fun m _ => ?_
        rw [mul_inv, mul_comm]
    _ ≤ (r : ℝ)⁻¹ * (1 + Real.log r) := by
        gcongr
        exact Aux.sum_inv_le_log r hr.one_lt.le
    _ = (1 + Real.log r) / r := by ring

lemma sum_inv_primes_one_mod_gt_sq (r N : ℕ) (hr : r.Prime) (hr3 : 3 ≤ r) (hN : r ^ 2 ≤ N) :
    ∑ q ∈ (Ioc (r ^ 2) N).filter (fun q => q.Prime ∧ q ≡ 1 [MOD r]), (q : ℝ)⁻¹ ≤
      (40000 / ((r : ℝ) - 1)) * (1 + Real.log (Real.log N)) := by
  have hr_real : (3 : ℝ) ≤ r := by exact_mod_cast hr3
  have hr1 : (0 : ℝ) < (r : ℝ) - 1 := by linarith
  have hr9 : (9 : ℝ) ≤ ((r ^ 2 : ℕ) : ℝ) := by
    exact_mod_cast (show 9 ≤ r ^ 2 by nlinarith)
  have hlogr2_gt1 : 1 < Real.log ((r ^ 2 : ℕ) : ℝ) := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1)
      (lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num)) hr9)
  by_cases hNeq : N = r ^ 2
  · subst hNeq
    simp only [Ioc_self, filter_empty, sum_empty]
    have hlog2 : 0 ≤ Real.log (Real.log ((r ^ 2 : ℕ) : ℝ)) := Real.log_nonneg hlogr2_gt1.le
    positivity
  have hr2ltN : r ^ 2 < N := lt_of_le_of_ne hN (Ne.symm hNeq)
  let c : ℕ → ℝ := fun k => if k.Prime ∧ k ≡ 1 [MOD r] then 1 else 0
  have hc_nonneg : ∀ k, 0 ≤ c k := fun k => by dsimp [c]; split_ifs <;> norm_num
  have hsum_eq :
      ∑ q ∈ (Ioc (r ^ 2) N).filter (fun q => q.Prime ∧ q ≡ 1 [MOD r]), (q : ℝ)⁻¹ =
        ∑ k ∈ Ioc (r ^ 2) N, (k : ℝ)⁻¹ * c k := by
    rw [sum_filter]
    refine sum_congr rfl fun k _ => ?_
    dsimp [c]; split_ifs <;> ring
  have hS_eq : ∀ t : ℝ, 0 ≤ t →
      ∑ k ∈ Icc 0 ⌊t⌋₊, c k = (Artin.BrunTitchmarsh.primeCountAP r t : ℝ) := by
    intro t _
    rw [Artin.BrunTitchmarsh.primeCountAP]
    have hIcc : Icc 0 ⌊t⌋₊ = range (⌊t⌋₊ + 1) := by
      ext k; simp only [mem_Icc, mem_range]; omega
    rw [hIcc]
    dsimp [c]
    rw [Finset.sum_boole]
  have hS_bound : ∀ t : ℝ, ((r ^ 2 : ℕ) : ℝ) ≤ t →
      ∑ k ∈ Icc 0 ⌊t⌋₊, c k ≤ 40000 * t / (((r : ℝ) - 1) * Real.log t) := by
    intro t ht
    have ht9 : (9 : ℝ) ≤ t := le_trans hr9 ht
    have hrt : (r : ℝ) < t := by
      have : (r : ℝ) < ((r ^ 2 : ℕ) : ℝ) := by push_cast; nlinarith
      linarith
    rw [hS_eq t (by linarith)]
    have hbt := Artin.BrunTitchmarsh.primeCountAP_le r hr.one_lt.le t hrt
    have htot : (r.totient : ℝ) = (r : ℝ) - 1 := by
      rw [Nat.totient_prime hr, Nat.cast_sub hr.one_lt.le, Nat.cast_one]
    have hlogt : 0 < Real.log t := Real.log_pos (by linarith)
    have htr1 : 1 < t / r := by
      rw [lt_div_iff₀ (by linarith)]
      linarith
    have hlogtr : Real.log t / 2 ≤ Real.log (t / r) := by
      have hsq : t ≤ (t / r) ^ 2 := by
        have hr2le : (r : ℝ) ^ 2 ≤ t := by exact_mod_cast ht
        rw [div_pow, le_div_iff₀ (by positivity)]
        nlinarith
      have h1 := Real.log_le_log (by linarith) hsq
      rw [Real.log_pow, Nat.cast_two] at h1
      linarith
    have hlogtr_pos : 0 < Real.log (t / r) := Real.log_pos htr1
    rw [htot] at hbt
    refine hbt.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc 20000 * t * (((r : ℝ) - 1) * Real.log t)
        = (40000 * t) * ((r : ℝ) - 1) * (Real.log t / 2) := by ring
      _ ≤ (40000 * t) * ((r : ℝ) - 1) * Real.log (t / r) := by
          have h40 : 0 ≤ 40000 * t * ((r : ℝ) - 1) := by positivity
          exact mul_le_mul_of_nonneg_left hlogtr h40
      _ = 40000 * t * (((r : ℝ) - 1) * Real.log (t / r)) := by ring
  have hdiff : ∀ t ∈ Set.Icc ((r ^ 2 : ℕ) : ℝ) N, DifferentiableAt ℝ (fun x : ℝ => x⁻¹) t := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith [hr9, ht.1]
    exact differentiableAt_inv ht0
  have hint_deriv : IntegrableOn (deriv (fun x : ℝ => x⁻¹)) (Set.Icc ((r ^ 2 : ℕ) : ℝ) N) := by
    refine ContinuousOn.integrableOn_Icc ?_
    have heq : Set.EqOn (deriv (fun x : ℝ => x⁻¹)) (fun x : ℝ => -(x ^ 2)⁻¹)
        (Set.Icc ((r ^ 2 : ℕ) : ℝ) N) := by
      intro x hx
      have hx0 : x ≠ 0 := by linarith [hr9, hx.1]
      exact (hasDerivAt_inv hx0).deriv
    refine ContinuousOn.congr ?_ heq
    refine (ContinuousOn.inv₀ (continuousOn_pow 2) fun x hx => ?_).neg
    exact pow_ne_zero 2 (by linarith [hr9, hx.1])
  have habel := sum_mul_eq_sub_sub_integral_mul' c hN hdiff hint_deriv
  have hN10 : (10 : ℝ) ≤ N := by
    have : 10 ≤ N := by
      have h9 : 9 ≤ r ^ 2 := by nlinarith
      omega
    exact_mod_cast this
  have hlogN_gt1 : 1 < Real.log N := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1)
      (lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num)) hN10)
  have hbd_N : (N : ℝ)⁻¹ * ∑ k ∈ Icc 0 N, c k ≤ 40000 / ((r : ℝ) - 1) := by
    have hSN := hS_bound N (Nat.cast_le.mpr hN)
    rw [Nat.floor_natCast] at hSN
    calc (N : ℝ)⁻¹ * ∑ k ∈ Icc 0 N, c k
        ≤ (N : ℝ)⁻¹ * (40000 * N / (((r : ℝ) - 1) * Real.log N)) := by
          gcongr
      _ = 40000 / (((r : ℝ) - 1) * Real.log N) := by
          have hN0 : (N : ℝ) ≠ 0 := by linarith
          field_simp
      _ ≤ 40000 / ((r : ℝ) - 1) := by
          have : (r : ℝ) - 1 ≤ ((r : ℝ) - 1) * Real.log N := by nlinarith
          exact div_le_div_of_nonneg_left (by norm_num) hr1 this
  have hbd_r2 : 0 ≤ ((r ^ 2 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Icc 0 (r ^ 2), c k :=
    mul_nonneg (by positivity) (sum_nonneg fun k _ => hc_nonneg k)
  have hint_mono :
      -∫ t in Set.Ioc ((r ^ 2 : ℕ) : ℝ) N, deriv (fun x : ℝ => x⁻¹) t * ∑ k ∈ Icc 0 ⌊t⌋₊, c k ≤
        (40000 / ((r : ℝ) - 1)) * Real.log (Real.log N) := by
    have hintegrable_lhs :
        IntegrableOn (fun t : ℝ => deriv (fun x : ℝ => x⁻¹) t * ∑ k ∈ Icc 0 ⌊t⌋₊, c k)
          (Set.Ioc ((r ^ 2 : ℕ) : ℝ) N) :=
      (integrableOn_mul_sum_Icc c (Nat.cast_nonneg _) hint_deriv).mono_set Set.Ioc_subset_Icc_self
    have hrhs_cont : ContinuousOn
        (fun t : ℝ => -((40000 / ((r : ℝ) - 1)) * (t * Real.log t)⁻¹))
        (Set.Icc ((r ^ 2 : ℕ) : ℝ) N) := by
      refine (continuousOn_const.mul ?_).neg
      refine ContinuousOn.inv₀ (continuousOn_id.mul (continuousOn_id.log ?_)) ?_
      · intro x hx; exact (by linarith [hr9, hx.1] : x ≠ 0)
      · intro x hx
        have hx9 : 9 ≤ x := le_trans hr9 hx.1
        have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
        exact (mul_pos (by linarith) hlogx).ne'
    have hintegrable_rhs :
        IntegrableOn (fun t : ℝ => -((40000 / ((r : ℝ) - 1)) * (t * Real.log t)⁻¹))
          (Set.Ioc ((r ^ 2 : ℕ) : ℝ) N) :=
      hrhs_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hpt : ∀ t ∈ Set.Ioc ((r ^ 2 : ℕ) : ℝ) N,
        -((40000 / ((r : ℝ) - 1)) * (t * Real.log t)⁻¹) ≤
          deriv (fun x : ℝ => x⁻¹) t * ∑ k ∈ Icc 0 ⌊t⌋₊, c k := by
      intro t ht
      have ht9 : 9 ≤ t := le_trans hr9 ht.1.le
      have ht0 : t ≠ 0 := by linarith
      have hderiv_t : deriv (fun x : ℝ => x⁻¹) t = -(t ^ 2)⁻¹ := (hasDerivAt_inv ht0).deriv
      rw [hderiv_t, neg_mul, neg_le_neg_iff]
      have hSt := hS_bound t ht.1.le
      have hlogt : 0 < Real.log t := Real.log_pos (by linarith)
      have hr1ne : (r : ℝ) - 1 ≠ 0 := hr1.ne'
      have hlogtne : Real.log t ≠ 0 := hlogt.ne'
      calc (t ^ 2)⁻¹ * ∑ k ∈ Icc 0 ⌊t⌋₊, c k
          ≤ (t ^ 2)⁻¹ * (40000 * t / (((r : ℝ) - 1) * Real.log t)) := by gcongr
        _ = (40000 / ((r : ℝ) - 1)) * (t * Real.log t)⁻¹ := by
            field_simp
    have hset := MeasureTheory.setIntegral_mono_on hintegrable_rhs hintegrable_lhs
      measurableSet_Ioc hpt
    have hint_loglog :
        ∫ t in Set.Ioc ((r ^ 2 : ℕ) : ℝ) N, (t * Real.log t)⁻¹ =
          Real.log (Real.log N) - Real.log (Real.log ((r ^ 2 : ℕ) : ℝ)) := by
      rw [← intervalIntegral.integral_of_le (Nat.cast_le.mpr hN)]
      have hd : ∀ x ∈ Set.uIcc ((r ^ 2 : ℕ) : ℝ) N,
          HasDerivAt (fun t : ℝ => Real.log (Real.log t)) ((x * Real.log x)⁻¹) x := by
        intro x hx
        rw [Set.uIcc_of_le (Nat.cast_le.mpr hN)] at hx
        have hx9 : 9 ≤ x := le_trans hr9 hx.1
        have hx0 : x ≠ 0 := by linarith
        have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
        have hlogx0 : Real.log x ≠ 0 := hlogx.ne'
        have h1 := Real.hasDerivAt_log hx0
        have h2 := (Real.hasDerivAt_log hlogx0).comp x h1
        refine h2.congr_deriv ?_
        field_simp
      have hi : IntervalIntegrable (fun x : ℝ => (x * Real.log x)⁻¹) volume ((r ^ 2 : ℕ) : ℝ) N := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le (Nat.cast_le.mpr hN)]
        refine ContinuousOn.inv₀ (continuousOn_id.mul (continuousOn_id.log ?_)) ?_
        · intro x hx; exact (by linarith [hr9, hx.1] : x ≠ 0)
        · intro x hx
          have hx9 : 9 ≤ x := le_trans hr9 hx.1
          exact (mul_pos (by linarith) (Real.log_pos (by linarith))).ne'
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
    rw [MeasureTheory.integral_neg, MeasureTheory.integral_const_mul, hint_loglog] at hset
    have hloglogr2 : 0 ≤ Real.log (Real.log ((r ^ 2 : ℕ) : ℝ)) := Real.log_nonneg hlogr2_gt1.le
    have hcoeff : 0 ≤ 40000 / ((r : ℝ) - 1) := by positivity
    nlinarith
  rw [hsum_eq, habel]
  linarith

lemma loss_sum_le (Y N : ℕ) (hY : 3 ≤ Y) (hYN : Y ≤ N)
    (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime ∧ Y < q ∧ q ≤ N) :
    ∑ r ∈ (Ioc Y N).filter Nat.Prime, (r : ℝ)⁻¹ *
        ∑ q ∈ Q.filter (fun q => r ∣ q - 1), (q : ℝ)⁻¹ ≤
      6 / Real.sqrt Y + (80000 / Y) * (1 + Real.log (Real.log N)) := by
  let T := (Ioc Y N).filter Nat.Prime
  have hsingle : ∀ r ∈ T,
      ∑ q ∈ Q.filter (fun q => r ∣ q - 1), (q : ℝ)⁻¹ ≤
        (1 + Real.log r) / r +
          (if r ^ 2 ≤ N then (40000 / ((r : ℝ) - 1)) * (1 + Real.log (Real.log N)) else 0) := by
    intro r hrT
    have hr_mem := mem_filter.mp hrT
    have hr : r.Prime := hr_mem.2
    have hrY : Y < r := (mem_Ioc.mp hr_mem.1).1
    have hr3 : 3 ≤ r := by omega
    have hsub : Q.filter (fun q => r ∣ q - 1) ⊆
        (Ioc r (min (r ^ 2) N)).filter (fun q => q.Prime ∧ q ≡ 1 [MOD r]) ∪
        (Ioc (r ^ 2) N).filter (fun q => q.Prime ∧ q ≡ 1 [MOD r]) := by
      intro q hq
      simp only [mem_filter] at hq
      obtain ⟨hqQ, hdvd⟩ := hq
      obtain ⟨hqP, hqY, hqN⟩ := hQ q hqQ
      have hqgt1 : 1 ≤ q := hqP.one_lt.le
      have hrltq : r < q := by
        have hpos : 0 < q - 1 := by omega
        have : r ≤ q - 1 := Nat.le_of_dvd hpos hdvd
        omega
      have hmod : q ≡ 1 [MOD r] := (Nat.modEq_iff_dvd' hqgt1).mpr hdvd |>.symm
      rw [mem_union]
      by_cases hqsq : q ≤ r ^ 2
      · left; simp [mem_Ioc, hrltq, hqsq, hqN, hqP, hmod]
      · right; simp [mem_Ioc, Nat.lt_of_not_le hqsq, hqN, hqP, hmod]
    have h1 := sum_le_sum_of_subset_of_nonneg (f := fun q : ℕ => (q : ℝ)⁻¹) hsub fun _ _ _ => by
      positivity
    have h2 : ∑ q ∈
        ((Ioc r (min (r ^ 2) N)).filter (fun q => q.Prime ∧ q ≡ 1 [MOD r]) ∪
         (Ioc (r ^ 2) N).filter (fun q => q.Prime ∧ q ≡ 1 [MOD r])), (q : ℝ)⁻¹ ≤
        ∑ q ∈ (Ioc r (min (r ^ 2) N)).filter (fun q => q.Prime ∧ q ≡ 1 [MOD r]), (q : ℝ)⁻¹ +
        ∑ q ∈ (Ioc (r ^ 2) N).filter (fun q => q.Prime ∧ q ≡ 1 [MOD r]), (q : ℝ)⁻¹ := by
      rw [← Finset.union_sdiff_self_eq_union, Finset.sum_union disjoint_sdiff_self_right]
      exact add_le_add le_rfl
        (sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ => by positivity)
    have hlo := sum_inv_primes_one_mod_le_sq r N hr
    have hhi : ∑ q ∈ (Ioc (r ^ 2) N).filter (fun q => q.Prime ∧ q ≡ 1 [MOD r]), (q : ℝ)⁻¹ ≤
        if r ^ 2 ≤ N then (40000 / ((r : ℝ) - 1)) * (1 + Real.log (Real.log N)) else 0 := by
      split_ifs with hr2N
      · exact sum_inv_primes_one_mod_gt_sq r N hr hr3 hr2N
      · have hemp : Ioc (r ^ 2) N = ∅ := Ioc_eq_empty (by omega)
        simp [hemp]
    linarith [h1.trans h2]
  have hsum1 : ∑ r ∈ T, (r : ℝ)⁻¹ * ((1 + Real.log r) / r) ≤ 6 / Real.sqrt Y := by
    have hpt : ∀ r ∈ T, (r : ℝ)⁻¹ * ((1 + Real.log r) / r) ≤ 3 * (r : ℝ) ^ (-3 / 2 : ℝ) := by
      intro r hrT
      have hrY : Y < r := (mem_Ioc.mp (mem_filter.mp hrT).1).1
      have hr3 : (3 : ℝ) ≤ r := by exact_mod_cast (by omega : 3 ≤ r)
      have hr0 : (0 : ℝ) < r := by linarith
      have hlogr : Real.log r ≤ 2 * (r : ℝ) ^ (1 / 2 : ℝ) := by
        have h := Real.log_le_rpow_div hr0.le one_half_pos
        linarith
      have hr_sqrt1 : (1 : ℝ) ≤ (r : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
      have hnum : 1 + Real.log r ≤ 3 * (r : ℝ) ^ (1 / 2 : ℝ) := by linarith
      have hrpow_eq : (r : ℝ) ^ (1 / 2 : ℝ) / ((r : ℝ) ^ 2) = (r : ℝ) ^ (-3 / 2 : ℝ) := by
        rw [← Real.rpow_natCast (r : ℝ) 2, ← Real.rpow_sub hr0]
        norm_num
      calc (r : ℝ)⁻¹ * ((1 + Real.log r) / r)
          = (1 + Real.log r) / (r : ℝ) ^ 2 := by ring
        _ ≤ (3 * (r : ℝ) ^ (1 / 2 : ℝ)) / (r : ℝ) ^ 2 := by gcongr
        _ = 3 * ((r : ℝ) ^ (1 / 2 : ℝ) / (r : ℝ) ^ 2) := by ring
        _ = 3 * (r : ℝ) ^ (-3 / 2 : ℝ) := by rw [hrpow_eq]
    calc ∑ r ∈ T, (r : ℝ)⁻¹ * ((1 + Real.log r) / r)
        ≤ ∑ r ∈ T, 3 * (r : ℝ) ^ (-3 / 2 : ℝ) := sum_le_sum hpt
      _ ≤ ∑ k ∈ Ioc Y N, 3 * (k : ℝ) ^ (-3 / 2 : ℝ) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
      _ = 3 * ∑ k ∈ Ioc Y N, (k : ℝ) ^ (-3 / 2 : ℝ) := (mul_sum _ _ _).symm
      _ ≤ 3 * (2 / Real.sqrt Y) := by
          gcongr
          exact sum_Ioc_rpow_neg_three_halves_le Y N (by omega) hYN
      _ = 6 / Real.sqrt Y := by ring
  have hsum2 :
      ∑ r ∈ T, (r : ℝ)⁻¹ *
          (if r ^ 2 ≤ N then (40000 / ((r : ℝ) - 1)) * (1 + Real.log (Real.log N)) else 0) ≤
        (80000 / Y) * (1 + Real.log (Real.log N)) := by
    have hlog : 0 ≤ 1 + Real.log (Real.log N) := by
      have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast le_trans hY hYN
      have hlog1 : 1 < Real.log N := by
        rw [← Real.log_exp 1]
        exact Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le Real.exp_one_lt_three hN3)
      linarith [Real.log_nonneg hlog1.le]
    have hpt : ∀ r ∈ T,
        (r : ℝ)⁻¹ *
          (if r ^ 2 ≤ N then (40000 / ((r : ℝ) - 1)) * (1 + Real.log (Real.log N)) else 0) ≤
          (80000 * (1 + Real.log (Real.log N))) * ((r : ℝ) ^ 2)⁻¹ := by
      intro r hrT
      have hrY : Y < r := (mem_Ioc.mp (mem_filter.mp hrT).1).1
      have hr3 : (3 : ℝ) ≤ r := by exact_mod_cast (by omega : 3 ≤ r)
      have hr0 : (r : ℝ) ≠ 0 := by linarith
      have hr1 : (0 : ℝ) < (r : ℝ) - 1 := by linarith
      have hr1ne : (r : ℝ) - 1 ≠ 0 := hr1.ne'
      have hr_half : (r : ℝ) / 2 ≤ (r : ℝ) - 1 := by linarith
      split_ifs with h
      · calc (r : ℝ)⁻¹ * ((40000 / ((r : ℝ) - 1)) * (1 + Real.log (Real.log N)))
            = (40000 * (1 + Real.log (Real.log N))) / ((r : ℝ) * ((r : ℝ) - 1)) := by
                field_simp
          _ ≤ (40000 * (1 + Real.log (Real.log N))) / ((r : ℝ) * ((r : ℝ) / 2)) := by
              gcongr
          _ = (80000 * (1 + Real.log (Real.log N))) * ((r : ℝ) ^ 2)⁻¹ := by
              field_simp; ring
      · rw [mul_zero]; positivity
    calc ∑ r ∈ T, (r : ℝ)⁻¹ *
            (if r ^ 2 ≤ N then (40000 / ((r : ℝ) - 1)) * (1 + Real.log (Real.log N)) else 0)
        ≤ ∑ r ∈ T, (80000 * (1 + Real.log (Real.log N))) * ((r : ℝ) ^ 2)⁻¹ := sum_le_sum hpt
      _ ≤ ∑ k ∈ Ioc Y N, (80000 * (1 + Real.log (Real.log N))) * ((k : ℝ) ^ 2)⁻¹ :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
      _ = (80000 * (1 + Real.log (Real.log N))) * ∑ k ∈ Ioc Y N, ((k : ℝ) ^ 2)⁻¹ :=
          (mul_sum _ _ _).symm
      _ ≤ (80000 * (1 + Real.log (Real.log N))) * (Y : ℝ)⁻¹ := by
          gcongr
          exact sum_Ioc_inv_sq_le Y N (by omega) hYN
      _ = (80000 / Y) * (1 + Real.log (Real.log N)) := by ring
  calc ∑ r ∈ T, (r : ℝ)⁻¹ * ∑ q ∈ Q.filter (fun q => r ∣ q - 1), (q : ℝ)⁻¹
      ≤ ∑ r ∈ T, (r : ℝ)⁻¹ * ((1 + Real.log r) / r +
          (if r ^ 2 ≤ N then (40000 / ((r : ℝ) - 1)) * (1 + Real.log (Real.log N)) else 0)) := by
        refine sum_le_sum fun r hr => ?_
        exact mul_le_mul_of_nonneg_left (hsingle r hr) (by positivity)
    _ = ∑ r ∈ T, (r : ℝ)⁻¹ * ((1 + Real.log r) / r) +
        ∑ r ∈ T, (r : ℝ)⁻¹ *
          (if r ^ 2 ≤ N then (40000 / ((r : ℝ) - 1)) * (1 + Real.log (Real.log N)) else 0) := by
        simp_rw [mul_add, sum_add_distrib]
    _ ≤ 6 / Real.sqrt Y + (80000 / Y) * (1 + Real.log (Real.log N)) := add_le_add hsum1 hsum2

/-! ### Module 2: Quantitative Dirichlet lower bound via LSeries_residueClass_lower_bound -/

def goodRes (R : ℕ) : Finset (ZMod R) :=
  if h : R = 0 then ∅ else
    let : NeZero R := ⟨h⟩
    Finset.univ.filter fun a => IsUnit a ∧ IsUnit (a - 1)

lemma mem_goodRes_iff {R : ℕ} [NeZero R] (a : ZMod R) :
    a ∈ goodRes R ↔ IsUnit a ∧ IsUnit (a - 1) := by
  rw [goodRes, dif_neg (NeZero.ne R), mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩

lemma isUnit_of_mem_goodRes {R : ℕ} [NeZero R] {a : ZMod R} (ha : a ∈ goodRes R) :
    IsUnit a :=
  ((mem_goodRes_iff a).mp ha).1

lemma card_goodRes_prime {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    (goodRes p).card = p - 2 := by
  let : Fact p.Prime := ⟨hp⟩
  have hset : goodRes p = (Finset.univ.erase (0 : ZMod p)).erase 1 := by
    ext a
    rw [mem_goodRes_iff, mem_erase, mem_erase]
    rw [isUnit_iff_ne_zero, isUnit_iff_ne_zero, sub_ne_zero]
    simp only [mem_univ, ne_eq, and_true]
    tauto
  have h1mem : (1 : ZMod p) ∈ (Finset.univ.erase (0 : ZMod p)) :=
    mem_erase.mpr ⟨one_ne_zero, mem_univ _⟩
  rw [hset, card_erase_of_mem h1mem, card_erase_of_mem (mem_univ _), Finset.card_univ, ZMod.card]
  omega

lemma card_goodRes_mul {m n : ℕ} [NeZero m] [NeZero n] (hcop : m.Coprime n) :
    (goodRes (m * n)).card = (goodRes m).card * (goodRes n).card := by
  let e : ZMod (m * n) ≃+* ZMod m × ZMod n := ZMod.chineseRemainder hcop
  have hisu : ∀ (x : ZMod (m * n)), IsUnit x ↔ IsUnit (e x) := fun x =>
    ⟨fun h => h.map e, fun h => by simpa using h.map e.symm⟩
  have hisu' : ∀ (y : ZMod m × ZMod n), IsUnit y ↔ IsUnit (e.symm y) := fun y =>
    ⟨fun h => h.map e.symm, fun h => by simpa using h.map e⟩
  rw [← card_product]
  refine Finset.card_bij (fun a _ => e a) ?_ ?_ ?_
  · intro a ha
    rw [mem_goodRes_iff] at ha
    rw [mem_product, mem_goodRes_iff, mem_goodRes_iff]
    have h1 : IsUnit (e a) := (hisu a).mp ha.1
    have h2 : IsUnit (e a - 1) := by
      have heq : e (a - 1) = e a - 1 := by rw [map_sub, map_one]
      rw [← heq]
      exact (hisu (a - 1)).mp ha.2
    rw [Prod.isUnit_iff] at h1 h2
    exact ⟨⟨h1.1, h2.1⟩, ⟨h1.2, h2.2⟩⟩
  · intro a _ b _ hab
    exact e.injective hab
  · intro uv huv
    rw [mem_product, mem_goodRes_iff, mem_goodRes_iff] at huv
    refine ⟨e.symm uv, ?_, e.apply_symm_apply uv⟩
    rw [mem_goodRes_iff]
    have h1 : IsUnit uv := Prod.isUnit_iff.mpr ⟨huv.1.1, huv.2.1⟩
    have h2 : IsUnit (uv - 1) := Prod.isUnit_iff.mpr ⟨huv.1.2, huv.2.2⟩
    refine ⟨(hisu' uv).mp h1, ?_⟩
    have heq : e.symm (uv - 1) = e.symm uv - 1 := by rw [map_sub, map_one]
    rw [← heq]
    exact (hisu' (uv - 1)).mp h2

lemma ratio_goodRes_prodPrimes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ 3 ≤ p) :
    ((goodRes (∏ p ∈ S, p)).card : ℝ) / ((∏ p ∈ S, p).totient : ℝ) =
      ∏ p ∈ S, ((p : ℝ) - 2) / ((p : ℝ) - 1) := by
  induction S using Finset.induction_on with
  | empty =>
    have h1 : goodRes 1 = Finset.univ := by
      ext a
      rw [mem_goodRes_iff]
      exact ⟨fun _ => mem_univ _, fun _ =>
        ⟨by rw [Subsingleton.elim a 1]; exact isUnit_one,
          by rw [Subsingleton.elim (a - 1) 1]; exact isUnit_one⟩⟩
    simp [h1]
  | insert p s hps ih =>
    have hp := hS p (mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime ∧ 3 ≤ q := fun q hq => hS q (mem_insert_of_mem hq)
    have ihs := ih hs
    set m := ∏ q ∈ s, q
    have hm_pos : 0 < m := prod_pos fun q hq => (hs q hq).1.pos
    let : NeZero p := ⟨hp.1.pos.ne'⟩
    let : NeZero m := ⟨hm_pos.ne'⟩
    have hphi_ne : (m.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hm_pos).ne'
    have hp1_ne : (p : ℝ) - 1 ≠ 0 := by
      have : (3 : ℝ) ≤ p := by exact_mod_cast hp.2
      linarith
    have hcop : p.Coprime m := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hqp := (hs q hq).1
      exact (Nat.coprime_primes hp.1 hqp).mpr (fun heq => hps (heq ▸ hq))
    rw [prod_insert hps, card_goodRes_mul hcop, card_goodRes_prime hp.1 hp.2,
      Nat.totient_mul hcop, Nat.totient_prime hp.1, prod_insert hps]
    push_cast
    rw [Nat.cast_sub (by omega : 2 ≤ p), Nat.cast_sub (by omega : 1 ≤ p)]
    push_cast
    rw [← ihs]
    field_simp

lemma prod_odd_integers_ratio_sq_ge (M : ℕ) :
    ((4 * (max M 1 : ℕ) : ℝ))⁻¹ ≤
      (∏ i ∈ range M, ((2 * (i + 1) - 1 : ℝ) / (2 * (i + 1)))) ^ 2 := by
  induction M with
  | zero => norm_num
  | succ k ih =>
    cases k with
    | zero => norm_num
    | succ m =>
      set k := m + 1
      have hk_pos : (0 : ℝ) < k := by positivity
      have hk1_pos : (0 : ℝ) < k + 1 := by positivity
      have hmax_k : max k 1 = k := max_eq_left (by omega)
      have hmax_sk : max (k + 1) 1 = k + 1 := max_eq_left (by omega)
      rw [hmax_k] at ih
      rw [hmax_sk, prod_range_succ, mul_pow]
      have hstep : (k : ℝ) / ((k : ℝ) + 1) ≤
          ((2 * ((k : ℝ) + 1) - 1) / (2 * ((k : ℝ) + 1))) ^ 2 := by
        rw [div_pow, div_le_div_iff₀ hk1_pos (by positivity)]
        nlinarith
      calc ((4 * ((k + 1 : ℕ) : ℝ))⁻¹)
          = (4 * (k : ℝ))⁻¹ * ((k : ℝ) / ((k : ℝ) + 1)) := by
              push_cast; field_simp
        _ ≤ (∏ i ∈ range k, ((2 * (i + 1) - 1 : ℝ) / (2 * (i + 1)))) ^ 2 *
              ((2 * ((k : ℝ) + 1) - 1) / (2 * ((k : ℝ) + 1))) ^ 2 := by
              refine mul_le_mul ih hstep (by positivity) (by positivity)
        _ = (∏ i ∈ range k, ((2 * (i + 1) - 1 : ℝ) / (2 * (i + 1)))) ^ 2 *
              ((2 * ((k : ℕ) + 1 : ℝ) - 1) / (2 * ((k : ℕ) + 1 : ℝ))) ^ 2 := rfl

lemma prod_odd_primes_ratio_ge (Y : ℕ) (hY : 3 ≤ Y) :
    (1 : ℝ) / Real.sqrt (4 * Y) ≤
      ∏ p ∈ (Icc 3 Y).filter Nat.Prime, ((p : ℝ) - 2) / ((p : ℝ) - 1) := by
  set S := (Icc 3 Y).filter Nat.Prime
  set L := S.sort (· ≤ ·)
  have hmemL : ∀ p ∈ L, p ∈ S := fun p hp => (S.mem_sort (· ≤ ·)).mp hp
  have hL_props : ∀ p ∈ L, p.Prime ∧ 3 ≤ p ∧ p ≤ Y ∧ p % 2 = 1 := by
    intro p hp
    have hpS := hmemL p hp
    simp only [S, mem_filter, mem_Icc] at hpS
    have hodd : p % 2 = 1 := by
      rcases hpS.2.eq_two_or_odd with rfl | h
      · omega
      · exact h
    exact ⟨hpS.2, hpS.1.1, hpS.1.2, hodd⟩
  have hsorted_le : L.Pairwise (· ≤ ·) := S.pairwise_sort (· ≤ ·)
  have hnodup : L.Nodup := S.sort_nodup (· ≤ ·)
  have hlower : ∀ i (hi : i < L.length), 2 * i + 3 ≤ L[i] := by
    intro i
    induction i with
    | zero =>
      intro hi
      exact (hL_props L[0] (List.getElem_mem hi)).2.1
    | succ j ih =>
      intro hi
      have hj : j < L.length := by omega
      have hih := ih hj
      have hle : L[j] ≤ L[j + 1] := List.pairwise_iff_getElem.mp hsorted_le j (j + 1) hj hi (by omega)
      have hne : L[j] ≠ L[j + 1] := fun he => by
        rw [List.Nodup.getElem_inj_iff hnodup] at he
        omega
      have hlt : L[j] < L[j + 1] := lt_of_le_of_ne hle hne
      have ho1 := (hL_props L[j] (List.getElem_mem hj)).2.2.2
      have ho2 := (hL_props L[j + 1] (List.getElem_mem hi)).2.2.2
      omega
  have hlist_prod : ∀ l : List ℝ, l.prod = ∏ i ∈ range l.length, l[i]! := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih =>
      simp [List.prod_cons, Finset.prod_range_succ', ih, mul_comm]
  have hprod_eq :
      ∏ p ∈ S, ((p : ℝ) - 2) / ((p : ℝ) - 1) =
        ∏ i ∈ range L.length, ((L[i]! : ℝ) - 2) / ((L[i]! : ℝ) - 1) := by
    let f : ℕ → ℝ := fun p => ((p : ℝ) - 2) / ((p : ℝ) - 1)
    have hto : L.toFinset = S := by ext p; simp [L]
    have hprod : ∏ p ∈ S, f p = (L.map f).prod := by
      rw [← hto, List.prod_toFinset f (S.sort_nodup (· ≤ ·))]
    rw [hprod, hlist_prod (L.map f), List.length_map]
    refine prod_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    simp [f, hi]
  have hterm_ge : ∀ i ∈ range L.length,
      (2 * (i + 1) - 1 : ℝ) / (2 * (i + 1)) ≤ ((L[i]! : ℝ) - 2) / ((L[i]! : ℝ) - 1) := by
    intro i hi
    rw [mem_range] at hi
    have hli : 2 * i + 3 ≤ L[i] := hlower i hi
    have hget : L[i]! = L[i] := by simp [hi]
    rw [hget]
    have hli_cast : (2 * (i : ℝ) + 3) ≤ (L[i] : ℝ) := by exact_mod_cast hli
    have hi_pos : (0 : ℝ) < 2 * ((i : ℝ) + 1) := by positivity
    have hL_pos : (0 : ℝ) < (L[i] : ℝ) - 1 := by linarith
    rw [div_le_div_iff₀ hi_pos hL_pos]
    nlinarith
  have hterm_nonneg : ∀ i : ℕ, 0 ≤ (2 * ((i : ℝ) + 1) - 1) / (2 * ((i : ℝ) + 1)) := fun i =>
    div_nonneg (by linarith [show (0 : ℝ) ≤ i by positivity]) (by positivity)
  have hprod_le :
      ∏ i ∈ range L.length, (2 * (i + 1) - 1 : ℝ) / (2 * (i + 1)) ≤
        ∏ p ∈ S, ((p : ℝ) - 2) / ((p : ℝ) - 1) := by
    rw [hprod_eq]
    exact prod_le_prod (fun i _ => hterm_nonneg i) hterm_ge
  have hnonneg : 0 ≤ ∏ i ∈ range L.length, (2 * (i + 1) - 1 : ℝ) / (2 * (i + 1)) :=
    prod_nonneg fun i _ => hterm_nonneg i
  by_cases hlen : L.length = 0
  · rw [hlen, prod_range_zero] at hprod_le
    have h12 : (1 : ℝ) ≤ 4 * Y := by
      have : (3 : ℝ) ≤ Y := by exact_mod_cast hY
      linarith
    have hsq1 : 1 ≤ Real.sqrt (4 * Y) := Real.one_le_sqrt.mpr h12
    have hdiv1 : (1 : ℝ) / Real.sqrt (4 * Y) ≤ 1 := div_le_one_of_le₀ hsq1 (Real.sqrt_nonneg _)
    exact hdiv1.trans hprod_le
  · have hlen_pos : 1 ≤ L.length := Nat.pos_of_ne_zero hlen
    have h2len : L.length ≤ Y := by
      have hlast := hlower (L.length - 1) (by omega)
      have hleY := (hL_props L[L.length - 1] (List.getElem_mem (by omega))).2.2.1
      omega
    have hmax : max L.length 1 = L.length := max_eq_left hlen_pos
    have hsq := prod_odd_integers_ratio_sq_ge L.length
    rw [hmax] at hsq
    have h4Y : (4 * (Y : ℝ))⁻¹ ≤ (4 * (L.length : ℝ))⁻¹ := by
      gcongr
    have hsq_le : ((1 : ℝ) / Real.sqrt (4 * Y)) ^ 2 ≤
        (∏ i ∈ range L.length, (2 * (i + 1) - 1 : ℝ) / (2 * (i + 1))) ^ 2 := by
      have h4Ypos : (0 : ℝ) ≤ 4 * Y := by positivity
      rw [div_pow, one_pow, Real.sq_sqrt h4Ypos, one_div]
      exact h4Y.trans hsq
    have hsqrt := Real.sqrt_le_sqrt hsq_le
    rw [Real.sqrt_sq (by positivity), Real.sqrt_sq hnonneg] at hsqrt
    exact hsqrt.trans hprod_le

lemma lseries_prime_residueClass_lower_bound {R : ℕ} [NeZero R] (a : ZMod R) (ha : IsUnit a) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ Set.Ioc 1 2,
      (R.totient : ℝ)⁻¹ / (x - 1) - B ≤
        ∑' n : ℕ, if n.Prime ∧ (n : ZMod R) = a then Real.log n / (n : ℝ) ^ x else 0 := by
  obtain ⟨C, hC⟩ := ArithmeticFunction.vonMangoldt.LSeries_residueClass_lower_bound ha
  let nonPrime : ℕ → ℝ := fun n =>
    (if n.Prime then 0 else ArithmeticFunction.vonMangoldt.residueClass a n) / n
  have hnp_sum : Summable nonPrime :=
    ArithmeticFunction.vonMangoldt.summable_residueClass_non_primes_div a
  let D : ℝ := ∑' n, nonPrime n
  refine ⟨max (C + D) 0, le_max_right _ _, fun x hx => ?_⟩
  have hx1 : (1 : ℝ) < x := hx.1
  have hs_all : Summable (fun n : ℕ => ArithmeticFunction.vonMangoldt.residueClass a n / (n : ℝ) ^ x) :=
    LSeries.summable_real_of_abscissaOfAbsConv_lt
      ((ArithmeticFunction.vonMangoldt.abscissaOfAbsConv_residueClass_le_one a).trans_lt (by exact_mod_cast hx1))
  let pTerm : ℕ → ℝ := fun n =>
    if n.Prime ∧ (n : ZMod R) = a then Real.log n / (n : ℝ) ^ x else 0
  let npTerm : ℕ → ℝ := fun n =>
    (if n.Prime then 0 else ArithmeticFunction.vonMangoldt.residueClass a n) / (n : ℝ) ^ x
  have hp_eq : ∀ n, pTerm n =
      (if n.Prime then ArithmeticFunction.vonMangoldt.residueClass a n else 0) / (n : ℝ) ^ x := by
    intro n
    dsimp [pTerm]
    by_cases hn : n.Prime <;> by_cases hmod : (n : ZMod R) = a
    · simp [hn, hmod, ArithmeticFunction.vonMangoldt.residueClass,
        ArithmeticFunction.vonMangoldt_apply_prime hn]
    · simp [hn, hmod, ArithmeticFunction.vonMangoldt.residueClass]
    · simp [hn]
    · simp [hn]
  have hp_sum : Summable pTerm := by
    refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hs_all
    · dsimp [pTerm]
      split_ifs with h
      · exact div_nonneg (Real.log_natCast_nonneg n) (Real.rpow_nonneg n.cast_nonneg x)
      · exact le_rfl
    · rw [hp_eq n]
      refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg n.cast_nonneg x)
      split_ifs
      · exact le_rfl
      · exact ArithmeticFunction.vonMangoldt.residueClass_nonneg a n
  have hnp_x_sum : Summable npTerm := by
    refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hs_all
    · dsimp [npTerm]
      refine div_nonneg ?_ (Real.rpow_nonneg n.cast_nonneg x)
      split_ifs
      · exact le_rfl
      · exact ArithmeticFunction.vonMangoldt.residueClass_nonneg a n
    · dsimp [npTerm]
      refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg n.cast_nonneg x)
      split_ifs
      · exact ArithmeticFunction.vonMangoldt.residueClass_nonneg a n
      · exact le_rfl
  have hsplit : ∑' n, ArithmeticFunction.vonMangoldt.residueClass a n / (n : ℝ) ^ x =
      (∑' n, pTerm n) + (∑' n, npTerm n) := by
    rw [← hp_sum.tsum_add hnp_x_sum]
    refine tsum_congr fun n => ?_
    rw [hp_eq n]
    dsimp [npTerm]
    rw [← add_div]
    split_ifs <;> ring
  have hnp_le : ∑' n, npTerm n ≤ D := by
    refine hnp_x_sum.tsum_le_tsum (fun n => ?_) hnp_sum
    rcases n.eq_zero_or_pos with rfl | hn
    · simp [npTerm, nonPrime]
    · dsimp [npTerm, nonPrime]
      refine div_le_div_of_nonneg_left ?_ (by exact_mod_cast hn) ?_
      · split_ifs
        · exact le_rfl
        · exact ArithmeticFunction.vonMangoldt.residueClass_nonneg a n
      · conv_lhs => rw [← Real.rpow_one (n : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hx1.le
  have hlb := hC hx
  rw [hsplit] at hlb
  have hmax : C + D ≤ max (C + D) 0 := le_max_left _ _
  linarith

def primeTerm (x : ℝ) (n : ℕ) : ℝ :=
  if n.Prime then Real.log n / (n : ℝ) ^ x else 0

lemma prime_tail_rpow_le (x X : ℝ) (hx1 : 1 < x) (hx2 : x ≤ 2) (hX2 : 2 ≤ X) :
    Summable (primeTerm x) ∧
      (∑' k : ℕ, primeTerm x (k + (⌊X⌋₊ + 1))) ≤
        (8 * Real.log 4 / (x - 1)) * X ^ (-(x - 1)) := by
  let g : ℕ → ℝ := primeTerm x
  have hg_sum : Summable g := by
    have hs1 : Summable (fun n : ℕ =>
        ArithmeticFunction.vonMangoldt.residueClass (0 : ZMod 1) n / (n : ℝ) ^ x) :=
      LSeries.summable_real_of_abscissaOfAbsConv_lt
        ((ArithmeticFunction.vonMangoldt.abscissaOfAbsConv_residueClass_le_one (0 : ZMod 1)).trans_lt
          (by exact_mod_cast hx1))
    refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hs1
    · dsimp [g, primeTerm]; split_ifs
      · exact div_nonneg (Real.log_natCast_nonneg n) (Real.rpow_nonneg n.cast_nonneg x)
      · exact le_rfl
    · dsimp [g, primeTerm]
      by_cases hn : n.Prime
      · rw [if_pos hn]
        have hres : ArithmeticFunction.vonMangoldt.residueClass (0 : ZMod 1) n = Real.log n := by
          simp [ArithmeticFunction.vonMangoldt.residueClass, Subsingleton.elim (n : ZMod 1) 0,
            ArithmeticFunction.vonMangoldt_apply_prime hn]
        rw [hres]
      · rw [if_neg hn]
        exact div_nonneg (ArithmeticFunction.vonMangoldt.residueClass_nonneg _ _)
          (Real.rpow_nonneg n.cast_nonneg x)
  have hg_shift : Summable (fun k : ℕ => g (k + (⌊X⌋₊ + 1))) :=
    (summable_nat_add_iff (⌊X⌋₊ + 1)).mpr hg_sum
  refine ⟨hg_sum, ?_⟩
  have hblock : ∀ j : ℕ,
      ∑ n ∈ Ioc ⌊2 ^ j * X⌋₊ ⌊2 ^ (j + 1) * X⌋₊, g n ≤
        (2 * Real.log 4) * X ^ (-(x - 1)) * (2 ^ (-(x - 1))) ^ j := by
    intro j
    have hA : 0 < 2 ^ j * X := by positivity
    have h2jX : 2 ^ j * X ≤ 2 ^ (j + 1) * X := by
      rw [pow_succ]; nlinarith
    have hpt : ∀ n ∈ Ioc ⌊2 ^ j * X⌋₊ ⌊2 ^ (j + 1) * X⌋₊,
        g n ≤ (if n.Prime then Real.log n else 0) * (2 ^ j * X) ^ (-x) := by
      intro n hn
      dsimp [g, primeTerm]
      split_ifs with hp
      · have hgt : 2 ^ j * X < n := (Nat.floor_lt hA.le).mp (mem_Ioc.mp hn).1
        have hpow : (n : ℝ) ^ (-x) ≤ (2 ^ j * X) ^ (-x) :=
          Real.rpow_le_rpow_of_nonpos hA hgt.le (by linarith)
        rw [div_eq_mul_inv, ← Real.rpow_neg n.cast_nonneg]
        exact mul_le_mul_of_nonneg_left hpow (Real.log_natCast_nonneg n)
      · simp
    have htheta : ∑ n ∈ Ioc ⌊2 ^ j * X⌋₊ ⌊2 ^ (j + 1) * X⌋₊, (if n.Prime then Real.log n else 0) ≤
        Real.log 4 * (2 ^ (j + 1) * X) := by
      calc ∑ n ∈ Ioc ⌊2 ^ j * X⌋₊ ⌊2 ^ (j + 1) * X⌋₊, (if n.Prime then Real.log n else 0)
          = ∑ n ∈ (Ioc ⌊2 ^ j * X⌋₊ ⌊2 ^ (j + 1) * X⌋₊).filter Nat.Prime, Real.log n := by
            rw [sum_filter]
        _ ≤ ∑ n ∈ (Ioc 0 ⌊2 ^ (j + 1) * X⌋₊).filter Nat.Prime, Real.log n := by
            refine sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ ?_) ?_
            · exact Ioc_subset_Ioc_left (Nat.zero_le _)
            · intro _ _ _; exact Real.log_natCast_nonneg _
        _ = Chebyshev.theta (2 ^ (j + 1) * X) := by rw [Chebyshev.theta]
        _ ≤ Real.log 4 * (2 ^ (j + 1) * X) := Chebyshev.theta_le_log4_mul_x (by positivity)
    calc ∑ n ∈ Ioc ⌊2 ^ j * X⌋₊ ⌊2 ^ (j + 1) * X⌋₊, g n
        ≤ ∑ n ∈ Ioc ⌊2 ^ j * X⌋₊ ⌊2 ^ (j + 1) * X⌋₊,
            (if n.Prime then Real.log n else 0) * (2 ^ j * X) ^ (-x) := sum_le_sum hpt
      _ = (∑ n ∈ Ioc ⌊2 ^ j * X⌋₊ ⌊2 ^ (j + 1) * X⌋₊,
            if n.Prime then Real.log n else 0) * (2 ^ j * X) ^ (-x) := (sum_mul _ _ _).symm
      _ ≤ (Real.log 4 * (2 ^ (j + 1) * X)) * (2 ^ j * X) ^ (-x) := by
            gcongr
      _ = (2 * Real.log 4) * X ^ (-(x - 1)) * (2 ^ (-(x - 1))) ^ j := by
            have hXpos : 0 < X := by linarith
            rw [Real.mul_rpow (by positivity) hXpos.le, ← Real.rpow_natCast (2 : ℝ) j,
              ← Real.rpow_mul (by norm_num)]
            have h1 : (2 : ℝ) ^ (j + 1) = 2 * (2 : ℝ) ^ (j : ℝ) := by
              rw [pow_succ, mul_comm, Real.rpow_natCast]
            have h2 : (2 : ℝ) ^ (j : ℝ) * (2 : ℝ) ^ ((j : ℝ) * (-x)) =
                ((2 : ℝ) ^ (-(x - 1))) ^ j := by
              rw [← Real.rpow_add (by norm_num), ← Real.rpow_natCast ((2 : ℝ) ^ (-(x - 1))) j,
                ← Real.rpow_mul (by norm_num)]
              congr 1; ring
            have h3 : X * X ^ (-x) = X ^ (-(x - 1)) := by
              conv_lhs => lhs; rw [← Real.rpow_one X]
              rw [← Real.rpow_add hXpos]
              congr 1; ring
            calc (Real.log 4 * (2 ^ (j + 1) * X)) * ((2 : ℝ) ^ (↑j * -x) * X ^ (-x))
                = (2 * Real.log 4) * (X * X ^ (-x)) *
                    ((2 : ℝ) ^ (j : ℝ) * (2 : ℝ) ^ ((j : ℝ) * (-x))) := by
                  rw [h1]; ring
              _ = (2 * Real.log 4) * X ^ (-(x - 1)) * (2 ^ (-(x - 1))) ^ j := by
                  rw [h2, h3]
  have hK : ∀ K : ℕ, ∑ n ∈ Ioc ⌊X⌋₊ ⌊2 ^ K * X⌋₊, g n ≤
      (2 * Real.log 4) * X ^ (-(x - 1)) * ∑ j ∈ range K, (2 ^ (-(x - 1))) ^ j := by
    intro K
    induction K with
    | zero => simp
    | succ k ih =>
      have hm1 : ⌊X⌋₊ ≤ ⌊2 ^ k * X⌋₊ := Nat.floor_mono (le_mul_of_one_le_left (by linarith) (one_le_pow₀ (by norm_num)))
      have hm2 : ⌊2 ^ k * X⌋₊ ≤ ⌊2 ^ (k + 1) * X⌋₊ :=
        Nat.floor_mono (by rw [pow_succ]; nlinarith [pow_pos (show (0 : ℝ) < 2 by norm_num) k])
      rw [← sum_Ioc_consecutive g hm1 hm2]
      rw [sum_range_succ, mul_add]
      exact add_le_add ih (hblock k)
  have hgeom : ∀ K : ℕ, ∑ j ∈ range K, (2 ^ (-(x - 1))) ^ j ≤ 4 / (x - 1) := by
    intro K
    set r : ℝ := (2 : ℝ) ^ (-(x - 1))
    have hr_nonneg : 0 ≤ r := by positivity
    have hr_lt1 : r < 1 := by
      dsimp [r]
      rw [Real.rpow_neg (by norm_num), inv_lt_one_iff₀]
      right
      exact Real.one_lt_rpow (by norm_num) (by linarith)
    have hsum_r : ∑ j ∈ range K, r ^ j ≤ (1 - r)⁻¹ := by
      have hg := geom_sum_eq hr_lt1.ne K
      rw [hg]
      have h1r : 0 < 1 - r := sub_pos.mpr hr_lt1
      have heq_sub : (r ^ K - 1) / (r - 1) = (1 - r ^ K) / (1 - r) := by
        rw [← neg_div_neg_eq, neg_sub, neg_sub]
      rw [heq_sub, div_le_iff₀ h1r, inv_mul_cancel₀ h1r.ne']
      linarith [pow_nonneg hr_nonneg K]
    have h1r_ge : (x - 1) / 4 ≤ 1 - r := by
      have hu0 : 0 ≤ (x - 1) * Real.log 2 := mul_nonneg (by linarith) (Real.log_nonneg (by norm_num))
      have hu1 : (x - 1) * Real.log 2 ≤ 1 := by
        have hlt := Real.log_two_lt_d9
        nlinarith
      have hexp : 1 + (x - 1) * Real.log 2 ≤ (2 : ℝ) ^ (x - 1) := by
        rw [Real.rpow_def_of_pos (by norm_num), mul_comm]
        linarith [Real.add_one_le_exp (Real.log 2 * (x - 1))]
      have hr_le : r ≤ (1 + (x - 1) * Real.log 2)⁻¹ := by
        dsimp [r]
        rw [Real.rpow_neg (by norm_num)]
        exact inv_anti₀ (by linarith) hexp
      have hlog2 : 1 / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hsub1 : (x - 1) * Real.log 2 / (1 + (x - 1) * Real.log 2) ≤ 1 - r := by
        have : 1 - (1 + (x - 1) * Real.log 2)⁻¹ =
            ((x - 1) * Real.log 2) / (1 + (x - 1) * Real.log 2) := by
          field_simp; ring
        linarith
      have hsub2 : (x - 1) / 4 ≤ ((x - 1) * Real.log 2) / (1 + (x - 1) * Real.log 2) := by
        rw [div_le_div_iff₀ (by norm_num) (by linarith)]
        nlinarith
      exact hsub2.trans hsub1
    calc ∑ j ∈ range K, r ^ j ≤ (1 - r)⁻¹ := hsum_r
      _ ≤ ((x - 1) / 4)⁻¹ := inv_anti₀ (by linarith) h1r_ge
      _ = 4 / (x - 1) := by rw [inv_div]
  have hpartial : ∀ m : ℕ, ∑ k ∈ range m, g (k + (⌊X⌋₊ + 1)) ≤
      (8 * Real.log 4 / (x - 1)) * X ^ (-(x - 1)) := by
    intro m
    let K := ⌊X⌋₊ + m
    have hshift : ∑ k ∈ range m, g (k + (⌊X⌋₊ + 1)) = ∑ n ∈ Ioc ⌊X⌋₊ (⌊X⌋₊ + m), g n := by
      refine Finset.sum_bij (fun k _ => k + (⌊X⌋₊ + 1)) ?_ ?_ ?_ ?_
      · intro k hk
        rw [mem_range] at hk
        rw [mem_Ioc]
        omega
      · intro a _ b _ hab; omega
      · intro n hn
        rw [mem_Ioc] at hn
        refine ⟨n - (⌊X⌋₊ + 1), mem_range.mpr (by omega), by omega⟩
      · intro k _; rfl
    have hKm : ⌊X⌋₊ + m ≤ ⌊2 ^ K * X⌋₊ := by
      have h1 : (K : ℝ) ≤ 2 ^ K := by
        exact_mod_cast Nat.lt_pow_self (n := K) (by norm_num : 1 < 2) |>.le
      have h2 : ((⌊X⌋₊ + m : ℕ) : ℝ) ≤ 2 ^ K * X := by
        calc ((⌊X⌋₊ + m : ℕ) : ℝ) = (K : ℝ) := rfl
          _ ≤ 2 ^ K := h1
          _ ≤ 2 ^ K * X := le_mul_of_one_le_right (by positivity) (by linarith)
      exact Nat.le_floor h2
    calc ∑ k ∈ range m, g (k + (⌊X⌋₊ + 1))
        = ∑ n ∈ Ioc ⌊X⌋₊ (⌊X⌋₊ + m), g n := hshift
      _ ≤ ∑ n ∈ Ioc ⌊X⌋₊ ⌊2 ^ K * X⌋₊, g n :=
          sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_right hKm) fun n _ _ => by
            dsimp [g, primeTerm]; split_ifs
            · exact div_nonneg (Real.log_natCast_nonneg n) (Real.rpow_nonneg n.cast_nonneg x)
            · exact le_rfl
      _ ≤ (2 * Real.log 4) * X ^ (-(x - 1)) * ∑ j ∈ range K, (2 ^ (-(x - 1))) ^ j := hK K
      _ ≤ (2 * Real.log 4) * X ^ (-(x - 1)) * (4 / (x - 1)) :=
          mul_le_mul_of_nonneg_left (hgeom K) (mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith) _))
      _ = (8 * Real.log 4 / (x - 1)) * X ^ (-(x - 1)) := by ring
  exact le_of_tendsto hg_shift.hasSum.tendsto_sum_nat (Filter.Eventually.of_forall hpartial)

lemma sum_inv_primes_goodRes_integrand_le (Y R : ℕ) [NeZero R] (A : Finset (ZMod R))
    (B : {a : ZMod R // a ∈ A} → ℝ) (Bsum : ℝ) (hBsum : Bsum = ∑ a ∈ A.attach, B a)
    (hB : ∀ a ∈ A.attach, ∀ x ∈ Set.Ioc 1 2,
      (R.totient : ℝ)⁻¹ / (x - 1) - B a ≤
        ∑' n : ℕ, if n.Prime ∧ (n : ZMod R) = a.1 then Real.log n / (n : ℝ) ^ x else 0)
    (Δ X x : ℝ) (hΔ0 : 0 < Δ) (hΔ4 : Δ ≤ 1 / 4) (hX2 : 2 ≤ X) (hY_fl : Y ≤ ⌊X⌋₊)
    (hx : x ∈ Set.Icc (1 + Δ) 2) (hXpow : X ^ (-Δ) = Δ ^ 2) :
    (A.card : ℝ) / R.totient / (x - 1) - (Bsum + Real.log 4 * Y + 8 * Real.log 4) ≤
      ∑ q ∈ (Ioc Y ⌊X⌋₊).filter (fun (q : ℕ) => q.Prime ∧ (q : ZMod R) ∈ A),
        Real.log q * Real.exp (-(Real.log q) * x) := by
  set Q := (Ioc Y ⌊X⌋₊).filter (fun (q : ℕ) => q.Prime ∧ (q : ZMod R) ∈ A)
  have hx_Ioc : x ∈ Set.Ioc 1 2 := ⟨by linarith [hx.1], hx.2⟩
  have hx1 : 1 < x := hx_Ioc.1
  let f : ℕ → ℝ := fun n => if n.Prime ∧ (n : ZMod R) ∈ A then Real.log n / (n : ℝ) ^ x else 0
  have hf_all : Summable (primeTerm x) :=
    (prime_tail_rpow_le x X hx1 hx.2 hX2).1
  have hf_sum : Summable f := by
    refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hf_all
    · dsimp [f]; split_ifs
      · exact div_nonneg (Real.log_natCast_nonneg n) (Real.rpow_nonneg n.cast_nonneg x)
      · exact le_rfl
    · dsimp [f, primeTerm]; split_ifs with h1 h2 h2
      · exact le_rfl
      · exact False.elim (h2 h1.1)
      · exact div_nonneg (Real.log_natCast_nonneg n) (Real.rpow_nonneg n.cast_nonneg x)
      · exact le_rfl
  have hfa_sum : ∀ a ∈ A.attach, Summable (fun n : ℕ =>
      if n.Prime ∧ (n : ZMod R) = a.1 then Real.log n / (n : ℝ) ^ x else 0) := by
    intro a _
    refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hf_all
    · split_ifs
      · exact div_nonneg (Real.log_natCast_nonneg n) (Real.rpow_nonneg n.cast_nonneg x)
      · exact le_rfl
    · dsimp [primeTerm]; split_ifs with h1 h2 h2
      · exact le_rfl
      · exact False.elim (h2 h1.1)
      · exact div_nonneg (Real.log_natCast_nonneg n) (Real.rpow_nonneg n.cast_nonneg x)
      · exact le_rfl
  have hsum_a : (A.card : ℝ) / R.totient / (x - 1) - Bsum ≤ ∑' n, f n := by
    have htsum_eq : ∑ a ∈ A.attach, ∑' n : ℕ,
        (if n.Prime ∧ (n : ZMod R) = a.1 then Real.log n / (n : ℝ) ^ x else 0) =
        ∑' n : ℕ, f n := by
      rw [← Summable.tsum_finsetSum hfa_sum]
      refine tsum_congr fun n => ?_
      dsimp [f]
      by_cases hp : n.Prime
      · by_cases hmem : (n : ZMod R) ∈ A
        · rw [if_pos ⟨hp, hmem⟩]
          rw [sum_eq_single ⟨(n : ZMod R), hmem⟩]
          · simp [hp]
          · intro b _ hne
            have hne1 : (n : ZMod R) ≠ b.1 := fun h => hne (Subtype.ext h.symm)
            simp [hne1]
          · intro h
            exact False.elim (h (mem_attach _ _))
        · rw [if_neg (fun h => hmem h.2)]
          refine sum_eq_zero fun b _ => ?_
          have hne1 : (n : ZMod R) ≠ b.1 := fun h => hmem (h ▸ b.2)
          simp [hne1]
      · rw [if_neg (fun h => hp h.1)]
        exact sum_eq_zero fun b _ => by simp [hp]
    have hlb : ∑ a ∈ A.attach, ((R.totient : ℝ)⁻¹ / (x - 1) - B a) ≤ ∑' n, f n := by
      rw [← htsum_eq]
      exact sum_le_sum fun a ha => hB a ha x hx_Ioc
    rw [sum_sub_distrib, sum_const, card_attach, nsmul_eq_mul, ← hBsum] at hlb
    calc (A.card : ℝ) / R.totient / (x - 1) - Bsum
        = (A.card : ℝ) * ((R.totient : ℝ)⁻¹ / (x - 1)) - Bsum := by ring
      _ ≤ ∑' n, f n := hlb
  have hsplit := hf_sum.sum_add_tsum_nat_add (⌊X⌋₊ + 1)
  have hrange_eq : ∑ n ∈ range (⌊X⌋₊ + 1), f n =
      ∑ n ∈ range (Y + 1), f n + ∑ q ∈ Q, Real.log q * Real.exp (-(Real.log q) * x) := by
    have hdisj : range (⌊X⌋₊ + 1) = range (Y + 1) ∪ Ioc Y ⌊X⌋₊ := by
      ext n; simp only [mem_range, mem_union, mem_Ioc]; omega
    rw [hdisj, sum_union (Finset.disjoint_left.mpr fun n hn1 hn2 => by
      simp only [mem_range, mem_Ioc] at hn1 hn2; omega)]
    congr 1
    have hQ_eq : ∑ n ∈ Ioc Y ⌊X⌋₊, f n = ∑ q ∈ Q, Real.log q / (q : ℝ) ^ x := by
      rw [← sum_filter]
    rw [hQ_eq]
    refine sum_congr rfl fun q hq => ?_
    have hqP : q.Prime := (mem_filter.mp hq).2.1
    have hqpos : (0 : ℝ) < q := by exact_mod_cast hqP.pos
    rw [div_eq_mul_inv, ← Real.rpow_neg hqpos.le, Real.rpow_def_of_pos hqpos]
    congr 2; ring
  have hsmall : ∑ n ∈ range (Y + 1), f n ≤ Real.log 4 * Y := by
    have hsub : ∀ n ∈ range (Y + 1), f n ≤ if n.Prime then Real.log n else 0 := by
      intro n _
      dsimp [f]
      split_ifs with h1 h2 h2
      · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast h1.1.one_lt.le
        have hpow1 : 1 ≤ (n : ℝ) ^ x := Real.one_le_rpow hn1 (by linarith)
        exact div_le_self (Real.log_natCast_nonneg n) hpow1
      · exact False.elim (h2 h1.1)
      · exact Real.log_natCast_nonneg n
      · exact le_rfl
    calc ∑ n ∈ range (Y + 1), f n
        ≤ ∑ n ∈ range (Y + 1), if n.Prime then Real.log n else 0 := sum_le_sum hsub
      _ = ∑ p ∈ (Ioc 0 Y).filter Nat.Prime, Real.log p := by
          rw [sum_filter]
          have hdecomp : range (Y + 1) = insert 0 (Ioc 0 Y) := by
            ext n; simp only [mem_range, mem_insert, mem_Ioc]; omega
          rw [hdecomp, sum_insert (by simp)]
          simp [Nat.not_prime_zero]
      _ = Chebyshev.theta Y := by rw [Chebyshev.theta, Nat.floor_natCast]
      _ ≤ Real.log 4 * Y := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg Y)
  have htail : ∑' k : ℕ, f (k + (⌊X⌋₊ + 1)) ≤ 8 * Real.log 4 := by
    have htail_le : ∑' k : ℕ, f (k + (⌊X⌋₊ + 1)) ≤ ∑' k : ℕ, primeTerm x (k + (⌊X⌋₊ + 1)) := by
      refine Summable.tsum_le_tsum (fun k => ?_)
        (hf_sum.comp_injective (add_left_injective (⌊X⌋₊ + 1)))
        (hf_all.comp_injective (add_left_injective (⌊X⌋₊ + 1)))
      dsimp [f, primeTerm]
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exact False.elim (h2 h1.1)
      · exact div_nonneg (Real.log_natCast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) x)
      · exact le_rfl
    have hbt_tail := (prime_tail_rpow_le x X hx1 hx.2 hX2).2
    have hX_pow : X ^ (-(x - 1)) ≤ Δ ^ 2 := by
      have hΔle : Δ ≤ x - 1 := by linarith [hx.1]
      have hpow_mono : X ^ (-(x - 1)) ≤ X ^ (-Δ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      exact hpow_mono.trans_eq hXpow
    have hΔx : (8 * Real.log 4 / (x - 1)) * X ^ (-(x - 1)) ≤ 8 * Real.log 4 := by
      have hdiv_le : 8 * Real.log 4 / (x - 1) ≤ 8 * Real.log 4 / Δ :=
        div_le_div_of_nonneg_left (by positivity) hΔ0 (by linarith [hx.1])
      calc (8 * Real.log 4 / (x - 1)) * X ^ (-(x - 1))
          ≤ (8 * Real.log 4 / Δ) * Δ ^ 2 :=
            mul_le_mul hdiv_le hX_pow (by positivity) (by positivity)
        _ = 8 * Real.log 4 * Δ := by field_simp
        _ ≤ 8 * Real.log 4 * 1 := by gcongr; linarith
        _ = 8 * Real.log 4 := mul_one _
    exact htail_le.trans (hbt_tail.trans hΔx)
  linarith [hsum_a, hsplit, hrange_eq, hsmall, htail]

lemma sum_inv_primes_goodRes_ge (Y : ℕ) (hY : 3 ≤ Y) :
    ∃ C_R : ℝ, 0 ≤ C_R ∧ ∀ Δ : ℝ, 0 < Δ → Δ ≤ 1 / 4 →
      let X := Real.exp ((2 / Δ) * Real.log (1 / Δ))
      (Y : ℝ) ≤ X →
      let R := ∏ r ∈ (Icc 3 Y).filter Nat.Prime, r
      let Q := (Ioc Y ⌊X⌋₊).filter (fun (q : ℕ) => q.Prime ∧ (q : ZMod R) ∈ goodRes R)
      ((goodRes R).card : ℝ) / R.totient * Real.log (1 / Δ) - C_R ≤ ∑ q ∈ Q, (q : ℝ)⁻¹ := by
  let S_Y := (Icc 3 Y).filter Nat.Prime
  let R := ∏ r ∈ S_Y, r
  have hR_pos : 0 < R := prod_pos fun r hr => (mem_filter.mp hr).2.pos
  let : NeZero R := ⟨hR_pos.ne'⟩
  let A := goodRes R
  choose B hB_nonneg hB using fun a : {a : ZMod R // a ∈ A} =>
    lseries_prime_residueClass_lower_bound a.1 (isUnit_of_mem_goodRes a.2)
  let Bsum : ℝ := ∑ a ∈ A.attach, B a
  have hBsum_nonneg : 0 ≤ Bsum := sum_nonneg fun a _ => hB_nonneg a
  let C_R : ℝ := Bsum + Real.log 4 * Y + 8 * Real.log 4
  have hCR_nonneg : 0 ≤ C_R := by positivity
  refine ⟨C_R, hCR_nonneg, fun Δ hΔ0 hΔ4 => ?_⟩
  dsimp only
  intro hYX
  set X := Real.exp ((2 / Δ) * Real.log (1 / Δ))
  set Q := (Ioc Y ⌊X⌋₊).filter (fun (q : ℕ) => q.Prime ∧ (q : ZMod R) ∈ A)
  have hX2 : 2 ≤ X := le_trans (by exact_mod_cast (by omega : 2 ≤ Y)) hYX
  have hY_fl : Y ≤ ⌊X⌋₊ := Nat.le_floor hYX
  have hXpow : X ^ (-Δ) = Δ ^ 2 := by
    dsimp [X]
    rw [← Real.exp_mul]
    have heq : (2 / Δ) * Real.log (1 / Δ) * (-Δ) = -2 * Real.log (1 / Δ) := by field_simp
    rw [heq, ← Real.log_rpow (by positivity) (-2 : ℝ)]
    rw [Real.exp_log (by positivity)]
    rw [one_div, Real.inv_rpow hΔ0.le, Real.rpow_neg hΔ0.le, inv_inv]
    norm_cast
  have hpt : ∀ x ∈ Set.Icc (1 + Δ) 2,
      (A.card : ℝ) / R.totient / (x - 1) - C_R ≤
        ∑ q ∈ Q, Real.log q * Real.exp (-(Real.log q) * x) := fun x hx =>
    sum_inv_primes_goodRes_integrand_le Y R A B Bsum rfl (fun a _ => hB a) Δ X x hΔ0 hΔ4
      hX2 hY_fl hx hXpow
  have hle_int : 1 + Δ ≤ (2 : ℝ) := by linarith
  have hint_l : IntervalIntegrable
      (fun x : ℝ => (A.card : ℝ) / R.totient / (x - 1) - C_R) volume (1 + Δ) 2 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hle_int]
    refine (ContinuousOn.div continuousOn_const (continuousOn_id.sub continuousOn_const) ?_).sub
      continuousOn_const
    intro x hx; dsimp; linarith [hx.1]
  have hint_r : IntervalIntegrable
      (fun x : ℝ => ∑ q ∈ Q, Real.log q * Real.exp (-(Real.log q) * x)) volume (1 + Δ) 2 := by
    refine ContinuousOn.intervalIntegrable ?_
    refine continuousOn_finsetSum Q fun q _ => ContinuousOn.mul continuousOn_const ?_
    exact Real.continuousOn_exp.comp (continuousOn_const.mul continuousOn_id) fun _ _ => Set.mem_univ _
  have hint_mono := intervalIntegral.integral_mono_on hle_int hint_l hint_r hpt
  have hint_lhs :
      ∫ x in (1 + Δ)..2, ((A.card : ℝ) / R.totient / (x - 1) - C_R) =
        ((A.card : ℝ) / R.totient) * Real.log (1 / Δ) - C_R * (1 - Δ) := by
    have hd : ∀ x ∈ Set.uIcc (1 + Δ) 2,
        HasDerivAt (fun t : ℝ => ((A.card : ℝ) / R.totient) * Real.log (t - 1) - C_R * t)
          ((A.card : ℝ) / R.totient / (x - 1) - C_R) x := by
      intro x hx
      rw [Set.uIcc_of_le hle_int] at hx
      have hx1 : x - 1 ≠ 0 := by linarith [hx.1]
      have h1 : HasDerivAt (fun t : ℝ => t - 1) 1 x := (hasDerivAt_id x).sub_const 1
      have h2 := ((Real.hasDerivAt_log hx1).comp x h1).const_mul ((A.card : ℝ) / R.totient)
      have h3 := (hasDerivAt_id x).const_mul C_R
      refine (h2.sub h3).congr_deriv ?_
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_l]
    have hlog1 : Real.log (2 - 1) = 0 := by norm_num
    have hlogΔ : Real.log (1 + Δ - 1) = -Real.log (1 / Δ) := by
      rw [add_sub_cancel_left, one_div, Real.log_inv, neg_neg]
    rw [hlog1, hlogΔ]
    ring
  have hint_rhs :
      ∫ x in (1 + Δ)..2, (∑ q ∈ Q, Real.log q * Real.exp (-(Real.log q) * x)) ≤
        ∑ q ∈ Q, (q : ℝ)⁻¹ := by
    have hf_int : ∀ q ∈ Q, IntervalIntegrable
        (fun x : ℝ => Real.log q * Real.exp (-(Real.log q) * x)) volume (1 + Δ) 2 := fun q _ =>
      ContinuousOn.intervalIntegrable
        (continuousOn_const.mul
          (Real.continuousOn_exp.comp (continuousOn_const.mul continuousOn_id) fun _ _ => Set.mem_univ _))
    rw [intervalIntegral.integral_finsetSum hf_int]
    refine sum_le_sum fun q hq => ?_
    have hqP : q.Prime := (mem_filter.mp hq).2.1
    have hqgt1 : (1 : ℝ) < q := by exact_mod_cast hqP.one_lt
    have hq0 : (0 : ℝ) < q := by linarith
    have hlogq : 0 < Real.log q := Real.log_pos hqgt1
    have hd : ∀ x ∈ Set.uIcc (1 + Δ) 2,
        HasDerivAt (fun t : ℝ => -Real.exp (-(Real.log q) * t))
          (Real.log q * Real.exp (-(Real.log q) * x)) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ => -(Real.log q) * t) (-(Real.log q)) x := by
        simpa using (hasDerivAt_id x).const_mul (-(Real.log q))
      have h2 := (Real.hasDerivAt_exp _).comp x h1 |>.neg
      refine h2.congr_deriv ?_
      ring
    have hi : IntervalIntegrable
        (fun x : ℝ => Real.log q * Real.exp (-(Real.log q) * x)) volume (1 + Δ) 2 :=
      ContinuousOn.intervalIntegrable (continuousOn_const.mul
        (Real.continuousOn_exp.comp (continuousOn_const.mul continuousOn_id) fun _ _ => Set.mem_univ _))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
    have h1 : Real.exp (-(Real.log q) * (1 + Δ)) ≤ (q : ℝ)⁻¹ := by
      have hq1 : Real.exp (-Real.log q * (1 + Δ)) ≤ Real.exp (-Real.log q) := by
        rw [Real.exp_le_exp]
        nlinarith
      calc Real.exp (-(Real.log q) * (1 + Δ))
          ≤ Real.exp (-Real.log q) := hq1
        _ = (q : ℝ)⁻¹ := by rw [Real.exp_neg, Real.exp_log hq0]
    have h2 : 0 ≤ Real.exp (-(Real.log q) * 2) := (Real.exp_pos _).le
    linarith
  have hCR_mul : C_R * (1 - Δ) ≤ C_R := by nlinarith
  rw [hint_lhs] at hint_mono
  linarith [hint_mono, hint_rhs, hCR_mul]

/-! ### Module 3: Periodic reduction mod M and Chebyshev second moment -/

lemma card_Ico_zmod_eq (d M : ℕ) (hd : 0 < d) (hdM : d ∣ M) (a : ZMod d) :
    ((Ico 0 M).filter (fun (n : ℕ) => (n : ZMod d) = a)).card = M / d := by
  let : NeZero d := ⟨hd.ne'⟩
  have hcast : ∀ n : ℕ, (n : ZMod d) = a ↔ n % d = a.val := by
    intro n
    constructor
    · intro h
      rw [← h, ZMod.val_natCast]
    · intro h
      calc (n : ZMod d) = ((n % d : ℕ) : ZMod d) := by rw [ZMod.natCast_mod]
        _ = ((a.val : ℕ) : ZMod d) := by rw [h]
        _ = a := ZMod.natCast_zmod_val a
  have hcard1 : ((range (M / d)) ×ˢ ({a.val} : Finset ℕ)).card = M / d := by
    rw [card_product, card_range, card_singleton, mul_one]
  rw [← hcard1]
  refine Finset.card_bij (fun n _ => (n / d, n % d)) ?_ ?_ ?_
  · intro n hn
    simp only [mem_filter, mem_product, mem_range, mem_singleton] at hn ⊢
    refine ⟨Nat.div_lt_of_lt_mul ?_, (hcast n).mp hn.2⟩
    rw [Nat.mul_div_cancel' hdM]
    exact (mem_Ico.mp hn.1).2
  · intro n₁ _ n₂ _ heq
    have h1 : n₁ / d = n₂ / d := congrArg Prod.fst heq
    have h2 : n₁ % d = n₂ % d := congrArg Prod.snd heq
    calc n₁ = d * (n₁ / d) + n₁ % d := (Nat.div_add_mod n₁ d).symm
      _ = d * (n₂ / d) + n₂ % d := by rw [h1, h2]
      _ = n₂ := Nat.div_add_mod n₂ d
  · intro ⟨q, r⟩ hqr
    simp only [mem_product, mem_range, mem_singleton] at hqr
    refine ⟨q * d + r, ?_, ?_⟩
    · simp only [mem_filter]
      have hrl : r < d := hqr.2 ▸ a.val_lt
      have hlt : q * d + r < M := by
        have hqm : (q + 1) * d ≤ M := by
          calc (q + 1) * d ≤ (M / d) * d := Nat.mul_le_mul_right d hqr.1
            _ = M := Nat.div_mul_cancel hdM
        nlinarith
      refine ⟨mem_Ico.mpr ⟨Nat.zero_le _, hlt⟩, (hcast _).mpr ?_⟩
      rw [mul_comm q d, Nat.mul_add_mod, Nat.mod_eq_of_lt hrl, hqr.2]
    · have hrl : r < d := hqr.2 ▸ a.val_lt
      apply Prod.ext
      · dsimp
        rw [mul_comm q d, Nat.mul_add_div hd, Nat.div_eq_of_lt hrl, add_zero]
      · dsimp
        rw [mul_comm q d, Nat.mul_add_mod, Nat.mod_eq_of_lt hrl]

lemma card_Ico_sub_zmod_le (d M : ℕ) (hd : 0 < d) (hdM : d ∣ M) {S : Finset ℕ}
    (hS : S ⊆ Ico 0 M) (hconst : ∀ n₁ ∈ S, ∀ n₂ ∈ S, (n₁ : ZMod d) = (n₂ : ZMod d)) :
    S.card ≤ M / d := by
  by_cases hemp : S = ∅
  · simp [hemp]
  obtain ⟨n₀, hn₀⟩ := nonempty_iff_ne_empty.mpr hemp
  have hsub : S ⊆ (Ico 0 M).filter (fun (n : ℕ) => (n : ZMod d) = (n₀ : ZMod d)) := by
    intro n hn
    exact mem_filter.mpr ⟨hS hn, hconst n hn n₀ hn₀⟩
  calc S.card ≤ ((Ico 0 M).filter (fun (n : ℕ) => (n : ZMod d) = (n₀ : ZMod d))).card :=
        card_le_card hsub
    _ = M / d := card_Ico_zmod_eq d M hd hdM _

lemma zmod_eq_of_mod_add_one_and_two_mul {q r n₁ n₂ : ℕ} (hq : q.Prime) (hr : r.Prime)
    (hr2 : 2 < r) (hqr : q ≠ r)
    (h1 : q ∣ n₁ + 1 ∧ r ∣ 2 * n₁ + 1) (h2 : q ∣ n₂ + 1 ∧ r ∣ 2 * n₂ + 1) :
    (n₁ : ZMod (q * r)) = (n₂ : ZMod (q * r)) := by
  have hz1 : ((n₁ : ℤ) : ZMod (q * r)) = (n₁ : ZMod (q * r)) := Int.cast_natCast n₁
  have hz2 : ((n₂ : ℤ) : ZMod (q * r)) = (n₂ : ZMod (q * r)) := Int.cast_natCast n₂
  rw [← hz1, ← hz2, ZMod.intCast_eq_intCast_iff]
  have hqZ : (q : ℤ) ∣ (n₁ : ℤ) - (n₂ : ℤ) := by
    have hq1 : (q : ℤ) ∣ (n₁ : ℤ) + 1 := by exact_mod_cast h1.1
    have hq2 : (q : ℤ) ∣ (n₂ : ℤ) + 1 := by exact_mod_cast h2.1
    have hd := dvd_sub hq1 hq2
    ring_nf at hd
    exact hd
  have hr2Z : (r : ℤ) ∣ 2 * ((n₁ : ℤ) - (n₂ : ℤ)) := by
    have hr1 : (r : ℤ) ∣ 2 * (n₁ : ℤ) + 1 := by exact_mod_cast h1.2
    have hr2' : (r : ℤ) ∣ 2 * (n₂ : ℤ) + 1 := by exact_mod_cast h2.2
    have hd := dvd_sub hr1 hr2'
    have heq : (2 * (n₁ : ℤ) + 1) - (2 * (n₂ : ℤ) + 1) = 2 * ((n₁ : ℤ) - (n₂ : ℤ)) := by ring
    exact heq ▸ hd
  have hcop2 : IsCoprime (r : ℤ) 2 := by
    rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
    exact (Nat.Prime.coprime_iff_not_dvd hr).mpr (Nat.not_dvd_of_pos_of_lt (by norm_num) hr2)
  have hrZ : (r : ℤ) ∣ (n₁ : ℤ) - (n₂ : ℤ) := hcop2.dvd_of_dvd_mul_left hr2Z
  have hcopqr : IsCoprime (q : ℤ) (r : ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast, Int.natAbs_natCast]
    exact (Nat.coprime_primes hq hr).mpr hqr
  have hqrZ : ((q * r : ℕ) : ℤ) ∣ (n₁ : ℤ) - (n₂ : ℤ) := by
    push_cast
    exact hcopqr.mul_dvd hqZ hrZ
  exact (Int.modEq_iff_dvd.mpr hqrZ).symm

lemma second_moment_density_bound (Y N_X : ℕ) (hY : 3 ≤ Y) :
    let T := (Ioc Y N_X).filter Nat.Prime
    let M := ∏ p ∈ T, p
    let R := ∏ r ∈ (Icc 3 Y).filter Nat.Prime, r
    let Q := T.filter (fun q => Nat.Coprime (q - 1) R)
    let E : ℕ → ℕ → Prop := fun q n => q ∣ n + 1 ∧ ∀ r ∈ T, r ∣ q - 1 → ¬ r ∣ 2 * n + 1
    let goodMod : ℕ → Prop := fun n => ∃ q ∈ Q, E q n
    let S₁ : ℝ := ∑ q ∈ Q, (q : ℝ)⁻¹
    let Loss : ℝ := ∑ r ∈ T, (r : ℝ)⁻¹ * ∑ q ∈ Q.filter (fun q => r ∣ q - 1), (q : ℝ)⁻¹
    0 < S₁ - Loss →
    (((Ico 0 M).filter (fun n => ¬ goodMod n)).card : ℝ) / M ≤
      (S₁ + 2 * S₁ * Loss) / (S₁ - Loss) ^ 2 := by
  dsimp only
  intro hpos
  set T := (Ioc Y N_X).filter Nat.Prime
  set M := ∏ p ∈ T, p
  set R := ∏ r ∈ (Icc 3 Y).filter Nat.Prime, r
  set Q := T.filter (fun q => Nat.Coprime (q - 1) R)
  let E : ℕ → ℕ → Prop := fun q n => q ∣ n + 1 ∧ ∀ r ∈ T, r ∣ q - 1 → ¬ r ∣ 2 * n + 1
  let goodMod : ℕ → Prop := fun n => ∃ q ∈ Q, E q n
  let S₁ : ℝ := ∑ q ∈ Q, (q : ℝ)⁻¹
  let Loss : ℝ := ∑ r ∈ T, (r : ℝ)⁻¹ * ∑ q ∈ Q.filter (fun q => r ∣ q - 1), (q : ℝ)⁻¹
  have hM_pos : 0 < M := prod_pos fun p hp => (mem_filter.mp hp).2.pos
  have hM_real : (0 : ℝ) < M := by exact_mod_cast hM_pos
  have hT_prime : ∀ p ∈ T, p.Prime ∧ 3 ≤ p := fun p hp => by
    have hmem := mem_filter.mp hp
    exact ⟨hmem.2, by have := (mem_Ioc.mp hmem.1).1; omega⟩
  have hdvd_M : ∀ p ∈ T, p ∣ M := fun p hp => dvd_prod_of_mem _ hp
  have hdvd2_M : ∀ p₁ ∈ T, ∀ p₂ ∈ T, p₁ ≠ p₂ → p₁ * p₂ ∣ M := by
    intro p₁ hp₁ p₂ hp₂ hne
    have hcop : p₁.Coprime p₂ := (Nat.coprime_primes (hT_prime p₁ hp₁).1 (hT_prime p₂ hp₂).1).mpr hne
    exact hcop.mul_dvd_of_dvd_of_dvd (hdvd_M p₁ hp₁) (hdvd_M p₂ hp₂)
  have hQ_sub_T : Q ⊆ T := filter_subset _ _
  let W : ℕ → ℝ := fun n => ∑ q ∈ Q, if E q n then (1 : ℝ) else 0
  have hE_single : ∀ q ∈ Q,
      ((Ico 0 M).filter (fun n => E q n)).card ≥
        M / q - ∑ r ∈ T.filter (fun r => r ∣ q - 1), M / (q * r) := by
    intro q hq
    have hqT := hQ_sub_T hq
    have hqP := (hT_prime q hqT).1
    have hq_div : ((Ico 0 M).filter (fun n => q ∣ n + 1)).card = M / q := by
      have heq : (Ico 0 M).filter (fun n => q ∣ n + 1) =
          (Ico 0 M).filter (fun (n : ℕ) => (n : ZMod q) = -1) := by
        ext n; simp only [mem_filter]
        refine and_congr_right fun _ => ?_
        have hcast : ((n + 1 : ℕ) : ZMod q) = (n : ZMod q) + 1 := by push_cast; ring
        rw [← ZMod.natCast_eq_zero_iff (n + 1) q, hcast, add_eq_zero_iff_eq_neg]
      rw [heq]
      exact card_Ico_zmod_eq q M hqP.pos (hdvd_M q hqT) (-1)
    have hsub : (Ico 0 M).filter (fun n => q ∣ n + 1) ⊆
        (Ico 0 M).filter (fun n => E q n) ∪
          ((T.filter (fun r => r ∣ q - 1)).biUnion
            (fun r => (Ico 0 M).filter (fun n => q ∣ n + 1 ∧ r ∣ 2 * n + 1))) := by
      intro n hn
      simp only [mem_filter] at hn
      rw [mem_union]
      by_cases hE : E q n
      · left; exact mem_filter.mpr ⟨hn.1, hE⟩
      · right
        dsimp [E] at hE
        push Not at hE
        obtain ⟨r, hrT, hrq, hrn⟩ := hE hn.2
        exact mem_biUnion.mpr ⟨r, mem_filter.mpr ⟨hrT, hrq⟩, mem_filter.mpr ⟨hn.1, hn.2, hrn⟩⟩
    have hcard_le : ((Ico 0 M).filter (fun n => q ∣ n + 1)).card ≤
        ((Ico 0 M).filter (fun n => E q n)).card +
          ∑ r ∈ T.filter (fun r => r ∣ q - 1),
            ((Ico 0 M).filter (fun n => q ∣ n + 1 ∧ r ∣ 2 * n + 1)).card :=
      (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
    have hbad_r : ∀ r ∈ T.filter (fun r => r ∣ q - 1),
        ((Ico 0 M).filter (fun n => q ∣ n + 1 ∧ r ∣ 2 * n + 1)).card ≤ M / (q * r) := by
      intro r hr
      have hr_mem := mem_filter.mp hr
      have hrT := hr_mem.1
      have hrP := (hT_prime r hrT).1
      have hr3 := (hT_prime r hrT).2
      have hqr_ne : q ≠ r := by
        intro heq; subst heq
        have h0 : 0 < q - 1 := by omega
        have := Nat.le_of_dvd h0 hr_mem.2
        omega
      refine card_Ico_sub_zmod_le (q * r) M (Nat.mul_pos hqP.pos hrP.pos)
        (hdvd2_M q hqT r hrT hqr_ne) (filter_subset _ _) fun n₁ hn₁ n₂ hn₂ => ?_
      have h1 := (mem_filter.mp hn₁).2
      have h2 := (mem_filter.mp hn₂).2
      exact zmod_eq_of_mod_add_one_and_two_mul hqP hrP (by omega) hqr_ne h1 h2
    have hsum_bad := sum_le_sum hbad_r
    rw [hq_div] at hcard_le
    exact Nat.sub_le_iff_le_add.mpr (hcard_le.trans (Nat.add_le_add_left hsum_bad _))
  have hsumW : (M : ℝ) * (S₁ - Loss) ≤ ∑ n ∈ Ico 0 M, W n := by
    have hW_swap : ∑ n ∈ Ico 0 M, W n =
        ∑ q ∈ Q, (((Ico 0 M).filter (fun n => E q n)).card : ℝ) := by
      dsimp [W]
      rw [sum_comm]
      refine sum_congr rfl fun q _ => ?_
      rw [Finset.sum_boole]
    have hE_real : ∀ q ∈ Q,
        (M : ℝ) / q - ∑ r ∈ T.filter (fun r => r ∣ q - 1), (M : ℝ) / (q * r) ≤
          (((Ico 0 M).filter (fun n => E q n)).card : ℝ) := by
      intro q hq
      have hqT := hQ_sub_T hq
      have hE_nat := hE_single q hq
      have hq_real : ((M / q : ℕ) : ℝ) = (M : ℝ) / q := by
        rw [Nat.cast_div (hdvd_M q hqT) (by exact_mod_cast (hT_prime q hqT).1.ne_zero)]
      have hr_real : ∀ r ∈ T.filter (fun r => r ∣ q - 1),
          ((M / (q * r) : ℕ) : ℝ) = (M : ℝ) / (q * r) := by
        intro r hr
        have hr_mem := mem_filter.mp hr
        have hrT := hr_mem.1
        have hqr_ne : q ≠ r := by
          have hq3 : 3 ≤ q := (hT_prime q hqT).2
          intro heq; subst heq
          have hle := Nat.le_of_dvd (by omega) hr_mem.2
          omega
        have hmul_dvd := hdvd2_M q hqT r hrT hqr_ne
        rw [Nat.cast_div hmul_dvd (by
          exact_mod_cast (Nat.mul_pos (hT_prime q hqT).1.pos (hT_prime r hrT).1.pos).ne')]
        push_cast; rfl
      have hcast := Nat.cast_le (α := ℝ).mpr hE_nat
      have hsub_cast :
          ((M / q : ℕ) : ℝ) - ∑ r ∈ T.filter (fun r => r ∣ q - 1), ((M / (q * r) : ℕ) : ℝ) ≤
            (((M / q - ∑ r ∈ T.filter (fun r => r ∣ q - 1), M / (q * r) : ℕ) : ℕ) : ℝ) := by
        rw [← Nat.cast_sum]
        by_cases hba : ∑ r ∈ T.filter (fun r => r ∣ q - 1), M / (q * r) ≤ M / q
        · rw [Nat.cast_sub hba]
        · have h0 : M / q - ∑ r ∈ T.filter (fun r => r ∣ q - 1), M / (q * r) = 0 :=
            Nat.sub_eq_zero_of_le (le_of_not_ge hba)
          rw [h0, Nat.cast_zero]
          have hle : ((M / q : ℕ) : ℝ) ≤ ((∑ r ∈ T.filter (fun r => r ∣ q - 1), M / (q * r) : ℕ) : ℝ) := by
            exact_mod_cast (le_of_not_ge hba)
          linarith
      rw [hq_real] at hsub_cast
      have hsum_eq : ∑ r ∈ T.filter (fun r => r ∣ q - 1), ((M / (q * r) : ℕ) : ℝ) =
          ∑ r ∈ T.filter (fun r => r ∣ q - 1), (M : ℝ) / (q * r) :=
        sum_congr rfl hr_real
      rw [hsum_eq] at hsub_cast
      exact hsub_cast.trans hcast
    have hsum_q := sum_le_sum hE_real
    rw [hW_swap]
    have hLoss_swap : ∑ q ∈ Q, ((M : ℝ) / q - ∑ r ∈ T.filter (fun r => r ∣ q - 1), (M : ℝ) / (q * r)) =
        (M : ℝ) * (S₁ - Loss) := by
      rw [sum_sub_distrib]
      have h1 : ∑ q ∈ Q, (M : ℝ) / q = (M : ℝ) * S₁ := by
        dsimp [S₁]; rw [mul_sum]; refine sum_congr rfl fun q _ => by ring
      have h2 : ∑ q ∈ Q, ∑ r ∈ T.filter (fun r => r ∣ q - 1), (M : ℝ) / (q * r) =
          (M : ℝ) * Loss := by
        calc ∑ q ∈ Q, ∑ r ∈ T.filter (fun r => r ∣ q - 1), (M : ℝ) / (q * r)
            = ∑ q ∈ Q, ∑ r ∈ T, if r ∣ q - 1 then (M : ℝ) / (q * r) else 0 := by
              refine sum_congr rfl fun q _ => sum_filter _ _
          _ = ∑ r ∈ T, ∑ q ∈ Q, if r ∣ q - 1 then (M : ℝ) / (q * r) else 0 := sum_comm
          _ = (M : ℝ) * Loss := by
              dsimp [Loss]
              rw [mul_sum]
              refine sum_congr rfl fun r _ => ?_
              have hq_filt : ∑ q ∈ Q.filter (fun q => r ∣ q - 1), (q : ℝ)⁻¹ =
                  ∑ q ∈ Q, if r ∣ q - 1 then (q : ℝ)⁻¹ else 0 := sum_filter _ _
              rw [hq_filt, mul_sum, mul_sum]
              refine sum_congr rfl fun q _ => ?_
              split_ifs <;> ring
      rw [h1, h2]; ring
    exact hLoss_swap ▸ hsum_q
  have hsumW2 : ∑ n ∈ Ico 0 M, W n ^ 2 ≤ (M : ℝ) * (S₁ ^ 2 + S₁) := by
    have hsq_expand : ∑ n ∈ Ico 0 M, W n ^ 2 =
        ∑ q₁ ∈ Q, ∑ q₂ ∈ Q, (((Ico 0 M).filter (fun n => E q₁ n ∧ E q₂ n)).card : ℝ) := by
      dsimp [W]
      simp_rw [sq, sum_mul, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun q₁ _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun q₂ _ => ?_
      have hite : ∀ n : ℕ, (if E q₁ n then (1 : ℝ) else 0) * (if E q₂ n then (1 : ℝ) else 0) =
          if E q₁ n ∧ E q₂ n then (1 : ℝ) else 0 := fun n => by
        by_cases h1 : E q₁ n <;> by_cases h2 : E q₂ n <;> simp [h1, h2]
      simp_rw [hite]
      rw [Finset.sum_boole]
    have hpair : ∀ q₁ ∈ Q, ∀ q₂ ∈ Q,
        (((Ico 0 M).filter (fun n => E q₁ n ∧ E q₂ n)).card : ℝ) ≤
          if q₁ = q₂ then (M : ℝ) / q₁ else (M : ℝ) / (q₁ * q₂) := by
      intro q₁ hq₁ q₂ hq₂
      have hq1T := hQ_sub_T hq₁
      have hq2T := hQ_sub_T hq₂
      have hq1P := (hT_prime q₁ hq1T).1
      have hq2P := (hT_prime q₂ hq2T).1
      by_cases heq : q₁ = q₂
      · rw [if_pos heq]
        have hsub : (Ico 0 M).filter (fun n => E q₁ n ∧ E q₂ n) ⊆
            (Ico 0 M).filter (fun n => q₁ ∣ n + 1) := by
          intro n hn; exact mem_filter.mpr ⟨(mem_filter.mp hn).1, (mem_filter.mp hn).2.1.1⟩
        have hc := card_le_card hsub
        have hq_div : ((Ico 0 M).filter (fun n => q₁ ∣ n + 1)).card = M / q₁ := by
          have heq1 : (Ico 0 M).filter (fun n => q₁ ∣ n + 1) =
              (Ico 0 M).filter (fun (n : ℕ) => (n : ZMod q₁) = -1) := by
            ext n; simp only [mem_filter]
            refine and_congr_right fun _ => ?_
            have hcast : ((n + 1 : ℕ) : ZMod q₁) = (n : ZMod q₁) + 1 := by push_cast; ring
            rw [← ZMod.natCast_eq_zero_iff (n + 1) q₁, hcast, add_eq_zero_iff_eq_neg]
          rw [heq1]
          exact card_Ico_zmod_eq q₁ M hq1P.pos (hdvd_M q₁ hq1T) (-1)
        rw [hq_div] at hc
        have hc' : (((Ico 0 M).filter (fun n => E q₁ n ∧ E q₂ n)).card : ℝ) ≤ ((M / q₁ : ℕ) : ℝ) :=
          by exact_mod_cast hc
        rw [Nat.cast_div (hdvd_M q₁ hq1T) (by exact_mod_cast hq1P.ne_zero)] at hc'
        exact hc'
      · rw [if_neg heq]
        have hcop : q₁.Coprime q₂ := (Nat.coprime_primes hq1P hq2P).mpr heq
        have hc : ((Ico 0 M).filter (fun n => E q₁ n ∧ E q₂ n)).card ≤ M / (q₁ * q₂) := by
          refine card_Ico_sub_zmod_le (q₁ * q₂) M (Nat.mul_pos hq1P.pos hq2P.pos)
            (hdvd2_M q₁ hq1T q₂ hq2T heq) (filter_subset _ _) fun n₁ hn₁ n₂ hn₂ => ?_
          have h1 := (mem_filter.mp hn₁).2
          have h2 := (mem_filter.mp hn₂).2
          have hd1 : q₁ * q₂ ∣ n₁ + 1 := hcop.mul_dvd_of_dvd_of_dvd h1.1.1 h1.2.1
          have hd2 : q₁ * q₂ ∣ n₂ + 1 := hcop.mul_dvd_of_dvd_of_dvd h2.1.1 h2.2.1
          have hz1 : ((n₁ + 1 : ℕ) : ZMod (q₁ * q₂)) = 0 :=
            (ZMod.natCast_eq_zero_iff _ _).mpr hd1
          have hz2 : ((n₂ + 1 : ℕ) : ZMod (q₁ * q₂)) = 0 :=
            (ZMod.natCast_eq_zero_iff _ _).mpr hd2
          have hc1 : (n₁ : ZMod (q₁ * q₂)) + 1 = 0 := by simpa using hz1
          have hc2 : (n₂ : ZMod (q₁ * q₂)) + 1 = 0 := by simpa using hz2
          rw [add_eq_zero_iff_eq_neg.mp hc1, add_eq_zero_iff_eq_neg.mp hc2]
        have hc' : (((Ico 0 M).filter (fun n => E q₁ n ∧ E q₂ n)).card : ℝ) ≤
            ((M / (q₁ * q₂) : ℕ) : ℝ) := by exact_mod_cast hc
        rw [Nat.cast_div (hdvd2_M q₁ hq1T q₂ hq2T heq)
          (by exact_mod_cast (Nat.mul_pos hq1P.pos hq2P.pos).ne')] at hc'
        push_cast at hc'
        exact hc'
    rw [hsq_expand]
    calc ∑ q₁ ∈ Q, ∑ q₂ ∈ Q, (((Ico 0 M).filter (fun n => E q₁ n ∧ E q₂ n)).card : ℝ)
        ≤ ∑ q₁ ∈ Q, ∑ q₂ ∈ Q, (if q₁ = q₂ then (M : ℝ) / q₁ else (M : ℝ) / (q₁ * q₂)) :=
          sum_le_sum fun q₁ hq₁ => sum_le_sum fun q₂ hq₂ => hpair q₁ hq₁ q₂ hq₂
      _ ≤ ∑ q₁ ∈ Q, ∑ q₂ ∈ Q, ((if q₁ = q₂ then (M : ℝ) / q₁ else 0) + (M : ℝ) / (q₁ * q₂)) := by
          refine sum_le_sum fun q₁ _ => sum_le_sum fun q₂ _ => ?_
          by_cases heq : q₁ = q₂
          · simp [heq]; positivity
          · simp [heq]
      _ = (M : ℝ) * S₁ + (M : ℝ) * S₁ ^ 2 := by
          simp_rw [sum_add_distrib]
          congr 1
          · rw [sum_comm]
            have hdiag : ∀ q₁ ∈ Q, ∑ q₂ ∈ Q, (if q₁ = q₂ then (M : ℝ) / q₁ else 0) = (M : ℝ) / q₁ := by
              intro q₁ hq₁
              rw [sum_eq_single q₁]
              · simp
              · intro q₂ _ hne; simp [hne.symm]
              · intro h; exact False.elim (h hq₁)
            calc ∑ q₂ ∈ Q, ∑ q₁ ∈ Q, (if q₁ = q₂ then (M : ℝ) / q₁ else 0)
                = ∑ q₁ ∈ Q, ∑ q₂ ∈ Q, (if q₁ = q₂ then (M : ℝ) / q₁ else 0) := sum_comm
              _ = ∑ q₁ ∈ Q, (M : ℝ) / q₁ := sum_congr rfl hdiag
              _ = (M : ℝ) * S₁ := by dsimp [S₁]; rw [mul_sum]; refine sum_congr rfl fun q _ => by ring
          · dsimp [S₁]
            rw [sq, sum_mul, mul_sum]
            simp_rw [mul_sum]
            refine sum_congr rfl fun q₁ _ => sum_congr rfl fun q₂ _ => ?_
            rw [div_eq_mul_inv, mul_inv]
      _ = (M : ℝ) * (S₁ ^ 2 + S₁) := by ring
  let EW : ℝ := (∑ n ∈ Ico 0 M, W n) / M
  have hEW : S₁ - Loss ≤ EW := by
    dsimp [EW]
    rw [le_div_iff₀ hM_real, mul_comm]
    exact hsumW
  have hEW_pos : 0 < EW := lt_of_lt_of_le hpos hEW
  have hvar :
      (((Ico 0 M).filter (fun n => ¬ goodMod n)).card : ℝ) * (S₁ - Loss) ^ 2 ≤
        (M : ℝ) * (S₁ + 2 * S₁ * Loss) := by
    have hW0 : ∀ n ∈ (Ico 0 M).filter (fun n => ¬ goodMod n), W n = 0 := by
      intro n hn
      have hnot : ¬ goodMod n := (mem_filter.mp hn).2
      dsimp [goodMod] at hnot
      push Not at hnot
      dsimp [W]
      exact sum_eq_zero fun q hq => by simp [hnot q hq]
    have hbad_le : (((Ico 0 M).filter (fun n => ¬ goodMod n)).card : ℝ) * EW ^ 2 ≤
        ∑ n ∈ Ico 0 M, (W n - EW) ^ 2 := by
      calc (((Ico 0 M).filter (fun n => ¬ goodMod n)).card : ℝ) * EW ^ 2
          = ∑ n ∈ (Ico 0 M).filter (fun n => ¬ goodMod n), (W n - EW) ^ 2 := by
            rw [← nsmul_eq_mul, ← sum_const]
            refine sum_congr rfl fun n hn => ?_
            rw [hW0 n hn, zero_sub, neg_sq]
        _ ≤ ∑ n ∈ Ico 0 M, (W n - EW) ^ 2 :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _
    have hexpand : ∑ n ∈ Ico 0 M, (W n - EW) ^ 2 =
        (∑ n ∈ Ico 0 M, W n ^ 2) - (M : ℝ) * EW ^ 2 := by
      simp_rw [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, Nat.card_Ico,
        Nat.sub_zero, nsmul_eq_mul]
      have hEW_mul : ∑ n ∈ Ico 0 M, 2 * W n * EW = 2 * (M : ℝ) * EW ^ 2 := by
        have hsum_eq : ∑ n ∈ Ico 0 M, W n = (M : ℝ) * EW := by
          dsimp [EW]; field_simp
        calc ∑ n ∈ Ico 0 M, 2 * W n * EW
            = 2 * EW * ∑ n ∈ Ico 0 M, W n := by rw [mul_sum]; refine sum_congr rfl fun _ _ => by ring
          _ = 2 * (M : ℝ) * EW ^ 2 := by rw [hsum_eq]; ring
      linarith
    have hS_sq : (S₁ - Loss) ^ 2 ≤ EW ^ 2 := by
      nlinarith [hpos, hEW]
    have h1 : (((Ico 0 M).filter (fun n => ¬ goodMod n)).card : ℝ) * (S₁ - Loss) ^ 2 ≤
        (((Ico 0 M).filter (fun n => ¬ goodMod n)).card : ℝ) * EW ^ 2 := by
      gcongr
    have h2 : (∑ n ∈ Ico 0 M, W n ^ 2) - (M : ℝ) * EW ^ 2 ≤
        (M : ℝ) * (S₁ ^ 2 + S₁) - (M : ℝ) * (S₁ - Loss) ^ 2 := by
      nlinarith [hsumW2, hS_sq]
    have h3 : (M : ℝ) * (S₁ ^ 2 + S₁) - (M : ℝ) * (S₁ - Loss) ^ 2 =
        (M : ℝ) * (S₁ + 2 * S₁ * Loss - Loss ^ 2) := by ring
    have h4 : (M : ℝ) * (S₁ + 2 * S₁ * Loss - Loss ^ 2) ≤ (M : ℝ) * (S₁ + 2 * S₁ * Loss) := by
      nlinarith [sq_nonneg Loss]
    exact h1.trans ((hbad_le.trans hexpand.le).trans (h2.trans (h3 ▸ h4)))
  rw [div_le_div_iff₀ hM_real (sq_pos_of_pos hpos)]
  linarith

lemma Q_eq_goodRes (K0 N_X : ℕ) :
    ((Ioc K0 N_X).filter Nat.Prime).filter
        (fun q => Nat.Coprime (q - 1) (∏ r ∈ (Icc 3 K0).filter Nat.Prime, r)) =
      (Ioc K0 N_X).filter
        (fun (q : ℕ) => q.Prime ∧
          (q : ZMod (∏ r ∈ (Icc 3 K0).filter Nat.Prime, r)) ∈
            goodRes (∏ r ∈ (Icc 3 K0).filter Nat.Prime, r)) := by
  set R := ∏ r ∈ (Icc 3 K0).filter Nat.Prime, r
  have hR_pos : 0 < R := prod_pos fun r hr => (mem_filter.mp hr).2.pos
  let : NeZero R := ⟨hR_pos.ne'⟩
  ext q
  simp only [mem_filter, mem_Ioc, mem_goodRes_iff]
  constructor
  · rintro ⟨⟨⟨hqK, hqN⟩, hqP⟩, hcop⟩
    have hqR : Nat.Coprime q R := by
      refine Nat.Coprime.prod_right fun r hr => ?_
      have hrm := mem_filter.mp hr
      have hrle : r ≤ K0 := (mem_Icc.mp hrm.1).2
      exact (Nat.coprime_primes hqP hrm.2).mpr (by omega)
    have hq1 : 1 ≤ q := hqP.one_lt.le
    have hsub : (q : ZMod R) - 1 = ((q - 1 : ℕ) : ZMod R) := by
      rw [Nat.cast_sub hq1, Nat.cast_one]
    refine ⟨⟨hqK, hqN⟩, hqP, (ZMod.isUnit_iff_coprime q R).mpr hqR, ?_⟩
    rw [hsub]
    exact (ZMod.isUnit_iff_coprime (q - 1) R).mpr hcop
  · rintro ⟨⟨hqK, hqN⟩, hqP, _, hunit⟩
    have hq1 : 1 ≤ q := hqP.one_lt.le
    have hsub : (q : ZMod R) - 1 = ((q - 1 : ℕ) : ZMod R) := by
      rw [Nat.cast_sub hq1, Nat.cast_one]
    rw [hsub, ZMod.isUnit_iff_coprime] at hunit
    exact ⟨⟨⟨hqK, hqN⟩, hqP⟩, hunit⟩

lemma sqrt_four_mul_lt (Y : ℕ) (hY : 1 ≤ Y) : 0 < Real.sqrt (4 * Y) :=
  Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < 4 * Y))

lemma bad_density_le_quarter_eps (ε' : ℝ) (hε' : 0 < ε') (hε'1 : ε' ≤ 1)
    (K0 N_X : ℕ) (hK0 : 3 ≤ K0) :
    let T := (Ioc K0 N_X).filter Nat.Prime
    let M := ∏ p ∈ T, p
    let R := ∏ r ∈ (Icc 3 K0).filter Nat.Prime, r
    let Q := T.filter (fun q => Nat.Coprime (q - 1) R)
    let E : ℕ → ℕ → Prop := fun q n => q ∣ n + 1 ∧ ∀ r ∈ T, r ∣ q - 1 → ¬ r ∣ 2 * n + 1
    let goodMod : ℕ → Prop := fun n => ∃ q ∈ Q, E q n
    let S₁ : ℝ := ∑ q ∈ Q, (q : ℝ)⁻¹
    let Loss : ℝ := ∑ r ∈ T, (r : ℝ)⁻¹ * ∑ q ∈ Q.filter (fun q => r ∣ q - 1), (q : ℝ)⁻¹
    16 / ε' ≤ S₁ →
    Loss ≤ (ε' / 32) * S₁ →
    (((Ico 0 M).filter (fun n => ¬ goodMod n)).card : ℝ) / M ≤ ε' / 4 := by
  dsimp only
  intro hS1_16 hLoss_ratio
  set T := (Ioc K0 N_X).filter Nat.Prime
  set M := ∏ p ∈ T, p
  set R := ∏ r ∈ (Icc 3 K0).filter Nat.Prime, r
  set Q := T.filter (fun q => Nat.Coprime (q - 1) R)
  let E : ℕ → ℕ → Prop := fun q n => q ∣ n + 1 ∧ ∀ r ∈ T, r ∣ q - 1 → ¬ r ∣ 2 * n + 1
  let goodMod : ℕ → Prop := fun n => ∃ q ∈ Q, E q n
  let S₁ : ℝ := ∑ q ∈ Q, (q : ℝ)⁻¹
  let Loss : ℝ := ∑ r ∈ T, (r : ℝ)⁻¹ * ∑ q ∈ Q.filter (fun q => r ∣ q - 1), (q : ℝ)⁻¹
  have hS_pos : 0 < S₁ := lt_of_lt_of_le (by positivity) hS1_16
  have hLoss_quarter : Loss ≤ (1 / 4) * S₁ := by
    have : ε' / 32 ≤ 1 / 4 := by linarith
    calc Loss ≤ (ε' / 32) * S₁ := hLoss_ratio
      _ ≤ (1 / 4) * S₁ := by gcongr
  have hS1_sub_pos : 0 < S₁ - Loss := by linarith
  have hcheb := second_moment_density_bound K0 N_X hK0 hS1_sub_pos
  have hnum : S₁ + 2 * S₁ * Loss ≤ S₁ + (ε' / 16) * S₁ ^ 2 := by
    calc S₁ + 2 * S₁ * Loss
        ≤ S₁ + 2 * S₁ * ((ε' / 32) * S₁) := by gcongr
      _ = S₁ + (ε' / 16) * S₁ ^ 2 := by ring
  have hden : (1 / 2) * S₁ ^ 2 ≤ (S₁ - Loss) ^ 2 := by
    have h34 : (3 / 4) * S₁ ≤ S₁ - Loss := by linarith
    have : ((3 / 4 : ℝ) * S₁) ^ 2 ≤ (S₁ - Loss) ^ 2 := by nlinarith
    nlinarith [sq_nonneg S₁]
  have hbound : (S₁ + (ε' / 16) * S₁ ^ 2) / ((1 / 2) * S₁ ^ 2) ≤ ε' / 4 := by
    have hS0 : S₁ ≠ 0 := hS_pos.ne'
    have heq : (S₁ + (ε' / 16) * S₁ ^ 2) / ((1 / 2) * S₁ ^ 2) = 2 / S₁ + ε' / 8 := by
      field_simp; ring
    rw [heq]
    have h2S : 2 / S₁ ≤ ε' / 8 := by
      rw [div_le_iff₀ hS_pos]
      calc 2 = (ε' / 8) * (16 / ε') := by field_simp; norm_num
        _ ≤ (ε' / 8) * S₁ := by gcongr
    linarith
  have hcomb : (S₁ + 2 * S₁ * Loss) / (S₁ - Loss) ^ 2 ≤
      (S₁ + (ε' / 16) * S₁ ^ 2) / ((1 / 2) * S₁ ^ 2) :=
    div_le_div₀ (by positivity) hnum (by positivity) hden
  exact hcheb.trans (hcomb.trans hbound)

lemma miss_eventually_lt_of_bad_density (ε' : ℝ) (hε' : 0 < ε') (K0 N_X : ℕ) (hK0 : 3 ≤ K0) :
    let T := (Ioc K0 N_X).filter Nat.Prime
    let M := ∏ p ∈ T, p
    let R := ∏ r ∈ (Icc 3 K0).filter Nat.Prime, r
    let Q := T.filter (fun q => Nat.Coprime (q - 1) R)
    let E : ℕ → ℕ → Prop := fun q n => q ∣ n + 1 ∧ ∀ r ∈ T, r ∣ q - 1 → ¬ r ∣ 2 * n + 1
    let goodMod : ℕ → Prop := fun n => ∃ q ∈ Q, E q n
    (((Ico 0 M).filter (fun n => ¬ goodMod n)).card : ℝ) / M ≤ ε' / 4 →
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      (((Icc 1 N).filter fun n =>
        ((Finset.range (n + 1)).filter fun q =>
          q.Prime ∧ 2 < q ∧ q ∣ n + 1 ∧ Nat.Coprime (q - 1) (2 * n + 1)) = ∅).card : ℝ) / N < ε' := by
  dsimp only
  intro hbad_div
  set S_Y := (Icc 3 K0).filter Nat.Prime
  set R := ∏ r ∈ S_Y, r
  set T := (Ioc K0 N_X).filter Nat.Prime
  set M := ∏ p ∈ T, p
  set Q := T.filter (fun q => Nat.Coprime (q - 1) R)
  let E : ℕ → ℕ → Prop := fun q n => q ∣ n + 1 ∧ ∀ r ∈ T, r ∣ q - 1 → ¬ r ∣ 2 * n + 1
  let goodMod : ℕ → Prop := fun n => ∃ q ∈ Q, E q n
  let badSet := (Ico 0 M).filter (fun n => ¬ goodMod n)
  let badCount : ℕ := badSet.card
  have hM_pos : 0 < M := by dsimp only [M]; exact prod_pos fun p hp => (mem_filter.mp hp).2.pos
  have hM_real : (0 : ℝ) < M := by exact_mod_cast hM_pos
  have hgood_periodic : ∀ n m : ℕ, n % M = m % M → (goodMod n ↔ goodMod m) := by
    have hmod_iff : ∀ d ∈ T, ∀ n m : ℕ, n % M = m % M →
        ((d ∣ n + 1 ↔ d ∣ m + 1) ∧ (d ∣ 2 * n + 1 ↔ d ∣ 2 * m + 1)) := by
      intro d hdT n m hnm
      have hdM : d ∣ M := dvd_prod_of_mem _ hdT
      have hmodM : n ≡ m [MOD M] := hnm
      have hmodd : n ≡ m [MOD d] := hmodM.of_dvd hdM
      constructor
      · have h1 : n + 1 ≡ m + 1 [MOD d] := hmodd.add_right 1
        rw [← Nat.modEq_zero_iff_dvd, ← Nat.modEq_zero_iff_dvd]
        exact ⟨fun hn => h1.symm.trans hn, fun hm => h1.trans hm⟩
      · have h2 : 2 * n + 1 ≡ 2 * m + 1 [MOD d] := (hmodd.mul_left 2).add_right 1
        rw [← Nat.modEq_zero_iff_dvd, ← Nat.modEq_zero_iff_dvd]
        exact ⟨fun hn => h2.symm.trans hn, fun hm => h2.trans hm⟩
    intro n m hnm
    refine exists_congr fun q => and_congr_right fun hqQ => ?_
    have hqT : q ∈ T := (mem_filter.mp hqQ).1
    constructor
    · rintro ⟨hq1, hq2⟩
      refine ⟨(hmod_iff q hqT n m hnm).1.mp hq1, fun r hrT hrq hr2 => ?_⟩
      exact hq2 r hrT hrq ((hmod_iff r hrT n m hnm).2.mpr hr2)
    · rintro ⟨hq1, hq2⟩
      refine ⟨(hmod_iff q hqT n m hnm).1.mpr hq1, fun r hrT hrq hr2 => ?_⟩
      exact hq2 r hrT hrq ((hmod_iff r hrT n m hnm).2.mp hr2)
  have hgood_witness : ∀ n : ℕ, N_X < n → goodMod n →
      ((Finset.range (n + 1)).filter fun q =>
        q.Prime ∧ 2 < q ∧ q ∣ n + 1 ∧ Nat.Coprime (q - 1) (2 * n + 1)) ≠ ∅ := by
    intro n hn ⟨q, hqQ, hqdvd, hqcop⟩
    have hqT := (mem_filter.mp hqQ).1
    have hqR := (mem_filter.mp hqQ).2
    have hqIoc := (mem_filter.mp hqT).1
    have hqP := (mem_filter.mp hqT).2
    have hqK := (mem_Ioc.mp hqIoc).1
    have hqN := (mem_Ioc.mp hqIoc).2
    refine Finset.Nonempty.ne_empty ⟨q, mem_filter.mpr ?_⟩
    refine ⟨mem_range.mpr (by omega), hqP, by omega, hqdvd, ?_⟩
    by_contra hnotcop
    let g := Nat.gcd (q - 1) (2 * n + 1)
    have hg1 : g ≠ 1 := hnotcop
    let r := Nat.minFac g
    have hrP : r.Prime := Nat.minFac_prime hg1
    have hrg : r ∣ g := Nat.minFac_dvd g
    have hrq : r ∣ q - 1 := hrg.trans (Nat.gcd_dvd_left _ _)
    have hrn : r ∣ 2 * n + 1 := hrg.trans (Nat.gcd_dvd_right _ _)
    have hr2 : r ≠ 2 := by
      intro hr2
      rw [hr2] at hrn
      omega
    have hr3 : 3 ≤ r := by
      rcases hrP.eq_two_or_odd with h | _
      · exact False.elim (hr2 h)
      · have := hrP.two_le; omega
    have hrK : K0 < r := by
      by_contra hrle
      push Not at hrle
      have hrS : r ∈ S_Y := mem_filter.mpr ⟨mem_Icc.mpr ⟨hr3, hrle⟩, hrP⟩
      have hrR : r ∣ R := dvd_prod_of_mem _ hrS
      have h1 : r ∣ Nat.gcd (q - 1) R := Nat.dvd_gcd hrq hrR
      rw [hqR] at h1
      exact hrP.not_dvd_one h1
    have hrN : r ≤ N_X := by
      have hqsub : 0 < q - 1 := by omega
      have := Nat.le_of_dvd hqsub hrq
      omega
    have hrT : r ∈ T := mem_filter.mpr ⟨mem_Ioc.mpr ⟨hrK, hrN⟩, hrP⟩
    exact hqcop r hrT hrq hrn
  let N0 : ℕ := max 1 ⌈4 * (N_X + badCount : ℝ) / ε'⌉₊
  refine ⟨N0, fun N hN => ?_⟩
  have hN_pos : 0 < N := lt_of_lt_of_le (le_max_left 1 _) hN
  have hN_real : (0 : ℝ) < N := by exact_mod_cast hN_pos
  let missN := ((Icc 1 N).filter fun n =>
    ((Finset.range (n + 1)).filter fun q =>
      q.Prime ∧ 2 < q ∧ q ∣ n + 1 ∧ Nat.Coprime (q - 1) (2 * n + 1)) = ∅).card
  have hmiss_le : missN ≤ N_X + (N / M + 1) * badCount := by
    have hsplit : (Icc 1 N).filter (fun n =>
        ((Finset.range (n + 1)).filter fun q =>
          q.Prime ∧ 2 < q ∧ q ∣ n + 1 ∧ Nat.Coprime (q - 1) (2 * n + 1)) = ∅) ⊆
        Icc 1 N_X ∪
          (Icc 1 N).filter (fun n => N_X < n ∧ ¬ goodMod n) := by
      intro n hn
      rw [mem_filter] at hn
      rw [mem_union]
      by_cases hnX : n ≤ N_X
      · left; exact mem_Icc.mpr ⟨(mem_Icc.mp hn.1).1, hnX⟩
      · right
        have hnX' : N_X < n := Nat.lt_of_not_le hnX
        refine mem_filter.mpr ⟨hn.1, hnX', ?_⟩
        intro hgood
        exact hgood_witness n hnX' hgood hn.2
    have hc1 := card_le_card hsplit
    have hc2 := card_union_le (Icc 1 N_X)
      ((Icc 1 N).filter (fun n => N_X < n ∧ ¬ goodMod n))
    have hc_small : (Icc 1 N_X).card = N_X := by simp
    have hc_large : ((Icc 1 N).filter (fun n => N_X < n ∧ ¬ goodMod n)).card ≤
        (N / M + 1) * badCount := by
      have hcard_prod : (range (N / M + 1) ×ˢ badSet).card = (N / M + 1) * badCount := by
        rw [card_product, card_range]
      rw [← hcard_prod]
      refine card_le_card_of_injOn (fun n => (n / M, n % M)) ?_ ?_
      · intro n hn
        simp only [coe_filter, Set.mem_ofPred_eq, mem_Icc, coe_product,
          Set.mem_prod, mem_coe, mem_range, badSet, mem_Ico] at hn ⊢
        refine ⟨Nat.lt_succ_of_le (Nat.div_le_div_right hn.1.2),
          ⟨⟨Nat.zero_le _, Nat.mod_lt n hM_pos⟩, ?_⟩⟩
        rw [← hgood_periodic n (n % M) (Nat.mod_mod n M).symm]
        exact hn.2.2
      · intro n₁ _ n₂ _ heq
        have h1 : n₁ / M = n₂ / M := congrArg Prod.fst heq
        have h2 : n₁ % M = n₂ % M := congrArg Prod.snd heq
        calc n₁ = M * (n₁ / M) + n₁ % M := (Nat.div_add_mod n₁ M).symm
          _ = M * (n₂ / M) + n₂ % M := by rw [h1, h2]
          _ = n₂ := Nat.div_add_mod n₂ M
    change missN ≤ _
    omega
  have hceil : 4 * (N_X + badCount : ℝ) / ε' ≤ N := by
    have : (⌈4 * (N_X + badCount : ℝ) / ε'⌉₊ : ℝ) ≤ N := by
      exact_mod_cast le_trans (le_max_right 1 _) hN
    exact (Nat.le_ceil _).trans this
  have hdiv1 : (N_X + badCount : ℝ) / N ≤ ε' / 4 := by
    rw [div_le_iff₀ hN_real]
    have hmul := mul_le_mul_of_nonneg_right hceil hε'.le
    rw [div_mul_cancel₀ _ hε'.ne'] at hmul
    linarith
  have hdiv2 : ((N / M : ℕ) : ℝ) * badCount / N ≤ badCount / M := by
    have hNM : ((N / M : ℕ) : ℝ) ≤ (N : ℝ) / M := by
      rw [le_div_iff₀ hM_real]
      exact_mod_cast Nat.div_mul_le_self N M
    calc ((N / M : ℕ) : ℝ) * badCount / N
        ≤ ((N : ℝ) / M) * badCount / N := by gcongr
      _ = (badCount : ℝ) / M := by field_simp
  have hmiss_cast : (missN : ℝ) ≤ (N_X + badCount : ℝ) + ((N / M : ℕ) : ℝ) * badCount := by
    have h1 : (missN : ℝ) ≤ (N_X + (N / M + 1) * badCount : ℕ) := by exact_mod_cast hmiss_le
    push_cast at h1
    linarith
  change (missN : ℝ) / N < ε'
  calc (missN : ℝ) / N
      ≤ ((N_X + badCount : ℝ) + ((N / M : ℕ) : ℝ) * badCount) / N := by gcongr
    _ = (N_X + badCount : ℝ) / N + ((N / M : ℕ) : ℝ) * badCount / N := by ring
    _ ≤ ε' / 4 + badCount / M := add_le_add hdiv1 hdiv2
    _ ≤ ε' / 4 + ε' / 4 := by gcongr
    _ < ε' := by linarith

end OMA.A400795.H4
end

theorem OMA.solution : OMA.R_oeis_a400795_R1.H4 := by
  classical
  dsimp only [OMA.R_oeis_a400795_R1.H4]
  rw [Metric.tendsto_atTop]
  intro ε hε
  let ε' : ℝ := min ε 1
  have hε'_pos : 0 < ε' := lt_min hε zero_lt_one
  have hε'_le1 : ε' ≤ 1 := min_le_right ε 1
  have hε'_le : ε' ≤ ε := min_le_left ε 1
  let K0 : ℕ := ⌈(10 ^ 8 / ε') ^ 2⌉₊ + 3
  have hK0 : 3 ≤ K0 := by omega
  have hsqrtK0 : 10 ^ 8 / ε' < Real.sqrt (K0 : ℝ) := by
    have h1 : (10 ^ 8 / ε') ^ 2 ≤ (⌈(10 ^ 8 / ε') ^ 2⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈(10 ^ 8 / ε') ^ 2⌉₊ : ℝ) < K0 := by
      exact_mod_cast (by omega : ⌈(10 ^ 8 / ε') ^ 2⌉₊ < K0)
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 10 ^ 8 / ε')]
    exact Real.sqrt_lt_sqrt (by positivity) (h1.trans_lt h2)
  let R : ℕ := ∏ r ∈ (Finset.Icc 3 K0).filter Nat.Prime, r
  have hR_pos : 0 < R := by dsimp only [R]; exact Finset.prod_pos fun r hr => (Finset.mem_filter.mp hr).2.pos
  let : NeZero R := ⟨hR_pos.ne'⟩
  have hratio : (1 : ℝ) / Real.sqrt (4 * K0) ≤
      ((OMA.A400795.H4.goodRes R).card : ℝ) / R.totient := by
    dsimp only [R]
    rw [OMA.A400795.H4.ratio_goodRes_prodPrimes ((Finset.Icc 3 K0).filter Nat.Prime) (fun p hp => by
      have hm := Finset.mem_filter.mp hp
      exact ⟨hm.2, (Finset.mem_Icc.mp hm.1).1⟩)]
    exact OMA.A400795.H4.prod_odd_primes_ratio_ge K0 hK0
  obtain ⟨C_R, hCR0, hCR⟩ := OMA.A400795.H4.sum_inv_primes_goodRes_ge K0 hK0
  have hsqrt4K_pos : 0 < Real.sqrt (4 * K0) := OMA.A400795.H4.sqrt_four_mul_lt K0 (by omega)
  let L0 : ℝ := max (Real.log (K0 : ℝ) + 4)
      (max (4 * Real.sqrt (4 * K0) * (C_R + 16 / ε' + 1000)) 10)
  let Δ : ℝ := Real.exp (-L0)
  have hL0_10 : 10 ≤ L0 := le_trans (le_max_right _ _) (le_max_right _ _)
  have hΔ_pos : 0 < Δ := Real.exp_pos (-L0)
  have hΔ_inv : 1 / Δ = Real.exp L0 := by simp [Δ, Real.exp_neg]
  have hlog_inv_Δ : Real.log (1 / Δ) = L0 := by rw [hΔ_inv, Real.log_exp]
  have hΔ_le : Δ ≤ 1 / 4 := by
    dsimp [Δ]
    have h4exp : 4 ≤ Real.exp L0 := by
      have h2exp : Real.exp 1 > 2 :=
        lt_of_lt_of_le (by norm_num) (Real.exp_one_gt_d9.le)
      have h4e2 : 4 ≤ Real.exp 2 := by
        have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith
      exact h4e2.trans (Real.exp_le_exp.mpr (by linarith))
    rw [Real.exp_neg]
    exact (inv_anti₀ (by norm_num) h4exp).trans_eq (by norm_num)
  let X : ℝ := Real.exp ((2 / Δ) * Real.log (1 / Δ))
  have hKX : (K0 : ℝ) ≤ X := by
    have h2 : (K0 : ℝ) ≤ Real.exp (Real.log (K0 : ℝ) + 4) := by
      have hKpos : (0 : ℝ) < K0 := by positivity
      calc (K0 : ℝ) = Real.exp (Real.log (K0 : ℝ)) := (Real.exp_log hKpos).symm
        _ ≤ Real.exp (Real.log (K0 : ℝ) + 4) := Real.exp_le_exp.mpr (by linarith)
    have h3 : Real.log (K0 : ℝ) + 4 ≤ L0 := le_max_left _ _
    have h4 : L0 ≤ (2 / Δ) * Real.log (1 / Δ) := by
      rw [hlog_inv_Δ]
      have h2Δ : 1 ≤ 2 / Δ := by rw [le_div_iff₀ hΔ_pos]; linarith
      nlinarith
    exact h2.trans (Real.exp_le_exp.mpr (h3.trans h4))
  let N_X : ℕ := ⌊X⌋₊
  have hK_NX : K0 ≤ N_X := Nat.le_floor hKX
  have hX_pos : 0 < X := Real.exp_pos _
  let T := (Finset.Ioc K0 N_X).filter Nat.Prime
  let Q := T.filter (fun q => Nat.Coprime (q - 1) R)
  have hQ_eq : Q = (Finset.Ioc K0 N_X).filter
      (fun (q : ℕ) => q.Prime ∧ (q : ZMod R) ∈ OMA.A400795.H4.goodRes R) :=
    OMA.A400795.H4.Q_eq_goodRes K0 N_X
  let S₁ : ℝ := ∑ q ∈ Q, (q : ℝ)⁻¹
  let Loss : ℝ := ∑ r ∈ T, (r : ℝ)⁻¹ * ∑ q ∈ Q.filter (fun q => r ∣ q - 1), (q : ℝ)⁻¹
  have hL_ge : 4 * Real.sqrt (4 * K0) * (C_R + 16 / ε' + 1000) ≤ L0 :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hS1_ge : L0 / (2 * Real.sqrt (4 * K0)) ≤ S₁ := by
    have hraw := hCR Δ hΔ_pos hΔ_le hKX
    dsimp only at hraw
    change _ ≤ ∑ q ∈ (Finset.Ioc K0 N_X).filter
      (fun (q : ℕ) => q.Prime ∧ (q : ZMod R) ∈ OMA.A400795.H4.goodRes R), (q : ℝ)⁻¹ at hraw
    rw [← hQ_eq] at hraw
    change _ ≤ S₁ at hraw
    have hraw' : (1 / Real.sqrt (4 * K0)) * L0 - C_R ≤ S₁ := by
      have h1 : (1 / Real.sqrt (4 * K0)) * L0 ≤
          ((OMA.A400795.H4.goodRes R).card : ℝ) / R.totient * Real.log (1 / Δ) := by
        rw [hlog_inv_Δ]
        exact mul_le_mul_of_nonneg_right hratio (by linarith)
      linarith
    have hC_half : C_R ≤ L0 / (2 * Real.sqrt (4 * K0)) := by
      rw [le_div_iff₀ (by positivity)]
      have h2C : C_R * (2 * Real.sqrt (4 * K0)) ≤ 4 * Real.sqrt (4 * K0) * (C_R + 16 / ε' + 1000) := by
        nlinarith [hCR0, hsqrt4K_pos, show (0 : ℝ) < 16 / ε' by positivity]
      exact h2C.trans hL_ge
    have hsplit_L : L0 / (2 * Real.sqrt (4 * K0)) =
        (1 / Real.sqrt (4 * K0)) * L0 - L0 / (2 * Real.sqrt (4 * K0)) := by ring
    linarith
  have hS1_16 : 16 / ε' ≤ S₁ := by
    have h1 : 16 / ε' ≤ L0 / (2 * Real.sqrt (4 * K0)) := by
      rw [le_div_iff₀ (by positivity)]
      have h2E : (16 / ε') * (2 * Real.sqrt (4 * K0)) ≤
          4 * Real.sqrt (4 * K0) * (C_R + 16 / ε' + 1000) := by
        nlinarith [hCR0, hsqrt4K_pos, show (0 : ℝ) < 16 / ε' by positivity]
      exact h2E.trans hL_ge
    exact h1.trans hS1_ge
  have hLoss_le : Loss ≤ 6 / Real.sqrt K0 + (80000 / K0) * (1 + 3 * L0) := by
    have hQ_sub : ∀ q ∈ Q, q.Prime ∧ K0 < q ∧ q ≤ N_X := by
      intro q hq
      have hq' := Finset.mem_filter.mp hq
      have hq'' := Finset.mem_filter.mp hq'.1
      have hq''' := Finset.mem_Ioc.mp hq''.1
      exact ⟨hq''.2, hq'''.1, hq'''.2⟩
    have hl := OMA.A400795.H4.loss_sum_le K0 N_X hK0 hK_NX Q hQ_sub
    have hlogNX : Real.log (Real.log N_X) ≤ 3 * L0 := by
      have hNX_le_X : (N_X : ℝ) ≤ X := Nat.floor_le hX_pos.le
      have hNX_pos : (0 : ℝ) < N_X := by
        have : 3 ≤ N_X := le_trans hK0 hK_NX
        exact_mod_cast (by omega : 0 < N_X)
      have hlogNX_le : Real.log N_X ≤ (2 / Δ) * L0 := by
        calc Real.log N_X ≤ Real.log X := Real.log_le_log hNX_pos hNX_le_X
          _ = (2 / Δ) * L0 := by dsimp [X]; rw [Real.log_exp, hlog_inv_Δ]
      have hlog_inv_le : L0 ≤ 1 / Δ := by
        rw [← hlog_inv_Δ]
        exact (Real.log_le_sub_one_of_pos (by positivity : 0 < 1 / Δ)).trans (by linarith)
      have hlog_log_1 : Real.log (Real.log N_X) ≤ Real.log (2 * (1 / Δ) ^ 2) := by
        refine Real.log_le_log ?_ ?_
        · have : 3 ≤ N_X := le_trans hK0 hK_NX
          exact Real.log_pos (by exact_mod_cast (by omega : 1 < N_X))
        · calc Real.log N_X ≤ (2 / Δ) * L0 := hlogNX_le
            _ ≤ (2 / Δ) * (1 / Δ) := by gcongr
            _ = 2 * (1 / Δ) ^ 2 := by ring
      have hlog2_le : Real.log 2 ≤ L0 := by
        have : (2 : ℝ) ≤ 1 / Δ := by
          rw [le_div_iff₀ hΔ_pos]; linarith
        rw [← hlog_inv_Δ]
        exact Real.log_le_log (by norm_num) this
      calc Real.log (Real.log N_X)
          ≤ Real.log (2 * (1 / Δ) ^ 2) := hlog_log_1
        _ = Real.log 2 + 2 * Real.log (1 / Δ) := by
            rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Nat.cast_two]
        _ = Real.log 2 + 2 * L0 := by rw [hlog_inv_Δ]
        _ ≤ L0 + 2 * L0 := by gcongr
        _ = 3 * L0 := by ring
    have h80 : 0 ≤ (80000 / (K0 : ℝ)) := by positivity
    calc Loss ≤ 6 / Real.sqrt K0 + (80000 / K0) * (1 + Real.log (Real.log N_X)) := hl
      _ ≤ 6 / Real.sqrt K0 + (80000 / K0) * (1 + 3 * L0) := by gcongr
  have hLoss_ratio : Loss ≤ (ε' / 32) * S₁ := by
    have hK_ge_10 : (10 ^ 16 : ℝ) ≤ K0 := by
      have h1 : (10 ^ 8 : ℝ) ≤ 10 ^ 8 / ε' := by
        exact le_div_self (by norm_num) hε'_pos hε'_le1
      have h2 := h1.trans_lt hsqrtK0
      have h3 : ((10 ^ 8 : ℝ)) ^ 2 ≤ (Real.sqrt K0) ^ 2 := by nlinarith
      rw [Real.sq_sqrt (Nat.cast_nonneg K0)] at h3
      linarith
    have hsqrtK_ge : (10 ^ 8 : ℝ) ≤ Real.sqrt K0 := by
      have h1 : (10 ^ 8 : ℝ) ≤ 10 ^ 8 / ε' := le_div_self (by norm_num) hε'_pos hε'_le1
      exact h1.trans hsqrtK0.le
    have hp1 : 6 / Real.sqrt K0 + 80000 / (K0 : ℝ) ≤ 1 / 4 := by
      have ha : 6 / Real.sqrt K0 ≤ 1 / 8 := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      have hb : 80000 / (K0 : ℝ) ≤ 1 / 8 := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      linarith
    have hp1' : 6 / Real.sqrt K0 + 80000 / (K0 : ℝ) ≤ (1 / 2) * ((ε' / 32) * S₁) := by
      have hmin : 1 / 2 ≤ (ε' / 32) * S₁ := by
        calc 1 / 2 = (ε' / 32) * (16 / ε') := by field_simp; norm_num
          _ ≤ (ε' / 32) * S₁ := by gcongr
      linarith
    have hsqrt4_eq : Real.sqrt (4 * K0) = 2 * Real.sqrt K0 := by
      rw [show (4 * (K0 : ℝ)) = 2 ^ 2 * K0 by ring, Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by norm_num)]
    have hp2 : (80000 / K0) * (3 * L0) ≤ (1 / 2) * ((ε' / 32) * S₁) := by
      have hnum : (10 ^ 8 : ℝ) ≤ ε' * Real.sqrt K0 := by
        rw [← div_le_iff₀' hε'_pos]
        exact hsqrtK0.le
      have hK_sq : (Real.sqrt K0) ^ 2 = K0 := Real.sq_sqrt (Nat.cast_nonneg K0)
      have hkey : (240000 : ℝ) / K0 ≤ (ε' / 64) * (1 / (2 * Real.sqrt (4 * K0))) := by
        have hlhs : (240000 : ℝ) / K0 = (240000 : ℝ) / (Real.sqrt K0 * Real.sqrt K0) := by
          rw [← sq, hK_sq]
        have hrhs : (ε' / 64) * (1 / (2 * Real.sqrt (4 * K0))) = ε' / (256 * Real.sqrt K0) := by
          rw [hsqrt4_eq]; ring
        rw [hlhs, hrhs, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [hnum]
      calc (80000 / (K0 : ℝ)) * (3 * L0)
          = ((240000 : ℝ) / K0) * L0 := by ring
        _ ≤ ((ε' / 64) * (1 / (2 * Real.sqrt (4 * K0)))) * L0 := by
            gcongr
        _ = (1 / 2) * ((ε' / 32) * (L0 / (2 * Real.sqrt (4 * K0)))) := by ring
        _ ≤ (1 / 2) * ((ε' / 32) * S₁) := by gcongr
    linarith [hLoss_le, hp1', hp2]
  have hbad_div := OMA.A400795.H4.bad_density_le_quarter_eps ε' hε'_pos hε'_le1 K0 N_X hK0 hS1_16 hLoss_ratio
  obtain ⟨N₀, hN₀⟩ := OMA.A400795.H4.miss_eventually_lt_of_bad_density ε' hε'_pos K0 N_X hK0 hbad_div
  refine ⟨N₀, fun N hN => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  exact (hN₀ N hN).trans_le hε'_le
