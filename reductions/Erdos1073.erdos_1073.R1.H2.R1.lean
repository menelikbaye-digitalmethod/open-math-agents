import OMAReductions.R_Erdos1073_erdos_1073_R1

-- Credit: @JoakimMunkhammar
-- Reduce the complementary composite case to qualifying prime squares and
-- products of exactly three primes, allowing repeated primes.
--
-- The hypotheses ask for convergence of every positive inverse-power series
-- on these two families. This is equivalent to subpolynomial counting.
-- A composite outside the square and distinct-prime semiprime cases has a
-- prime-factor list of length at least three. Its cube is a product of
-- three-prime divisors, and each divisor retains the same factorial witness.
-- A finite Euler-product bound then controls all products of the generators.
-- No distribution assertion about either remaining family is assumed proved.

namespace OMA.R_Erdos1073_erdos_1073_R1_H2_R1

open Filter Asymptotics
open scoped Topology BigOperators


open scoped BigOperators


/-- Finitely many products of finite lists use finitely many generators, and their
multiplicities have a common finite bound. -/
theorem finite_list_bounded_representation {B : Set ℕ} (T : Finset ℕ)
    (hrep : ∀ u ∈ T, ∃ l : List ℕ, (∀ b ∈ l, b ∈ B) ∧ l.prod = u) :
    ∃ S : Finset ℕ, (↑S : Set ℕ) ⊆ B ∧ ∃ K : ℕ,
      ∀ u ∈ T, ∃ e : S → Fin (K + 1), u = ∏ b : S, b.1 ^ (e b).1 := by
  classical
  have h : ∀ u : T, ∃ l : List ℕ, (∀ b ∈ l, b ∈ B) ∧ l.prod = u.1 :=
    fun u => hrep u.1 u.2
  choose l hlB hlprod using h
  let S : Finset ℕ := Finset.univ.biUnion (fun u : T => (l u).toFinset)
  let K : ℕ := ∑ u : T, (l u).length
  have hsubset (u : T) : (l u).toFinset ⊆ S := by
    intro b hb
    exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ u, hb⟩
  have hlength (u : T) : (l u).length ≤ K :=
    Finset.single_le_sum (fun v _ => Nat.zero_le (l v).length) (Finset.mem_univ u)
  refine ⟨S, ?_, K, ?_⟩
  · intro b hb
    obtain ⟨u, _, hu⟩ := Finset.mem_biUnion.mp hb
    exact hlB u b (List.mem_toFinset.mp hu)
  · intro u hu
    let v : T := ⟨u, hu⟩
    let e : S → Fin (K + 1) := fun b =>
      ⟨(l v).count b.1,
        Nat.lt_succ_of_le (List.count_le_length.trans (hlength v))⟩
    refine ⟨e, ?_⟩
    calc
      u = (l v).prod := (hlprod v).symm
      _ = ∏ b ∈ S, b ^ (l v).count b := Finset.prod_list_count_of_subset (l v) S (hsubset v)
      _ = ∏ b : S, b.1 ^ (e b).1 := (Finset.prod_coe_sort S _).symm

open Filter Asymptotics
open scoped Topology BigOperators


theorem finite_subset_sum_le_tsum {B : Set ℕ} (S : Finset ℕ)
    (hSB : (S : Set ℕ) ⊆ B) (s : ℝ)
    (hseries : Summable (fun b : B => (b.val : ℝ) ^ (-s))) :
    (∑ b ∈ S, (b : ℝ) ^ (-s)) ≤ ∑' b : B, (b.val : ℝ) ^ (-s) := by
  classical
  have hmem : ∀ b ∈ S, b ∈ B := fun b hb => hSB hb
  calc
    (∑ b ∈ S, (b : ℝ) ^ (-s)) =
        ∑ b ∈ S.subtype (fun n => n ∈ B), (b.val : ℝ) ^ (-s) :=
      (Finset.sum_subtype_of_mem (fun n : ℕ => (n : ℝ) ^ (-s)) hmem).symm
    _ ≤ ∑' b : B, (b.val : ℝ) ^ (-s) :=
      hseries.sum_le_tsum _ (fun b _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)



theorem setCount_le (B : Set ℕ) (x : ℕ) : (fun (B : Set ℕ) (x : ℕ) => (({n : ℕ | n < x ∧ n ∈ B} : Set ℕ).ncard : ℝ)) B x ≤ (x : ℝ) := by
  have hsub : ({n : ℕ | n < x ∧ n ∈ B} : Set ℕ) ⊆
      (Finset.range x : Set ℕ) := by
    intro n hn
    simpa using hn.1
  have hcard : ({n : ℕ | n < x ∧ n ∈ B} : Set ℕ).ncard ≤ x := by
    simpa only [Set.ncard_coe_finset, Finset.card_range] using
      Set.ncard_le_ncard hsub (Finset.range x).finite_toSet
  dsimp only
  exact_mod_cast hcard

theorem summable_inverse_power_count_le {B : Set ℕ}
    (hB : ∀ n ∈ B, 1 ≤ n) {s : ℝ} (hs : 0 < s)
    (h : Summable (fun n : B => (n.1 : ℝ) ^ (-s))) (x : ℕ) :
    (fun (B : Set ℕ) (x : ℕ) => (({n : ℕ | n < x ∧ n ∈ B} : Set ℕ).ncard : ℝ)) B x ≤ (∑' n : B, (n.1 : ℝ) ^ (-s)) * (x : ℝ) ^ s := by
  classical
  let F : Finset B := (Finset.range x).subtype (fun n => n ∈ B)
  have hcount : (fun (B : Set ℕ) (x : ℕ) => (({n : ℕ | n < x ∧ n ∈ B} : Set ℕ).ncard : ℝ)) B x = (F.card : ℝ) := by
    dsimp only
    have hset : {n : ℕ | n < x ∧ n ∈ B} =
        ((Finset.range x).filter (fun n => n ∈ B) : Set ℕ) := by
      ext n
      simp
    rw [hset, Set.ncard_coe_finset]
    simp [F]
  rw [hcount]
  have hsum : ∑ n ∈ F, (n.1 : ℝ) ^ (-s) ≤
      ∑' n : B, (n.1 : ℝ) ^ (-s) :=
    h.sum_le_tsum F (fun n _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
  by_cases hx : x = 0
  · subst x
    simp [F, Real.zero_rpow hs.ne']
  have hxpos : (0 : ℝ) < x := by exact_mod_cast (Nat.pos_of_ne_zero hx)
  have hpoint : ∀ n ∈ F, (x : ℝ) ^ (-s) ≤ (n.1 : ℝ) ^ (-s) := by
    intro n hn
    have hnpos : (0 : ℝ) < n.1 := by
      exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (hB n.1 n.2))
    have hnle : (n.1 : ℝ) ≤ x := by
      have hnlt : n.1 < x := by simpa [F] using hn
      exact_mod_cast hnlt.le
    exact Real.rpow_le_rpow_of_nonpos hnpos hnle (by linarith)
  have hweighted : (F.card : ℝ) * (x : ℝ) ^ (-s) ≤
      ∑' n : B, (n.1 : ℝ) ^ (-s) := by
    calc
      (F.card : ℝ) * (x : ℝ) ^ (-s) = ∑ _n ∈ F, (x : ℝ) ^ (-s) := by simp
      _ ≤ ∑ n ∈ F, (n.1 : ℝ) ^ (-s) := Finset.sum_le_sum hpoint
      _ ≤ _ := hsum
  have hmult := mul_le_mul_of_nonneg_right hweighted
    (Real.rpow_nonneg hxpos.le s)
  have hcancel : (x : ℝ) ^ (-s) * (x : ℝ) ^ s = 1 := by
    rw [← Real.rpow_add hxpos, neg_add_cancel, Real.rpow_zero]
  simpa only [mul_assoc, hcancel, mul_one] using hmult

theorem eventual_power_bound_of_power_bounds {f : ℕ → ℝ}
    (h : ∀ s : ℝ, 0 < s → ∃ C : ℝ,
      ∀ x : ℕ, 1 ≤ x → f x ≤ C * (x : ℝ) ^ s)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℕ in atTop, f x ≤ (x : ℝ) ^ ε := by
  have hs : 0 < ε / 2 := by linarith
  obtain ⟨C, hC⟩ := h (ε / 2) hs
  have ht : Tendsto (fun x : ℕ => (x : ℝ) ^ (ε / 2)) atTop atTop :=
    (tendsto_rpow_atTop hs).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop C, eventually_ge_atTop (1 : ℕ)] with x hx hx1
  have hxpos : (0 : ℝ) < x := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hx1)
  calc
    f x ≤ C * (x : ℝ) ^ (ε / 2) := hC x hx1
    _ ≤ (x : ℝ) ^ (ε / 2) * (x : ℝ) ^ (ε / 2) :=
      mul_le_mul_of_nonneg_right hx (Real.rpow_nonneg hxpos.le _)
    _ = (x : ℝ) ^ ε := by rw [← Real.rpow_add hxpos]; congr 1; ring

theorem log_count_ratio_tendsto_zero_of_power_bounds {f : ℕ → ℝ}
    (h : ∀ s : ℝ, 0 < s → ∃ C : ℝ,
      ∀ x : ℕ, 1 ≤ x → f x ≤ C * (x : ℝ) ^ s) :
    Tendsto (fun x : ℕ => Real.log (max (f x) 1) / Real.log (x : ℝ))
      atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with x hx
    have hxone : (1 : ℝ) < x := by exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 2) hx)
    have hlog : 0 < Real.log (x : ℝ) := Real.log_pos hxone
    exact lt_of_lt_of_le ha
      (div_nonneg (Real.log_nonneg (le_max_right _ _)) hlog.le)
  · intro a ha
    have hhalf : 0 < a / 2 := by linarith
    filter_upwards [eventual_power_bound_of_power_bounds h hhalf,
      eventually_ge_atTop (2 : ℕ)] with x hx hx2
    have hxone : (1 : ℝ) < x := by exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 2) hx2)
    have hxpos : (0 : ℝ) < x := lt_trans zero_lt_one hxone
    have hlog : 0 < Real.log (x : ℝ) := Real.log_pos hxone
    have hpowone : (1 : ℝ) ≤ (x : ℝ) ^ (a / 2) :=
      Real.one_le_rpow hxone.le hhalf.le
    have hmax : max (f x) 1 ≤ (x : ℝ) ^ (a / 2) := max_le hx hpowone
    have hlogmax : Real.log (max (f x) 1) ≤ (a / 2) * Real.log (x : ℝ) := by
      calc
        Real.log (max (f x) 1) ≤ Real.log ((x : ℝ) ^ (a / 2)) :=
          Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) hmax
        _ = _ := Real.log_rpow hxpos _
    apply (div_lt_iff₀ hlog).2
    exact lt_of_le_of_lt hlogmax (mul_lt_mul_of_pos_right (by linarith) hlog)

theorem subpolynomial_of_power_bounds {f : ℕ → ℝ}
    (hsmall : ∀ x : ℕ, x < 2 → f x ≤ 1)
    (h : ∀ s : ℝ, 0 < s → ∃ C : ℝ,
      ∀ x : ℕ, 1 ≤ x → f x ≤ C * (x : ℝ) ^ s) :
    ∃ o : ℕ → ℝ, o =o[atTop] (1 : ℕ → ℝ) ∧
      ∀ x : ℕ, f x ≤ (x : ℝ) ^ (o x) := by
  let o : ℕ → ℝ := fun x => Real.log (max (f x) 1) / Real.log (x : ℝ)
  refine ⟨o, ?_, ?_⟩
  · have ht : Tendsto o atTop (𝓝 0) :=
      log_count_ratio_tendsto_zero_of_power_bounds h
    rw [Asymptotics.isLittleO_iff_tendsto]
    · simpa using ht
    · intro x hx
      norm_num at hx
  · intro x
    by_cases hx : x < 2
    · have hpow : (x : ℝ) ^ (o x) = 1 := by
        have hx01 : x = 0 ∨ x = 1 := by omega
        rcases hx01 with rfl | rfl <;> simp [o]
      rw [hpow]
      exact hsmall x hx
    · have hxone : (1 : ℝ) < x := by exact_mod_cast (show 1 < x by omega)
      have hxpos : (0 : ℝ) < x := lt_trans zero_lt_one hxone
      have hlog : Real.log (x : ℝ) ≠ 0 := (Real.log_pos hxone).ne'
      have hmaxpos : (0 : ℝ) < max (f x) 1 :=
        lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      have heq : (x : ℝ) ^ (o x) = max (f x) 1 := by
        rw [Real.rpow_def_of_pos hxpos]
        dsimp [o]
        rw [mul_div_cancel₀ _ hlog, Real.exp_log hmaxpos]
      rw [heq]
      exact le_max_left _ _

theorem setCount_subpolynomial_of_power_bounds {B : Set ℕ}
    (h : ∀ s : ℝ, 0 < s → ∃ C : ℝ,
      ∀ x : ℕ, 1 ≤ x → (fun (B : Set ℕ) (x : ℕ) => (({n : ℕ | n < x ∧ n ∈ B} : Set ℕ).ncard : ℝ)) B x ≤ C * (x : ℝ) ^ s) :
    ∃ o : ℕ → ℝ, o =o[atTop] (1 : ℕ → ℝ) ∧
      ∀ x : ℕ, (fun (B : Set ℕ) (x : ℕ) => (({n : ℕ | n < x ∧ n ∈ B} : Set ℕ).ncard : ℝ)) B x ≤ (x : ℝ) ^ (o x) := by
  apply subpolynomial_of_power_bounds ?_ h
  intro x hx
  have hx1 : (x : ℝ) ≤ 1 := by exact_mod_cast (show x ≤ 1 by omega)
  exact (setCount_le B x).trans hx1

open Finset
open scoped BigOperators


theorem finite_representation_sum_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℕ) (ha : ∀ i, 2 ≤ a i) (T : Finset ℕ) (K : ℕ)
    (hT : ∀ u ∈ T, ∃ e : ι → Fin (K + 1), u = ∏ i, a i ^ (e i).val)
    {s : ℝ} (hs : 0 < s) :
    ∑ u ∈ T, (u : ℝ) ^ (-s) ≤ ∏ i, (1 - (a i : ℝ) ^ (-s))⁻¹ := by
  classical
  let P : (ι → Fin (K + 1)) → ℕ := fun e => ∏ i, a i ^ (e i).val
  have hsub : T ⊆ Finset.univ.image P := by
    intro u hu
    obtain ⟨e, he⟩ := hT u hu
    exact Finset.mem_image.mpr ⟨e, Finset.mem_univ _, he.symm⟩
  have hweight (e : ι → Fin (K + 1)) :
      (P e : ℝ) ^ (-s) = ∏ i, ((a i : ℝ) ^ (-s)) ^ (e i).val := by
    dsimp [P]
    rw [Nat.cast_prod, ← Real.finsetProd_rpow _ _ (by intro i hi; positivity)]
    apply Finset.prod_congr rfl
    intro i hi
    rw [Nat.cast_pow, ← Real.rpow_natCast_mul (Nat.cast_nonneg _) _ (-s),
      mul_comm, Real.rpow_mul_natCast (Nat.cast_nonneg _) (-s)]
  calc
    ∑ u ∈ T, (u : ℝ) ^ (-s)
        ≤ ∑ u ∈ Finset.univ.image P, (u : ℝ) ^ (-s) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro i hi hni; positivity)
    _ ≤ ∑ e : ι → Fin (K + 1), (P e : ℝ) ^ (-s) :=
      Finset.sum_image_le_of_nonneg (by intro i hi; positivity)
    _ = ∏ i, ∑ j : Fin (K + 1), ((a i : ℝ) ^ (-s)) ^ j.val := by
      simp_rw [hweight]
      exact (Fintype.prod_sum (fun (i : ι) (j : Fin (K + 1)) =>
        ((a i : ℝ) ^ (-s)) ^ j.val)).symm
    _ ≤ ∏ i, (1 - (a i : ℝ) ^ (-s))⁻¹ := by
      apply Finset.prod_le_prod
      · intro i hi
        exact Finset.sum_nonneg (by intro j hj; positivity)
      · intro i hi
        have hq0 : 0 ≤ (a i : ℝ) ^ (-s) := by positivity
        have hq1 : (a i : ℝ) ^ (-s) < 1 :=
          Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (ha i)) (by linarith)
        simpa [Fin.sum_univ_eq_sum_range, Nat.Ico_zero_eq_range, one_div]
          using (geom_sum_Ico_le_of_lt_one (m := 0) (n := K + 1) hq0 hq1)

theorem inverse_one_sub_le_exp {w q : ℝ} (hw : 0 ≤ w) (hwq : w ≤ q)
    (hq : q < 1) : (1 - w)⁻¹ ≤ Real.exp (w / (1 - q)) := by
  have hpos : 0 < 1 - w := by linarith
  have hqpos : 0 < 1 - q := by linarith
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  have heq : (1 - w)⁻¹ - 1 = w / (1 - w) := by
    field_simp
    ring
  have hdiv : w / (1 - w) ≤ w / (1 - q) :=
    div_le_div_of_nonneg_left hw hqpos (by linarith)
  calc
    (1 - w)⁻¹ = Real.exp (Real.log ((1 - w)⁻¹)) :=
      (Real.exp_log (inv_pos.mpr hpos)).symm
    _ ≤ Real.exp (w / (1 - q)) :=
      Real.exp_le_exp.mpr (hlog.trans (heq ▸ hdiv))

theorem finite_euler_product_le_exp {ι : Type*} [Fintype ι]
    (a : ι → ℕ) (ha : ∀ i, 2 ≤ a i) {s : ℝ} (hs : 0 < s) :
    (∏ i, (1 - (a i : ℝ) ^ (-s))⁻¹) ≤
      Real.exp ((∑ i, (a i : ℝ) ^ (-s)) / (1 - (2 : ℝ) ^ (-s))) := by
  have hq : (2 : ℝ) ^ (-s) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  calc
    (∏ i, (1 - (a i : ℝ) ^ (-s))⁻¹)
        ≤ ∏ i, Real.exp ((a i : ℝ) ^ (-s) / (1 - (2 : ℝ) ^ (-s))) := by
      apply Finset.prod_le_prod
      · intro i hi
        have hwq : (a i : ℝ) ^ (-s) ≤ (2 : ℝ) ^ (-s) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast ha i) (by linarith)
        exact le_of_lt (inv_pos.mpr (by linarith))
      · intro i hi
        apply inverse_one_sub_le_exp (by positivity) _ hq
        exact Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast ha i) (by linarith)
    _ = Real.exp ((∑ i, (a i : ℝ) ^ (-s)) / (1 - (2 : ℝ) ^ (-s))) := by
      rw [← Real.exp_sum]
      simp only [div_eq_mul_inv, Finset.sum_mul]

theorem closure_list_representation {G : Set ℕ} {u : ℕ}
    (hu : u ∈ Submonoid.closure G) :
    ∃ l : List ℕ, (∀ g ∈ l, g ∈ G) ∧ l.prod = u :=
  Submonoid.exists_list_of_mem_closure hu

theorem one_le_of_mem_closure {G : Set ℕ} (hG : ∀ g ∈ G, 2 ≤ g) {u : ℕ}
    (hu : u ∈ Submonoid.closure G) : 1 ≤ u := by
  induction hu using Submonoid.closure_induction with
  | mem g hg => exact Nat.le_trans (by decide : 1 ≤ 2) (hG g hg)
  | one => exact Nat.le_refl 1
  | mul a b ha hb iha ihb => exact Nat.mul_le_mul iha ihb

open scoped BigOperators


theorem finite_list_product_sum_le {B : Set ℕ} (hB : ∀ b ∈ B, 2 ≤ b)
    (T : Finset ℕ)
    (hrep : ∀ u ∈ T, ∃ l : List ℕ, (∀ b ∈ l, b ∈ B) ∧ l.prod = u)
    {s : ℝ} (hs : 0 < s)
    (hseries : Summable (fun b : B => (b.val : ℝ) ^ (-s))) :
    ∑ u ∈ T, (u : ℝ) ^ (-s) ≤
      Real.exp ((∑' b : B, (b.val : ℝ) ^ (-s)) / (1 - (2 : ℝ) ^ (-s))) := by
  classical
  obtain ⟨S, hSB, K, hK⟩ := finite_list_bounded_representation T hrep
  have ha : ∀ b : S, 2 ≤ b.val := fun b => hB b.val (hSB b.property)
  have hq : (2 : ℝ) ^ (-s) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  calc
    ∑ u ∈ T, (u : ℝ) ^ (-s)
        ≤ ∏ b : S, (1 - (b.val : ℝ) ^ (-s))⁻¹ :=
      finite_representation_sum_le (fun b : S => b.val) ha T K hK hs
    _ ≤ Real.exp ((∑ b : S, (b.val : ℝ) ^ (-s)) / (1 - (2 : ℝ) ^ (-s))) :=
      finite_euler_product_le_exp (fun b : S => b.val) ha hs
    _ ≤ Real.exp ((∑' b : B, (b.val : ℝ) ^ (-s)) / (1 - (2 : ℝ) ^ (-s))) := by
      apply Real.exp_le_exp.mpr
      apply div_le_div_of_nonneg_right _ (by linarith)
      rw [Finset.sum_coe_sort S (fun b : ℕ => (b : ℝ) ^ (-s))]
      exact finite_subset_sum_le_tsum S hSB s hseries

theorem summable_closure_inverse_power {B : Set ℕ} (hB : ∀ b ∈ B, 2 ≤ b)
    {s : ℝ} (hs : 0 < s)
    (hseries : Summable (fun b : B => (b.val : ℝ) ^ (-s))) :
    Summable (fun u : (Submonoid.closure B : Set ℕ) => (u.val : ℝ) ^ (-s)) := by
  classical
  apply summable_of_sum_le (c :=
    Real.exp ((∑' b : B, (b.val : ℝ) ^ (-s)) / (1 - (2 : ℝ) ^ (-s))))
    (fun u => by positivity)
  intro F
  let T : Finset ℕ := F.image Subtype.val
  have hrep : ∀ u ∈ T, ∃ l : List ℕ, (∀ b ∈ l, b ∈ B) ∧ l.prod = u := by
    intro u hu
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hu
    exact closure_list_representation v.property
  have heq : (∑ u ∈ T, (u : ℝ) ^ (-s)) =
      ∑ u ∈ F, (u.val : ℝ) ^ (-s) := by
    apply Finset.sum_image
    intro a ha b hb hab
    exact Subtype.ext hab
  rw [← heq]
  exact finite_list_product_sum_le hB T hrep hs hseries

theorem prime_list_cube_is_product_of_triples (l : List ℕ)
    (hlen : 3 ≤ l.length) (hprime : ∀ p ∈ l, Nat.Prime p) :
    ∃ T : List ℕ,
      (∀ t ∈ T, (∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧
        t = p * q * r) ∧ t ∣ l.prod) ∧ T.prod = l.prod ^ 3 := by
  suffices hall : ∀ k : ℕ, ∀ l : List ℕ, l.length = k → 3 ≤ k →
      (∀ p ∈ l, Nat.Prime p) →
      ∃ T : List ℕ,
        (∀ t ∈ T, (∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧
          t = p * q * r) ∧ t ∣ l.prod) ∧ T.prod = l.prod ^ 3 from
    hall l.length l rfl hlen hprime
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro l hk h3 hp
    match l with
    | [] => simp at hk; omega
    | [a] => simp at hk; omega
    | [a, b] => simp at hk; omega
    | [a, b, c] =>
      have ha := hp a (by simp)
      have hb := hp b (by simp)
      have hc := hp c (by simp)
      refine ⟨[a*b*c, a*b*c, a*b*c], ?_, ?_⟩
      · intro t ht
        have heq : t = a*b*c := by simpa using ht
        subst t
        exact ⟨⟨a,b,c,ha,hb,hc,rfl⟩, ⟨1, by simp [List.prod_cons]; ac_rfl⟩⟩
      · simp [List.prod_cons, pow_succ]
        ac_rfl
    | [a, b, c, d] =>
      have ha := hp a (by simp)
      have hb := hp b (by simp)
      have hc := hp c (by simp)
      have hd := hp d (by simp)
      refine ⟨[a*b*c, a*b*d, a*c*d, b*c*d], ?_, ?_⟩
      · intro t ht
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl | rfl
        · exact ⟨⟨a,b,c,ha,hb,hc,rfl⟩, ⟨d, by simp [List.prod_cons]; ac_rfl⟩⟩
        · exact ⟨⟨a,b,d,ha,hb,hd,rfl⟩, ⟨c, by simp [List.prod_cons]; ac_rfl⟩⟩
        · exact ⟨⟨a,c,d,ha,hc,hd,rfl⟩, ⟨b, by simp [List.prod_cons]; ac_rfl⟩⟩
        · exact ⟨⟨b,c,d,hb,hc,hd,rfl⟩, ⟨a, by simp [List.prod_cons]; ac_rfl⟩⟩
      · simp [List.prod_cons, pow_succ]
        ac_rfl
    | [a, b, c, d, e] =>
      have ha := hp a (by simp)
      have hb := hp b (by simp)
      have hc := hp c (by simp)
      have hd := hp d (by simp)
      have he := hp e (by simp)
      refine ⟨[a*b*c, b*c*d, c*d*e, d*e*a, e*a*b], ?_, ?_⟩
      · intro t ht
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl | rfl | rfl
        · exact ⟨⟨a,b,c,ha,hb,hc,rfl⟩, ⟨d*e, by simp [List.prod_cons]; ac_rfl⟩⟩
        · exact ⟨⟨b,c,d,hb,hc,hd,rfl⟩, ⟨a*e, by simp [List.prod_cons]; ac_rfl⟩⟩
        · exact ⟨⟨c,d,e,hc,hd,he,rfl⟩, ⟨a*b, by simp [List.prod_cons]; ac_rfl⟩⟩
        · exact ⟨⟨d,e,a,hd,he,ha,rfl⟩, ⟨b*c, by simp [List.prod_cons]; ac_rfl⟩⟩
        · exact ⟨⟨e,a,b,he,ha,hb,rfl⟩, ⟨c*d, by simp [List.prod_cons]; ac_rfl⟩⟩
      · simp [List.prod_cons, pow_succ]
        ac_rfl
    | a :: b :: c :: d :: e :: f :: rest =>
      have ha := hp a (by simp)
      have hb := hp b (by simp)
      have hc := hp c (by simp)
      have hrlen : (d :: e :: f :: rest).length < k := by
        simp only [List.length_cons] at hk ⊢
        omega
      have hrprime : ∀ p ∈ d :: e :: f :: rest, Nat.Prime p := by
        intro p hmem
        exact hp p (by simp only [List.mem_cons] at hmem ⊢; tauto)
      obtain ⟨T, hT, hprod⟩ := ih (d :: e :: f :: rest).length hrlen
        (d :: e :: f :: rest) rfl (by simp) hrprime
      refine ⟨[a*b*c, a*b*c, a*b*c] ++ T, ?_, ?_⟩
      · intro t ht
        rcases List.mem_append.mp ht with hhead | htail
        · have heq : t = a*b*c := by simpa using hhead
          subst t
          exact ⟨⟨a,b,c,ha,hb,hc,rfl⟩,
            ⟨(d :: e :: f :: rest).prod, by simp [List.prod_cons]; ac_rfl⟩⟩
        · obtain ⟨hshape, hdiv⟩ := hT t htail
          refine ⟨hshape, dvd_trans hdiv ?_⟩
          exact ⟨a*b*c, by simp [List.prod_cons]; ac_rfl⟩
      · simp only [List.prod_append, List.prod_cons, List.prod_nil, mul_one]
        simp only [List.prod_cons] at hprod
        rw [hprod]
        simp only [pow_succ, pow_zero, one_mul]
        ac_rfl

theorem prime_factor_list_length_ge_three {u : ℕ} (hu : 1 < u)
    (hprime : ¬ Nat.Prime u)
    (hsemi : ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≠ q ∧ u = p * q)
    (hsquare : ¬ ∃ p : ℕ, Nat.Prime p ∧ u = p^2) :
    3 ≤ u.primeFactorsList.length := by
  have hprod := Nat.prod_primeFactorsList (by omega : u ≠ 0)
  have hp : ∀ p ∈ u.primeFactorsList, Nat.Prime p := by
    intro p hmem
    exact Nat.prime_of_mem_primeFactorsList hmem
  generalize heq : u.primeFactorsList = l at hprod hp ⊢
  match l with
  | [] => simp at hprod; omega
  | [p] =>
    have hpp := hp p (by simp)
    simp at hprod
    subst u
    exact False.elim (hprime hpp)
  | [p, q] =>
    have hpp := hp p (by simp)
    have hqq := hp q (by simp)
    have huq : u = p*q := by simpa using hprod.symm
    by_cases hpq : p = q
    · exact False.elim (hsquare ⟨p, hpp, by simpa [← hpq, pow_two] using huq⟩)
    · exact False.elim (hsemi ⟨p, q, hpp, hqq, hpq, huq⟩)
  | _ :: _ :: _ :: _ => simp

theorem factorial_divisor_cube_is_product_of_prime_triples {n u : ℕ} (hu : 1 < u)
    (hprime : ¬ Nat.Prime u)
    (hsemi : ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≠ q ∧ u = p * q)
    (hsquare : ¬ ∃ p : ℕ, Nat.Prime p ∧ u = p^2)
    (hdiv : u ∣ n.factorial + 1) :
    ∃ T : List ℕ,
      (∀ t ∈ T, (∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧
        t = p * q * r) ∧ t ∣ n.factorial + 1) ∧ T.prod = u^3 := by
  have hlen := prime_factor_list_length_ge_three hu hprime hsemi hsquare
  obtain ⟨T, hT, hprod⟩ := prime_list_cube_is_product_of_triples
    u.primeFactorsList hlen (fun _ hmem => Nat.prime_of_mem_primeFactorsList hmem)
  have hufactors := Nat.prod_primeFactorsList (by omega : u ≠ 0)
  refine ⟨T, ?_, by simpa [hufactors] using hprod⟩
  intro t ht
  obtain ⟨hshape, htu⟩ := hT t ht
  refine ⟨hshape, dvd_trans ?_ hdiv⟩
  simpa [hufactors] using htu

theorem factorial_divisor_prime_square_or_cube_mem_closure {n u : ℕ} (hu : 1 < u)
    (hprime : ¬ Nat.Prime u)
    (hsemi : ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≠ q ∧ u = p * q)
    (hdiv : u ∣ n.factorial + 1) :
    (∃ p : ℕ, Nat.Prime p ∧ u = p^2) ∨
      u^3 ∈ Submonoid.closure
        {t : ℕ | (∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧
          t = p*q*r) ∧ ∃ m : ℕ, t ∣ m.factorial + 1} := by
  by_cases hsquare : ∃ p : ℕ, Nat.Prime p ∧ u = p^2
  · exact Or.inl hsquare
  · right
    obtain ⟨T, hT, hprod⟩ :=
      factorial_divisor_cube_is_product_of_prime_triples hu hprime hsemi hsquare hdiv
    rw [← hprod]
    apply Submonoid.list_prod_mem
    intro t ht
    obtain ⟨hshape, hdivisor⟩ := hT t ht
    apply Submonoid.subset_closure
    exact ⟨hshape, n, hdivisor⟩

theorem card_filter_le_square_add_cube_closure (x : ℕ) (A B G : Set ℕ)
    [DecidablePred (fun u => u ∈ A)] [DecidablePred (fun u => u ∈ B)]
    [DecidablePred (fun u => u ∈ Submonoid.closure G)]
    (hcover : ∀ u ∈ A, u ∈ B ∨ u^3 ∈ Submonoid.closure G) :
    ((Finset.range x).filter (fun u => u ∈ A)).card ≤
      ((Finset.range x).filter (fun u => u ∈ B)).card +
      ((Finset.range (x^3)).filter (fun v => v ∈ Submonoid.closure G)).card := by
  classical
  let S := (Finset.range x).filter (fun u => u ∈ A)
  let P := S.filter (fun u => u ∈ B)
  let R := S.filter (fun u => u ∉ B)
  let C := (Finset.range (x^3)).filter (fun v => v ∈ Submonoid.closure G)
  have hP : P.card ≤ ((Finset.range x).filter (fun u => u ∈ B)).card := by
    apply Finset.card_le_card
    intro u hu
    obtain ⟨huS, huB⟩ := Finset.mem_filter.mp hu
    obtain ⟨hux, _⟩ := Finset.mem_filter.mp huS
    exact Finset.mem_filter.mpr ⟨hux, huB⟩
  have hRimage : R.image (fun u => u^3) ⊆ C := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨huS, huB⟩ := Finset.mem_filter.mp hu
    obtain ⟨hux, huA⟩ := Finset.mem_filter.mp huS
    have hux3 : u^3 < x^3 := Nat.pow_lt_pow_left (Finset.mem_range.mp hux) (by decide)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hux3, (hcover u huA).resolve_left huB⟩
  have hR : R.card ≤ C.card := by
    calc
      R.card = (R.image (fun u => u^3)).card :=
        (Finset.card_image_of_injective R (Nat.pow_left_injective (by decide : 3 ≠ 0))).symm
      _ ≤ C.card := Finset.card_le_card hRimage
  have hpartition : P.card + R.card = S.card :=
    Finset.card_filter_add_card_filter_not (s := S) (fun u => u ∈ B)
  change S.card ≤ _
  rw [← hpartition]
  exact Nat.add_le_add hP hR

theorem ncard_le_square_add_cube_closure (x : ℕ) (A B G : Set ℕ)
    (hcover : ∀ u ∈ A, u ∈ B ∨ u^3 ∈ Submonoid.closure G) :
    ({u : ℕ | u < x ∧ u ∈ A} : Set ℕ).ncard ≤
      ({u : ℕ | u < x ∧ u ∈ B} : Set ℕ).ncard +
      ({v : ℕ | v < x^3 ∧ v ∈ Submonoid.closure G} : Set ℕ).ncard := by
  classical
  have hA : ({u : ℕ | u < x ∧ u ∈ A} : Set ℕ) =
      ((Finset.range x).filter (fun u => u ∈ A) : Set ℕ) := by
    ext u
    simp
  have hB : ({u : ℕ | u < x ∧ u ∈ B} : Set ℕ) =
      ((Finset.range x).filter (fun u => u ∈ B) : Set ℕ) := by
    ext u
    simp
  have hC : ({v : ℕ | v < x^3 ∧ v ∈ Submonoid.closure G} : Set ℕ) =
      ((Finset.range (x^3)).filter (fun v => v ∈ Submonoid.closure G) : Set ℕ) := by
    ext v
    simp
  rw [hA, hB, hC]
  simpa only [Set.ncard_coe_finset] using card_filter_le_square_add_cube_closure x A B G hcover

open Filter Asymptotics
open scoped Topology BigOperators


def H1 : Prop :=
  ∀ s : ℝ, 0 < s →
    Summable (fun u : {u : ℕ |
      (∃ p : ℕ, Nat.Prime p ∧ u = p^2) ∧ ∃ n : ℕ, u ∣ n.factorial + 1} =>
        (u.val : ℝ) ^ (-s))

def H2 : Prop :=
  ∀ s : ℝ, 0 < s →
    Summable (fun u : {u : ℕ |
      (∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ u = p*q*r) ∧
        ∃ n : ℕ, u ∣ n.factorial + 1} => (u.val : ℝ) ^ (-s))

theorem main : H1 → H2 → OMA.R_Erdos1073_erdos_1073_R1.H2 := by
  intro h1 h2
  let S : Set ℕ := {u : ℕ |
    (∃ p : ℕ, Nat.Prime p ∧ u = p^2) ∧ ∃ n : ℕ, u ∣ n.factorial + 1}
  let T : Set ℕ := {u : ℕ |
    (∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ u = p*q*r) ∧
      ∃ n : ℕ, u ∣ n.factorial + 1}
  let A : Set ℕ := {u : ℕ | (1 < u ∧ ¬ Nat.Prime u) ∧
    ¬ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≠ q ∧ u = p*q) ∧
      ∃ n : ℕ, n.factorial + 1 ≡ 0 [MOD u]}
  have hSpos : ∀ u ∈ S, 1 ≤ u := by
    rintro u ⟨⟨p, hp, rfl⟩, _⟩
    nlinarith [hp.two_le]
  have hTtwo : ∀ u ∈ T, 2 ≤ u := by
    rintro u ⟨⟨p, q, r, hp, hq, hr, rfl⟩, _⟩
    have hprod : 8 ≤ p*q*r :=
      Nat.mul_le_mul (Nat.mul_le_mul hp.two_le hq.two_le) hr.two_le
    omega
  have hCpos : ∀ u ∈ (Submonoid.closure T : Set ℕ), 1 ≤ u := by
    intro u hu
    exact one_le_of_mem_closure hTtwo hu
  have hcover : ∀ u ∈ A, u ∈ S ∨ u^3 ∈ Submonoid.closure T := by
    rintro u ⟨⟨hu, hprime⟩, hsemi, n, hn⟩
    have hdiv : u ∣ n.factorial + 1 := Nat.modEq_zero_iff_dvd.mp hn
    rcases factorial_divisor_prime_square_or_cube_mem_closure hu hprime hsemi hdiv with
      hsquare | hclosure
    · exact Or.inl ⟨hsquare, n, hdiv⟩
    · exact Or.inr hclosure
  change ∃ o : ℕ → ℝ, o =o[atTop] (1 : ℕ → ℝ) ∧
    ∀ x : ℕ, (fun (B : Set ℕ) (x : ℕ) => (({n : ℕ | n < x ∧ n ∈ B} : Set ℕ).ncard : ℝ)) A x ≤ (x : ℝ) ^ (o x)
  apply setCount_subpolynomial_of_power_bounds
  intro s hs
  have hs3 : 0 < s / 3 := by linarith
  have hSseries : Summable (fun u : S => (u.val : ℝ) ^ (-s)) := h1 s hs
  have hTseries : Summable (fun u : T => (u.val : ℝ) ^ (-(s / 3))) := h2 (s / 3) hs3
  have hCseries : Summable
      (fun u : (Submonoid.closure T : Set ℕ) => (u.val : ℝ) ^ (-(s / 3))) :=
    summable_closure_inverse_power hTtwo hs3 hTseries
  let CS : ℝ := ∑' u : S, (u.val : ℝ) ^ (-s)
  let CT : ℝ := ∑' u : (Submonoid.closure T : Set ℕ), (u.val : ℝ) ^ (-(s / 3))
  refine ⟨CS + CT, ?_⟩
  intro x _
  have hcount : (fun (B : Set ℕ) (x : ℕ) => (({n : ℕ | n < x ∧ n ∈ B} : Set ℕ).ncard : ℝ)) A x ≤ (fun (B : Set ℕ) (x : ℕ) => (({n : ℕ | n < x ∧ n ∈ B} : Set ℕ).ncard : ℝ)) S x + (fun (B : Set ℕ) (x : ℕ) => (({n : ℕ | n < x ∧ n ∈ B} : Set ℕ).ncard : ℝ)) (Submonoid.closure T) (x^3) := by
    have hn := ncard_le_square_add_cube_closure x A S T hcover
    dsimp only
    exact_mod_cast hn
  have hSbound : (fun (B : Set ℕ) (x : ℕ) => (({n : ℕ | n < x ∧ n ∈ B} : Set ℕ).ncard : ℝ)) S x ≤ CS * (x : ℝ) ^ s :=
    summable_inverse_power_count_le hSpos hs hSseries x
  have hCbound : (fun (B : Set ℕ) (x : ℕ) => (({n : ℕ | n < x ∧ n ∈ B} : Set ℕ).ncard : ℝ)) (Submonoid.closure T) (x^3) ≤
      CT * ((x^3 : ℕ) : ℝ) ^ (s / 3) :=
    summable_inverse_power_count_le hCpos hs3 hCseries (x^3)
  have hpow : ((x^3 : ℕ) : ℝ) ^ (s / 3) = (x : ℝ) ^ s := by
    rw [Nat.cast_pow, ← Real.rpow_natCast_mul (Nat.cast_nonneg _) 3 (s / 3)]
    congr 1
    norm_num
    ring
  rw [hpow] at hCbound
  calc
    (fun (B : Set ℕ) (x : ℕ) => (({n : ℕ | n < x ∧ n ∈ B} : Set ℕ).ncard : ℝ)) A x ≤ (fun (B : Set ℕ) (x : ℕ) => (({n : ℕ | n < x ∧ n ∈ B} : Set ℕ).ncard : ℝ)) S x + (fun (B : Set ℕ) (x : ℕ) => (({n : ℕ | n < x ∧ n ∈ B} : Set ℕ).ncard : ℝ)) (Submonoid.closure T) (x^3) := hcount
    _ ≤ CS * (x : ℝ) ^ s + CT * (x : ℝ) ^ s := add_le_add hSbound hCbound
    _ = (CS + CT) * (x : ℝ) ^ s := by ring

end OMA.R_Erdos1073_erdos_1073_R1_H2_R1
