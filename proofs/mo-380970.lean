import OMAStatements.S_mo_380970

open scoped Classical
open Finset Function Submodule OMA.S_mo_380970

private abbrev F := ZMod 2
private abbrev V (n : ℕ) := Fin n → F

private theorem binary (a : F) : a = 0 ∨ a = 1 := (by decide : ∀ b : F, b = 0 ∨ b = 1) a

private theorem dimension (n : ℕ) : Module.finrank F (V n) = n := by
  simp

private theorem selectionProjection (n : ℕ) {x : V (n + 1)} (hx : x ≠ 0) :
    ∃ L : V (n + 1) →ₗ[F] V n, Surjective L ∧ LinearMap.ker L = F ∙ x := by
  let S := F ∙ x
  have hq := S.finrank_quotient_add_finrank
  rw [finrank_span_singleton hx, dimension] at hq
  have hdim : Module.finrank F (V (n + 1) ⧸ S) = Module.finrank F (V n) := by
    rw [dimension]
    omega
  let e := LinearEquiv.ofFinrankEq (V (n + 1) ⧸ S) (V n) hdim
  refine ⟨e.toLinearMap.comp S.mkQ, e.surjective.comp S.mkQ_surjective, ?_⟩
  ext y
  simp [S]

private theorem kernel_values {n m : ℕ} {x : V n} {L : V n →ₗ[F] V m}
    (hker : LinearMap.ker L = F ∙ x) (y : V n) : L y = 0 ↔ y = 0 ∨ y = x := by
  rw [← LinearMap.mem_ker, hker, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨b, rfl⟩
    rcases binary b with rfl | rfl <;> simp
  · rintro (rfl | rfl)
    · exact ⟨0, zero_smul _ _⟩
    · exact ⟨1, one_smul _ _⟩

private theorem independence_projection {n m d : ℕ} {x : V n} (hx : x ≠ 0)
    {L : V n →ₗ[F] V d} (hker : LinearMap.ker L = F ∙ x) (v : Fin m → V n) :
    LinearIndependent F (Fin.cons x v) ↔ LinearIndependent F (L ∘ v) := by
  constructor
  · intro h
    obtain ⟨hv, hxs⟩ := linearIndependent_finCons.mp h
    apply hv.map
    rw [hker]
    exact disjoint_span_singleton_of_notMem hxs
  · intro h
    rw [Fintype.linearIndependent_iff] at h ⊢
    intro a ha i
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ] at ha
    have hx0 : L x = 0 := (kernel_values hker x).2 (Or.inr rfl)
    have hproj : (∑ j : Fin m, a j.succ • (L ∘ v) j) = 0 := by
      simpa only [map_add, map_smul, hx0, smul_zero, zero_add, map_sum, map_zero,
        comp_apply] using congrArg L ha
    have htail := h (fun j => a j.succ) hproj
    have hhead : a 0 = 0 := by
      simp [htail] at ha
      exact ha.resolve_right hx
    exact Fin.cases hhead htail i

private theorem value_nonneg {n m} (p : V n → ℝ) (hp : ∀ x, 0 ≤ p x) :
    0 ≤ probIndep n m p := by
  unfold probIndep
  exact sum_nonneg fun v _ =>
    mul_nonneg (prod_nonneg fun i _ => hp (v i)) (by split <;> positivity)

private theorem value_scale {n m : ℕ} (p : V n → ℝ) (c : ℝ) :
    probIndep n m (fun x => c * p x) = c ^ m * probIndep n m p := by
  simp only [probIndep, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
    mul_sum, mul_assoc]

private theorem bound_nonnormalized {n m : ℕ}
    (hbound : ∀ p : V n → ℝ, (∀ x, 0 ≤ p x) → ∑ x, p x = 1 →
      probIndep n m p ≤ probIndep n m (uniformNonzero n))
    (p : V n → ℝ) (hp : ∀ x, 0 ≤ p x) :
    probIndep n m p ≤ (∑ x, p x) ^ m * probIndep n m (uniformNonzero n) := by
  let c := ∑ x, p x
  have hc : 0 ≤ c := sum_nonneg fun x _ => hp x
  rcases eq_or_lt_of_le hc with hz | hpos
  · have hp0 (x : V n) : p x = 0 := (sum_eq_zero_iff_of_nonneg (fun y _ => hp y)).1
      hz.symm x (mem_univ x)
    have hp' : p = fun x => (0 : ℝ) * uniformNonzero n x := by
      funext x
      simp [hp0]
    change probIndep n m p ≤ c ^ m * probIndep n m (uniformNonzero n)
    rw [hp', ← hz, value_scale]
  · let q (x : V n) := p x / c
    have hq : (∑ x, q x) = 1 := by
      simp only [q, div_eq_mul_inv, ← sum_mul]
      exact mul_inv_cancel₀ hpos.ne'
    have hqp : p = fun x => c * q x := by
      funext x
      dsimp [q]
      field_simp
    change probIndep n m p ≤ c ^ m * probIndep n m (uniformNonzero n)
    calc
      probIndep n m p = c ^ m * probIndep n m q := by
        conv_lhs => rw [hqp, value_scale]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (hbound q (fun x => div_nonneg (hp x) hc) hq) (pow_nonneg hc _)

private noncomputable def fiberWeight {n d : ℕ} (L : V n →ₗ[F] V d) (p : V n → ℝ)
    (z : V d) : ℝ := ∑ y : {y : V n // L y = z}, p y

private noncomputable def projectedWeight {n d : ℕ} (L : V n →ₗ[F] V d) (p : V n → ℝ)
    (z : V d) : ℝ := if z = 0 then 0 else fiberWeight L p z

private theorem fiber_nonneg {n d : ℕ} (L : V n →ₗ[F] V d) (p : V n → ℝ)
    (hp : ∀ y, 0 ≤ p y) (z : V d) : 0 ≤ fiberWeight L p z := by
  exact sum_nonneg fun y _ => hp y

private theorem fiber_total {n d : ℕ} (L : V n →ₗ[F] V d) (p : V n → ℝ) :
    (∑ z, fiberWeight L p z) = ∑ y, p y := by
  let e : (Σ z : V d, {y : V n // L y = z}) ≃ V n :=
    { toFun := fun a => a.2.val
      invFun := fun y => ⟨L y, ⟨y, rfl⟩⟩
      left_inv := fun ⟨z, y, hy⟩ => by subst z; rfl
      right_inv := fun _ => rfl }
  simpa only [fiberWeight, Fintype.sum_sigma, e, Equiv.coe_fn_mk] using e.sum_comp p

private theorem fiber_pair {n d : ℕ} {x : V n} (hx : x ≠ 0) {L : V n →ₗ[F] V d}
    (hker : LinearMap.ker L = F ∙ x) (p : V n → ℝ) (y : V n) :
    fiberWeight L p (L y) = p y + p (y + x) := by
  have hx0 : L x = 0 := (kernel_values hker x).mpr (Or.inr rfl)
  let f : Bool → {z : V n // L z = L y} := fun b =>
    ⟨if b then y + x else y, by cases b <;> simp [hx0]⟩
  have hyx : y + x ≠ y := by
    intro h
    apply hx
    exact add_left_cancel (h.trans (add_zero y).symm)
  have hb : Bijective f := by
    constructor
    · intro a b h
      have h' := congrArg Subtype.val h
      cases a <;> cases b <;> simp_all [f, Ne.symm hyx]
    · rintro ⟨z, hz⟩
      have hzero : L (z - y) = 0 := by rw [map_sub, hz, sub_self]
      rcases (kernel_values hker (z-y)).mp hzero with he | he
      · have hzy := sub_eq_zero.mp he
        subst z
        exact ⟨false, rfl⟩
      · have hzy : z = y+x := by
          calc
            z = (z-y)+y := by abel
            _ = _ := by rw [he, add_comm]
        exact ⟨true, Subtype.ext hzy.symm⟩
  let e := Equiv.ofBijective f hb
  simpa [fiberWeight, e, f, Fintype.sum_bool, add_comm] using
    (e.sum_comp (fun z => p z.val)).symm

private theorem projected_total {n d : ℕ} {x : V n} (hx : x ≠ 0)
    {L : V n →ₗ[F] V d} (hker : LinearMap.ker L = F ∙ x)
    (p : V n → ℝ) (hp : ∑ y, p y = 1) :
    (∑ z, projectedWeight L p z) = 1 - p 0 - p x := by
  have hsum (g : V d → ℝ) :
      (∑ z, g z) = (∑ z ∈ univ.erase 0, g z) + g 0 :=
    (sum_erase_add _ _ (mem_univ _)).symm
  have hzero : fiberWeight L p 0 = p 0 + p x := by
    simpa using fiber_pair hx hker p (0 : V n)
  have heq : (∑ z ∈ univ.erase 0, projectedWeight L p z) =
      ∑ z ∈ univ.erase 0, fiberWeight L p z := by
    refine sum_congr rfl fun z hz => ?_
    simp [projectedWeight, (mem_erase.mp hz).1]
  have hw := (fiber_total L p).trans hp
  rw [hsum (fiberWeight L p), hzero] at hw
  rw [hsum (projectedWeight L p), heq]
  simp only [projectedWeight, if_true, add_zero]
  linarith

private theorem tuple_pushforward {n d m : ℕ} (L : V n →ₗ[F] V d) (p : V n → ℝ) :
    (∑ v : Fin m → V n, (∏ i, p (v i)) *
        (if LinearIndependent F (L ∘ v) then 1 else 0)) =
      probIndep d m (projectedWeight L p) := by
  let e : (Fin m → V n) ≃
      (Σ w : Fin m → V d, ∀ i : Fin m, {y : V n // L y = w i}) :=
    { toFun := fun v => ⟨L ∘ v, fun i => ⟨v i, rfl⟩⟩
      invFun := fun a i => (a.2 i).val
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨w, y⟩
        have h : L ∘ (fun i => (y i).val) = w := funext fun i => (y i).property
        refine Sigma.ext h ?_
        apply Function.hfunext
        · rfl
        · intro i j hij
          cases hij
          change HEq (⟨(y i).val, rfl⟩ : {z : V n // L z = L (y i).val}) (y i)
          have hpq (z : V n) : L z = L (y i).val ↔ L z = w i := by
            rw [(y i).property]
          exact (Subtype.heq_iff_coe_eq hpq).mpr rfl }
  let g (w : Fin m → V d) : ℝ := if LinearIndependent F w then 1 else 0
  have hsum :
      (∑ v : Fin m → V n, (∏ i, p (v i)) * g (L ∘ v)) =
        ∑ w : Fin m → V d, ∑ ys : ∀ i, {y : V n // L y = w i},
          (∏ i, p (ys i).val) * g w := by
    simpa only [Fintype.sum_sigma, e, Equiv.coe_fn_mk] using
      e.sum_comp (fun a => (∏ i, p (a.2 i).val) * g a.1)
  change (∑ v : Fin m → V n, (∏ i, p (v i)) * g (L ∘ v)) = _
  rw [hsum]
  unfold probIndep
  refine sum_congr rfl fun w _ => ?_
  rw [← sum_mul, ← Fintype.prod_sum
    (fun (i : Fin m) (y : {y : V n // L y = w i}) => p y.val)]
  change (∏ i, fiberWeight L p (w i)) * g w = (∏ i, projectedWeight L p (w i)) * g w
  by_cases hw : LinearIndependent F w
  · congr 1
    exact prod_congr rfl fun i _ => (if_neg (hw.ne_zero i)).symm
  · simp [g, hw]

private theorem condition_first (n m : ℕ) (p : V n → ℝ) :
    probIndep n (m + 1) p =
      ∑ x ∈ (univ : Finset (V n)).erase 0, p x *
        (∑ v : Fin m → V n, (∏ i, p (v i)) *
          (if LinearIndependent F (Fin.cons x v) then 1 else 0)) := by
  let g (v : Fin (m + 1) → V n) : ℝ :=
    (∏ i, p (v i)) * (if LinearIndependent F v then 1 else 0)
  have hsum : (∑ v, g v) = ∑ x : V n, ∑ v : Fin m → V n, g (Fin.cons x v) := by
    simpa only [Fintype.sum_prod_type, Fin.consEquiv, Equiv.coe_fn_mk] using
      ((Fin.consEquiv (fun _ : Fin (m + 1) => V n)).sum_comp g).symm
  change (∑ v, g v) = _
  rw [hsum, ← sum_erase_add _ _ (mem_univ (0 : V n))]
  have hz (v : Fin m → V n) : ¬ LinearIndependent F (Fin.cons (0 : V n) v) := by
    intro h
    exact h.ne_zero 0 (Fin.cons_zero ..)
  simp only [g, hz, if_false, mul_zero, sum_const_zero, add_zero, Fin.prod_univ_succ,
    Fin.cons_zero, Fin.cons_succ, mul_assoc, mul_sum]

private theorem tangent_bound (r : ℕ) (s : ℝ) (hs : 0 ≤ s)
    (hthreshold : ((r : ℝ) + 1) * s ≤ 1) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      t * (1 - t) ^ r ≤ s * (1 - s) ^ r + a * (t - s) := by
  cases r with
  | zero =>
    refine ⟨1, by norm_num, fun t _ _ => ?_⟩
    simp
  | succ r =>
    have hs1 : s ≤ 1 := by
      have hr : 0 ≤ (r : ℝ) := by positivity
      push_cast at hthreshold
      nlinarith
    let f (t : ℝ) := t * (1 - t) ^ (r + 1)
    let df (t : ℝ) := (1 - t) ^ r * (1 - ((r : ℝ) + 2) * t)
    have hdf (t : ℝ) : HasDerivAt f (df t) t := by
      unfold f df
      convert (hasDerivAt_id t).mul (((hasDerivAt_const t (1 : ℝ)).sub
        (hasDerivAt_id t)).pow (r + 1)) using 1 <;>
        first | rfl | (simp [id, Nat.cast_add, pow_succ]; ring)
    have hc : Continuous f := continuous_iff_continuousAt.mpr (fun t => (hdf t).continuousAt)
    have hdnon : 0 ≤ df s := by
      apply mul_nonneg (pow_nonneg (sub_nonneg.mpr hs1) _) _
      push_cast at hthreshold
      linarith
    refine ⟨df s, hdnon, fun t ht0 ht1 => ?_⟩
    change f t ≤ f s + df s * (t-s)
    rcases lt_trichotomy t s with h | rfl | h
    · obtain ⟨c, hc', he⟩ := exists_hasDerivAt_eq_slope f df h hc.continuousOn
        (fun t _ => hdf t)
      have hcoef : 0 ≤ 1 - ((r : ℝ) + 2) * s := by
        push_cast at hthreshold
        linarith
      have hcc := hc'.2.le
      have hle : df s ≤ df c := by
        unfold df
        apply mul_le_mul
        · exact pow_le_pow_left₀ (by linarith) (by linarith) _
        · nlinarith only [hcc, show 0 ≤ (r : ℝ) by positivity]
        · exact hcoef
        · exact pow_nonneg (by linarith) _
      have he' := (eq_div_iff (sub_ne_zero.mpr h.ne')).mp he
      have hmul := mul_le_mul_of_nonneg_right hle (sub_nonneg.mpr h.le)
      linarith
    · simp
    · obtain ⟨c, hc', he⟩ := exists_hasDerivAt_eq_slope f df h hc.continuousOn
        (fun t _ => hdf t)
      have hcc := hc'.1.le
      have hc1 : c ≤ 1 := hc'.2.le.trans ht1
      have hle : df c ≤ df s := by
        by_cases hcoef : 0 ≤ 1 - ((r : ℝ) + 2) * c
        · unfold df
          apply mul_le_mul
          · exact pow_le_pow_left₀ (by linarith) (by linarith) _
          · nlinarith only [hcc, show 0 ≤ (r : ℝ) by positivity]
          · exact hcoef
          · exact pow_nonneg (by linarith) _
        · exact (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (by linarith) _)
            (le_of_not_ge hcoef)).trans hdnon
      have he' := (eq_div_iff (sub_ne_zero.mpr h.ne')).mp he
      have hmul := mul_le_mul_of_nonneg_right hle (sub_nonneg.mpr h.le)
      linarith

private theorem uniform_nonneg (n : ℕ) (x : V n) : 0 ≤ uniformNonzero n x := by
  unfold uniformNonzero
  split
  · rfl
  · have h : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    positivity

private theorem nonzero_card (n : ℕ) :
    ((univ : Finset (V n)).erase 0).card = 2 ^ n - 1 := by
  simp [card_erase_of_mem, ZMod.card]

private theorem nonzero_card_real (n : ℕ) :
    (((univ : Finset (V n)).erase 0).card : ℝ) = (2 : ℝ) ^ n - 1 := by
  rw [nonzero_card, Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow]
  norm_num

private theorem uniform_projection (n : ℕ) {x : V (n + 1)} (hx : x ≠ 0)
    {L : V (n + 1) →ₗ[F] V n} (hsurj : Surjective L) (hker : LinearMap.ker L = F ∙ x) :
    projectedWeight L (uniformNonzero (n + 1)) =
      fun z => (1 - 1 / ((2 : ℝ) ^ (n + 1) - 1)) * uniformNonzero n z := by
  funext z
  by_cases hz : z = 0
  · simp [hz, projectedWeight, uniformNonzero]
  · obtain ⟨y, hy⟩ := hsurj z
    have hx0 := (kernel_values hker x).mpr (Or.inr rfl)
    have hy0 : y ≠ 0 := by rintro rfl; exact hz (by simpa using hy.symm)
    have hyx0 : y + x ≠ 0 := by
      intro h
      have h' := congrArg L h
      exact hz (by simpa [hy, hx0] using h')
    have hn : 0 < n := by
      by_contra! hn
      have hn0 : n = 0 := by omega
      subst n
      exact hz (Subsingleton.elim _ _)
    have hpow : (1 : ℝ) < (2 : ℝ) ^ n := one_lt_pow₀ (by norm_num) hn.ne'
    have hden : (2 : ℝ) ^ n - 1 ≠ 0 := by linarith
    have hden' : (2 : ℝ) ^ n * 2 - 1 ≠ 0 := by linarith
    rw [projectedWeight, if_neg hz, ← hy, fiber_pair hx hker]
    simp only [uniformNonzero, hy0, hyx0, hy, hz, if_false, pow_succ]
    field_simp
    ring

private theorem uniform_step (n m : ℕ) :
    probIndep (n + 1) (m + 1) (uniformNonzero (n + 1)) =
      let N := (2 : ℝ) ^ (n + 1) - 1
      let s := 1 / N
      N * (s * (1 - s) ^ m * probIndep n m (uniformNonzero n)) := by
  let N := (2 : ℝ) ^ (n + 1) - 1
  let s := 1 / N
  change probIndep (n + 1) (m + 1) (uniformNonzero (n + 1)) = N * (s * (1-s)^m * _)
  rw [condition_first]
  calc
    _ = ∑ _x ∈ (univ : Finset (V (n+1))).erase 0,
        s * ((1-s)^m * probIndep n m (uniformNonzero n)) := by
      refine sum_congr rfl fun x hx' => ?_
      have hx := (mem_erase.mp hx').1
      obtain ⟨L, hL, hker⟩ := selectionProjection n hx
      simp_rw [independence_projection hx hker]
      rw [tuple_pushforward, uniform_projection n hx hL hker, value_scale]
      simp [uniformNonzero, hx, s, N]
    _ = _ := by rw [sum_const, nsmul_eq_mul, nonzero_card_real]; ring

private theorem uniform_maximizes (m : ℕ) :
    ∀ n : ℕ, m ≤ n → ∀ p : V n → ℝ, (∀ x, 0 ≤ p x) → ∑ x, p x = 1 →
      probIndep n m p ≤ probIndep n m (uniformNonzero n) := by
  induction m with
  | zero =>
    intro n _ p _ _
    simp [probIndep]
  | succ m ih =>
    intro n hmn p hp hsum
    cases n with
    | zero => omega
    | succ n =>
      have hmn' : m ≤ n := by omega
      let N := (2 : ℝ) ^ (n + 1) - 1
      let s := 1 / N
      let S := (univ : Finset (V (n + 1))).erase 0
      have hN : 0 < N := sub_pos.mpr (one_lt_pow₀ (by norm_num) (by omega))
      have hNs : N * s = 1 := by
        dsimp [s]
        rw [one_div, mul_inv_cancel₀ hN.ne']
      have hcard : (S.card : ℝ) = N := nonzero_card_real (n+1)
      have hp1 (x : V (n+1)) : p x ≤ 1 :=
        (single_le_sum (fun y _ => hp y) (mem_univ x)).trans_eq hsum
      have hsumS : (∑ x ∈ S, p x) ≤ 1 :=
        (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun y _ _ => hp y)).trans_eq hsum
      have hs : 0 ≤ s := div_nonneg (by norm_num) hN.le
      have hthr : ((m : ℝ) + 1) * s ≤ 1 := by
        dsimp [s]
        rw [mul_one_div, div_le_iff₀ hN, one_mul]
        have hle : m + 1 ≤ 2 ^ (n+1) - 1 := by
          have := (n+1).lt_two_pow_self
          omega
        rw [← Nat.cast_add_one, ← hcard, nonzero_card]
        exact_mod_cast hle
      obtain ⟨a, ha, ht⟩ := tangent_bound m s hs hthr
      have hconc : (∑ x ∈ S, p x * (1 - p x) ^ m) ≤ N * (s * (1 - s) ^ m) := by
        calc
          _ ≤ ∑ x ∈ S, (s * (1 - s) ^ m + a * (p x - s)) :=
            sum_le_sum fun x _ => ht (p x) (hp x) (hp1 x)
          _ = N * (s * (1 - s) ^ m) + a * ((∑ x ∈ S, p x) - 1) := by
            have hc : (∑ _x ∈ S, s * (1 - s) ^ m) = N * (s * (1 - s) ^ m) := by
              rw [sum_const, nsmul_eq_mul, hcard]
            have hl : (∑ x ∈ S, a * (p x - s)) = a * ((∑ x ∈ S, p x) - 1) := by
              rw [← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul, hcard, hNs]
            rw [sum_add_distrib, hc, hl]
          _ ≤ _ := by
            have h := mul_nonpos_of_nonneg_of_nonpos ha (sub_nonpos.mpr hsumS)
            linarith
      let B := probIndep n m (uniformNonzero n)
      have hB : 0 ≤ B := value_nonneg _ (uniform_nonneg n)
      calc
        probIndep (n + 1) (m + 1) p ≤ ∑ x ∈ S, p x * (1 - p x) ^ m * B := by
          rw [condition_first]
          refine sum_le_sum fun x hx' => ?_
          have hx := (mem_erase.mp hx').1
          obtain ⟨L, _hL, hker⟩ := selectionProjection n hx
          simp_rw [independence_projection hx hker]
          rw [tuple_pushforward]
          let q := projectedWeight L p
          have hq (z : V n) : 0 ≤ q z := by
            unfold q projectedWeight
            split
            · rfl
            · exact fiber_nonneg L p hp z
          have hb := bound_nonnormalized (ih n hmn') q hq
          have hmass : ∑ z, q z ≤ 1 - p x := by
            rw [projected_total hx hker p hsum]
            linarith [hp 0]
          have hpow := pow_le_pow_left₀ (sum_nonneg fun z _ => hq z) hmass m
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (hb.trans (mul_le_mul_of_nonneg_right hpow hB)) (hp x)
        _ = (∑ x ∈ S, p x * (1 - p x) ^ m) * B := by rw [sum_mul]
        _ ≤ (N * (s * (1 - s) ^ m)) * B := mul_le_mul_of_nonneg_right hconc hB
        _ = probIndep (n + 1) (m + 1) (uniformNonzero (n + 1)) := by
          rw [uniform_step]
          ring

theorem OMA.solution : type_of% @OMA.S_mo_380970.main := by
  intro n m _ hmn p hp hsum
  exact uniform_maximizes m n hmn p hp hsum
