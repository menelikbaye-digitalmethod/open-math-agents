import OMAStatements.S_mo_331651
import Mathlib

-- Problem: MathOverflow 331651 (Is the unitary group U(H) paracompact in the SOT?)
-- Credit: @scott-cmd11
-- Proof: Embed ℕ^ℝ as a closed subspace of U(ℓ²(ℝ × ℕ, ℂ)) via fiberwise swaps,
-- and apply Stone's (1948) theorem that ℕ^ℝ is not normal.

namespace OMA.P_mo_331651

open Topology Set Filter

private abbrev Idx := ℝ × ℕ
private noncomputable abbrev Hilb := lp (fun _ : Idx => ℂ) 2

/-! ### Part 1: Stone's theorem (1948): `ℝ → ℕ` is not normal -/

private def A0 : Set (ℝ → ℕ) :=
  {f | ∀ x y : ℝ, f x = f y → f x ≠ 0 → x = y}

private def A1 : Set (ℝ → ℕ) :=
  {f | ∀ x y : ℝ, f x = f y → f x ≠ 1 → x = y}

private lemma isOpen_eval_eq (x : ℝ) (n : ℕ) : IsOpen {g : ℝ → ℕ | g x = n} :=
  (isOpen_discrete ({n} : Set ℕ)).preimage (continuous_apply (A := fun _ : ℝ => ℕ) x)

private lemma isClosed_A0 : IsClosed A0 := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro f hf
  simp only [mem_compl_iff, A0, mem_setOf_eq, not_forall] at hf
  obtain ⟨x, y, hxy, hne0, hne⟩ := hf
  have hopen : IsOpen {g : ℝ → ℕ | g x = f x ∧ g y = f y} :=
    (isOpen_eval_eq x (f x)).inter (isOpen_eval_eq y (f y))
  refine Filter.mem_of_superset (hopen.mem_nhds ⟨rfl, rfl⟩) ?_
  intro g ⟨hgx, hgy⟩ hgA0
  exact hne (hgA0 x y (by rw [hgx, hgy, hxy]) (by rw [hgx]; exact hne0))

private lemma isClosed_A1 : IsClosed A1 := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro f hf
  simp only [mem_compl_iff, A1, mem_setOf_eq, not_forall] at hf
  obtain ⟨x, y, hxy, hne1, hne⟩ := hf
  have hopen : IsOpen {g : ℝ → ℕ | g x = f x ∧ g y = f y} :=
    (isOpen_eval_eq x (f x)).inter (isOpen_eval_eq y (f y))
  refine Filter.mem_of_superset (hopen.mem_nhds ⟨rfl, rfl⟩) ?_
  intro g ⟨hgx, hgy⟩ hgA1
  exact hne (hgA1 x y (by rw [hgx, hgy, hxy]) (by rw [hgx]; exact hne1))

private lemma disjoint_A0_A1 : Disjoint A0 A1 := by
  rw [Set.disjoint_left]
  intro f hf0 hf1
  have hinj : Function.Injective f := by
    intro x y hxy
    by_cases h0 : f x = 0
    · exact hf1 x y hxy (by omega)
    · exact hf0 x y hxy h0
  have hcount : Countable ℝ := Function.Injective.countable hinj
  exact not_countable hcount

private lemma open_pi_nat_basis {U : Set (ℝ → ℕ)} (hU : IsOpen U) {f : ℝ → ℕ} (hf : f ∈ U) :
    ∃ S : Finset ℝ, ∀ g : ℝ → ℕ, (∀ r ∈ S, g r = f r) → g ∈ U := by
  rw [isOpen_pi_iff] at hU
  obtain ⟨I, u, hu, hsub⟩ := hU f hf
  refine ⟨I, fun g hg => hsub fun r hr => ?_⟩
  rw [hg r hr]
  exact (hu r hr).2

private lemma not_separable_A0_A1 :
    ¬ ∃ U0 U1 : Set (ℝ → ℕ), IsOpen U0 ∧ IsOpen U1 ∧ A0 ⊆ U0 ∧ A1 ⊆ U1 ∧ Disjoint U0 U1 := by
  classical
  rintro ⟨U0, U1, hU0, hU1, hA0, hA1, hdisj⟩
  -- Build increasing sequence of finite sets `T k` and injective assignments `φ k : ℝ → ℕ`
  -- taking values `≥ 2` on `T k` (and `0` outside `T k`), together with `S k` witnessing `U0`.
  -- Package state as `(T : Finset ℝ, φ : ℝ → ℕ, nextVal : ℕ)` with invariants:
  --   1) ∀ r ∈ T, 2 ≤ φ r ∧ φ r < nextVal
  --   2) ∀ r ∉ T, φ r = 0
  --   3) ∀ x ∈ T, ∀ y ∈ T, φ x = φ y → x = y
  let State := {st : Finset ℝ × (ℝ → ℕ) × ℕ //
    (∀ r ∈ st.1, 2 ≤ st.2.1 r ∧ st.2.1 r < st.2.2) ∧
    (∀ r ∉ st.1, st.2.1 r = 0) ∧
    (∀ x ∈ st.1, ∀ y ∈ st.1, st.2.1 x = st.2.1 y → x = y)}
  have hmemA0 : ∀ st : State, st.1.2.1 ∈ A0 := by
    intro st x y hxy hne0
    have hx : x ∈ st.1.1 := by by_contra h; exact hne0 (st.2.2.1 x h)
    have hy : y ∈ st.1.1 := by by_contra h; exact hne0 (by rw [hxy]; exact st.2.2.1 y h)
    exact st.2.2.2 x hx y hy hxy
  -- For any state, choose a finite set S_st such that agreement with st.φ on S_st implies ∈ U0
  have hgetS : ∀ st : State, ∃ S : Finset ℝ, ∀ g : ℝ → ℕ, (∀ r ∈ S, g r = st.1.2.1 r) → g ∈ U0 :=
    fun st => open_pi_nat_basis hU0 (hA0 (hmemA0 st))
  choose getS hgetS_spec using hgetS
  -- Extend a state by assigning fresh distinct values ≥ nextVal to `S \ T`
  have hextend : ∀ st : State, ∃ st' : State,
      st.1.1 ⊆ st'.1.1 ∧ getS st ⊆ st'.1.1 ∧
      (∀ r ∈ st.1.1, st'.1.2.1 r = st.1.2.1 r) := by
    intro st
    let D := getS st \ st.1.1
    let e := D.equivFin
    let φ' : ℝ → ℕ := fun r =>
      if h : r ∈ st.1.1 then st.1.2.1 r
      else if hD : r ∈ D then max 2 st.1.2.2 + (e ⟨r, hD⟩).val
      else 0
    refine ⟨⟨⟨st.1.1 ∪ getS st, φ', max 2 st.1.2.2 + D.card⟩, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · intro r hr
      by_cases h1 : r ∈ st.1.1
      · simp only [φ', h1, ↓reduceDIte]
        have := st.2.1 r h1
        omega
      · have hD : r ∈ D := Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp hr).resolve_left h1, h1⟩
        simp only [φ', h1, hD, ↓reduceDIte]
        have := (e ⟨r, hD⟩).isLt
        omega
    · intro r hr
      have h1 : r ∉ st.1.1 := fun h => hr (Finset.mem_union_left _ h)
      have hD : r ∉ D := fun h => hr (Finset.mem_union_right _ (Finset.mem_sdiff.mp h).1)
      simp only [φ', h1, hD, ↓reduceDIte]
    · intro x hx y hy hxy
      by_cases hx1 : x ∈ st.1.1 <;> by_cases hy1 : y ∈ st.1.1
      · simp only [φ', hx1, hy1, ↓reduceDIte] at hxy
        exact st.2.2.2 x hx1 y hy1 hxy
      · have hyD : y ∈ D := Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp hy).resolve_left hy1, hy1⟩
        simp only [φ', hx1, hy1, hyD, ↓reduceDIte] at hxy
        have := (st.2.1 x hx1).2
        omega
      · have hxD : x ∈ D := Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp hx).resolve_left hx1, hx1⟩
        simp only [φ', hx1, hy1, hxD, ↓reduceDIte] at hxy
        have := (st.2.1 y hy1).2
        omega
      · have hxD : x ∈ D := Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp hx).resolve_left hx1, hx1⟩
        have hyD : y ∈ D := Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp hy).resolve_left hy1, hy1⟩
        simp only [φ', hx1, hy1, hxD, hyD, ↓reduceDIte] at hxy
        have hfin : e ⟨x, hxD⟩ = e ⟨y, hyD⟩ := Fin.ext (by omega)
        exact congrArg Subtype.val (e.injective hfin)
    · exact Finset.subset_union_left
    · exact Finset.subset_union_right
    · intro r hr; simp only [φ', hr, ↓reduceDIte]
  choose nextState hnext_sub hnext_S hnext_agree using hextend
  let st0 : State := ⟨⟨∅, fun _ => 0, 2⟩, by simp, by simp, by simp⟩
  let seq : ℕ → State := fun k => nextState^[k] st0
  have hseq_mono : ∀ {a b : ℕ}, a ≤ b → (seq a).1.1 ⊆ (seq b).1.1 := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => exact Finset.Subset.rfl
    | succ b _ ih =>
      exact ih.trans (by simpa [seq, Function.iterate_succ_apply'] using hnext_sub (seq b))
  have hseq_agree : ∀ {a b : ℕ}, a ≤ b → ∀ r ∈ (seq a).1.1, (seq b).1.2.1 r = (seq a).1.2.1 r := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => intro _ _; rfl
    | succ b hab ih =>
      intro r hr
      have h1 : (seq (b + 1)).1.2.1 r = (seq b).1.2.1 r := by
        simpa [seq, Function.iterate_succ_apply'] using hnext_agree (seq b) r (hseq_mono hab hr)
      rw [h1, ih r hr]
  -- Define `g ∈ A1` as the union of all `seq k` on `⋃ k, T k`, and `1` outside!
  let Tinf : Set ℝ := ⋃ k : ℕ, ((seq k).1.1 : Set ℝ)
  let g : ℝ → ℕ := fun r =>
    if h : ∃ k : ℕ, r ∈ (seq k).1.1 then (seq (Nat.find h)).1.2.1 r else 1
  have hg_eq : ∀ (k : ℕ) (r : ℝ), r ∈ (seq k).1.1 → g r = (seq k).1.2.1 r := by
    intro k r hr
    have hex : ∃ m : ℕ, r ∈ (seq m).1.1 := ⟨k, hr⟩
    simp only [g, hex, ↓reduceDIte]
    have hle : Nat.find hex ≤ k := Nat.find_min' hex hr
    exact (hseq_agree hle r (Nat.find_spec hex)).symm
  have hg_mem_A1 : g ∈ A1 := by
    intro x y hxy hne1
    have hx : ∃ k : ℕ, x ∈ (seq k).1.1 := by
      by_contra h; simp only [g, h, ↓reduceDIte] at hne1; exact hne1 rfl
    have hy : ∃ k : ℕ, y ∈ (seq k).1.1 := by
      by_contra h; rw [hxy] at hne1; simp only [g, h, ↓reduceDIte] at hne1; exact hne1 rfl
    obtain ⟨kx, hkx⟩ := hx
    obtain ⟨ky, hky⟩ := hy
    let K := max kx ky
    have hkxK : x ∈ (seq K).1.1 := hseq_mono (le_max_left _ _) hkx
    have hkyK : y ∈ (seq K).1.1 := hseq_mono (le_max_right _ _) hky
    rw [hg_eq K x hkxK, hg_eq K y hkyK] at hxy
    exact (seq K).2.2.2 x hkxK y hkyK hxy
  obtain ⟨W, hW⟩ := open_pi_nat_basis hU1 (hA1 hg_mem_A1)
  -- Since `W` is finite, there exists `K` such that `∀ r ∈ W, (∃ m, r ∈ (seq m).1.1) → r ∈ (seq K).1.1`
  have hK_ex : ∃ K : ℕ, ∀ r ∈ W, (∃ m : ℕ, r ∈ (seq m).1.1) → r ∈ (seq K).1.1 := by
    let idx : ℝ → ℕ := fun r => if h : ∃ m : ℕ, r ∈ (seq m).1.1 then Nat.find h else 0
    refine ⟨W.sup idx, fun r hr hex => ?_⟩
    have hle : Nat.find hex ≤ W.sup idx := by
      have : idx r ≤ W.sup idx := Finset.le_sup hr
      simpa [idx, hex] using this
    exact hseq_mono hle (Nat.find_spec hex)
  obtain ⟨K, hK⟩ := hK_ex
  -- Now construct `h` agreeing with `(seq K).1.2.1` on `getS (seq K)` and with `g` on `W`!
  let h : ℝ → ℕ := fun r => if r ∈ getS (seq K) then (seq K).1.2.1 r else g r
  have hh0 : h ∈ U0 := hgetS_spec (seq K) h (fun r hr => by simp [h, hr])
  have hh1 : h ∈ U1 := hW h fun r hr => by
    by_cases hS : r ∈ getS (seq K)
    · simp only [h, hS, ↓reduceIte]
      have hrK1 : r ∈ (seq (K + 1)).1.1 := by
        simpa [seq, Function.iterate_succ_apply'] using hnext_S (seq K) hS
      have hrK : r ∈ (seq K).1.1 := hK r hr ⟨K + 1, hrK1⟩
      exact (hg_eq K r hrK).symm
    · simp [h, hS]
  exact Set.disjoint_left.mp hdisj hh0 hh1

/-! ### Part 2: Closed embedding of `ℝ → ℕ` into `U(ℓ²(ℝ × ℕ, ℂ))` with SOT -/

private def swapFiber (f : ℝ → ℕ) : Idx ≃ Idx where
  toFun p := if p.2 = 0 then (p.1, f p.1) else if p.2 = f p.1 then (p.1, 0) else p
  invFun p := if p.2 = 0 then (p.1, f p.1) else if p.2 = f p.1 then (p.1, 0) else p
  left_inv p := by
    rcases p with ⟨r, m⟩
    dsimp only
    split_ifs <;> simp_all
  right_inv p := by
    rcases p with ⟨r, m⟩
    dsimp only
    split_ifs <;> simp_all

private lemma memℓp_comp_equiv (σ : Idx ≃ Idx) (x : Hilb) :
    Memℓp (fun p => x (σ p)) 2 := by
  have hx : Memℓp x 2 := lp.memℓp x
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)] at hx ⊢
  exact σ.summable_iff.mpr hx

private noncomputable def permLinearMap (σ : Idx ≃ Idx) : Hilb →ₗ[ℂ] Hilb where
  toFun x := ⟨fun p => x (σ p), memℓp_comp_equiv σ x⟩
  map_add' x y := by ext p; rfl
  map_smul' c x := by ext p; rfl

private lemma norm_permLinearMap (σ : Idx ≃ Idx) (x : Hilb) :
    ‖permLinearMap σ x‖ = ‖x‖ := by
  rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal),
      lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
  congr 1
  exact σ.tsum_eq fun p => ‖x p‖ ^ (2 : ENNReal).toReal

private noncomputable def U (f : ℝ → ℕ) : Hilb ≃ₗᵢ[ℂ] Hilb where
  toLinearEquiv :=
    { toLinearMap := permLinearMap (swapFiber f)
      invFun := permLinearMap (swapFiber f)
      left_inv := fun x => by
        ext p
        exact congrArg (fun q => x q) ((swapFiber f).left_inv p)
      right_inv := fun x => by
        ext p
        exact congrArg (fun q => x q) ((swapFiber f).right_inv p) }
  norm_map' := norm_permLinearMap (swapFiber f)

private lemma U_apply_apply (f : ℝ → ℕ) (x : Hilb) (p : Idx) :
    U f x p = x (swapFiber f p) := rfl

private noncomputable def e (p : Idx) : Hilb := lp.single 2 p (1 : ℂ)

private lemma U_e (f : ℝ → ℕ) (p : Idx) : U f (e p) = e (swapFiber f p) := by
  ext q
  simp only [U_apply_apply, e, lp.single_apply, Pi.single_apply]
  have hiff : swapFiber f q = p ↔ q = swapFiber f p := by
    constructor
    · intro h; rw [← h]; exact ((swapFiber f).left_inv q).symm
    · intro h; rw [h]; exact (swapFiber f).right_inv p
  by_cases h : swapFiber f q = p
  · rw [if_pos h, if_pos (hiff.mp h)]
  · rw [if_neg h, if_neg (mt hiff.mpr h)]

private lemma norm_e_sub_e_ge_one {p q : Idx} (hpq : p ≠ q) :
    (1 : ℝ) ≤ ‖e p - e q‖ := by
  have hle := lp.norm_apply_le_norm (show (2 : ENNReal) ≠ 0 by norm_num) (e p - e q) p
  have heval : (e p - e q) p = 1 := by
    simp [e, lp.single_apply, hpq.symm]
  rw [heval, norm_one] at hle
  exact hle

private lemma continuous_U_apply (x : Hilb) : Continuous (fun f : ℝ → ℕ => U f x) := by
  rw [continuous_iff_continuousAt]
  intro f
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  -- Approximate `x` by a finite sum of `lp.single`s!
  have hx : Memℓp x 2 := lp.memℓp x
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)] at hx
  have htsum : Tendsto (fun s : Finset Idx => ∑ b ∈ s, ‖x b‖ ^ (2 : ENNReal).toReal)
      atTop (𝓝 (∑' b : Idx, ‖x b‖ ^ (2 : ENNReal).toReal)) := hx.hasSum
  rw [Metric.tendsto_atTop] at htsum
  obtain ⟨F, hF⟩ := htsum ((ε / 3) ^ 2) (by positivity)
  let y : Hilb := ∑ p ∈ F, lp.single 2 p (x p)
  have hy_apply : ∀ q : Idx, y q = if q ∈ F then x q else 0 := by
    intro q
    dsimp [y]
    rw [lp.coeFn_sum, Finset.sum_apply]
    by_cases hq : q ∈ F
    · rw [if_pos hq, Finset.sum_eq_single q]
      · simp [lp.single_apply]
      · intro p _ hpq; simp [lp.single_apply, Ne.symm hpq]
      · intro h; exact absurd hq h
    · rw [if_neg hq]
      apply Finset.sum_eq_zero
      intro p hp
      have hpq : p ≠ q := fun h => hq (h ▸ hp)
      simp [lp.single_apply, Ne.symm hpq]
  have hxy_norm : ‖x - y‖ ≤ ε / 3 := by
    rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
    have h2 : (2 : ENNReal).toReal = 2 := by norm_num
    rw [h2]
    have hdiff_tsum : ∑' q : Idx, ‖(x - y) q‖ ^ (2 : ℝ) =
        (∑' q : Idx, ‖x q‖ ^ (2 : ℝ)) - ∑ q ∈ F, ‖x q‖ ^ (2 : ℝ) := by
      have hterm : ∀ q : Idx, ‖(x - y) q‖ ^ (2 : ℝ) = if q ∈ F then 0 else ‖x q‖ ^ (2 : ℝ) := by
        intro q
        simp only [lp.coeFn_sub, Pi.sub_apply, hy_apply]
        split_ifs <;> simp
      simp_rw [hterm]
      have hsum_ind : ∑' q : Idx, (if q ∈ F then ‖x q‖ ^ (2 : ℝ) else 0) =
          ∑ q ∈ F, ‖x q‖ ^ (2 : ℝ) := by
        rw [tsum_eq_sum (s := F) (fun q hq => by simp [hq])]
        exact Finset.sum_congr rfl fun q hq => by simp [hq]
      have hsplit : ∑' q : Idx, ‖x q‖ ^ (2 : ℝ) =
          (∑' q : Idx, (if q ∈ F then ‖x q‖ ^ (2 : ℝ) else 0)) +
          (∑' q : Idx, (if q ∈ F then 0 else ‖x q‖ ^ (2 : ℝ))) := by
        rw [← Summable.tsum_add]
        · refine tsum_congr fun q => by split_ifs <;> ring
        · exact summable_of_ne_finset_zero (s := F) fun q hq => by simp [hq]
        · rw [h2] at hx
          exact hx.of_nonneg_of_le (fun q => by split_ifs <;> positivity)
            (fun q => by split_ifs <;> [positivity; exact le_rfl])
      linarith
    rw [hdiff_tsum]
    have hlt : (∑' q : Idx, ‖x q‖ ^ (2 : ℝ)) - ∑ q ∈ F, ‖x q‖ ^ (2 : ℝ) < (ε / 3) ^ 2 := by
      have hF' := hF F Finset.Subset.rfl
      rw [h2, Real.dist_eq, abs_lt] at hF'
      linarith
    have hnonneg : 0 ≤ (∑' q : Idx, ‖x q‖ ^ (2 : ℝ)) - ∑ q ∈ F, ‖x q‖ ^ (2 : ℝ) := by
      rw [← hdiff_tsum]; exact tsum_nonneg fun _ => by positivity
    calc ((∑' q : Idx, ‖x q‖ ^ (2 : ℝ)) - ∑ q ∈ F, ‖x q‖ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2)
        ≤ ((ε / 3) ^ 2) ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow hnonneg (le_of_lt hlt) (by norm_num)
      _ = ε / 3 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
  -- Open neighborhood of `f`: agree with `f` on `F.image Prod.fst`!
  let S : Finset ℝ := F.image Prod.fst
  have hopen : IsOpen {g : ℝ → ℕ | ∀ r ∈ S, g r = f r} := by
    have : {g : ℝ → ℕ | ∀ r ∈ S, g r = f r} = ⋂ r ∈ S, {g : ℝ → ℕ | g r = f r} := by
      ext g; simp
    rw [this]
    exact isOpen_biInter_finset fun r _ => isOpen_eval_eq r (f r)
  refine Filter.mem_of_superset (hopen.mem_nhds fun _ _ => rfl) ?_
  intro g hg
  have hUy : U g y = U f y := by
    ext q
    rw [U_apply_apply, U_apply_apply, hy_apply, hy_apply]
    by_cases hq : q.1 ∈ S
    · have hgf : g q.1 = f q.1 := hg q.1 hq
      have hsw : swapFiber g q = swapFiber f q := by simp [swapFiber, hgf]
      rw [hsw]
    · have h1 : swapFiber g q ∉ F := fun hm => hq (Finset.mem_image.mpr ⟨swapFiber g q, hm, by
        simp [swapFiber]; split_ifs <;> rfl⟩)
      have h2 : swapFiber f q ∉ F := fun hm => hq (Finset.mem_image.mpr ⟨swapFiber f q, hm, by
        simp [swapFiber]; split_ifs <;> rfl⟩)
      simp [h1, h2]
  change dist (U g x) (U f x) < ε
  rw [dist_eq_norm]
  have hdecomp : U g x - U f x = U g (x - y) - U f (x - y) := by
    rw [map_sub, map_sub, hUy]; abel
  rw [hdecomp]
  calc ‖U g (x - y) - U f (x - y)‖
      ≤ ‖U g (x - y)‖ + ‖U f (x - y)‖ := norm_sub_le _ _
    _ = ‖x - y‖ + ‖x - y‖ := by rw [(U g).norm_map, (U f).norm_map]
    _ ≤ ε / 3 + ε / 3 := add_le_add hxy_norm hxy_norm
    _ < ε := by linarith

private lemma eq_of_eq_on_e {V W : Hilb ≃ₗᵢ[ℂ] Hilb} (h : ∀ p : Idx, V (e p) = W (e p)) :
    V = W := by
  apply LinearIsometryEquiv.ext
  intro x
  -- Show `‖V x - W x‖ < ε` for all `ε > 0` by finite approximation!
  have hzero : ‖V x - W x‖ = 0 := by
    by_contra hne
    have hpos : 0 < ‖V x - W x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    set ε := ‖V x - W x‖
    have hx : Memℓp x 2 := lp.memℓp x
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)] at hx
    have htsum : Tendsto (fun s : Finset Idx => ∑ b ∈ s, ‖x b‖ ^ (2 : ENNReal).toReal)
        atTop (𝓝 (∑' b : Idx, ‖x b‖ ^ (2 : ENNReal).toReal)) := hx.hasSum
    rw [Metric.tendsto_atTop] at htsum
    obtain ⟨F, hF⟩ := htsum ((ε / 3) ^ 2) (by positivity)
    let y : Hilb := ∑ p ∈ F, x p • e p
    have hVy : V y = W y := by
      dsimp [y]
      rw [map_sum, map_sum]
      exact Finset.sum_congr rfl fun p _ => by rw [map_smul, map_smul, h p]
    have hy_apply : ∀ q : Idx, y q = if q ∈ F then x q else 0 := by
      intro q
      dsimp [y]
      rw [lp.coeFn_sum, Finset.sum_apply]
      by_cases hq : q ∈ F
      · rw [if_pos hq, Finset.sum_eq_single q]
        · simp [e, lp.single_apply]
        · intro p _ hpq; simp [e, lp.single_apply, Ne.symm hpq]
        · intro h; exact absurd hq h
      · rw [if_neg hq]
        apply Finset.sum_eq_zero
        intro p hp
        have hpq : p ≠ q := fun h => hq (h ▸ hp)
        simp [e, lp.single_apply, Ne.symm hpq]
    have hxy_norm : ‖x - y‖ ≤ ε / 3 := by
      rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
      have h2 : (2 : ENNReal).toReal = 2 := by norm_num
      rw [h2]
      have hdiff_tsum : ∑' q : Idx, ‖(x - y) q‖ ^ (2 : ℝ) =
          (∑' q : Idx, ‖x q‖ ^ (2 : ℝ)) - ∑ q ∈ F, ‖x q‖ ^ (2 : ℝ) := by
        have hterm : ∀ q : Idx, ‖(x - y) q‖ ^ (2 : ℝ) = if q ∈ F then 0 else ‖x q‖ ^ (2 : ℝ) := by
          intro q
          simp only [lp.coeFn_sub, Pi.sub_apply, hy_apply]
          split_ifs <;> simp
        simp_rw [hterm]
        have hsum_ind : ∑' q : Idx, (if q ∈ F then ‖x q‖ ^ (2 : ℝ) else 0) =
            ∑ q ∈ F, ‖x q‖ ^ (2 : ℝ) := by
          rw [tsum_eq_sum (s := F) (fun q hq => by simp [hq])]
          exact Finset.sum_congr rfl fun q hq => by simp [hq]
        have hsplit : ∑' q : Idx, ‖x q‖ ^ (2 : ℝ) =
            (∑' q : Idx, (if q ∈ F then ‖x q‖ ^ (2 : ℝ) else 0)) +
            (∑' q : Idx, (if q ∈ F then 0 else ‖x q‖ ^ (2 : ℝ))) := by
          rw [← Summable.tsum_add]
          · refine tsum_congr fun q => by split_ifs <;> ring
          · exact summable_of_ne_finset_zero (s := F) fun q hq => by simp [hq]
          · rw [h2] at hx
            exact hx.of_nonneg_of_le (fun q => by split_ifs <;> positivity)
              (fun q => by split_ifs <;> [positivity; exact le_rfl])
        linarith
      rw [hdiff_tsum]
      have hlt : (∑' q : Idx, ‖x q‖ ^ (2 : ℝ)) - ∑ q ∈ F, ‖x q‖ ^ (2 : ℝ) < (ε / 3) ^ 2 := by
        have hF' := hF F Finset.Subset.rfl
        rw [h2, Real.dist_eq, abs_lt] at hF'
        linarith
      have hnonneg : 0 ≤ (∑' q : Idx, ‖x q‖ ^ (2 : ℝ)) - ∑ q ∈ F, ‖x q‖ ^ (2 : ℝ) := by
        rw [← hdiff_tsum]; exact tsum_nonneg fun _ => by positivity
      calc ((∑' q : Idx, ‖x q‖ ^ (2 : ℝ)) - ∑ q ∈ F, ‖x q‖ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2)
          ≤ ((ε / 3) ^ 2) ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow hnonneg (le_of_lt hlt) (by norm_num)
        _ = ε / 3 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          norm_num
    have hlt : ‖V x - W x‖ < ε := by
      have hdecomp : V x - W x = V (x - y) - W (x - y) := by
        rw [map_sub, map_sub, hVy]; abel
      rw [hdecomp]
      calc ‖V (x - y) - W (x - y)‖
          ≤ ‖V (x - y)‖ + ‖W (x - y)‖ := norm_sub_le _ _
        _ = ‖x - y‖ + ‖x - y‖ := by rw [V.norm_map, W.norm_map]
        _ ≤ ε / 3 + ε / 3 := add_le_add hxy_norm hxy_norm
        _ < ε := by linarith
    exact lt_irrefl _ hlt
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

private lemma isClosed_image_U {C : Set (ℝ → ℕ)} (hC : IsClosed C) :
    @IsClosed (Hilb ≃ₗᵢ[ℂ] Hilb)
      (TopologicalSpace.induced (fun V : Hilb ≃ₗᵢ[ℂ] Hilb => fun x : Hilb => V x) inferInstance)
      (U '' C) := by
  letI : TopologicalSpace (Hilb ≃ₗᵢ[ℂ] Hilb) :=
    TopologicalSpace.induced (fun V : Hilb ≃ₗᵢ[ℂ] Hilb => fun x : Hilb => V x) inferInstance
  have heval_cont : ∀ x : Hilb, Continuous (fun V : Hilb ≃ₗᵢ[ℂ] Hilb => V x) := fun x =>
    (continuous_apply x).comp continuous_induced_dom
  rw [← closure_subset_iff_isClosed]
  intro V hV
  -- For each `r : ℝ`, there is some `f ∈ C` with `‖U f (e (r, 0)) - V (e (r, 0))‖ < 1 / 2`.
  have hpick : ∀ r : ℝ, ∃ m : ℕ, ‖e (r, m) - V (e (r, 0))‖ < (1 : ℝ) / 2 := by
    intro r
    have hopen : IsOpen {W : Hilb ≃ₗᵢ[ℂ] Hilb | ‖W (e (r, 0)) - V (e (r, 0))‖ < (1 : ℝ) / 2} :=
      isOpen_lt ((heval_cont (e (r, 0))).sub continuous_const).norm continuous_const
    obtain ⟨W, hW_nbhd, f, hfC, rfl⟩ := mem_closure_iff.mp hV _ hopen (by simp)
    refine ⟨f r, ?_⟩
    change ‖U f (e (r, 0)) - V (e (r, 0))‖ < (1 : ℝ) / 2 at hW_nbhd
    have hUe : U f (e (r, 0)) = e (r, f r) := by rw [U_e]; simp [swapFiber]
    rwa [hUe] at hW_nbhd
  choose g hg using hpick
  -- Any `f` with `‖U f (e (r, 0)) - V (e (r, 0))‖ < 1/2` must satisfy `f r = g r`!
  have huniq : ∀ (f : ℝ → ℕ) (r : ℝ), ‖U f (e (r, 0)) - V (e (r, 0))‖ < (1 : ℝ) / 2 → f r = g r := by
    intro f r hlt
    by_contra hne
    have hUe : U f (e (r, 0)) = e (r, f r) := by rw [U_e]; simp [swapFiber]
    rw [hUe] at hlt
    have hge := norm_e_sub_e_ge_one (show (r, f r) ≠ (r, g r) by intro h; exact hne (congrArg Prod.snd h))
    have htri : ‖e (r, f r) - e (r, g r)‖ < 1 := by
      have : e (r, f r) - e (r, g r) = (e (r, f r) - V (e (r, 0))) - (e (r, g r) - V (e (r, 0))) := by abel
      rw [this]
      calc ‖(e (r, f r) - V (e (r, 0))) - (e (r, g r) - V (e (r, 0)))‖
          ≤ ‖e (r, f r) - V (e (r, 0))‖ + ‖e (r, g r) - V (e (r, 0))‖ := norm_sub_le _ _
        _ < 1 / 2 + 1 / 2 := add_lt_add hlt (hg r)
        _ = 1 := by norm_num
    linarith
  -- Step 1: `g ∈ C` (since `g ∈ closure C = C`)!
  have hgC : g ∈ C := by
    rw [← hC.closure_eq, mem_closure_iff]
    intro O hO hgO
    obtain ⟨S, hS⟩ := open_pi_nat_basis hO hgO
    have hopen : IsOpen {W : Hilb ≃ₗᵢ[ℂ] Hilb |
        ∀ r ∈ S, ‖W (e (r, 0)) - V (e (r, 0))‖ < (1 : ℝ) / 2} := by
      have : {W : Hilb ≃ₗᵢ[ℂ] Hilb | ∀ r ∈ S, ‖W (e (r, 0)) - V (e (r, 0))‖ < (1 : ℝ) / 2} =
          ⋂ r ∈ S, {W : Hilb ≃ₗᵢ[ℂ] Hilb | ‖W (e (r, 0)) - V (e (r, 0))‖ < (1 : ℝ) / 2} := by
        ext W; simp
      rw [this]
      exact isOpen_biInter_finset fun r _ =>
        isOpen_lt ((heval_cont (e (r, 0))).sub continuous_const).norm continuous_const
    obtain ⟨W, hW_nbhd, f, hfC, rfl⟩ := mem_closure_iff.mp hV _ hopen (by simp)
    exact ⟨f, hS f fun r hr => huniq f r (hW_nbhd r hr), hfC⟩
  -- Step 2: `V = U g`!
  have hVeq : V = U g := by
    apply eq_of_eq_on_e
    intro p
    have hzero : ‖V (e p) - U g (e p)‖ = 0 := by
      by_contra hne
      have hpos : 0 < ‖V (e p) - U g (e p)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
      set ε := ‖V (e p) - U g (e p)‖
      have hopen : IsOpen ({W : Hilb ≃ₗᵢ[ℂ] Hilb | ‖W (e (p.1, 0)) - V (e (p.1, 0))‖ < (1 : ℝ) / 2} ∩
          {W : Hilb ≃ₗᵢ[ℂ] Hilb | ‖W (e p) - V (e p)‖ < ε}) :=
        (isOpen_lt ((heval_cont (e (p.1, 0))).sub continuous_const).norm continuous_const).inter
          (isOpen_lt ((heval_cont (e p)).sub continuous_const).norm continuous_const)
      obtain ⟨W, ⟨hW1, hW2⟩, f, _, rfl⟩ := mem_closure_iff.mp hV _ hopen ⟨by simp, by simpa using hpos⟩
      change ‖U f (e p) - V (e p)‖ < ε at hW2
      have hfg : f p.1 = g p.1 := huniq f p.1 hW1
      have hUeq : U f (e p) = U g (e p) := by
        rw [U_e, U_e]; simp [swapFiber, hfg]
      rw [hUeq, norm_sub_rev] at hW2
      exact lt_irrefl _ hW2
    exact sub_eq_zero.mp (norm_eq_zero.mp hzero)
  exact ⟨g, hgC, hVeq.symm⟩

private lemma U_injective : Function.Injective U := by
  intro f g hfg
  funext r
  have h := congrArg (fun V : Hilb ≃ₗᵢ[ℂ] Hilb => V (e (r, 0))) hfg
  rw [U_e, U_e] at h
  have hf0 : swapFiber f (r, 0) = (r, f r) := by simp [swapFiber]
  have hg0 : swapFiber g (r, 0) = (r, g r) := by simp [swapFiber]
  rw [hf0, hg0] at h
  by_contra hne
  have hge := norm_e_sub_e_ge_one (show (r, f r) ≠ (r, g r) by intro heq; exact hne (congrArg Prod.snd heq))
  rw [h, sub_self, norm_zero] at hge
  linarith

end OMA.P_mo_331651

theorem OMA.solution : type_of% @OMA.S_mo_331651.main := by
  open OMA.P_mo_331651 in
  intro hall
  letI : TopologicalSpace (Hilb ≃ₗᵢ[ℂ] Hilb) :=
    TopologicalSpace.induced (fun V : Hilb ≃ₗᵢ[ℂ] Hilb => fun x : Hilb => V x) inferInstance
  have hpara : ParacompactSpace (Hilb ≃ₗᵢ[ℂ] Hilb) := hall Hilb
  have ht2 : T2Space (Hilb ≃ₗᵢ[ℂ] Hilb) := by
    rw [t2Space_iff]
    intro V W hVW
    have hex : ∃ x : Hilb, V x ≠ W x := by
      by_contra h
      push_neg at h
      exact hVW (LinearIsometryEquiv.ext h)
    obtain ⟨x, hx⟩ := hex
    obtain ⟨u, v, hu, hv, hVx, hWx, hdisj⟩ := t2_separation hx
    have hcont : Continuous (fun T : Hilb ≃ₗᵢ[ℂ] Hilb => T x) :=
      (continuous_apply x).comp continuous_induced_dom
    exact ⟨(fun T => T x) ⁻¹' u, (fun T => T x) ⁻¹' v, hu.preimage hcont, hv.preimage hcont,
      hVx, hWx, hdisj.preimage _⟩
  have hnorm : NormalSpace (Hilb ≃ₗᵢ[ℂ] Hilb) := inferInstance
  have hcontU : Continuous U := by
    rw [continuous_induced_rng]
    exact continuous_pi continuous_U_apply
  have hcl0 : IsClosed (U '' A0) := isClosed_image_U isClosed_A0
  have hcl1 : IsClosed (U '' A1) := isClosed_image_U isClosed_A1
  have hdisjU : Disjoint (U '' A0) (U '' A1) :=
    Set.disjoint_image_of_injective U_injective disjoint_A0_A1
  obtain ⟨V0, V1, hV0, hV1, hsub0, hsub1, hdisjV⟩ := normal_separation hcl0 hcl1 hdisjU
  apply not_separable_A0_A1
  refine ⟨U ⁻¹' V0, U ⁻¹' V1, hV0.preimage hcontU, hV1.preimage hcontU, ?_, ?_, hdisjV.preimage U⟩
  · intro f hf; exact hsub0 ⟨f, hf, rfl⟩
  · intro f hf; exact hsub1 ⟨f, hf, rfl⟩
