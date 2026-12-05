import OMAStatements.S_wpc_morton_silverman

-- Reduction wpc-morton-silverman.R1 of Morton-Silverman uniform boundedness conjecture
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)

/-!
Morton-Silverman uniform boundedness conjecture, step R1: unconditional `RingEquiv` conjugacy
invariance on `ℙ¹`, elimination of `Type 0` number-field quantification for `D = 1` via
`K ≃+* ℚ`, exact classification of rational preperiodic points for pure power maps `X ^ d / 1`
over `ℚ`, and the split between rational maps over `ℚ` (`D = 1`) and higher-degree number fields
(`2 ≤ D`).

What this file proves unconditionally:
1. Field-Isomorphism Conjugacy Invariance (`act_ringEquiv`, `iterate_act_ringEquiv`, and
   `preperiodic_transfer_ringEquiv`):
   Any `e : K ≃+* L` intertwines `act p q` and `act (p.map e.toRingHom) (q.map e.toRingHom)` via
   `Option.map e`, preserves coprimality and `max p.natDegree q.natDegree`, and induces a bijection
   on preperiodic subsets preserving both `.Finite` and `.ncard`.
2. Degree-One Number Field Isomorphism (`ringEquiv_rat_of_finrank_eq_one`):
   Every number field `K` with `Module.finrank ℚ K = 1` satisfies `Nonempty (K ≃+* ℚ)`, reducing
   the entire `D = 1` case from quantified `Type 0` number fields `K` to concrete `p q : ℚ[X]`.
3. Pure Power Map Preperiodic Classification (`act_X_pow_one_some`,
   `iterate_act_X_pow_one_some`, and `preperiodic_X_pow_one_rat`):
   For every `d ≥ 2`, `(act (X ^ d : ℚ[X]) 1)^[m] (some x) = some (x ^ (d ^ m))` confines all
   `ℚ`-rational preperiodic points of `X ^ d / 1` inside `{none, some 0, some 1, some (-1)}`,
   which is finite of cardinality at most `4`.

Remaining two-way degree split:
* `H1`: Rational field `ℚ` (`D = 1`, concrete `p q : ℚ[X]` with `¬ (p = X ^ d ∧ q = 1)`).
* `H2`: Higher-degree number fields (`2 ≤ D`, `[K : ℚ] ≥ 2`).
-/

open Polynomial OMA.S_wpc_morton_silverman

namespace OMA.R_wpc_morton_silverman_R1

/-- A ring isomorphism `e : K ≃+* L` intertwines the projective action `act p q` on `Option`. -/
private lemma act_ringEquiv {K L : Type} [Field K] [Field L] (e : K ≃+* L)
    (p q : K[X]) (P : Option K) :
    Option.map e (act p q P) =
      act (p.map e.toRingHom) (q.map e.toRingHom) (Option.map e P) := by
  cases P with
  | none =>
    by_cases hlt : q.natDegree < p.natDegree
    · simp [act, hlt]
    · by_cases heq : p.natDegree = q.natDegree
      · simp [act, heq, map_div₀]
      · simp [act, hlt, heq]
  | some x =>
    have hp_ev : (p.map e.toRingHom).eval (e x) = e (p.eval x) :=
      Polynomial.eval_map_apply e.toRingHom x
    have hq_ev : (q.map e.toRingHom).eval (e x) = e (q.eval x) :=
      Polynomial.eval_map_apply e.toRingHom x
    change Option.map e (act p q (some x)) =
      act (p.map e.toRingHom) (q.map e.toRingHom) (some (e x))
    rw [act, act, hp_ev, hq_ev]
    by_cases hq0 : q.eval x = 0
    · simp [hq0]
    · have hqe0 : e (q.eval x) ≠ 0 := (map_ne_zero e).mpr hq0
      simp [hq0, hqe0, map_div₀]

/-- `Option.map e` intertwines all iterates of `act p q`. -/
private lemma iterate_act_ringEquiv {K L : Type} [Field K] [Field L] (e : K ≃+* L)
    (p q : K[X]) (m : ℕ) (P : Option K) :
    Option.map e ((act p q)^[m] P) =
      (act (p.map e.toRingHom) (q.map e.toRingHom))^[m] (Option.map e P) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', act_ringEquiv, ih]

/-- Transfers preperiodic finiteness and `.ncard` upper bounds across `e : K ≃+* L`. -/
private lemma preperiodic_transfer_ringEquiv {K L : Type} [Field K] [Field L] (e : K ≃+* L)
    (p q : K[X]) {C : ℕ}
    (hL : {Q : Option L |
      IsPreperiodic (act (p.map e.toRingHom) (q.map e.toRingHom)) Q}.ncard ≤ C ∧
      {Q : Option L |
        IsPreperiodic (act (p.map e.toRingHom) (q.map e.toRingHom)) Q}.Finite) :
    {P : Option K | IsPreperiodic (act p q) P}.ncard ≤ C ∧
      {P : Option K | IsPreperiodic (act p q) P}.Finite := by
  have hinj : Function.Injective (Option.map e) := Option.map_injective e.injective
  have himg : (Option.map e) '' {P : Option K | IsPreperiodic (act p q) P} =
      {Q : Option L | IsPreperiodic (act (p.map e.toRingHom) (q.map e.toRingHom)) Q} := by
    ext Q
    constructor
    · rintro ⟨P, ⟨m, k, hk, heq⟩, rfl⟩
      refine ⟨m, k, hk, ?_⟩
      rw [← iterate_act_ringEquiv, ← iterate_act_ringEquiv, heq]
    · intro ⟨m, k, hk, heq⟩
      let P : Option K := Option.map e.symm Q
      have hPQ : Option.map e P = Q := by
        cases Q <;> simp [P]
      refine ⟨P, ⟨m, k, hk, ?_⟩, hPQ⟩
      apply hinj
      rw [iterate_act_ringEquiv, iterate_act_ringEquiv, hPQ]
      exact heq
  have hfinK : {P : Option K | IsPreperiodic (act p q) P}.Finite := by
    apply (Set.finite_image_iff hinj.injOn).mp
    rw [himg]
    exact hL.2
  have hcardK : {P : Option K | IsPreperiodic (act p q) P}.ncard ≤ C := by
    rw [← Set.ncard_image_of_injective _ hinj, himg]
    exact hL.1
  exact ⟨hcardK, hfinK⟩

/-- Every number field `K` of degree `1` over `ℚ` is ring-isomorphic to `ℚ`. -/
private lemma ringEquiv_rat_of_finrank_eq_one (K : Type) [Field K] [NumberField K]
    (hD1 : Module.finrank ℚ K = 1) : Nonempty (K ≃+* ℚ) := by
  let f : ℚ →ₗ[ℚ] K := Algebra.linearMap ℚ K
  have hinj : Function.Injective f := (algebraMap ℚ K).injective
  have hrange_finrank : Module.finrank ℚ (LinearMap.range f) = 1 := by
    rw [← LinearEquiv.finrank_eq (LinearEquiv.ofInjective f hinj), Module.finrank_self]
  have htop : LinearMap.range f = ⊤ :=
    Submodule.eq_top_of_finrank_eq (hrange_finrank.trans hD1.symm)
  have hsurj : Function.Surjective (algebraMap ℚ K) := by
    intro x
    have hx : x ∈ LinearMap.range f := by
      rw [htop]
      trivial
    rcases LinearMap.mem_range.mp hx with ⟨q, hq⟩
    exact ⟨q, hq⟩
  exact ⟨(RingEquiv.ofBijective (algebraMap ℚ K) ⟨hinj, hsurj⟩).symm⟩

/-- Action of `X ^ d / 1` on finite rational points `some x : Option ℚ`. -/
private lemma act_X_pow_one_some (d : ℕ) (x : ℚ) :
    act (X ^ d : ℚ[X]) 1 (some x) = some (x ^ d) := by
  simp [act]

/-- `m`-fold iterate of `X ^ d / 1` on `some x : Option ℚ`. -/
private lemma iterate_act_X_pow_one_some (d m : ℕ) (x : ℚ) :
    (act (X ^ d : ℚ[X]) 1)^[m] (some x) = some (x ^ (d ^ m)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, act_X_pow_one_some, ← pow_mul, ← pow_succ]

/-- For every `d ≥ 2`, `X ^ d / 1` has at most `4` preperiodic points in `ℙ¹(ℚ)` (namely inside
`{none, some 0, some 1, some (-1)}`). -/
private lemma preperiodic_X_pow_one_rat {d : ℕ} (hd : 2 ≤ d) :
    {P : Option ℚ | IsPreperiodic (act (X ^ d : ℚ[X]) 1) P}.ncard ≤ 4 ∧
      {P : Option ℚ | IsPreperiodic (act (X ^ d : ℚ[X]) 1) P}.Finite := by
  let F : Set (Option ℚ) := {none, some 0, some 1, some (-1)}
  have hsub : {P : Option ℚ | IsPreperiodic (act (X ^ d : ℚ[X]) 1) P} ⊆ F := by
    intro P hP
    cases P with
    | none => simp [F]
    | some x =>
      rcases hP with ⟨m, k, hk, heq⟩
      rw [iterate_act_X_pow_one_some, iterate_act_X_pow_one_some] at heq
      have hxpow : x ^ (d ^ m) = x ^ (d ^ (m + k)) := Option.some.inj heq
      by_cases hx0 : x = 0
      · simp [F, hx0]
      · have habs_pos : 0 < |x| := abs_pos.mpr hx0
        have habs_pow : |x| ^ (d ^ m) = |x| ^ (d ^ (m + k)) := by
          rw [← abs_pow, ← abs_pow, hxpow]
        have hexp_lt : d ^ m < d ^ (m + k) :=
          Nat.pow_lt_pow_right (by omega : 1 < d) (by omega : m < m + k)
        have habs1 : |x| = 1 := by
          rcases lt_trichotomy |x| 1 with hlt1 | heq1 | hgt1
          · exfalso
            have hstrict := pow_lt_pow_right_of_lt_one₀ habs_pos hlt1 hexp_lt
            linarith
          · exact heq1
          · exfalso
            have hstrict := pow_lt_pow_right₀ hgt1 hexp_lt
            linarith
        rcases (abs_eq (by norm_num : (0 : ℚ) ≤ 1)).mp habs1 with rfl | rfl <;> simp [F]
  have hF_fin : F.Finite := by simp [F]
  have hF_card : F.ncard ≤ 4 := by
    have h1 : ({none, some 0, some 1, some (-1)} : Set (Option ℚ)).ncard ≤
        ({some 0, some 1, some (-1)} : Set (Option ℚ)).ncard + 1 := Set.ncard_insert_le _ _
    have h2 : ({some 0, some 1, some (-1)} : Set (Option ℚ)).ncard ≤
        ({some 1, some (-1)} : Set (Option ℚ)).ncard + 1 := Set.ncard_insert_le _ _
    have h3 : ({some 1, some (-1)} : Set (Option ℚ)).ncard ≤
        ({some (-1)} : Set (Option ℚ)).ncard + 1 := Set.ncard_insert_le _ _
    have h4 : ({some (-1)} : Set (Option ℚ)).ncard = 1 := Set.ncard_singleton _
    change ({none, some 0, some 1, some (-1)} : Set (Option ℚ)).ncard ≤ 4
    omega
  exact ⟨(Set.ncard_le_ncard hsub hF_fin).trans hF_card, hF_fin.subset hsub⟩

/-- Morton-Silverman uniform boundedness over `ℚ` (`D = 1`), reduced to concrete coprime pairs
`p q : ℚ[X]` excluding the pure power map `X ^ d / 1`. -/
def H1 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ C : ℕ,
    ∀ p q : ℚ[X], IsCoprime p q → max p.natDegree q.natDegree = d →
      ¬ (p = X ^ d ∧ q = 1) →
      {P : Option ℚ | IsPreperiodic (act p q) P}.ncard ≤ C ∧
        {P : Option ℚ | IsPreperiodic (act p q) P}.Finite

/-- Morton-Silverman uniform boundedness over higher-degree number fields (`2 ≤ D`). -/
def H2 : Prop :=
  ∀ d D : ℕ, 2 ≤ d → 2 ≤ D → ∃ C : ℕ,
    ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = D →
      ∀ p q : K[X], IsCoprime p q → max p.natDegree q.natDegree = d →
        {P : Option K | IsPreperiodic (act p q) P}.ncard ≤ C ∧
          {P : Option K | IsPreperiodic (act p q) P}.Finite

theorem main : H1 → H2 → type_of% @OMA.S_wpc_morton_silverman.main := by
  intro h1 h2 d D hd hD
  by_cases hD1 : D = 1
  · subst hD1
    obtain ⟨C1, hC1⟩ := h1 d hd
    refine ⟨max 4 C1, fun K _ _ hfinrank p q hpq hdeg => ?_⟩
    rcases ringEquiv_rat_of_finrank_eq_one K hfinrank with ⟨e⟩
    let p' : ℚ[X] := p.map e.toRingHom
    let q' : ℚ[X] := q.map e.toRingHom
    have hpq' : IsCoprime p' q' := hpq.map (Polynomial.mapRingHom e.toRingHom)
    have hdeg' : max p'.natDegree q'.natDegree = d := by
      rw [Polynomial.natDegree_map_eq_of_injective e.injective p,
        Polynomial.natDegree_map_eq_of_injective e.injective q]
      exact hdeg
    by_cases hpow : p' = X ^ d ∧ q' = 1
    · rcases hpow with ⟨hp', hq'⟩
      have hrat : {Q : Option ℚ | IsPreperiodic (act p' q') Q}.ncard ≤ max 4 C1 ∧
          {Q : Option ℚ | IsPreperiodic (act p' q') Q}.Finite := by
        rw [hp', hq']
        rcases preperiodic_X_pow_one_rat hd with ⟨hc, hf⟩
        exact ⟨hc.trans (Nat.le_max_left 4 C1), hf⟩
      exact preperiodic_transfer_ringEquiv e p q hrat
    · rcases hC1 p' q' hpq' hdeg' hpow with ⟨hc, hf⟩
      exact preperiodic_transfer_ringEquiv e p q ⟨hc.trans (Nat.le_max_right 4 C1), hf⟩
  · have hD2 : 2 ≤ D := by omega
    exact h2 d D hd hD2

end OMA.R_wpc_morton_silverman_R1
