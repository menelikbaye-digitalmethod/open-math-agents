import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R4_H1_R2
import Mathlib

/-!
# Fractional Helly for Four-Point Polynomial Blocks (`Erdos101.R2.H1.R1.H1.R4.H1.R2.H2`)

Identifies polynomials `F : MvPolynomial (Fin 2) ℝ` with `F.totalDegree ≤ d` with the subspace
`V₀ ≤ (Fin (d + 1) × Fin (d + 1) → ℝ)` of dimension at most `k = (d + 1) ^ 2`. For each block
`L ∈ A` with `(P L).card = 4`, the 4 subsets of `P L` of size `3` define 4 subspaces `W L c ≤ V₀`.
Along any sample `s : Fin k → A` and choice `c : Fin k → Fin 4` admitting a nonzero `F` vanishing
on each chosen triple, the descending chain `U_0 = V₀, U_{r+1} = U_r ⊓ W (s r) (c r)` ends at a
nonzero subspace `U_k`, so strict `finrank` drops cannot occur at all `k` steps; hence some step
`r : Fin k` satisfies `U_r ≤ W (s r) (c r)`. Pigeonholing `(r, c)` (`k * 4 ^ k` choices) and then
the `k - 1` other coordinates `(s j)_{j ≠ r}` yields a nonzero `F₀ ∈ U_r` vanishing on at least
`3` points of at least `(α / (k * 4 ^ k)) * A.card` blocks `L ∈ A`.
-/

namespace R2H1R1H1R4H1R2H2

open EuclideanGeometry MvPolynomial Finset
open scoped BigOperators Classical

private abbrev Coeff (d : ℕ) := Fin (d + 1) × Fin (d + 1) → ℝ

private noncomputable def degMon {d : ℕ} (q : Fin (d + 1) × Fin (d + 1)) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 q.1.val + Finsupp.single 1 q.2.val

private lemma degMon_apply_zero {d : ℕ} (q : Fin (d + 1) × Fin (d + 1)) :
    degMon q 0 = q.1.val := by
  simp [degMon]

private lemma degMon_apply_one {d : ℕ} (q : Fin (d + 1) × Fin (d + 1)) :
    degMon q 1 = q.2.val := by
  simp [degMon]

private lemma degMon_injective (d : ℕ) : Function.Injective (@degMon d) := by
  intro q₁ q₂ h
  have h0 : q₁.1.val = q₂.1.val := by
    simpa [degMon_apply_zero] using congrArg (fun m : Fin 2 →₀ ℕ => m 0) h
  have h1 : q₁.2.val = q₂.2.val := by
    simpa [degMon_apply_one] using congrArg (fun m : Fin 2 →₀ ℕ => m 1) h
  exact Prod.ext (Fin.ext h0) (Fin.ext h1)

private lemma degMon_sum {d : ℕ} (q : Fin (d + 1) × Fin (d + 1)) :
    (degMon q).sum (fun _ e => e) = q.1.val + q.2.val := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two, degMon_apply_zero, degMon_apply_one]

private noncomputable def toPoly (d : ℕ) (a : Coeff d) : MvPolynomial (Fin 2) ℝ :=
  ∑ q : Fin (d + 1) × Fin (d + 1), MvPolynomial.monomial (degMon q) (a q)

private lemma coeff_toPoly (d : ℕ) (a : Coeff d) (q : Fin (d + 1) × Fin (d + 1)) :
    (toPoly d a).coeff (degMon q) = a q := by
  rw [toPoly, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single q]
  · simp
  · intro q' _ hne
    exact if_neg (fun heq => hne (degMon_injective d heq))
  · intro h; exact absurd (Finset.mem_univ q) h

private lemma toPoly_ne_zero_of_ne_zero {d : ℕ} {a : Coeff d} (ha : a ≠ 0) :
    toPoly d a ≠ 0 := by
  intro h0
  apply ha
  funext q
  rw [← coeff_toPoly d a q, h0, MvPolynomial.coeff_zero]
  rfl

private def V0 (d : ℕ) : Submodule ℝ (Coeff d) where
  carrier := {a | ∀ q : Fin (d + 1) × Fin (d + 1), d < q.1.val + q.2.val → a q = 0}
  add_mem' ha hb q hq := by simp [ha q hq, hb q hq]
  zero_mem' q _ := rfl
  smul_mem' c _ ha q hq := by simp [ha q hq]

private lemma totalDegree_toPoly_le {d : ℕ} {a : Coeff d} (ha : a ∈ V0 d) :
    (toPoly d a).totalDegree ≤ d := by
  rw [MvPolynomial.totalDegree]
  refine Finset.sup_le fun m hm => ?_
  have hne : (toPoly d a).coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  rw [toPoly, MvPolynomial.coeff_sum] at hne
  simp only [MvPolynomial.coeff_monomial] at hne
  have hex : ∃ q : Fin (d + 1) × Fin (d + 1), degMon q = m ∧ a q ≠ 0 := by
    by_contra h
    push Not at h
    apply hne
    refine Finset.sum_eq_zero fun q _ => ?_
    by_cases hqm : degMon q = m
    · simp [hqm, h q hqm]
    · simp [hqm]
  obtain ⟨q, rfl, haq⟩ := hex
  rw [degMon_sum]
  by_contra hgt
  push Not at hgt
  exact haq (ha q hgt)

private noncomputable def ofPoly (d : ℕ) (F : MvPolynomial (Fin 2) ℝ) : Coeff d :=
  fun q => F.coeff (degMon q)

private lemma ofPoly_mem_V0 {d : ℕ} {F : MvPolynomial (Fin 2) ℝ} (hF : F.totalDegree ≤ d) :
    ofPoly d F ∈ V0 d := by
  intro q hq
  dsimp only [ofPoly]
  by_contra hne
  have hmem : degMon q ∈ F.support := MvPolynomial.mem_support_iff.mpr hne
  have hle : (degMon q).sum (fun _ e => e) ≤ F.totalDegree :=
    Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum (fun _ e => e)) hmem
  rw [degMon_sum] at hle
  omega

private lemma toPoly_ofPoly {d : ℕ} {F : MvPolynomial (Fin 2) ℝ} (hF : F.totalDegree ≤ d) :
    toPoly d (ofPoly d F) = F := by
  ext m
  have hmsum : m.sum (fun _ e => e) = m 0 + m 1 := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
  by_cases hle : m 0 ≤ d ∧ m 1 ≤ d
  · let q : Fin (d + 1) × Fin (d + 1) := (⟨m 0, by omega⟩, ⟨m 1, by omega⟩)
    have hqm : degMon q = m := by
      ext i
      fin_cases i
      · exact degMon_apply_zero q
      · exact degMon_apply_one q
    rw [← hqm, coeff_toPoly]
    rfl
  · have hFm : F.coeff m = 0 := by
      by_contra hne
      have hmem : m ∈ F.support := MvPolynomial.mem_support_iff.mpr hne
      have hdeg : m.sum (fun _ e => e) ≤ F.totalDegree :=
        Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum (fun _ e => e)) hmem
      omega
    rw [hFm, toPoly, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    refine Finset.sum_eq_zero fun q _ => ?_
    refine if_neg fun hqm => hle ?_
    have h0 : m 0 = q.1.val := by rw [← hqm, degMon_apply_zero]
    have h1 : m 1 = q.2.val := by rw [← hqm, degMon_apply_one]
    exact ⟨by omega, by omega⟩

private lemma ofPoly_ne_zero {d : ℕ} {F : MvPolynomial (Fin 2) ℝ}
    (hF0 : F ≠ 0) (hF : F.totalDegree ≤ d) : ofPoly d F ≠ 0 := by
  intro h0
  apply hF0
  rw [← toPoly_ofPoly hF, h0]
  simp [toPoly]

private noncomputable def evalAt (d : ℕ) (p : ℝ²) : Coeff d →ₗ[ℝ] ℝ where
  toFun a := ∑ q : Fin (d + 1) × Fin (d + 1), a q * (p 0 ^ q.1.val * p 1 ^ q.2.val)
  map_add' a b := by
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c a := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]

private lemma evalAt_eq_eval (d : ℕ) (p : ℝ²) (a : Coeff d) :
    evalAt d p a = MvPolynomial.eval (fun j => p j) (toPoly d a) := by
  rw [toPoly, map_sum]
  dsimp only [evalAt, LinearMap.coe_mk, AddHom.coe_mk]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [MvPolynomial.eval_monomial]
  congr 1
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two,
      degMon_apply_zero, degMon_apply_one]

private def chain {E : Type*} [AddCommGroup E] [Module ℝ E] {k : ℕ}
    (U0 : Submodule ℝ E) (f : Fin k → Submodule ℝ E) : ℕ → Submodule ℝ E
  | 0 => U0
  | m + 1 => if h : m < k then chain U0 f m ⊓ f ⟨m, h⟩ else chain U0 f m

private lemma chain_le_init {E : Type*} [AddCommGroup E] [Module ℝ E] {k : ℕ}
    (U0 : Submodule ℝ E) (f : Fin k → Submodule ℝ E) :
    ∀ m, chain U0 f m ≤ U0
  | 0 => le_rfl
  | m + 1 => by
    dsimp only [chain]
    split_ifs
    · exact inf_le_left.trans (chain_le_init U0 f m)
    · exact chain_le_init U0 f m

private lemma mem_chain {E : Type*} [AddCommGroup E] [Module ℝ E] {k : ℕ}
    {U0 : Submodule ℝ E} {f : Fin k → Submodule ℝ E} {a : E}
    (ha0 : a ∈ U0) (haf : ∀ i : Fin k, a ∈ f i) :
    ∀ m, a ∈ chain U0 f m
  | 0 => ha0
  | m + 1 => by
    dsimp only [chain]
    split_ifs with h
    · exact ⟨mem_chain ha0 haf m, haf ⟨m, h⟩⟩
    · exact mem_chain ha0 haf m

private lemma chain_congr {E : Type*} [AddCommGroup E] [Module ℝ E] {k : ℕ}
    (U0 : Submodule ℝ E) {f₁ f₂ : Fin k → Submodule ℝ E} :
    ∀ m, (∀ j : Fin k, j.val < m → f₁ j = f₂ j) → chain U0 f₁ m = chain U0 f₂ m
  | 0, _ => rfl
  | m + 1, h => by
    dsimp only [chain]
    split_ifs with hm
    · rw [chain_congr U0 m (fun j hj => h j (Nat.lt_succ_of_lt hj)), h ⟨m, hm⟩ (Nat.lt_succ_self m)]
    · exact chain_congr U0 m (fun j hj => h j (Nat.lt_succ_of_lt hj))

private lemma exists_step_le {d : ℕ} {U0 : Submodule ℝ (Coeff d)}
    (f : Fin ((d + 1) ^ 2) → Submodule ℝ (Coeff d))
    {a : Coeff d} (ha_ne : a ≠ 0) (ha0 : a ∈ U0) (haf : ∀ i, a ∈ f i) :
    ∃ r : Fin ((d + 1) ^ 2), chain U0 f r.val ≤ f r := by
  let k := (d + 1) ^ 2
  by_contra hno
  push Not at hno
  have hdrop : ∀ m ≤ k, Module.finrank ℝ (chain U0 f m) + m ≤ Module.finrank ℝ U0 := by
    intro m hm
    induction m with
    | zero => simpa only [add_zero] using Submodule.finrank_mono (show chain U0 f 0 ≤ U0 from le_rfl)
    | succ m ih =>
      have hmk : m < k := by omega
      have hih := ih (by omega)
      have hlt_sub : chain U0 f (m + 1) < chain U0 f m := by
        have hle : chain U0 f (m + 1) ≤ chain U0 f m := by
          dsimp only [chain]; rw [dif_pos hmk]; exact inf_le_left
        refine lt_of_le_of_ne hle fun heq => hno ⟨m, hmk⟩ ?_
        dsimp only [chain] at heq
        rw [dif_pos hmk] at heq
        rw [← heq]
        exact inf_le_right
      have hlt_rk : Module.finrank ℝ (chain U0 f (m + 1)) < Module.finrank ℝ (chain U0 f m) :=
        Submodule.finrank_lt_finrank_of_lt hlt_sub
      omega
  have hfk := hdrop k le_rfl
  have hU0_le : Module.finrank ℝ U0 ≤ k := by
    calc Module.finrank ℝ U0
        ≤ Module.finrank ℝ (Coeff d) := Submodule.finrank_le U0
      _ = k := by
          dsimp only [Coeff, k]
          rw [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin, sq]
  have hpos : 0 < Module.finrank ℝ (chain U0 f k) := by
    have hbot : (⊥ : Submodule ℝ (Coeff d)) < chain U0 f k := by
      refine bot_lt_iff_ne_bot.mpr fun hbot => ha_ne ?_
      have hmem := mem_chain ha0 haf k
      rw [hbot] at hmem
      exact hmem
    have hlt := Submodule.finrank_lt_finrank_of_lt hbot
    simpa using hlt
  omega

private noncomputable def tripleOf (P : AffineSubspace ℝ ℝ² → Finset ℝ²)
    (L : AffineSubspace ℝ ℝ²) : Fin 4 → Finset ℝ² :=
  if h : Fintype.card ↥((P L).powersetCard 3) = 4 then
    fun c => ((Fintype.equivFinOfCardEq h).symm c).val
  else
    fun _ => ∅

private lemma tripleOf_mem {P : AffineSubspace ℝ ℝ² → Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (h4 : (P L).card = 4) (c : Fin 4) :
    tripleOf P L c ∈ (P L).powersetCard 3 := by
  have hc : Fintype.card ↥((P L).powersetCard 3) = 4 := by
    rw [Fintype.card_coe, Finset.card_powersetCard, h4]; decide
  dsimp only [tripleOf]
  rw [dif_pos hc]
  exact ((Fintype.equivFinOfCardEq hc).symm c).property

private lemma exists_tripleOf_eq {P : AffineSubspace ℝ ℝ² → Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (h4 : (P L).card = 4) {Q : Finset ℝ²} (hQ : Q ∈ (P L).powersetCard 3) :
    ∃ c : Fin 4, tripleOf P L c = Q := by
  have hc : Fintype.card ↥((P L).powersetCard 3) = 4 := by
    rw [Fintype.card_coe, Finset.card_powersetCard, h4]; decide
  let e := Fintype.equivFinOfCardEq hc
  refine ⟨e ⟨Q, hQ⟩, ?_⟩
  dsimp only [tripleOf]
  rw [dif_pos hc]
  change (e.symm (e ⟨Q, hQ⟩)).val = Q
  rw [Equiv.symm_apply_apply]

end R2H1R1H1R4H1R2H2

open EuclideanGeometry MvPolynomial Finset R2H1R1H1R4H1R2H2
open scoped BigOperators Classical

set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R4_H1_R2.H2 := by
  intro d α hα
  let k : ℕ := (d + 1) ^ 2
  have hk_pos : 0 < k := by dsimp [k]; positivity
  let β : ℝ := α / ((k : ℝ) * (4 : ℝ) ^ k)
  have hβ_pos : 0 < β := by dsimp [β]; positivity
  refine ⟨β, hβ_pos, ?_⟩
  intro A P hP4
  dsimp only
  intro hcount
  by_cases hA0 : A = ∅
  · subst hA0
    refine ⟨1, one_ne_zero, by simp, ?_⟩
    simp
  have hAne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hA0
  have hApos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hAne.card_pos
  let W : AffineSubspace ℝ ℝ² → Fin 4 → Submodule ℝ (Coeff d) := fun L c =>
    V0 d ⊓ ⨅ p ∈ tripleOf P L c, LinearMap.ker (evalAt d p)
  let S : Finset (Fin k → A) := Finset.univ.filter fun s =>
    ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
      ∀ i, 3 ≤ ((P (s i)).filter (fun p => eval (fun j => p j) F = 0)).card
  let Good : Fin k → (Fin k → Fin 4) → Finset (Fin k → A) := fun r c =>
    Finset.univ.filter fun s =>
      let U := chain (V0 d) (fun i => W (s i).val (c i)) r.val
      U ≠ ⊥ ∧ U ≤ W (s r).val (c r)
  have hS_sub : S ⊆ (Finset.univ : Finset (Fin k × (Fin k → Fin 4))).biUnion
      fun rc => Good rc.1 rc.2 := by
    intro s hs
    obtain ⟨F, hF0, hFd, hF3⟩ := (Finset.mem_filter.mp hs).2
    let a : Coeff d := ofPoly d F
    have ha_ne : a ≠ 0 := ofPoly_ne_zero hF0 hFd
    have ha0 : a ∈ V0 d := ofPoly_mem_V0 hFd
    have hc_ex : ∀ i : Fin k, ∃ c : Fin 4, a ∈ W (s i).val c := by
      intro i
      obtain ⟨Q, hQsub, hQcard⟩ := Finset.exists_subset_card_eq (hF3 i)
      have hQmem : Q ∈ (P (s i).val).powersetCard 3 :=
        Finset.mem_powersetCard.mpr ⟨hQsub.trans (Finset.filter_subset _ _), hQcard⟩
      obtain ⟨c, hc⟩ := exists_tripleOf_eq (hP4 (s i).val (s i).property) hQmem
      refine ⟨c, ha0, ?_⟩
      change a ∈ ⨅ p ∈ tripleOf P (s i).val c, LinearMap.ker (evalAt d p)
      rw [Submodule.mem_iInf]
      intro p
      rw [Submodule.mem_iInf]
      intro hp
      rw [hc] at hp
      rw [LinearMap.mem_ker, evalAt_eq_eval, toPoly_ofPoly hFd]
      exact (Finset.mem_filter.mp (hQsub hp)).2
    choose c hc using hc_ex
    obtain ⟨r, hr⟩ := exists_step_le (fun i => W (s i).val (c i)) ha_ne ha0 hc
    have hUne : chain (V0 d) (fun i => W (s i).val (c i)) r.val ≠ ⊥ := by
      intro hbot
      have hmem := mem_chain ha0 hc r.val
      rw [hbot] at hmem
      exact ha_ne hmem
    exact Finset.mem_biUnion.mpr ⟨(r, c), Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hUne, hr⟩⟩
  have hex_rc : ∃ rc : Fin k × (Fin k → Fin 4),
      β * (A.card : ℝ) ^ k ≤ ((Good rc.1 rc.2).card : ℝ) := by
    by_contra hall
    push Not at hall
    have hidx_ne : (Finset.univ : Finset (Fin k × (Fin k → Fin 4))).Nonempty :=
      ⟨(⟨0, hk_pos⟩, fun _ => 0), Finset.mem_univ _⟩
    have hsum_lt :
        ∑ rc : Fin k × (Fin k → Fin 4), ((Good rc.1 rc.2).card : ℝ) <
          ∑ _rc : Fin k × (Fin k → Fin 4), (β * (A.card : ℝ) ^ k) :=
      Finset.sum_lt_sum_of_nonempty hidx_ne fun rc _ => hall rc
    have hcard_idx : ((Finset.univ : Finset (Fin k × (Fin k → Fin 4))).card : ℝ) =
        (k : ℝ) * (4 : ℝ) ^ k := by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun,
          Fintype.card_fin, Fintype.card_fin]
      push_cast
      rfl
    have hS_le : (S.card : ℝ) ≤ ∑ rc : Fin k × (Fin k → Fin 4), ((Good rc.1 rc.2).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hS_sub).trans Finset.card_biUnion_le
    have hrhs :
        ∑ _rc : Fin k × (Fin k → Fin 4), (β * (A.card : ℝ) ^ k) = α * (A.card : ℝ) ^ k := by
      rw [Finset.sum_const, nsmul_eq_mul, hcard_idx]
      dsimp only [β]
      field_simp
    linarith
  obtain ⟨⟨r, c⟩, hrc⟩ := hex_rc
  let proj : (Fin k → A) → ({j : Fin k // j ≠ r} → A) := fun s j => s j.val
  have hcard_dom : Fintype.card {j : Fin k // j ≠ r} = k - 1 := by
    have h := Fintype.card_subtype_compl (fun j : Fin k => j = r)
    have h1 : Fintype.card {j : Fin k // j = r} = 1 := Fintype.card_unique
    rw [Fintype.card_fin, h1] at h
    exact h
  have hcard_fibs : ((Finset.univ : Finset ({j : Fin k // j ≠ r} → A)).card : ℝ) =
      (A.card : ℝ) ^ (k - 1) := by
    rw [Finset.card_univ, Fintype.card_fun, hcard_dom, Fintype.card_coe]
    push_cast
    rfl
  have hex_g : ∃ g : {j : Fin k // j ≠ r} → A,
      β * (A.card : ℝ) ≤ (((Good r c).filter fun s => proj s = g).card : ℝ) := by
    by_contra hall
    push Not at hall
    have hdom_ne : (Finset.univ : Finset ({j : Fin k // j ≠ r} → A)).Nonempty := by
      obtain ⟨L0, hL0⟩ := hAne
      exact ⟨fun _ => ⟨L0, hL0⟩, Finset.mem_univ _⟩
    have hsum_lt :
        ∑ g : {j : Fin k // j ≠ r} → A,
            (((Good r c).filter fun s => proj s = g).card : ℝ) <
          ∑ _g : {j : Fin k // j ≠ r} → A, (β * (A.card : ℝ)) :=
      Finset.sum_lt_sum_of_nonempty hdom_ne fun g _ => hall g
    have hfib_sum :
        ((Good r c).card : ℝ) =
          ∑ g : {j : Fin k // j ≠ r} → A,
            (((Good r c).filter fun s => proj s = g).card : ℝ) := by
      exact_mod_cast Finset.card_eq_sum_card_fiberwise
        (f := proj) (s := Good r c) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
    have hrhs :
        ∑ _g : {j : Fin k // j ≠ r} → A, (β * (A.card : ℝ)) = β * (A.card : ℝ) ^ k := by
      rw [Finset.sum_const, nsmul_eq_mul, hcard_fibs]
      have hk1 : (k - 1) + 1 = k := by omega
      calc (A.card : ℝ) ^ (k - 1) * (β * (A.card : ℝ))
          = β * ((A.card : ℝ) ^ (k - 1) * (A.card : ℝ)) := by ring
        _ = β * (A.card : ℝ) ^ ((k - 1) + 1) := by rw [pow_succ]
        _ = β * (A.card : ℝ) ^ k := by rw [hk1]
    linarith
  obtain ⟨g₀, hg₀⟩ := hex_g
  let Fib := (Good r c).filter fun s => proj s = g₀
  have hFib_pos : 0 < (Fib.card : ℝ) := lt_of_lt_of_le (mul_pos hβ_pos hApos) hg₀
  have hFib_ne : Fib.Nonempty := Finset.card_pos.mp (by exact_mod_cast hFib_pos)
  obtain ⟨s₀, hs₀⟩ := hFib_ne
  obtain ⟨hs₀G, hs₀p⟩ := Finset.mem_filter.mp hs₀
  let U := chain (V0 d) (fun i => W (s₀ i).val (c i)) r.val
  have hUne : U ≠ ⊥ := (Finset.mem_filter.mp hs₀G).2.1
  obtain ⟨a₀, ha₀U, ha₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hUne
  have ha₀V0 : a₀ ∈ V0 d := chain_le_init (V0 d) (fun i => W (s₀ i).val (c i)) r.val ha₀U
  let F₀ : MvPolynomial (Fin 2) ℝ := toPoly d a₀
  refine ⟨F₀, toPoly_ne_zero_of_ne_zero ha₀_ne, totalDegree_toPoly_le ha₀V0, ?_⟩
  let Target := A.filter fun L =>
    3 ≤ ((P L).filter (fun p => eval (fun j => p j) F₀ = 0)).card
  have hmap : Set.MapsTo (fun s : Fin k → A => (s r).val) (Fib : Set (Fin k → A))
      (Target : Set (AffineSubspace ℝ ℝ²)) := by
    intro s hs
    obtain ⟨hsG, hsp⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hs)
    have hU_eq : chain (V0 d) (fun i => W (s i).val (c i)) r.val = U := by
      refine chain_congr (V0 d) r.val fun j hj => ?_
      have hne : j ≠ r := fun h => by subst h; omega
      have hjs : s j = s₀ j := by
        have h1 := congrFun (hsp.trans hs₀p.symm) ⟨j, hne⟩
        exact h1
      rw [hjs]
    have hU_le : U ≤ W (s r).val (c r) := by
      rw [← hU_eq]
      exact (Finset.mem_filter.mp hsG).2.2
    have ha₀W : a₀ ∈ W (s r).val (c r) := hU_le ha₀U
    have htr := tripleOf_mem (hP4 (s r).val (s r).property) (c r)
    obtain ⟨htr_sub, htr_card⟩ := Finset.mem_powersetCard.mp htr
    have htr_van : tripleOf P (s r).val (c r) ⊆
        (P (s r).val).filter (fun p => eval (fun j => p j) F₀ = 0) := by
      intro p hp
      refine Finset.mem_filter.mpr ⟨htr_sub hp, ?_⟩
      have hker : a₀ ∈ LinearMap.ker (evalAt d p) := by
        have hinf : a₀ ∈ ⨅ p ∈ tripleOf P (s r).val (c r), LinearMap.ker (evalAt d p) := ha₀W.2
        rw [Submodule.mem_iInf] at hinf
        have hp' := hinf p
        rw [Submodule.mem_iInf] at hp'
        exact hp' hp
      rw [LinearMap.mem_ker, evalAt_eq_eval] at hker
      exact hker
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨(s r).property, ?_⟩)
    calc 3 = (tripleOf P (s r).val (c r)).card := htr_card.symm
      _ ≤ ((P (s r).val).filter (fun p => eval (fun j => p j) F₀ = 0)).card :=
          Finset.card_le_card htr_van
  have hinj : Set.InjOn (fun s : Fin k → A => (s r).val) (Fib : Set (Fin k → A)) := by
    intro s₁ hs₁ s₂ hs₂ heq
    have hp₁ : proj s₁ = g₀ := (Finset.mem_filter.mp (Finset.mem_coe.mp hs₁)).2
    have hp₂ : proj s₂ = g₀ := (Finset.mem_filter.mp (Finset.mem_coe.mp hs₂)).2
    funext j
    by_cases hj : j = r
    · subst hj
      exact Subtype.ext heq
    · exact congrFun (hp₁.trans hp₂.symm) ⟨j, hj⟩
  have hcard_le : Fib.card ≤ Target.card :=
    Finset.card_le_card_of_injOn (fun s : Fin k → A => (s r).val) hmap hinj
  exact hg₀.trans (by exact_mod_cast hcard_le)
