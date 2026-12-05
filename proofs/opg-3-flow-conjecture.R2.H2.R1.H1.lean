import OMAReductions.R_opg_3_flow_conjecture_R2_H2_R1

-- Credit: @Oceanswave

/-!
# Proof of `opg-3-flow-conjecture.R2.H2.R1.H1`

Proves Tutte's (1954) modular 3-flow theorem: any nowhere-zero `ZMod 3`-flow lifts to an integer
nowhere-zero 3-flow `f : E → ℤ` with `0 < |f e| < 3`. Starting from the canonical lift
`f₀ e = (g e).val ∈ {1, 2}` whose vertex excesses are all divisible by `3`, we repeatedly locate a
vertex `s` with positive excess, prove by a residual cut argument that some vertex `t` with
negative excess is reachable via a simple residual path, and adjust each edge on that path by `±3`,
strictly decreasing the total excess potential `∑ v, (excess v).natAbs` until every vertex is
balanced.
-/

private def excess {V E : Type} [Fintype E] [DecidableEq V] (tail head : E → V)
    (f : E → ℤ) (v : V) : ℤ :=
  (∑ e ∈ Finset.univ.filter (fun e => head e = v), f e) -
    ∑ e ∈ Finset.univ.filter (fun e => tail e = v), f e

private def resSrc {V E : Type} (tail head : E → V) (f : E → ℤ) (e : E) : V :=
  if 0 < f e then head e else tail e

private def resDst {V E : Type} (tail head : E → V) (f : E → ℤ) (e : E) : V :=
  if 0 < f e then tail e else head e

private def resStep {V E : Type} (tail head : E → V) (f : E → ℤ) (u w : V) : Prop :=
  ∃ e : E, resSrc tail head f e = u ∧ resDst tail head f e = w

private def ResChain {V E : Type} (tail head : E → V) (f : E → ℤ) : V → V → List E → Prop
  | u, v, [] => u = v
  | u, v, e :: es => resSrc tail head f e = u ∧ ResChain tail head f (resDst tail head f e) v es

private def flipEdge {E : Type} [DecidableEq E] (f : E → ℤ) (e : E) : E → ℤ :=
  Function.update f e (if 0 < f e then f e - 3 else f e + 3)

private lemma sum_filter_update {E : Type} [Fintype E] [DecidableEq E]
    (p : E → Prop) [DecidablePred p] (f : E → ℤ) (e : E) (δ : ℤ) :
    (∑ x ∈ Finset.univ.filter p, Function.update f e (f e + δ) x) =
      (∑ x ∈ Finset.univ.filter p, f x) + (if p e then δ else 0) := by
  have hdiff :
      (∑ x ∈ Finset.univ.filter p, Function.update f e (f e + δ) x) -
        (∑ x ∈ Finset.univ.filter p, f x) = (if p e then δ else 0) := by
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single e]
    · by_cases hpe : p e
      · rw [if_pos hpe, if_pos hpe, if_pos hpe, Function.update_self]
        ring
      · rw [if_neg hpe, if_neg hpe, if_neg hpe, sub_self]
    · intro x _ hne
      rw [Function.update_of_ne hne, sub_self]
    · intro hnot
      exact (hnot (Finset.mem_univ e)).elim
  linarith

private lemma excess_flipEdge {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (tail head : E → V) (f : E → ℤ) (e : E) (v : V) :
    excess tail head (flipEdge f e) v =
      excess tail head f v -
        (if v = resSrc tail head f e then 3 else 0) +
        (if v = resDst tail head f e then 3 else 0) := by
  unfold excess flipEdge resSrc resDst
  by_cases hpos : 0 < f e
  · rw [if_pos hpos, if_pos hpos, if_pos hpos]
    have hupd : Function.update f e (f e - 3) = Function.update f e (f e + (-3)) := by
      rw [sub_eq_add_neg]
    rw [hupd, sum_filter_update, sum_filter_update]
    by_cases h1 : head e = v <;> by_cases h2 : tail e = v
    · rw [if_pos h1, if_pos h2, if_pos h1.symm, if_pos h2.symm]; ring
    · rw [if_pos h1, if_neg h2, if_pos h1.symm, if_neg (Ne.symm h2)]; ring
    · rw [if_neg h1, if_pos h2, if_neg (Ne.symm h1), if_pos h2.symm]; ring
    · rw [if_neg h1, if_neg h2, if_neg (Ne.symm h1), if_neg (Ne.symm h2)]; ring
  · rw [if_neg hpos, if_neg hpos, if_neg hpos]
    rw [sum_filter_update, sum_filter_update]
    by_cases h1 : head e = v <;> by_cases h2 : tail e = v
    · rw [if_pos h1, if_pos h2, if_pos h1.symm, if_pos h2.symm]; ring
    · rw [if_pos h1, if_neg h2, if_neg (Ne.symm h2), if_pos h1.symm]; ring
    · rw [if_neg h1, if_pos h2, if_pos h2.symm, if_neg (Ne.symm h1)]; ring
    · rw [if_neg h1, if_neg h2, if_neg (Ne.symm h2), if_neg (Ne.symm h1)]; ring

private lemma sum_excess_subset {V E : Type} [Fintype E] [DecidableEq V]
    (tail head : E → V) (f : E → ℤ) (R : Finset V) :
    ∑ v ∈ R, excess tail head f v =
      ∑ e : E, ((if head e ∈ R then f e else 0) - (if tail e ∈ R then f e else 0)) := by
  unfold excess
  rw [Finset.sum_sub_distrib]
  have hsum (φ : E → V) :
      (∑ v ∈ R, ∑ e ∈ Finset.univ.filter (fun e => φ e = v), f e) =
        ∑ e : E, if φ e ∈ R then f e else 0 := by
    calc (∑ v ∈ R, ∑ e ∈ Finset.univ.filter (fun e => φ e = v), f e)
        = ∑ v ∈ R, ∑ e : E, if φ e = v then f e else 0 := by simp only [Finset.sum_filter]
      _ = ∑ e : E, ∑ v ∈ R, if φ e = v then f e else 0 := Finset.sum_comm
      _ = ∑ e : E, if φ e ∈ R then f e else 0 := by
          refine Finset.sum_congr rfl (fun e _ => ?_)
          by_cases hmem : φ e ∈ R
          · rw [if_pos hmem, Finset.sum_eq_single (φ e)]
            · rw [if_pos rfl]
            · intro v _ hne
              exact if_neg (Ne.symm hne)
            · intro hnot
              exact (hnot hmem).elim
          · rw [if_neg hmem, Finset.sum_eq_zero]
            intro v hv
            exact if_neg (fun (heq : φ e = v) => hmem (heq.symm ▸ hv))
  rw [hsum head, hsum tail, ← Finset.sum_sub_distrib]

private lemma exists_neg_excess_reachable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (f : E → ℤ) (s : V) (hs : 0 < excess tail head f s) :
    ∃ t : V, Relation.ReflTransGen (resStep tail head f) s t ∧ excess tail head f t < 0 := by
  classical
  let R : Finset V :=
    Finset.univ.filter (fun w => Relation.ReflTransGen (resStep tail head f) s w)
  by_contra hno
  have hnonneg : ∀ w ∈ R, 0 ≤ excess tail head f w := by
    intro w hw
    rw [Finset.mem_filter] at hw
    by_contra hneg
    exact hno ⟨w, hw.2, lt_of_not_ge hneg⟩
  have hsR : s ∈ R := by
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ s, Relation.ReflTransGen.refl⟩
  have hsum_pos : 0 < ∑ w ∈ R, excess tail head f w :=
    lt_of_lt_of_le hs (Finset.single_le_sum (fun w hw => hnonneg w hw) hsR)
  have hsum_le : ∑ w ∈ R, excess tail head f w ≤ 0 := by
    rw [sum_excess_subset]
    refine Finset.sum_nonpos (fun e _ => ?_)
    by_cases hh : head e ∈ R <;> by_cases ht : tail e ∈ R
    · rw [if_pos hh, if_pos ht, sub_self]
    · rw [if_pos hh, if_neg ht, sub_zero]
      by_contra hpos
      have hfe : 0 < f e := lt_of_not_ge hpos
      have hreach : Relation.ReflTransGen (resStep tail head f) s (head e) :=
        (Finset.mem_filter.mp hh).2
      have hstep : resStep tail head f (head e) (tail e) :=
        ⟨e, by unfold resSrc; rw [if_pos hfe], by unfold resDst; rw [if_pos hfe]⟩
      exact ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.tail hreach hstep⟩)
    · rw [if_neg hh, if_pos ht, zero_sub]
      by_contra hneg
      have hfe : ¬ 0 < f e := by omega
      have hreach : Relation.ReflTransGen (resStep tail head f) s (tail e) :=
        (Finset.mem_filter.mp ht).2
      have hstep : resStep tail head f (tail e) (head e) :=
        ⟨e, by unfold resSrc; rw [if_neg hfe], by unfold resDst; rw [if_neg hfe]⟩
      exact hh (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.tail hreach hstep⟩)
    · rw [if_neg hh, if_neg ht, sub_self]
  omega

private lemma isChain_suffix {V E : Type} (tail head : E → V) (f : E → ℤ)
    (e : E) (L₁ L₂ : List E) (v : V) :
    ∀ x : V, ResChain tail head f x v (L₁ ++ e :: L₂) →
      ResChain tail head f (resSrc tail head f e) v (e :: L₂) := by
  induction L₁ with
  | nil =>
    intro x hx
    exact ⟨rfl, hx.2⟩
  | cons a as ih =>
    intro x hx
    exact ih (resDst tail head f a) hx.2

private lemma exists_nodup_isChain {V E : Type} (tail head : E → V) (f : E → ℤ)
    {s t : V} (h : Relation.ReflTransGen (resStep tail head f) s t) :
    ∃ L : List E, L.Nodup ∧ ResChain tail head f s t L := by
  classical
  refine Relation.ReflTransGen.head_induction_on h ?_ ?_
  · exact ⟨[], List.nodup_nil, rfl⟩
  · intro u w hstep _ ih
    rcases hstep with ⟨e, hsrc, hdst⟩
    rcases ih with ⟨L, hnd, hch⟩
    by_cases hmem : e ∈ L
    · obtain ⟨L₁, L₂, rfl⟩ := List.mem_iff_append.mp hmem
      refine ⟨e :: L₂, hnd.of_append_right, ?_⟩
      rw [← hsrc]
      exact isChain_suffix tail head f e L₁ L₂ t w hch
    · refine ⟨e :: L, List.nodup_cons.mpr ⟨hmem, hnd⟩, hsrc, ?_⟩
      rw [hdst]
      exact hch

private lemma isChain_congr {V E : Type} (tail head : E → V) {f₁ f₂ : E → ℤ}
    {L : List E} (heq : ∀ e ∈ L, f₁ e = f₂ e) :
    ∀ u v : V, ResChain tail head f₁ u v L ↔ ResChain tail head f₂ u v L := by
  induction L with
  | nil => intro u v; rfl
  | cons e es ih =>
    intro u v
    have he : f₁ e = f₂ e := heq e List.mem_cons_self
    have hsrc : resSrc tail head f₁ e = resSrc tail head f₂ e := by
      unfold resSrc; rw [he]
    have hdst : resDst tail head f₁ e = resDst tail head f₂ e := by
      unfold resDst; rw [he]
    simp only [ResChain, hsrc, hdst]
    rw [ih (fun x hx => heq x (List.mem_cons_of_mem e hx))]

private lemma bound_flipEdge {E : Type} [DecidableEq E] (f : E → ℤ) (e : E)
    (hbd : ∀ x : E, 0 < |f x| ∧ |f x| < 3) :
    ∀ x : E, 0 < |flipEdge f e x| ∧ |flipEdge f e x| < 3 := by
  intro x
  unfold flipEdge
  by_cases hxe : x = e
  · subst hxe
    rw [Function.update_self]
    have hfx := hbd x
    by_cases hpos : 0 < f x
    · rw [if_pos hpos]
      have h1 : f x = 1 ∨ f x = 2 := by
        rw [abs_of_pos hpos] at hfx
        omega
      rcases h1 with h | h <;> rw [h] <;> decide
    · rw [if_neg hpos]
      have hneg : f x < 0 := by
        rcases lt_trichotomy (f x) 0 with h | h | h
        · exact h
        · rw [h, abs_zero] at hfx; omega
        · exact (hpos h).elim
      have h1 : f x = -1 ∨ f x = -2 := by
        rw [abs_of_neg hneg] at hfx
        omega
      rcases h1 with h | h <;> rw [h] <;> decide
  · rw [Function.update_of_ne hxe]
    exact hbd x

private lemma flip_along_chain {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (tail head : E → V) (t : V) (L : List E) :
    ∀ (f : E → ℤ) (s : V),
      (∀ e : E, 0 < |f e| ∧ |f e| < 3) → L.Nodup → ResChain tail head f s t L →
      ∃ f' : E → ℤ, (∀ e : E, 0 < |f' e| ∧ |f' e| < 3) ∧
        ∀ v : V, excess tail head f' v =
          excess tail head f v - (if v = s then 3 else 0) + (if v = t then 3 else 0) := by
  induction L with
  | nil =>
    intro f s hbd _ hch
    have hst : s = t := hch
    subst hst
    refine ⟨f, hbd, fun v => ?_⟩
    ring
  | cons e es ih =>
    intro f s hbd hnd hch
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hnotmem, hnd_es⟩
    rcases hch with ⟨hsrc, hch_es⟩
    let f₁ : E → ℤ := flipEdge f e
    have hbd₁ : ∀ x : E, 0 < |f₁ x| ∧ |f₁ x| < 3 := bound_flipEdge f e hbd
    have hch₁ : ResChain tail head f₁ (resDst tail head f e) t es := by
      refine (isChain_congr tail head (f₁ := f₁) (f₂ := f) ?_ _ _).mpr hch_es
      intro x hx
      have hne : x ≠ e := fun h => hnotmem (h ▸ hx)
      exact Function.update_of_ne hne _ f
    obtain ⟨f', hbd', hex'⟩ := ih f₁ (resDst tail head f e) hbd₁ hnd_es hch₁
    refine ⟨f', hbd', fun v => ?_⟩
    rw [hex' v, excess_flipEdge tail head f e v, hsrc]
    ring

theorem OMA.solution : OMA.R_opg_3_flow_conjecture_R2_H2_R1.H1 := by
  classical
  intro V E _ _ _ tail head ⟨g, hgnz, hgbal⟩
  let f₀ : E → ℤ := fun e => ((g e).val : ℤ)
  have hf₀_bd : ∀ e : E, 0 < |f₀ e| ∧ |f₀ e| < 3 := by
    intro e
    have hlt : (g e).val < 3 := (g e).val_lt
    have hne : (g e).val ≠ 0 := fun h => hgnz e ((ZMod.val_eq_zero (g e)).mp h)
    have hpos : 0 < f₀ e := by
      dsimp only [f₀]
      omega
    rw [abs_of_pos hpos]
    dsimp only [f₀]
    omega
  have hf₀_dvd : ∀ v : V, (3 : ℤ) ∣ excess tail head f₀ v := by
    intro v
    change ((3 : ℕ) : ℤ) ∣ excess tail head f₀ v
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    unfold excess
    rw [Int.cast_sub, Int.cast_sum, Int.cast_sum]
    have hcast : ∀ e : E, (f₀ e : ZMod 3) = g e := fun e => by
      dsimp only [f₀]
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    simp only [hcast]
    rw [hgbal v, sub_self]
  have hmain : ∀ N : ℕ, ∀ f : E → ℤ,
      (∀ e : E, 0 < |f e| ∧ |f e| < 3) →
      (∀ v : V, (3 : ℤ) ∣ excess tail head f v) →
      (∑ v : V, (excess tail head f v).natAbs) = N →
      ∃ f' : E → ℤ, OMA.S_opg_3_flow_conjecture.IsNowhereZeroFlow tail head 3 f' := by
    intro N
    refine Nat.strong_induction_on N ?_
    intro N ih f hbd hdvd hN
    by_cases hzero : ∀ v : V, excess tail head f v = 0
    · refine ⟨f, ?_, ?_⟩
      · intro e
        exact ⟨(hbd e).1, by exact_mod_cast (hbd e).2⟩
      · intro v
        exact sub_eq_zero.mp (hzero v)
    · have hsum0 : ∑ v : V, excess tail head f v = 0 := by
        rw [sum_excess_subset]
        refine Finset.sum_eq_zero (fun e _ => ?_)
        rw [if_pos (Finset.mem_univ _), if_pos (Finset.mem_univ _), sub_self]
      have hex_pos : ∃ s : V, 0 < excess tail head f s := by
        by_contra hnopos
        have hle0 : ∀ v : V, excess tail head f v ≤ 0 := fun v =>
          le_of_not_gt (fun hpos => hnopos ⟨v, hpos⟩)
        have hne0 : ∃ v₀ : V, excess tail head f v₀ ≠ 0 := by
          by_contra hall
          exact hzero (fun v => Classical.byContradiction (fun h => hall ⟨v, h⟩))
        rcases hne0 with ⟨v₀, hv₀⟩
        have hlt0 : excess tail head f v₀ < 0 := lt_of_le_of_ne (hle0 v₀) hv₀
        have hsum_neg : ∑ v : V, excess tail head f v < 0 := by
          have h1 : ∑ v : V, excess tail head f v < ∑ _v : V, (0 : ℤ) :=
            Finset.sum_lt_sum (fun v _ => hle0 v) ⟨v₀, Finset.mem_univ v₀, hlt0⟩
          rw [Finset.sum_const_zero] at h1
          exact h1
        omega
      rcases hex_pos with ⟨s, hs_pos⟩
      obtain ⟨t, hreach, ht_neg⟩ := exists_neg_excess_reachable tail head f s hs_pos
      have hst : s ≠ t := fun h => by rw [h] at hs_pos; omega
      obtain ⟨L, hnd, hch⟩ := exists_nodup_isChain tail head f hreach
      obtain ⟨f', hbd', hex'⟩ := flip_along_chain tail head t L f s hbd hnd hch
      have hdvd' : ∀ v : V, (3 : ℤ) ∣ excess tail head f' v := by
        intro v
        rw [hex' v]
        rcases hdvd v with ⟨k, hk⟩
        rw [hk]
        by_cases hvs : v = s <;> by_cases hvt : v = t
        · rw [if_pos hvs, if_pos hvt]; exact ⟨k, by ring⟩
        · rw [if_pos hvs, if_neg hvt]; exact ⟨k - 1, by ring⟩
        · rw [if_neg hvs, if_pos hvt]; exact ⟨k + 1, by ring⟩
        · rw [if_neg hvs, if_neg hvt]; exact ⟨k, by ring⟩
      have hs3 : 3 ≤ excess tail head f s := by
        rcases hdvd s with ⟨k, hk⟩; omega
      have ht3 : excess tail head f t ≤ -3 := by
        rcases hdvd t with ⟨k, hk⟩; omega
      have hle_abs : ∀ v : V, (excess tail head f' v).natAbs ≤ (excess tail head f v).natAbs := by
        intro v
        rw [hex' v]
        by_cases hvs : v = s
        · subst hvs
          rw [if_pos rfl, if_neg hst]
          omega
        · by_cases hvt : v = t
          · subst hvt
            rw [if_neg hvs, if_pos rfl]
            omega
          · rw [if_neg hvs, if_neg hvt, sub_zero, add_zero]
      have hlt_s : (excess tail head f' s).natAbs < (excess tail head f s).natAbs := by
        rw [hex' s, if_pos rfl, if_neg hst]
        omega
      have hlt_sum :
          (∑ v : V, (excess tail head f' v).natAbs) < ∑ v : V, (excess tail head f v).natAbs :=
        Finset.sum_lt_sum (fun v _ => hle_abs v) ⟨s, Finset.mem_univ s, hlt_s⟩
      rw [hN] at hlt_sum
      exact ih _ hlt_sum f' hbd' hdvd' rfl
  exact hmain _ f₀ hf₀_bd hf₀_dvd rfl
