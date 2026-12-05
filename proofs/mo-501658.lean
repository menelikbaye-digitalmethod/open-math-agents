import OMAStatements.S_mo_501658

open scoped ComplexOrder InnerProductSpace ContinuousMap WithCStarModule Topology
open OnePoint Filter TopologicalSpace

namespace OMA.S_mo_501658

abbrev X := OnePoint ℕ
abbrev B := C(X, ℂ)
abbrev H := C⋆ᵐᵒᵈ(B, B × B)

noncomputable section

abbrev pair : B × B ≃ H := (WithCStarModule.equiv B (B × B)).symm

@[simp] lemma pair_fst (x y : B) : (pair (x, y)).1 = x := rfl

@[simp] lemma pair_snd (x y : B) : (pair (x, y)).2 = y := rfl

def ev (p : X) (x : H) : ℂ × ℂ := (x.1 p, x.2 p)

def constant (w : ℂ × ℂ) : H :=
  pair (ContinuousMap.const X w.1, ContinuousMap.const X w.2)

@[simp] lemma ev_constant (p : X) (w : ℂ × ℂ) : ev p (constant w) = w := rfl

@[simp] lemma ev_add (p : X) (x y : H) : ev p (x + y) = ev p x + ev p y := rfl

@[simp] lemma ev_zero (p : X) : ev p (0 : H) = 0 := rfl

@[simp] lemma ev_smul (p : X) (b : B) (x : H) : ev p (b • x) = b p • ev p x := rfl

lemma ext_ev {x y : H} (h : ∀ p, ev p x = ev p y) : x = y := by
  apply pair.symm.injective
  exact Prod.ext (ContinuousMap.ext fun p => congrArg Prod.fst (h p))
    (ContinuousMap.ext fun p => congrArg Prod.snd (h p))

lemma continuous_ev (p : X) : Continuous (ev p) := by
  change Continuous (fun x : H => (x.1 p, x.2 p))
  have he : Continuous (pair.symm : H → B × B) :=
    (WithCStarModule.uniformEquiv (A := B) (E := B × B)).continuous
  exact ((ContinuousMap.evalCLM ℂ p).continuous.comp he.fst).prodMk
    ((ContinuousMap.evalCLM ℂ p).continuous.comp he.snd)

def masked (r : Bool) (a : B) : B where
  toFun := fun p => p.elim 0 fun n => if (n % 2 == 0) = r then a (n : X) - a ∞ else 0
  continuous_toFun := by
    rw [OnePoint.continuous_iff_from_nat]
    have h := (OnePoint.continuous_iff_from_nat a).mp a.continuous
    change Tendsto (fun n : ℕ => if (n % 2 == 0) = r then a (n : X) - a ∞ else 0)
      atTop (𝓝 0)
    have hd : Tendsto (fun n : ℕ => a (n : X) - a ∞) atTop (𝓝 0) := by
      simpa using h.sub (tendsto_const_nhds (x := a ∞))
    rw [Metric.tendsto_nhds] at hd ⊢
    intro ε hε
    filter_upwards [hd ε hε] with n hn
    split
    · exact hn
    · simpa using hε

@[simp] lemma masked_infty (r : Bool) (a : B) : masked r a ∞ = 0 := rfl

@[simp] lemma masked_nat (r : Bool) (a : B) (n : ℕ) :
    masked r a (n : X) = if (n % 2 == 0) = r then a (n : X) - a ∞ else 0 := rfl

def actionCoeffs (a : B) : B × B × B :=
  let c := ContinuousMap.const X (a ∞)
  let d := masked true a
  let s := (2⁻¹ : ℂ) • masked false a
  (c + d + s, s, c + s)

def action (a : B) : H →L[B] H where
  toFun x := pair ((actionCoeffs a).1 * x.1 + (actionCoeffs a).2.1 * x.2,
    (actionCoeffs a).2.1 * x.1 + (actionCoeffs a).2.2 * x.2)
  map_add' x y := by
    apply ext_ev
    intro p
    change (_, _) = (ev p ((pair (_, _)) : H) + ev p ((pair (_, _)) : H))
    ext <;> simp [ev] <;> ring
  map_smul' b x := by
    apply ext_ev
    intro p
    change (_, _) = b p • (ev p ((pair (_, _)) : H))
    ext <;> simp [ev] <;> ring
  cont := by
    have he : Continuous (pair.symm : H → B × B) :=
      (WithCStarModule.uniformEquiv (A := B) (E := B × B)).continuous
    have hp : Continuous (pair : B × B → H) :=
      (WithCStarModule.uniformEquiv (A := B) (E := B × B)).symm.continuous
    exact hp.comp (((continuous_const.mul he.fst).add (continuous_const.mul he.snd)).prodMk
      ((continuous_const.mul he.fst).add (continuous_const.mul he.snd)))

lemma ev_action_infty (a : B) (x : H) : ev ∞ (action a x) = a ∞ • ev ∞ x := by
  change
    ((actionCoeffs a).1 ∞ * x.1 ∞ + (actionCoeffs a).2.1 ∞ * x.2 ∞,
     (actionCoeffs a).2.1 ∞ * x.1 ∞ + (actionCoeffs a).2.2 ∞ * x.2 ∞) = _
  ext <;> simp [actionCoeffs, ev]

lemma ev_action_nat (a : B) (x : H) (n : ℕ) :
    ev (n : X) (action a x) =
      if n % 2 = 0 then (a (n : X) * x.1 (n : X), a ∞ * x.2 (n : X))
      else (a ∞ • ev (n : X) x +
        ((a (n : X) - a ∞) / 2) • (x.1 (n : X) + x.2 (n : X), x.1 (n : X) + x.2 (n : X))) := by
  change
    ((actionCoeffs a).1 (n : X) * x.1 (n : X) + (actionCoeffs a).2.1 (n : X) * x.2 (n : X),
     (actionCoeffs a).2.1 (n : X) * x.1 (n : X) + (actionCoeffs a).2.2 (n : X) * x.2 (n : X)) = _
  by_cases h : n % 2 = 0
  · ext <;> simp [actionCoeffs, h]
  · ext <;> simp [actionCoeffs, ev, h, div_eq_mul_inv] <;> ring


lemma action_nat_fst (a : B) (x : H) (n : ℕ) :
    (action a x).1 (n : X) =
      if n % 2 = 0 then a (n : X) * x.1 (n : X)
      else a ∞ * x.1 (n : X) +
        (a (n : X) - a ∞) / 2 * (x.1 (n : X) + x.2 (n : X)) := by
  have h := congrArg Prod.fst (ev_action_nat a x n)
  by_cases hn : n % 2 = 0 <;>
    simp only [hn, if_true, if_false] at h ⊢ <;> exact h

lemma action_nat_snd (a : B) (x : H) (n : ℕ) :
    (action a x).2 (n : X) =
      if n % 2 = 0 then a ∞ * x.2 (n : X)
      else a ∞ * x.2 (n : X) +
        (a (n : X) - a ∞) / 2 * (x.1 (n : X) + x.2 (n : X)) := by
  have h := congrArg Prod.snd (ev_action_nat a x n)
  by_cases hn : n % 2 = 0 <;>
    simp only [hn, if_true, if_false] at h ⊢ <;> exact h

@[simp] lemma constant_fst (w : ℂ × ℂ) (p : X) : (constant w).1 p = w.1 := rfl

@[simp] lemma constant_snd (w : ℂ × ℂ) (p : X) : (constant w).2 p = w.2 := rfl

@[simp] lemma inner_eval (p : X) (x y : H) :
    (inner B x y) p = (ev p y).1 * star (ev p x).1 + (ev p y).2 * star (ev p x).2 := rfl

def rho : LeftAction (A := B) (R := B) (E := H) where
  operator :=
    { toFun := action
      map_mul' a b := by
        ext x
        apply ext_ev
        intro p
        induction p using OnePoint.rec with
        | infty => simp [ev_action_infty, mul_smul]
        | coe n =>
          by_cases h : n % 2 = 0
          · simp [ev, action_nat_fst, action_nat_snd, h, mul_assoc]
          · simp only [mul_apply_eq_comp, ev, action_nat_fst,
              action_nat_snd, if_neg h, ContinuousMap.mul_apply]
            apply Prod.ext <;> dsimp <;> ring
      map_zero' := by
        ext x
        apply ext_ev
        intro p
        induction p using OnePoint.rec with
        | infty => simp [ev_action_infty]
        | coe n => by_cases h : n % 2 = 0 <;> simp [ev_action_nat, h]
      map_add' a b := by
        ext x
        apply ext_ev
        intro p
        induction p using OnePoint.rec with
        | infty => simp [ev_action_infty, add_smul]
        | coe n =>
          by_cases h : n % 2 = 0 <;>
            apply Prod.ext <;>
            simp [ev, action_nat_fst, action_nat_snd, h] <;> ring }
  scalar c a x := by
    change action (c • a) x = c • action a x
    apply ext_ev
    intro p
    induction p using OnePoint.rec with
    | infty =>
      have he : ev ∞ (c • action a x) = c • ev ∞ (action a x) := rfl
      rw [he, ev_action_infty, ev_action_infty]
      simp [smul_eq_mul, mul_smul]
    | coe n =>
      by_cases h : n % 2 = 0 <;>
        apply Prod.ext <;>
        simp [ev, action_nat_fst, action_nat_snd, h] <;> ring
  adjoint a x y := by
    change inner B (action a x) y = inner B x (action (star a) y)
    ext p
    simp only [inner_eval]
    induction p using OnePoint.rec with
    | infty => simp [ev_action_infty, star_mul, mul_comm, mul_left_comm]
    | coe n =>
      by_cases h : n % 2 = 0 <;>
        simp [ev, action_nat_fst, action_nat_snd, h] <;> ring

@[simp] lemma rho_operator (a : B) (x : H) : rho.operator a x = action a x := rfl

lemma rho_unital : rho.operator 1 = 1 := by
  change action 1 = 1
  ext x
  apply ext_ev
  intro p
  induction p using OnePoint.rec with
  | infty => simp [ev_action_infty]
  | coe n =>
    by_cases h : n % 2 = 0 <;>
      simp [ev, action_nat_fst, action_nat_snd, h]

def firstVec : H := constant (1, 0)
def secondVec : H := constant (0, 1)

def bump (n : ℕ) : B where
  toFun p := p.elim 0 fun m => if m = n then 1 else 0
  continuous_toFun := by
    apply (OnePoint.continuous_iff_from_nat _).mpr
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop n] with m hm
    change (0 : ℂ) = if m = n then 1 else 0
    rw [if_neg hm.ne']

@[simp] lemma bump_infty (n : ℕ) : bump n ∞ = 0 := rfl

@[simp] lemma bump_nat (n m : ℕ) : bump n (m : X) = if m = n then 1 else 0 := rfl

lemma even_bump_first {n : ℕ} (h : n % 2 = 0) :
    action (bump n) firstVec = bump n • firstVec := by
  apply ext_ev
  intro p
  induction p using OnePoint.rec with
  | infty => simp [ev_action_infty]
  | coe m =>
    by_cases hm : m = n
    · subst m
      simp [ev, action_nat_fst, action_nat_snd, h, firstVec]
    · by_cases hh : m % 2 = 0 <;> simp [ev_action_nat, hh, hm, firstVec]

lemma even_bump_second {n : ℕ} (h : n % 2 = 0) :
    action (bump n) secondVec = 0 := by
  apply ext_ev
  intro p
  induction p using OnePoint.rec with
  | infty => simp [ev_action_infty]
  | coe m =>
    by_cases hm : m = n
    · subst m
      simp [ev, action_nat_fst, action_nat_snd, h, secondVec]
    · by_cases hh : m % 2 = 0 <;> simp [ev, action_nat_fst, action_nat_snd, hh, hm, secondVec]

lemma odd_bump_sum {n : ℕ} (h : n % 2 ≠ 0) :
    action (bump n) (firstVec + secondVec) = bump n • (firstVec + secondVec) := by
  apply ext_ev
  intro p
  induction p using OnePoint.rec with
  | infty => simp [ev_action_infty]
  | coe m =>
    by_cases hm : m = n
    · subst m
      norm_num [ev, action_nat_fst, action_nat_snd, h, firstVec, secondVec]
    · by_cases hh : m % 2 = 0 <;>
        simp [ev, action_nat_fst, action_nat_snd, hh, hm, firstVec, secondVec]


lemma even_coordinates (T : H →L[B] H)
    (hT : ∀ a x, T (action a x) = action a (T x)) {n : ℕ} (hn : n % 2 = 0) :
    (T firstVec).2 (n : X) = 0 ∧ (T secondVec).1 (n : X) = 0 := by
  have h₁ := congrArg (fun x : H => x.2 (n : X)) (hT (bump n) firstVec)
  have h₂ := congrArg (fun x : H => x.1 (n : X)) (hT (bump n) secondVec)
  rw [even_bump_first hn, _root_.map_smul] at h₁
  rw [even_bump_second hn, map_zero] at h₂
  exact ⟨by simpa [action_nat_snd, hn] using h₁,
    by simpa [action_nat_fst, hn] using h₂.symm⟩

lemma odd_coordinates (T : H →L[B] H)
    (hT : ∀ a x, T (action a x) = action a (T x)) {n : ℕ} (hn : n % 2 ≠ 0) :
    (T firstVec).1 (n : X) + (T secondVec).1 (n : X) =
      (T firstVec).2 (n : X) + (T secondVec).2 (n : X) := by
  have h := hT (bump n) (firstVec + secondVec)
  rw [odd_bump_sum hn, _root_.map_smul] at h
  have h₁ := congrArg (fun x : H => x.1 (n : X)) h
  have h₂ := congrArg (fun x : H => x.2 (n : X)) h
  change (bump n • T (firstVec + secondVec)).1 (n : X) =
    (action (bump n) (T (firstVec + secondVec))).1 (n : X) at h₁
  change (bump n • T (firstVec + secondVec)).2 (n : X) =
    (action (bump n) (T (firstVec + secondVec))).2 (n : X) at h₂
  simp only [WithCStarModule.smul_fst, WithCStarModule.smul_snd, smul_eq_mul,
    ContinuousMap.mul_apply, bump_nat, action_nat_fst, action_nat_snd,
    if_neg hn, bump_infty, zero_mul, zero_add, sub_zero] at h₁ h₂
  simpa [map_add] using h₁.trans h₂.symm

lemma tendsto_fst (x : H) :
    Tendsto (fun n : ℕ => x.fst (n : X)) atTop (𝓝 (x.fst ∞)) :=
  (OnePoint.continuous_iff_from_nat x.fst).mp x.fst.continuous

lemma tendsto_snd (x : H) :
    Tendsto (fun n : ℕ => x.snd (n : X)) atTop (𝓝 (x.snd ∞)) :=
  (OnePoint.continuous_iff_from_nat x.snd).mp x.snd.continuous

lemma even_limit : Tendsto (fun n : ℕ => 2 * n) atTop atTop := by
  apply tendsto_atTop_atTop.mpr
  intro n
  exact ⟨n, fun j hj => by omega⟩

lemma odd_limit : Tendsto (fun n : ℕ => 2 * n + 1) atTop atTop := by
  apply tendsto_atTop_atTop.mpr
  intro n
  exact ⟨n, fun j hj => by omega⟩

lemma commutant_at_infty (T : H →L[B] H)
    (hT : ∀ a x, T (action a x) = action a (T x)) :
    ∃ c : ℂ, ev ∞ (T firstVec) = (c, 0) ∧ ev ∞ (T secondVec) = (0, c) := by
  have h₁ : (T firstVec).2 ∞ = 0 := by
    apply tendsto_nhds_unique ((tendsto_snd (T firstVec)).comp even_limit)
    exact tendsto_const_nhds.congr' (Eventually.of_forall (fun n =>
      (even_coordinates T hT (n := 2 * n) (by omega)).1.symm))
  have h₂ : (T secondVec).1 ∞ = 0 := by
    apply tendsto_nhds_unique ((tendsto_fst (T secondVec)).comp even_limit)
    exact tendsto_const_nhds.congr' (Eventually.of_forall (fun n =>
      (even_coordinates T hT (n := 2 * n) (by omega)).2.symm))
  have h₃ : (T firstVec).1 ∞ + (T secondVec).1 ∞ =
      (T firstVec).2 ∞ + (T secondVec).2 ∞ := by
    apply tendsto_nhds_unique_of_eventuallyEq
      (((tendsto_fst (T firstVec)).add (tendsto_fst (T secondVec))).comp odd_limit)
      (((tendsto_snd (T firstVec)).add (tendsto_snd (T secondVec))).comp odd_limit)
    exact Eventually.of_forall fun n => odd_coordinates T hT (n := 2 * n + 1) (by omega)
  refine ⟨(T firstVec).1 ∞, Prod.ext rfl h₁, Prod.ext h₂ ?_⟩
  change (T secondVec).2 ∞ = (T firstVec).1 ∞
  simpa [h₁, h₂] using h₃.symm

instance : SeparableSpace H := by
  let e := (WithCStarModule.uniformEquiv (A := B) (E := B × B)).symm
  exact e.surjective.denseRange.separableSpace e.continuous

lemma no_cyclic_sum : ¬ IsSummandOfCyclicSum rho := by
  rintro ⟨K, _, _, _, _, _, _, b, Q, I, S, hsplit, _, hI, hS⟩
  let T (i : Q.Index) : H →L[B] H := S.comp ((Q.proj i).comp I)
  have commute (i : Q.Index) (a : B) (x : H) :
      T i (action a x) = action a (T i x) := by
    change S (Q.proj i (I (rho.operator a x))) = rho.operator a (S (Q.proj i (I x)))
    rw [hI, Q.invariant, hS]
  have vanish (i : Q.Index) : ev ∞ (T i firstVec) = 0 := by
    obtain ⟨ξ, _, hξ⟩ := Q.cyclic i
    let L := (ℂ ∙ ev ∞ (S ξ) : Submodule ℂ (ℂ × ℂ))
    have hclosed : IsClosed (↑L : Set (ℂ × ℂ)) := Submodule.closed_of_finiteDimensional L
    let pullback : Submodule B K :=
      { carrier := {x | ev ∞ (S x) ∈ L}
        zero_mem' := by simp
        add_mem' := by
          intro x y hx hy
          change ev ∞ (S (x + y)) ∈ L
          rw [map_add, ev_add]
          exact L.add_mem hx hy
        smul_mem' := by
          intro c x hx
          change ev ∞ (S (c • x)) ∈ L
          rw [_root_.map_smul, ev_smul]
          exact L.smul_mem (c ∞) hx }
    have hspan : Submodule.span B (Set.range fun a : B => b.operator a ξ) ≤ pullback := by
      apply Submodule.span_le.mpr
      rintro _ ⟨a, rfl⟩
      change ev ∞ (S (b.operator a ξ)) ∈ L
      rw [hS, rho_operator, ev_action_infty]
      exact L.smul_mem (a ∞) (Submodule.mem_span_singleton_self _)
    have hmap : Set.MapsTo (ev ∞ ∘ S)
        (↑(Submodule.span B (Set.range fun a : B => b.operator a ξ)) : Set K)
        (↑L : Set (ℂ × ℂ)) := fun _ hx => hspan hx
    have hrange (x : H) : ev ∞ (T i x) ∈ L := by
      have hpre : Q.proj i (I x) ∈ closure
          (↑(Submodule.span B (Set.range fun a : B => b.operator a ξ)) : Set K) := by
        rw [hξ]
        exact ⟨I x, rfl⟩
      have hh := hmap.closure ((continuous_ev ∞).comp S.continuous) hpre
      rw [hclosed.closure_eq] at hh
      exact hh
    obtain ⟨c, h₁, h₂⟩ := commutant_at_infty (T i) (commute i)
    have hfirst : (c, (0 : ℂ)) ∈ L := h₁ ▸ hrange firstVec
    have hsecond : ((0 : ℂ), c) ∈ L := h₂ ▸ hrange secondVec
    obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp hfirst
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hsecond
    have hs₁ : s * (ev ∞ (S ξ)).1 = c := congrArg Prod.fst hs
    have ht₁ : t * (ev ∞ (S ξ)).1 = 0 := congrArg Prod.fst ht
    have ht₂ : t * (ev ∞ (S ξ)).2 = c := congrArg Prod.snd ht
    have hc : c = 0 := by
      rcases mul_eq_zero.mp ht₁ with ht | hw
      · simpa [ht] using ht₂.symm
      · simpa [hw] using hs₁.symm
    rw [h₁, hc]
    rfl
  let evAdd : H →+ (ℂ × ℂ) :=
    { toFun := ev ∞
      map_zero' := ev_zero ∞
      map_add' := ev_add ∞ }
  have hsum := ((S.hasSum (Q.sum (I firstVec))).map evAdd (continuous_ev ∞))
  have hzero : HasSum (fun _ : Q.Index => (0 : ℂ × ℂ)) (ev ∞ firstVec) := by
    have heq : (fun i => (evAdd ∘ (fun j => S (Q.proj j (I firstVec)))) i) =
        (fun _ : Q.Index => (0 : ℂ × ℂ)) := funext vanish
    change HasSum (fun i => evAdd (S (Q.proj i (I firstVec)))) (ev ∞ (S (I firstVec))) at hsum
    rw [hsplit] at hsum
    exact heq ▸ hsum
  have h₀ := hzero.unique hasSum_zero
  exact one_ne_zero (congrArg Prod.fst h₀)

end
end OMA.S_mo_501658

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_501658.main) := by
  intro h
  open OMA.S_mo_501658 in
  exact no_cyclic_sum (h B B H rho rho_unital)
