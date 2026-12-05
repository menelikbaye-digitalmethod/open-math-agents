import OMAStatements.S_mse_1054560

open Polynomial Filter OMA.S_mse_1054560

namespace OMA.Mse1054560Proof

noncomputable def restrictFamily (F : Finset ℤ[X]) (a b : ℤ) : Finset ℤ[X] :=
  F.image fun f => f.comp (C a * X + C b)

theorem affineGrowth {a : ℤ} (ha : 0 < a) (b : ℤ) :
    Tendsto (fun x : ℤ => a*x+b) atTop atTop := by
  apply tendsto_atTop.2
  intro k
  filter_upwards [eventually_ge_atTop (max 0 (k-b))] with x hx
  have hx0 : 0 ≤ x := le_trans (le_max_left _ _) hx
  have hxk : k-b ≤ x := le_trans (le_max_right _ _) hx
  nlinarith [mul_nonneg (show 0 ≤ a-1 by omega) hx0]

theorem linearGrowth {f : ℤ[X]} (hf : linearForm f) : growing f := by
  obtain ⟨a,b,ha,rfl⟩ := hf
  simpa [growing] using affineGrowth (show (0 : ℤ) < a by exact_mod_cast ha) (b : ℤ)

theorem restrictLinear {F : Finset ℤ[X]} (hF : dicksonFamily F)
    {a b : ℤ} (ha : 0 < a) (hb : 0 ≤ b) : dicksonFamily (restrictFamily F a b) := by
  intro q hq
  obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨s,t,hs,rfl⟩ := hF f hf
  refine ⟨s*a.toNat, s*b.toNat+t, Nat.mul_pos hs (by omega), ?_⟩
  simp [add_comp, mul_comp, Int.toNat_of_nonneg ha.le, Int.toNat_of_nonneg hb,
    Nat.cast_mul, Nat.cast_add, mul_add, ← mul_assoc, add_assoc]

theorem restrictBunyakovsky {F : Finset ℤ[X]} (hF : bunyakovskyFamily F)
    {a b : ℤ} (ha : 0 < a) : bunyakovskyFamily (restrictFamily F a b) := by
  obtain ⟨f,rfl,hgrow,hirr⟩ := hF
  let L : ℤ[X] := C a * X + C b
  refine ⟨f.comp L, by simp [restrictFamily, L], ?_, ?_⟩
  · simpa [growing, L, eval_comp, Function.comp_def] using hgrow.comp (affineGrowth ha b)
  · let _ : Invertible (a : ℚ) := invertibleOfNonzero (by exact_mod_cast ha.ne')
    let e := algEquivCMulXAddC (a : ℚ) (b : ℚ)
    have hi : Irreducible (e (f.map (Int.castRingHom ℚ))) :=
      (MulEquiv.irreducible_iff e.toRingEquiv.toMulEquiv).2 hirr
    simpa [e, L, map_comp, algEquivCMulXAddC_apply, ← comp_eq_aeval] using hi

def validOn (F : Finset ℤ[X]) (a b : ℤ) : Prop :=
  ∀ q : ℕ, q.Prime → ∃ x : ℤ, ∀ f ∈ F, ¬ (q : ℤ) ∣ f.eval (a*x+b)

theorem admissibleImage {F : Finset ℤ[X]} {a b : ℤ} (h : validOn F a b) :
    admissible (restrictFamily F a b) := by
  intro q hq
  obtain ⟨x,hx⟩ := h q hq
  refine ⟨x, ?_⟩
  intro g hg
  obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hg
  simpa [eval_comp] using hx f hf

theorem evalCongr {u v m : ℤ} (h : u ≡ v [ZMOD m]) (f : ℤ[X]) :
    f.eval u ≡ f.eval v [ZMOD m] :=
  Int.modEq_iff_dvd.mpr (h.dvd.trans (sub_dvd_eval_sub v u f))

theorem distinctPrime {p : ℕ} (hp : p.Prime) {z : ℤ} (hz : positivePrime z)
    (hne : z ≠ (p : ℤ)) : ¬ (p : ℤ) ∣ z := by
  obtain ⟨q,hq,rfl⟩ := hz
  intro hd
  exact hne (by exact_mod_cast ((Nat.prime_dvd_prime_iff_eq hp hq).mp
    (Int.natCast_dvd_natCast.mp hd)).symm)

theorem refineValid {F : Finset ℤ[X]} {a b t : ℤ} {p : ℕ} (hp : p.Prime)
    (h : validOn F a b) (ht : ∀ f ∈ F, ¬ (p : ℤ) ∣ f.eval (a*t+b)) :
    validOn F (a*p) (a*t+b) := by
  intro q hq
  by_cases heq : p = q
  · subst q
    exact ⟨0, by simpa using ht⟩
  obtain ⟨y,hy⟩ := h q hq
  obtain ⟨u,hu⟩ := Int.mod_coprime ((Nat.coprime_primes hp hq).2 heq)
  refine ⟨u*(y-t), ?_⟩
  have hxy : (a*(p : ℤ))*(u*(y-t))+(a*t+b) ≡ a*y+b [ZMOD (q : ℤ)] := by
    convert ((hu.mul_right (y-t)).mul_left a).add_right (a*t+b) using 1 <;> ring
  exact fun f hf hd => hy f hf ((evalCongr hxy f).dvd_iff.mp hd)

theorem eventuallyDistinct {F : Finset ℤ[X]} {g : ℤ[X]} (hg : g ∉ F) :
    ∀ᶠ x : ℤ in atTop, ∀ f ∈ F, f.eval x ≠ g.eval x := by
  apply (eventually_all_finset F).2
  intro f hf
  have hfg : f ≠ g := fun e => hg (e ▸ hf)
  have h := (finite_setOfPred_isRoot (sub_ne_zero.mpr hfg)).compl_mem_cofinite
  simpa [Set.mem_compl_iff, IsRoot, sub_eq_zero] using atTop_le_cofinite h

-- An admissible progression keeps supplying prime values. Each refinement
-- fixes one extra composite value throughout a tail of a subprogression.
theorem solveOn (F G : Finset ℤ[X])
    (base : ∀ a b : ℤ, 0 < a → 0 ≤ b → validOn F a b →
      ∃ᶠ x : ℤ in atTop, realizes F ∅ (a*x+b))
    (disj : Disjoint F G) (growth : ∀ g ∈ G, growing g)
    (a b : ℤ) (ha : 0 < a) (hb : 0 ≤ b) (hv : validOn F a b) :
    ∃ᶠ x : ℤ in atTop, realizes F G (a*x+b) := by
  classical
  induction G using Finset.induction_on generalizing a b with
  | empty => exact base a b ha hb hv
  | @insert g G hg ih =>
    have dG : Disjoint F G := disj.mono_right (Finset.subset_insert _ _)
    have dgf : g ∉ F := fun h => Finset.disjoint_left.mp disj h (Finset.mem_insert_self _ _)
    have gG : ∀ s ∈ G, growing s := fun s hs => growth s (Finset.mem_insert_of_mem hs)
    have gg : growing g := growth g (Finset.mem_insert_self _ _)
    have prev := ih dG gG a b ha hb hv
    by_contra no
    have notAll := not_frequently.mp no
    have hlarge := (gg.comp (affineGrowth ha b)).eventually (eventually_gt_atTop (1 : ℤ))
    have hdiff := (affineGrowth ha b).eventually (eventuallyDistinct dgf)
    obtain ⟨t, ⟨⟨⟨⟨ht,hn⟩,hbig⟩,hne⟩,ht0⟩⟩ :=
      ((((prev.and_eventually notAll).and_eventually hlarge).and_eventually hdiff).and_eventually
        (eventually_ge_atTop (0 : ℤ))).exists
    have hpos : positivePrime (g.eval (a*t+b)) := by
      by_contra h
      apply hn
      refine ⟨ht.1, ?_⟩
      intro s hs
      rcases Finset.mem_insert.mp hs with he | hs
      · subst s
        exact ⟨hbig, h⟩
      · exact ht.2 s hs
    obtain ⟨p,hp,hpval⟩ := hpos
    have ppos : 0 < (p : ℤ) := by exact_mod_cast hp.pos
    have avoid : ∀ f ∈ F, ¬ (p : ℤ) ∣ f.eval (a*t+b) := by
      intro f hf
      apply distinctPrime hp (ht.1 f hf)
      simpa only [← hpval] using hne f hf
    have hv' := refineValid hp hv avoid
    have slope := mul_pos ha ppos
    have origin := add_nonneg (mul_nonneg ha.le ht0) hb
    have nextSol := ih dG gG (a*p) (a*t+b) slope origin hv'
    have beyond := (gg.comp (affineGrowth slope (a*t+b))).eventually
      (eventually_gt_atTop (p : ℤ))
    apply no
    apply (affineGrowth ppos t).frequently
    apply (nextSol.and_eventually beyond).mono
    rintro k ⟨hk,hbound⟩
    have arg : a*((p : ℤ)*k+t)+b = (a*p)*k+(a*t+b) := by ring
    change realizes F (insert g G) (a*((p : ℤ)*k+t)+b)
    rw [arg]
    refine ⟨hk.1, ?_⟩
    intro s hs
    rcases Finset.mem_insert.mp hs with he | hs
    · subst s
      have modArg : (a*(p : ℤ))*k+(a*t+b) ≡ a*t+b [ZMOD (p : ℤ)] := by
        apply Int.modEq_iff_dvd.mpr
        exact ⟨-(a*k), by ring⟩
      have divides := (evalCongr modArg g).dvd_iff.mpr (show (p : ℤ) ∣ g.eval (a*t+b) by rw [hpval])
      change (p : ℤ) < g.eval ((a*p)*k+(a*t+b)) at hbound
      have two : 2 ≤ (p : ℤ) := by exact_mod_cast hp.two_le
      exact ⟨by omega, fun h => distinctPrime hp h (ne_of_gt hbound) divides⟩
    · exact hk.2 s hs

theorem equivalence (family : Finset ℤ[X] → Prop) (form : ℤ[X] → Prop)
    (closed : ∀ F, family F → ∀ a b : ℤ, 0 < a → 0 ≤ b →
      family (restrictFamily F a b)) (grow : ∀ g, form g → growing g) :
    ordinary family ↔ withComposites family form := by
  constructor
  · intro hord F G hF had hdis hform
    have base (a b : ℤ) (ha : 0 < a) (hb : 0 ≤ b) (hv : validOn F a b) :
        ∃ᶠ x : ℤ in atTop, realizes F ∅ (a*x+b) := by
      apply (hord _ (closed F hF a b ha hb) (admissibleImage hv)).mono
      intro x hx
      refine ⟨?_, by simp⟩
      intro f hf
      have hh := hx.1 _ (Finset.mem_image_of_mem (fun f : ℤ[X] => f.comp (C a * X + C b)) hf)
      simpa [eval_comp] using hh
    have v : validOn F 1 0 := by simpa [validOn, admissible] using had
    simpa using solveOn F G base hdis (fun g hg => grow g (hform g hg))
      1 0 (by decide) (by decide) v
  · intro hm F hF ha
    exact hm F ∅ hF ha (by simp) (by simp)

end OMA.Mse1054560Proof

open OMA.Mse1054560Proof

theorem OMA.solution : type_of% @OMA.S_mse_1054560.main := by
  exact ⟨equivalence dicksonFamily linearForm
      (fun _ h _ _ ha hb => restrictLinear h ha hb) (fun _ h => linearGrowth h),
    equivalence bunyakovskyFamily growing
      (fun _ h _ _ ha _ => restrictBunyakovsky h ha) (fun _ h => h)⟩
