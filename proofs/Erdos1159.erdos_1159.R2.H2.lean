import OMAReductions.R_Erdos1159_erdos_1159_R2

/-!
# Private transversals in finite projective planes

The finite counting argument from Theorem 3 of Wanless and Wood
(`https://arxiv.org/abs/2008.00775`) applies to assignments of private points to the holes.
An assignment is forbidden when `2s+3` holes choose their intersections with the same outside line.
-/

open Finset
open scoped Classical

namespace Loop4.Erdos1159

variable {V C R : Type*} [Fintype V] [Fintype C] [DecidableEq V]

private def restrict (s : Finset V) (f : V → Option C) : V → Option C :=
  fun x => if x ∈ s then f x else none

private def Valid (allowed : V → Finset C) (s : Finset V) (f : V → Option C) : Prop :=
  (∀ x ∈ s, ∃ c ∈ allowed x, f x = some c) ∧ ∀ x ∉ s, f x = none

private def Matches (scope : R → Finset V) (pattern : R → V → Option C)
    (f : V → Option C) (r : R) : Prop :=
  ∀ x ∈ scope r, f x = pattern r x

private noncomputable def good (allowed : V → Finset C) (scope : R → Finset V)
    (pattern : R → V → Option C) (s : Finset V) : Finset (V → Option C) := by
  classical
  exact univ.filter fun f => Valid allowed s f ∧
    ∀ r, scope r ⊆ s → ¬ Matches scope pattern f r

private theorem mem_good {allowed : V → Finset C} {scope : R → Finset V}
    {pattern : R → V → Option C} {s : Finset V} {f : V → Option C} :
    f ∈ good allowed scope pattern s ↔ Valid allowed s f ∧
      ∀ r, scope r ⊆ s → ¬ Matches scope pattern f r := by
  classical
  simp [good]

private theorem restrict_good {allowed : V → Finset C} {scope : R → Finset V}
    {pattern : R → V → Option C} {s t : Finset V} {f : V → Option C}
    (hsub : s ⊆ t) (hf : f ∈ good allowed scope pattern t) :
    restrict s f ∈ good allowed scope pattern s := by
  obtain ⟨⟨hv, _⟩, hg⟩ := mem_good.mp hf
  refine mem_good.mpr ⟨⟨?_, ?_⟩, ?_⟩
  · intro x hx
    simpa only [restrict, if_pos hx] using hv x (hsub hx)
  · intro x hx
    simp [restrict, hx]
  · intro r hr hmatch
    apply hg r (hr.trans hsub)
    intro x hx
    simpa only [restrict, if_pos (hr hx)] using hmatch x hx

private noncomputable def extensions (allowed : V → Finset C) (scope : R → Finset V)
    (pattern : R → V → Option C) (s : Finset V) (v : V) : Finset (V → Option C) := by
  classical
  exact univ.filter fun f => Valid allowed s f ∧
    restrict (s.erase v) f ∈ good allowed scope pattern (s.erase v)

private theorem mem_extensions {allowed : V → Finset C} {scope : R → Finset V}
    {pattern : R → V → Option C} {s : Finset V} {v : V} {f : V → Option C} :
    f ∈ extensions allowed scope pattern s v ↔ Valid allowed s f ∧
      restrict (s.erase v) f ∈ good allowed scope pattern (s.erase v) := by
  classical
  simp [extensions]

/-- A bad extension matching a fixed pattern is determined by its values outside that pattern. -/
theorem card_bad_fiber_le (allowed : V → Finset C) (scope : R → Finset V)
    (pattern : R → V → Option C) (s : Finset V) (v : V) (r : R) (hv : v ∈ scope r) :
    ((extensions allowed scope pattern s v).filter
      (fun f => Matches scope pattern f r)).card ≤ (good allowed scope pattern (s \ scope r)).card := by
  classical
  apply card_le_card_of_injOn (restrict (s \ scope r))
  · intro f hf
    have hext := (mem_extensions.mp (mem_filter.mp hf).1).2
    have hsub : s \ scope r ⊆ s.erase v := by
      intro x hx
      obtain ⟨hxs, hxr⟩ := mem_sdiff.mp hx
      exact mem_erase.mpr ⟨fun h => hxr (h.symm ▸ hv), hxs⟩
    have hgood := restrict_good hsub hext
    have heq : restrict (s \ scope r) (restrict (s.erase v) f) = restrict (s \ scope r) f := by
      funext x
      by_cases hx : x ∈ s \ scope r
      · simp [restrict, hx, hsub hx]
      · simp [restrict, hx]
    exact heq ▸ hgood
  · intro f hf g hg heq
    obtain ⟨hfext, hfr⟩ := mem_filter.mp hf
    obtain ⟨hgext, hgr⟩ := mem_filter.mp hg
    funext x
    by_cases hxr : x ∈ scope r
    · exact (hfr x hxr).trans (hgr x hxr).symm
    by_cases hxs : x ∈ s
    · simpa only [restrict, if_pos (mem_sdiff.mpr ⟨hxs, hxr⟩)] using congrFun heq x
    · exact ((mem_extensions.mp hfext).1.2 x hxs).trans ((mem_extensions.mp hgext).1.2 x hxs).symm

theorem card_extensions_ge (allowed : V → Finset C) (scope : R → Finset V)
    (pattern : R → V → Option C) (s : Finset V) (v : V) (hv : v ∈ s) :
    (good allowed scope pattern (s.erase v)).card * (allowed v).card ≤
      (extensions allowed scope pattern s v).card := by
  classical
  rw [← card_product]
  apply card_le_card_of_injOn (fun z : (V → Option C) × C => Function.update z.1 v (some z.2))
  · rintro ⟨f, c⟩ hfc
    obtain ⟨hf, hc⟩ := mem_product.mp hfc
    have hfValid : Valid allowed (s.erase v) f := (mem_good.mp hf).1
    refine mem_extensions.mpr ⟨⟨?_, ?_⟩, ?_⟩
    · intro x hx
      by_cases hxv : x = v
      · subst x
        exact ⟨c, hc, Function.update_self v (some c) f⟩
      · obtain ⟨a, ha, hfa⟩ := hfValid.1 x (mem_erase.mpr ⟨hxv, hx⟩)
        exact ⟨a, ha, by simpa [Function.update_of_ne hxv] using hfa⟩
    · intro x hx
      have hxv : x ≠ v := ne_of_mem_of_not_mem hv hx |>.symm
      change Function.update f v (some c) x = none
      rw [Function.update_of_ne hxv]
      exact hfValid.2 x fun hm => hx (mem_erase.mp hm).2
    · have heq : restrict (s.erase v) (Function.update f v (some c)) = f := by
        funext x
        by_cases hx : x ∈ s.erase v
        · simp [restrict, hx, Function.update_of_ne (mem_erase.mp hx).1]
        · simpa only [restrict, if_neg hx] using (hfValid.2 x hx).symm
      rw [heq]
      exact hf
  · rintro ⟨f, c⟩ hfc ⟨g, d⟩ hgd heq
    have hf := (mem_good.mp (mem_product.mp hfc).1).1
    have hg := (mem_good.mp (mem_product.mp hgd).1).1
    apply Prod.ext
    · funext x
      by_cases hx : x = v
      · subst x
        exact (hf.2 v (notMem_erase v s)).trans (hg.2 v (notMem_erase v s)).symm
      · simpa [Function.update_of_ne hx] using congrFun heq x
    · simpa using congrFun heq v

private noncomputable def relevant [Fintype R] (scope : R → Finset V) (s : Finset V) (v : V) :
    Finset R := univ.filter fun r => v ∈ scope r ∧ scope r ⊆ s

theorem card_extensions_le [Fintype R] (allowed : V → Finset C) (scope : R → Finset V)
    (pattern : R → V → Option C) (s : Finset V) (v : V) :
    (extensions allowed scope pattern s v).card ≤ (good allowed scope pattern s).card +
      ∑ r ∈ relevant scope s v, (good allowed scope pattern (s \ scope r)).card := by
  classical
  let bad : R → Finset (V → Option C) := fun r =>
    (extensions allowed scope pattern s v).filter (fun f => Matches scope pattern f r)
  have hcover : extensions allowed scope pattern s v ⊆
      good allowed scope pattern s ∪ (relevant scope s v).biUnion bad := by
    intro f hf
    by_cases hg : f ∈ good allowed scope pattern s
    · exact mem_union_left _ hg
    obtain ⟨hvalid, hpre⟩ := mem_extensions.mp hf
    have hn : ¬ ∀ r, scope r ⊆ s → ¬ Matches scope pattern f r :=
      fun hall => hg (mem_good.mpr ⟨hvalid, hall⟩)
    push Not at hn
    obtain ⟨r, hrs, hrmatch⟩ := hn
    have hrv : v ∈ scope r := by
      by_contra hvr
      have hsub : scope r ⊆ s.erase v := fun x hx => mem_erase.mpr
        ⟨fun h => hvr (h ▸ hx), hrs hx⟩
      apply (mem_good.mp hpre).2 r hsub
      intro x hx
      simpa only [restrict, if_pos (hsub hx)] using hrmatch x hx
    exact mem_union_right _ (mem_biUnion.mpr
      ⟨r, by simp [relevant, hrv, hrs], mem_filter.mpr ⟨hf, hrmatch⟩⟩)
  calc
    _ ≤ (good allowed scope pattern s ∪ (relevant scope s v).biUnion bad).card := card_le_card hcover
    _ ≤ (good allowed scope pattern s).card + ((relevant scope s v).biUnion bad).card := card_union_le ..
    _ ≤ (good allowed scope pattern s).card + ∑ r ∈ relevant scope s v, (bad r).card :=
      Nat.add_le_add_left card_biUnion_le _
    _ ≤ _ := Nat.add_le_add_left (sum_le_sum fun r hr =>
      card_bad_fiber_le allowed scope pattern s v r ((mem_filter.mp hr).2.1)) _

omit [Fintype V] in
private theorem growth_iterate {g : Finset V → ℚ} {β : ℚ} (hβ : 0 ≤ β)
    {s t : Finset V} (hst : s ⊆ t)
    (hstep : ∀ u ⊆ t, ∀ v ∈ u, β * g (u.erase v) ≤ g u) :
    β ^ (t.card - s.card) * g s ≤ g t := by
  revert hst hstep
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    intro hst hstep
    by_cases heq : s = t
    · simp [heq]
    obtain ⟨v, hv, hvs⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hst, heq⟩)
    have hsub : s ⊆ t.erase v := fun x hx => mem_erase.mpr ⟨fun h => hvs (h ▸ hx), hst hx⟩
    have hprev := ih (t.erase v) (erase_ssubset hv) hsub
      (fun u hu => hstep u (hu.trans (erase_subset _ _)))
    have hc := card_erase_add_one hv
    have hle := card_le_card hsub
    have hpow : t.card - s.card = (t.erase v).card - s.card + 1 := by omega
    calc
      _ = β * (β ^ ((t.erase v).card - s.card) * g s) := by rw [hpow, pow_succ']; ring
      _ ≤ β * g (t.erase v) := mul_le_mul_of_nonneg_left hprev hβ
      _ ≤ g t := hstep t Subset.rfl v hv

private noncomputable def degree [Fintype R] (scope : R → Finset V) (v : V) : ℕ :=
  (univ.filter (fun r => v ∈ scope r)).card

/-- Finite uniform-scope forbidden patterns admit an assignment under the local counting bound. -/
theorem exists_assignment [Fintype R] (allowed : V → Finset C) (scope : R → Finset V)
    (pattern : R → V → Option C) (rank : ℕ) {β : ℚ} (hβ : 0 < β)
    (hscope : ∀ r, (scope r).card = rank + 1)
    (hbudget : ∀ v, β + (degree scope v : ℚ) / β ^ rank ≤ (allowed v).card) :
    ∃ f : V → Option C, Valid allowed univ f ∧ ∀ r, ¬ Matches scope pattern f r := by
  classical
  let g : Finset V → ℚ := fun s => (good allowed scope pattern s).card
  have hnonneg (s : Finset V) : 0 ≤ g s := Nat.cast_nonneg _
  have hgrow (s : Finset V) : ∀ v ∈ s, β * g (s.erase v) ≤ g s := by
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      intro v hv
      let t := s.erase v
      have hsmall : t ⊂ s := erase_ssubset hv
      have hfiber (r : R) (hr : r ∈ relevant scope s v) :
          g (s \ scope r) ≤ g t / β ^ rank := by
        obtain ⟨hrv, hrs⟩ := (mem_filter.mp hr).2
        have hsub : s \ scope r ⊆ t := fun x hx => mem_erase.mpr
          ⟨fun h => (mem_sdiff.mp hx).2 (h.symm ▸ hrv), (mem_sdiff.mp hx).1⟩
        have hiter := growth_iterate (g := g) hβ.le hsub
          (fun u hu => ih u (Finset.ssubset_of_subset_of_ssubset hu hsmall))
        have htsize : t.card + 1 = s.card := card_erase_add_one hv
        have hssize := card_sdiff_add_card_eq_card hrs
        have hpower : t.card - (s \ scope r).card = rank := by
          rw [hscope] at hssize
          omega
        rw [hpower] at hiter
        exact (le_div_iff₀ (pow_pos hβ _)).2 (by simpa only [mul_comm] using hiter)
      have hdeg : (relevant scope s v).card ≤ degree scope v := card_le_card fun r hr =>
        mem_filter.mpr ⟨mem_univ r, (mem_filter.mp hr).2.1⟩
      have hsum : (∑ r ∈ relevant scope s v, g (s \ scope r)) ≤
          (degree scope v : ℚ) * (g t / β ^ rank) := by
        calc
          _ ≤ ∑ _r ∈ relevant scope s v, g t / β ^ rank := sum_le_sum hfiber
          _ = (relevant scope s v).card * (g t / β ^ rank) := by simp [nsmul_eq_mul]
          _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hdeg)
            (div_nonneg (hnonneg t) (pow_nonneg hβ.le _))
      have hlower : g t * (allowed v).card ≤ ((extensions allowed scope pattern s v).card : ℚ) := by
        simp only [g, t]
        exact_mod_cast card_extensions_ge allowed scope pattern s v hv
      have hupper : ((extensions allowed scope pattern s v).card : ℚ) ≤
          g s + ∑ r ∈ relevant scope s v, g (s \ scope r) := by
        simp only [g]
        exact_mod_cast card_extensions_le allowed scope pattern s v
      have hbudget' := mul_le_mul_of_nonneg_right (hbudget v) (hnonneg t)
      have hmul : (degree scope v : ℚ) * (g t / β ^ rank) =
          ((degree scope v : ℚ) / β ^ rank) * g t := by ring
      rw [hmul] at hsum
      rw [add_mul] at hbudget'
      linarith only [hsum, hlower, hupper, hbudget', mul_comm (g t) (allowed v).card]
  have hempty : (fun _ : V => (none : Option C)) ∈ good allowed scope pattern ∅ := by
    refine mem_good.mpr ⟨⟨by simp, by simp⟩, ?_⟩
    intro r hr _
    have hc := card_le_card hr
    rw [hscope] at hc
    simp at hc
  have hbase : 0 < g ∅ := by
    simp only [g]
    exact_mod_cast card_pos.mpr ⟨_, hempty⟩
  have hpos : 0 < g univ := (mul_pos (pow_pos hβ _) hbase).trans_le
    (growth_iterate hβ.le (empty_subset _) (fun u _ => hgrow u))
  have hcard : 0 < (good allowed scope pattern univ).card := by
    simp only [g] at hpos
    exact_mod_cast hpos
  obtain ⟨f, hf⟩ := card_pos.mp hcard
  exact ⟨f, (mem_good.mp hf).1, fun r => (mem_good.mp hf).2 r (subset_univ _)⟩

end Loop4.Erdos1159

namespace Loop4.Erdos1159

theorem transversal_budget {q h A s : ℕ} (hA : 0 < A)
    (hq : 4 ^ (2 * s + 2) * A ^ 2 ≤ q) (hh : h ^ (s + 1) ≤ A * q ^ s) :
    0 < (q : ℚ) / 2 ∧
      (q : ℚ) / 2 + ((q : ℚ) ^ 2 + q + 1) * (h : ℚ) ^ (2 * s + 2) /
        ((q : ℚ) / 2) ^ (2 * s + 2) ≤ (q : ℚ) + 2 - h := by
  let r := 2 * s + 2
  have hr : 2 ≤ r := by omega
  have hr' : 2 * (s + 1) = r := by omega
  have ha : (1 : ℚ) ≤ A := by exact_mod_cast hA
  have hQ : (4 : ℚ) ^ r * (A : ℚ) ^ 2 ≤ (q : ℚ) := by exact_mod_cast hq
  have hH : (h : ℚ) ^ (s + 1) ≤ (A : ℚ) * (q : ℚ) ^ s := by exact_mod_cast hh
  have hA2 : (A : ℚ) ≤ (A : ℚ) ^ 2 := by nlinarith only [ha]
  have hq16 : (16 : ℚ) ≤ q := by
    have hpow : (16 : ℚ) ≤ (4 : ℚ) ^ r := by
      have h := pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 4) hr
      norm_num at h ⊢
      exact h
    have hone : (1 : ℚ) ≤ (A : ℚ) ^ 2 := ha.trans hA2
    calc
      _ ≤ (4 : ℚ) ^ r := hpow
      _ ≤ _ := (le_mul_of_one_le_right (by positivity) hone).trans hQ
  have hβ : 0 < (q : ℚ) / 2 := by linarith only [hq16]
  refine ⟨hβ, ?_⟩
  have h16 : (16 : ℚ) ^ (s + 1) = (4 : ℚ) ^ r := by
    calc
      _ = ((4 : ℚ) ^ 2) ^ (s + 1) := by norm_num
      _ = _ := by rw [← pow_mul, hr']
  have hscaled : (16 : ℚ) ^ (s + 1) * A ≤ (q : ℚ) := by
    rw [h16]
    exact (mul_le_mul_of_nonneg_left hA2 (by positivity)).trans hQ
  have hsbound : (16 * (h : ℚ)) ^ (s + 1) ≤ (q : ℚ) ^ (s + 1) := by
    rw [mul_pow, pow_succ' (q : ℚ) s]
    exact (mul_le_mul_of_nonneg_left hH (by positivity)).trans (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hscaled (by positivity))
  have hsmall : 16 * (h : ℚ) ≤ (q : ℚ) :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) (Nat.succ_ne_zero s)).mp hsbound
  have hH2 : (h : ℚ) ^ r ≤ (A : ℚ) ^ 2 * (q : ℚ) ^ (2 * s) := by
    have h := pow_le_pow_left₀ (by positivity) hH 2
    rwa [← pow_mul, mul_pow, ← pow_mul, mul_comm (s + 1) 2, hr', mul_comm s 2] at h
  have hprod : (q : ℚ) ^ 2 * (h : ℚ) ^ r ≤ (A : ℚ) ^ 2 * (q : ℚ) ^ r := by
    calc
      _ ≤ (q : ℚ) ^ 2 * ((A : ℚ) ^ 2 * (q : ℚ) ^ (2 * s)) :=
        mul_le_mul_of_nonneg_left hH2 (by positivity)
      _ = _ := by dsimp [r]; rw [pow_add]; ring
  have hrestore : (2 : ℚ) ^ r * ((q : ℚ) / 2) ^ r = (q : ℚ) ^ r := by
    rw [← mul_pow]
    congr 1
    ring
  have hratio : (q : ℚ) ^ 2 * (h : ℚ) ^ r / ((q : ℚ) / 2) ^ r ≤
      (A : ℚ) ^ 2 * (2 : ℚ) ^ r := by
    apply (div_le_iff₀ (pow_pos hβ r)).mpr
    rw [mul_assoc, hrestore]
    exact hprod
  have h2pow : (4 : ℚ) ≤ (2 : ℚ) ^ r := by
    have h := pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) hr
    norm_num at h ⊢
    exact h
  have h4pow : (4 : ℚ) ^ r = (2 : ℚ) ^ r * (2 : ℚ) ^ r := by rw [← mul_pow]; norm_num
  have hcap : (A : ℚ) ^ 2 * (2 : ℚ) ^ r ≤ (q : ℚ) / 4 := by
    have h := mul_le_mul_of_nonneg_right h2pow (show 0 ≤ (2 : ℚ) ^ r * (A : ℚ) ^ 2 by positivity)
    rw [h4pow] at hQ
    have h' : (4 : ℚ) * ((A : ℚ) ^ 2 * (2 : ℚ) ^ r) ≤ (q : ℚ) := by
      calc
        _ = 4 * ((2 : ℚ) ^ r * (A : ℚ) ^ 2) := by ring
        _ ≤ (2 : ℚ) ^ r * ((2 : ℚ) ^ r * (A : ℚ) ^ 2) := h
        _ ≤ _ := by rwa [← mul_assoc]
    linarith only [h']
  have hgeometry : (q : ℚ) ^ 2 + q + 1 ≤ (5 / 4 : ℚ) * (q : ℚ) ^ 2 := by
    have h : 0 ≤ (q : ℚ) * ((q : ℚ) - 16) := mul_nonneg (by positivity) (sub_nonneg.mpr hq16)
    nlinarith only [h, hq16]
  have hdegree : ((q : ℚ) ^ 2 + q + 1) * (h : ℚ) ^ r / ((q : ℚ) / 2) ^ r ≤
      (5 / 16 : ℚ) * (q : ℚ) := by
    calc
      _ ≤ ((5 / 4 : ℚ) * (q : ℚ) ^ 2) * (h : ℚ) ^ r / ((q : ℚ) / 2) ^ r :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hgeometry (by positivity)) (by positivity)
      _ = (5 / 4 : ℚ) * ((q : ℚ) ^ 2 * (h : ℚ) ^ r / ((q : ℚ) / 2) ^ r) := by ring
      _ ≤ (5 / 4 : ℚ) * ((q : ℚ) / 4) := mul_le_mul_of_nonneg_left (hratio.trans hcap) (by norm_num)
      _ = _ := by ring
  linarith only [hdegree, hsmall, hq16]

end Loop4.Erdos1159

open Configuration Finset
open scoped Classical

namespace Loop4.Erdos1159

section Incidence

variable {P L : Type*} [Membership P L] [HasPoints P L]

private noncomputable def intersection (l m : L) (h : l ≠ m) : P :=
  Classical.choose (HasPoints.existsUnique_point P L l m h).exists

private theorem intersection_mem (l m : L) (h : l ≠ m) :
    intersection (P := P) l m h ∈ l ∧ intersection (P := P) l m h ∈ m :=
  Classical.choose_spec (HasPoints.existsUnique_point P L l m h).exists

private theorem eq_intersection {p : P} {l m : L} (h : l ≠ m) (hl : p ∈ l) (hm : p ∈ m) :
    p = intersection (P := P) l m h :=
  (HasPoints.existsUnique_point P L l m h).unique ⟨hl, hm⟩ (intersection_mem l m h)

variable [Fintype P]

private noncomputable def blocked (H : Finset L) (l : H) : Finset P :=
  (H.erase l.val).attach.image fun m => intersection (P := P) l.val m.val (mem_erase.mp m.prop).1.symm

private noncomputable def choices (H : Finset L) (l : H) : Finset P :=
  (univ.filter (fun p : P => p ∈ l.val)) \ blocked (P := P) H l

private theorem choices_private {H : Finset L} {l : H} {p : P} (hp : p ∈ choices H l) :
    p ∈ l.val ∧ ∀ m ∈ H, m ≠ l.val → p ∉ m := by
  obtain ⟨hline, hblocked⟩ := mem_sdiff.mp hp
  have hl := (mem_filter.mp hline).2
  refine ⟨hl, fun m hm hml hpm => hblocked ?_⟩
  exact mem_image.mpr ⟨⟨m, mem_erase.mpr ⟨hml, hm⟩⟩, mem_attach _ _, eq_intersection hml.symm hl hpm |>.symm⟩

omit [HasPoints P L] in
private theorem card_on_line (l : L) :
    (univ.filter (fun p : P => p ∈ l)).card = pointCount P l := by
  rw [pointCount, Nat.card_eq_fintype_card, Fintype.card_subtype]

end Incidence

section Projective

variable {P L : Type*} [Membership P L] [Fintype P] [Fintype L] [ProjectivePlane P L]

private theorem choices_card_add (H : Finset L) (l : H) :
    ProjectivePlane.order P L + 2 ≤ (choices (P := P) H l).card + H.card := by
  have hb : (blocked (P := P) H l).card ≤ (H.erase l.val).card :=
    card_image_le.trans_eq card_attach
  have hline := card_le_card_sdiff_add_card
    (s := univ.filter (fun p : P => p ∈ l.val)) (t := blocked (P := P) H l)
  rw [card_on_line, ProjectivePlane.pointCount_eq] at hline
  change _ ≤ (choices (P := P) H l).card + (blocked (P := P) H l).card at hline
  have herase := card_erase_add_one l.prop
  omega

end Projective

private abbrev Rule {L : Type*} (H : Finset L) (rank : ℕ) :=
  {s : Finset H // s.card = rank + 1} × {l : L // l ∉ H}

private def scope {L : Type*} {H : Finset L} {rank : ℕ} (r : Rule H rank) : Finset H := r.1.val

private noncomputable def values {P L : Type*} [Membership P L] [HasPoints P L]
    {H : Finset L} {rank : ℕ} (r : Rule H rank) (l : H) : Option P :=
  some (intersection l.val r.2.val (fun h => r.2.prop (h ▸ l.prop)))

private theorem rule_count {L : Type*} [Fintype L] (H : Finset L) (rank : ℕ) (v : H) :
    (univ.filter (fun r : Rule H rank => v ∈ scope r)).card ≤ H.card ^ rank * Fintype.card L := by
  classical
  have hinj : (univ.filter (fun r : Rule H rank => v ∈ scope r)).card ≤
      ((univ.powersetCard rank : Finset (Finset H)) ×ˢ (univ : Finset L)).card := by
    apply card_le_card_of_injOn (fun r : Rule H rank => ((scope r).erase v, r.2.val))
    · intro r hr
      have hv := (mem_filter.mp hr).2
      have hcard := card_erase_add_one hv
      have hscope : (scope r).card = rank + 1 := r.1.prop
      exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, by
        change ((scope r).erase v).card = rank
        omega⟩, mem_univ _⟩
    · intro r hr t ht hrt
      have hv := (mem_filter.mp hr).2
      have hw := (mem_filter.mp ht).2
      have heq : (scope r).erase v = (scope t).erase v := congrArg Prod.fst hrt
      apply Prod.ext
      · apply Subtype.ext
        change scope r = scope t
        rw [← insert_erase hv, ← insert_erase hw, heq]
      · exact Subtype.ext (congrArg Prod.snd hrt)
  rw [card_product, card_powersetCard, card_univ, Fintype.card_coe, card_univ] at hinj
  exact hinj.trans (Nat.mul_le_mul_right _ (Nat.choose_le_pow _ _))

end Loop4.Erdos1159

open Configuration Finset
open scoped Classical

namespace Loop4.Erdos1159

theorem private_transversal (P L : Type) [Membership P L] [Fintype P] [Fintype L]
    [ProjectivePlane P L] (s A : ℕ) (H : Finset L)
    (hlarge : 4 ^ (2 * s + 2) * A ^ 2 ≤ ProjectivePlane.order P L)
    (hsmall : H.card ^ (s + 1) ≤ A * (ProjectivePlane.order P L) ^ s) :
    ∃ B : Finset P, B.card = H.card ∧ (∀ l ∈ H, (B.filter (· ∈ l)).card = 1) ∧
      ∀ l : L, (B.filter (· ∈ l)).card ≤ 2 * s + 2 := by
  classical
  by_cases hA : A = 0
  · have hzero : H.card = 0 := by
      by_contra hn
      have hpos : 0 < H.card ^ (s + 1) := pow_pos (Nat.pos_of_ne_zero hn) _
      have hzero : H.card ^ (s + 1) ≤ 0 := by simpa [hA] using hsmall
      omega
    subst A
    rw [card_eq_zero.mp hzero]
    exact ⟨∅, by simp⟩
  let q := ProjectivePlane.order P L
  let rank := 2 * s + 2
  have ⟨hβ, hnum⟩ := transversal_budget (Nat.pos_of_ne_zero hA) hlarge hsmall
  have hscope (r : Rule H rank) : (scope r).card = rank + 1 := r.1.prop
  have hbudget (v : H) : (q : ℚ) / 2 + (degree (scope (H := H) (rank := rank)) v : ℚ) /
      ((q : ℚ) / 2) ^ rank ≤ (choices (P := P) H v).card := by
    have hdNat := rule_count H rank v
    rw [ProjectivePlane.card_lines P L] at hdNat
    have hd : (degree (scope (H := H) (rank := rank)) v : ℚ) ≤
        (H.card : ℚ) ^ rank * ((q : ℚ) ^ 2 + q + 1) := by
      simp only [degree, q]
      exact_mod_cast hdNat
    have hmax : (q : ℚ) + 2 - (H.card : ℚ) ≤ (choices (P := P) H v).card := by
      have hv : (q : ℚ) + 2 ≤ (choices (P := P) H v).card + (H.card : ℚ) := by
        dsimp [q]
        exact_mod_cast choices_card_add (P := P) H v
      linarith only [hv]
    rw [mul_comm] at hd
    calc
      _ ≤ (q : ℚ) / 2 + ((q : ℚ) ^ 2 + q + 1) * (H.card : ℚ) ^ rank / ((q : ℚ) / 2) ^ rank :=
        add_le_add (le_refl _) (div_le_div_of_nonneg_right hd (pow_nonneg hβ.le rank))
      _ ≤ _ := hnum.trans hmax
  obtain ⟨f, hf, hbad⟩ := exists_assignment (choices (P := P) H) scope values rank hβ hscope hbudget
  choose select hchoice hselect using fun l : H => hf.1 l (mem_univ l)
  have hp (l : H) := choices_private (hchoice l)
  have hsec {l : H} {m : L} (hm : m ∈ H) (h : select l ∈ m) : l.val = m := by
    by_contra hne
    exact (hp l).2 m hm (fun heq => hne heq.symm) h
  have hinj : Function.Injective select := by
    intro l m heq
    apply Subtype.ext
    apply hsec m.prop
    rw [heq]
    exact (hp m).1
  let B := univ.image select
  have hcount (m : L) : (B.filter (· ∈ m)).card =
      ((univ : Finset H).filter (fun l => select l ∈ m)).card := by
    rw [show B = univ.image select from rfl, filter_image, card_image_of_injective _ hinj]
  have hhit (m : L) (hm : m ∈ H) : (B.filter (· ∈ m)).card = 1 := by
    rw [hcount]
    apply card_eq_one.mpr
    refine ⟨⟨m, hm⟩, ?_⟩
    ext l
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨fun h => Subtype.ext (hsec hm h), fun h => h ▸ (hp ⟨m, hm⟩).1⟩
  refine ⟨B, ?_, hhit, ?_⟩
  · rw [show B = univ.image select from rfl, card_image_of_injective _ hinj, card_univ, Fintype.card_coe]
  intro m
  by_cases hm : m ∈ H
  · rw [hhit m hm]
    omega
  · rw [hcount]
    by_contra htoo
    have hmcard : rank + 1 ≤ ((univ : Finset H).filter (fun l => select l ∈ m)).card := by omega
    obtain ⟨T, hT, hcard⟩ := exists_subset_card_eq hmcard
    let r : Rule H rank := (⟨T, hcard⟩, ⟨m, hm⟩)
    apply hbad r
    intro l hl
    have hlT : l ∈ T := hl
    have hlm := (mem_filter.mp (hT hlT)).2
    rw [hselect l]
    exact congrArg some (eq_intersection (l := l.val) (m := m)
      (fun heq => hm (heq ▸ l.prop)) (hp l).1 hlm)

end Loop4.Erdos1159

/-- The private transversal repair in Erdős 1159, via finite forbidden-assignment counting. -/
theorem OMA.solution : OMA.R_Erdos1159_erdos_1159_R2.H2 :=
  Loop4.Erdos1159.private_transversal
