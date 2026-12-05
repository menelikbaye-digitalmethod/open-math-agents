import OMAReductions.R_oeis_a359628_R1
import Mathlib

/-!
Cut the arrows out of the two heads and all arrows into either head.
Exchange the heads if neither head points outside them to a stopped orbit that ends at a
vertex with forbidden target `a`. The stopped map and the unordered exits recover this exchange.
-/

namespace OMA.H1Concentration

open Function OMA.S_oeis_a359628

variable {n : ℕ} {a b x y r : Fin n} {h f g : Fin n → Fin n}

private abbrev IsHead (a b x : Fin n) : Prop := x = a ∨ x = b

private def stopped (a b : Fin n) (f : Fin n → Fin n) (x : Fin n) : Fin n :=
  if IsHead a b x ∨ IsHead a b (f x) then x else f x

private theorem stopped_outside (hx : ¬ IsHead a b x) :
    ¬ IsHead a b (stopped a b f x) := by
  by_cases hf : IsHead a b (f x) <;> simp [stopped, hx, hf]

private theorem iterate_stopped_outside (hx : ¬ IsHead a b x) (k : ℕ) :
    ¬ IsHead a b ((stopped a b f)^[k] x) := by
  induction k generalizing x with
  | zero => exact hx
  | succ k ih => exact ih (stopped_outside hx)

private def HitsFixed (p : Fin n → Fin n) (x r : Fin n) : Prop :=
  ∃ k : ℕ, p^[k] x = r ∧ p r = r

private theorem hitsFixed_unique {p : Fin n → Fin n}
    (hr : HitsFixed p x r) (hy : HitsFixed p x y) : r = y := by
  obtain ⟨i, hi, hr⟩ := hr
  obtain ⟨j, hj, hy⟩ := hy
  have fixed_iterate {v : Fin n} (hv : p v = v) (k : ℕ) : p^[k] v = v := by
    induction k with
    | zero => rfl
    | succ k ih => rw [iterate_succ_apply, hv, ih]
  calc
    r = p^[j+i] x := by rw [iterate_add_apply, hi, fixed_iterate hr]
    _ = p^[i+j] x := by rw [Nat.add_comm]
    _ = y := by rw [iterate_add_apply, hj, fixed_iterate hy]

private noncomputable def sink (p : Fin n → Fin n) (x : Fin n) : Option (Fin n) := by
  classical
  exact if hs : ∃ r, HitsFixed p x r then some (Classical.choose hs) else none

private theorem sink_eq_some {p : Fin n → Fin n} :
    sink p x = some r ↔ HitsFixed p x r := by
  classical
  unfold sink
  split
  next hs =>
    have he := Classical.choose_spec hs
    constructor
    · intro hr
      rw [← Option.some.inj hr]
      exact he
    · intro hr
      exact congrArg some (hitsFixed_unique he hr)
  next hs =>
    simp only [reduceCtorEq, false_iff]
    exact fun hr => hs ⟨r, hr⟩

private theorem sink_of_fixed {p : Fin n → Fin n} (hx : p x = x) :
    sink p x = some x := sink_eq_some.mpr ⟨0, rfl, hx⟩

private theorem sink_step (p : Fin n → Fin n) (x : Fin n) :
    sink p (p x) = sink p x := by
  have step (r : Fin n) : HitsFixed p (p x) r ↔ HitsFixed p x r := by
    constructor
    · rintro ⟨k, hk, hr⟩
      exact ⟨k+1, hk, hr⟩
    · rintro ⟨k, hk, hr⟩
      cases k with
      | zero =>
        have e : x = r := hk
        subst r
        exact ⟨0, hr, hr⟩
      | succ k => exact ⟨k, hk, hr⟩
  cases hs : sink p x with
  | none =>
    cases ht : sink p (p x) with
    | none => rfl
    | some r =>
      have hc := sink_eq_some.mpr ((step r).mp (sink_eq_some.mp ht))
      rw [hs] at hc
      cases hc
  | some r => exact sink_eq_some.mpr ((step r).mpr (sink_eq_some.mp hs))

private theorem sink_outside (hx : ¬ IsHead a b x)
    (hs : sink (stopped a b f) x = some r) : ¬ IsHead a b r := by
  obtain ⟨k, hk, _⟩ := sink_eq_some.mp hs
  rw [← hk]
  exact iterate_stopped_outside hx k

private theorem sink_points_to_head (hf : ∀ i, f i ≠ i) (hx : ¬ IsHead a b x)
    (hs : sink (stopped a b f) x = some r) : IsHead a b (f r) := by
  have hr := sink_outside hx hs
  have ⟨_, _, hfix⟩ := sink_eq_some.mp hs
  by_contra hn
  exact hf r (by simpa [stopped, hr, hn] using hfix)

private theorem arc (f : Fin n → Fin n) (x : Fin n) : (funGraph f).Reachable x (f x) := by
  by_cases hx : x = f x
  · rw [← hx]
  · exact SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj _ _ _).mpr ⟨hx, Or.inl rfl⟩)

private theorem reaches_iterate (x : Fin n) (k : ℕ) :
    (funGraph f).Reachable x ((stopped a b f)^[k] x) := by
  have step (i : Fin n) : (funGraph f).Reachable i (stopped a b f i) := by
    unfold stopped
    split
    · rfl
    · exact arc f i
  induction k generalizing x with
  | zero => rfl
  | succ k ih => exact (step x).trans (ih (stopped a b f x))

private theorem reaches_sink (hs : sink (stopped a b f) x = some r) :
    (funGraph f).Reachable x r := by
  obtain ⟨k, rfl, _⟩ := sink_eq_some.mp hs
  exact reaches_iterate x k

private theorem send (q : Fin n → Fin n)
    (hq : ∀ i, (funGraph g).Reachable (q i) (q (f i)))
    (hr : (funGraph f).Reachable x y) : (funGraph g).Reachable (q x) (q y) := by
  obtain ⟨w⟩ := hr
  induction w with
  | nil => rfl
  | @cons u v z edge _ ih =>
    obtain ⟨_, he | he⟩ := (SimpleGraph.fromRel_adj _ _ _).mp edge
    · exact (he ▸ hq u).trans ih
    · exact (he ▸ hq v).symm.trans ih

/-- A head points outside the two heads to a stopped orbit ending at a vertex that forbids `c`. -/
private def aims (a b : Fin n) (h f : Fin n → Fin n) (c : Fin n) : Prop :=
  ∃ i r, IsHead a b i ∧ ¬ IsHead a b (f i) ∧
    sink (stopped a b f) (f i) = some r ∧ h r = c

private noncomputable def exchange (a b : Fin n) (h f : Fin n → Fin n) : Equiv.Perm (Fin n) := by
  classical
  exact if aims a b h f a then Equiv.refl _ else Equiv.swap a b

private theorem exchange_invol (x : Fin n) :
    exchange a b h f (exchange a b h f x) = x := by
  classical
  by_cases he : aims a b h f a <;> simp [exchange, he, Equiv.swap_apply_self]

private theorem exchange_outside (hx : ¬ IsHead a b x) : exchange a b h f x = x := by
  classical
  by_cases he : aims a b h f a
  · simp [exchange, he]
  · simp [exchange, he, Equiv.swap_apply_of_ne_of_ne (fun e => hx (Or.inl e))
      (fun e => hx (Or.inr e))]

private theorem exchange_head : IsHead a b (exchange a b h f x) ↔ IsHead a b x := by
  classical
  by_cases hx : IsHead a b x
  · simp only [hx, iff_true]
    by_cases he : aims a b h f a <;> rcases hx with rfl | rfl <;>
      simp [exchange, he, IsHead]
  · rw [exchange_outside hx]

private noncomputable def concentrate (a b : Fin n) (h f : Fin n → Fin n) (i : Fin n) : Fin n :=
  if IsHead a b i then exchange a b h f (f (exchange a b h f i))
  else if IsHead a b (f i) ∧ IsHead a b (h i) then b else exchange a b h f (f i)

private theorem concentrate_at_head (hx : IsHead a b x) :
    concentrate a b h f (exchange a b h f x) = exchange a b h f (f x) := by
  rw [concentrate, if_pos (exchange_head.mpr hx), exchange_invol]

private theorem concentrate_outside_same (hx : ¬ IsHead a b x) (hfx : ¬ IsHead a b (f x)) :
    concentrate a b h f x = f x := by
  simp [concentrate, hx, hfx, exchange_outside hfx]

private theorem concentrate_outside_head (hx : ¬ IsHead a b x) :
    IsHead a b (concentrate a b h f x) ↔ IsHead a b (f x) := by
  rw [concentrate, if_neg hx]
  split
  next hh => exact ⟨fun _ => hh.1, fun _ => Or.inr rfl⟩
  next _ => exact exchange_head

private theorem concentrate_restricted (hx : ¬ IsHead a b x) (hfx : IsHead a b (f x))
    (hhx : IsHead a b (h x)) : concentrate a b h f x = b := by
  simp [concentrate, hx, hfx, hhx]

private theorem concentrate_unrestricted (hx : ¬ IsHead a b x) (hhx : ¬ IsHead a b (h x)) :
    concentrate a b h f x = exchange a b h f (f x) := by
  simp [concentrate, hx, hhx]

private theorem stopped_concentrate (a b : Fin n) (h f : Fin n → Fin n) :
    stopped a b (concentrate a b h f) = stopped a b f := by
  funext i
  by_cases hi : IsHead a b i
  · simp [stopped, hi]
  · by_cases hf : IsHead a b (f i)
    · have hg := (concentrate_outside_head (h := h) hi).mpr hf
      simp [stopped, hi, hf, hg]
    · simp [stopped, hi, hf, concentrate_outside_same hi hf]

private theorem aims_concentrate (a b : Fin n) (h f : Fin n → Fin n) (c : Fin n) :
    aims a b h (concentrate a b h f) c ↔ aims a b h f c := by
  constructor
  · rintro ⟨i, r, hi, hgi, hr, hc⟩
    let j := exchange a b h f i
    have hj : IsHead a b j := exchange_head.mpr hi
    have he : concentrate a b h f i = exchange a b h f (f j) := by
      simpa only [j, exchange_invol] using (concentrate_at_head (h := h) (f := f) hj)
    have hfj : ¬ IsHead a b (f j) := fun hn => hgi (he ▸ exchange_head.mpr hn)
    have he' : concentrate a b h f i = f j := he.trans (exchange_outside hfj)
    exact ⟨j, r, hj, hfj, by simpa only [stopped_concentrate, he'] using hr, hc⟩
  · rintro ⟨i, r, hi, hfi, hr, hc⟩
    have he : concentrate a b h f (exchange a b h f i) = f i :=
      (concentrate_at_head hi).trans (exchange_outside hfi)
    exact ⟨exchange a b h f i, r, exchange_head.mpr hi, he ▸ hfi,
      by simpa only [stopped_concentrate, he] using hr, hc⟩

private theorem concentrate_inj {f₁ f₂ : Fin n → Fin n}
    (hf₁ : ∀ i, f₁ i ≠ h i) (hf₂ : ∀ i, f₂ i ≠ h i)
    (he : concentrate a b h f₁ = concentrate a b h f₂) : f₁ = f₂ := by
  classical
  have haim : aims a b h f₁ a ↔ aims a b h f₂ a :=
    (aims_concentrate a b h f₁ a).symm.trans (he ▸ aims_concentrate a b h f₂ a)
  have hperm : exchange a b h f₁ = exchange a b h f₂ := by
    by_cases ha : aims a b h f₁ a
    · simp [exchange, ha, haim.mp ha]
    · have hb : ¬ aims a b h f₂ a := fun hh => ha (haim.mpr hh)
      simp [exchange, ha, hb]
  funext i
  by_cases hi : IsHead a b i
  · have hh := congrFun he (exchange a b h f₁ i)
    rw [concentrate_at_head hi, hperm, concentrate_at_head hi] at hh
    exact (exchange a b h f₂).injective hh
  · have hh := congrFun he i
    by_cases hfi : IsHead a b (f₁ i)
    · have hfi' : IsHead a b (f₂ i) := (concentrate_outside_head hi).mp
        (hh ▸ (concentrate_outside_head hi).mpr hfi)
      by_cases hhi : IsHead a b (h i)
      · rcases hhi with ha | hb
        · exact (hfi.resolve_left (ha ▸ hf₁ i)).trans (hfi'.resolve_left (ha ▸ hf₂ i)).symm
        · exact (hfi.resolve_right (hb ▸ hf₁ i)).trans (hfi'.resolve_right (hb ▸ hf₂ i)).symm
      · rw [concentrate_unrestricted hi hhi, concentrate_unrestricted hi hhi, hperm] at hh
        exact (exchange a b h f₂).injective hh
    · have hfi' : ¬ IsHead a b (f₂ i) := fun h₂ => hfi ((concentrate_outside_head hi).mp
        (hh.symm ▸ (concentrate_outside_head hi).mpr h₂))
      simpa only [concentrate_outside_same hi hfi, concentrate_outside_same hi hfi'] using hh

private theorem forbidden_outside (hfree : ∀ i, h i ≠ i) (heq : h a = h b)
    (hx : IsHead a b x) : ¬ IsHead a b (h x) := by
  have ha : ¬ IsHead a b (h a) := fun hh =>
    hh.elim (hfree a) (fun he => hfree b (heq.symm.trans he))
  rcases hx with rfl | rfl
  · exact ha
  · exact heq ▸ ha

private theorem concentrate_allowed (hab : a ≠ b) (hfree : ∀ i, h i ≠ i)
    (heq : h a = h b) (hf : ∀ i, f i ≠ i ∧ f i ≠ h i) (i : Fin n) :
    concentrate a b h f i ≠ i ∧ concentrate a b h f i ≠ (if h i = b then a else h i) := by
  let e := exchange a b h f
  by_cases hi : IsHead a b i
  · have hei : IsHead a b (e i) := exchange_head.mpr hi
    have hhi := forbidden_outside hfree heq hi
    have hsame : h (e i) = h i := by
      rcases hi with hi | hi <;> rcases hei with hei | hei <;> rw [hei, hi] <;> simp only [heq]
    rw [concentrate, if_pos hi, if_neg (fun eq => hhi (Or.inr eq))]
    change e (f (e i)) ≠ i ∧ e (f (e i)) ≠ h i
    refine ⟨fun eq => (hf (e i)).1 (e.injective (eq.trans (exchange_invol i).symm)), ?_⟩
    intro eq
    apply (hf (e i)).2
    rw [hsame]
    exact e.injective (eq.trans (exchange_outside hhi).symm)
  · by_cases hhi : IsHead a b (h i)
    · have hforb : (if h i = b then a else h i) = a := by
        rcases hhi with he | he <;> simp [he, hab]
      rw [hforb]
      by_cases hfi : IsHead a b (f i)
      · rw [concentrate_restricted hi hfi hhi]
        exact ⟨fun he => hi (Or.inr he.symm), hab.symm⟩
      · rw [concentrate_outside_same hi hfi]
        exact ⟨(hf i).1, fun eq => hfi (Or.inl eq)⟩
    · rw [concentrate_unrestricted hi hhi, if_neg (fun eq => hhi (Or.inr eq))]
      exact ⟨fun eq => (hf i).1 (e.injective (eq.trans (exchange_outside hi).symm)),
        fun eq => (hf i).2 (e.injective (eq.trans (exchange_outside hhi).symm))⟩

private theorem reaches_concentrated_sink (hs : sink (stopped a b f) x = some r) :
    (funGraph (concentrate a b h f)).Reachable x (concentrate a b h f r) := by
  have hr : (funGraph (concentrate a b h f)).Reachable x r :=
    reaches_sink (a := a) (b := b) (by simpa only [stopped_concentrate] using hs)
  exact hr.trans (arc _ _)

/-- When the two exits hit different classes of redirected arrows, both exits lead to `b`. -/
private theorem heads_reachable (hab : a ≠ b) (hf : ∀ i, f i ≠ i)
    (ha : aims a b h f a) (hb : aims a b h f b) :
    (funGraph (concentrate a b h f)).Reachable a b := by
  classical
  have ha' : concentrate a b h f a = f a := by
    simp [concentrate, IsHead, exchange, ha]
  have reach {i r : Fin n} (hia : i = a) (hfi : ¬ IsHead a b (f i))
      (hs : sink (stopped a b f) (f i) = some r) (hr : IsHead a b (h r)) :
      (funGraph (concentrate a b h f)).Reachable a b := by
    subst i
    have hpath := reaches_concentrated_sink (h := h) hs
    rw [concentrate_restricted (sink_outside hfi hs) (sink_points_to_head hf hfi hs) hr] at hpath
    have harc := arc (concentrate a b h f) a
    rw [ha'] at harc
    exact harc.trans hpath
  obtain ⟨i, r, hi, hfi, hsr, hha⟩ := ha
  obtain ⟨j, s, hj, hfj, hss, hhb⟩ := hb
  have hij : i ≠ j := by
    intro he
    subst j
    have hrs := Option.some.inj (hsr.symm.trans hss)
    exact hab (hha.symm.trans ((congrArg h hrs).trans hhb))
  rcases hi with hia | hib
  · exact reach hia hfi hsr (Or.inl hha)
  · exact reach (hj.resolve_right (fun hjb => hij (hib.trans hjb.symm))) hfj hss (Or.inr hhb)

private theorem reach_exchange_of_exit (hab : a ≠ b) (hf : ∀ i, f i ≠ i ∧ f i ≠ h i)
    (hx : IsHead a b x) (hfx : ¬ IsHead a b (f x))
    (hs : sink (stopped a b f) (f x) = some r) :
    (funGraph (concentrate a b h f)).Reachable (f x) (exchange a b h f (f r)) := by
  classical
  have hpath := reaches_concentrated_sink (h := h) hs
  have hr := sink_outside hfx hs
  have hfr := sink_points_to_head (fun i => (hf i).1) hfx hs
  by_cases hh : IsHead a b (h r)
  · rw [concentrate_restricted hr hfr hh] at hpath
    rcases hh with ha | hb
    · have haim : aims a b h f a := ⟨x, r, hx, hfx, hs, ha⟩
      have hfb : f r = b := hfr.resolve_left (ha ▸ (hf r).2)
      simpa [exchange, haim, hfb] using hpath
    · have hfa : f r = a := hfr.resolve_right (hb ▸ (hf r).2)
      by_cases haim : aims a b h f a
      · have hb' := heads_reachable hab (fun i => (hf i).1) haim ⟨x, r, hx, hfx, hs, hb⟩
        simpa [exchange, haim, hfa] using hpath.trans hb'.symm
      · simpa [exchange, haim, hfa] using hpath
  · simpa only [concentrate_unrestricted hr hh] using hpath

/-- A vertex whose orbit enters either head is represented by its relabelled original head. -/
private noncomputable def project (a b : Fin n) (h f : Fin n → Fin n) (x : Fin n) : Fin n :=
  if IsHead a b x then exchange a b h f x
  else match sink (stopped a b f) x with
    | none => x
    | some r => exchange a b h f (f r)

private theorem project_arc (hab : a ≠ b) (hf : ∀ i, f i ≠ i ∧ f i ≠ h i) (x : Fin n) :
    (funGraph (concentrate a b h f)).Reachable (project a b h f x) (project a b h f (f x)) := by
  by_cases hx : IsHead a b x
  · have step := arc (concentrate a b h f) (exchange a b h f x)
    rw [concentrate_at_head hx] at step
    by_cases hfx : IsHead a b (f x)
    · simpa [project, hx, hfx] using step
    · rw [exchange_outside hfx] at step
      cases hs : sink (stopped a b f) (f x) with
      | none => simpa [project, hx, hfx, hs] using step
      | some r => simpa [project, hx, hfx, hs] using
          step.trans (reach_exchange_of_exit hab hf hx hfx hs)
  · by_cases hfx : IsHead a b (f x)
    · have hstop : stopped a b f x = x := by simp [stopped, hfx]
      simp [project, hx, hfx, sink_of_fixed hstop]
    · have hstop : stopped a b f x = f x := by simp [stopped, hx, hfx]
      have hs' : sink (stopped a b f) (f x) = sink (stopped a b f) x := by
        simpa only [hstop] using sink_step (stopped a b f) x
      cases hs : sink (stopped a b f) x with
      | none =>
        have step := arc (concentrate a b h f) x
        rw [concentrate_outside_same hx hfx] at step
        simpa [project, hx, hfx, hs, hs'] using step
      | some r => simp [project, hx, hfx, hs, hs']

private theorem project_coverage (hf : ∀ i, f i ≠ i) (x : Fin n) :
    ∃ j, (funGraph (concentrate a b h f)).Reachable x (project a b h f j) := by
  have hhead {j : Fin n} (hj : IsHead a b j) : project a b h f (exchange a b h f j) = j := by
    rw [project, if_pos (exchange_head.mpr hj), exchange_invol]
  by_cases hx : IsHead a b x
  · exact ⟨exchange a b h f x, by rw [hhead hx]⟩
  · cases hs : sink (stopped a b f) x with
    | none => exact ⟨x, by simp [project, hx, hs]⟩
    | some r =>
      have hfr := sink_points_to_head hf hx hs
      have hgr := (concentrate_outside_head (h := h) (sink_outside hx hs)).mpr hfr
      exact ⟨exchange a b h f (concentrate a b h f r), by
        rw [hhead hgr]
        exact reaches_concentrated_sink hs⟩

private theorem concentrate_connected (hab : a ≠ b) (hf : ∀ i, f i ≠ i ∧ f i ≠ h i)
    (hc : (funGraph f).Connected) : (funGraph (concentrate a b h f)).Connected := by
  have : Nonempty (Fin n) := ⟨a⟩
  apply SimpleGraph.Connected.mk
  intro i j
  obtain ⟨u, hu⟩ := project_coverage (a := a) (b := b) (h := h) (fun k => (hf k).1) i
  obtain ⟨v, hv⟩ := project_coverage (a := a) (b := b) (h := h) (fun k => (hf k).1) j
  exact hu.trans ((send _ (project_arc hab hf) (hc u v)).trans hv.symm)

end OMA.H1Concentration

open OMA.H1Concentration OMA.S_oeis_a359628

theorem OMA.solution : OMA.R_oeis_a359628_R1.H1 := by
  classical
  intro n _ h a b hfree _ _ hab heq
  unfold countConn
  refine Finset.card_le_card_of_injOn (concentrate a b h) ?_ ?_
  · intro f hf
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase, and_true] at hf ⊢
    have hold (i : Fin n) : f i ≠ i ∧ f i ≠ h i := ⟨(hf.1 i).2, (hf.1 i).1⟩
    have hnew := concentrate_allowed hab hfree heq hold
    exact ⟨fun i => ⟨(hnew i).2, (hnew i).1⟩, concentrate_connected hab hold hf.2⟩
  · intro f hf g hg e
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase, and_true] at hf hg
    exact concentrate_inj (fun i => (hf.1 i).1) (fun i => (hg.1 i).1) e
