import OMAStatements.S_oeis_a117150

/-!
The retrograde trajectory and the forward trajectory of the greedy map
through 4 have the same periods once the map's positive-domain
bijection is established. The forward trajectory is A117149.
-/

namespace OMA.R_oeis_a117150_R1

open OMA.S_oeis_a117150

/-- The greedy map is a permutation of the positive integers. -/
def H1 : Prop := Set.BijOn A094077 (Set.Ioi 0) (Set.Ioi 0)

/-- The forward trajectory through 4 has no positive period. -/
def H2 : Prop :=
  ¬ ∃ p : ℕ, 0 < p ∧ ∀ n : ℕ, A094077^[n+p] 4 = A094077^[n] 4

private theorem inverse_period {α : Type} (e : α ≃ α) (x : α) (p : ℕ)
    (h : ∀ n : ℕ, ((e : α → α)^[n+p]) x = ((e : α → α)^[n]) x) :
    ∀ n : ℕ, ((e.symm : α → α)^[n+p]) x = ((e.symm : α → α)^[n]) x := by
  have hp : ((e : α → α)^[p]) x = x := by simpa using h 0
  have hinv : Function.LeftInverse (e.symm : α → α) (e : α → α) := e.symm_apply_apply
  have he : ((e.symm : α → α)^[p]) x = x := by
    calc
      _ = ((e.symm : α → α)^[p]) (((e : α → α)^[p]) x) := congrArg _ hp.symm
      _ = _ := hinv.iterate p x
  intro n
  rw [Function.iterate_add_apply,he]

/-- A positive-domain bijection equates each period of the forward and retrograde trajectories. -/
theorem period_iff (hB : H1) (p : ℕ) :
    (∀ n : ℕ, A094077^[n+p] 4 = A094077^[n] 4) ↔
      (∀ n : ℕ, a (n+p) = a n) := by
  let P := {n : ℕ // n ∈ Set.Ioi 0}
  let f : P → P := fun u => ⟨A094077 u.val, hB.mapsTo u.property⟩
  have hbij : Function.Bijective f := by
    constructor
    · intro u v huv
      exact Subtype.ext (hB.injOn u.property v.property (congrArg Subtype.val huv))
    · intro v
      obtain ⟨k,hk,hkv⟩ := hB.surjOn v.property
      exact ⟨⟨k,hk⟩,Subtype.ext hkv⟩
  let e := Equiv.ofBijective f hbij
  let x : P := ⟨4,by decide⟩
  have he (u : P) : (e u).val = A094077 u.val := rfl
  have hinv (u : P) : A094077 (e.symm u).val = u.val := by rw [← he,e.apply_symm_apply]
  have hstep (u : P) :
      sInf {k : ℕ | 0 < k ∧ A094077 k = u.val} = (e.symm u).val := by
    have H : {k : ℕ | 0 < k ∧ A094077 k = u.val} = {(e.symm u).val} := by
      ext k
      simp only [Set.mem_ofPred_eq,Set.mem_singleton_iff]
      constructor
      · intro hk
        exact hB.injOn hk.1 (e.symm u).property (hk.2.trans (hinv u).symm)
      · rintro rfl
        exact ⟨(e.symm u).property,hinv u⟩
    rw [H,csInf_singleton]
  have hforward (n : ℕ) : A094077^[n] 4 = (((e : P → P)^[n]) x).val := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,he]
  have hretro (n : ℕ) : a n = (((e.symm : P → P)^[n]) x).val := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change sInf {k : ℕ | 0 < k ∧ A094077 k = a n} = _
      rw [ih,Function.iterate_succ_apply',hstep]
  simp only [hforward,hretro,← Subtype.ext_iff]
  exact ⟨inverse_period e x p, inverse_period e.symm x p⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a117150.main := by
  intro hb hp ⟨p,hp0,hperiod⟩
  exact hp ⟨p,hp0,(period_iff hb p).mpr hperiod⟩

end OMA.R_oeis_a117150_R1
