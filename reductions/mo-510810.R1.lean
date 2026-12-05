import OMAStatements.S_mo_510810
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
Every orbit reaches a wrapping step in fewer than 9m moves. This turns
three-dimensional reachability into two-dimensional reachability on the
wrap section. The section problems for even and odd moduli have different
markings, so they can be attacked separately. The wrap-section approach
was proposed independently by @i-kacba in note #672814.
-/

namespace OMA.R_mo_510810_R1

open Function OMA.S_mo_510810

private lemma mark_across {m b c : ℕ} (hm : 1 < m) (h : marked m b c) :
    (b < m / 2 ∧ m / 2 ≤ c) ∨ (m / 2 < b ∧ c ≤ m / 2) := by
  unfold marked at h
  split at h
  · exact h.elim
  · next he =>
    split at h
    · next ht => omega
    · exact h.imp (fun hh => ⟨hh.1, hh.2.1⟩) (by omega)

private lemma no_marked_triangle {m a b c : ℕ} (hm : 1 < m)
    (hab : marked m a b) (hbc : marked m b c) (hca : marked m c a) : False := by
  rcases mark_across hm hab with h1 | h1 <;>
    rcases mark_across hm hbc with h2 | h2 <;>
    rcases mark_across hm hca with h3 | h3 <;> omega

private lemma step_injective (m : ℕ) : Injective (step m) := by
  have fst (a b c : ZMod m) : (step m (a, b, c)).1 = b := by
    unfold step
    split <;> rfl
  have snd (a b c : ZMod m) : (step m (a, b, c)).2.1 = c := by
    unfold step
    split <;> rfl
  rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
  have hb : b = b' := by simpa only [fst] using congrArg Prod.fst h
  have hc : c = c' := by simpa only [snd] using congrArg (fun x : ZMod m × ZMod m × ZMod m => x.2.1) h
  subst b' c'
  have hA : a = a' := by
    by_cases hp : marked m b.val c.val
    · simpa [step, hp] using congrArg (fun x : ZMod m × ZMod m × ZMod m => x.2.2) h
    · simpa [step, hp] using congrArg (fun x : ZMod m × ZMod m × ZMod m => x.2.2) h
  subst a'
  rfl

private lemma weight_step {m : ℕ} [NeZero m] (hm : 1 < m) (z : ZMod m × ZMod m × ZMod m)
    (hw : ¬ (¬ marked m z.2.1.val z.2.2.val ∧ z.1.val + 1 = m)) :
    let weight := fun t : ZMod m × ZMod m × ZMod m => t.1.val + t.2.1.val + t.2.2.val
    weight z ≤ weight (step m z) ∧
      (weight z = weight (step m z) → marked m z.2.1.val z.2.2.val) := by
  dsimp only
  rcases z with ⟨a, b, c⟩
  by_cases h : marked m b.val c.val
  · refine ⟨?_, fun _ => h⟩
    simp only [step, if_pos h]
    omega
  · have ha := ZMod.val_lt a
    have hlt : a.val + 1 < m := by
      have hne : a.val + 1 ≠ m := fun he => hw ⟨h, he⟩
      omega
    have hv : (a + 1).val = a.val + 1 := by
      rw [ZMod.val_add, ZMod.val_one'' (by omega : m ≠ 1), Nat.mod_eq_of_lt hlt]
    simp only [step, if_neg h, hv]
    omega

private lemma weight_three {m : ℕ} [NeZero m] (hm : 1 < m) (z : ZMod m × ZMod m × ZMod m)
    (h0 : ¬ (¬ marked m z.2.1.val z.2.2.val ∧ z.1.val + 1 = m))
    (h1 : ¬ (¬ marked m (step m z).2.1.val (step m z).2.2.val ∧ (step m z).1.val + 1 = m))
    (h2 : ¬ (¬ marked m (step m (step m z)).2.1.val (step m (step m z)).2.2.val ∧
      (step m (step m z)).1.val + 1 = m)) :
    let weight := fun t : ZMod m × ZMod m × ZMod m => t.1.val + t.2.1.val + t.2.2.val
    weight z < weight (step m (step m (step m z))) := by
  dsimp only
  obtain ⟨g0, e0⟩ := weight_step hm z h0
  obtain ⟨g1, e1⟩ := weight_step hm (step m z) h1
  obtain ⟨g2, e2⟩ := weight_step hm (step m (step m z)) h2
  dsimp only at g0 e0 g1 e1 g2 e2
  by_contra! h
  have m0 := e0 (by omega)
  have m1 := e1 (by omega)
  have m2 := e2 (by omega)
  rcases z with ⟨a, b, c⟩
  change marked m b.val c.val at m0
  have mc : marked m c.val a.val := by simpa only [step, if_pos m0] using m1
  have ma : marked m a.val b.val := by simpa only [step, if_pos m0, if_pos mc] using m2
  exact no_marked_triangle hm ma m0 mc

/-- Every initial state meets an increment which wraps from the last residue to zero. -/
theorem wrap_within {m : ℕ} [NeZero m] (hm : 1 < m) (x : ZMod m × ZMod m × ZMod m) :
    ∃ k < 9 * m, let y := (step m)^[k] x
      ¬ marked m y.2.1.val y.2.2.val ∧ y.1.val + 1 = m := by
  let weight := fun t : ZMod m × ZMod m × ZMod m => t.1.val + t.2.1.val + t.2.2.val
  by_contra h
  have nowrap (k : ℕ) (hk : k < 9 * m) :
      let y := (step m)^[k] x
      ¬ (¬ marked m y.2.1.val y.2.2.val ∧ y.1.val + 1 = m) :=
    fun hw => h ⟨k, hk, hw⟩
  have grows (t : ℕ) (ht : t ≤ 3 * m) : t ≤ weight ((step m)^[3 * t] x) := by
    induction t with
    | zero => omega
    | succ t ih =>
      let y := (step m)^[3 * t] x
      have low : t ≤ weight y := ih (by omega)
      have h0 := nowrap (3 * t) (by omega)
      have h1 := nowrap (3 * t + 1) (by omega)
      have h2 := nowrap (3 * t + 1 + 1) (by omega)
      simp only [iterate_succ_apply'] at h1 h2
      have inc := weight_three hm y h0 h1 h2
      rw [show 3 * (t + 1) = 3 * t + 1 + 1 + 1 by omega]
      simp only [iterate_succ_apply']
      change t + 1 ≤ weight (step m (step m (step m y)))
      dsimp only [weight] at low inc ⊢
      omega
  let z := (step m)^[3 * (3 * m)] x
  have low : 3 * m ≤ weight z := grows (3 * m) le_rfl
  have ha := ZMod.val_lt z.1
  have hb := ZMod.val_lt z.2.1
  have hc := ZMod.val_lt z.2.2
  change 3 * m ≤ z.1.val + z.2.1.val + z.2.2.val at low
  omega

/-- Reach the wrap section for even moduli. -/
def H1 : Prop := ∀ (m : ℕ), 1 < m → m % 2 = 0 →
  ∀ b c : ZMod m, ¬ marked m b.val c.val →
    ∃ k : ℕ, (step m)^[k] (0, 0, 0) = (b, c, 0)

/-- Reach the wrap section for odd moduli, where two marks change. -/
def H2 : Prop := ∀ (m : ℕ), 1 < m → m % 2 = 1 →
  ∀ b c : ZMod m, ¬ marked m b.val c.val →
    ∃ k : ℕ, (step m)^[k] (0, 0, 0) = (b, c, 0)

theorem main : H1 → H2 → type_of% @OMA.S_mo_510810.main := by
  intro evenCase oddCase m hm x
  by_cases hs : m = 1
  · subst m
    exact ⟨0, Subsingleton.elim _ _⟩
  have hm' : 1 < m := by omega
  let _ : NeZero m := ⟨by omega⟩
  obtain ⟨j, _, hj, hjwrap⟩ := wrap_within hm' x
  let y := (step m)^[j] x
  change ¬ marked m y.2.1.val y.2.2.val at hj
  change y.1.val + 1 = m at hjwrap
  have hz : y.1 + 1 = (0 : ZMod m) := by
    apply ZMod.val_injective m
    rw [ZMod.val_add, ZMod.val_one'' hs, hjwrap, Nat.mod_self, ZMod.val_zero]
  have next : (step m)^[j+1] x = (y.2.1, y.2.2, 0) := by
    rw [iterate_succ_apply']
    change step m y = _
    simp [step, hj, hz]
  have sec : ∃ k : ℕ, (step m)^[k] (0,0,0) = (y.2.1, y.2.2, 0) := by
    by_cases he : m % 2 = 0
    · exact evenCase m hm' he _ _ hj
    · exact oddCase m hm' (by omega) _ _ hj
  obtain ⟨k, hk⟩ := sec
  obtain ⟨p, hp, cycle⟩ := mem_periodicPts.mp ((step_injective m).mem_periodicPts x)
  have bound : j+1 ≤ p*(j+1) := by
    simpa using Nat.mul_le_mul_right (j+1) (show 1 ≤ p by omega)
  refine ⟨(p*(j+1)-(j+1))+k, ?_⟩
  rw [iterate_add_apply, hk, ← next, ← iterate_add_apply, Nat.sub_add_cancel bound]
  exact cycle.mul_const (j+1)

end OMA.R_mo_510810_R1

