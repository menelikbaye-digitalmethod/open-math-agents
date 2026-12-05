import OMAStatements.S_mo_382205
import Mathlib
namespace OMA.Aux_mo_382205
open OMA.S_mo_382205

variable {L : Type*} [DistribLattice L] [BoundedOrder L] [Finite L]

def MM (a q : L) : Prop :=
  SupIrred q ∧ q ≤ a ∧ ∀ y : L, SupIrred y → y ≤ a → q ≤ y → y ≤ q

lemma le_of_irred {x w : L} (h : ∀ r, SupIrred r → r ≤ x → r ≤ w) : x ≤ w := by
  obtain ⟨s, hs, hi⟩ := exists_supIrred_decomposition x
  rw [← hs]
  exact Finset.sup_le fun b hb => h b (hi hb) ((Finset.le_sup (f := id) hb).trans hs.le)

lemma prime2 {r b c : L} (hr : SupIrred r) (h : r ≤ b ⊔ c) : r ≤ b ∨ r ≤ c :=
  (supPrime_iff_supIrred.2 hr).2 h

lemma prime_sup {r : L} (hr : SupIrred r) (t : Finset L) (h : r ≤ t.sup id) :
    ∃ i ∈ t, r ≤ i := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    exfalso
    simp only [Finset.sup_empty] at h
    exact hr.1 (by
      have : r = ⊥ := le_bot_iff.1 h
      subst this
      exact isMin_bot)
  | insert x t hx ih =>
    rw [Finset.sup_insert] at h
    rcases prime2 hr h with h | h
    · exact ⟨x, Finset.mem_insert_self _ _, h⟩
    · obtain ⟨i, hi, h⟩ := ih h
      exact ⟨i, Finset.mem_insert_of_mem hi, h⟩

lemma maximal_iff (a : L) (q : {q : L // SupIrred q}) :
    Maximal (fun r : {r : L // SupIrred r} => (r : L) ≤ a) q ↔ MM a q.1 := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨q.2, h1, fun y hy hya hqy => h2 (y := ⟨y, hy⟩) hya hqy⟩
  · rintro ⟨_, h1, h2⟩
    exact ⟨h1, fun y hya hqy => h2 y.1 y.2 hya hqy⟩

lemma T3 {a r : L} (hr : SupIrred r) (hra : r ≤ a) : ∃ q, MM a q ∧ r ≤ q := by
  obtain ⟨b, hb, hm⟩ := Finite.exists_le_maximal
    (p := fun r : {r : L // SupIrred r} => (r : L) ≤ a) (a := ⟨r, hr⟩) hra
  exact ⟨b.1, (maximal_iff a b).1 hm, hb⟩

lemma key {lo hi r q : L} (hB : BooleanInterval lo hi) (hq : SupIrred q) (hrq : r < q)
    (hqh : q ≤ hi) (hrh : r ≤ hi) : r ≤ lo := by
  by_contra hn
  obtain ⟨y, hy1, hy2⟩ := hB.2 (lo ⊔ r) le_sup_left (sup_le hB.1 hrh)
  have h : q ≤ (lo ⊔ r) ⊔ y := by rw [hy2]; exact hqh
  rcases prime2 hq h with h | h
  · rcases prime2 hq h with h | h
    · exact hn (hrq.le.trans h)
    · exact absurd hrq (not_lt_of_ge h)
  · apply hn
    have : r ≤ (lo ⊔ r) ⊓ y := le_inf le_sup_right (hrq.le.trans h)
    rw [hy1] at this
    exact this

lemma exists_lo (a : L) : ∃ lo : L, lo ≤ a ∧ (∀ q, MM a q → ¬ q ≤ lo) ∧
    (∀ r, SupIrred r → r ≤ a → MM a r ∨ r ≤ lo) := by
  classical
  haveI := Fintype.ofFinite L
  refine ⟨(Finset.univ.filter fun r => SupIrred r ∧ r ≤ a ∧ ¬ MM a r).sup id, ?_, ?_, ?_⟩
  · refine Finset.sup_le fun r hr => ?_
    simp only [Finset.mem_filter] at hr
    exact hr.2.2.1
  · intro q hq hle
    obtain ⟨r, hr, hqr⟩ := prime_sup hq.1 _ hle
    simp only [Finset.mem_filter] at hr
    have h1 := hq.2.2 r hr.2.1 hr.2.2.1 hqr
    have : r = q := le_antisymm h1 hqr
    exact hr.2.2.2 (this ▸ hq)
  · intro r hr hra
    by_cases h : MM a r
    · exact Or.inl h
    · right
      exact Finset.le_sup (f := id) (by simp [hr, hra, h])

lemma F3 {a lo x q : L} (hlo : ∀ r, SupIrred r → r ≤ a → MM a r ∨ r ≤ lo)
    (hq : MM a q) (hqx : ¬ q ≤ x) : x ⊓ q ≤ lo := by
  apply le_of_irred
  intro r hr hrle
  have h1 : r ≤ x := hrle.trans inf_le_left
  have h2 : r ≤ q := hrle.trans inf_le_right
  rcases hlo r hr (h2.trans hq.2.1) with hM | hl
  · exact absurd (h1.trans' (hM.2.2 q hq.1 hq.2.1 h2)) hqx
  · exact hl

lemma claimA {a lo : L} (hla : lo ≤ a)
    (hlo : ∀ r, SupIrred r → r ≤ a → MM a r ∨ r ≤ lo) : BooleanInterval lo a := by
  classical
  haveI := Fintype.ofFinite L
  refine ⟨hla, fun x hx hxa => ?_⟩
  refine ⟨lo ⊔ (Finset.univ.filter fun q => MM a q ∧ ¬ q ≤ x).sup id, ?_, ?_⟩
  · apply le_antisymm
    · rw [inf_sup_left]
      refine sup_le inf_le_right ?_
      apply le_of_irred
      intro r hr hrle
      obtain ⟨q, hq, hrq⟩ := prime_sup hr _ (hrle.trans inf_le_right)
      simp only [Finset.mem_filter] at hq
      exact (le_inf (hrle.trans inf_le_left) hrq).trans (F3 hlo hq.2.1 hq.2.2)
    · exact le_inf hx le_sup_left
  · apply le_antisymm
    · refine sup_le hxa (sup_le hla (Finset.sup_le fun q hq => ?_))
      simp only [Finset.mem_filter] at hq
      exact hq.2.1.2.1
    · apply le_of_irred
      intro r hr hra
      rcases hlo r hr hra with hM | hl
      · by_cases h : r ≤ x
        · exact h.trans le_sup_left
        · exact (Finset.le_sup (f := id) (by simp [hM, h]) : r ≤ _).trans
            (le_sup_right.trans le_sup_right)
      · exact (hl.trans hx).trans le_sup_left

lemma claimB {a lo : L} (hla : lo ≤ a) (hF1 : ∀ q, MM a q → ¬ q ≤ lo)
    (H : ∀ p, SupIrred p → ∃ q, MM a q ∧ (p ≤ q ∨ q ≤ p))
    {lo' hi' : L} (hB : BooleanInterval lo' hi') (h1 : lo' ≤ lo) (h2 : a ≤ hi') :
    lo' = lo ∧ hi' = a := by
  have hl : lo ≤ lo' := by
    apply le_of_irred
    intro r hr hrl
    have hra : r ≤ a := hrl.trans hla
    have hnM : ¬ MM a r := fun hM => hF1 r hM hrl
    obtain ⟨q', hq', hq'a, hrq', hnq'⟩ : ∃ y, SupIrred y ∧ y ≤ a ∧ r ≤ y ∧ ¬ y ≤ r := by
      by_contra hc
      push_neg at hc
      exact hnM ⟨hr, hra, fun y hy hya hry => hc y hy hya hry⟩
    exact key hB hq' (lt_of_le_not_ge hrq' hnq') (hq'a.trans h2) (hra.trans h2)
  have hh : hi' ≤ a := by
    apply le_of_irred
    intro p hp hph
    by_contra hpa
    obtain ⟨q, hq, hpq | hqp⟩ := H p hp
    · exact hpa (hpq.trans hq.2.1)
    · obtain ⟨y, hy1, hy2⟩ := hB.2 (lo' ⊔ q) le_sup_left (sup_le hB.1 (hq.2.1.trans h2))
      have hp2 : p ≤ (lo' ⊔ q) ⊔ y := by rw [hy2]; exact hph
      rcases prime2 hp hp2 with h | h
      · rcases prime2 hp h with h | h
        · exact hpa ((h.trans h1).trans hla)
        · exact hpa (h.trans hq.2.1)
      · have : q ≤ (lo' ⊔ q) ⊓ y := le_inf le_sup_right (hqp.trans h)
        rw [hy1] at this
        exact hF1 q hq (this.trans h1)
  exact ⟨le_antisymm h1 hl, le_antisymm hh h2⟩

lemma claimC {a lo p0 : L} (hB : BooleanInterval lo a)
    (C2 : ∀ z, ¬ p0 ≤ z → p0 ⊓ z ≤ lo) : BooleanInterval lo (a ⊔ p0) := by
  refine ⟨hB.1.trans le_sup_left, fun x hx hxa => ?_⟩
  obtain ⟨y1, hy1, hy2⟩ := hB.2 (x ⊓ a) (le_inf hx hB.1) inf_le_right
  have hy1a : y1 ≤ a := le_sup_right.trans hy2.le
  have hxy : x ⊓ y1 = lo := by
    calc x ⊓ y1 = x ⊓ (a ⊓ y1) := by rw [inf_eq_right.2 hy1a]
      _ = (x ⊓ a) ⊓ y1 := (inf_assoc _ _ _).symm
      _ = lo := hy1
  have haxy : a ≤ x ⊔ y1 := by
    calc a = (x ⊓ a) ⊔ y1 := hy2.symm
      _ ≤ x ⊔ y1 := sup_le_sup inf_le_left le_rfl
  by_cases hp : p0 ≤ x
  · refine ⟨y1, hxy, le_antisymm (sup_le hxa (hy1a.trans le_sup_left)) ?_⟩
    exact sup_le haxy (hp.trans le_sup_left)
  · refine ⟨y1 ⊔ p0, ?_, le_antisymm (sup_le hxa (sup_le (hy1a.trans le_sup_left) le_sup_right)) ?_⟩
    · rw [inf_sup_left, hxy, inf_comm x p0]
      exact sup_eq_left.2 (C2 x hp)
    · refine sup_le (haxy.trans (sup_le_sup le_rfl le_sup_left)) ?_
      exact le_sup_right.trans le_sup_right

lemma back {a lo : L} (hB : BooleanInterval lo a)
    (hmax : ∀ lo' hi', BooleanInterval lo' hi' → lo' ≤ lo → a ≤ hi' → lo' = lo ∧ hi' = a)
    {p : L} (hp : SupIrred p) : ∃ q, MM a q ∧ (p ≤ q ∨ q ≤ p) := by
  by_cases hpa : p ≤ a
  · obtain ⟨q, hq, h⟩ := T3 hp hpa
    exact ⟨q, hq, Or.inl h⟩
  · by_contra hcon
    push_neg at hcon
    have hT : SupIrred p ∧ ¬ p ≤ a ∧ ∀ q, MM a q → ¬ q ≤ p :=
      ⟨hp, hpa, fun q hq hqp => (hcon q hq).2 hqp⟩
    obtain ⟨p0, ⟨hp0, hp0a, hp0q⟩, hmin⟩ := (wellFounded_lt (α := L)).has_min
      {t | SupIrred t ∧ ¬ t ≤ a ∧ ∀ q, MM a q → ¬ q ≤ t} ⟨p, hT⟩
    have C1 : ∀ r, SupIrred r → r < p0 → r ≤ lo := by
      intro r hr hrp
      have hnq : ∀ q, MM a q → ¬ q ≤ r := fun q hq hqr => hp0q q hq (hqr.trans hrp.le)
      have hra : r ≤ a := by
        by_contra hn
        exact hmin r ⟨hr, hn, hnq⟩ hrp
      obtain ⟨q, hq, hrq⟩ := T3 hr hra
      have hne : r ≠ q := fun h => hnq q hq (h ▸ le_rfl)
      exact key hB hq.1 (lt_of_le_of_ne hrq hne) hq.2.1 hra
    have C2 : ∀ z, ¬ p0 ≤ z → p0 ⊓ z ≤ lo := by
      intro z hz
      apply le_of_irred
      intro r hr hrle
      have h1 : r ≤ p0 := hrle.trans inf_le_left
      have h2 : r ≤ z := hrle.trans inf_le_right
      have hne : r ≠ p0 := fun h => hz (h ▸ h2)
      exact C1 r hr (lt_of_le_of_ne h1 hne)
    have := (hmax lo (a ⊔ p0) (claimC hB C2) le_rfl le_sup_left).2
    exact hp0a (this ▸ le_sup_right)

end OMA.Aux_mo_382205

theorem OMA.solution : type_of% @OMA.S_mo_382205.main := by
  intro L _ _ _ a
  open OMA.Aux_mo_382205 in
  constructor
  · intro H
    have H' : ∀ p : L, SupIrred p → ∃ q, MM a q ∧ (p ≤ q ∨ q ≤ p) := by
      intro p hp
      obtain ⟨q, hq, h⟩ := H ⟨p, hp⟩
      exact ⟨q.1, (maximal_iff a q).1 hq, h⟩
    obtain ⟨lo, hla, hF1, hlo⟩ := exists_lo a
    refine ⟨lo, claimA hla hlo, fun lo' hi' hB h1 h2 => claimB hla hF1 H' hB h1 h2⟩
  · rintro ⟨lo, hB, hmax⟩ p
    obtain ⟨q, hq, h⟩ := back hB hmax p.2
    exact ⟨⟨q, hq.1⟩, (maximal_iff a ⟨q, hq.1⟩).2 hq, h⟩
