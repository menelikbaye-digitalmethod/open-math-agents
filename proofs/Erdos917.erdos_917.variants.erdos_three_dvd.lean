import FormalConjectures.ErdosProblems.«917»

/-! The witness (as in the incumbent): the join of `t = k/3` disjoint odd cycles `C_m`, here as the
graph `H` on `Fin m × Fin t` (position, block), pulled back to `Fin (m*t)` along `finProdFinEquiv`.
Reused from the incumbent: this construction, the `3t`-colouring `3 * block + (3-colouring of the
cycle)`, the edge-deletion colourings (a cycle edge: its block gets 2 colours along the cut path; a
cross edge `uv`: `u` and `v` share one colour and their blocks are 2-coloured along the cut paths),
the odd-cycle induction showing each block needs a third colour, and the helper turning an
`ℕ`-valued proper map into a colouring. Adapted from our sibling proof of the `dirac` variant: one
colouring function `g` per deleted edge checked by `split_ifs`/`omega`, vertex criticality via the
edge colouring of an edge at that vertex and `Subgraph.topIso`, and counting by an injection.
New: blocks are not shifted; instead the single vertex with the top colour is recoloured with the
colour freed by the cut blocks; the `3t-1` lower bound picks three differently coloured vertices
per block and injects `range t ×ˢ range 3` into the colours; the edges are counted by injecting
`(Fin m × Fin t) × (Bool ⊕ Fin m × Fin (t-1))` into the darts. -/

open SimpleGraph Finset

namespace OMA

def E (m t : ℕ) : Fin (m*t) ≃ Fin m × Fin t := finProdFinEquiv.symm

def H (m t : ℕ) : SimpleGraph (Fin m × Fin t) :=
  .fromRel fun p q => p.2.1 ≠ q.2.1 ∨ p.1.1+1 = q.1.1 ∨ p.1.1+1 = q.1.1+m

def G (m t : ℕ) : SimpleGraph (Fin (m*t)) := (H m t).comap (E m t)

def g (m t bu pu bv pv b p : ℕ) : ℕ :=
  if b ≠ bu ∧ b ≠ bv then (if b+1 = t ∧ p+1 = m then 3*max bu bv+2 else 3*b + if p+1 = m then 2 else p%2)
  else if bu = bv then 3*b + (p + if p < pv then 0 else 1)%2
  else if p = (if b = bu then pu else pv) then 3*min bu bv+2
  else 3*b + (p + if p < (if b = bu then pu else pv) then 0 else 1)%2

lemma glt {m t} {u v x : Fin m × Fin t} : g m t u.2 u.1 v.2 v.1 x.2 x.1 < 3*t-1 := by
  unfold g; split_ifs <;> omega

set_option maxHeartbeats 2000000 in
lemma gp' {m t} (hm : 3 ≤ m) (ho : m%2 = 1) {u v a b : Fin m × Fin t}
    (huv : u.2.1 ≠ v.2.1 ∨ u.1.1+1 = v.1.1 ∨ u.1.1+1 = v.1.1+m)
    (h : a.2.1 ≠ b.2.1 ∨ a.1.1+1 = b.1.1 ∨ a.1.1+1 = b.1.1+m) (e : ¬(a = u ∧ b = v ∨ a = v ∧ b = u)) :
    g m t u.2 u.1 v.2 v.1 a.2 a.1 ≠ g m t u.2 u.1 v.2 v.1 b.2 b.1 := by
  simp [Prod.ext_iff, Fin.ext_iff] at e
  by_cases hs : (u.2:ℕ) = v.2 <;> simp only [g, hs, ↓reduceIte] <;> split_ifs <;> first | (clear e; omega) | omega

lemma gp {m t} (hm : 3 ≤ m) (ho : m%2 = 1) {u v a b : Fin m × Fin t}
    (huv : u.2.1 ≠ v.2.1 ∨ u.1.1+1 = v.1.1 ∨ u.1.1+1 = v.1.1+m)
    (h : (H m t).Adj a b) (e : ¬(a = u ∧ b = v ∨ a = v ∧ b = u)) :
    g m t u.2 u.1 v.2 v.1 a.2 a.1 ≠ g m t u.2 u.1 v.2 v.1 b.2 b.1 := by
  simp only [H, fromRel_adj] at h
  rcases h with ⟨-, h | h⟩
  · exact gp' hm ho huv h e
  · exact (gp' hm ho huv h (by tauto)).symm

lemma col {V : Type*} {H : SimpleGraph V} {k : ℕ} (f : V → ℕ) (hlt : ∀ v, f v < k)
    (hne : ∀ {a b}, H.Adj a b → f a ≠ f b) : H.Colorable k :=
  ⟨⟨fun v => ⟨f v, hlt v⟩, fun h e => hne h (congrArg Fin.val e)⟩⟩

lemma nc {m t} (hm : 3 ≤ m) (ho : m%2 = 1) (ht : 0 < t) (F : ℕ → ℕ → ℕ)
    (hb : ∀ j i, j < m → i < t → F j i < 3*t-1)
    (hf : ∀ j j' i i', j < m ∧ j' < m ∧ i < t ∧ i' < t ∧ (i ≠ i' ∨ j+1 = j' ∨ j+m = j'+1) →
      F j i ≠ F j' i') : False := by
  have : ∀ i, ∃ j, i < t → j < m ∧ F j i ≠ F 0 i ∧ F j i ≠ F 1 i := by
    intro i
    by_contra! h
    have k : ∀ k, 2*k < m → F (2*k) i = F 0 i := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        intro _
        have := ih (by omega)
        have := h (2*k+1)
        have := h (2*(k+1))
        have := hf (2*k) (2*k+1) i i
        have := hf (2*k+1) (2*(k+1)) i i
        omega
    exact hf 0 (2*(m/2)) i i (by have := h 0; omega) (k _ (by omega)).symm
  choose J hJ using this
  have := card_le_card_of_injOn (fun p : ℕ × ℕ => F (if p.2 = 0 then 0 else if p.2 = 1 then 1 else J p.1) p.1)
    (s := range t ×ˢ range 3) (t := range (3*t-1)) ?_ ?_
  · simp at this; omega
  · rintro ⟨i, r⟩ h
    simp at h ⊢
    have := hJ i h.1
    split_ifs <;> exact hb _ _ (by omega) h.1
  · rintro ⟨i, r⟩ h ⟨i', r'⟩ h' e
    simp at h h' e ⊢
    have := hJ i h.1
    have := hJ i' h'.1
    rcases eq_or_ne i i' with rfl | hi
    · have := hf 0 1 i i (by omega)
      split_ifs at e <;> omega
    · exact absurd e (hf _ _ _ _ (by split_ifs <;> omega))

set_option maxHeartbeats 2000000 in
lemma crit {m t} (hm : 3 ≤ m) (ho : m%2 = 1) (ht : 0 < t) : Erdos917.IsKCritical (G m t) (3*t) := by
  have hc : (G m t).chromaticNumber = (3*t : ℕ) := by
    rw [show 3*t = 3*t-1+1 by omega, Nat.cast_succ]
    exact chromaticNumber_eq_iff_colorable_not_colorable.2 ⟨col
      (fun x => 3*(E m t x).2.1 + if (E m t x).1.1+1 = m then 2 else (E m t x).1.1 % 2)
      (fun x => by split_ifs <;> omega)
      fun h => by simp [G, H, Fin.ext_iff] at h; split_ifs <;> omega,
      fun ⟨c⟩ => nc hm ho ht (fun j i => if h : j < m ∧ i < t then (c ((E m t).symm (⟨j, h.1⟩, ⟨i, h.2⟩))).1 else 0)
        (fun j i hj hi => by simp [hj, hi]) fun j j' i i' h => by
          rw [dif_pos ⟨h.1, h.2.2.1⟩, dif_pos ⟨h.2.1, h.2.2.2.1⟩]
          exact fun e => c.valid (by simp [G, H, Prod.ext_iff]; omega) (Fin.ext e)⟩
  have L : ∀ {V : Type} {H' : SimpleGraph V}, H'.Colorable (3*t-1) →
      H'.chromaticNumber < (G m t).chromaticNumber :=
    fun h => h.chromaticNumber_le.trans_lt (by rw [hc]; exact_mod_cast (by omega : 3*t-1 < 3*t))
  refine ⟨⟨hc, fun v => ?_⟩, fun e he => ?_⟩
  · obtain ⟨w, hw⟩ : ∃ w : Fin m, (E m t v).1.1+1 = w ∨ (E m t v).1.1+1 = w.1+m :=
      ⟨⟨if (E m t v).1.1+1 < m then (E m t v).1.1+1 else 0, by split_ifs <;> omega⟩,
        by dsimp only; split_ifs <;> omega⟩
    exact (L (col (fun x => g m t _ _ _ _ (E m t x.1).2 (E m t x.1).1) (fun _ => glt)
      fun h => by exact gp hm ho (v := (w, (E m t v).2)) (Or.inr hw) h.2.2 (by simp_all))).trans_eq (chromaticNumber_congr Subgraph.topIso).symm
  · induction e using Sym2.ind
    rcases he with ⟨-, h | h⟩
    on_goal 2 => rw [Sym2.eq_swap]
    all_goals exact L (col (fun x => g m t _ _ _ _ (E m t x).2 (E m t x).1) (fun _ => glt)
      fun h' => (deleteEdges_adj.1 h').elim fun h1 h2 => gp hm ho h h1 (by simpa using h2))

def nb (m t) (p : Fin m × Fin t) : Bool ⊕ Fin m × Fin (t-1) → Fin m × Fin t :=
  Sum.elim (fun b => (⟨if b then (if p.1.1+1 = m then 0 else p.1.1+1)
        else if p.1.1 = 0 then m-1 else p.1.1-1, by have := p.1.2; split_ifs <;> omega⟩, p.2))
      fun q => (q.1, ⟨if q.2.1 < p.2.1 then q.2.1 else q.2.1+1, by have := q.2.2; split_ifs <;> omega⟩)

lemma dadj {m t} (hm : 3 ≤ m) (p : Fin m × Fin t) (s) : (G m t).Adj ((E m t).symm p) ((E m t).symm (nb m t p s)) := by
  rcases s with (_|_) | q <;> simp [G, H, nb, Prod.ext_iff, Fin.ext_iff] <;> (try split_ifs) <;> omega

lemma cnt {m t} (hm : 3 ≤ m) : m*t*(2+m*(t-1)) ≤ 2*(G m t).edgeSet.ncard := by
  classical
  rw [← coe_edgeFinset, Set.ncard_coe_finset, ← dart_card_eq_twice_card_edges]
  refine (?_ : _ = Fintype.card ((Fin m × Fin t) × (Bool ⊕ Fin m × Fin (t-1)))).trans_le
    (Fintype.card_le_of_injective (fun x => ⟨(_, _), dadj hm x.1 x.2⟩) ?_)
  · simp
  · rintro ⟨p, (_|_) | q⟩ ⟨p', (_|_) | q'⟩ h <;> simp [Dart.ext_iff, nb, Prod.ext_iff, Fin.ext_iff] at h ⊢ <;>
      (try split_ifs at h) <;> omega

end OMA

theorem OMA.solution : type_of% @Erdos917.erdos_917.variants.erdos_three_dvd := by
  rintro _ hk ⟨t, rfl⟩ m hm hm3
  unfold Erdos917.conjecturedValue
  rw [Nat.mul_div_cancel_left t (by norm_num)]
  obtain ⟨s, rfl⟩ : ∃ s, t = s+1 := ⟨t-1, by omega⟩
  have h1 := OMA.cnt (t := s+1) hm3
  have h2 := Erdos917.edgeSet_ncard_le_f (OMA.crit hm3 (Nat.odd_iff.1 hm) (by omega : 0 < s+1))
  simp only [add_tsub_cancel_right] at h1
  have h3 : ((m*(s+1)*(2+m*s) : ℕ) : ℝ) ≤ 2 * (Erdos917.f (3*(s+1)) (m*(s+1)) : ℝ) := by
    exact_mod_cast h1.trans (by omega)
  have h4 : (1/2*(1-1/((s:ℝ)+1))*((m:ℝ)*(s+1))^2 + m*(s+1)) * 2 = m*(s+1)*(2+m*s) := by
    field_simp; ring
  push_cast at h3 ⊢
  linarith
