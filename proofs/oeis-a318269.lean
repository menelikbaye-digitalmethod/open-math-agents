import OMAStatements.S_oeis_a318269

/-!
Proof by weighted pairings. For vertex sets `s ⊆ t` of the ladder let `W t s` be the sum, over
the fixed-point-free involutions `f` of `t`, of the product over `x ∈ s` of `1` when `f x` is a
neighbour of `x` inside `s` and `X` otherwise. Freeing a vertex `v` of `s` gives
`W t s = X * W t (s - v) + (1 - X^2) * (sum over neighbours w of v in s of W (t - v - w) (s - v - w))`
(`W_rec`), and `W t ∅` counts the pairings of `t`. On the shapes with rows of lengths
`(a, a)`, `(a + 1, a)`, `(a + 2, a)` this is a linear transfer `V` on the coefficients
(`coeff_full`), with `a n` the coefficient of `X^8` for the full ladder (`a_eq`). The first
values of `V` are tabulated and checked by kernel computation, and the order-14 recurrence of the
denominator follows for all `n` by linearity (`int_id`).
-/

namespace OMA.L318269

open Finset Polynomial

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Fixed-point-free involutions of `t`, extended by the identity off `t`. -/
def Inv (t : Finset α) : Finset (Equiv.Perm α) :=
  univ.filter fun f => ∀ x, f (f x) = x ∧ (f x = x ↔ x ∉ t)

lemma mem_Inv {t : Finset α} {f : Equiv.Perm α} :
    f ∈ Inv t ↔ ∀ x, f (f x) = x ∧ (f x = x ↔ x ∉ t) := by
  simp [Inv]

lemma Inv_mem {t : Finset α} {f : Equiv.Perm α} (hf : f ∈ Inv t) {x : α} (hx : x ∈ t) :
    f x ∈ t ∧ f x ≠ x := by
  rw [mem_Inv] at hf
  have h1 : f x ≠ x := fun h => ((hf x).2.mp h) hx
  refine ⟨?_, h1⟩
  by_contra h
  have := (hf (f x)).2.mpr h
  rw [(hf x).1] at this
  exact h1 this.symm

lemma sum_fiber {M : Type*} [AddCommMonoid M] {t : Finset α} {v w : α} (hv : v ∈ t)
    (hw : w ∈ t) (hvw : v ≠ w) (F : Equiv.Perm α → M) :
    ∑ f ∈ (Inv t).filter (fun f => f v = w), F f =
      ∑ g ∈ Inv ((t.erase v).erase w), F (Equiv.swap v w * g) := by
  symm
  apply Finset.sum_nbij' (fun g => Equiv.swap v w * g) (fun f => Equiv.swap v w * f)
  · intro g hg
    rw [mem_filter]
    rw [mem_Inv] at hg
    have gv : g v = v := (hg v).2.mpr (by simp)
    have gw : g w = w := (hg w).2.mpr (by simp)
    refine ⟨?_, by simp [gv]⟩
    rw [mem_Inv]
    intro x
    by_cases hxv : x = v
    · subst hxv
      simp [gv, gw, Equiv.swap_apply_left, Equiv.swap_apply_right, Ne.symm hvw, hv]
    by_cases hxw : x = w
    · subst hxw
      simp [gv, gw, Equiv.swap_apply_left, Equiv.swap_apply_right, hvw, hw]
    have h1 : g x ≠ v := fun h => hxv (by rw [← (hg x).1, h, gv])
    have h2 : g x ≠ w := fun h => hxw (by rw [← (hg x).1, h, gw])
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne h1 h2,
      (hg x).1, Equiv.swap_apply_of_ne_of_ne hxv hxw, true_and]
    rw [(hg x).2]
    simp [hxv, hxw]
  · intro f hf
    rw [mem_filter] at hf
    obtain ⟨hf, hfv⟩ := hf
    rw [mem_Inv] at hf ⊢
    have fw : f w = v := by rw [← hfv, (hf v).1]
    intro x
    by_cases hxv : x = v
    · subst hxv
      simp [hfv, fw, Equiv.swap_apply_left, Equiv.swap_apply_right]
    by_cases hxw : x = w
    · subst hxw
      simp [hfv, fw, Equiv.swap_apply_left, Equiv.swap_apply_right]
    have h1 : f x ≠ v := fun h => hxw (by rw [← (hf x).1, h, hfv])
    have h2 : f x ≠ w := fun h => hxv (by rw [← (hf x).1, h, fw])
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne h1 h2,
      (hf x).1, Equiv.swap_apply_of_ne_of_ne hxv hxw, true_and]
    rw [(hf x).2]
    simp [hxv, hxw]
  · intro g _
    simp [Equiv.swap_mul_self_mul]
  · intro f _
    simp [Equiv.swap_mul_self_mul]
  · intro g _
    rfl

/-- Number of pairings of an `m`-set. -/
def D : ℕ → ℕ
  | 0 => 1
  | 1 => 0
  | (m + 2) => (m + 1) * D m

lemma card_Inv (t : Finset α) : (Inv t).card = D t.card := by
  induction h : t.card using Nat.strong_induction_on generalizing t with
  | _ m ih =>
  rcases t.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
  · subst h
    have : Inv (∅ : Finset α) = {1} := by
      ext f
      simp only [mem_Inv, notMem_empty, not_false_eq_true, iff_true, mem_singleton]
      constructor
      · intro hf
        ext x
        simp [(hf x).2]
      · rintro rfl
        simp
    simp [this, D]
  · have hmaps : ∀ f ∈ Inv t, f v ∈ t.erase v := by
      intro f hf
      obtain ⟨h1, h2⟩ := Inv_mem hf hv
      exact mem_erase.mpr ⟨h2, h1⟩
    rw [card_eq_sum_card_fiberwise hmaps]
    have hfib : ∀ w ∈ t.erase v, ((Inv t).filter (fun f => f v = w)).card = D (m - 2) := by
      intro w hw
      obtain ⟨hwv, hwt⟩ := mem_erase.mp hw
      rw [card_eq_sum_ones, sum_fiber hv hwt (Ne.symm hwv), ← card_eq_sum_ones]
      apply ih
      · have := card_pos.mpr ⟨v, hv⟩
        omega
      · rw [card_erase_of_mem (mem_erase.mpr ⟨hwv, hwt⟩), card_erase_of_mem hv]
        omega
    rw [sum_congr rfl hfib, sum_const, card_erase_of_mem hv, smul_eq_mul]
    rcases m with _ | _ | m
    · exact absurd h (card_pos.mpr ⟨v, hv⟩).ne'
    · simp [h, D]
    · simp [h, D]

variable (G : SimpleGraph α) [DecidableRel G.Adj]

/-- Weight of a pairing: `X` for each vertex of `s` whose partner is not an `s`-neighbour. -/
noncomputable def wt (s : Finset α) (f : Equiv.Perm α) : ℤ[X] :=
  ∏ x ∈ s, if f x ∈ s ∧ G.Adj x (f x) then 1 else X

/-- Weighted count of the fixed-point-free involutions of `t`. -/
noncomputable def W (t s : Finset α) : ℤ[X] := ∑ f ∈ Inv t, wt G s f

lemma wt_split {t s : Finset α} (hst : s ⊆ t) {v : α} (hv : v ∈ s) {f : Equiv.Perm α}
    (hf : f ∈ Inv t) :
    wt G s f = X * wt G (s.erase v) f +
      if f v ∈ s ∧ G.Adj v (f v) then (1 - X ^ 2) * wt G ((s.erase v).erase (f v)) f
      else 0 := by
  have hff : ∀ x, f (f x) = x := fun x => ((mem_Inv.mp hf) x).1
  have hwv : f v ≠ v := (Inv_mem hf (hst hv)).2
  have key : ∀ x, x ≠ v → x ≠ f v → f x ≠ v ∧ f x ≠ f v := by
    intro x h1 h2
    refine ⟨fun h => h2 ?_, fun h => h1 ?_⟩
    · rw [← h, hff]
    · rw [← hff x, h, hff]
  unfold wt
  rw [← mul_prod_erase s _ hv]
  split_ifs with hr
  · obtain ⟨hws, hadj⟩ := hr
    have hws' : f v ∈ s.erase v := mem_erase.mpr ⟨hwv, hws⟩
    rw [← mul_prod_erase (s.erase v)
        (fun x => if f x ∈ s ∧ G.Adj x (f x) then (1 : ℤ[X]) else X) hws',
      ← mul_prod_erase (s.erase v)
        (fun x => if f x ∈ s.erase v ∧ G.Adj x (f x) then (1 : ℤ[X]) else X) hws']
    have e1 : ∏ x ∈ (s.erase v).erase (f v),
        (if f x ∈ s ∧ G.Adj x (f x) then (1 : ℤ[X]) else X) =
        ∏ x ∈ (s.erase v).erase (f v),
        (if f x ∈ (s.erase v).erase (f v) ∧ G.Adj x (f x) then (1 : ℤ[X]) else X) := by
      apply prod_congr rfl
      intro x hx
      obtain ⟨h1, h2⟩ := key x (mem_erase.mp (mem_erase.mp hx).2).1 (mem_erase.mp hx).1
      simp [h1, h2]
    have e2 : ∏ x ∈ (s.erase v).erase (f v),
        (if f x ∈ s.erase v ∧ G.Adj x (f x) then (1 : ℤ[X]) else X) =
        ∏ x ∈ (s.erase v).erase (f v),
        (if f x ∈ (s.erase v).erase (f v) ∧ G.Adj x (f x) then (1 : ℤ[X]) else X) := by
      apply prod_congr rfl
      intro x hx
      obtain ⟨h1, h2⟩ := key x (mem_erase.mp (mem_erase.mp hx).2).1 (mem_erase.mp hx).1
      simp [h1, h2]
    have hve : v ∉ s.erase v := by simp
    rw [e1, e2]
    simp only [hff, hws, hadj, hadj.symm, hv, hve, and_self, if_true, if_false, false_and]
    ring
  · have e1 : ∏ x ∈ s.erase v, (if f x ∈ s ∧ G.Adj x (f x) then (1 : ℤ[X]) else X) =
        ∏ x ∈ s.erase v, (if f x ∈ s.erase v ∧ G.Adj x (f x) then (1 : ℤ[X]) else X) := by
      apply prod_congr rfl
      intro x hx
      by_cases hxw : x = f v
      · subst hxw
        have hn : ¬ G.Adj v (f v) := fun h => hr ⟨(mem_erase.mp hx).2, h⟩
        have hn' : ¬ G.Adj (f v) v := fun h => hn h.symm
        simp [hff, hn']
      · have h1 := (key x (mem_erase.mp hx).1 hxw).1
        simp [h1]
    rw [e1, add_zero]

lemma W_rec {t s : Finset α} (hst : s ⊆ t) {v : α} (hv : v ∈ s) :
    W G t s = X * W G t (s.erase v) + (1 - X ^ 2) *
      ∑ w ∈ s.filter (G.Adj v), W G ((t.erase v).erase w) ((s.erase v).erase w) := by
  unfold W
  rw [sum_congr rfl (fun f hf => wt_split G hst hv hf), sum_add_distrib, ← mul_sum, sum_ite,
    sum_const_zero, add_zero, ← mul_sum]
  congr 2
  rw [← sum_fiberwise_of_maps_to (g := fun f => f v) (t := s.filter (G.Adj v))]
  · apply sum_congr rfl
    intro w hw
    rw [mem_filter] at hw
    have hwv : v ≠ w := G.ne_of_adj hw.2
    rw [filter_filter]
    have hfl : (Inv t).filter (fun f => (f v ∈ s ∧ G.Adj v (f v)) ∧ f v = w) =
        (Inv t).filter (fun f => f v = w) := by
      apply filter_congr
      intro f _
      constructor
      · exact fun h => h.2
      · intro h
        exact ⟨h ▸ hw, h⟩
    rw [hfl, sum_congr rfl (fun f hf => by rw [(mem_filter.mp hf).2]),
      sum_fiber (hst hv) (hst hw.1) hwv]
    apply sum_congr rfl
    intro g hg
    unfold wt
    apply prod_congr rfl
    intro x hx
    have hxt : x ∈ (t.erase v).erase w := by
      simp only [mem_erase] at hx ⊢
      exact ⟨hx.1, hx.2.1, hst hx.2.2⟩
    have hgx := (Inv_mem hg hxt).1
    simp only [mem_erase] at hgx
    have : (Equiv.swap v w * g) x = g x := by
      simp only [Equiv.Perm.coe_mul, Function.comp_apply]
      exact Equiv.swap_apply_of_ne_of_ne hgx.2.1 hgx.1
    rw [this]
  · intro f hf
    rw [mem_filter] at hf ⊢
    exact hf.2

lemma W_empty (t : Finset α) : W G t ∅ = C ((D t.card : ℕ) : ℤ) := by
  simp [W, wt, ← card_Inv t]

lemma coeff_rec {p q r : ℤ[X]} (h : p = X * q + (1 - X ^ 2) * r) (e : ℕ) :
    p.coeff e = (if 1 ≤ e then q.coeff (e - 1) else 0) + r.coeff e -
      (if 2 ≤ e then r.coeff (e - 2) else 0) := by
  subst h
  rw [show (X : ℤ[X]) * q + (1 - X ^ 2) * r = X ^ 1 * q + r - X ^ 2 * r by ring]
  simp only [coeff_add, coeff_sub, coeff_X_pow_mul']

lemma W_rec' {t s : Finset α} (hst : s ⊆ t) {v : α} (hv : v ∈ s) (N : Finset α)
    (hN : ∀ w, w ∈ N ↔ w ∈ s ∧ G.Adj v w) :
    W G t s = X * W G t (s.erase v) + (1 - X ^ 2) *
      ∑ w ∈ N, W G ((t.erase v).erase w) ((s.erase v).erase w) := by
  have : s.filter (G.Adj v) = N := by
    ext w
    simp [hN]
  rw [W_rec G hst hv, this]

lemma sub1 {t s : Finset α} {j : ℕ} (hst : s ⊆ t) (hcard : t.card = s.card + j) {v : α}
    (hv : v ∈ s) : s.erase v ⊆ t ∧ t.card = (s.erase v).card + (j + 1) := by
  refine ⟨(erase_subset v s).trans hst, ?_⟩
  rw [card_erase_of_mem hv, hcard]
  have := card_pos.mpr ⟨v, hv⟩
  omega

lemma sub2 {t s : Finset α} {j : ℕ} (hst : s ⊆ t) (hcard : t.card = s.card + j) {v w : α}
    (hv : v ∈ s) (hw : w ∈ s) (hvw : v ≠ w) :
    (s.erase v).erase w ⊆ (t.erase v).erase w ∧
      ((t.erase v).erase w).card = ((s.erase v).erase w).card + j := by
  refine ⟨erase_subset_erase w (erase_subset_erase v hst), ?_⟩
  have hw' : w ∈ s.erase v := mem_erase.mpr ⟨hvw.symm, hw⟩
  rw [card_erase_of_mem hw', card_erase_of_mem hv,
    card_erase_of_mem ((erase_subset_erase v hst) hw'), card_erase_of_mem (hst hv), hcard]
  have : 2 ≤ s.card := by
    have := card_le_card (show ({v, w} : Finset α) ⊆ s by
      intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption)
    rwa [card_pair hvw] at this
  omega

lemma case0 {t s : Finset α} {j : ℕ} (hst : s ⊆ t) (hcard : t.card = s.card + j) {v : α}
    (hv : v ∈ s) (hN : ∀ w, w ∈ s → ¬ G.Adj v w) {A : ℕ → ℤ}
    (hA : s.erase v ⊆ t → t.card = (s.erase v).card + (j + 1) →
      ∀ e, (W G t (s.erase v)).coeff e = A e) (e : ℕ) :
    (W G t s).coeff e = if 1 ≤ e then A (e - 1) else 0 := by
  have h := W_rec' G hst hv ∅ (fun w => by simp; exact hN w)
  rw [sum_empty] at h
  rw [coeff_rec h e]
  obtain ⟨h1, h2⟩ := sub1 hst hcard hv
  simp [hA h1 h2]

lemma case1 {t s : Finset α} {j : ℕ} (hst : s ⊆ t) (hcard : t.card = s.card + j) {v w : α}
    (hv : v ∈ s) (hN : ∀ x, x ∈ ({w} : Finset α) ↔ x ∈ s ∧ G.Adj v x) {A B : ℕ → ℤ}
    (hA : s.erase v ⊆ t → t.card = (s.erase v).card + (j + 1) →
      ∀ e, (W G t (s.erase v)).coeff e = A e)
    (hB : (s.erase v).erase w ⊆ (t.erase v).erase w →
      ((t.erase v).erase w).card = ((s.erase v).erase w).card + j →
      ∀ e, (W G ((t.erase v).erase w) ((s.erase v).erase w)).coeff e = B e) (e : ℕ) :
    (W G t s).coeff e = (if 1 ≤ e then A (e - 1) else 0) + B e -
      (if 2 ≤ e then B (e - 2) else 0) := by
  have h := W_rec' G hst hv _ hN
  rw [sum_singleton] at h
  rw [coeff_rec h e]
  obtain ⟨h1, h2⟩ := sub1 hst hcard hv
  have hw := (hN w).mp (mem_singleton_self w)
  obtain ⟨h3, h4⟩ := sub2 hst hcard hv hw.1 (G.ne_of_adj hw.2)
  simp only [hA h1 h2, hB h3 h4]

lemma case2 {t s : Finset α} {j : ℕ} (hst : s ⊆ t) (hcard : t.card = s.card + j)
    {v w₁ w₂ : α} (hv : v ∈ s) (h12 : w₁ ≠ w₂)
    (hN : ∀ x, x ∈ ({w₁, w₂} : Finset α) ↔ x ∈ s ∧ G.Adj v x) {A B B' : ℕ → ℤ}
    (hA : s.erase v ⊆ t → t.card = (s.erase v).card + (j + 1) →
      ∀ e, (W G t (s.erase v)).coeff e = A e)
    (hB : (s.erase v).erase w₁ ⊆ (t.erase v).erase w₁ →
      ((t.erase v).erase w₁).card = ((s.erase v).erase w₁).card + j →
      ∀ e, (W G ((t.erase v).erase w₁) ((s.erase v).erase w₁)).coeff e = B e)
    (hB' : (s.erase v).erase w₂ ⊆ (t.erase v).erase w₂ →
      ((t.erase v).erase w₂).card = ((s.erase v).erase w₂).card + j →
      ∀ e, (W G ((t.erase v).erase w₂) ((s.erase v).erase w₂)).coeff e = B' e) (e : ℕ) :
    (W G t s).coeff e = (if 1 ≤ e then A (e - 1) else 0) + (B e + B' e) -
      (if 2 ≤ e then B (e - 2) + B' (e - 2) else 0) := by
  have h := W_rec' G hst hv _ hN
  rw [sum_pair h12] at h
  rw [coeff_rec h e]
  obtain ⟨h1, h2⟩ := sub1 hst hcard hv
  have hw₁ := (hN w₁).mp (by simp)
  have hw₂ := (hN w₂).mp (by simp)
  obtain ⟨h3, h4⟩ := sub2 hst hcard hv hw₁.1 (G.ne_of_adj hw₁.2)
  obtain ⟨h5, h6⟩ := sub2 hst hcard hv hw₂.1 (G.ne_of_adj hw₂.2)
  simp only [coeff_add, hA h1 h2, hB h3 h4, hB' h5 h6]

/-! ## The transfer state -/

/-- State: `x σ j e`, shape class `σ`, `j` free vertices, exponent `e`. -/
abbrev St := ℕ → ℕ → ℕ → ℤ

def s1 (x : St) (j e : ℕ) : ℤ :=
  (if 1 ≤ e then x 0 (j + 1) (e - 1) else 0) + x 1 j e - (if 2 ≤ e then x 1 j (e - 2) else 0)

def step (x : St) : St
  | 0, j, e => (if 1 ≤ e then s1 x (j + 1) (e - 1) else 0) + (x 2 j e + x 0 j e) -
      (if 2 ≤ e then x 2 j (e - 2) + x 0 j (e - 2) else 0)
  | 1, j, e => s1 x j e
  | _ + 2, j, e => (if 1 ≤ e then s1 x (j + 1) (e - 1) else 0) + x 0 j e -
      (if 2 ≤ e then x 0 j (e - 2) else 0)

def v0 : St := fun σ j e => if σ = 0 ∧ e = 0 then (D j : ℤ) else 0

def V : ℕ → St
  | 0 => v0
  | a + 1 => step (V a)

/-! ## The ladder -/

abbrev L (n : ℕ) : SimpleGraph (Fin 2 × Fin n) :=
  SimpleGraph.pathGraph 2 □ SimpleGraph.pathGraph n

lemma adj2 (r x : Fin 2) : (SimpleGraph.pathGraph 2).Adj r x ↔ x ≠ r := by
  fin_cases r <;> fin_cases x <;> simp [SimpleGraph.pathGraph_adj]

lemma fin2_ne (r x : Fin 2) : x = r + 1 ↔ x ≠ r := by
  fin_cases r <;> fin_cases x <;> decide

lemma ladj {n : ℕ} (x y : Fin 2 × Fin n) : (L n).Adj x y ↔
    (y.1 ≠ x.1 ∧ x.2 = y.2) ∨
      ((x.2.val + 1 = y.2.val ∨ y.2.val + 1 = x.2.val) ∧ x.1 = y.1) := by
  show (SimpleGraph.pathGraph 2 □ SimpleGraph.pathGraph n).Adj x y ↔ _
  rw [SimpleGraph.boxProd_adj, adj2, SimpleGraph.pathGraph_adj]

section ladder

variable (n : ℕ) [DecidableRel (L n).Adj]

def C0 (a : ℕ) : Prop := a ≤ n → ∀ (s t : Finset (Fin 2 × Fin n)) (j e : ℕ),
  (∀ x : Fin 2 × Fin n, x ∈ s ↔ x.2.val < a) → s ⊆ t → t.card = s.card + j →
    (W (L n) t s).coeff e = V a 0 j e

def C1 (a : ℕ) : Prop := a + 1 ≤ n → ∀ (r : Fin 2) (s t : Finset (Fin 2 × Fin n)) (j e : ℕ),
  (∀ x : Fin 2 × Fin n, x ∈ s ↔ x.2.val < if x.1 = r then a + 1 else a) → s ⊆ t →
    t.card = s.card + j → (W (L n) t s).coeff e = V (a + 1) 1 j e

def C2 (a : ℕ) : Prop := a + 2 ≤ n → ∀ (r : Fin 2) (s t : Finset (Fin 2 × Fin n)) (j e : ℕ),
  (∀ x : Fin 2 × Fin n, x ∈ s ↔ x.2.val < if x.1 = r then a + 2 else a) → s ⊆ t →
    t.card = s.card + j → (W (L n) t s).coeff e = V (a + 1) 2 j e

lemma c0_zero : C0 n 0 := by
  intro _ s t j e hs hst hcard
  have : s = ∅ := by
    ext x
    simp [hs]
  subst this
  rw [W_empty, coeff_C]
  simp [V, v0, hcard]

lemma c1_zero (h0 : C0 n 0) : C1 n 0 := by
  intro hn r s t j e hs hst hcard
  have hv : ((r, ⟨0, by omega⟩) : Fin 2 × Fin n) ∈ s := by simp [hs]
  rw [case0 (L n) hst hcard hv (A := fun e => V 0 0 (j + 1) e)]
  · simp [V, step, s1, v0]
  · intro w hw hadj
    rw [hs] at hw
    rcases w with ⟨w1, w2⟩
    simp [SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj] at hadj hw
    split_ifs at hw <;> omega
  · intro h1 h2 e
    exact h0 (by omega) _ _ _ _ (fun x => by
      rw [mem_erase, hs]
      rcases x with ⟨x1, x2⟩
      simp only [ne_eq, Prod.mk.injEq, Fin.ext_iff]
      split_ifs <;> omega) h1 h2

lemma c2_of (a : ℕ) (h0 : C0 n a) (h1 : C1 n a) : C2 n a := by
  intro hn r s t j e hs hst hcard
  have hv : ((r, ⟨a + 1, by omega⟩) : Fin 2 × Fin n) ∈ s := by simp [hs]
  rw [case1 (L n) hst hcard hv (w := (r, ⟨a, by omega⟩)) (A := fun e => V (a + 1) 1 (j + 1) e)
    (B := fun e => V a 0 j e)]
  · rfl
  · rintro ⟨x1, x2⟩
    fin_cases r <;> fin_cases x1 <;> simp [hs, SimpleGraph.pathGraph_adj, Fin.ext_iff] <;> omega
  · intro h2 h3 e
    exact h1 (by omega) r _ _ _ _ (fun x => by
      rcases x with ⟨x1, x2⟩
      fin_cases r <;> fin_cases x1 <;> simp [hs, Fin.ext_iff] <;> omega) h2 h3
  · intro h2 h3 e
    exact h0 (by omega) _ _ _ _ (fun x => by
      rcases x with ⟨x1, x2⟩
      fin_cases r <;> fin_cases x1 <;> simp [hs, Fin.ext_iff] <;> omega) h2 h3

lemma c1_succ (a : ℕ) (h0 : C0 n (a + 1)) (h1 : C1 n a) : C1 n (a + 1) := by
  intro hn r s t j e hs hst hcard
  have hv : ((r, ⟨a + 1, by omega⟩) : Fin 2 × Fin n) ∈ s := by simp [hs]
  rw [case1 (L n) hst hcard hv (w := (r, ⟨a, by omega⟩)) (A := fun e => V (a + 1) 0 (j + 1) e)
    (B := fun e => V (a + 1) 1 j e)]
  · rfl
  · rintro ⟨x1, x2⟩
    fin_cases r <;> fin_cases x1 <;> simp [hs, SimpleGraph.pathGraph_adj, Fin.ext_iff] <;> omega
  · intro h2 h3 e
    exact h0 (by omega) _ _ _ _ (fun x => by
      rcases x with ⟨x1, x2⟩
      fin_cases r <;> fin_cases x1 <;> simp [hs, Fin.ext_iff] <;> omega) h2 h3
  · intro h2 h3 e
    exact h1 (by omega) (r + 1) _ _ _ _ (fun x => by
      rcases x with ⟨x1, x2⟩
      fin_cases r <;> fin_cases x1 <;> simp [hs, Fin.ext_iff] <;> omega) h2 h3

lemma c0_one (h0 : C0 n 0) (h1 : C1 n 0) : C0 n 1 := by
  intro hn s t j e hs hst hcard
  have hv : ((0, ⟨0, by omega⟩) : Fin 2 × Fin n) ∈ s := by simp [hs]
  rw [case1 (L n) hst hcard hv (w := (1, ⟨0, by omega⟩)) (A := fun e => V 1 1 (j + 1) e)
    (B := fun e => V 0 0 j e)]
  · simp [V, step, v0]
  · rintro ⟨x1, x2⟩
    fin_cases x1 <;> simp [hs, SimpleGraph.pathGraph_adj, Fin.ext_iff] <;> omega
  · intro h2 h3 e
    exact h1 (by omega) 1 _ _ _ _ (fun x => by
      rcases x with ⟨x1, x2⟩
      fin_cases x1 <;> simp [hs, Fin.ext_iff] <;> omega) h2 h3
  · intro h2 h3 e
    exact h0 (by omega) _ _ _ _ (fun x => by
      rcases x with ⟨x1, x2⟩
      fin_cases x1 <;> simp [hs, Fin.ext_iff] <;> omega) h2 h3

lemma c0_succ2 (a : ℕ) (h0 : C0 n (a + 1)) (h1 : C1 n (a + 1)) (h2 : C2 n a) :
    C0 n (a + 2) := by
  intro hn s t j e hs hst hcard
  have hv : ((0, ⟨a + 1, by omega⟩) : Fin 2 × Fin n) ∈ s := by simp [hs]
  rw [case2 (L n) hst hcard hv (w₁ := (0, ⟨a, by omega⟩)) (w₂ := (1, ⟨a + 1, by omega⟩))
    (A := fun e => V (a + 2) 1 (j + 1) e) (B := fun e => V (a + 1) 2 j e)
    (B' := fun e => V (a + 1) 0 j e)]
  · rfl
  · simp
  · rintro ⟨x1, x2⟩
    fin_cases x1 <;> simp [hs, SimpleGraph.pathGraph_adj, Fin.ext_iff] <;> omega
  · intro h3 h4 e
    exact h1 (by omega) 1 _ _ _ _ (fun x => by
      rcases x with ⟨x1, x2⟩
      fin_cases x1 <;> simp [hs, Fin.ext_iff] <;> omega) h3 h4
  · intro h3 h4 e
    exact h2 (by omega) 1 _ _ _ _ (fun x => by
      rcases x with ⟨x1, x2⟩
      fin_cases x1 <;> simp [hs, Fin.ext_iff] <;> omega) h3 h4
  · intro h3 h4 e
    exact h0 (by omega) _ _ _ _ (fun x => by
      rcases x with ⟨x1, x2⟩
      fin_cases x1 <;> simp [hs, Fin.ext_iff] <;> omega) h3 h4

lemma call (a : ℕ) : C0 n a ∧ C1 n a ∧ C2 n a ∧ C0 n (a + 1) := by
  induction a with
  | zero =>
    have h0 := c0_zero n
    have h1 := c1_zero n h0
    exact ⟨h0, h1, c2_of n 0 h0 h1, c0_one n h0 h1⟩
  | succ a ih =>
    obtain ⟨_, h1, h2, h0'⟩ := ih
    have h1' := c1_succ n a h0' h1
    exact ⟨h0', h1', c2_of n (a + 1) h0' h1', c0_succ2 n a h0' h1' h2⟩

lemma coeff_full (e : ℕ) : (W (L n) univ univ).coeff e = V n 0 0 e :=
  (call n n).1 le_rfl univ univ 0 e (by simp) (subset_refl _) (by simp)

end ladder

open Classical in
lemma a_eq (n : ℕ) : (OMA.S_oeis_a318269.a n : ℤ) = V n 0 0 8 := by
  rw [← coeff_full n 8]
  unfold OMA.S_oeis_a318269.a W wt
  rw [Fintype.card_subtype, finsetSum_coeff]
  simp only [mem_univ, true_and, prod_ite, prod_const_one, prod_const, one_mul, coeff_X_pow]
  rw [sum_boole, Inv, filter_filter]
  congr 2
  apply filter_congr
  intro f _
  simp only [mem_univ, not_true_eq_false, iff_false, ne_eq]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun x => ⟨(h1 x).2, (h1 x).1⟩, h2.symm⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun x => ⟨(h1 x).2, (h1 x).1⟩, h2.symm⟩

/-! ## The values of the transfer for small `a` -/

/-- `tb[a][σ][j][e] = V a σ j e` for `a ≤ 14` and `j + e ≤ 8`. -/
def tb : List (List (List (List ℤ))) :=
  [[[[1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [3, 0, 0, 0, 0], [0, 0, 0, 0], [15, 0, 0], [0, 0], [105]],
     [[0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0], [0, 0], [0]],
     [[0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0], [0, 0], [0]]],
    [[[1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 2, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [3, 0, 12, 0, 0], [0, 0, 0, 0], [15, 0, 90], [0, 0], [105]],
     [[0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0], [0, 3, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 15, 0, 0], [0, 0, 0], [0, 105], [0]],
     [[1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 2, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [3, 0, 12, 0, 0], [0, 0, 0, 0], [15, 0, 90], [0, 0], [105]]],
    [[[2, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [2, 0, 8, 0, 5, 0, 0], [0, 0, 0, 0, 0, 0], [6, 0, 48, 0, 51], [0, 0, 0, 0], [30, 0, 360], [0, 0], [210]],
     [[0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 2, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0], [0, 6, 0, 9, 0, 0], [0, 0, 0, 0, 0], [0, 30, 0, 75], [0, 0, 0], [0, 210], [0]],
     [[1, 0, 1, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 7, 0, 7, 0, 0], [0, 0, 0, 0, 0, 0], [3, 0, 39, 0, 63], [0, 0, 0, 0], [15, 0, 285], [0, 0], [105]]],
    [[[3, 0, 2, 0, 8, 0, 2, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [3, 0, 24, 0, 48, 0, 30], [0, 0, 0, 0, 0, 0], [9, 0, 138, 0, 432], [0, 0, 0, 0], [45, 0, 1020], [0, 0], [315]],
     [[0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 4, 0, 7, 0, 4, 0, 0], [0, 0, 0, 0, 0, 0, 0], [0, 12, 0, 51, 0, 42], [0, 0, 0, 0, 0], [0, 60, 0, 405], [0, 0, 0], [0, 420], [0]],
     [[2, 0, 2, 0, 8, 0, 3, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [2, 0, 18, 0, 48, 0, 37], [0, 0, 0, 0, 0, 0], [6, 0, 102, 0, 408], [0, 0, 0, 0], [30, 0, 750], [0, 0], [210]]],
    [[[5, 0, 6, 0, 39, 0, 34, 0, 21], [0, 0, 0, 0, 0, 0, 0, 0], [5, 0, 58, 0, 231, 0, 394], [0, 0, 0, 0, 0, 0], [15, 0, 330, 0, 1965], [0, 0, 0, 0], [75, 0, 2430], [0, 0], [525]],
     [[0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 7, 0, 27, 0, 45, 0, 26], [0, 0, 0, 0, 0, 0, 0], [0, 21, 0, 177, 0, 423], [0, 0, 0, 0, 0], [0, 105, 0, 1365], [0, 0, 0], [0, 735], [0]],
     [[3, 0, 6, 0, 33, 0, 39, 0, 24], [0, 0, 0, 0, 0, 0, 0, 0], [3, 0, 42, 0, 201, 0, 405], [0, 0, 0, 0, 0, 0], [9, 0, 234, 0, 1659], [0, 0, 0, 0], [45, 0, 1710], [0, 0], [315]]],
    [[[8, 0, 16, 0, 138, 0, 250, 0, 347], [0, 0, 0, 0, 0, 0, 0, 0], [8, 0, 128, 0, 818, 0, 2578], [0, 0, 0, 0, 0, 0], [24, 0, 720, 0, 6750], [0, 0, 0, 0], [120, 0, 5280], [0, 0], [840]],
     [[0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 12, 0, 78, 0, 249, 0, 375], [0, 0, 0, 0, 0, 0, 0], [0, 36, 0, 486, 0, 2211], [0, 0, 0, 0, 0], [0, 180, 0, 3690], [0, 0, 0], [0, 1260], [0]],
     [[5, 0, 13, 0, 111, 0, 244, 0, 362], [0, 0, 0, 0, 0, 0, 0, 0], [5, 0, 89, 0, 659, 0, 2374], [0, 0, 0, 0, 0, 0], [15, 0, 495, 0, 5325], [0, 0, 0, 0], [75, 0, 3615], [0, 0], [525]]],
    [[[13, 0, 36, 0, 414, 0, 1234, 0, 2919], [0, 0, 0, 0, 0, 0, 0, 0], [13, 0, 264, 0, 2430, 0, 11950], [0, 0, 0, 0, 0, 0], [39, 0, 1476, 0, 19650], [0, 0, 0, 0], [195, 0, 10800], [0, 0], [1365]],
     [[0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 20, 0, 194, 0, 989, 0, 2704], [0, 0, 0, 0, 0, 0, 0], [0, 60, 0, 1170, 0, 8475], [0, 0, 0, 0, 0], [0, 300, 0, 8790], [0, 0, 0], [0, 2100], [0]],
     [[8, 0, 28, 0, 316, 0, 1101, 0, 2801], [0, 0, 0, 0, 0, 0, 0, 0], [8, 0, 180, 0, 1860, 0, 10235], [0, 0, 0, 0, 0, 0], [24, 0, 996, 0, 14820], [0, 0, 0, 0], [120, 0, 7260], [0, 0], [840]]],
    [[[21, 0, 76, 0, 1104, 0, 4830, 0, 17050], [0, 0, 0, 0, 0, 0, 0, 0], [21, 0, 522, 0, 6432, 0, 44850], [0, 0, 0, 0, 0, 0], [63, 0, 2904, 0, 51288], [0, 0, 0, 0], [315, 0, 21210], [0, 0], [2205]],
     [[0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 33, 0, 438, 0, 3225, 0, 13665], [0, 0, 0, 0, 0, 0, 0], [0, 99, 0, 2586, 0, 26955], [0, 0, 0, 0, 0], [0, 495, 0, 19290], [0, 0, 0], [0, 3465], [0]],
     [[13, 0, 56, 0, 816, 0, 4045, 0, 15350], [0, 0, 0, 0, 0, 0, 0, 0], [13, 0, 350, 0, 4752, 0, 36475], [0, 0, 0, 0, 0, 0], [39, 0, 1932, 0, 37464], [0, 0, 0, 0], [195, 0, 14070], [0, 0], [1365]]],
    [[[34, 0, 152, 0, 2715, 0, 16174, 0, 78815], [0, 0, 0, 0, 0, 0, 0, 0], [34, 0, 1000, 0, 15703, 0, 145798], [0, 0, 0, 0, 0, 0], [102, 0, 5544, 0, 123921], [0, 0, 0, 0], [510, 0, 40440], [0, 0], [3570]],
     [[0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 54, 0, 927, 0, 9219, 0, 55290], [0, 0, 0, 0, 0, 0, 0], [0, 162, 0, 5391, 0, 75657], [0, 0, 0, 0, 0], [0, 810, 0, 40005], [0, 0, 0], [0, 5670], [0]],
     [[21, 0, 109, 0, 1955, 0, 12945, 0, 67510], [0, 0, 0, 0, 0, 0, 0, 0], [21, 0, 663, 0, 11301, 0, 114075], [0, 0, 0, 0, 0, 0], [63, 0, 3651, 0, 88389], [0, 0, 0, 0], [315, 0, 26565], [0, 0], [2205]]],
    [[[55, 0, 294, 0, 6282, 0, 48444, 0, 309075], [0, 0, 0, 0, 0, 0, 0, 0], [55, 0, 1872, 0, 36114, 0, 427056], [0, 0, 0, 0, 0, 0], [165, 0, 10350, 0, 282750], [0, 0, 0, 0], [825, 0, 75420], [0, 0], [5775]],
     [[0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 88, 0, 1873, 0, 23995, 0, 191869], [0, 0, 0, 0, 0, 0, 0], [0, 264, 0, 10773, 0, 194187], [0, 0, 0, 0, 0], [0, 1320, 0, 79635], [0, 0, 0], [0, 9240], [0]],
     [[34, 0, 206, 0, 4436, 0, 37454, 0, 254510], [0, 0, 0, 0, 0, 0, 0, 0], [34, 0, 1230, 0, 25476, 0, 324282], [0, 0, 0, 0, 0, 0], [102, 0, 6762, 0, 198012], [0, 0, 0, 0], [510, 0, 49170], [0, 0], [3570]]],
    [[[89, 0, 554, 0, 13875, 0, 133416, 0, 1072617], [0, 0, 0, 0, 0, 0, 0, 0], [89, 0, 3442, 0, 79347, 0, 1155912], [0, 0, 0, 0, 0, 0], [267, 0, 18990, 0, 617385], [0, 0, 0, 0], [1335, 0, 138270], [0, 0], [9345]],
     [[0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 143, 0, 3657, 0, 58236, 0, 594930], [0, 0, 0, 0, 0, 0, 0], [0, 429, 0, 20859, 0, 466164], [0, 0, 0, 0, 0], [0, 2145, 0, 153735], [0, 0, 0], [0, 15015], [0]],
     [[55, 0, 382, 0, 9645, 0, 100398, 0, 855561], [0, 0, 0, 0, 0, 0, 0, 0], [55, 0, 2246, 0, 55101, 0, 857106], [0, 0, 0, 0, 0, 0], [165, 0, 12330, 0, 426135], [0, 0, 0, 0], [825, 0, 89610], [0, 0], [5775]]],
    [[[144, 0, 1024, 0, 29540, 0, 344220, 0, 3386970], [0, 0, 0, 0, 0, 0, 0, 0], [144, 0, 6240, 0, 168180, 0, 2941260], [0, 0, 0, 0, 0, 0], [432, 0, 34368, 0, 1302060], [0, 0, 0, 0], [2160, 0, 250080], [0, 0], [15120]],
     [[0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 232, 0, 6956, 0, 133926, 0, 1692606], [0, 0, 0, 0, 0, 0, 0], [0, 696, 0, 39420, 0, 1062690], [0, 0, 0, 0, 0], [0, 3480, 0, 289860], [0, 0, 0], [0, 24360], [0]],
     [[89, 0, 697, 0, 20277, 0, 253467, 0, 2631807], [0, 0, 0, 0, 0, 0, 0, 0], [89, 0, 4049, 0, 115325, 0, 2139255], [0, 0, 0, 0, 0, 0], [267, 0, 22203, 0, 888255], [0, 0, 0, 0], [1335, 0, 161295], [0, 0], [9345]]],
    [[[233, 0, 1864, 0, 61060, 0, 843020, 0, 9921030], [0, 0, 0, 0, 0, 0, 0, 0], [233, 0, 11184, 0, 346308, 0, 7122340], [0, 0, 0, 0, 0, 0], [699, 0, 61512, 0, 2670204], [0, 0, 0, 0], [3495, 0, 447360], [0, 0], [24465]],
     [[0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 376, 0, 12964, 0, 295150, 0, 4499940], [0, 0, 0, 0, 0, 0, 0], [0, 1128, 0, 73092, 0, 2325330], [0, 0, 0, 0, 0], [0, 5640, 0, 536460], [0, 0, 0], [0, 39480], [0]],
     [[144, 0, 1256, 0, 41480, 0, 609830, 0, 7542690], [0, 0, 0, 0, 0, 0, 0, 0], [144, 0, 7224, 0, 235032, 0, 5098410], [0, 0, 0, 0, 0, 0], [432, 0, 39576, 0, 1804152], [0, 0, 0, 0], [2160, 0, 287400], [0, 0], [15120]]],
    [[[377, 0, 3352, 0, 123192, 0, 1978804, 0, 27338000], [0, 0, 0, 0, 0, 0, 0, 0], [377, 0, 19858, 0, 696408, 0, 16561852], [0, 0, 0, 0, 0, 0], [1131, 0, 109092, 0, 5351448], [0, 0, 0, 0], [5655, 0, 793050], [0, 0], [39585]],
     [[0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 609, 0, 23772, 0, 628494, 0, 11327130], [0, 0, 0, 0, 0, 0, 0], [0, 1827, 0, 133476, 0, 4922442], [0, 0, 0, 0, 0], [0, 9135, 0, 978180], [0, 0, 0], [0, 63945], [0]],
     [[233, 0, 2240, 0, 82968, 0, 1410454, 0, 20405140], [0, 0, 0, 0, 0, 0, 0, 0], [233, 0, 12778, 0, 468600, 0, 11698474], [0, 0, 0, 0, 0, 0], [699, 0, 69948, 0, 3586872], [0, 0, 0, 0], [3495, 0, 507810], [0, 0], [24465]]],
    [[[610, 0, 5968, 0, 243589, 0, 4484228, 0, 71614370], [0, 0, 0, 0, 0, 0, 0, 0], [610, 0, 34984, 0, 1373113, 0, 37235732], [0, 0, 0, 0, 0, 0], [1830, 0, 192000, 0, 10521375], [0, 0, 0, 0], [9150, 0, 1395240], [0, 0], [64050]],
     [[0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 986, 0, 43021, 0, 1301130, 0, 27260488], [0, 0, 0, 0, 0, 0, 0], [0, 2958, 0, 240741, 0, 10140414], [0, 0, 0, 0, 0], [0, 14790, 0, 1762095], [0, 0, 0], [0, 103530], [0]],
     [[377, 0, 3961, 0, 162861, 0, 3156742, 0, 52619684], [0, 0, 0, 0, 0, 0, 0, 0], [377, 0, 22439, 0, 917291, 0, 26005858], [0, 0, 0, 0, 0, 0], [1131, 0, 122751, 0, 7004451], [0, 0, 0, 0], [5655, 0, 890925], [0, 0], [39585]]]]

def T (a σ j e : ℕ) : ℤ := (((tb.getD a []).getD σ []).getD j []).getD e 0

/-- Coefficients of the denominator. -/
def qc (i : ℕ) : ℤ := [1, -9, 31, -44, -4, 84, -66, -46, 74, 4, -36, 4, 9, -1, -1].getD i 0

/-- Coefficients of the numerator. -/
def pc (i : ℕ) : ℤ := [0, 0, 0, 0, 21, 158, 447, 612, 502, 230, 93, 10, 5, 0].getD i 0

lemma step_congr {x y : St} (h : ∀ σ j e, σ ≤ 2 → j + e ≤ 8 → x σ j e = y σ j e)
    (σ j e : ℕ) (hσ : σ ≤ 2) (hje : j + e ≤ 8) : step x σ j e = step y σ j e := by
  rcases σ with _ | _ | _ | σ
  · simp only [step, s1]
    split_ifs <;> simp (disch := omega) only [h]
  · simp only [step, s1]
    split_ifs <;> simp (disch := omega) only [h]
  · simp only [step, s1]
    split_ifs <;> simp (disch := omega) only [h]
  · omega

lemma step_sum (c : ℕ → ℤ) (x : ℕ → St) (s : Finset ℕ) (σ j e : ℕ) :
    step (fun σ j e => ∑ i ∈ s, c i * x i σ j e) σ j e = ∑ i ∈ s, c i * step (x i) σ j e := by
  rcases σ with _ | _ | σ <;> simp only [step, s1] <;> split_ifs <;>
    simp only [mul_add, mul_sub, mul_zero, add_zero, sub_zero, sum_add_distrib, sum_sub_distrib,
      sum_const_zero]

lemma V_T : ∀ a, a ≤ 14 → ∀ σ j e, σ ≤ 2 → j + e ≤ 8 → V a σ j e = T a σ j e := by
  have k0 : ∀ σ < 3, ∀ j < 9, ∀ e < 9, j + e ≤ 8 → v0 σ j e = T 0 σ j e := by
    decide +kernel
  have k1 : ∀ a < 14, ∀ σ < 3, ∀ j < 9, ∀ e < 9, j + e ≤ 8 →
      step (T a) σ j e = T (a + 1) σ j e := by
    decide +kernel
  intro a
  induction a with
  | zero => intro _ σ j e hσ hje; exact k0 σ (by omega) j (by omega) e (by omega) hje
  | succ a ih =>
    intro ha σ j e hσ hje
    change step (V a) σ j e = _
    rw [step_congr (fun σ j e hσ hje => ih (by omega) σ j e hσ hje) σ j e hσ hje]
    exact k1 a (by omega) σ (by omega) j (by omega) e (by omega) hje

def Y (m : ℕ) : St := fun σ j e => ∑ i ∈ range 15, qc i * V (m + 14 - i) σ j e

lemma Y_succ (m σ j e : ℕ) : Y (m + 1) σ j e = step (Y m) σ j e := by
  unfold Y
  rw [step_sum]
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  rw [show m + 1 + 14 - i = (m + 14 - i) + 1 by omega]
  rfl

lemma Y_zero : ∀ m σ j e, σ ≤ 2 → j + e ≤ 8 → Y m σ j e = 0 := by
  have k2 : ∀ σ < 3, ∀ j < 9, ∀ e < 9, j + e ≤ 8 →
      ∑ i ∈ range 15, qc i * T (14 - i) σ j e = 0 := by
    decide +kernel
  intro m
  induction m with
  | zero =>
    intro σ j e hσ hje
    unfold Y
    rw [← k2 σ (by omega) j (by omega) e (by omega) hje]
    apply sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    rw [zero_add, V_T _ (by omega) σ j e hσ hje]
  | succ m ih =>
    intro σ j e hσ hje
    rw [Y_succ, step_congr (y := fun _ _ _ => 0) ih σ j e hσ hje]
    rcases σ with _ | _ | σ <;> simp [step, s1]

lemma coeff_term (f : ℕ → ℚ) (c : ℚ) (i N : ℕ) :
    PowerSeries.coeff N (PowerSeries.mk f * (PowerSeries.C c * PowerSeries.X ^ i)) =
      c * (if i ≤ N then f (N - i) else 0) := by
  rw [mul_left_comm, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow',
    PowerSeries.coeff_mk]

lemma coeff_term2 (c : ℚ) (i N : ℕ) :
    PowerSeries.coeff N (PowerSeries.C c * PowerSeries.X ^ i) = if N = i then c else 0 := by
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  split_ifs <;> simp

lemma int_id (N : ℕ) :
    ∑ i ∈ range 15, qc i * (if i ≤ N then V (N - i) 0 0 8 else 0) = pc N := by
  by_cases hN : N < 14
  · have k3 : ∀ N < 14, ∑ i ∈ range 15, qc i * (if i ≤ N then T (N - i) 0 0 8 else 0)
        = pc N := by
      decide +kernel
    rw [← k3 N hN]
    apply sum_congr rfl
    intro i _
    split_ifs with h
    · rw [V_T _ (by omega) 0 0 8 (by omega) (by omega)]
    · rfl
  · obtain ⟨m, rfl⟩ : ∃ m, N = m + 14 := ⟨N - 14, by omega⟩
    have hp : pc (m + 14) = 0 := by
      unfold pc
      rw [List.getD_eq_default _ _ (by simp <;> omega)]
    rw [hp, ← Y_zero m 0 0 8 (by omega) (by omega)]
    unfold Y
    apply sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    rw [if_pos (by omega)]

end OMA.L318269

open OMA.L318269 Finset PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a318269.main := by
  have hQ : ((1 - X) ^ 4 * (1 - X - X ^ 2) ^ 5 : PowerSeries ℚ) =
      ∑ i ∈ range 15, ((qc i : ℤ) : PowerSeries ℚ) * X ^ i := by
    simp only [sum_range_succ, sum_range_zero, qc, List.getD_cons_succ, List.getD_cons_zero]
    push_cast
    ring
  have hP : (X ^ 2 * (5 * X ^ 10 + 10 * X ^ 9 + 93 * X ^ 8 + 230 * X ^ 7 + 502 * X ^ 6 + 612 * X ^ 5 +
        447 * X ^ 4 + 158 * X ^ 3 + 21 * X ^ 2) : PowerSeries ℚ) =
      ∑ i ∈ range 15, ((pc i : ℤ) : PowerSeries ℚ) * X ^ i := by
    simp only [sum_range_succ, sum_range_zero, pc, List.getD_cons_succ, List.getD_cons_zero,
      List.getD_nil]
    push_cast
    ring
  rw [hQ, hP]
  ext N
  simp only [← map_intCast (C (R := ℚ)), mul_sum, map_sum, coeff_term, coeff_term2, sum_ite_eq]
  have h2 : ∀ n, ((OMA.S_oeis_a318269.a n : ℕ) : ℚ) = ((V n 0 0 8 : ℤ) : ℚ) := by
    intro n
    rw [← a_eq]
    push_cast
    rfl
  simp only [h2]
  have h3 := int_id N
  have h4 : (if N ∈ range 15 then (pc N : ℚ) else 0) = (pc N : ℚ) := by
    split_ifs with h
    · rfl
    · rw [mem_range] at h
      have : pc N = 0 := by
        unfold pc
        rw [List.getD_eq_default _ _ (by simp <;> omega)]
      rw [this]
      simp
  rw [h4, ← h3]
  push_cast
  apply sum_congr rfl
  intro i _
  split_ifs <;> simp
