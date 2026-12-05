import FormalConjectures.Wikipedia.HedetniemiConjecture

/-!
# Proof of El-Zahar–Sauer (1985)

Proves `HedetniemiConjecture.hedetniemi_conjecture.variants.el_zahar_sauer`:
if `min G.chromaticNumber H.chromaticNumber ≤ 4` for finite simple graphs `G, H`,
then `(tensorProd G H).chromaticNumber = min G.chromaticNumber H.chromaticNumber`.
-/

open SimpleGraph HedetniemiConjecture Finset

namespace EZS

variable {α β : Type*} {G : SimpleGraph α} {H : SimpleGraph β}

def wsum (F : α → α → ℤ) : ∀ {u v : α}, G.Walk u v → ℤ
  | _, _, .nil => 0
  | u, _, .cons (v := v) _ w => F u v + wsum F w

lemma wsum_app (F : α → α → ℤ) {u v w : α} (p : G.Walk u v) (q : G.Walk v w) :
    wsum F (p.append q) = wsum F p + wsum F q := by
  induction p with | nil => simp [wsum] | cons _ _ ih => simp [wsum, ih, add_assoc]

lemma wsum_rev (F : α → α → ℤ) (hs : ∀ {u v}, G.Adj u v → F v u = - F u v)
    {u v : α} (p : G.Walk u v) : wsum F p.reverse = - wsum F p := by
  induction p with
  | nil => simp [wsum]
  | cons h _ ih => have := hs h; simp only [Walk.reverse_cons, wsum_app, wsum, add_zero, ih]; omega

lemma to_cyc {u : α} (W : G.Walk u u) [NeZero W.length] :
    ∃ f : Fin W.length → α, (∀ i, G.Adj (f i) (f (i + 1))) ∧
      (∀ F : α → α → ℤ, ∑ i, F (f i) (f (i + 1)) = wsum F W) := by
  have hgv : ∀ {a b} (p : G.Walk a b), (∀ k < p.length, G.Adj (p.getVert k) (p.getVert (k + 1))) ∧
      (∀ F : α → α → ℤ, ∑ k : Fin p.length, F (p.getVert k) (p.getVert (k + 1)) = wsum F p) := by
    intro a b p; induction p with
    | nil => exact ⟨fun _ h => (Nat.not_lt_zero _ h).elim, fun _ => by rw [Walk.length_nil, Fin.sum_univ_zero]; rfl⟩
    | cons e _ ih =>
      refine ⟨fun | 0, _ => by simpa using e | k + 1, hk => ih.1 k (Nat.lt_of_succ_lt_succ hk), fun F => ?_⟩
      rw [Walk.length_cons, Fin.sum_univ_succ]; simp [wsum, ih.2 F]
  have hs (i : Fin W.length) : W.getVert (i + 1).val = W.getVert (i.val + 1) := by
    rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod]
    rcases eq_or_lt_of_le (Nat.add_one_le_iff.mpr i.isLt) with h | h
    · rw [h, Nat.mod_self, Walk.getVert_zero, Walk.getVert_length]
    · rw [Nat.mod_eq_of_lt h]
  exact ⟨fun i => W.getVert i, fun i => by dsimp only; rw [hs]; exact (hgv W).1 i i.isLt,
    fun F => by simp_rw [hs]; exact (hgv W).2 F⟩

lemma fin_shift {n : ℕ} [NeZero n] {M : Type*} [AddCommMonoid M] (a : Fin n) (F : Fin n → M) :
    ∑ i, F (i + a) = ∑ i, F i := Equiv.sum_comp (Equiv.addRight a) F

lemma fin_sum_mod2 : ∀ {n : ℕ} (k : ℤ) (F : Fin n → ℤ), (∀ i, F i % 2 = k % 2) → (∑ i, F i) % 2 = (n * k) % 2
  | 0, _, _, _ => by simp
  | n + 1, k, F, h => by
    rw [Fin.sum_univ_succ]; have := h 0; have := fin_sum_mod2 k (fun i => F i.succ) (fun i => h i.succ)
    have : ((n + 1 : ℕ) : ℤ) * k = k + n * k := by push_cast; ring
    omega

lemma par_elim {a b x y : ℤ} (h : (a * x + b * y) % 2 = (a * b) % 2) (ha : a % 2 = 1) (hy : y % 2 = 0) :
    x % 2 = b % 2 := by rw [Int.add_emod, Int.mul_emod a x, Int.mul_emod b y, Int.mul_emod a b, ha, hy] at h; omega

lemma par_or {a b x y : ℤ} (h : (a * x + b * y) % 2 = (a * b) % 2) (ha : a % 2 = 1) (hb : b % 2 = 1) :
    x % 2 = 0 ∨ y % 2 = 0 := by
  rw [Int.add_emod, Int.mul_emod a x, Int.mul_emod b y, Int.mul_emod a b, ha, hb] at h; omega

lemma odd_cyc (hG : ¬ G.Colorable 2) :
    ∃ (m : ℕ) (_ : NeZero m) (f : Fin m → α), m % 2 = 1 ∧ ∀ i, G.Adj (f i) (f (i + 1)) := by
  have ⟨_, W, hW⟩ : ∃ (u : α) (W : G.Walk u u), W.length % 2 = 1 := by
    by_contra hno; push Not at hno
    let rep (C : G.ConnectedComponent) := Classical.choose (Quot.exists_rep C)
    let w u : G.Walk (rep (G.connectedComponentMk u)) u :=
      Classical.choice (ConnectedComponent.exact (Classical.choose_spec (Quot.exists_rep _)))
    refine hG ⟨.mk (fun u => ⟨(w u).length % 2, Nat.mod_lt _ (by decide)⟩) fun {u v} e h => ?_⟩
    have aux : ∀ {r s} (_ : r = s) (p : G.Walk r u) (q : G.Walk s v), p.length % 2 ≠ q.length % 2 := by
      rintro r _ rfl p q; have := hno r (p.append (.cons e q.reverse)); simp at this; omega
    exact aux (congrArg rep (ConnectedComponent.sound e.reachable)) (w u) (w v) (congrArg Fin.val h)
  have : NeZero W.length := ⟨by omega⟩
  rcases to_cyc W with ⟨f, hf, _⟩; exact ⟨_, inferInstance, f, hW, hf⟩

lemma col2 (hc : (tensorProd G H).Colorable 2) : G.Colorable 2 ∨ H.Colorable 2 := by
  by_contra h; push Not at h; rcases hc with ⟨col⟩
  rcases odd_cyc h.1 with ⟨m, _, f, hm, hf⟩; rcases odd_cyc h.2 with ⟨n, _, g, hn, hg⟩
  let v (i : Fin m) (j : Fin n) := (col (f i, g j)).val
  have h1 i j : v i j + v (i + 1) (j + 1) = 1 :=
    (by decide : ∀ a b : Fin 2, a ≠ b → a.val + b.val = 1) _ _ (col.valid ⟨hf i, hg j⟩)
  have hs : ∑ i, ∑ j, (v i j + v (i + 1) (j + 1)) = m * n := by simp [h1]
  simp_rw [sum_add_distrib, fin_shift (1 : Fin n) (v _), fin_shift (1 : Fin m) (fun i => ∑ j, v i j)] at hs
  have : (m * n) % 2 = 1 := by rw [Nat.mul_mod, hm, hn]
  omega

abbrev comp (G : SimpleGraph α) (C : G.ConnectedComponent) := G.induce {v | G.connectedComponentMk v = C}

lemma bad_comp {n : ℕ} (hG : ¬ G.Colorable n) : ∃ C, (comp G C).Connected ∧ ¬ (comp G C).Colorable n := by
  have hconn C : (comp G C).Connected :=
    { preconnected := fun ⟨u, hu⟩ ⟨v, hv⟩ => by
        rcases ConnectedComponent.exact (hu.trans hv.symm) with ⟨w⟩
        induction w with
        | nil => exact .refl _
        | cons e _ ih =>
          have hm := (ConnectedComponent.sound e.reachable).symm.trans hu
          exact (Adj.reachable (show (comp G C).Adj ⟨_, hu⟩ ⟨_, hm⟩ from e)).trans (ih hm hv)
      nonempty := let ⟨v, hv⟩ := Quot.exists_rep C; ⟨⟨v, hv⟩⟩ }
  by_contra h; push Not at h
  let col C : (comp G C).Coloring (Fin n) := Classical.choice (h C (hconn C))
  refine hG ⟨.mk (fun v => col (G.connectedComponentMk v) ⟨v, rfl⟩) fun {u v} e => ?_⟩
  have aux : ∀ {C D} (_ : C = D) hu hv, col C ⟨u, hu⟩ ≠ col D ⟨v, hv⟩ := by
    rintro C _ rfl hu hv; exact (col C).valid (v := ⟨u, hu⟩) (w := ⟨v, hv⟩) e
  exact aux (ConnectedComponent.sound e.reachable) rfl rfl

variable (c : (tensorProd G H).Coloring (Fin 3))

def st (a b : Fin 3) : ℤ := if b = a + 1 then 1 else if b = a + 2 then -1 else 0

lemma st_symm (a b : Fin 3) : st b a = - st a b := by revert a b; decide
lemma st_mod2 (a b : Fin 3) (h : a ≠ b) : st a b % 2 = 1 := by revert a b h; decide
lemma st_quad (a b d e : Fin 3) (h1 : a ≠ b) (h2 : b ≠ d) (h3 : d ≠ e) (h4 : e ≠ a) :
    st a b + st b d = st a e + st e d := by revert a b d e h1 h2 h3 h4; decide
lemma st_half (a b d e : Fin 3) (h1 : a ≠ b) (h2 : d ≠ e) :
    2 * ((st a b + st d e) / 2) = st a b + st d e ∧
    ((st a b + st d e) / 2) % 2 = if st a b + st d e = 0 then 0 else 1 := by
  revert a b d e h1 h2; decide

def sw : (tensorProd H G).Coloring (Fin 3) := .mk (fun p => c (p.2, p.1)) fun h => c.valid ⟨h.2, h.1⟩
@[simp] lemma sw_app (p : β × α) : sw c p = c (p.2, p.1) := rfl

lemma cne {a b : α} {x y : β} (hg : G.Adj a b) (hh : H.Adj x y) :
    c (a, x) ≠ c (b, y) := c.valid (v := (a, x)) (w := (b, y)) ⟨hg, hh⟩

def wG (x y : β) (a b : α) : ℤ := (st (c (a, x)) (c (b, y)) + st (c (a, y)) (c (b, x))) / 2
def csum {m : ℕ} [NeZero m] (x y : β) (f : Fin m → α) : ℤ := ∑ i, wG c x y (f i) (f (i + 1))

lemma csum_swap {m : ℕ} [NeZero m] (x y : β) (f : Fin m → α) : csum c x y f = csum c y x f :=
  sum_congr rfl fun _ _ => by simp only [wG, add_comm]

lemma two_wG {a b : α} {x y : β} (eG : G.Adj a b) (eH : H.Adj x y) :
    2 * wG c x y a b = st (c (a, x)) (c (b, y)) + st (c (a, y)) (c (b, x)) :=
  (st_half _ _ _ _ (cne c eG eH) (cne c eG eH.symm)).1

lemma wG_symm {x y : β} {a b : α} (eG : G.Adj a b) (eH : H.Adj x y) : wG c x y b a = - wG c x y a b := by
  have := two_wG c eG eH; have := two_wG c eG.symm eH
  have := st_symm (c (a, x)) (c (b, y)); have := st_symm (c (a, y)) (c (b, x)); omega

lemma csum_adj {m : ℕ} [NeZero m] {f : Fin m → α} (hf : ∀ i, G.Adj (f i) (f (i + 1)))
    {x y z : β} (ey : H.Adj x y) (ez : H.Adj x z) : csum c x y f = csum c x z f := by
  let S t (i : Fin m) := st (c (f (i - 1), x)) (c (f i, t)) + st (c (f i, t)) (c (f (i + 1), x))
  have h2 t (et : H.Adj x t) : 2 * csum c x t f = ∑ i, S t i := by
    rw [csum, mul_sum, sum_congr rfl fun i _ => two_wG c (hf i) et, sum_add_distrib,
      ← fin_shift (-1 : Fin m) fun i => st (c (f i, x)) (c (f (i + 1), t)), ← sum_add_distrib]
    simp [S, sub_eq_add_neg]
  have := h2 y ey; have := h2 z ez
  have : ∑ i, S y i = ∑ i, S z i := sum_congr rfl fun i _ => by
    have hi : G.Adj (f (i - 1)) (f i) := by simpa using hf (i - 1)
    exact st_quad _ _ _ _ (cne c hi ey) (cne c (hf i) ey.symm) (cne c (hf i).symm ez) (cne c hi.symm ez.symm)
  omega

lemma csum_conn (hHc : H.Connected) {m : ℕ} [NeZero m] {f : Fin m → α}
    (hf : ∀ i, G.Adj (f i) (f (i + 1))) {a b u v : β} (ex : H.Adj a b) (ey : H.Adj u v) :
    csum c a b f = csum c u v f := by
  rcases hHc a u with ⟨U⟩
  induction U generalizing b with
  | nil => exact csum_adj c hf ex ey
  | cons h _ ih => exact (csum_adj c hf ex h).trans ((csum_swap c _ _ f).trans (ih h.symm ey))

lemma torus_par (hGc : G.Connected) (hHc : H.Connected) {m n : ℕ} [NeZero m] [NeZero n]
    {f : Fin m → α} (hf : ∀ i, G.Adj (f i) (f (i + 1))) {g : Fin n → β} (hg : ∀ j, H.Adj (g j) (g (j + 1))) :
    ((n : ℤ) * csum c (g 0) (g 1) f + (m : ℤ) * csum (sw c) (f 0) (f 1) g) % 2 = ((n : ℤ) * m) % 2 := by
  have hpt i j : wG c (g j) (g (j + 1)) (f i) (f (i + 1)) +
      wG (sw c) (f i) (f (i + 1)) (g j) (g (j + 1)) = st (c (f i, g j)) (c (f (i + 1), g (j + 1))) := by
    have := two_wG c (hf i) (hg j); have := two_wG (sw c) (hg j) (hf i)
    have := st_symm (c (f i, g (j + 1))) (c (f (i + 1), g j)); simp only [sw_app] at *; omega
  have hsum : ∑ i, ∑ j, st (c (f i, g j)) (c (f (i + 1), g (j + 1))) =
      (n : ℤ) * csum c (g 0) (g 1) f + (m : ℤ) * csum (sw c) (f 0) (f 1) g := by
    simp_rw [← hpt, sum_add_distrib]; rw [sum_comm]
    change ∑ j, csum c (g j) (g (j + 1)) f + ∑ i, csum (sw c) (f i) (f (i + 1)) g = _
    simp [fun j => csum_conn c hHc hf (hg j) (by simpa using hg 0),
      fun i => csum_conn (sw c) hGc hg (hf i) (by simpa using hf 0)]
  rw [← hsum, mul_comm]
  exact fin_sum_mod2 (n : ℤ) _ fun i => by simpa using fin_sum_mod2 1 _ fun j => st_mod2 _ _ (cne c (hf i) (hg j))

def ctab (b : Fin 2) (x y : Fin 3) : Fin 3 :=
  if x = y then x else if (if y = x + 1 then (1 : Fin 2) else 0) ≠ b then y else x

lemma ctab_ne (p q : Fin 2) (x y u v : Fin 3) (h1 : x ≠ v) (h2 : y ≠ u)
    (hb : (p.val + q.val) % 2 = if st x v + st y u = 0 then 1 else 0) :
    ctab p x y ≠ ctab q u v := by revert p q x y u v h1 h2 hb; decide

lemma col3_par (hGc : G.Connected) {x y : β} (eH : H.Adj x y)
    (hpar : ∀ (g : α) (W : G.Walk g g), wsum (wG c x y) W % 2 = (W.length : ℤ) % 2) : G.Colorable 3 := by
  obtain ⟨r⟩ := hGc.nonempty
  let w g : G.Walk r g := Classical.choice (hGc r g)
  let φ g : ℤ := (w g).length - wsum (wG c x y) (w g)
  refine ⟨.mk (fun g => ctab ⟨(φ g % 2).toNat, by omega⟩ (c (g, x)) (c (g, y))) fun {u v} e => ?_⟩
  refine ctab_ne _ _ _ _ _ _ (cne c e eH) (cne c e eH.symm) ?_
  have hcl := hpar r ((w u).append (.cons e (w v).reverse))
  rw [wsum_app, wsum, wsum_rev (wG c x y) (fun h => wG_symm c h eH)] at hcl
  simp only [Walk.length_append, Walk.length_cons, Walk.length_reverse] at hcl
  have hω := (st_half _ _ _ _ (cne c e eH) (cne c e eH.symm)).2
  dsimp only [φ, wG] at *; split_ifs at hω ⊢ <;> omega

lemma col3_part (hGc : G.Connected) (hHc : H.Connected) {n : ℕ} [NeZero n] (hn : n % 2 = 1)
    {g : Fin n → β} (hg : ∀ j, H.Adj (g j) (g (j + 1))) {a b : α} (eab : G.Adj a b)
    (heven : csum (sw c) a b g % 2 = 0) : G.Colorable 3 := by
  refine col3_par c hGc (by simpa using hg 0) fun u W => ?_
  rcases Nat.eq_zero_or_pos W.length with hz | hpos
  · cases W with | nil => rfl | cons _ _ => simp at hz
  · have : NeZero W.length := ⟨by omega⟩
    rcases to_cyc W with ⟨f, hf, hSf⟩
    have ht := torus_par c hGc hHc hf hg
    rw [csum_conn (sw c) hGc hg (by simpa using hf 0) eab, csum, hSf] at ht
    exact par_elim ht (by omega) heven

lemma col3 (hc : (tensorProd G H).Colorable 3) : G.Colorable 3 ∨ H.Colorable 3 := by
  by_contra h; push Not at h
  rcases bad_comp h.1 with ⟨CG, hGc, hG3⟩; rcases bad_comp h.2 with ⟨CH, hHc, hH3⟩
  rcases hc with ⟨col⟩
  let c : (tensorProd (comp G CG) (comp H CH)).Coloring (Fin 3) :=
    .mk (fun p => col (p.1.1, p.2.1)) fun e => col.valid e
  rcases odd_cyc (fun h2 => hG3 (h2.mono (by decide))) with ⟨m, _, f, hm, hf⟩
  rcases odd_cyc (fun h2 => hH3 (h2.mono (by decide))) with ⟨n, _, g, hn, hg⟩
  rcases par_or (torus_par c hGc hHc hf hg) (by omega) (by omega) with hG0 | hH0
  · exact hH3 (col3_part (sw c) hHc hGc hm hf (by simpa using hg 0) hG0)
  · exact hG3 (col3_part c hGc hHc hn hg (by simpa using hf 0) hH0)

end EZS

/--
**El-Zahar–Sauer (1985):** Hedetniemi's conjecture holds when
`min G.chromaticNumber H.chromaticNumber ≤ 4`.
-/
theorem el_zahar_sauer_proved
    {α β : Type} [Fintype α] [Fintype β] (G : SimpleGraph α) (H : SimpleGraph β)
    (h : min G.chromaticNumber H.chromaticNumber ≤ 4) :
    (HedetniemiConjecture.tensorProd G H).chromaticNumber =
      min G.chromaticNumber H.chromaticNumber := by
  apply le_antisymm (chromaticNumber_tensorProd_le_min G H)
  by_contra hlt; push Not at hlt
  have h4 := lt_of_lt_of_le hlt h; have hne := ne_top_of_lt h4
  set k := (tensorProd G H).chromaticNumber.toNat
  have hcol : (tensorProd G H).Colorable k := colorable_of_chromaticNumber_ne_top hne
  have hk : (k : ℕ∞) = (tensorProd G H).chromaticNumber := ENat.natCast_toNat hne
  have hk4 : k < 4 := by rw [← hk] at h4; exact_mod_cast h4
  have hor : G.Colorable k ∨ H.Colorable k := by
    match k, hk4, hcol with
    | 0, _, ⟨c⟩ =>
      exact (em (Nonempty α)).elim
        (fun ⟨a⟩ => .inr ⟨.mk (fun b => c (a, b)) fun {b _} _ => (c (a, b)).elim0⟩)
        fun hα => .inl ⟨.mk (fun a => (hα ⟨a⟩).elim) fun {a _} _ => (hα ⟨a⟩).elim⟩
    | 1, _, ⟨c⟩ =>
      exact (em (∃ a b, G.Adj a b)).elim
        (fun ⟨a, b, ha⟩ => .inr ⟨.mk (fun _ => 0) fun hb _ =>
          c.valid (v := (a, _)) (w := (b, _)) ⟨ha, hb⟩ (Subsingleton.elim _ _)⟩)
        fun hG => .inl ⟨.mk (fun _ => 0) fun ha => (hG ⟨_, _, ha⟩).elim⟩
    | 2, _, hc => exact EZS.col2 hc
    | 3, _, hc => exact EZS.col3 hc
    | _ + 4, h4, _ => omega
  exact not_le_of_gt hlt <| hk ▸ hor.elim (fun g => (min_le_left _ _).trans g.chromaticNumber_le)
    fun g => (min_le_right _ _).trans g.chromaticNumber_le

theorem OMA.solution :
    type_of% @HedetniemiConjecture.hedetniemi_conjecture.variants.el_zahar_sauer :=
  el_zahar_sauer_proved
