import OMAReductions.R_Erdos101_erdos_101_R2

/-!
# Strictly x-ordered interior triples and additive logarithmic Menelaus cocycle transfer

Reduces `Erdos101.erdos_101.R2.H1` by selecting strictly x-ordered interior collinear triples
`(x, y, z)` (`x 0 < z 0 < y 0`) on non-vertical four-point lines and transferring the
multiplicative `ℝˣ`-valued triangle-ratio condition to an additive real-valued logarithmic
Menelaus cocycle `Real.log (a x z) + Real.log (d x y) - Real.log (b y z) ∈ L ⊂ ℝ`.

Unconditionally proved below:
1. Automatic linear-family disjointness (`explicitDisjoint_of_ordered_line_inj`):
   any line-injective family `T₀` of collinear triples with `x 0 < z 0 < y 0` automatically
   satisfies `ExplicitDisjoint T₀` (any two coordinates uniquely determine the line and
   therefore the triple).
2. Strict positivity and global construction of convex barycentric weights
   (`exists_positive_barycentric_weights`): from `x 0 < z 0 < y 0`, every triple carries
   strictly positive convex coefficients `a = (y 0 - z 0) / (y 0 - x 0) ∈ (0, 1)`,
   `b = (z 0 - x 0) / (y 0 - x 0) ∈ (0, 1)`, and `d = b / a > 0`, which extend to global
   unit-valued functions `a, b, d : S → S → ℝˣ` with `0 < a, b, d` everywhere.
3. Exact logarithmic-to-multiplicative Menelaus transfer (`exp_log_cocycle_transfer`):
   because `a x z > 0`, `b y z > 0`, `d x y > 0`, any finite set `L : Finset ℝ` (`|L| ≤ k`)
   capturing the additive logarithmic cocycle
   `Real.log (a x z) + Real.log (d x y) - Real.log (b y z)` exponentiates to a finite
   `K : Finset ℝˣ` (`|K| ≤ k`) capturing `a x z * d x y / b y z`.

This splits `OMA.R_Erdos101_erdos_101_R2.H1` into:
- `H1`: non-vertical filtering and strictly x-ordered interior triple selection (`x 0 < z 0 < y 0`)
  yielding `≥ (δ / 2) |S|^2` triples on distinct four-point lines;
- `H2`: additive logarithmic Menelaus cocycle concentration for positive-weight strictly
  x-ordered interior triple systems.
-/

namespace OMA.R_Erdos101_erdos_101_R2_H1_R5

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles
open scoped Classical

/-- Strictly x-ordered interior triple selection on non-vertical four-point lines: for every
sufficiently large five-free set `S` with `≥ δ |S|^2` four-point lines, extract a
line-injective family `T₀ ⊆ S × S × S` of cardinality `≥ (δ / 2) |S|^2` such that every
`(x, y, z) ∈ T₀` lies on `line[ℝ, x, y] ∈ linesWithPointsFor 4 S` with `x 0 < z 0 < y 0`. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ,
    ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
      δ * (S.card : ℝ) ^ 2 ≤ (linesWithPointsFor 4 (S : Set ℝ²)).ncard →
      ∃ T₀ : Finset (S × S × S),
        (δ / 2) * (S.card : ℝ) ^ 2 ≤ T₀.card ∧
        (T₀ : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) ∧
        ∀ e ∈ T₀,
          (e.1 : ℝ²) 0 < (e.2.2 : ℝ²) 0 ∧ (e.2.2 : ℝ²) 0 < (e.2.1 : ℝ²) 0 ∧
          (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∧
          line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²)

/-- Additive logarithmic Menelaus cocycle concentration: every dense line-injective family
`T₀` of strictly x-ordered interior triples (`x 0 < z 0 < y 0`) with strictly positive
convex weights `a, b, d > 0` admits a dense subfamily `T ⊆ T₀` whose additive logarithmic
triangle cocycle `Real.log (a x z) + Real.log (d x y) - Real.log (b y z)` takes at most
`k` real values. -/
def H2 : Prop :=
  ∀ η₀ : ℝ, 0 < η₀ → ∃ k : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
      ∀ T₀ : Finset (S × S × S), ExplicitDisjoint T₀ → η₀ * (S.card : ℝ) ^ 2 ≤ T₀.card →
        (T₀ : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
        (∀ e ∈ T₀, (e.1 : ℝ²) 0 < (e.2.2 : ℝ²) 0 ∧ (e.2.2 : ℝ²) 0 < (e.2.1 : ℝ²) 0 ∧
          line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
        ∀ a b d : S → S → ℝˣ,
          (∀ u v : S, 0 < (a u v : ℝ) ∧ 0 < (b u v : ℝ) ∧ 0 < (d u v : ℝ)) →
          (∀ e ∈ T₀, (a e.1 e.2.2 : ℝ) + (b e.2.1 e.2.2 : ℝ) = 1 ∧
            (a e.1 e.2.2 : ℝ) • (e.1 : ℝ²) + (b e.2.1 e.2.2 : ℝ) • (e.2.1 : ℝ²) = (e.2.2 : ℝ²) ∧
            d e.1 e.2.1 = b e.2.1 e.2.2 / a e.1 e.2.2) →
          ∃ T : Finset (S × S × S), T ⊆ T₀ ∧ η * (S.card : ℝ) ^ 2 ≤ T.card ∧
            ∃ L : Finset ℝ, L.card ≤ k ∧
              ∀ x y z : S, (∃ w, (x, y, w) ∈ T) → (∃ w, (x, w, z) ∈ T) → (∃ w, (w, y, z) ∈ T) →
                Real.log (a x z : ℝ) + Real.log (d x y : ℝ) - Real.log (b y z : ℝ) ∈ L

/-- Any line-injective family of strictly x-ordered interior collinear triples automatically
satisfies `ExplicitDisjoint`. -/
theorem explicitDisjoint_of_ordered_line_inj {S : Finset ℝ²} {T₀ : Finset (S × S × S)}
    (hinj : (T₀ : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]))
    (hord : ∀ e ∈ T₀,
      (e.1 : ℝ²) 0 < (e.2.2 : ℝ²) 0 ∧ (e.2.2 : ℝ²) 0 < (e.2.1 : ℝ²) 0 ∧
      (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) :
    ExplicitDisjoint T₀ := by
  refine ⟨?_, ?_, ?_⟩
  · intro x1 y z x2 h1 h2
    have ho1 := hord (x1, y, z) h1
    have ho2 := hord (x2, y, z) h2
    have hzy : (z : ℝ²) ≠ (y : ℝ²) := fun h => by rw [h] at ho1; linarith
    have e1 : line[ℝ, (z : ℝ²), (y : ℝ²)] = line[ℝ, (x1 : ℝ²), (y : ℝ²)] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne ho1.2.2 (right_mem_affineSpan_pair ℝ _ _) hzy
    have e2 : line[ℝ, (z : ℝ²), (y : ℝ²)] = line[ℝ, (x2 : ℝ²), (y : ℝ²)] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne ho2.2.2 (right_mem_affineSpan_pair ℝ _ _) hzy
    have heq := hinj h1 h2 (e1.symm.trans e2)
    exact congrArg Prod.fst heq
  · intro x y1 z y2 h1 h2
    have ho1 := hord (x, y1, z) h1
    have ho2 := hord (x, y2, z) h2
    have hxz : (x : ℝ²) ≠ (z : ℝ²) := fun h => by rw [h] at ho1; linarith
    have e1 : line[ℝ, (x : ℝ²), (z : ℝ²)] = line[ℝ, (x : ℝ²), (y1 : ℝ²)] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ _ _) ho1.2.2 hxz
    have e2 : line[ℝ, (x : ℝ²), (z : ℝ²)] = line[ℝ, (x : ℝ²), (y2 : ℝ²)] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ _ _) ho2.2.2 hxz
    have heq := hinj h1 h2 (e1.symm.trans e2)
    exact congrArg (fun e : S × S × S => e.2.1) heq
  · intro x y z1 z2 h1 h2
    have heq := hinj h1 h2 rfl
    exact congrArg (fun e : S × S × S => e.2.2) heq

/-- Strictly x-ordered interior collinear triples admit strictly positive convex weights. -/
theorem ordered_triple_pos_weights {x y z : ℝ²}
    (hxz : x 0 < z 0) (hzy : z 0 < y 0) (hzL : z ∈ line[ℝ, x, y]) :
    let a : ℝ := (y 0 - z 0) / (y 0 - x 0)
    let b : ℝ := (z 0 - x 0) / (y 0 - x 0)
    0 < a ∧ 0 < b ∧ a + b = 1 ∧ a • x + b • y = z := by
  intro a b
  have hyx : 0 < y 0 - x 0 := by linarith
  have ha : 0 < a := div_pos (by linarith) hyx
  have hb : 0 < b := div_pos (by linarith) hyx
  have hsum : a + b = 1 := by
    dsimp only [a, b]
    field_simp [ne_of_gt hyx]
    ring
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hzL
  have hx0 : z 0 = t * (y 0 - x 0) + x 0 := by
    have h := congrArg (fun p : ℝ² => p 0) ht.symm
    simpa [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub] using h
  have htb : t = b := by
    dsimp only [b]
    rw [eq_div_iff (ne_of_gt hyx)]
    linarith
  have hcomb : a • x + b • y = z := by
    rw [← ht, htb]
    ext i
    simp only [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
    linear_combination x i * hsum
  exact ⟨ha, hb, hsum, hcomb⟩

/-- Global construction of strictly positive unit-valued barycentric functions `a, b, d`
on any `ExplicitDisjoint` family of strictly x-ordered interior triples. -/
theorem exists_positive_barycentric_weights {S : Finset ℝ²} {T₀ : Finset (S × S × S)}
    (hED : ExplicitDisjoint T₀)
    (hord : ∀ e ∈ T₀,
      (e.1 : ℝ²) 0 < (e.2.2 : ℝ²) 0 ∧ (e.2.2 : ℝ²) 0 < (e.2.1 : ℝ²) 0 ∧
      (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) :
    ∃ a b d : S → S → ℝˣ,
      (∀ u v : S, 0 < (a u v : ℝ) ∧ 0 < (b u v : ℝ) ∧ 0 < (d u v : ℝ)) ∧
      (∀ e ∈ T₀, (a e.1 e.2.2 : ℝ) + (b e.2.1 e.2.2 : ℝ) = 1 ∧
        (a e.1 e.2.2 : ℝ) • (e.1 : ℝ²) + (b e.2.1 e.2.2 : ℝ) • (e.2.1 : ℝ²) = (e.2.2 : ℝ²) ∧
        d e.1 e.2.1 = b e.2.1 e.2.2 / a e.1 e.2.2) := by
  let a : S → S → ℝˣ := fun u w =>
    if h : ∃ y : S, (u, y, w) ∈ T₀ then
      let y := h.choose
      have hy : (u, y, w) ∈ T₀ := h.choose_spec
      have hpos := (ordered_triple_pos_weights (hord _ hy).1 (hord _ hy).2.1 (hord _ hy).2.2).1
      Units.mk0 (((y : ℝ²) 0 - (w : ℝ²) 0) / ((y : ℝ²) 0 - (u : ℝ²) 0)) (ne_of_gt hpos)
    else 1
  let b : S → S → ℝˣ := fun v w =>
    if h : ∃ x : S, (x, v, w) ∈ T₀ then
      let x := h.choose
      have hx : (x, v, w) ∈ T₀ := h.choose_spec
      have hpos := (ordered_triple_pos_weights (hord _ hx).1 (hord _ hx).2.1 (hord _ hx).2.2).2.1
      Units.mk0 (((w : ℝ²) 0 - (x : ℝ²) 0) / ((v : ℝ²) 0 - (x : ℝ²) 0)) (ne_of_gt hpos)
    else 1
  let d : S → S → ℝˣ := fun u v =>
    if h : ∃ z : S, (u, v, z) ∈ T₀ then
      b v h.choose / a u h.choose
    else 1
  have ha_pos : ∀ u w : S, 0 < (a u w : ℝ) := by
    intro u w
    dsimp only [a]
    split_ifs with h
    · exact (ordered_triple_pos_weights (hord _ h.choose_spec).1
        (hord _ h.choose_spec).2.1 (hord _ h.choose_spec).2.2).1
    · norm_num
  have hb_pos : ∀ v w : S, 0 < (b v w : ℝ) := by
    intro v w
    dsimp only [b]
    split_ifs with h
    · exact (ordered_triple_pos_weights (hord _ h.choose_spec).1
        (hord _ h.choose_spec).2.1 (hord _ h.choose_spec).2.2).2.1
    · norm_num
  have hd_pos : ∀ u v : S, 0 < (d u v : ℝ) := by
    intro u v
    dsimp only [d]
    split_ifs with h
    · rw [Units.val_div_eq_div_val]
      exact div_pos (hb_pos v h.choose) (ha_pos u h.choose)
    · norm_num
  refine ⟨a, b, d, fun u v => ⟨ha_pos u v, hb_pos u v, hd_pos u v⟩, ?_⟩
  rintro ⟨x, y, z⟩ he
  have hax : (a x z : ℝ) = ((y : ℝ²) 0 - (z : ℝ²) 0) / ((y : ℝ²) 0 - (x : ℝ²) 0) := by
    have hex : ∃ y' : S, (x, y', z) ∈ T₀ := ⟨y, he⟩
    dsimp only [a]
    rw [dif_pos hex]
    have hy_eq : hex.choose = y := hED.inj₁ hex.choose_spec he
    simp [hy_eq]
  have hby : (b y z : ℝ) = ((z : ℝ²) 0 - (x : ℝ²) 0) / ((y : ℝ²) 0 - (x : ℝ²) 0) := by
    have hex : ∃ x' : S, (x', y, z) ∈ T₀ := ⟨x, he⟩
    dsimp only [b]
    rw [dif_pos hex]
    have hx_eq : hex.choose = x := hED.inj₀ hex.choose_spec he
    simp [hx_eq]
  have hdxy : d x y = b y z / a x z := by
    have hex : ∃ z' : S, (x, y, z') ∈ T₀ := ⟨z, he⟩
    dsimp only [d]
    rw [dif_pos hex]
    have hz_eq : hex.choose = z := hED.inj₂ hex.choose_spec he
    rw [hz_eq]
  have hw := ordered_triple_pos_weights (hord _ he).1 (hord _ he).2.1 (hord _ he).2.2
  exact ⟨by rw [hax, hby]; exact hw.2.2.1, by rw [hax, hby]; exact hw.2.2.2, hdxy⟩

/-- Exact exponential transfer from an additive logarithmic cocycle in `ℝ` to the
multiplicative triangle ratio in `ℝˣ`. -/
theorem exp_log_cocycle_transfer {u v w : ℝˣ} (hu : 0 < (u : ℝ)) (hv : 0 < (v : ℝ))
    (hw : 0 < (w : ℝ)) :
    Units.mk0 (Real.exp (Real.log (u : ℝ) + Real.log (v : ℝ) - Real.log (w : ℝ)))
      (Real.exp_ne_zero _) = u * v / w := by
  ext
  simp only [Units.val_mk0, Units.val_div_eq_div_val, Units.val_mul]
  rw [Real.exp_sub, Real.exp_add, Real.exp_log hu, Real.exp_log hv, Real.exp_log hw]

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2.H1 := by
  intro h1 h2 δ hδ
  obtain ⟨N1, hex⟩ := h1 δ hδ
  obtain ⟨k, η, hη, N2, hconc⟩ := h2 (δ / 2) (by positivity)
  refine ⟨k, η, hη, max N1 N2, ?_⟩
  intro S hSN hSnc hLge
  obtain ⟨T₀, hT0card, hT0inj, hT0prop⟩ := hex S ((le_max_left N1 N2).trans hSN) hSnc hLge
  have hED0 : ExplicitDisjoint T₀ :=
    explicitDisjoint_of_ordered_line_inj hT0inj (fun e he => ⟨(hT0prop e he).1, (hT0prop e he).2.1, (hT0prop e he).2.2.1⟩)
  obtain ⟨a, b, d, hpos, habd⟩ :=
    exists_positive_barycentric_weights hED0
      (fun e he => ⟨(hT0prop e he).1, (hT0prop e he).2.1, (hT0prop e he).2.2.1⟩)
  obtain ⟨T, hTT0, hTcard, L, hLcard, hLmem⟩ :=
    hconc S ((le_max_right N1 N2).trans hSN) hSnc T₀ hED0 hT0card hT0inj
      (fun e he => ⟨(hT0prop e he).1, (hT0prop e he).2.1, (hT0prop e he).2.2.2⟩)
      a b d hpos habd
  have hED : ExplicitDisjoint T :=
    ⟨fun _ _ _ _ h h' => hED0.inj₀ (hTT0 h) (hTT0 h'),
     fun _ _ _ _ h h' => hED0.inj₁ (hTT0 h) (hTT0 h'),
     fun _ _ _ _ h h' => hED0.inj₂ (hTT0 h) (hTT0 h')⟩
  have hTne : ∀ e ∈ T, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
      line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²) := by
    intro e he
    have hp := hT0prop e (hTT0 he)
    refine ⟨?_, ?_, ?_, hp.2.2.2⟩
    · intro h; have h0 := congrArg (fun s : S => (s : ℝ²) 0) h; linarith [hp.1, hp.2.1]
    · intro h; have h0 := congrArg (fun s : S => (s : ℝ²) 0) h; linarith [hp.1]
    · intro h; have h0 := congrArg (fun s : S => (s : ℝ²) 0) h; linarith [hp.2.1]
  let K : Finset ℝˣ := L.image (fun r => Units.mk0 (Real.exp r) (Real.exp_ne_zero r))
  refine ⟨T, hED, hTcard, hT0inj.mono (fun e he => hTT0 he), hTne,
    a, b, d, fun e he => habd e (hTT0 he), K, Finset.card_image_le.trans hLcard, ?_⟩
  intro x y z hxy hxz hyz
  have hrL := hLmem x y z hxy hxz hyz
  refine Finset.mem_image.mpr ⟨Real.log (a x z : ℝ) + Real.log (d x y : ℝ) - Real.log (b y z : ℝ), hrL, ?_⟩
  exact exp_log_cocycle_transfer (hpos x z).1 (hpos x y).2.2 (hpos y z).2.1

end OMA.R_Erdos101_erdos_101_R2_H1_R5
