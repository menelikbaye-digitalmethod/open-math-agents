import OMAStatements.S_erdos_956

/-!
For a positive integer k, two lattices of translates have at least k^4
unordered pairs at distance one. The convex set is the hull of finitely many
signed parabola offsets, so each designated displacement has an exact supporting
normal. Add separated translates to reach n points, and choose k on the scale
of the cube root of n.

The construction follows Przemysław Chojecki, Erdős Problem #956,
https://www.ulam.ai/research/erdos956.pdf.
-/

section
namespace OMA.Erdos956Cap

abbrev E := EuclideanSpace ℝ (Fin 2)

def point (x y : ℝ) : E := WithLp.toLp 2 ![x, y]

@[simp] theorem point_zero (x y : ℝ) : point x y 0 = x := rfl
@[simp] theorem point_one (x y : ℝ) : point x y 1 = y := rfl

theorem point_ext {x y : E} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

theorem point_add (a b c d : ℝ) : point a b + point c d = point (a+c) (b+d) := by
  apply point_ext <;> simp [PiLp.add_apply]

theorem point_sub (a b c d : ℝ) : point a b - point c d = point (a-c) (b-d) := by
  apply point_ext <;> simp [PiLp.sub_apply]

noncomputable def parabola (W t : ℝ) : E := point t (1 + W^4 - t^2/2)

@[simp] theorem parabola_zero (W t : ℝ) : parabola W t 0 = t := rfl
@[simp] theorem parabola_one (W t : ℝ) :
    parabola W t 1 = 1 + W^4 - t^2/2 := rfl

end OMA.Erdos956Cap
end

section
namespace OMA.Erdos956Cap

private noncomputable def rad (t : ℝ) : ℝ := Real.sqrt (1 + t^2)

private theorem rad_sq (t : ℝ) : rad t ^ 2 = 1 + t^2 :=
  Real.sq_sqrt (by positivity)

private theorem rad_ge_one (t : ℝ) : 1 ≤ rad t := by
  simpa [rad] using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 + t^2 by nlinarith [sq_nonneg t])

private theorem rad_pos (t : ℝ) : 0 < rad t := zero_lt_one.trans_le (rad_ge_one t)

private theorem inv_rad_bounds (t : ℝ) :
    0 ≤ 1 - (rad t)⁻¹ ∧
      1 - (rad t)⁻¹ ≤ t^2/2 ∧ t^2/2 - t^4/2 ≤ 1 - (rad t)⁻¹ := by
  have hr := rad_ge_one t
  have hr0 := rad_pos t
  have hts : t^2 = rad t^2 - 1 := by linarith [rad_sq t]
  have h2 : 0 ≤ rad t * (rad t + 1) - 2 := by
    have hh := mul_le_mul hr (show (2 : ℝ) ≤ rad t + 1 by linarith) (by norm_num)
      (le_of_lt hr0)
    linarith
  have h3 : 0 ≤ rad t ^ 3 + 2 * rad t ^ 2 - 2 := by
    have hsq : (1 : ℝ) ≤ rad t ^ 2 := by nlinarith [sq_nonneg (rad t - 1)]
    have hc : 0 ≤ rad t ^ 3 := pow_nonneg hr0.le _
    linarith
  refine ⟨sub_nonneg.mpr (inv_le_one_of_one_le₀ hr), ?_, ?_⟩
  · have h : 1 - t^2/2 ≤ (rad t)⁻¹ := by
      rw [← one_div, le_div_iff₀ hr0, hts]
      have hid : (1 - (rad t^2 - 1)/2) * rad t =
          1 - (rad t - 1) * (rad t * (rad t + 1) - 2)/2 := by ring
      rw [hid]
      linarith [mul_nonneg (sub_nonneg.mpr hr) h2]
    linarith
  · have h : (rad t)⁻¹ ≤ 1 - t^2/2 + t^4/2 := by
      rw [← one_div, div_le_iff₀ hr0, show t^4 = (t^2)^2 by ring, hts]
      have hid : (1 - (rad t^2 - 1)/2 + (rad t^2 - 1)^2/2) * rad t =
          1 + (rad t - 1)^2 * (rad t^3 + 2 * rad t^2 - 2)/2 := by ring
      rw [hid]
      linarith [mul_nonneg (sq_nonneg (rad t - 1)) h3]
    linarith

private noncomputable def normalVector (t : ℝ) : E :=
  point (t / rad t) (1 / rad t)

private noncomputable def inset (W t : ℝ) : E := parabola W t - normalVector t

private theorem inset_box (W t : ℝ) (ht : 0 ≤ t) (htW : t ≤ W) :
    (0 ≤ inset W t 0 ∧ inset W t 0 ≤ W^3/2) ∧
      (0 ≤ inset W t 1 ∧ inset W t 1 ≤ W^4) := by
  obtain ⟨ha, hb, hc⟩ := inv_rad_bounds t
  have h3 : t^3 ≤ W^3 := by gcongr
  have h4 : t^4 ≤ W^4 := by gcongr
  have hx : inset W t 0 = t * (1 - (rad t)⁻¹) := by
    simp [inset, normalVector, PiLp.sub_apply, div_eq_mul_inv, mul_sub]
  have hy : inset W t 1 = W^4 + (1 - (rad t)⁻¹) - t^2/2 := by
    simp only [inset, normalVector, PiLp.sub_apply, parabola_one, point_one, one_div]
    ring
  rw [hx, hy]
  have hm := mul_le_mul_of_nonneg_left hb ht
  exact ⟨⟨mul_nonneg ht ha, by nlinarith⟩, ⟨by linarith, by linarith⟩⟩

private noncomputable def support (t : ℝ) : E →ₗ[ℝ] ℝ :=
  t • EuclideanSpace.projₗ 0 + EuclideanSpace.projₗ 1

private theorem support_apply (t : ℝ) (z : E) :
    support t z = t * z 0 + z 1 := rfl

private theorem support_normal (t : ℝ) :
    support t (normalVector t) = rad t := by
  rw [support_apply]
  simp only [normalVector, point_zero, point_one]
  field_simp [(rad_pos t).ne']
  nlinarith [rad_sq t]

private theorem support_inset (W t s : ℝ) :
    support t (inset W s) =
      t*s + (1 + W^4 - s^2/2) - (1 + t*s) / rad s := by
  simp only [support_apply, inset, normalVector, PiLp.sub_apply, parabola_zero,
    parabola_one, point_zero, point_one]
  field_simp
  ring

private theorem support_inset_le (W t s : ℝ) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    support t (inset W s) ≤ support t (inset W t) := by
  have hrt := rad_pos t
  have hrs := rad_pos s
  have hrt1 := rad_ge_one t
  have hrs1 := rad_ge_one s
  have hprod : 1 ≤ rad s * rad t :=
    one_mul (1 : ℝ) ▸ mul_le_mul hrs1 hrt1 zero_le_one hrs.le
  have hst : 0 ≤ t*s := mul_nonneg ht hs
  have hd : 2 ≤ rad s * (rad s * rad t + 1 + t*s) := by
    have hh := mul_le_mul hrs1 (show (2 : ℝ) ≤ rad s * rad t + 1 + t*s by linarith)
      (by norm_num) hrs.le
    linarith
  have hfrac : rad t - (1 + t*s) / rad s =
      (s-t)^2 / (rad s * (rad s * rad t + 1 + t*s)) := by
    apply (eq_div_iff (show rad s * (rad s * rad t + 1 + t*s) ≠ 0 by positivity)).2
    calc
      _ = (rad s * rad t - (1 + t*s)) * (rad s * rad t + 1 + t*s) := by
        field_simp [hrs.ne']
      _ = rad s ^ 2 * rad t ^ 2 - (1+t*s)^2 := by ring
      _ = _ := by rw [rad_sq, rad_sq]; ring
  have hle : rad t - (1+t*s)/rad s ≤ (s-t)^2/2 := by
    rw [hfrac]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) hd
  have hsame : (1 + t*t)/rad t = rad t := by
    apply (div_eq_iff hrt.ne').2
    nlinarith [rad_sq t]
  rw [support_inset, support_inset, hsame]
  nlinarith

private theorem norm_sq (z : E) : ‖z‖^2 = z 0 ^ 2 + z 1 ^ 2 := by
  simpa only [Fin.sum_univ_two] using EuclideanSpace.real_norm_sq_eq z

private theorem norm_normal (t : ℝ) : ‖normalVector t‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [norm_sq]
  simp only [normalVector, point_zero, point_one]
  field_simp [(rad_pos t).ne']
  nlinarith [rad_sq t]

private theorem support_le_norm (t : ℝ) (z : E) :
    support t z ≤ rad t * ‖z‖ := by
  have hp : 0 ≤ rad t * ‖z‖ := mul_nonneg (rad_pos t).le (norm_nonneg z)
  have hsq : (rad t * ‖z‖)^2 - (support t z)^2 = (z 0 - t*z 1)^2 := by
    rw [mul_pow, rad_sq, norm_sq, support_apply]
    ring
  by_contra! hgt
  have hlt := (sq_lt_sq₀ hp (hp.trans hgt.le)).mpr hgt
  linarith [sq_nonneg (z 0 - t*z 1)]

private noncomputable def halfPoint (W t : ℝ) : E := (1/2 : ℝ) • inset W t

private noncomputable def generators (W : ℝ) (T : Finset ℝ) : Set E :=
  halfPoint W '' (T : Set ℝ) ∪ (fun t => -halfPoint W t) '' (T : Set ℝ)

noncomputable def cap (W : ℝ) (T : Finset ℝ) : Set E :=
  convexHull ℝ (generators W T)

private theorem halfPoint_mem {W : ℝ} {T : Finset ℝ} {t : ℝ} (ht : t ∈ T) :
    halfPoint W t ∈ cap W T :=
  subset_convexHull ℝ _ (Or.inl ⟨t, ht, rfl⟩)

private theorem neg_halfPoint_mem {W : ℝ} {T : Finset ℝ} {t : ℝ} (ht : t ∈ T) :
    -halfPoint W t ∈ cap W T :=
  subset_convexHull ℝ _ (Or.inr ⟨t, ht, rfl⟩)

theorem cap_nonempty {W : ℝ} {T : Finset ℝ} (hT : T.Nonempty) : (cap W T).Nonempty := by
  obtain ⟨t, ht⟩ := hT
  exact ⟨halfPoint W t, halfPoint_mem ht⟩

theorem cap_compact (W : ℝ) (T : Finset ℝ) : IsCompact (cap W T) :=
  ((T.finite_toSet.image _).union (T.finite_toSet.image _)).isCompact_convexHull ℝ

theorem cap_convex (W : ℝ) (T : Finset ℝ) : Convex ℝ (cap W T) :=
  convex_convexHull ℝ _

private theorem abs_on_cap_of {W : ℝ} {T : Finset ℝ} (L : E →ₗ[ℝ] ℝ) {M : ℝ}
    (h : ∀ t ∈ T, |L (halfPoint W t)| ≤ M) {c : E} (hc : c ∈ cap W T) :
    |L c| ≤ M := by
  have hconv : Convex ℝ (L ⁻¹' Set.Icc (-M) M) := (convex_Icc (-M) M).linear_preimage L
  have hsub : generators W T ⊆ L ⁻¹' Set.Icc (-M) M := by
    rintro _ (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · exact abs_le.mp (h t ht)
    · have h' : |L (-halfPoint W t)| ≤ M := by simpa using h t ht
      exact abs_le.mp h'
  exact abs_le.mpr (convexHull_min hsub hconv hc)

private theorem halfPoint_apply (W t : ℝ) (i : Fin 2) :
    halfPoint W t i = inset W t i / 2 := by
  rw [halfPoint, PiLp.smul_apply, smul_eq_mul]
  ring

theorem cap_box {W : ℝ} {T : Finset ℝ} (hT : ∀ t ∈ T, 0 ≤ t ∧ t ≤ W)
    {c : E} (hc : c ∈ cap W T) :
    |c 0| ≤ W^3/4 ∧ |c 1| ≤ W^4/2 := by
  have hx : ∀ t ∈ T, |EuclideanSpace.projₗ 0 (halfPoint W t)| ≤ W^3/4 := by
    intro t ht
    have hb := (inset_box W t (hT t ht).1 (hT t ht).2).1
    change |halfPoint W t 0| ≤ _
    rw [halfPoint_apply, abs_of_nonneg (div_nonneg hb.1 (by norm_num))]
    linarith [hb.2]
  have hy : ∀ t ∈ T, |EuclideanSpace.projₗ 1 (halfPoint W t)| ≤ W^4/2 := by
    intro t ht
    have hb := (inset_box W t (hT t ht).1 (hT t ht).2).2
    change |halfPoint W t 1| ≤ _
    rw [halfPoint_apply, abs_of_nonneg (div_nonneg hb.1 (by norm_num))]
    linarith [hb.2]
  exact ⟨abs_on_cap_of (EuclideanSpace.projₗ 0) hx hc,
    abs_on_cap_of (EuclideanSpace.projₗ 1) hy hc⟩

theorem disjoint_of_separation {W : ℝ} {T : Finset ℝ}
    (hT : ∀ t ∈ T, 0 ≤ t ∧ t ≤ W) {x y : E}
    (hsep : W^3/2 < |(y-x) 0| ∨ W^4 < |(y-x) 1|) :
    Disjoint ((fun c : E => c+x) '' cap W T) ((fun c : E => c+y) '' cap W T) := by
  rw [Set.disjoint_left]
  rintro z ⟨c, hc, hcz⟩ ⟨d, hd, hdz⟩
  have hcd : c+x = d+y := hcz.trans hdz.symm
  have heq : y-x = c-d := calc
    _ = (d+y)-(d+x) := by abel
    _ = (c+x)-(d+x) := by rw [hcd]
    _ = _ := by abel
  have hcb := cap_box hT hc
  have hdb := cap_box hT hd
  have hb (i : Fin 2) : |(y-x) i| ≤ |c i| + |d i| := by
    rw [heq, PiLp.sub_apply]
    simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le (c i) 0 (d i)
  rcases hsep with hx | hy
  · linarith [hb 0, hcb.1, hdb.1]
  · linarith [hb 1, hcb.2, hdb.2]

private theorem abs_support_on_cap {W : ℝ} {T : Finset ℝ}
    (hT : ∀ s ∈ T, 0 ≤ s ∧ s ≤ W) {t : ℝ} (ht : t ∈ T)
    {c : E} (hc : c ∈ cap W T) :
    |support t c| ≤ support t (inset W t) / 2 := by
  apply abs_on_cap_of (support t) _ hc
  intro s hs
  have hs0 := (hT s hs).1
  have ht0 := (hT t ht).1
  have hb := inset_box W s hs0 (hT s hs).2
  have hn : 0 ≤ support t (inset W s) := by
    rw [support_apply]
    exact add_nonneg (mul_nonneg ht0 hb.1.1) hb.2.1
  rw [halfPoint, map_smul, smul_eq_mul, abs_of_nonneg (mul_nonneg (by norm_num) hn)]
  linarith [support_inset_le W t s ht0 hs0]

private theorem support_parabola (W t : ℝ) :
    support t (parabola W t) = support t (inset W t) + rad t := by
  rw [inset, map_sub, support_normal]
  ring

theorem translated_norm_of_parabola {W : ℝ} {T : Finset ℝ}
    (hT : ∀ s ∈ T, 0 ≤ s ∧ s ≤ W) {t : ℝ} (ht : t ∈ T)
    {x y : E} (hxy : y-x = parabola W t) :
    (∀ c ∈ cap W T, ∀ d ∈ cap W T, 1 ≤ ‖(c+x)-(d+y)‖) ∧
      (∃ c ∈ cap W T, ∃ d ∈ cap W T, ‖(c+x)-(d+y)‖ = 1) := by
  constructor
  · intro c hc d hd
    have hcS := (abs_le.mp (abs_support_on_cap hT ht hc)).2
    have hdS := (abs_le.mp (abs_support_on_cap hT ht hd)).1
    have heq : (d+y)-(c+x) = (y-x)-(c-d) := by abel
    have hlower : rad t ≤ support t ((d+y)-(c+x)) := by
      rw [heq, hxy, map_sub, map_sub, support_parabola]
      linarith
    have hmul := hlower.trans (support_le_norm t ((d+y)-(c+x)))
    have hnorm : 1 ≤ ‖(d+y)-(c+x)‖ :=
      le_of_mul_le_mul_left (by simpa only [mul_one] using hmul) (rad_pos t)
    simpa only [norm_sub_rev] using hnorm
  · refine ⟨halfPoint W t, halfPoint_mem ht, -halfPoint W t, neg_halfPoint_mem ht, ?_⟩
    have hhalf : halfPoint W t - -halfPoint W t = inset W t := by
      rw [sub_neg_eq_add, halfPoint, ← add_smul]
      norm_num
    have heq : (-halfPoint W t + y) - (halfPoint W t + x) = normalVector t := calc
      _ = (y-x)-(halfPoint W t - -halfPoint W t) := by abel
      _ = _ := by rw [hxy, hhalf, inset, sub_sub_cancel]
    rw [norm_sub_rev, heq, norm_normal]

theorem delta_eq_one {W : ℝ} {T : Finset ℝ} (hT : ∀ s ∈ T, 0 ≤ s ∧ s ≤ W)
    {t : ℝ} (ht : t ∈ T) {x y : E} (hxy : y-x = parabola W t) :
    sInf {r : ℝ | ∃ c ∈ (fun z : E => z+x) '' cap W T,
      ∃ d ∈ (fun z : E => z+y) '' cap W T, r = ‖c-d‖} = 1 := by
  obtain ⟨hl, ⟨c, hc, d, hd, heq⟩⟩ := translated_norm_of_parabola hT ht hxy
  let distances := {r : ℝ | ∃ c ∈ (fun z : E => z+x) '' cap W T,
    ∃ d ∈ (fun z : E => z+y) '' cap W T, r = ‖c-d‖}
  have hone : (1 : ℝ) ∈ distances :=
    ⟨c+x, ⟨c, hc, rfl⟩, d+y, ⟨d, hd, rfl⟩, heq.symm⟩
  have hlower : ∀ r ∈ distances, 1 ≤ r := by
    rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    exact hl a ha b hb
  exact le_antisymm (csInf_le ⟨1, hlower⟩ hone) (le_csInf ⟨1, hone⟩ hlower)


end OMA.Erdos956Cap
end

section
namespace OMA.Erdos956Grid

abbrev GridIdx (k : ℕ) := Fin (2*k) × Fin (2*k^2)
abbrev PairIdx (k : ℕ) := Fin k × Fin k × Fin (k^2)

def lowerIdx {k : ℕ} (p : PairIdx k) : GridIdx k :=
  (⟨p.2.1.val,by have := p.2.1.isLt; omega⟩,
    ⟨p.2.2.val+k^2,by have := p.2.2.isLt; omega⟩)

def upperIdx {k : ℕ} (p : PairIdx k) : GridIdx k :=
  (⟨p.2.1.val+p.1.val+1,by have := p.2.1.isLt; have := p.1.isLt; omega⟩,
    ⟨p.2.2.val+k^2-(p.1.val+1)^2,by have := p.2.2.isLt; omega⟩)

theorem pair_indices_injective (k : ℕ) :
    Function.Injective (fun p : PairIdx k => (lowerIdx p,upperIdx p)) := by
  intro p q h
  have hr := congrArg (fun p => p.1.1.val) h
  have hs := congrArg (fun p => p.1.2.val) h
  have hi := congrArg (fun p => p.2.1.val) h
  rcases p with ⟨i,r,s⟩
  rcases q with ⟨i',r',s'⟩
  dsimp [lowerIdx,upperIdx] at hr hs hi
  have hir : r=r' := Fin.ext hr
  have his : s=s' := Fin.ext (by omega)
  have hii : i=i' := Fin.ext (by omega)
  subst i'; subst r'; subst s'; rfl

theorem card_gridIdx (k : ℕ) : Fintype.card (GridIdx k) = 4*k^3 := by
  simp only [GridIdx,Fintype.card_prod,Fintype.card_fin]
  ring

theorem card_pairIdx (k : ℕ) : Fintype.card (PairIdx k) = k^4 := by
  simp only [PairIdx,Fintype.card_prod,Fintype.card_fin]
  ring

end OMA.Erdos956Grid
end

section
namespace OMA.Erdos956Grid
open OMA.Erdos956Cap Finset
noncomputable section

def a (k : ℕ) : ℝ := (1/10)/(k:ℝ)^2
def b (k : ℕ) : ℝ := (a k)^2/2
def W (k : ℕ) : ℝ := (k:ℝ)*a k

theorem a_pos {k : ℕ} (hk : 1≤k) : 0<a k := by
  have hkr : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  exact div_pos (by norm_num) (pow_pos hkr _)

theorem b_pos {k : ℕ} (hk : 1≤k) : 0<b k := by
  exact div_pos (pow_pos (a_pos hk) _) (by norm_num)

theorem W_pos {k : ℕ} (hk : 1≤k) : 0<W k := by
  exact mul_pos (by exact_mod_cast (show 0<k by omega)) (a_pos hk)

theorem W_formula {k : ℕ} (hk : 1≤k) : W k=(1/10)/(k:ℝ) := by
  have hn : (k:ℝ)≠0 := by exact_mod_cast (show k≠0 by omega)
  dsimp [W,a]
  field_simp

theorem W_le {k : ℕ} (hk : 1≤k) : W k≤1/10 := by
  rw [W_formula hk]
  have hkr : (1:ℝ)≤k := by exact_mod_cast hk
  apply (div_le_iff₀ (by linarith : (0:ℝ)<k)).mpr
  nlinarith

theorem a_W {k : ℕ} (hk : 1≤k) : a k=10*(W k)^2 := by
  rw [W_formula hk]
  dsimp [a]
  field_simp

theorem b_W {k : ℕ} (hk : 1≤k) : b k=50*(W k)^4 := by
  rw [b,a_W hk]
  ring

theorem a_separation {k : ℕ} (hk : 1≤k) : (W k)^3/2<a k := by
  have hp := pow_pos (W_pos hk) 2
  calc
    (W k)^3/2 = (W k)^2*(W k/2) := by ring
    _ < (W k)^2*10 := mul_lt_mul_of_pos_left (by have := W_le hk; linarith) hp
    _ = a k := by rw [a_W hk]; ring

theorem b_separation {k : ℕ} (hk : 1≤k) : (W k)^4<b k := by
  rw [b_W hk]
  have := pow_pos (W_pos hk) 4
  nlinarith

theorem total_height (k : ℕ) : (2*(k:ℝ)^2)*b k=(W k)^2 := by
  dsimp [b,W]
  ring

theorem a_le {k : ℕ} (hk : 1≤k) : a k≤1/10 := by
  have hkr : (1:ℝ)≤k := by exact_mod_cast hk
  have hsq : (0:ℝ)<(k:ℝ)^2 := pow_pos (by linarith) _
  change (1/10)/(k:ℝ)^2≤1/10
  apply (div_le_iff₀ hsq).mpr
  nlinarith

theorem horiz_small {k : ℕ} (hk : 1≤k) : (W k)^3/2<1 := by
  have := a_separation hk
  have := a_le hk
  linarith


def sidePoint (k : ℕ) (side : Bool) (idx : GridIdx k) : E :=
  point ((idx.1.val:ℝ)*a k)
    ((if side then 1+(W k)^4 else 0)+(idx.2.val:ℝ)*b k)

def base (k : ℕ) : Finset E :=
  univ.image (fun p : Bool × GridIdx k => sidePoint k p.1 p.2)

theorem idx_height {k : ℕ} (hk : 1≤k) (idx : GridIdx k) :
    0≤(idx.2.val:ℝ)*b k ∧ (idx.2.val:ℝ)*b k<1 := by
  have hs : (idx.2.val:ℝ)<2*(k:ℝ)^2 := by exact_mod_cast idx.2.isLt
  have hl := mul_lt_mul_of_pos_right hs (b_pos hk)
  rw [total_height] at hl
  have hW := W_le hk
  have hp := W_pos hk
  constructor
  · exact mul_nonneg (Nat.cast_nonneg _) (le_of_lt (b_pos hk))
  · nlinarith

theorem sidePoint_injective {k : ℕ} (hk : 1≤k) :
    Function.Injective (fun p : Bool × GridIdx k => sidePoint k p.1 p.2) := by
  rintro ⟨side,idx⟩ ⟨side',idx'⟩ he
  have h0 := congrArg (fun p : E => p 0) he
  have h1 := congrArg (fun p : E => p 1) he
  simp only [sidePoint,point_zero,point_one] at h0 h1
  have hr : idx.1=idx'.1 := by
    apply Fin.ext
    exact_mod_cast (mul_right_cancel₀ (ne_of_gt (a_pos hk)) h0)
  have hi := idx_height hk idx
  have hi' := idx_height hk idx'
  have hside : side=side' := by
    cases side <;> cases side' <;> simp_all <;> nlinarith [pow_nonneg (le_of_lt (W_pos hk)) 4]
  subst side'
  have hs : idx.2=idx'.2 := by
    apply Fin.ext
    have hh : (idx.2.val:ℝ)*b k=(idx'.2.val:ℝ)*b k := by linarith
    exact_mod_cast (mul_right_cancel₀ (ne_of_gt (b_pos hk)) hh)
  have heidx : idx=idx' := Prod.ext hr hs
  subst idx'
  rfl

theorem base_card {k : ℕ} (hk : 1≤k) : (base k).card=8*k^3 := by
  rw [base,Finset.card_image_of_injective _ (sidePoint_injective hk)]
  simp only [Finset.card_univ,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
  ring

def t {k : ℕ} (i : Fin k) : ℝ := (i.val+1:ℝ)*a k
def T (k : ℕ) : Finset ℝ := univ.image (fun i : Fin k => t i)

theorem T_nonempty {k : ℕ} (hk : 1≤k) : (T k).Nonempty := by
  exact ⟨t ⟨0,by omega⟩,Finset.mem_image.mpr ⟨⟨0,by omega⟩,Finset.mem_univ _,rfl⟩⟩

theorem T_bounds {k : ℕ} (hk : 1≤k) (z : ℝ) (hz : z∈T k) :
    0≤z ∧ z≤W k := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
  have hi : (i.val+1:ℝ)≤k := by exact_mod_cast (show i.val+1≤k by omega)
  constructor
  · dsimp [t]; exact mul_nonneg (by positivity) (le_of_lt (a_pos hk))
  · exact mul_le_mul_of_nonneg_right hi (le_of_lt (a_pos hk))

def pair {k : ℕ} (p : PairIdx k) : E × E :=
  (sidePoint k false (lowerIdx p),sidePoint k true (upperIdx p))

theorem pair_injective {k : ℕ} (hk : 1≤k) : Function.Injective (@pair k) := by
  intro p q he
  have hl : lowerIdx p=lowerIdx q :=
    congrArg Prod.snd (@sidePoint_injective k hk (false,lowerIdx p) (false,lowerIdx q) (congrArg Prod.fst he))
  have hu : upperIdx p=upperIdx q :=
    congrArg Prod.snd (@sidePoint_injective k hk (true,upperIdx p) (true,upperIdx q) (congrArg Prod.snd he))
  exact @pair_indices_injective k p q (Prod.ext hl hu)

theorem pair_mem {k : ℕ} (p : PairIdx k) :
    (pair p).1∈base k ∧ (pair p).2∈base k := by
  constructor
  · exact mem_image.mpr ⟨(false,lowerIdx p),mem_univ _,rfl⟩
  · exact mem_image.mpr ⟨(true,upperIdx p),mem_univ _,rfl⟩

theorem pair_ne {k : ℕ} (hk : 1≤k) (p : PairIdx k) : (pair p).1≠(pair p).2 := by
  intro he
  have hh := @sidePoint_injective k hk (false,lowerIdx p) (true,upperIdx p) he
  have hf := congrArg Prod.fst hh
  contradiction

theorem pair_difference {k : ℕ} (_hk : 1≤k) (p : PairIdx k) :
    (pair p).2-(pair p).1=parabola (W k) (t p.1) := by
  have hi : (p.1.val+1)^2≤k^2 :=
    Nat.pow_le_pow_left (by have := p.1.isLt; omega) 2
  have hsub : (p.1.val+1)^2≤p.2.2.val+k^2 := by omega
  have hcast : ((p.2.2.val+k^2-(p.1.val+1)^2:ℕ):ℝ) =
      (p.2.2.val:ℝ)+(k:ℝ)^2-((p.1.val:ℝ)+1)^2 := by
    rw [Nat.cast_sub hsub]
    push_cast
    rfl
  apply point_ext
  · simp only [pair,sidePoint,PiLp.sub_apply,point_zero,parabola_zero,t,upperIdx,lowerIdx]
    push_cast
    ring
  · simp only [pair,sidePoint,PiLp.sub_apply,point_one,parabola_one,t,upperIdx,lowerIdx,
      Bool.false_eq_true,if_false,if_true,zero_add]
    rw [hcast]
    push_cast
    dsimp [b]
    ring

end
end OMA.Erdos956Grid
end

section
namespace OMA.Erdos956Grid
open OMA.Erdos956Cap Finset
noncomputable section

theorem sidePoint_x_bounds {k : ℕ} (hk : 1≤k) (side : Bool) (idx : GridIdx k) :
    0 ≤ sidePoint k side idx 0 ∧ sidePoint k side idx 0<2*W k := by
  have hr : (idx.1.val:ℝ)<2*(k:ℝ) := by exact_mod_cast idx.1.isLt
  simp only [sidePoint,point_zero]
  constructor
  · exact mul_nonneg (Nat.cast_nonneg _) (le_of_lt (a_pos hk))
  · have hh := mul_lt_mul_of_pos_right hr (a_pos hk)
    dsimp [W]
    nlinarith

theorem nat_mul_separation (c : ℝ) (hc : 0<c) (u v : ℕ) (hne : u≠v) :
    c≤|(v:ℝ)*c-(u:ℝ)*c| := by
  rcases lt_or_gt_of_ne hne with h|h
  · have hh : (u:ℝ)+1≤v := by exact_mod_cast h
    have hl := le_abs_self ((v:ℝ)*c-(u:ℝ)*c)
    nlinarith
  · have hh : (v:ℝ)+1≤u := by exact_mod_cast h
    have hl := neg_le_abs ((v:ℝ)*c-(u:ℝ)*c)
    nlinarith

theorem sidePoint_separation {k : ℕ} (hk : 1≤k)
    (p q : Bool × GridIdx k) (hne : p≠q) :
    (W k)^3/2 < |(sidePoint k q.1 q.2-sidePoint k p.1 p.2) 0| ∨
    (W k)^4 < |(sidePoint k q.1 q.2-sidePoint k p.1 p.2) 1| := by
  by_cases hr : p.2.1=q.2.1
  · right
    by_cases hside : p.1=q.1
    · have hs : p.2.2≠q.2.2 := by
        intro hs
        exact hne (Prod.ext hside (Prod.ext hr hs))
      have hsval : p.2.2.val≠q.2.2.val := fun h=>hs (Fin.ext h)
      have hh := nat_mul_separation (b k) (b_pos hk) p.2.2.val q.2.2.val hsval
      simp only [sidePoint,PiLp.sub_apply,point_one]
      rw [hside]
      have he : ((if q.1 then 1+(W k)^4 else 0)+(q.2.2.val:ℝ)*b k) -
          ((if q.1 then 1+(W k)^4 else 0)+(p.2.2.val:ℝ)*b k) =
          (q.2.2.val:ℝ)*b k-(p.2.2.val:ℝ)*b k := by ring
      rw [he]
      exact (b_separation hk).trans_le hh
    · have hp := idx_height hk p.2
      have hq := idx_height hk q.2
      rcases p with ⟨side,idx⟩
      rcases q with ⟨side',idx'⟩
      dsimp at hside hp hq ⊢
      simp only [sidePoint,point_one]
      cases side <;> cases side' <;> simp_all only [Bool.false_eq_true,not_false_eq_true,not_true_eq_false,if_false,if_true,zero_add]
      · have hh := le_abs_self (1+(W k)^4+(idx'.2.val:ℝ)*b k-(idx.2.val:ℝ)*b k)
        linarith
      · have hh := neg_le_abs ((idx'.2.val:ℝ)*b k-(1+(W k)^4+(idx.2.val:ℝ)*b k))
        linarith
  · left
    have hrval : p.2.1.val≠q.2.1.val := fun h=>hr (Fin.ext h)
    have hh := nat_mul_separation (a k) (a_pos hk) p.2.1.val q.2.1.val hrval
    simp only [sidePoint,PiLp.sub_apply,point_zero]
    exact (a_separation hk).trans_le hh

def padPoint (j : ℕ) : E := point (2+(j:ℝ)) 0
def pad (m : ℕ) : Finset E := univ.image (fun j : Fin m => padPoint j.val)
def X (k n : ℕ) : Finset E := base k ∪ pad (n-8*k^3)

theorem padPoint_injective : Function.Injective padPoint := by
  intro i j h
  have hh := congrArg (fun p : E => p 0) h
  simp only [padPoint,point_zero] at hh
  exact_mod_cast (show (i:ℝ)=(j:ℝ) by linarith)

theorem pad_card (m : ℕ) : (pad m).card=m := by
  rw [pad,Finset.card_image_of_injective]
  · exact Fintype.card_fin m
  · intro i j h
    exact Fin.ext (padPoint_injective h)

theorem base_pad_disjoint {k : ℕ} (hk : 1≤k) (m : ℕ) : Disjoint (base k) (pad m) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨p,_,rfl⟩ := mem_image.mp hx
  obtain ⟨j,_,he⟩ := mem_image.mp hy
  have hx := (sidePoint_x_bounds hk p.1 p.2).2
  have hW := W_le hk
  have hh := congrArg (fun p : E=>p 0) he
  simp only [padPoint,point_zero] at hh
  have hj : (0:ℝ)≤j.val := Nat.cast_nonneg _
  linarith

theorem base_subset_X (k n : ℕ) : base k⊆X k n := subset_union_left
theorem X_card {k n : ℕ} (hk : 1≤k) (hn : 8*k^3≤n) : (X k n).card=n := by
  rw [X,Finset.card_union_of_disjoint (base_pad_disjoint hk _),base_card hk,pad_card]
  omega

theorem X_separation {k n : ℕ} (hk : 1≤k) (x y : E)
    (hx : x∈X k n) (hy : y∈X k n) (hne : x≠y) :
    (W k)^3/2 < |(y-x) 0| ∨ (W k)^4 < |(y-x) 1| := by
  rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
  · obtain ⟨p,_,rfl⟩ := mem_image.mp hx
    obtain ⟨q,_,rfl⟩ := mem_image.mp hy
    exact sidePoint_separation hk p q (fun h=>hne (congrArg (fun z : Bool×GridIdx k => sidePoint k z.1 z.2) h))
  · left
    obtain ⟨p,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    have hp := (sidePoint_x_bounds hk p.1 p.2).2
    have hW := W_le hk
    have hs := horiz_small hk
    have hj : (0:ℝ)≤j.val := Nat.cast_nonneg _
    simp only [padPoint,PiLp.sub_apply,point_zero]
    have ha := le_abs_self (2+(j.val:ℝ)-sidePoint k p.1 p.2 0)
    linarith
  · left
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    obtain ⟨p,_,rfl⟩ := mem_image.mp hy
    have hp := (sidePoint_x_bounds hk p.1 p.2).2
    have hW := W_le hk
    have hs := horiz_small hk
    have hj : (0:ℝ)≤j.val := Nat.cast_nonneg _
    simp only [padPoint,PiLp.sub_apply,point_zero]
    have ha := neg_le_abs (sidePoint k p.1 p.2 0-(2+(j.val:ℝ)))
    linarith
  · left
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    have hij : i.val≠j.val := fun h=>hne (congrArg padPoint h)
    have hh := nat_mul_separation 1 (by norm_num) i.val j.val hij
    simp only [mul_one] at hh
    simp only [padPoint,PiLp.sub_apply,point_zero]
    have he : 2+(j.val:ℝ)-(2+(i.val:ℝ))=(j.val:ℝ)-(i.val:ℝ) := by ring
    rw [he]
    exact (horiz_small hk).trans_le hh

end
end OMA.Erdos956Grid
end

section
namespace OMA.Erdos956Grid
open OMA.Erdos956Cap Finset
noncomputable section

def directedPairs (k : ℕ) : Finset (E × E) := univ.image (@pair k)
def bothPairs (k : ℕ) : Finset (E × E) :=
  directedPairs k ∪ (directedPairs k).image Prod.swap

theorem directedPairs_card {k : ℕ} (hk : 1≤k) : (directedPairs k).card=k^4 := by
  rw [directedPairs,Finset.card_image_of_injective _ (pair_injective hk)]
  exact card_pairIdx k

theorem directed_swap_disjoint {k : ℕ} (hk : 1≤k) :
    Disjoint (directedPairs k) ((directedPairs k).image Prod.swap) := by
  apply disjoint_left.mpr
  intro z hz hs
  obtain ⟨p,_,rfl⟩ := mem_image.mp hz
  obtain ⟨z,hz,he⟩ := mem_image.mp hs
  obtain ⟨q,_,rfl⟩ := mem_image.mp hz
  have hh : sidePoint k true (upperIdx q)=sidePoint k false (lowerIdx p) :=
    congrArg Prod.fst he
  have hidx := @sidePoint_injective k hk (true,upperIdx q) (false,lowerIdx p) hh
  have hf := congrArg Prod.fst hidx
  contradiction

theorem bothPairs_card {k : ℕ} (hk : 1≤k) : (bothPairs k).card=2*k^4 := by
  have hswap : Function.Injective (Prod.swap : E×E→E×E) := by
    intro p q he
    simpa only [Prod.swap_swap] using congrArg Prod.swap he
  rw [bothPairs,Finset.card_union_of_disjoint (directed_swap_disjoint hk),
    Finset.card_image_of_injective _ hswap,directedPairs_card hk]
  omega

theorem two_sided_count {k n : ℕ} (hk : 1≤k)
    (R : E → E → Prop) [DecidableRel R]
    (hR : ∀x y,R x y → R y x)
    (hpair : ∀p : PairIdx k,R (pair p).1 (pair p).2) :
    2*k^4 ≤ ((X k n).offDiag.filter (fun p=>R p.1 p.2)).card := by
  rw [←bothPairs_card hk]
  apply Finset.card_le_card
  intro z hz
  rcases mem_union.mp hz with hd|hs
  · obtain ⟨p,_,he⟩ := mem_image.mp hd
    rw [←he]
    apply mem_filter.mpr
    exact ⟨mem_offDiag.mpr ⟨base_subset_X k n (pair_mem p).1,
      base_subset_X k n (pair_mem p).2,pair_ne hk p⟩,hpair p⟩
  · obtain ⟨q,hq,he⟩ := mem_image.mp hs
    obtain ⟨p,_,hep⟩ := mem_image.mp hq
    rw [←he,←hep]
    apply mem_filter.mpr
    exact ⟨mem_offDiag.mpr ⟨base_subset_X k n (pair_mem p).2,
      base_subset_X k n (pair_mem p).1,(pair_ne hk p).symm⟩,hR _ _ (hpair p)⟩

theorem t_mem_T {k : ℕ} (i : Fin k) : t i∈T k :=
  mem_image.mpr ⟨i,mem_univ _,rfl⟩

theorem pad_mono {m n : ℕ} (h : m≤n) : pad m⊆pad n := by
  intro x hx
  obtain ⟨j,_,rfl⟩ := mem_image.mp hx
  exact mem_image.mpr ⟨⟨j.val,lt_of_lt_of_le j.isLt h⟩,mem_univ _,rfl⟩

theorem X_mono (k : ℕ) {m n : ℕ} (h : m≤n) : X k m⊆X k n := by
  exact union_subset_union subset_rfl (pad_mono (Nat.sub_le_sub_right h _))

end
end OMA.Erdos956Grid
end

section
namespace OMA.Erdos956

/-- The grid of side (k) fits into (n) points while its (k^4)
distinguished pairs exceed the required power of (n). -/
theorem growth :
    ∃ N : ℕ, ∀ n ≥ N, ∃ k : ℕ,
      0 < k ∧ 8 * k^3 ≤ n ∧ (n : ℝ) ^ (1 + (1 : ℝ) / 4) < (k : ℝ)^4 := by
  let K : ℕ := 64^5
  have hKpos : 0 < K := by positivity
  refine ⟨8 * K^3, ?_⟩
  intro n hn
  let k := Nat.findGreatest (fun t : ℕ => 8 * t^3 ≤ n) n
  have hKn : K ≤ n := by
    have hKcube : K ≤ K^3 := by
      simpa only [pow_one] using Nat.pow_le_pow_right hKpos (show 1 ≤ 3 by decide)
    omega
  have hKk : K ≤ k := Nat.le_findGreatest hKn hn
  have hkpos : 0 < k := lt_of_lt_of_le hKpos hKk
  have hkfit : 8 * k^3 ≤ n :=
    Nat.findGreatest_spec (P := fun t : ℕ => 8 * t^3 ≤ n) hKn hn
  have hkcube : k ≤ k^3 := by
    simpa only [pow_one] using Nat.pow_le_pow_right hkpos (show 1 ≤ 3 by decide)
  have hksucc : k+1 ≤ n := by omega
  have hnlt : n < 8 * (k+1)^3 :=
    lt_of_not_ge (Nat.findGreatest_is_greatest (P := fun t : ℕ => 8 * t^3 ≤ n)
      (Nat.lt_succ_self k) hksucc)
  have hnb : n < 64 * k^3 := calc
    n < 8 * (k+1)^3 := hnlt
    _ ≤ 8 * (2*k)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = 64*k^3 := by ring
  have hn5 : n^5 < k^16 := calc
    n^5 < (64*k^3)^5 := Nat.pow_lt_pow_left hnb (by decide)
    _ = K * k^15 := by rw [mul_pow, ← pow_mul]
    _ ≤ k^16 := by
      simpa only [pow_succ' k 15] using Nat.mul_le_mul_right (k^15) hKk
  have hr5 : (n : ℝ)^(5 : ℕ) < (k : ℝ)^(16 : ℕ) := by exact_mod_cast hn5
  have hq := Real.rpow_lt_rpow (show 0 ≤ (n : ℝ)^(5 : ℕ) by positivity)
    hr5 (show 0 < (1 : ℝ) / 4 by norm_num)
  have hevaln :
      ((n : ℝ)^(5 : ℕ)) ^ ((1 : ℝ) / 4) = (n : ℝ) ^ (1 + (1 : ℝ) / 4) := calc
    _ = (n : ℝ) ^ ((5 : ℝ) * ((1 : ℝ) / 4)) :=
      (Real.rpow_natCast_mul (Nat.cast_nonneg n) 5 _).symm
    _ = _ := by
      congr 1
      norm_num
  have hevalk : ((k : ℝ)^(16 : ℕ)) ^ ((1 : ℝ) / 4) = (k : ℝ)^(4 : ℕ) := calc
    _ = (k : ℝ) ^ ((16 : ℝ) * ((1 : ℝ) / 4)) :=
      (Real.rpow_natCast_mul (Nat.cast_nonneg k) 16 _).symm
    _ = (k : ℝ)^(4 : ℝ) := by
      congr 1
      norm_num
    _ = _ := Real.rpow_natCast _ 4
  rw [hevaln, hevalk] at hq
  exact ⟨k, hkpos, hkfit, hq⟩

end OMA.Erdos956
end

section
namespace OMA.Erdos956

open S_erdos_956

theorem from_finite_configurations
    (construct : ∀ k n : ℕ, 0 < k → 8 * k ^ 3 ≤ n →
      ∃ C : Set Plane, C.Nonempty ∧ IsCompact C ∧ Convex ℝ C ∧
        ∃ X : Finset Plane, X.card = n ∧
          (∀ x ∈ X, ∀ y ∈ X, x ≠ y → Disjoint (translate C x) (translate C y)) ∧
          (k : ℝ) ^ 4 ≤ unitPairs C X) :
    ∃ c > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∃ C : Set Plane,
      C.Nonempty ∧ IsCompact C ∧ Convex ℝ C ∧
        ∃ X : Finset Plane, X.card = n ∧
          (∀ x ∈ X, ∀ y ∈ X, x ≠ y → Disjoint (translate C x) (translate C y)) ∧
          (n : ℝ) ^ (1 + c) < unitPairs C X := by
  obtain ⟨N, hN⟩ := growth
  refine ⟨1 / 4, by norm_num, N, ?_⟩
  intro n hn
  obtain ⟨k, hk, hfit, hbest⟩ := hN n hn
  obtain ⟨C, hne, hcompact, hconvex, X, hcard, hdisjoint, hpairs⟩ := construct k n hk hfit
  exact ⟨C, hne, hcompact, hconvex, X, hcard, hdisjoint, hbest.trans_le hpairs⟩

private theorem delta_swap (C D : Set Plane) : delta C D = delta D C := by
  unfold delta
  congr 1
  ext r
  constructor
  · rintro ⟨c, hc, d, hd, h⟩
    exact ⟨d, hd, c, hc, h.trans (norm_sub_rev c d)⟩
  · rintro ⟨d, hd, c, hc, h⟩
    exact ⟨c, hc, d, hd, h.trans (norm_sub_rev d c)⟩

open Erdos956Cap Erdos956Grid in
theorem finite_configuration (k n : ℕ) (hk : 0 < k) (hfit : 8 * k ^ 3 ≤ n) :
    ∃ C : Set Plane, C.Nonempty ∧ IsCompact C ∧ Convex ℝ C ∧
      ∃ Y : Finset Plane, Y.card = n ∧
        (∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → Disjoint (translate C x) (translate C y)) ∧
        (k : ℝ) ^ 4 ≤ unitPairs C Y := by
  classical
  have hpos : 1 ≤ k := Nat.succ_le_of_lt hk
  let C := cap (W k) (T k)
  have hT : ∀ z ∈ T k, 0 ≤ z ∧ z ≤ W k := T_bounds hpos
  refine ⟨C, cap_nonempty (T_nonempty hpos), cap_compact _ _, cap_convex _ _,
    X k n, X_card hpos hfit, ?_, ?_⟩
  · intro x hx y hy hne
    exact disjoint_of_separation hT (X_separation hpos x y hx hy hne)
  · let R (x y : E) : Prop := delta (translate C x) (translate C y) = 1
    have hR (x y : E) : R x y → R y x := by
      dsimp [R]
      rw [delta_swap (translate C x) (translate C y)]
      exact id
    have hf (p : PairIdx k) : R (pair p).1 (pair p).2 :=
      delta_eq_one hT (t_mem_T p.1) (pair_difference hpos p)
    have hcount := two_sided_count (n := n) hpos R hR hf
    unfold unitPairs
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2
    rw [mul_comm]
    exact_mod_cast hcount

end OMA.Erdos956

theorem OMA.solution : type_of% @OMA.S_erdos_956.main :=
  OMA.Erdos956.from_finite_configurations OMA.Erdos956.finite_configuration
end
