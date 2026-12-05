import OMAStatements.S_oeis_a371396

namespace OMA.S_oeis_a371396

abbrev Point := ℤ × ℤ

def det (u v : Point) : ℤ := u.1 * v.2 - v.1 * u.2

def InKernel (m d : ℤ) (p : Point) : Prop := m ∣ p.1 + d * p.2

theorem dvd_det {m d : ℤ} {u v : Point} (hu : InKernel m d u) (hv : InKernel m d v) :
    m ∣ det u v := by
  obtain ⟨a, ha⟩ := hu
  obtain ⟨b, hb⟩ := hv
  refine ⟨a * v.2 - b * u.2, ?_⟩
  calc
    det u v = (u.1 + d * u.2) * v.2 - (v.1 + d * v.2) * u.2 := by unfold det; ring
    _ = _ := by rw [ha, hb]; ring

private theorem multiple_eq {m x : ℤ} (hm : 0 < m) (hx : 0 < x)
    (hlt : x < 2 * m) (hd : m ∣ x) : x = m := by
  obtain ⟨q, rfl⟩ := hd
  have hq : 0 < q := by
    by_contra! hn
    have := mul_nonpos_of_nonneg_of_nonpos hm.le hn
    omega
  have hq' : q < 2 := by
    by_contra! hn
    have := mul_le_mul_of_nonneg_left hn hm.le
    rw [mul_comm m 2] at this
    omega
  have : q = 1 := by omega
  simp [this]

private theorem cyclic_det_relation (u v w : Point) :
    det u v * (u + v + w).1 =
      (det u v - det v w) * u.1 + (det u v - det w u) * v.1 ∧
    det u v * (u + v + w).2 =
      (det u v - det v w) * u.2 + (det u v - det w u) * v.2 := by
  constructor <;> simp only [det, Prod.fst_add, Prod.snd_add] <;> ring

/-- The three full displacements across the lower facets cannot coexist
in a cyclic quotient of an oversized order. -/
theorem large_cyclic_no_facets (r m d a b c : ℤ) (hr : 2 ≤ r)
    (hml : 3*r^2-r < m) (hmu : m ≤ 3*r^2)
    (ha : 1 ≤ a ∧ a < 2*r) (hb : 1 ≤ b ∧ b < 2*r) (hc : 1 ≤ c ∧ c < 2*r)
    (hu : InKernel m d (-2*r, b)) (hv : InKernel m d (c, -2*r))
    (hw : InKernel m d (a, 2*r-a)) : False := by
  let u : Point := (-2*r, b)
  let v : Point := (c, -2*r)
  let w : Point := (a, 2*r-a)
  have hm : 0 < m := by nlinarith [sq_nonneg (r-1)]
  have h4 : 4*r^2 < 2*m := by
    nlinarith [mul_nonneg (show 0 ≤ r by omega) (show 0 ≤ r-1 by omega)]
  have huv_formula : det u v = 4*r^2-c*b := by dsimp [u, v, det]; ring
  have huv : det u v = m := by
    refine multiple_eq (x := det u v) hm ?_ ?_ (dvd_det hu hv)
    · rw [huv_formula]
      nlinarith [mul_pos (show 0 < c by omega) (show 0 < 2*r-b by omega),
        mul_pos (show 0 < 2*r by omega) (show 0 < 2*r-c by omega)]
    · have hl : det u v < 4*r^2 := by
        rw [huv_formula]
        nlinarith [mul_pos (show 0 < c by omega) (show 0 < b by omega)]
      exact lt_trans hl h4
  have hvw : det v w = m := by
    refine multiple_eq (x := det v w) hm ?_ ?_ (dvd_det hv hw)
    · change 0 < c * (2*r-a) - a * (-2*r)
      nlinarith [mul_pos (show 0 < c by omega) (show 0 < 2*r-a by omega),
        mul_pos (show 0 < a by omega) (show 0 < 2*r by omega)]
    · have hl : det v w < 4*r^2 := by
        change c * (2*r-a) - a * (-2*r) < 4*r^2
        nlinarith [mul_pos (show 0 < 2*r-c by omega) (show 0 < 2*r-a by omega)]
      exact lt_trans hl h4
  have hwu : det w u = m := by
    refine multiple_eq (x := det w u) hm ?_ ?_ (dvd_det hw hu)
    · change 0 < a*b - (-2*r)*(2*r-a)
      nlinarith [mul_pos (show 0 < a by omega) (show 0 < b by omega),
        mul_pos (show 0 < 2*r by omega) (show 0 < 2*r-a by omega)]
    · have hl : det w u < 4*r^2 := by
        change a*b - (-2*r)*(2*r-a) < 4*r^2
        nlinarith [mul_pos (show 0 < a by omega) (show 0 < 2*r-b by omega)]
      exact lt_trans hl h4
  have hrel := cyclic_det_relation u v w
  rw [huv, hvw, hwu] at hrel
  have hx : (u + v + w).1 = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left hm.ne'
    simpa using hrel.1
  have hy : (u + v + w).2 = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left hm.ne'
    simpa using hrel.2
  change -2*r+c+a=0 at hx
  change b+(-2*r)+(2*r-a)=0 at hy
  have hbc : c=2*r-b := by omega
  have hmsq : m = 3*r^2+(b-r)^2 := by
    have hdet : 4*r^2-c*b = m := huv_formula.symm.trans huv
    rw [hbc] at hdet
    nlinarith only [hdet]
  have hs : (b-r)^2 = 0 := by nlinarith only [hmsq, hmu, sq_nonneg (b-r)]
  have hbr : b=r := by
    rw [pow_two, mul_eq_zero, or_self] at hs
    omega
  have hcr : c=r := by omega
  have hmfix : m=3*r^2 := by simp [hmsq, hbr]
  have ht : InKernel m d (-d, 1) := by
    change m ∣ -d+d*1
    simp
  have hd₁ : m ∣ r*(d-2) := by
    convert dvd_det hu ht using 1
    simp only [det, hbr]
    ring
  have hd₂ : m ∣ r*(1-2*d) := by
    convert dvd_det hv ht using 1
    simp only [det, hcr]
    ring
  have hd : m ∣ -(3*r) := by
    obtain ⟨e, he⟩ := hd₁
    obtain ⟨f, hf⟩ := hd₂
    refine ⟨2*e+f, ?_⟩
    calc
      -(3*r) = 2*(r*(d-2)) + r*(1-2*d) := by ring
      _ = _ := by rw [he, hf]; ring
  have hle := Int.le_of_dvd (show 0 < 3*r by omega) (dvd_neg.mp hd)
  nlinarith [mul_pos (show 0 < r by omega) (show 0 < r-1 by omega)]

end OMA.S_oeis_a371396

namespace OMA.S_oeis_a371396

open Finset
open scoped Classical

def z (p : Point) : ℤ := 1 - p.1 - p.2

noncomputable def strip (r : ℤ) : Finset Point :=
  ((Icc (1-r) r) ×ˢ (Icc (1-r) r)).filter (fun p => z p ∈ Icc (1-r) r)

theorem mem_strip (r : ℤ) (p : Point) :
    p ∈ strip r ↔ 1-r ≤ p.1 ∧ p.1 ≤ r ∧ 1-r ≤ p.2 ∧ p.2 ≤ r ∧
      1-r ≤ z p ∧ z p ≤ r := by
  simp only [strip, mem_filter, mem_product, mem_Icc]
  tauto

abbrev facetPt (r j : ℤ) : Point := (1-r,j)
abbrev outsidePt (r j : ℤ) : Point := (-r,j)
abbrev centerPt (j : ℤ) : Point := (0,j)

variable {G : Type*} [AddCommGroup G] [Fintype G]

def Covers (S : Finset Point) (f : Point →+ G) : Prop :=
  ∀ g : G, ∃ p ∈ S, f p = g

theorem remove_redundant (S D : Finset Point) (f : Point →+ G)
    (cover : Covers S f) (sub : D ⊆ S)
    (redundant : ∀ p ∈ D, ∃ q ∈ S \ D, f q = f p) :
    Fintype.card G + D.card ≤ S.card := by
  have himage : (S \ D).image f = univ := by
    apply eq_univ_of_forall
    intro g
    obtain ⟨p, hp, rfl⟩ := cover g
    by_cases hd : p ∈ D
    · obtain ⟨q, hq, hq'⟩ := redundant p hd
      exact mem_image.mpr ⟨q, hq, hq'⟩
    · exact mem_image.mpr ⟨p, mem_sdiff.mpr ⟨hp, hd⟩, rfl⟩
  have hc := card_image_le (s := S \ D) (f := f)
  rw [himage, card_univ, card_sdiff_of_subset sub] at hc
  have hsub := card_le_card sub
  omega

theorem period_loses_a_facet (r t : ℤ) (f : Point →+ G)
    (hr : 2 ≤ r) (ht : 1 ≤ t ∧ t ≤ r)
    (cover : Covers (strip r) f) (period : f (centerPt t) = 0) :
    Fintype.card G + r.toNat ≤ (strip r).card := by
  let line := (Icc (1-r) r).image centerPt
  let reduced := (Icc 0 (t-1)).image centerPt
  have hline : line ⊆ strip r := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
    rw [mem_Icc] at hj
    rw [mem_strip]
    simp only [z, sub_zero]
    omega
  have hred : reduced ⊆ line := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
    rw [mem_Icc] at hj
    exact mem_image.mpr ⟨j, mem_Icc.mpr (by omega), rfl⟩
  have hreduced (j : ℤ) : f (centerPt (j % t)) = f (centerPt j) := by
    have he : centerPt j = centerPt (j%t) + (j/t) • centerPt t := by
      apply Prod.ext
      · simp [centerPt]
      · change j = j%t + (j/t)*t
        simpa [mul_comm] using (Int.emod_add_mul_ediv j t).symm
    conv_rhs => rw [he]
    rw [map_add, map_zsmul, period, zsmul_zero, add_zero]
  have hrem : (line \ reduced).card ≥ r.toNat := by
    have hlineCard : line.card = (2*r).toNat := by
      dsimp [line]
      rw [card_image_of_injOn (fun x _ y _ h => congrArg Prod.snd h), Int.card_Icc]
      congr 1
      omega
    have hredCard : reduced.card = t.toNat := by
      dsimp [reduced]
      rw [card_image_of_injOn (fun x _ y _ h => congrArg Prod.snd h), Int.card_Icc]
      congr 1
      omega
    rw [card_sdiff_of_subset hred, hlineCard, hredCard]
    omega
  have hsub : line \ reduced ⊆ strip r := (sdiff_subset).trans hline
  have h := remove_redundant (strip r) (line \ reduced) f cover hsub (by
    intro x hx
    obtain ⟨j, _, rfl⟩ := mem_image.mp (mem_sdiff.mp hx).1
    let y := j % t
    have hy : centerPt y ∈ reduced := by
      refine mem_image.mpr ⟨y, mem_Icc.mpr ?_, rfl⟩
      have := Int.emod_nonneg j (by omega : t ≠ 0)
      have := Int.emod_lt_of_pos j (by omega : 0 < t)
      omega
    refine ⟨centerPt y, mem_sdiff.mpr ⟨hline (hred hy), ?_⟩, hreduced j⟩
    exact fun hy' => (mem_sdiff.mp hy').2 hy)
  omega

theorem facet_fibers_distinct (r : ℤ) (f : Point →+ G) (hr : 2 ≤ r)
    (cover : Covers (strip r) f) (few : (strip r).card < Fintype.card G + r.toNat) :
    Set.InjOn (fun j : ℤ => f (facetPt r j)) ↑(Icc 0 r) := by
  intro i hi j hj he
  change i ∈ Icc (0 : ℤ) r at hi
  change j ∈ Icc (0 : ℤ) r at hj
  rw [mem_Icc] at hi hj
  by_contra hne
  have hperiod (a b : ℤ) (hab : f (facetPt r a) = f (facetPt r b)) :
      f (centerPt (b-a)) = 0 := by
    have hv : centerPt (b-a) = facetPt r b - facetPt r a := by
      ext <;> simp [facetPt]
    rw [hv, map_sub, hab, sub_self]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := period_loses_a_facet r (j-i) f hr (by omega) cover (hperiod i j he)
    omega
  · have := period_loses_a_facet r (i-j) f hr (by omega) cover (hperiod j i he.symm)
    omega

set_option maxHeartbeats 800000 in
theorem full_facet_vector (r : ℤ) (f : Point →+ G) (hr : 2 ≤ r)
    (cover : Covers (strip r) f) (few : (strip r).card < Fintype.card G + r.toNat) :
    ∃ b : ℤ, 1 ≤ b ∧ b < 2*r ∧ f (-2*r,b) = 0 := by
  classical
  let J := Icc (1 : ℤ) r
  choose b hb hbf using (fun j : ℤ => cover (f (outsidePt r j)))
  let w (j : ℤ) := outsidePt r j - b j
  have hw (j : ℤ) : f (w j) = 0 := by simp [w, hbf]
  by_contra! bad
  have high (j : ℤ) (hj : j ∈ J) : (b j).1 ≤ r-1 := by
    have hs := (mem_strip r (b j)).mp (hb j)
    have hJ : 1 ≤ j ∧ j ≤ r := mem_Icc.mp hj
    by_contra! hn
    have hx : (b j).1 = r := by omega
    have hmin : 1 ≤ j-(b j).2 := by unfold z at hs; omega
    have hmax : j-(b j).2 < 2*r := by omega
    have heq : w j = (-2*r, j-(b j).2) := by
      apply Prod.ext
      · change -r - (b j).1 = -2*r
        omega
      · rfl
    exact bad _ hmin hmax (heq ▸ hw j)
  let lower (j : ℤ) : Prop := ∃ i ∈ J, w i = w j ∧ z (b i) = 1-r
  let step (j : ℤ) : Point := if lower j then (1,-1) else (1,0)
  let p (j : ℤ) := outsidePt r j + step j
  let c (j : ℤ) := b j + step j
  have hlower (j : ℤ) (hj : j ∈ J) (hl : lower j) : 1-r < (b j).2 := by
    obtain ⟨i, hi, hd, hz⟩ := hl
    have hixy := congrArg Prod.fst hd
    have hiyy := congrArg Prod.snd hd
    change -r-(b i).1 = -r-(b j).1 at hixy
    change i-(b i).2 = j-(b j).2 at hiyy
    have hsi := high i hi
    have hbj := (mem_strip r (b j)).mp (hb j)
    have hJ : 1 ≤ j ∧ j ≤ r := mem_Icc.mp hj
    have hI : 1 ≤ i ∧ i ≤ r := mem_Icc.mp hi
    unfold z at hz
    omega
  have hcomp (j : ℤ) (hj : j ∈ J) : c j ∈ strip r := by
    have hh := high j hj
    have hbj := (mem_strip r (b j)).mp (hb j)
    by_cases hl : lower j
    · have hy := hlower j hj hl
      rw [mem_strip]
      simp only [c, step, if_pos hl, z, Prod.fst_add, Prod.snd_add] at *
      omega
    · have hz : z (b j) ≠ 1-r := fun h => hl ⟨j, hj, rfl, h⟩
      rw [mem_strip]
      simp only [c, step, if_neg hl, z, Prod.fst_add, Prod.snd_add] at *
      omega
  have hoff (j : ℤ) : 1-r < (c j).1 := by
    have hbj := (mem_strip r (b j)).mp (hb j)
    by_cases hl : lower j <;> simp only [c, step, hl, if_true, if_false, Prod.fst_add] <;> omega
  have hfacet (j : ℤ) (hj : j ∈ J) : ∃ a ∈ Icc 0 r, p j = facetPt r a := by
    have hJ : 1 ≤ j ∧ j ≤ r := mem_Icc.mp hj
    by_cases hl : lower j
    · refine ⟨j-1, mem_Icc.mpr (by omega), ?_⟩
      apply Prod.ext <;> simp [p, step, hl] <;> omega
    · refine ⟨j, mem_Icc.mpr (by omega), ?_⟩
      apply Prod.ext <;> simp [p, step, hl] <;> omega
  have hequal (j : ℤ) : f (c j) = f (p j) := by simp [c, p, hbf]
  have hinj : Set.InjOn c ↑J := by
    intro i hi j hj hc
    obtain ⟨a, ha, hpa⟩ := hfacet i hi
    obtain ⟨b', hb', hpb⟩ := hfacet j hj
    have hp₁ : f (facetPt r a) = f (facetPt r b') := by
      rw [← hpa, ← hpb, ← hequal, ← hequal, hc]
    have hab := facet_fibers_distinct r f hr cover few ha hb' hp₁
    have hp : p i = p j := by rw [hpa, hpb, hab]
    have hd (k : ℤ) : p k - c k = w k := by
      dsimp [p, c, w]
      abel
    have hw' : w i = w j := by rw [← hd i, ← hd j, hp, hc]
    have hl : lower i ↔ lower j := by simp only [lower, hw']
    have hstep : step i = step j := by simp only [step, hl]
    have hh := congrArg Prod.snd hp
    change i + (step i).2 = j + (step j).2 at hh
    rw [hstep] at hh
    omega
  let D := J.image c
  have hD : D ⊆ strip r := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
    exact hcomp j hj
  have hDcard : D.card = r.toNat := by
    dsimp [D, J]
    rw [card_image_of_injOn hinj, Int.card_Icc]
    simp
  have h := remove_redundant (strip r) D f cover hD (by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
    obtain ⟨a, ha, hp⟩ := hfacet j hj
    have hA : 0 ≤ a ∧ a ≤ r := mem_Icc.mp ha
    refine ⟨facetPt r a, mem_sdiff.mpr ⟨?_, ?_⟩, ?_⟩
    · rw [mem_strip]
      simp only [z]
      omega
    · intro hm
      obtain ⟨i, _, hi⟩ := mem_image.mp hm
      have hπ := congrArg Prod.fst hi
      change (c i).1 = 1-r at hπ
      have := hoff i
      omega
    · rw [← hp, hequal])
  rw [hDcard] at h
  omega

end OMA.S_oeis_a371396

namespace OMA.S_oeis_a371396

open Finset
open scoped Classical

private theorem row_card (r x : ℤ) (hr : 1 ≤ r) (hx : x ∈ Icc (1-r) r) :
    (((Icc (1-r) r).filter (fun y => z (x,y) ∈ Icc (1-r) r)).card : ℤ) =
      2*r - |x| := by
  rw [mem_Icc] at hx
  by_cases hpos : 0 ≤ x
  · have hset : (Icc (1-r) r).filter (fun y => z (x,y) ∈ Icc (1-r) r) =
        Icc (1-r) (r-x) := by
      ext y
      simp only [mem_filter, mem_Icc, z]
      omega
    rw [hset, Int.card_Icc_of_le (1-r) (r-x) (by omega), abs_of_nonneg hpos]
    omega
  · have hset : (Icc (1-r) r).filter (fun y => z (x,y) ∈ Icc (1-r) r) =
        Icc (1-r-x) r := by
      ext y
      simp only [mem_filter, mem_Icc, z]
      omega
    rw [hset, Int.card_Icc_of_le (1-r-x) r (by omega), abs_of_nonpos (by omega : x ≤ 0)]
    omega

theorem strip_card_int (r : ℤ) (hr : 1 ≤ r) : ((strip r).card : ℤ) = 3*r^2 := by
  have hrows : ((strip r).card : ℤ) = ∑ x ∈ Icc (1-r) r, (2*r - |x|) := by
    calc
      _ = ∑ x ∈ Icc (1-r) r,
          (((Icc (1-r) r).filter (fun y => z (x,y) ∈ Icc (1-r) r)).card : ℤ) := by
        unfold strip
        simp only [card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, sum_filter, sum_product,
          Nat.cast_ite, Nat.cast_zero]
      _ = _ := sum_congr rfl fun x hx => row_card r x hr hx
  let L := Icc (1-r) (0 : ℤ)
  let U := Icc (1 : ℤ) r
  have hpartition : L ∪ U = Icc (1-r) r := by
    ext x
    simp only [L, U, mem_union, mem_Icc]
    omega
  have hdisj : Disjoint L U := by
    rw [disjoint_left]
    intro x hx hy
    simp only [L, U, mem_Icc] at hx hy
    omega
  have hmove : (∑ x ∈ U, (2*r - |x-r|)) = ∑ y ∈ L, (2*r - |y|) := by
    refine sum_bij (fun x _ => x-r) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [U, L, mem_Icc] at hx ⊢
      omega
    · intro x hx y hy hxy
      omega
    · intro y hy
      simp only [L, mem_Icc] at hy
      refine ⟨y+r, ?_, by omega⟩
      simp only [U, mem_Icc]
      omega
    · intro x hx
      rfl
  rw [hrows, ← hpartition, sum_union hdisj, ← hmove, ← sum_add_distrib]
  calc
    _ = ∑ x ∈ U, 3*r := by
      refine sum_congr rfl fun x hx => ?_
      simp only [U, mem_Icc] at hx
      rw [abs_of_nonneg (by omega : 0≤x), abs_of_nonpos (by omega : x-r≤0)]
      ring
    _ = _ := by
      simp only [sum_const, nsmul_eq_mul, U, Int.card_Icc_of_le 1 r (by omega)]
      ring

end OMA.S_oeis_a371396

namespace OMA.S_oeis_a371396

open Finset
open scoped Classical

def project (m : ℕ) (d : ℤ) : Point →+ ZMod m where
  toFun p := ((p.1 + d*p.2 : ℤ) : ZMod m)
  map_zero' := by simp
  map_add' p q := by
    change (((p.1+q.1) + d*(p.2+q.2) : ℤ) : ZMod m) =
      ((p.1+d*p.2 : ℤ) : ZMod m) + ((q.1+d*q.2 : ℤ) : ZMod m)
    push_cast
    ring

theorem project_kernel (m : ℕ) (d : ℤ) (p : Point) :
    project m d p = 0 ↔ InKernel m d p :=
  ZMod.intCast_zmod_eq_zero_iff_dvd _ _

private def swapXY : Point →+ Point where
  toFun p := (p.2,p.1)
  map_zero' := rfl
  map_add' _ _ := rfl

private def reflectXZ : Point →+ Point where
  toFun p := (-p.1-p.2,p.2)
  map_zero' := rfl
  map_add' x y := by apply Prod.ext <;> simp [Prod.fst_add, Prod.snd_add] <;> abel

private theorem swap_mem (r : ℤ) {p : Point} (hp : p ∈ strip r) :
    swapXY p ∈ strip r := by
  rw [mem_strip] at hp ⊢
  simp only [swapXY, AddMonoidHom.coe_mk, ZeroHom.coe_mk, z] at hp ⊢
  omega

private theorem reflect_mem (r : ℤ) {p : Point} (hp : p ∈ strip r) :
    (z p,p.2) ∈ strip r := by
  rw [mem_strip] at hp ⊢
  simp only [z] at hp ⊢
  omega

private theorem swapped_cover {G : Type*} [AddCommGroup G] [Fintype G] {r : ℤ}
    {f : Point →+ G} (hc : Covers (strip r) f) : Covers (strip r) (f.comp swapXY) := by
  intro a
  obtain ⟨p, hp, h⟩ := hc a
  exact ⟨swapXY p, swap_mem r hp, h⟩

private theorem reflected_cover {G : Type*} [AddCommGroup G] [Fintype G] {r : ℤ}
    {f : Point →+ G} (hc : Covers (strip r) f) : Covers (strip r) (f.comp reflectXZ) := by
  intro a
  obtain ⟨p, hp, h⟩ := hc (a + f (1,0))
  refine ⟨(z p,p.2), reflect_mem r hp, ?_⟩
  change f (-z p-p.2,p.2) = a
  have he : (-z p-p.2,p.2) = p - (1,0) := by
    apply Prod.ext
    · change -(1-p.1-p.2)-p.2 = p.1 - 1
      omega
    · simp
  rw [he, map_sub, h]
  abel

theorem cyclic_cover_upper (m : ℕ) [NeZero m] (d r : ℤ) (hr : 2 ≤ r)
    (hc : Covers (strip r) (project m d)) : (m : ℤ) ≤ 3*r^2-r := by
  by_contra! hbig
  have hcard := strip_card_int r (by omega)
  have hmCard : Fintype.card (ZMod m) = m := ZMod.card m
  have hm_upper : (m : ℤ) ≤ 3*r^2 := by
    have hz := remove_redundant (strip r) ∅ (project m d) hc (empty_subset _) (by simp)
    rw [hmCard, card_empty, add_zero] at hz
    exact le_trans (Int.ofNat_le.mpr hz) hcard.le
  have hfew : (strip r).card < Fintype.card (ZMod m) + r.toNat := by
    rw [hmCard]
    omega
  obtain ⟨b, hb₁, hb₂, hb⟩ := full_facet_vector r (project m d) hr hc hfew
  obtain ⟨c, hc₁, hc₂, hc'⟩ :=
    full_facet_vector r ((project m d).comp swapXY) hr (swapped_cover hc) hfew
  obtain ⟨t, ht₁, ht₂, ht⟩ :=
    full_facet_vector r ((project m d).comp reflectXZ) hr (reflected_cover hc) hfew
  have hv : project m d (c,-2*r) = 0 := hc'
  have hw : project m d (2*r-t,2*r-(2*r-t)) = 0 := by
    change project m d (-(-2*r)-t,t) = 0 at ht
    have he : (-(-2*r)-t,t) = (2*r-t,2*r-(2*r-t)) := by
      apply Prod.ext <;> dsimp <;> omega
    rwa [he] at ht
  exact large_cyclic_no_facets r m d (2*r-t) b c hr hbig hm_upper
    (by omega) ⟨hb₁,hb₂⟩ ⟨hc₁,hc₂⟩
    ((project_kernel m d _).mp hb) ((project_kernel m d _).mp hv)
    ((project_kernel m d _).mp hw)

end OMA.S_oeis_a371396

namespace OMA.S_oeis_a371396

open Finset
open scoped Classical

def constructionU (r : ℤ) : Point := (-2*r,r)
def constructionV (r : ℤ) : Point := (r-1,1-2*r)

private theorem kernelU (r : ℤ) :
    InKernel (3*r^2-r) (3*r+1) (constructionU r) := by
  use 1
  dsimp [constructionU]
  ring

private theorem kernelV (r : ℤ) :
    InKernel (3*r^2-r) (3*r+1) (constructionV r) := by
  use -2
  dsimp [constructionV]
  ring

theorem construction_short_kernel (r : ℤ) (hr : 2 ≤ r) (h : Point)
    (hk : InKernel (3*r^2-r) (3*r+1) h)
    (hx : |h.1| ≤ 2*r-1) (hy : |h.2| ≤ 2*r-1) (hxy : |h.1+h.2| ≤ 2*r-1) :
    h = 0 ∨ h = constructionV r ∨ h = -constructionV r := by
  let m := 3*r^2-r
  let U := constructionU r
  let V := constructionV r
  have hm : 0 < m := by dsimp [m]; nlinarith [sq_nonneg (r-1)]
  have hd : det U V = m := by dsimp [U, V, constructionU, constructionV, det, m]; ring
  obtain ⟨a, ha⟩ := dvd_det hk (kernelV r)
  obtain ⟨b, hb⟩ := dvd_det (kernelU r) hk
  change det h V = m*a at ha
  change det U h = m*b at hb
  have hx' : h.1 = a*U.1+b*V.1 := by
    apply mul_left_cancel₀ hm.ne'
    calc
      m*h.1 = det h V * U.1 + det U h * V.1 := by rw [← hd]; unfold det; ring
      _ = _ := by rw [ha, hb]; ring
  have hy' : h.2 = a*U.2+b*V.2 := by
    apply mul_left_cancel₀ hm.ne'
    calc
      m*h.2 = det h V * U.2 + det U h * V.2 := by rw [← hd]; unfold det; ring
      _ = _ := by rw [ha, hb]; ring
  have hb₀ : (m*b) = -r*h.2-r*(h.1+h.2) := by
    rw [← hb]
    dsimp [U, det, constructionU]
    ring
  have ha₀ : (m*a) = -r*h.1-(r-1)*(h.1+h.2) := by
    rw [← ha]
    dsimp [V, det, constructionV]
    ring
  have habs : |m*a| < 2*m := by
    calc
      _ = |-(r*h.1 + (r-1)*(h.1+h.2))| := by rw [ha₀]; congr 1; ring
      _ ≤ r*|h.1|+(r-1)*|h.1+h.2| := by
        rw [abs_neg]
        refine (abs_add_le _ _).trans_eq ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (by omega : 0≤r),
          abs_of_nonneg (by omega : 0≤r-1)]
      _ ≤ r*(2*r-1)+(r-1)*(2*r-1) := by gcongr; omega
      _ < _ := by dsimp [m]; nlinarith [sq_nonneg (r-1)]
  have hbabs : |m*b| < 2*m := by
    calc
      _ = |-(r*h.2 + r*(h.1+h.2))| := by rw [hb₀]; congr 1; ring
      _ ≤ r*|h.2|+r*|h.1+h.2| := by
        rw [abs_neg]
        refine (abs_add_le _ _).trans_eq ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (by omega : 0≤r)]
      _ ≤ r*(2*r-1)+r*(2*r-1) := by gcongr
      _ < _ := by dsimp [m]; nlinarith [sq_nonneg (r-1)]
  have hsmall (k : ℤ) (habs' : |m*k| < 2*m) : k = -1 ∨ k = 0 ∨ k = 1 := by
    rw [abs_mul, abs_of_pos hm, two_mul, ← mul_two] at habs'
    have hk' : |k| < 2 := by
      by_contra! hg
      exact (not_lt_of_ge (mul_le_mul_of_nonneg_left hg hm.le)) habs'
    have ⟨hneg,hpos⟩ := abs_lt.mp hk'
    omega
  have hpair : h = (a*(-2*r)+b*(r-1),a*r+b*(1-2*r)) := Prod.ext hx' hy'
  have hxB := abs_le.mp hx
  have hyB := abs_le.mp hy
  have hxyB := abs_le.mp hxy
  rcases hsmall a habs with rfl|rfl|rfl <;> rcases hsmall b hbabs with rfl|rfl|rfl <;>
    simp only [hpair, neg_mul, one_mul, zero_mul, add_zero, zero_add] at hxB hyB hxyB ⊢ <;> first
      | omega
      | simp [constructionV]

/-- At the proposed optimum, deleting the translated upper facet gives
an injective transversal of all residues. -/
theorem construction_covers (r : ℤ) (hr : 2 ≤ r) :
    Covers (strip r) (project (3*r^2-r).toNat (3*r+1)) := by
  let m := (3*r^2-r).toNat
  let f := project m (3*r+1)
  have hmInt : (m : ℤ) = 3*r^2-r := by
    dsimp [m]
    exact Int.toNat_of_nonneg (by nlinarith [sq_nonneg (r-1)])
  have : NeZero m := ⟨by
    intro hz
    rw [hz, Nat.cast_zero] at hmInt
    nlinarith [sq_nonneg (r-1)]⟩
  let D := (Icc (0 : ℤ) (r-1)).image (fun x => (x,1-r))
  have hD (p : Point) : p ∈ D ↔ 0 ≤ p.1 ∧ p.1 ≤ r-1 ∧ p.2=1-r := by
    constructor
    · intro hp
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hp
      have := mem_Icc.mp hx
      simpa
    · rintro ⟨h₁,h₂,h₃⟩
      exact mem_image.mpr ⟨p.1, mem_Icc.mpr ⟨h₁,h₂⟩, Prod.ext rfl h₃.symm⟩
  have hsub : D ⊆ strip r := by
    intro p hp
    rw [hD] at hp
    rw [mem_strip]
    unfold z
    omega
  have hDcard : (D.card : ℤ) = r := by
    dsimp [D]
    rw [card_image_of_injOn (fun a _ b _ h => congrArg Prod.fst h),
      Int.card_Icc_of_le 0 (r-1) (by omega)]
    omega
  have hcard : (strip r \ D).card = m := by
    have hs := strip_card_int r (by omega)
    have hds := card_le_card hsub
    rw [card_sdiff_of_subset hsub]
    omega
  have dropped {p q : Point} (hp : p ∈ strip r) (hq : q ∈ strip r)
      (he : p-q = constructionV r) : p ∈ D := by
    have he₁ := congrArg Prod.fst he
    have he₂ := congrArg Prod.snd he
    change p.1-q.1 = r-1 at he₁
    change p.2-q.2 = 1-2*r at he₂
    rw [mem_strip] at hp hq
    rw [hD]
    unfold z at hp hq
    omega
  have hinj : Set.InjOn f ↑(strip r \ D) := by
    intro p hp q hq he
    have hpS := (mem_sdiff.mp hp).1
    have hqS := (mem_sdiff.mp hq).1
    have hk : InKernel (3*r^2-r) (3*r+1) (p-q) := by
      have hw : f (p-q) = 0 := by rw [map_sub, he, sub_self]
      have hw' := (project_kernel m (3*r+1) (p-q)).mp hw
      rwa [hmInt] at hw'
    have hb := (mem_strip r p).mp hpS
    have hb' := (mem_strip r q).mp hqS
    unfold z at hb hb'
    have hxy := construction_short_kernel r hr (p-q) hk
      (abs_le.mpr (by change -(2*r-1)≤p.1-q.1 ∧ p.1-q.1≤2*r-1; omega))
      (abs_le.mpr (by change -(2*r-1)≤p.2-q.2 ∧ p.2-q.2≤2*r-1; omega))
      (abs_le.mpr (by change -(2*r-1)≤(p.1-q.1)+(p.2-q.2) ∧
        (p.1-q.1)+(p.2-q.2)≤2*r-1; omega))
    rcases hxy with hzero|hpos|hneg
    · exact sub_eq_zero.mp hzero
    · exact False.elim ((mem_sdiff.mp hp).2 (dropped hpS hqS hpos))
    · have hn : q-p = constructionV r := by rw [← neg_sub, hneg, neg_neg]
      exact False.elim ((mem_sdiff.mp hq).2 (dropped hqS hpS hn))
  have hImage : ((strip r \ D).image f).card = Fintype.card (ZMod m) := by
    rw [card_image_of_injOn hinj, hcard, ZMod.card]
  have hu : (strip r \ D).image f = univ :=
    eq_of_subset_of_card_le (subset_univ _) (by simpa only [card_univ] using hImage.ge)
  intro a
  have ha : a ∈ (strip r \ D).image f := by rw [hu]; exact mem_univ _
  obtain ⟨p, hp, rfl⟩ := mem_image.mp ha
  exact ⟨p, (mem_sdiff.mp hp).1, rfl⟩

end OMA.S_oeis_a371396

namespace OMA.S_oeis_a371396

def residue (m : ℕ) (d : ℤ) (p : ℤ × ℤ) : ZMod m := (p.1 + d * p.2 : ℤ)

def OddStrip (r : ℕ) (p : ℤ × ℤ) : Prop :=
  1-(r:ℤ) ≤ p.1 ∧ p.1 ≤ r ∧ 1-(r:ℤ) ≤ p.2 ∧ p.2 ≤ r ∧
  1-(r:ℤ) ≤ 1-p.1-p.2 ∧ 1-p.1-p.2 ≤ r

def EvenStrip (r : ℕ) (p : ℤ × ℤ) : Prop :=
  -(r:ℤ) ≤ p.1 ∧ p.1 ≤ r ∧ -(r:ℤ) ≤ p.2 ∧ p.2 ≤ r ∧
  -(r:ℤ) ≤ -p.1-p.2 ∧ -p.1-p.2 ≤ r

def choiceUnit (i j : Fin 3) : ℕ := if i = j then 1 else 0

def voltage (m : ℕ) (d : ℤ) (p : Fin 3 → ℤ) : ZMod m :=
  ∑ i, (p i : ZMod m) * step m d i

theorem voltage_eq (m : ℕ) (d : ℤ) (p : Fin 3 → ℤ) :
    voltage m d p = residue m d (p 0, p 1) := by
  simp [voltage, residue, Fin.sum_univ_three, step] <;> ring

theorem voltage_add (m : ℕ) (d : ℤ) (p q : Fin 3 → ℤ) :
    voltage m d (fun i => p i + q i) = voltage m d p + voltage m d q := by
  simp [voltage, add_mul, Finset.sum_add_distrib]

theorem voltage_sub (m : ℕ) (d : ℤ) (p q : Fin 3 → ℤ) :
    voltage m d (fun i => p i - q i) = voltage m d p - voltage m d q := by
  simp [voltage, sub_mul, Finset.sum_sub_distrib]

theorem sum_choiceUnit (i : Fin 3) : ∑ j, choiceUnit i j = 1 := by
  fin_cases i <;> decide

theorem voltage_choiceUnit (m : ℕ) (d : ℤ) (i : Fin 3) :
    voltage m d (fun j => (choiceUnit i j : ℤ)) = step m d i := by
  fin_cases i <;> simp [voltage, choiceUnit, Fin.sum_univ_three]

private def bitValue (b : Bool) : ℤ := if b then 1 else 0

theorem walk_counts {m : ℕ} {d : ℤ} {u v : RingVertex m} (w : (RingGraph m d).Walk u v) :
    ∃ f g : Fin 3 → ℕ,
      (∑ i, f i) + (∑ i, g i) = w.length ∧
      ((∑ i, f i : ℕ) : ℤ) - ((∑ i, g i : ℕ) : ℤ) = bitValue v.1 - bitValue u.1 ∧
      v.2 = u.2 + voltage m d (fun i => (f i : ℤ) - (g i : ℤ)) := by
  induction w with
  | nil => exact ⟨0, 0, by simp [bitValue, voltage]⟩
  | @cons u v t h w ih =>
      obtain ⟨f,g,hlen,hbal,ht⟩ := ih
      obtain ⟨b,x⟩ := u
      obtain ⟨c,y⟩ := v
      cases b <;> cases c
      · exact False.elim h
      · obtain ⟨i,hi⟩ := h
        refine ⟨(fun j => f j + choiceUnit i j), g, ?_, ?_, ?_⟩
        · change (∑ j, (f j + choiceUnit i j)) + (∑ j, g j) = w.length + 1
          simp only [Finset.sum_add_distrib, sum_choiceUnit]
          omega
        · simp [Finset.sum_add_distrib, sum_choiceUnit, Nat.cast_add, bitValue] at hbal ⊢
          omega
        · change y = x + step m d i at hi
          change t.2 = y + voltage m d (fun j => (f j : ℤ) - (g j : ℤ)) at ht
          rw [ht, hi]
          have hF : (fun j => ((f j + choiceUnit i j : ℕ) : ℤ) - (g j : ℤ)) =
              fun j => ((f j : ℤ) - (g j : ℤ)) + (choiceUnit i j : ℤ) := by
            funext j; push_cast; ring
          rw [hF, voltage_add, voltage_choiceUnit]
          dsimp
          ring
      · obtain ⟨i,hi⟩ := h
        refine ⟨f, (fun j => g j + choiceUnit i j), ?_, ?_, ?_⟩
        · change (∑ j, f j) + (∑ j, (g j + choiceUnit i j)) = w.length + 1
          simp only [Finset.sum_add_distrib, sum_choiceUnit]
          omega
        · simp [Finset.sum_add_distrib, sum_choiceUnit, Nat.cast_add, bitValue] at hbal ⊢
          omega
        · change x = y + step m d i at hi
          change t.2 = y + voltage m d (fun j => (f j : ℤ) - (g j : ℤ)) at ht
          rw [ht, hi]
          have hF : (fun j => (f j : ℤ) - ((g j + choiceUnit i j : ℕ) : ℤ)) =
              fun j => ((f j : ℤ) - (g j : ℤ)) - (choiceUnit i j : ℤ) := by
            funext j; push_cast; ring
          rw [hF, voltage_sub m d (fun j => (f j : ℤ) - (g j : ℤ)), voltage_choiceUnit]
          dsimp
          ring
      · exact False.elim h

def choiceList (f : Fin 3 → ℕ) : List (Fin 3) :=
  List.replicate (f 0) 0 ++ List.replicate (f 1) 1 ++ List.replicate (f 2) 2

@[simp] theorem length_choiceList (f : Fin 3 → ℕ) : (choiceList f).length = ∑ i, f i := by
  simp [choiceList, Fin.sum_univ_three, add_assoc]

def listVoltage (m : ℕ) (d : ℤ) (l : List (Fin 3)) : ZMod m := (l.map (step m d)).sum

@[simp] theorem listVoltage_choiceList (m : ℕ) (d : ℤ) (f : Fin 3 → ℕ) :
    listVoltage m d (choiceList f) = voltage m d (fun i => (f i : ℤ)) := by
  simp [listVoltage, choiceList, voltage, Fin.sum_univ_three, List.sum_replicate, nsmul_eq_mul, add_assoc]

@[simp] theorem listVoltage_cons (m : ℕ) (d : ℤ) (i : Fin 3) (l : List (Fin 3)) :
    listVoltage m d (i :: l) = step m d i + listVoltage m d l := rfl

theorem advance {m : ℕ} {d : ℤ} (x : ZMod m) (i : Fin 3) :
    (RingGraph m d).Adj (false,x) (true,x+step m d i) := ⟨i,rfl⟩

theorem retreat {m : ℕ} {d : ℤ} (x : ZMod m) (i : Fin 3) :
    (RingGraph m d).Adj (true,x) (false,x-step m d i) := ⟨i, (sub_add_cancel x _).symm⟩

theorem evenChoiceWalk {m : ℕ} {d : ℤ} (f g : List (Fin 3)) (h : f.length = g.length) (a : ZMod m) :
    ∃ w : (RingGraph m d).Walk (false,a) (false,a+listVoltage m d f-listVoltage m d g),
      w.length = f.length + g.length := by
  induction f generalizing g a with
  | nil =>
      cases g with
      | nil =>
          simpa [listVoltage] using (show ∃ w : (RingGraph m d).Walk (false,a) (false,a), w.length = 0 from
            ⟨SimpleGraph.Walk.nil,rfl⟩)
      | cons _ _ => simp at h
  | cons i f ih =>
      cases g with
      | nil => simp at h
      | cons j g =>
          have hfg : f.length = g.length := by simpa using h
          obtain ⟨w,hlen⟩ := ih g hfg (a+step m d i-step m d j)
          have ht : (false,(a+step m d i-step m d j)+listVoltage m d f-listVoltage m d g) =
              (false,a+listVoltage m d (i::f)-listVoltage m d (j::g)) := by
            simp only [listVoltage_cons, Prod.mk.injEq, true_and]
            abel
          rw [← ht]
          refine ⟨.cons (advance a i) (.cons (retreat (a+step m d i) j) w), ?_⟩
          simp [hlen] <;> omega

theorem oddChoiceWalk {m : ℕ} {d : ℤ} (f g : List (Fin 3)) (h : f.length = g.length + 1) (a : ZMod m) :
    ∃ w : (RingGraph m d).Walk (false,a) (true,a+listVoltage m d f-listVoltage m d g),
      w.length = f.length + g.length := by
  cases f with
  | nil => simp at h
  | cons i f =>
      have hfg : f.length = g.length := by simpa using h
      obtain ⟨w,hlen⟩ := evenChoiceWalk f g hfg a (d := d)
      let x := a+listVoltage m d f-listVoltage m d g
      have ht : (true,x+step m d i) = (true,a+listVoltage m d (i::f)-listVoltage m d g) := by
        simp only [x, listVoltage_cons, Prod.mk.injEq, true_and]
        abel
      rw [← ht]
      refine ⟨w.append (advance x i).toWalk, ?_⟩
      simp [hlen] <;> omega

private theorem sum_int_diffs (f g : Fin 3 → ℕ) :
    (∑ i, ((f i : ℤ) - (g i : ℤ))) = ((∑ i, f i : ℕ) : ℤ) - ((∑ i, g i : ℕ) : ℤ) := by
  simp only [Finset.sum_sub_distrib, Nat.cast_sum]

private theorem choice_le_total (f : Fin 3 → ℕ) (i : Fin 3) : f i ≤ ∑ j, f j :=
  Finset.single_le_sum (fun j _ => Nat.zero_le (f j)) (Finset.mem_univ i)

private def coord (s : ℕ) (p : ℤ × ℤ) : Fin 3 → ℤ := ![p.1, p.2, (s:ℤ)-p.1-p.2]

private theorem coord_sum (s : ℕ) (p : ℤ × ℤ) : ∑ i, coord s p i = (s:ℤ) := by
  simp [coord, Fin.sum_univ_three] <;> omega

private theorem coord_odd_bounds {r : ℕ} {p : ℤ × ℤ} (h : OddStrip r p) (i : Fin 3) :
    1-(r:ℤ) ≤ coord 1 p i ∧ coord 1 p i ≤ r := by
  unfold OddStrip at h
  fin_cases i
  · simpa [coord] using (show 1-(r:ℤ) ≤ p.1 ∧ p.1 ≤ r from ⟨h.1,h.2.1⟩)
  · simpa [coord] using (show 1-(r:ℤ) ≤ p.2 ∧ p.2 ≤ r from ⟨h.2.2.1,h.2.2.2.1⟩)
  · simpa [coord] using h.2.2.2.2

private theorem coord_even_bounds {r : ℕ} {p : ℤ × ℤ} (h : EvenStrip r p) (i : Fin 3) :
    0-(r:ℤ) ≤ coord 0 p i ∧ coord 0 p i ≤ r := by
  unfold EvenStrip at h
  fin_cases i
  · simpa [coord] using (show -(r:ℤ) ≤ p.1 ∧ p.1 ≤ r from ⟨h.1,h.2.1⟩)
  · simpa [coord] using (show -(r:ℤ) ≤ p.2 ∧ p.2 ≤ r from ⟨h.2.2.1,h.2.2.2.1⟩)
  · simpa [coord] using h.2.2.2.2

private theorem choose_counts {s r : ℕ} (hs : s ≤ r) (p : Fin 3 → ℤ)
    (hsum : ∑ i, p i = (s:ℤ)) (hb : ∀ i, (s:ℤ)-(r:ℤ) ≤ p i ∧ p i ≤ r) :
    ∃ f g : Fin 3 → ℕ,
      (∑ i, f i) = (∑ i, g i) + s ∧ (∑ i, f i) ≤ r ∧
      (fun i => (f i : ℤ) - (g i : ℤ)) = p := by
  let f : Fin 3 → ℕ := fun i => (p i).toNat
  let g : Fin 3 → ℕ := fun i => (-p i).toNat
  have hd : (fun i => (f i : ℤ) - (g i : ℤ)) = p := by
    funext i
    dsimp [f,g]
    omega
  have hbal := sum_int_diffs f g
  rw [hd,hsum] at hbal
  refine ⟨f,g,by omega, ?_, hd⟩
  have h0 := hb 0
  have h1 := hb 1
  have h2 := hb 2
  simp only [Fin.sum_univ_three, f] at hsum ⊢
  by_cases h0' : 0 ≤ p 0 <;> by_cases h1' : 0 ≤ p 1 <;> by_cases h2' : 0 ≤ p 2 <;> omega

theorem oddWalk_iff {r m : ℕ} {d : ℤ} (hr : 1 ≤ r) (z : ZMod m) :
    (∃ w : (RingGraph m d).Walk (false,0) (true,z), w.length ≤ 2*r-1) ↔
      ∃ p : ℤ × ℤ, OddStrip r p ∧ residue m d p = z := by
  constructor
  · rintro ⟨w,hw⟩
    obtain ⟨f,g,hlen,hbal,hz⟩ := walk_counts w
    change ((∑ i, f i : ℕ) : ℤ) - ((∑ i, g i : ℕ) : ℤ) = 1 at hbal
    have hf : (∑ i, f i) ≤ r := by omega
    have hg : (∑ i, g i) < r := by omega
    let p : Fin 3 → ℤ := fun i => (f i : ℤ)-(g i : ℤ)
    have hb (i : Fin 3) : 1-(r:ℤ) ≤ p i ∧ p i ≤ r := by
      have hf' := choice_le_total f i
      have hg' := choice_le_total g i
      dsimp [p]
      omega
    have hp : ∑ i, p i = (1:ℤ) := (sum_int_diffs f g).trans hbal
    rw [Fin.sum_univ_three] at hp
    refine ⟨(p 0,p 1), ⟨(hb 0).1,(hb 0).2,(hb 1).1,(hb 1).2,?_,?_⟩, ?_⟩
    · have hh := (hb 2).1
      change 1-(r:ℤ) ≤ 1-p 0-p 1
      omega
    · have hh := (hb 2).2
      change 1-p 0-p 1 ≤ (r:ℤ)
      omega
    · change z = 0 + voltage m d p at hz
      simpa only [zero_add, voltage_eq] using hz.symm
  · rintro ⟨p,hp,rfl⟩
    obtain ⟨f,g,hbal,hf,hd⟩ := choose_counts hr (coord 1 p) (coord_sum 1 p) (coord_odd_bounds hp)
    have hlist : (choiceList f).length = (choiceList g).length + 1 := by simpa using hbal
    have hwalk := oddChoiceWalk (choiceList f) (choiceList g) hlist (0 : ZMod m) (d:=d)
    have hv : (0:ZMod m)+listVoltage m d (choiceList f)-listVoltage m d (choiceList g) = residue m d p := by
      simp only [zero_add, listVoltage_choiceList]
      rw [← voltage_sub, hd, voltage_eq] <;> simp [coord]
    rw [hv] at hwalk
    obtain ⟨w,hw⟩ := hwalk
    refine ⟨w, ?_⟩
    rw [length_choiceList, length_choiceList] at hw
    omega

theorem evenWalk_iff {r m : ℕ} {d : ℤ} (z : ZMod m) :
    (∃ w : (RingGraph m d).Walk (false,0) (false,z), w.length ≤ 2*r) ↔
      ∃ p : ℤ × ℤ, EvenStrip r p ∧ residue m d p = z := by
  constructor
  · rintro ⟨w,hw⟩
    obtain ⟨f,g,hlen,hbal,hz⟩ := walk_counts w
    change ((∑ i, f i : ℕ) : ℤ) - ((∑ i, g i : ℕ) : ℤ) = 0 at hbal
    have hf : (∑ i, f i) ≤ r := by omega
    have hg : (∑ i, g i) ≤ r := by omega
    let p : Fin 3 → ℤ := fun i => (f i : ℤ)-(g i : ℤ)
    have hb (i : Fin 3) : -(r:ℤ) ≤ p i ∧ p i ≤ r := by
      have hf' := choice_le_total f i
      have hg' := choice_le_total g i
      dsimp [p]
      omega
    have hp : ∑ i, p i = (0:ℤ) := by
      rw [sum_int_diffs]
      omega
    rw [Fin.sum_univ_three] at hp
    refine ⟨(p 0,p 1), ⟨(hb 0).1,(hb 0).2,(hb 1).1,(hb 1).2,?_,?_⟩, ?_⟩
    · have hh := (hb 2).1
      change -(r:ℤ) ≤ -p 0-p 1
      omega
    · have hh := (hb 2).2
      change -p 0-p 1 ≤ (r:ℤ)
      omega
    · change z = 0 + voltage m d p at hz
      simpa only [zero_add, voltage_eq] using hz.symm
  · rintro ⟨p,hp,rfl⟩
    obtain ⟨f,g,hbal,hf,hd⟩ := choose_counts (Nat.zero_le _) (coord 0 p) (coord_sum 0 p)
      (coord_even_bounds hp)
    have hlist : (choiceList f).length = (choiceList g).length := by simpa using hbal
    have hwalk := evenChoiceWalk (choiceList f) (choiceList g) hlist (0 : ZMod m) (d:=d)
    have hv : (0:ZMod m)+listVoltage m d (choiceList f)-listVoltage m d (choiceList g) = residue m d p := by
      simp only [zero_add, listVoltage_choiceList]
      rw [← voltage_sub, hd, voltage_eq] <;> simp [coord]
    rw [hv] at hwalk
    obtain ⟨w,hw⟩ := hwalk
    refine ⟨w, ?_⟩
    rw [length_choiceList, length_choiceList] at hw
    omega

def shiftHom (m : ℕ) (d : ℤ) (a : ZMod m) : RingGraph m d →g RingGraph m d where
  toFun u := (u.1,u.2+a)
  map_rel' := by
    rintro ⟨b,x⟩ ⟨c,y⟩ h
    cases b <;> cases c
    · exact False.elim h
    · obtain ⟨i, hi⟩ := h
      exact ⟨i, by rw [show y=x+step m d i from hi]; dsimp; ring⟩
    · obtain ⟨i, hi⟩ := h
      exact ⟨i, by rw [show x=y+step m d i from hi]; dsimp; ring⟩
    · exact False.elim h

def flipHom (m : ℕ) (d : ℤ) : RingGraph m d →g RingGraph m d where
  toFun u := (!u.1,-u.2)
  map_rel' := by
    rintro ⟨b,x⟩ ⟨c,y⟩ h
    cases b <;> cases c
    · exact False.elim h
    · obtain ⟨i, hi⟩ := h
      exact ⟨i, by rw [show y=x+step m d i from hi]; dsimp; ring⟩
    · obtain ⟨i, hi⟩ := h
      exact ⟨i, by rw [show x=y+step m d i from hi]; dsimp; ring⟩
    · exact False.elim h

private theorem exists_walk_le_ediam {m L : ℕ} {d : ℤ}
    (h : (RingGraph m d).ediam ≤ (L : ℕ∞)) (u v : RingVertex m) :
    ∃ w : (RingGraph m d).Walk u v, w.length ≤ L := by
  have hd := (SimpleGraph.ediam_le_iff.mp h) u v
  have hne : (RingGraph m d).edist u v ≠ ⊤ := by
    exact ne_of_lt (lt_of_le_of_lt hd (ENat.natCast_lt_top _))
  obtain ⟨w, hw⟩ := (SimpleGraph.reachable_of_edist_ne_top hne).exists_walk_length_eq_edist
  exact ⟨w, by exact_mod_cast hw.trans_le hd⟩

theorem ediam_le_iff_cover {m r : ℕ} {d : ℤ} (hr : 1 ≤ r) :
    (RingGraph m d).ediam ≤ ((2*r : ℕ) : ℕ∞) ↔
      ∀ z : ZMod m, ∃ p : ℤ × ℤ, OddStrip r p ∧ residue m d p = z := by
  constructor
  · intro h z
    obtain ⟨w, hw⟩ := exists_walk_le_ediam h (false,0) (true,z)
    obtain ⟨f,g,hlen,hbal,_⟩ := walk_counts w
    change ((∑ i, f i : ℕ) : ℤ) - ((∑ i, g i : ℕ) : ℤ) = 1 at hbal
    exact (oddWalk_iff hr z).mp ⟨w, by omega⟩
  · intro h
    have origin (v : RingVertex m) : ∃ w : (RingGraph m d).Walk (false,0) v, w.length ≤ 2*r := by
      obtain ⟨b,z⟩ := v
      obtain ⟨w,hw⟩ := (oddWalk_iff hr z).mpr (h z)
      cases b
      · have hzero : (RingGraph m d).Adj (true,z) (false,z) := ⟨2, by simp [step]⟩
        refine ⟨w.append hzero.toWalk, ?_⟩
        simp only [SimpleGraph.Walk.length_append, SimpleGraph.Adj.length_toWalk]
        omega
      · exact ⟨w, by omega⟩
    apply SimpleGraph.ediam_le_of_edist_le
    rintro ⟨b,x⟩ ⟨c,y⟩
    cases b
    · obtain ⟨w,hw⟩ := origin (c,y-x)
      have hmap := (w.map (shiftHom m d x)).edist_le
      have hs : shiftHom m d x (false,0) = (false,x) := by simp [shiftHom]
      have ht : shiftHom m d x (c,y-x) = (c,y) := by simp [shiftHom]
      rw [SimpleGraph.Walk.length_map, hs, ht] at hmap
      exact hmap.trans (by exact_mod_cast hw)
    · obtain ⟨w,hw⟩ := origin (!c,x-y)
      have hmap := ((w.map (flipHom m d)).map (shiftHom m d x)).edist_le
      have hs : shiftHom m d x (flipHom m d (false,0)) = (true,x) := by simp [shiftHom, flipHom]
      have ht : shiftHom m d x (flipHom m d (!c,x-y)) = (c,y) := by simp [shiftHom, flipHom]
      rw [SimpleGraph.Walk.length_map, SimpleGraph.Walk.length_map, hs, ht] at hmap
      exact hmap.trans (by exact_mod_cast hw)

/-- If the diameter is below `2r`, the even ball of radius `2r-2` covers its side. -/
theorem evenCover_of_ediam_lt {m r : ℕ} {d : ℤ} (hr : 1 ≤ r)
    (h : (RingGraph m d).ediam < ((2*r : ℕ) : ℕ∞)) :
    ∀ z : ZMod m, ∃ p : ℤ × ℤ, EvenStrip (r-1) p ∧ residue m d p = z := by
  intro z
  have hlt := (SimpleGraph.edist_le_ediam (G := RingGraph m d) (u := (false,0)) (v := (false,z))).trans_lt h
  have hd : (RingGraph m d).edist (false,0) (false,z) ≠ ⊤ := by
    exact ne_of_lt (hlt.trans (ENat.natCast_lt_top _))
  obtain ⟨p, hp⟩ := (SimpleGraph.reachable_of_edist_ne_top hd).exists_walk_length_eq_edist
  have hp' : p.length < 2*r := by exact_mod_cast hp.trans_lt hlt
  obtain ⟨f,g,hlen,hbal,_⟩ := walk_counts p
  change ((∑ i, f i : ℕ) : ℤ) - ((∑ i, g i : ℕ) : ℤ) = 0 at hbal
  exact (evenWalk_iff (r:=r-1) z).mp ⟨p, by omega⟩

end OMA.S_oeis_a371396

namespace OMA.S_oeis_a371396

open Finset
open scoped Classical

theorem ring_order_upper {r m : ℕ} [NeZero m] (d : ℤ) (hr : 2 ≤ r)
    (hdiam : (RingGraph m d).ediam ≤ ((2*r : ℕ) : ℕ∞)) :
    (m : ℤ) ≤ 3*(r : ℤ)^2-r := by
  apply cyclic_cover_upper m d r (by exact_mod_cast hr)
  intro a
  obtain ⟨p, hp, he⟩ := (ediam_le_iff_cover (by omega : 1 ≤ r)).mp hdiam a
  exact ⟨p, (mem_strip _ _).mpr hp, he⟩

private noncomputable def topX (R : ℤ) : Finset Point :=
  (Icc (1-R) 0).image (fun y => (R,y))

private noncomputable def topY (R : ℤ) : Finset Point :=
  (Icc (1-R) 0).image (fun x => (x,R))

private theorem exclude_smaller_diameter (r : ℕ) (hr : 2 ≤ r) (m : ℕ)
    [NeZero m] (hm : (m : ℤ) = 3*(r : ℤ)^2-r) (d : ℤ) :
    ¬ (RingGraph m d).ediam < ((2*r : ℕ) : ℕ∞) := by
  intro hlt
  let R : ℤ := r
  have hR : 2 ≤ R := by dsimp [R]; omega
  let D := topX R ∪ topY R
  have hsub : D ⊆ strip R := by
    intro p hp
    rcases mem_union.mp hp with h | h
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp h
      rw [mem_Icc] at hy
      apply (mem_strip _ _).mpr
      dsimp [z]
      omega
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      rw [mem_Icc] at hx
      apply (mem_strip _ _).mpr
      dsimp [z]
      omega
  have hdis : Disjoint (topX R) (topY R) := by
    rw [disjoint_left]
    intro p hx hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,he⟩ := mem_image.mp hy
    have h := congrArg Prod.snd he
    change R=a at h
    rw [mem_Icc] at ha
    omega
  have hDx : ((topX R).card : ℤ) = R := by
    unfold topX
    rw [card_image_of_injOn (fun a _ b _ h => congrArg Prod.snd h),
      Int.card_Icc_of_le (1-R) 0 (by omega)]
    omega
  have hDy : ((topY R).card : ℤ) = R := by
    unfold topY
    rw [card_image_of_injOn (fun a _ b _ h => congrArg Prod.fst h),
      Int.card_Icc_of_le (1-R) 0 (by omega)]
    omega
  have hDc : (D.card : ℤ) = 2*R := by
    dsimp [D]
    rw [card_union_of_disjoint hdis, Nat.cast_add, hDx, hDy]
    ring
  have hcardS := strip_card_int R (by omega)
  have hltCover := evenCover_of_ediam_lt (by omega : 1≤r) hlt
  have hcover : Covers (strip R \ D) (project m d) := by
    intro a
    obtain ⟨p, hp, he⟩ := hltCover a
    have hrsub : (↑(r-1) : ℤ) = R-1 := by rw [Nat.cast_sub (by omega)]; rfl
    simp only [EvenStrip, hrsub] at hp
    refine ⟨p, mem_sdiff.mpr ⟨?_,?_⟩, he⟩
    · apply (mem_strip _ _).mpr
      unfold z
      omega
    · intro hd
      rcases mem_union.mp hd with h | h
      · obtain ⟨x,_,rfl⟩ := mem_image.mp h
        omega
      · obtain ⟨x,_,rfl⟩ := mem_image.mp h
        omega
  have hc := remove_redundant (strip R \ D) ∅ (project m d) hcover
    (empty_subset _) (by simp)
  rw [card_sdiff_of_subset hsub, card_empty, add_zero, ZMod.card] at hc
  have hDle := card_le_card hsub
  change (m : ℤ) = 3*R^2-R at hm
  omega

theorem exact_optimal_ring (r : ℕ) (hr : 2 ≤ r) :
    (RingGraph (3*r^2-r) (3*(r : ℤ)+1)).ediam = ((2*r : ℕ) : ℕ∞) := by
  let R : ℤ := r
  have hR : 2 ≤ R := by dsimp [R]; omega
  have hpos : (0 : ℤ) < 3*R^2-R := by nlinarith [sq_nonneg (R-1)]
  have hmInt : ((3*r^2-r : ℕ) : ℤ) = 3*R^2-R := by
    have hsub : r ≤ 3*r^2 := by
      apply Int.ofNat_le.mp
      push_cast
      change R ≤ 3*R^2
      omega
    rw [Nat.cast_sub hsub]
    push_cast
    rfl
  have : NeZero (3*r^2-r) := ⟨by
    intro he
    rw [he, Nat.cast_zero] at hmInt
    omega⟩
  have hmNat : (3*R^2-R).toNat = 3*r^2-r := by rw [← hmInt, Int.toNat_natCast]
  have hcov := construction_covers R hR
  rw [hmNat] at hcov
  have hdiam : (RingGraph (3*r^2-r) (3*(r : ℤ)+1)).ediam ≤ ((2*r : ℕ) : ℕ∞) := by
    apply (ediam_le_iff_cover (by omega : 1≤r)).mpr
    intro a
    obtain ⟨p,hp,he⟩ := hcov a
    exact ⟨p,(mem_strip _ _).mp hp,he⟩
  exact le_antisymm hdiam (not_lt.mp (exclude_smaller_diameter r hr _ hmInt _))

theorem even_order_maximum (r : ℕ) (hr : 2 ≤ r) :
    IsGreatest (ordersAtDiameter (2*r)) (6*r^2-2*r) := by
  have hr' : (2 : ℤ) ≤ r := by exact_mod_cast hr
  have hpos : (r : ℤ) < 3*(r : ℤ)^2 := by
    nlinarith [sq_nonneg ((r : ℤ)-1)]
  have hsub : r < 3*r^2 := by exact_mod_cast hpos
  have hsize : 2*(3*r^2-r) = 6*r^2-2*r := by
    rw [Nat.mul_sub_left_distrib, ← Nat.mul_assoc]
  constructor
  · exact ⟨3*r^2-r,3*(r : ℤ)+1, Nat.sub_pos_of_lt hsub,hsize.symm,exact_optimal_ring r hr⟩
  · rintro n ⟨m,d,hm,rfl,he⟩
    have : NeZero m := ⟨hm.ne'⟩
    have hu := ring_order_upper d hr he.le
    have hcast : ((3*r^2-r : ℕ) : ℤ) = 3*(r : ℤ)^2-r := by
      rw [Nat.cast_sub hsub.le]
      push_cast
      rfl
    have hu' : m ≤ 3*r^2-r := by exact_mod_cast (hu.trans_eq hcast.symm)
    exact (Nat.mul_le_mul_left 2 hu').trans_eq hsize


end OMA.S_oeis_a371396

theorem OMA.solution : type_of% @OMA.S_oeis_a371396.main :=
  OMA.S_oeis_a371396.even_order_maximum
