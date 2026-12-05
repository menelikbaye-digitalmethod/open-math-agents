import OMAStatements.S_arxiv_2512_22696

open OMA.S_arxiv_2512_22696

namespace OMA
namespace TriTiling

noncomputable section

/- A finite subdivision records the closed pieces and the open interiors. -/
structure Region where
  closed : Point → Prop
  inside : Point → Prop

def Triangle.region (T : Triangle) : Region := ⟨T.closed, T.inside⟩

structure Subdivision (R : Region) (ι : Type) where
  piece : ι → Region
  cover : ∀ p, R.closed p ↔ ∃ i, (piece i).closed p
  inside : ∀ i p, (piece i).inside p → R.inside p
  unique : ∀ i j p, (piece i).inside p → (piece j).inside p → i = j

structure Tiles (R : Region) (ι : Type) where
  tile : ι → Triangle
  iso : ∀ i, (tile i).IsTile 32 45 67
  subd : Subdivision R ι
  pieces : subd.piece = fun i => Triangle.region (tile i)

def combine {R : Region} {ι : Type} {κ : ι → Type}
    (S : Subdivision R ι) (T : ∀ i, Tiles (S.piece i) (κ i)) :
    Tiles R (Sigma κ) where
  tile it := (T it.1).tile it.2
  iso it := (T it.1).iso it.2
  subd := {
    piece := fun it => (T it.1).subd.piece it.2
    cover := by
      intro p
      rw [S.cover]
      constructor
      · rintro ⟨i, hi⟩
        obtain ⟨j, hj⟩ := ((T i).subd.cover p).mp hi
        exact ⟨⟨i, j⟩, hj⟩
      · rintro ⟨⟨i, j⟩, hj⟩
        exact ⟨i, ((T i).subd.cover p).mpr ⟨j, hj⟩⟩
    inside := fun it p hp => S.inside it.1 p ((T it.1).subd.inside it.2 p hp)
    unique := by
      rintro ⟨i, a⟩ ⟨j, b⟩ p ha hb
      have hij := S.unique i j p ((T i).subd.inside a p ha) ((T j).subd.inside b p hb)
      subst j
      exact congrArg (Sigma.mk i) ((T i).subd.unique a b p ha hb) }
  pieces := by
    funext it
    change (T it.1).subd.piece it.2 = _
    rw [(T it.1).pieces]

def triRegion (x y k : ℝ) (up : Bool) : Region :=
  if up then
    ⟨fun p => x ≤ p.1 ∧ y ≤ p.2 ∧ p.1 + p.2 ≤ x + y + k,
     fun p => x < p.1 ∧ y < p.2 ∧ p.1 + p.2 < x + y + k⟩
  else
    ⟨fun p => p.1 ≤ x ∧ p.2 ≤ y ∧ x+y-k ≤ p.1+p.2,
     fun p => p.1 < x ∧ p.2 < y ∧ x+y-k < p.1+p.2⟩

def unitTri (x y : ℝ) (up : Bool) : Triangle :=
  if up then ⟨(x,y), (1,0), (0,1)⟩ else ⟨(x,y),(-1,0),(0,-1)⟩

theorem unitTri_region (x y : ℝ) (b : Bool) :
    Triangle.region (unitTri x y b) = triRegion x y 1 b := by
  cases b <;>
    simp only [Triangle.region, unitTri, triRegion, Bool.false_eq_true, ↓reduceIte] <;>
    congr 1 <;> funext p <;> apply propext <;>
    simp only [Triangle.closed, Triangle.inside, Triangle.at, Prod.mk.injEq] <;>
    constructor
  all_goals
    first
    | rintro ⟨s,t,hs,ht,hst,hstp⟩
      obtain ⟨hx,hy⟩ := Prod.mk.inj hstp
      simp at hx hy
      exact ⟨by linarith, by linarith, by linarith⟩
    | rintro ⟨hx,hy,hxy⟩
      first
      | refine ⟨p.1-x,p.2-y,by linarith,by linarith,by linarith,?_⟩
        ext <;> simp <;> ring
      | refine ⟨x-p.1,y-p.2,by linarith,by linarith,by linarith,?_⟩
        ext <;> simp <;> ring

abbrev Grid (k : ℕ) :=
  {z : Fin k × Fin k × Bool // z.1.val + z.2.1.val + (if z.2.2 then 1 else 2) ≤ k}

def gridTri {k : ℕ} (i : Grid k) : Triangle :=
  if i.val.2.2 then unitTri i.val.1.val i.val.2.1.val true
  else unitTri (i.val.1.val+1) (i.val.2.1.val+1) false

def grid (k : ℕ) (hk : 0 < k) : Subdivision (triRegion 0 0 k true) (Grid k) where
  piece i := Triangle.region (gridTri i)
  cover := by
    rintro ⟨x,y⟩
    simp only [triRegion, ↓reduceIte, gridTri, apply_ite (Triangle.region), unitTri_region]
    constructor
    · rintro ⟨hx,hy,hxy⟩
      by_cases ex : x = k
      · have ey : y = 0 := by linarith
        have hk' : k - 1 < k := by omega
        refine ⟨⟨(⟨k-1,hk'⟩,⟨0,hk⟩,true), by simp; omega⟩, ?_⟩
        simp [triRegion, ex, ey, Nat.cast_sub (by omega : 1 ≤ k)]
      by_cases ey : y = k
      · have ex' : x = 0 := by linarith
        have hk' : k - 1 < k := by omega
        refine ⟨⟨(⟨0,hk⟩,⟨k-1,hk'⟩,true), by simp; omega⟩, ?_⟩
        simp [triRegion, ex', ey, Nat.cast_sub (by omega : 1 ≤ k)]
      let a : ℕ := ⌊x⌋₊
      let b : ℕ := ⌊y⌋₊
      have ax : (a : ℝ) ≤ x := Nat.floor_le hx
      have xa : x < (a : ℝ) + 1 := Nat.lt_floor_add_one x
      have by' : (b : ℝ) ≤ y := Nat.floor_le hy
      have yb : y < (b : ℝ) + 1 := Nat.lt_floor_add_one y
      have ak : a < k := by exact_mod_cast (show (a : ℝ) < k by grind)
      have bk : b < k := by exact_mod_cast (show (b : ℝ) < k by grind)
      by_cases hab : a + b = k
      · have hc : (a : ℝ) + b = k := by exact_mod_cast hab
        have hx' : x = a := by linarith
        have hy' : y = b := by linarith
        have ha : 0 < a := by omega
        refine ⟨⟨(⟨a-1,by omega⟩,⟨b,bk⟩,true), by simp; omega⟩, ?_⟩
        simp [triRegion, hx', hy', Nat.cast_sub (by omega : 1 ≤ a)] <;> linarith
      by_cases hdown : (a : ℝ)+b+1 < x+y
      · have hh : a+b+2 ≤ k := by exact_mod_cast (show (a : ℝ)+b+2 ≤ k by
          have aux : a + b + 1 < k := by exact_mod_cast (show (a : ℝ)+b+1 < k by linarith)
          exact_mod_cast (show a+b+2 ≤ k by omega))
        refine ⟨⟨(⟨a,ak⟩,⟨b,bk⟩,false), by simpa using hh⟩, ?_⟩
        simp [triRegion]
        exact ⟨xa.le,yb.le,by linarith⟩
      · have hh : a+b+1 ≤ k := by
          have aux : a+b ≤ k := by exact_mod_cast (show (a : ℝ)+b ≤ k by linarith)
          omega
        refine ⟨⟨(⟨a,ak⟩,⟨b,bk⟩,true), by simpa using hh⟩, ?_⟩
        simpa [triRegion] using And.intro ax (And.intro by' (le_of_not_gt hdown))
    · rintro ⟨⟨⟨a,b,d⟩,hab⟩,h⟩
      cases d <;> simp [triRegion] at hab h
      · have hh : (a.val : ℝ)+b.val+2 ≤ k := by exact_mod_cast hab
        grind
      · have hh : (a.val : ℝ)+b.val+1 ≤ k := by exact_mod_cast hab
        grind
  inside := by
    rintro ⟨⟨a,b,d⟩,hab⟩ ⟨x,y⟩ h
    cases d <;> simp [triRegion, gridTri, unitTri_region] at hab h ⊢
    · have hh : (a.val : ℝ)+b.val+2 ≤ k := by exact_mod_cast hab
      grind
    · have hh : (a.val : ℝ)+b.val+1 ≤ k := by exact_mod_cast hab
      grind
  unique := by
    rintro ⟨⟨a,b,d⟩,hab⟩ ⟨⟨a',b',d'⟩,hab'⟩ ⟨x,y⟩ h h'
    have strip (i : Fin k) (j : Fin k) (bit : Bool)
        (hi : (Triangle.region (if bit then unitTri i.val j.val true
          else unitTri (i.val+1) (j.val+1) false)).inside (x,y)) :
        (i.val : ℝ) < x ∧ x < i.val+1 ∧ (j.val : ℝ) < y ∧ y < j.val+1 := by
      cases bit <;> simp [unitTri_region, triRegion] at hi <;> grind
    have ha := (strip a b d h)
    have ha' := (strip a' b' d' h')
    have aa : a = a' := by
      apply Fin.ext
      by_contra hn
      rcases lt_or_gt_of_ne hn with hn | hn
      · have hle : (a.val : ℝ)+1 ≤ a'.val := by exact_mod_cast hn
        linarith
      · have hle : (a'.val : ℝ)+1 ≤ a.val := by exact_mod_cast hn
        linarith
    have bb : b = b' := by
      apply Fin.ext
      by_contra hn
      rcases lt_or_gt_of_ne hn with hn | hn
      · have hle : (b.val : ℝ)+1 ≤ b'.val := by exact_mod_cast hn
        linarith
      · have hle : (b'.val : ℝ)+1 ≤ b.val := by exact_mod_cast hn
        linarith
    subst a' b'
    cases d <;> cases d' <;> simp [gridTri, unitTri_region, triRegion] at h h' ⊢ <;> grind

def _root_.OMA.S_arxiv_2512_22696.Triangle.det (T : Triangle) : ℝ :=
  T.u.1 * T.v.2 - T.u.2 * T.v.1

def _root_.OMA.S_arxiv_2512_22696.Triangle.coords (T : Triangle) (p : Point) : Point :=
  (((p.1 - T.o.1) * T.v.2 - (p.2 - T.o.2) * T.v.1) / T.det,
   (T.u.1 * (p.2 - T.o.2) - T.u.2 * (p.1 - T.o.1)) / T.det)

theorem at_coords (T : Triangle) (p : Point) (h : T.det ≠ 0) :
    T.at (T.coords p).1 (T.coords p).2 = p := by
  apply Prod.ext <;> simp only [Triangle.at, Triangle.coords] <;>
    field_simp <;> unfold Triangle.det <;> ring

theorem coords_at (T : Triangle) (s t : ℝ) (h : T.det ≠ 0) :
    T.coords (T.at s t) = (s,t) := by
  apply Prod.ext <;> simp only [Triangle.at, Triangle.coords] <;>
    field_simp <;> unfold Triangle.det <;> ring

theorem triangleCoords (T : Triangle) (h : T.det ≠ 0) :
    Triangle.region T =
      ⟨fun p => 0 ≤ (T.coords p).1 ∧ 0 ≤ (T.coords p).2 ∧
          (T.coords p).1 + (T.coords p).2 ≤ 1,
       fun p => 0 < (T.coords p).1 ∧ 0 < (T.coords p).2 ∧
          (T.coords p).1 + (T.coords p).2 < 1⟩ := by
  unfold Triangle.region
  congr 1 <;> funext p <;> apply propext <;> constructor
  all_goals
    first
    | rintro ⟨s,t,hs,ht,hst,rfl⟩
      simpa only [coords_at T s t h] using And.intro hs (And.intro ht hst)
    | rintro ⟨hs,ht,hst⟩
      exact ⟨_,_,hs,ht,hst,at_coords T p h⟩

def lin (B : Triangle) (p : Point) : Point :=
  (p.1 * B.u.1 + p.2 * B.v.1, p.1 * B.u.2 + p.2 * B.v.2)

def mapTriangle (B T : Triangle) : Triangle :=
  ⟨B.at T.o.1 T.o.2, lin B T.u, lin B T.v⟩

def mapRegion (B : Triangle) (R : Region) : Region :=
  ⟨fun p => ∃ q, B.at q.1 q.2 = p ∧ R.closed q,
   fun p => ∃ q, B.at q.1 q.2 = p ∧ R.inside q⟩

theorem map_at (B T : Triangle) (s t : ℝ) :
    (mapTriangle B T).at s t = B.at (T.at s t).1 (T.at s t).2 := by
  apply Prod.ext <;> simp only [mapTriangle, Triangle.at, lin] <;> ring

theorem map_region (B T : Triangle) :
    Triangle.region (mapTriangle B T) = mapRegion B (Triangle.region T) := by
  simp only [mapRegion, Triangle.region, Triangle.closed, Triangle.inside, map_at]
  congr 1
  all_goals
    funext p
    apply propext
    constructor
    · rintro ⟨s,t,hs,ht,hst,h⟩
      rw [map_at] at h
      exact ⟨_,h,s,t,hs,ht,hst,rfl⟩
    · rintro ⟨q,h,hq⟩
      obtain ⟨s,t,hs,ht,hst,heq⟩ := hq
      exact ⟨s,t,hs,ht,hst,by rw [map_at, heq]; exact h⟩

def mapSub {R : Region} {ι : Type} (B : Triangle) (h : B.det ≠ 0) (S : Subdivision R ι) :
    Subdivision (mapRegion B R) ι where
  piece i := mapRegion B (S.piece i)
  cover := by
    intro p
    constructor
    · rintro ⟨q,hq,hR⟩
      obtain ⟨i,hi⟩ := (S.cover q).mp hR
      exact ⟨i,q,hq,hi⟩
    · rintro ⟨i,q,hq,hi⟩
      exact ⟨q,hq,(S.cover q).mpr ⟨i,hi⟩⟩
  inside := by
    rintro i p ⟨q,hq,hi⟩
    exact ⟨q,hq,S.inside i q hi⟩
  unique := by
    rintro i j p ⟨q,hq,hi⟩ ⟨r,hr,hj⟩
    have heq : q = r := by
      have hqr := congrArg B.coords (hq.trans hr.symm)
      simpa [coords_at B _ _ h] using hqr
    subst r
    exact S.unique i j q hi hj

def mapTiles {R : Region} {ι : Type} (B : Triangle) (h : B.det ≠ 0) (S : Tiles R ι)
    (hiso : ∀ i, (mapTriangle B (S.tile i)).IsTile 32 45 67) :
    Tiles (mapRegion B R) ι where
  tile i := mapTriangle B (S.tile i)
  iso := hiso
  subd := mapSub B h S.subd
  pieces := by
    funext i
    change mapRegion B (S.subd.piece i) = _
    rw [S.pieces, map_region]

theorem equiRegion (k : ℝ) (hk : 0 < k) :
    Triangle.region (equilateral k) = triRegion 0 0 k true := by
  rw [triangleCoords (equilateral k) (by simp [Triangle.det, equilateral, hk.ne'])]
  simp only [Triangle.coords, Triangle.det, equilateral, triRegion, ↓reduceIte]
  congr 1 <;> funext p <;> apply propext
  all_goals
    have he (x : ℝ) : x * k / (k*k) = x / k := by field_simp
    simp only [mul_comm k p.2, he, ← add_div, div_le_iff₀ hk, div_lt_iff₀ hk,
      le_div_iff₀ hk, lt_div_iff₀ hk, zero_mul, mul_zero, one_mul, zero_add, sub_zero]

def dilatedGrid (k : ℕ) (hk : 0 < k) (B : Triangle) (hd : B.det ≠ 0)
    (ha : lengthSq B.u = 1024) (hb : lengthSq B.v = 2025)
    (hc : lengthSq (B.u.1-B.v.1,B.u.2-B.v.2) = 4489) :
    Tiles (Triangle.region (mapTriangle B (equilateral k))) (Grid k) := by
  rw [map_region, equiRegion _ (by exact_mod_cast hk)]
  refine ⟨fun i => mapTriangle B (gridTri i), ?_, mapSub B hd (grid k hk), ?_⟩
  · rintro ⟨⟨i,j,b⟩,h⟩
    cases b
    · change (mapTriangle B (unitTri (i.val+1) (j.val+1) false)).IsTile _ _ _
      simp only [unitTri, Bool.false_eq_true, ↓reduceIte, mapTriangle, lin, Triangle.IsTile]
      constructor
      · convert ha using 1 <;> norm_num [lengthSq] <;> ring
      constructor
      · convert hb using 1 <;> norm_num [lengthSq] <;> ring
      · convert hc using 1 <;> norm_num [lengthSq] <;> ring
    · change (mapTriangle B (unitTri i.val j.val true)).IsTile _ _ _
      simpa [unitTri, mapTriangle, lin, Triangle.IsTile, show (32:ℝ)^2=1024 by norm_num,
        show (45:ℝ)^2=2025 by norm_num, show (67:ℝ)^2=4489 by norm_num]
        using And.intro ha (And.intro hb hc)
  · funext i
    exact (map_region B (gridTri i)).symm

def trap (x h : ℝ) : Region :=
  ⟨fun p => 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 ≤ h ∧ p.1+p.2 ≤ x+h,
   fun p => 0 < p.1 ∧ 0 < p.2 ∧ p.2 < h ∧ p.1+p.2 < x+h⟩

def box (x y w h : ℝ) : Region :=
  ⟨fun p => x ≤ p.1 ∧ p.1 ≤ x+w ∧ y ≤ p.2 ∧ p.2 ≤ y+h,
   fun p => x < p.1 ∧ p.1 < x+w ∧ y < p.2 ∧ p.2 < y+h⟩

def basicMap (i : Fin 3) : Triangle :=
  if i = 0 then ⟨(0,1440),(32,0),(0,-45)⟩
  else if i = 1 then ⟨(3049,1440),(32,-32),(-45,0)⟩
  else ⟨(1024,1440),(-1024/67,-1440/67),(3465/67,-1440/67)⟩

def basicScale (i : Fin 3) : ℕ := if i = 0 then 32 else if i = 1 then 45 else 67

def basicTri (i : Fin 3) : Triangle :=
  mapTriangle (basicMap i) (equilateral (basicScale i))

theorem basic_det (i : Fin 3) : (basicTri i).det ≠ 0 := by
  fin_cases i <;> norm_num [Triangle.det, basicTri, basicMap, basicScale, mapTriangle,
    equilateral, lin, Triangle.at, Matrix.cons_val_zero, Matrix.cons_val_one]

def basicPartition : Subdivision (trap 3049 1440) (Fin 3) where
  piece i := Triangle.region (basicTri i)
  cover := by
    rintro ⟨x,y⟩
    norm_num [trap] at *
    constructor
    · intro ⟨hx,hy,hY,hxy⟩
      by_cases hl : 1440*x ≤ 1024*y
      · refine ⟨0,?_⟩
        rw [triangleCoords _ (basic_det 0)]
        norm_num [Triangle.coords, Triangle.det, basicTri, basicMap, basicScale,
          mapTriangle, equilateral, lin, Triangle.at, Fin.ext_iff]
        exact ⟨by linarith, by linarith, by linarith⟩
      by_cases hr : 1440*(4489-x) ≤ 3465*y
      · refine ⟨1,?_⟩
        rw [triangleCoords _ (basic_det 1)]
        norm_num [Triangle.coords, Triangle.det, basicTri, basicMap, basicScale,
          mapTriangle, equilateral, lin, Triangle.at, Fin.ext_iff]
        exact ⟨by linarith, by linarith, by linarith⟩
      · refine ⟨2,?_⟩
        rw [triangleCoords _ (basic_det 2)]
        norm_num [Triangle.coords, Triangle.det, basicTri, basicMap, basicScale,
          mapTriangle, equilateral, lin, Triangle.at, Fin.ext_iff]
        exact ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨i, h⟩
      rw [triangleCoords _ (basic_det i)] at h
      fin_cases i <;>
        norm_num [Triangle.coords, Triangle.det, basicTri, basicMap, basicScale,
          mapTriangle, equilateral, lin, Triangle.at, Fin.ext_iff] at h <;>
        obtain ⟨h1,h2,h3⟩ := h <;>
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  inside := by
    rintro i ⟨x,y⟩ h
    norm_num [trap] at *
    rw [triangleCoords _ (basic_det i)] at h
    fin_cases i <;>
      norm_num [Triangle.coords, Triangle.det, basicTri, basicMap, basicScale,
        mapTriangle, equilateral, lin, Triangle.at, Fin.ext_iff] at h <;>
      obtain ⟨h1,h2,h3⟩ := h <;>
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  unique := by
    rintro i j ⟨x,y⟩ hi hj
    rw [triangleCoords _ (basic_det i)] at hi
    rw [triangleCoords _ (basic_det j)] at hj
    fin_cases i <;> fin_cases j <;> first | rfl |
      (exfalso
       norm_num [Triangle.coords, Triangle.det, basicTri, basicMap, basicScale,
         mapTriangle, equilateral, lin, Triangle.at, Fin.ext_iff] at hi hj
       obtain ⟨hi1,hi2,hi3⟩ := hi
       obtain ⟨hj1,hj2,hj3⟩ := hj
       linarith)

def basicTiles : Tiles (trap 3049 1440) (Σ i : Fin 3, Grid (basicScale i)) :=
  combine basicPartition (fun i => dilatedGrid _ (by fin_cases i <;> decide) (basicMap i)
    (by fin_cases i <;> norm_num [basicMap, Triangle.det])
    (by fin_cases i <;> norm_num [basicMap, lengthSq])
    (by fin_cases i <;> norm_num [basicMap, lengthSq])
    (by fin_cases i <;> norm_num [basicMap, lengthSq]))

theorem cell_interval (x w : ℝ) (n : ℕ) (hn : 0 < n) (hw : 0 < w)
    (hx : 0 ≤ x) (hX : x ≤ n*w) :
    ∃ i : Fin n, (i.val : ℝ)*w ≤ x ∧ x ≤ (i.val+1)*w := by
  by_cases e : x = n*w
  · refine ⟨⟨n-1,by omega⟩,?_⟩
    simp only [e, Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
    constructor
    · gcongr
      linarith
    · ring_nf
      rfl
  · let m := ⌊x/w⌋₊
    have hx' : 0 ≤ x/w := div_nonneg hx hw.le
    have hm : (m : ℝ) ≤ x/w := Nat.floor_le hx'
    have hM : x/w < (m : ℝ)+1 := Nat.lt_floor_add_one _
    have hmn : m < n := by
      exact_mod_cast (show (m : ℝ) < n from hm.trans_lt ((div_lt_iff₀ hw).mpr (lt_of_le_of_ne hX e)))
    exact ⟨⟨m,hmn⟩,(le_div_iff₀ hw).mp hm, ((div_lt_iff₀ hw).mp hM).le⟩

theorem cell_unique (x w : ℝ) (hw : 0 < w) (i j : ℕ)
    (h1 : i*w < x) (h2 : x < (i+1)*w) (h3 : j*w < x) (h4 : x < (j+1)*w) :
    i = j := by
  by_contra h
  rcases lt_or_gt_of_ne h with h | h
  · have h' : (i : ℝ)+1 ≤ j := by exact_mod_cast h
    have hh := (mul_le_mul_of_nonneg_right h' hw.le)
    linarith
  · have h' : (j : ℝ)+1 ≤ i := by exact_mod_cast h
    have hh := (mul_le_mul_of_nonneg_right h' hw.le)
    linarith

def boxes (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (w h : ℝ)
    (hw : 0 < w) (hh : 0 < h) : Subdivision (box 0 0 (m*w) (n*h)) (Fin m × Fin n) where
  piece i := box (i.1.val*w) (i.2.val*h) w h
  cover := by
    rintro ⟨x,y⟩
    simp only [box, zero_add]
    constructor
    · rintro ⟨hx,hX,hy,hY⟩
      obtain ⟨i,hi,hI⟩ := cell_interval x w m hm hw hx hX
      obtain ⟨j,hj,hJ⟩ := cell_interval y h n hn hh hy hY
      exact ⟨(i,j),hi,by linarith,hj,by linarith⟩
    · rintro ⟨⟨i,j⟩,hi,hI,hj,hJ⟩
      have ix : (i.val : ℝ)+1 ≤ m := by exact_mod_cast i.isLt
      have jy : (j.val : ℝ)+1 ≤ n := by exact_mod_cast j.isLt
      exact ⟨(mul_nonneg (by positivity) hw.le).trans hi,
        hI.trans (by linear_combination mul_le_mul_of_nonneg_right ix hw.le),
        (mul_nonneg (by positivity) hh.le).trans hj,
        hJ.trans (by linear_combination mul_le_mul_of_nonneg_right jy hh.le)⟩
  inside := by
    rintro ⟨i,j⟩ ⟨x,y⟩ ⟨hi,hI,hj,hJ⟩
    have ix : (i.val : ℝ)+1 ≤ m := by exact_mod_cast i.isLt
    have jy : (j.val : ℝ)+1 ≤ n := by exact_mod_cast j.isLt
    exact ⟨(mul_nonneg (by positivity) hw.le).trans_lt hi,
      hI.trans_le (by linear_combination mul_le_mul_of_nonneg_right ix hw.le),
      (mul_nonneg (by positivity) hh.le).trans_lt hj,
      hJ.trans_le (by linear_combination mul_le_mul_of_nonneg_right jy hh.le)⟩
  unique := by
    rintro ⟨i,j⟩ ⟨i',j'⟩ ⟨x,y⟩ ⟨hi,hI,hj,hJ⟩ ⟨hi',hI',hj',hJ'⟩
    exact Prod.ext
      (Fin.ext (cell_unique x w hw _ _ hi (by linarith) hi' (by linarith)))
      (Fin.ext (cell_unique y h hh _ _ hj (by linarith) hj' (by linarith)))

def blockTile (x y : ℝ) (vertical upper : Bool) : Triangle :=
  match vertical, upper with
  | false, false => ⟨(x,y+45),(32,0),(0,-45)⟩
  | false, true => ⟨(x+32,y),(-32,0),(0,45)⟩
  | true, false => ⟨(x+45,y), (0,32),(-45,0)⟩
  | true, true => ⟨(x,y+32),(0,-32),(45,0)⟩

def blockTiles (x y : ℝ) (d : Bool) :
    Tiles (box x y (if d then 45 else 32) (if d then 32 else 45)) Bool where
  tile b := blockTile x y d b
  iso := by
    intro b
    cases d <;> cases b <;> norm_num [blockTile, Triangle.IsTile, lengthSq]
  subd := {
    piece := fun b => Triangle.region (blockTile x y d b)
    cover := by
      rintro ⟨u,v⟩
      have det (b : Bool) : (blockTile x y d b).det ≠ 0 := by
        cases d <;> cases b <;> norm_num [blockTile, Triangle.det]
      simp only [triangleCoords _ (det _)]
      cases d <;>
        simp only [box, Bool.false_eq_true, ↓reduceIte, Bool.exists_bool, blockTile,
          Triangle.coords, Triangle.det] <;>
        norm_num <;>
        constructor
      all_goals
        first
        | rintro ⟨h1,h2,h3,h4⟩
          first
          | by_cases h : (u-x)/32 ≤ (v-y)/45
            · exact Or.inl ⟨by linarith,by linarith,by linarith⟩
            · exact Or.inr ⟨by linarith,by linarith,by linarith⟩
          | by_cases h : (u-x)/45 ≤ (v-y)/32
            · exact Or.inr ⟨by linarith,by linarith,by linarith⟩
            · exact Or.inl ⟨by linarith,by linarith,by linarith⟩
        | intro h
          rcases h with ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩ <;>
            exact ⟨by linarith,by linarith,by linarith,by linarith⟩
    inside := by
      rintro b ⟨u,v⟩ hb
      rw [triangleCoords _ (by cases d <;> cases b <;> norm_num [blockTile, Triangle.det])] at hb
      cases d <;> cases b <;> norm_num [box, blockTile, Triangle.coords, Triangle.det] at hb ⊢ <;>
        obtain ⟨h1,h2,h3⟩ := hb <;> exact ⟨by linarith,by linarith,by linarith,by linarith⟩
    unique := by
      rintro b b' ⟨u,v⟩ h h'
      rw [triangleCoords _ (by cases d <;> cases b <;> norm_num [blockTile,Triangle.det])] at h
      rw [triangleCoords _ (by cases d <;> cases b' <;> norm_num [blockTile,Triangle.det])] at h'
      cases d <;> cases b <;> cases b' <;> first | rfl |
        (exfalso
         norm_num [blockTile, Triangle.coords, Triangle.det] at h h'
         obtain ⟨h1,h2,h3⟩ := h
         obtain ⟨h1',h2',h3'⟩ := h'
         linarith) }
  pieces := rfl

theorem mapRegion_coords (B : Triangle) (h : B.det ≠ 0) (R : Region) :
    mapRegion B R =
      ⟨fun p => R.closed (B.coords p), fun p => R.inside (B.coords p)⟩ := by
  unfold mapRegion
  congr 1
  all_goals
    funext p
    apply propext
    constructor
    · rintro ⟨q,hq,hr⟩
      have he : q = B.coords p := by
        rw [← hq, coords_at B _ _ h]
      rwa [← he]
    · intro hp
      exact ⟨_,at_coords B p h,hp⟩

def shift (x y : ℝ) : Triangle := ⟨(x,y),(1,0),(0,1)⟩

theorem shift_det (x y : ℝ) : (shift x y).det ≠ 0 := by
  norm_num [shift, Triangle.det]

theorem shift_region (x y : ℝ) (R : Region) :
    mapRegion (shift x y) R =
      ⟨fun p => R.closed (p.1-x,p.2-y), fun p => R.inside (p.1-x,p.2-y)⟩ := by
  rw [mapRegion_coords _ (shift_det x y)]
  simp [shift, Triangle.coords, Triangle.det]

def shiftTiles {R : Region} {ι : Type} (x y : ℝ) (S : Tiles R ι) :
    Tiles (mapRegion (shift x y) R) ι :=
  mapTiles _ (shift_det x y) S (by
    intro i
    simpa [mapTriangle, shift, lin, Triangle.IsTile] using S.iso i)

def splitBox (w w' h : ℝ) (hw : 0 ≤ w) (hw' : 0 ≤ w') :
    Subdivision (box 0 0 (w+w') h) Bool where
  piece b := if b then mapRegion (shift w 0) (box 0 0 w' h) else box 0 0 w h
  cover := by
    rintro ⟨x,y⟩
    simp only [Bool.exists_bool, Bool.false_eq_true, ↓reduceIte, shift_region, box, zero_add,
      sub_zero]
    constructor
    · rintro ⟨h1,h2,h3,h4⟩
      by_cases hh : x ≤ w
      · exact Or.inl ⟨h1,hh,h3,h4⟩
      · exact Or.inr ⟨by linarith,by linarith,h3,h4⟩
    · rintro (⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩) <;>
        exact ⟨by linarith,by linarith,h3,h4⟩
  inside := by
    rintro b ⟨x,y⟩ hb
    cases b <;> simp [shift_region, box] at hb ⊢ <;>
      obtain ⟨h1,h2,h3,h4⟩ := hb <;> exact ⟨by linarith,by linarith,h3,h4⟩
  unique := by
    rintro b b' ⟨x,y⟩ h h'
    cases b <;> cases b' <;> first | rfl |
      (exfalso; simp [shift_region, box] at h h'; linarith [h.1,h.2.1,h'.1,h'.2.1])

def baseBox (d : Bool) (m : ℕ) (hm : 0 < m) :
    Tiles (box 0 0 (m*(if d then 45 else 32)) 1440)
      (Σ _ : Fin m × Fin (if d then 45 else 32), Bool) := by
  cases d
  · change Tiles (box 0 0 (m*32) 1440) (Σ _ : Fin m × Fin 32, Bool)
    let S := boxes m 32 hm (by decide) 32 45 (by norm_num) (by norm_num)
    have T := combine (κ := fun _ => Bool) S (fun i => by
      change Tiles (box (i.1.val*32) (i.2.val*45) 32 45) Bool
      exact blockTiles _ _ false)
    norm_num at T
    exact T
  · change Tiles (box 0 0 (m*45) 1440) (Σ _ : Fin m × Fin 45, Bool)
    let S := boxes m 45 hm (by decide) 45 32 (by norm_num) (by norm_num)
    have T := combine (κ := fun _ => Bool) S (fun i => by
      change Tiles (box (i.1.val*45) (i.2.val*32) 45 32) Bool
      exact blockTiles _ _ true)
    norm_num at T
    exact T

abbrev RectIndex (m : ℕ) :=
  Σ b : Bool, Σ _ : Fin (if b then 19 else m) × Fin (if b then 45 else 32), Bool

def rectTiles (m : ℕ) (hm : 0 < m) :
    Tiles (box 0 0 (m*32+19*45) 1440) (RectIndex m) :=
  combine (splitBox (m*32) (19*45) 1440 (by positivity) (by norm_num)) (by
    intro b
    cases b
    · exact baseBox false m hm
    · exact shiftTiles (m*32) 0 (baseBox true 19 (by decide)))

def splitTrap (w : ℝ) (hw : 0 ≤ w) :
    Subdivision (trap (3049+w) 1440) Bool where
  piece b := if b then mapRegion (shift w 0) (trap 3049 1440) else box 0 0 w 1440
  cover := by
    rintro ⟨x,y⟩
    simp only [Bool.exists_bool, Bool.false_eq_true, ↓reduceIte, shift_region, box, trap,
      zero_add, sub_zero]
    constructor
    · rintro ⟨h1,h2,h3,h4⟩
      by_cases hh : x ≤ w
      · exact Or.inl ⟨h1,hh,h2,h3⟩
      · exact Or.inr ⟨by linarith,h2,h3,by linarith⟩
    · rintro (⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩) <;>
        exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  inside := by
    rintro b ⟨x,y⟩ hb
    cases b <;> simp [shift_region, box, trap] at hb ⊢ <;>
      obtain ⟨h1,h2,h3,h4⟩ := hb <;>
      exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  unique := by
    rintro b b' ⟨x,y⟩ h h'
    cases b <;> cases b' <;> first | rfl |
      (exfalso; simp [shift_region, box, trap] at h h'; linarith [h.1,h.2.1,h'.1,h'.2.1])

def mOf (i : Fin 3) : ℕ := 13+45*(2-i.val)

def stripBase (i : Fin 3) : Region :=
  trap (3049+((mOf i : ℝ)*32+19*45)) 1440

abbrev StripIndex (i : Fin 3) :=
  Σ b : Bool, if b then (Σ j : Fin 3, Grid (basicScale j)) else RectIndex (mOf i)

def stripTiles (i : Fin 3) : Tiles (stripBase i) (StripIndex i) :=
  combine (splitTrap ((mOf i : ℝ)*32+19*45) (by positivity)) (by
    intro b
    cases b
    · exact rectTiles (mOf i) (by unfold mOf; omega)
    · exact shiftTiles _ 0 basicTiles)

def stripPlacement (i : Fin 3) := shift 0 (i.val*1440)

def strips : Subdivision (trap 4320 4320) (Fin 3) where
  piece i := mapRegion (stripPlacement i) (stripBase i)
  cover := by
    rintro ⟨x,y⟩
    norm_num [trap]
    constructor
    · rintro ⟨hx,hy,hY,hxy⟩
      by_cases h0 : y ≤ 1440
      · refine ⟨0,?_⟩
        norm_num [stripPlacement, stripBase, shift_region, trap, mOf]
        exact ⟨hx,hy,h0,hxy⟩
      by_cases h1 : y ≤ 2880
      · refine ⟨1,?_⟩
        norm_num [stripPlacement, stripBase, shift_region, trap, mOf]
        exact ⟨hx,by linarith,by linarith,by linarith⟩
      · refine ⟨2,?_⟩
        norm_num [stripPlacement, stripBase, shift_region, trap, mOf]
        exact ⟨hx,by linarith,by linarith,by linarith⟩
    · rintro ⟨i,hi⟩
      fin_cases i <;> norm_num [stripPlacement, stripBase, shift_region, trap, mOf] at hi <;>
        obtain ⟨h1,h2,h3,h4⟩ := hi <;>
        exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  inside := by
    rintro i ⟨x,y⟩ h
    fin_cases i <;> norm_num [stripPlacement, stripBase, shift_region, trap, mOf] at h ⊢ <;>
      obtain ⟨h1,h2,h3,h4⟩ := h <;> exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  unique := by
    rintro i j ⟨x,y⟩ hi hj
    fin_cases i <;> fin_cases j <;> first | rfl |
      (exfalso
       norm_num [stripPlacement, stripBase, shift_region, trap, mOf] at hi hj
       obtain ⟨_,hi2,hi3,_⟩ := hi
       obtain ⟨_,hj2,hj3,_⟩ := hj
       linarith)

instance (i : Fin 3) (b : Bool) :
    Fintype (if b then (Σ j : Fin 3, Grid (basicScale j)) else RectIndex (mOf i)) := by
  cases b <;> dsimp <;> infer_instance

abbrev TrapIndex := Σ i : Fin 3, StripIndex i

def trapTiles : Tiles (trap 4320 4320) TrapIndex :=
  combine strips (fun i => shiftTiles 0 (i.val*1440) (stripTiles i))

def outerPlacement (i : Fin 3) : Triangle :=
  if i = 0 then shift 4320 0
  else if i = 1 then ⟨(8640,4320),(-1,1),(-1,0)⟩
  else ⟨(0,8640),(0,-1),(1,-1)⟩

theorem outer_det (i : Fin 3) : (outerPlacement i).det ≠ 0 := by
  fin_cases i <;> norm_num [outerPlacement, shift, Triangle.det]

theorem outer_iso (i : Fin 3) (T : Triangle) (h : T.IsTile 32 45 67) :
    (mapTriangle (outerPlacement i) T).IsTile 32 45 67 := by
  fin_cases i <;> simp [outerPlacement, mapTriangle, shift, lin, Triangle.IsTile] at h ⊢
  all_goals
    obtain ⟨h1,h2,h3⟩ := h
    unfold lengthSq at *
    constructor
    · linear_combination h1
    constructor
    · linear_combination h2
    · linear_combination h3

def outer : Subdivision (triRegion 0 0 12960 true) (Fin 3) where
  piece i := mapRegion (outerPlacement i) (trap 4320 4320)
  cover := by
    rintro ⟨x,y⟩
    norm_num [triRegion]
    constructor
    · rintro ⟨hx,hy,hxy⟩
      by_cases h0 : 4320 ≤ x ∧ y ≤ 4320
      · refine ⟨0,?_⟩
        rw [mapRegion_coords _ (outer_det 0)]
        norm_num [outerPlacement, shift, Triangle.det, Triangle.coords, trap, Fin.ext_iff]
        exact ⟨by linarith [h0.1],hy,h0.2,by linarith⟩
      by_cases h1 : 4320 ≤ y ∧ 8640 ≤ x+y
      · refine ⟨1,?_⟩
        rw [mapRegion_coords _ (outer_det 1)]
        norm_num [outerPlacement, shift, Triangle.det, Triangle.coords, trap, Fin.ext_iff]
        exact ⟨by linarith [h1.1],by linarith,by linarith [h1.2],by linarith⟩
      · refine ⟨2,?_⟩
        rw [mapRegion_coords _ (outer_det 2)]
        norm_num [outerPlacement, shift, Triangle.det, Triangle.coords, trap, Fin.ext_iff]
        push Not at h0 h1
        have hx' : x ≤ 4320 := by
          by_contra! hh
          have hy' := h0 hh.le
          linarith [h1 hy'.le]
        have hxy' : x+y ≤ 8640 := by
          by_cases hh : 4320 ≤ y
          · exact (h1 hh).le
          · linarith
        exact ⟨by linarith,hx, hx',by linarith⟩
    · rintro ⟨i,h⟩
      rw [mapRegion_coords _ (outer_det i)] at h
      fin_cases i <;>
        norm_num [outerPlacement, shift, Triangle.det, Triangle.coords, trap, Fin.ext_iff] at h <;>
        obtain ⟨h1,h2,h3,h4⟩ := h <;> exact ⟨by linarith,by linarith,by linarith⟩
  inside := by
    rintro i ⟨x,y⟩ h
    rw [mapRegion_coords _ (outer_det i)] at h
    fin_cases i <;>
      norm_num [outerPlacement, shift, Triangle.det, Triangle.coords, trap, triRegion] at h ⊢ <;>
      obtain ⟨h1,h2,h3,h4⟩ := h <;> exact ⟨by linarith,by linarith,by linarith⟩
  unique := by
    rintro i j ⟨x,y⟩ hi hj
    rw [mapRegion_coords _ (outer_det i)] at hi
    rw [mapRegion_coords _ (outer_det j)] at hj
    fin_cases i <;> fin_cases j <;> first | rfl |
      (exfalso
       norm_num [outerPlacement, shift, Triangle.det, Triangle.coords, trap, Fin.ext_iff] at hi hj
       obtain ⟨hi1,hi2,hi3,hi4⟩ := hi
       obtain ⟨hj1,hj2,hj3,hj4⟩ := hj
       linarith)

abbrev TileIndex := Σ _ : Fin 3, TrapIndex

def finalTiles : Tiles (triRegion 0 0 12960 true) TileIndex :=
  combine outer (fun i => mapTiles _ (outer_det i) trapTiles (fun j => outer_iso i _ (trapTiles.iso j)))

theorem gridCard (k : ℕ) : Fintype.card (Grid k) ≤ 2*k*k := by
  calc
    _ ≤ Fintype.card (Fin k × Fin k × Bool) := Fintype.card_subtype_le _
    _ = _ := by simp [Fintype.card_prod]; ring

theorem basicCard : Fintype.card (Σ j : Fin 3, Grid (basicScale j)) ≤ 15076 := by
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ i : Fin 3, 2 * basicScale i * basicScale i :=
      Finset.sum_le_sum (fun i _ => gridCard (basicScale i))
    _ = _ := by decide

theorem rectCard (m : ℕ) : Fintype.card (RectIndex m) = 64*m+1710 := by
  simp only [RectIndex, Fintype.card_sigma, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Finset.sum_const, Finset.card_univ,
    smul_eq_mul]
  ring

theorem stripCard (i : Fin 3) : Fintype.card (StripIndex i) ≤ 15076+64*mOf i+1710 := by
  let part (b : Bool) := if b then (Σ j : Fin 3, Grid (basicScale j)) else RectIndex (mOf i)
  have hf : Fintype.card (part false) = Fintype.card (RectIndex (mOf i)) :=
    Fintype.card_congr (show part false ≃ RectIndex (mOf i) from Equiv.refl _)
  have ht : Fintype.card (part true) = Fintype.card (Σ j : Fin 3, Grid (basicScale j)) :=
    Fintype.card_congr (show part true ≃ (Σ j : Fin 3, Grid (basicScale j)) from Equiv.refl _)
  rw [Fintype.card_sigma, Fintype.sum_bool, hf, ht, rectCard]
  linarith [basicCard]

theorem trapCard : Fintype.card TrapIndex ≤ 61494 := by
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ i : Fin 3, (15076 + 64*mOf i + 1710) := Finset.sum_le_sum (fun i _ => stripCard i)
    _ = _ := by norm_num [Fin.sum_univ_three, mOf]

theorem countBound : Fintype.card TileIndex ≤ 184482 := by
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _ : Fin 3, (61494 : ℕ) := Finset.sum_le_sum (fun _ _ => trapCard)
    _ = _ := by simp

theorem tiled : Tiled 32 45 67 (Fintype.card TileIndex) 12960 := by
  let e := (Fintype.equivFin TileIndex).symm
  refine ⟨fun i => finalTiles.tile (e i), fun i => finalTiles.iso (e i), ?_, ?_⟩
  · intro p
    change (Triangle.region (equilateral 12960)).closed p ↔ _
    rw [equiRegion _ (by norm_num), finalTiles.subd.cover, finalTiles.pieces]
    constructor
    · rintro ⟨i,hi⟩
      exact ⟨e.symm i, by simpa [Triangle.region] using hi⟩
    · rintro ⟨i,hi⟩
      exact ⟨e i, hi⟩
  · intro i j p hi hj
    apply e.injective
    apply finalTiles.subd.unique (e i) (e j) p <;>
      rw [finalTiles.pieces] <;> assumption

theorem angles : Incommensurable 32 45 67 := by
  rintro ⟨r,s,hr,hs⟩
  have hcos : Real.cos ((r : ℝ)*Real.pi) = (61/67 : ℝ) := by
    rw [← hr, Real.cos_arccos (by norm_num) (by norm_num)]
    norm_num
  have hn := niven (θ := (r : ℝ)*Real.pi) ⟨r,rfl⟩ ⟨61/67,by push_cast; exact hcos⟩
  rw [hcos] at hn
  norm_num at hn

end

end TriTiling
end OMA

open OMA.TriTiling in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2512_22696.main) := by
  intro h
  let N := Fintype.card TileIndex
  obtain ⟨m,hm,hn⟩ := (h 32 45 67 N (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) angles).mp
    ⟨12960,by norm_num,tiled⟩
  have hm' : 12 ≤ m := hm
  have hb : 12^2 ≤ m^2 := Nat.pow_le_pow_left hm' 2
  have hN : N ≤ 184482 := countBound
  omega

