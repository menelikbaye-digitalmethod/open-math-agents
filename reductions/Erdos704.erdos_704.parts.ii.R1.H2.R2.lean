import OMAReductions.R_Erdos704_erdos_704_parts_ii_R1
import Mathlib

/-!
# Bounded cubes for the exponential chromatic growth of Euclidean space

This reduction targets the logarithmic growth question in @Oceanswave’s
reduction #71066. The square-dimension reduction by @steven-khimba (#110809)
uses dimension interpolation. Here the comparisons keep the dimension fixed.

A phase cuts out one unit-wide strip per period along each coordinate. A block
of at most r coordinates cannot meet all r+1 bad phases. On the remaining
boxes the coordinate reduction is a translation on the endpoints of every
unit edge. Color by a phase for each block and the color in one bounded cube.
-/

namespace OMA.R_Erdos704_erdos_704_parts_ii_R1_H2_R2
open Erdos704 Filter
open scoped Topology

lemma safe_strip {r : ℕ} (a : ℝ) (c : Fin (r+1))
    (hne : ⌊a⌋ % ((r : ℤ)+1) ≠ (c.val : ℤ)) :
    ∃ b : ℤ, (c.val : ℝ) + b*((r:ℝ)+1) + 1 ≤ a ∧
      a < (c.val : ℝ) + (b+1)*((r:ℝ)+1) := by
  let T : ℤ := r+1
  let z : ℤ := ⌊a⌋ - c.val
  have hp : 0 < T := by dsimp [T]; omega
  have hc : (c.val : ℤ) < T := by dsimp [T]; exact_mod_cast c.isLt
  have hn : z % T ≠ 0 := by
    intro h
    apply hne
    have he : ⌊a⌋ % T = (c.val : ℤ) % T := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr h
    rwa [Int.emod_eq_of_lt (by positivity) hc] at he
  have hl := Int.emod_nonneg z (ne_of_gt hp)
  have hu := Int.emod_lt_of_pos z hp
  have he := Int.emod_add_mul_ediv z T
  let b := z / T
  have hlo : (c.val : ℤ) + b*T + 1 ≤ ⌊a⌋ := by
    dsimp [b]; rw [mul_comm (z/T) T]; dsimp [z] at *; omega
  have hhi : ⌊a⌋ + 1 ≤ (c.val : ℤ) + (b+1)*T := by
    dsimp [b]; rw [add_mul,one_mul,mul_comm (z/T) T]; dsimp [z] at *; omega
  refine ⟨b, le_trans ?_ (Int.floor_le a), lt_of_lt_of_le (Int.lt_floor_add_one a) ?_⟩
  · exact_mod_cast hlo
  · exact_mod_cast hhi

lemma same_strip {r : ℕ} {c x y : ℝ} {a b : ℤ}
    (hx : c + a*((r:ℝ)+1)+1 ≤ x ∧ x < c+(a+1)*((r:ℝ)+1))
    (hy : c + b*((r:ℝ)+1)+1 ≤ y ∧ y < c+(b+1)*((r:ℝ)+1))
    (hd : dist x y ≤ 1) : a=b := by
  rw [Real.dist_eq,abs_le] at hd
  have oneWay (u v : ℤ) (h : u < v) :
      ((u:ℝ)+1)*((r:ℝ)+1) ≤ (v:ℝ)*((r:ℝ)+1) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (show u+1≤v by omega)) (by positivity)
  rcases lt_trichotomy a b with h | h | h
  · linarith [oneWay a b h,hx.2,hy.1,hd.1]
  · exact h
  · linarith [oneWay b a h,hy.2,hx.1,hd.2]

lemma choose_phase {r : ℕ} (g : Fin r → Fin (r+1)) :
    ∃ c : Fin (r+1), ∀ j, g j ≠ c := by
  by_contra! h
  have hsur : Function.Surjective g := fun c => h c
  have := Fintype.card_le_of_surjective g hsur
  simp at this

/-- Any finite set of phase vectors that differs coordinatewise from each
residue vector gives a coloring of all of space. -/
theorem palette_extension {n r k : ℕ} {A : Type} [Fintype A]
    (shifts : A → Fin n → Fin (r+1))
    (cover : ∀ g : Fin n → Fin (r+1), ∃ a, ∀ i, g i ≠ shifts a i)
    (localColor : ((unitDistanceGraph n).induce
      {x | ∀ i, 0 ≤ x i ∧ x i < (r:ℝ)}).Colorable k) :
    (unitDistanceGraph n).Colorable (Fintype.card A*k) := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let S : Set E := {x | ∀ i, 0 ≤ x i ∧ x i < (r:ℝ)}
  let residue (a : ℝ) : Fin (r+1) := ⟨(⌊a⌋ % ((r:ℤ)+1)).toNat, by
    have hp : (0:ℤ) < (r:ℤ)+1 := by positivity
    have := Int.emod_lt_of_pos ⌊a⌋ hp
    omega⟩
  let phase (x : E) : A := (cover (fun i => residue (x i))).choose
  have good (x : E) (i : Fin n) : residue (x i) ≠ shifts (phase x) i :=
    (cover (fun j => residue (x j))).choose_spec i
  have strip (x : E) (i : Fin n) := safe_strip (x i) (shifts (phase x) i) (by
    intro he
    apply good x i
    apply Fin.ext
    change (⌊x i⌋ % ((r:ℤ)+1)).toNat = _
    rw [he]; simp)
  let cell (x : E) (i : Fin n) : ℤ := (strip x i).choose
  let center (x : E) : E := WithLp.toLp 2 fun i =>
    ((shifts (phase x) i).val : ℝ) + (cell x i : ℝ)*((r:ℝ)+1) + 1
  have bounds (x : E) (i : Fin n) :
      ((shifts (phase x) i).val : ℝ) + (cell x i : ℝ)*((r:ℝ)+1)+1 ≤ x i ∧
      x i < ((shifts (phase x) i).val : ℝ) + ((cell x i : ℝ)+1)*((r:ℝ)+1) :=
    (strip x i).choose_spec
  let fold (x : E) : S := ⟨x-center x, by
    intro i
    change 0 ≤ x i - (((shifts (phase x) i).val : ℝ) + (cell x i : ℝ)*((r:ℝ)+1)+1) ∧
      x i - (((shifts (phase x) i).val : ℝ) + (cell x i : ℝ)*((r:ℝ)+1)+1) < (r:ℝ)
    have h := bounds x i
    change _ + (cell x i : ℝ)*_ + 1 ≤ _ ∧ _ < _+((cell x i : ℝ)+1)*_ at h
    constructor <;> linarith [h.1,h.2]⟩
  let C := localColor.some
  let coloring : (unitDistanceGraph n).Coloring (A × Fin k) :=
    SimpleGraph.Coloring.mk (fun x => (phase x, C (fold x))) (by
      intro x y adj heq
      have hp := congrArg Prod.fst heq
      change phase x = phase y at hp
      have hc : center x = center y := by
        apply PiLp.ext
        intro i
        have hφ := congrArg (fun a => shifts a i) hp
        have hy := bounds y i
        rw [← hφ] at hy
        have hd := PiLp.dist_apply_le x y i
        change dist x y = 1 at adj
        rw [adj] at hd
        have hcell : cell x i = cell y i := same_strip (bounds x i) hy hd
        change ((shifts (phase x) i).val : ℝ) + (cell x i : ℝ)*_+1 = _
        simp [center,hφ,hcell]
      have hedge : ((unitDistanceGraph n).induce S).Adj (fold x) (fold y) := by
        change dist (x-center x) (y-center y) = 1
        rw [hc, dist_eq_norm, show x-center y - (y-center y) = x-y by abel, ← dist_eq_norm]; exact adj
      exact C.valid hedge (congrArg Prod.snd heq))
  simpa using coloring.colorable

/-- Localizing the color problem to a half-open cube costs at most r+1
palettes per coordinate block of size r. Both n and the side length can vary. -/
theorem block_extension {n r b k : ℕ} (hdim : n ≤ b*r)
    (localColor : ((unitDistanceGraph n).induce
      {x | ∀ i, 0 ≤ x i ∧ x i < (r:ℝ)}).Colorable k) :
    (unitDistanceGraph n).Colorable ((r+1)^b*k) := by
  classical
  let embed : Fin n ↪ Fin b × Fin r :=
    (Function.Embedding.nonempty_of_card_le (by simpa using hdim)).some
  let shifts (a : Fin b → Fin (r+1)) (i : Fin n) := a (embed i).1
  have cover (g : Fin n → Fin (r+1)) : ∃ a, ∀ i, g i ≠ shifts a i := by
    let tags := Function.extend embed g (fun _ => (0:Fin (r+1)))
    let a (l : Fin b) := (choose_phase (fun j => tags (l,j))).choose
    refine ⟨a,fun i => ?_⟩
    have hh := (choose_phase (fun j => tags ((embed i).1,j))).choose_spec (embed i).2
    simpa [a,shifts,tags,embed.injective.extend_apply] using hh
  simpa using palette_extension shifts cover localColor

/-- Each palette covers exactly r^n out of (r+1)^n residue vectors. -/
theorem cover_volume {n r : ℕ} {A : Type} [Fintype A]
    (shifts : A → Fin n → Fin (r+1))
    (cover : ∀ g : Fin n → Fin (r+1), ∃ a, ∀ i, g i ≠ shifts a i) :
    (r+1)^n ≤ Fintype.card A*r^n := by
  classical
  let ok (a : A) := Fintype.piFinset (fun i => Finset.univ.erase (shifts a i))
  have hw (a : A) : (ok a).card = r^n := by
    simp [ok,Fintype.card_piFinset]
  have hu : (Finset.univ : Finset (Fin n → Fin (r+1))) ⊆ Finset.univ.biUnion ok := by
    intro g _
    obtain ⟨a,ha⟩ := cover g
    refine Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ _,Fintype.mem_piFinset.mpr ?_⟩
    exact fun i => Finset.mem_erase.mpr ⟨ha i,Finset.mem_univ _⟩
  simpa [hw] using (Finset.card_le_card hu).trans (Finset.card_biUnion_le)

/-- In addition, n or fewer proposed phases can all be killed by a single
residue vector. In particular, the n+1 diagonal phases are optimal for r≥n. -/
theorem cover_dimension {n r m : ℕ} (shifts : Fin m → Fin n → Fin (r+1))
    (cover : ∀ g : Fin n → Fin (r+1), ∃ a, ∀ i, g i ≠ shifts a i) : n < m := by
  classical
  by_contra! h
  let e : Fin m ↪ Fin n := Fin.castLEEmb h
  let g := Function.extend e (fun a => shifts a (e a)) (fun _ => (0:Fin (r+1)))
  obtain ⟨a,ha⟩ := cover g
  exact ha (e a) (e.injective.extend_apply _ _ a)

/-- Exact integer first-moment bound for the number of phases. A tuple is
bad for one residue vector precisely when all its entries miss that vector. -/
theorem finite_cover {n r m : ℕ}
    (h : (r+1)^n * ((r+1)^n-r^n)^m < ((r+1)^n)^m) :
    ∃ shifts : Fin m → Fin n → Fin (r+1),
      ∀ g : Fin n → Fin (r+1), ∃ a, ∀ i, g i ≠ shifts a i := by
  classical
  let W := Fin n → Fin (r+1)
  let ok (g : W) := Fintype.piFinset (fun i => Finset.univ.erase (g i))
  let bad (g : W) := Fintype.piFinset (fun _ : Fin m => (ok g)ᶜ)
  have goodCard (g : W) : (ok g).card = r^n := by
    simp [ok,Fintype.card_piFinset]
  have badCard (g : W) : (bad g).card = ((r+1)^n-r^n)^m := by
    simp [bad,Fintype.card_piFinset,Finset.card_compl,goodCard,W]
  have hsmall : (Finset.univ.biUnion bad).card < (Finset.univ : Finset (Fin m → W)).card := by
    apply lt_of_le_of_lt Finset.card_biUnion_le
    simpa [badCard,W] using h
  have hn : ¬(Finset.univ : Finset (Fin m → W)) ⊆ Finset.univ.biUnion bad :=
    fun hh => (not_le_of_gt hsmall) (Finset.card_le_card hh)
  obtain ⟨ph,_,hp⟩ := Finset.not_subset.mp hn
  refine ⟨ph,fun g => ?_⟩
  by_contra! fail
  apply hp
  refine Finset.mem_biUnion.mpr ⟨g,Finset.mem_univ _,Fintype.mem_piFinset.mpr ?_⟩
  intro j
  apply Finset.mem_compl.mpr
  intro hj
  obtain ⟨i,hi⟩ := fail j
  exact (Finset.mem_erase.mp (Fintype.mem_piFinset.mp hj i)).1 hi.symm

/-- A real-valued threshold for the integer first-moment certificate. -/
lemma exponential_certificate {w p m : ℕ} (hw : 0<w) (hp : p≤w)
    (hm : Real.log (w:ℝ) < (m:ℝ)*((p:ℝ)/w)) : w*(w-p)^m<w^m := by
  have hw' : 0 < (w:ℝ) := by exact_mod_cast hw
  have hp' : (p:ℝ) ≤ w := by exact_mod_cast hp
  have hq : ((w:ℝ)-p)/w ≤ Real.exp (-((p:ℝ)/w)) := by
    calc
      _ = -((p:ℝ)/w) + 1 := by field_simp; ring
      _ ≤ _ := Real.add_one_le_exp _
  have powbound := pow_le_pow_left₀ (div_nonneg (sub_nonneg.mpr hp') hw'.le) hq m
  rw [←Real.exp_nat_mul] at powbound
  have he : (w:ℝ)*Real.exp ((m:ℝ)*(-((p:ℝ)/w))) < 1 := by
    calc
      _ = Real.exp (Real.log (w:ℝ)+(m:ℝ)*(-((p:ℝ)/w))) := by rw [Real.exp_add,Real.exp_log hw']
      _ < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith)
      _ = 1 := Real.exp_zero
  have hreal : (w:ℝ)*((w:ℝ)-p)^m < (w:ℝ)^m := by
    apply (div_lt_one (by positivity : (0:ℝ)<(w:ℝ)^m)).mp
    rw [mul_div_assoc,←div_pow]
    exact (mul_le_mul_of_nonneg_left powbound hw'.le).trans_lt he
  have : ((w*(w-p)^m:ℕ):ℝ)<((w^m:ℕ):ℝ) := by
    simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_sub hp] using hreal
  exact_mod_cast this

/-- For fixed side r, the loss is at most a factor polynomial in n times
(1+1/r)^n. The volume lower bound matches this exponential rate for phases. -/
theorem efficient_extension {n r m k : ℕ} (hr : 0 < r)
    (hm : (n:ℝ)*Real.log ((r:ℝ)+1) < (m:ℝ)*((r:ℝ)/((r:ℝ)+1))^n)
    (hc : ((unitDistanceGraph n).induce
      {x | ∀ i, 0 ≤ x i ∧ x i < (r:ℝ)}).Colorable k) :
    (unitDistanceGraph n).Colorable (m*k) := by
  have h := exponential_certificate (w:=(r+1)^n) (p:=r^n) (m:=m) (by positivity)
    (Nat.pow_le_pow_left (by omega) n) (by simpa [Real.log_pow,div_pow] using hm)
  obtain ⟨ph,hph⟩ := finite_cover h
  simpa using palette_extension ph hph hc

/-- The phase cost is bounded between W/P and (W/P)log W + 1, with
W=(r+1)^n and P=r^n. Thus the exact exponential base for fixed r is 1+1/r. -/
theorem palette_size {n r : ℕ} (hr : 0 < r) :
    let w : ℕ := (r+1)^n
    let p : ℕ := r^n
    ∃ m : ℕ, (∃ ph : Fin m → Fin n → Fin (r+1),
        ∀ g : Fin n → Fin (r+1), ∃ a, ∀ i, g i ≠ ph a i) ∧
      (w:ℝ)/p ≤ m ∧ (m:ℝ) ≤ (w:ℝ)/p*Real.log (w:ℝ)+1 := by
  let w := (r+1)^n
  let p := r^n
  have hw : 0 < w := by dsimp [w]; positivity
  have hp : 0 < p := pow_pos hr _
  have hw' : (0:ℝ) < w := by exact_mod_cast hw
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  let x : ℝ := (w:ℝ)/p*Real.log (w:ℝ)
  have hx : 0 ≤ x := mul_nonneg (div_nonneg hw'.le hp'.le)
    (Real.log_nonneg (by exact_mod_cast (show 1 ≤ w by omega)))
  let m := ⌊x⌋₊+1
  have hm : x < (m:ℝ) := by simpa [m] using Nat.lt_floor_add_one x
  have eq' : x*((p:ℝ)/w) = Real.log (w:ℝ) := by dsimp [x]; field_simp
  have hlog : Real.log (w:ℝ) < (m:ℝ)*((p:ℝ)/w) := eq' ▸
    mul_lt_mul_of_pos_right hm (div_pos hp' hw')
  obtain ⟨ph,hph⟩ := finite_cover (exponential_certificate hw (Nat.pow_le_pow_left (by omega : r≤r+1) n) hlog)
  have hcount : w ≤ m*p := by simpa [w,p] using cover_volume ph hph
  refine ⟨m,⟨ph,hph⟩,(div_le_iff₀ hp').mpr (by exact_mod_cast hcount),?_⟩
  change ((⌊x⌋₊+1:ℕ):ℝ) ≤ x+1
  exact_mod_cast (show (⌊x⌋₊:ℝ) + 1 ≤ x+1 from add_le_add_left (Nat.floor_le hx) 1)

/-- A third-radius cover colors every bounded cube, independently of its dimension. -/
theorem cube_finite (n r : ℕ) : ∃ k,
    ((unitDistanceGraph n).induce {x | ∀ i, 0 ≤ x i ∧ x i < (r:ℝ)}).Colorable k := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let S : Set E := {x | ∀ i, 0 ≤ x i ∧ x i < (r:ℝ)}
  have hb : S ⊆ Metric.closedBall 0 (Real.sqrt ((n:ℝ)*r^2)) := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
    apply Real.sqrt_le_sqrt
    calc
      _ ≤ ∑ _i : Fin n, (r:ℝ)^2 := by
        apply Finset.sum_le_sum
        intro i _
        have hi := hx i
        rw [Real.norm_eq_abs, abs_of_nonneg hi.1]
        exact pow_le_pow_left₀ hi.1 hi.2.le 2
      _ = _ := by simp
  have ht := (isCompact_closedBall (0:E) (Real.sqrt ((n:ℝ)*r^2))).totallyBounded.subset hb
  obtain ⟨t,htfin,htCov⟩ := Metric.totallyBounded_iff.mp ht (1/3) (by norm_num)
  have chooseCenter (x : S) : ∃ z : t, dist x.val z.val < 1/3 := by
    have hx := htCov x.property
    simp only [Set.mem_iUnion] at hx
    obtain ⟨z,hz,hw⟩ := hx
    exact ⟨⟨z,hz⟩,hw⟩
  let := htfin.fintype
  let C : ((unitDistanceGraph n).induce S).Coloring t :=
    SimpleGraph.Coloring.mk (fun x => (chooseCenter x).choose) (by
      intro x y hxy he
      have hx := (chooseCenter x).choose_spec
      have hy := (chooseCenter y).choose_spec
      rw [he] at hx
      have tr := dist_triangle x.val (chooseCenter y).choose.val y.val
      rw [dist_comm (chooseCenter y).choose.val y.val] at tr
      change dist x.val y.val = 1 at hxy
      linarith)
  exact ⟨_,C.colorable⟩

/-- Explicit finite-dimensional error on a fixed cube. After taking nth roots
the polynomial factor tends to one, leaving the factor (r+1)/r. -/
theorem sharp_cube_bound {n r : ℕ} (hr : 0 < r) :
    let box := ((unitDistanceGraph n).induce
      {x | ∀ i, 0 ≤ x i ∧ x i < (r:ℝ)}).chromaticNumber.toNat
    ((unitDistanceGraph n).chromaticNumber.toNat : ℝ) ≤
      ((r+1:ℕ):ℝ)^n/(r:ℝ)^n * (1+(n:ℝ)*Real.log ((r:ℝ)+1))*box := by
  obtain ⟨k,hk⟩ := cube_finite n r
  let box := ((unitDistanceGraph n).induce
      {x | ∀ i, 0 ≤ x i ∧ x i < (r:ℝ)}).chromaticNumber.toNat
  obtain ⟨m,⟨ph,hph⟩,_,hm⟩ := palette_size (n:=n) hr
  let V := ((r+1:ℕ):ℝ)^n/(r:ℝ)^n
  have hv : 1 ≤ V := by
    apply (one_le_div (by positivity : 0 < (r:ℝ)^n)).mpr
    gcongr; exact_mod_cast (Nat.le_succ r)
  have hm' : (m:ℝ) ≤ V*((n:ℝ)*Real.log ((r:ℝ)+1))+1 := by
    simpa [V,Real.log_pow] using hm
  have hbound : (m:ℝ) ≤ V*(1+(n:ℝ)*Real.log ((r:ℝ)+1)) := by linarith
  have hcol := palette_extension ph hph (SimpleGraph.colorable_chromaticNumber hk)
  have hnat : (unitDistanceGraph n).chromaticNumber.toNat ≤ m*box := by
    simpa [box] using ENat.toNat_le_of_le_natCast hcol.chromaticNumber_le
  exact (show ((unitDistanceGraph n).chromaticNumber.toNat:ℝ) ≤ (m:ℝ)*box by exact_mod_cast hnat).trans
    (mul_le_mul_of_nonneg_right hbound (by positivity))

/-- The quantitative comparison before taking any limit. -/
theorem log_bounds {n r b : ℕ} (hn : 0<n) (hr : 0<r) (hd : n≤b*r)
    (hc : ∃ k, ((unitDistanceGraph n).induce
      {x | ∀ i, 0 ≤ x i ∧ x i < (r:ℝ)}).Colorable k) :
    let box := ((unitDistanceGraph n).induce {x | ∀ i, 0 ≤ x i ∧ x i < (r:ℝ)}).chromaticNumber.toNat
    let full := (unitDistanceGraph n).chromaticNumber.toNat
    Real.log (box:ℝ) / n ≤ Real.log (full:ℝ) / n ∧
      Real.log (full:ℝ) / n ≤ Real.log (box:ℝ) / n + b*Real.log ((r:ℝ)+1)/n := by
  classical
  let S : Set (EuclideanSpace ℝ (Fin n)) := {x | ∀ i, 0 ≤ x i ∧ x i < (r:ℝ)}
  let B := (unitDistanceGraph n).induce S
  let G := unitDistanceGraph n
  have : Nonempty S := ⟨⟨0,fun i => by change 0 ≤ (0:ℝ) ∧ 0 < (r:ℝ); exact ⟨le_rfl,by exact_mod_cast hr⟩⟩⟩
  obtain ⟨k,hk⟩ := hc
  have hB : B.Colorable k := hk
  have hG := block_extension hd (SimpleGraph.colorable_chromaticNumber hB)
  have hG' : G.chromaticNumber ≠ ⊤ := SimpleGraph.chromaticNumber_ne_top_iff_exists.mpr ⟨_,hG⟩
  have hp : 0 < B.chromaticNumber.toNat := ENat.toNat_pos (ne_of_gt hB.chromaticNumber_pos)
    (SimpleGraph.chromaticNumber_ne_top_iff_exists.mpr ⟨_,hB⟩)
  have hl := ENat.toNat_le_toNat (SimpleGraph.chromaticNumber_mono_of_hom
    (SimpleGraph.Embedding.induce (G:=G) S).toHom) hG'
  have hu : G.chromaticNumber.toNat ≤ (r+1)^b*B.chromaticNumber.toNat :=
    ENat.toNat_le_of_le_natCast hG.chromaticNumber_le
  change B.chromaticNumber.toNat ≤ G.chromaticNumber.toNat at hl
  have hpos : 0 < (B.chromaticNumber.toNat:ℝ) := by exact_mod_cast hp
  have hposG : 0 < (G.chromaticNumber.toNat:ℝ) := by exact_mod_cast hp.trans_le hl
  have hden : 0 < (n:ℝ) := by exact_mod_cast hn
  constructor
  · exact div_le_div_of_nonneg_right (Real.log_le_log hpos (by exact_mod_cast hl)) hden.le
  · have lub := Real.log_le_log hposG (show (G.chromaticNumber.toNat:ℝ) ≤
        ((r:ℝ)+1)^b*B.chromaticNumber.toNat by exact_mod_cast hu)
    rw [Real.log_mul (by positivity) (ne_of_gt hpos), Real.log_pow] at lub
    rw [← add_div, add_comm (Real.log _)]
    exact div_le_div_of_nonneg_right lub hden.le

lemma phase_cost_vanishes :
    Tendsto (fun r : ℕ => Real.log ((r:ℝ)+1)/(r:ℝ)) atTop (𝓝 0) := by
  have hc : Tendsto (fun r : ℕ => ((r+1:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  simpa [Function.comp_def] using
    (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp hc

theorem fixed_side_bounds {n r : ℕ} (hr : 0<r) (hn : r≤n)
    (hc : ∃ k, ((unitDistanceGraph n).induce
      {x | ∀ i, 0 ≤ x i ∧ x i < (r:ℝ)}).Colorable k) :
    let u := Real.log (((unitDistanceGraph n).induce
      {x | ∀ i, 0 ≤ x i ∧ x i < (r:ℝ)}).chromaticNumber.toNat : ℝ)/n
    let v := Real.log ((unitDistanceGraph n).chromaticNumber.toNat : ℝ)/n
    u ≤ v ∧ v ≤ u + 2*(Real.log ((r:ℝ)+1)/r) := by
  let b := n/r+1
  have hd : n≤b*r := by simpa [b,Nat.mul_comm] using (Nat.lt_mul_div_succ n hr).le
  have hm : b*r ≤ 2*n := by
    dsimp [b]; rw [Nat.add_mul,one_mul]; have := Nat.div_mul_le_self n r; omega
  have hbr : (b:ℝ)*r ≤ 2*n := by exact_mod_cast hm
  have hlog : 0 ≤ Real.log ((r:ℝ)+1) := Real.log_nonneg (by have := Nat.cast_nonneg (α:=ℝ) r; linarith)
  have hcost : (b:ℝ)*Real.log ((r:ℝ)+1)/n ≤ 2*Real.log ((r:ℝ)+1)/r := by
    apply (div_le_div_iff₀ (by exact_mod_cast hr.trans_le hn) (by exact_mod_cast hr)).mpr
    linarith only [mul_le_mul_of_nonneg_right hbr hlog,
      show (b:ℝ)*Real.log ((r:ℝ)+1)*r = (b*r)*Real.log ((r:ℝ)+1) by ring,
      show 2*Real.log ((r:ℝ)+1)*n = (2*n)*Real.log ((r:ℝ)+1) by ring]
  obtain ⟨hl,hu⟩ := log_bounds (hr.trans_le hn) hr hd hc
  rw [mul_div_assoc 2] at hcost
  exact ⟨hl,hu.trans (add_le_add_right hcost _)⟩

/-- Logarithmic growth on a box whose side tends to infinity agrees with
the whole space up to o(1), with no assumed rate of divergence. -/
theorem moving_cube (side : ℕ → ℕ) (hs : Tendsto side atTop atTop) :
    Tendsto (fun n : ℕ => Real.log ((unitDistanceGraph n).chromaticNumber.toNat : ℝ)/n -
      Real.log (((unitDistanceGraph n).induce
      {x | ∀ i, 0 ≤ x i ∧ x i < (side n:ℝ)}).chromaticNumber.toNat : ℝ)/n) atTop (𝓝 0) := by
  classical
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨R,hR⟩ := eventually_atTop.mp (phase_cost_vanishes.eventually_lt_const
    (show (0:ℝ) < ε/2 by linarith))
  let r := max 1 R
  have hr : 0 < r := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hcost := hR r (le_max_right _ _)
  filter_upwards [eventually_ge_atTop r,(tendsto_atTop.mp hs r)] with n hn hside
  let G := unitDistanceGraph n
  let S (a : ℕ) : Set (EuclideanSpace ℝ (Fin n)) := {x | ∀ i, 0 ≤ x i ∧ x i < (a:ℝ)}
  let b (a : ℕ) := (G.induce (S a)).chromaticNumber.toNat
  have hsub : S r ⊆ S (side n) := by
    intro x hx i
    exact ⟨(hx i).1, (hx i).2.trans_le (Nat.cast_le.mpr hside)⟩
  obtain ⟨k,hkr⟩ := cube_finite n r
  obtain ⟨l,hkl⟩ := cube_finite n (side n)
  have hmono : b r ≤ b (side n) := ENat.toNat_le_toNat
    (SimpleGraph.chromaticNumber_mono_of_hom (G.induceHomOfLE hsub).toHom)
    (SimpleGraph.chromaticNumber_ne_top_iff_exists.mpr ⟨_,hkl⟩)
  have hglobal := block_extension (show n ≤ n*(side n) from Nat.le_mul_of_pos_right n (hr.trans_le hside)) hkl
  have hfull : b (side n) ≤ G.chromaticNumber.toNat := ENat.toNat_le_toNat
    (SimpleGraph.chromaticNumber_mono_of_hom (SimpleGraph.Embedding.induce (G:=G) (S (side n))).toHom)
    (SimpleGraph.chromaticNumber_ne_top_iff_exists.mpr ⟨_,hglobal⟩)
  have : Nonempty (S r) := ⟨⟨0,fun i => by change 0 ≤ (0:ℝ) ∧ 0 < (r:ℝ); exact ⟨le_rfl,by exact_mod_cast hr⟩⟩⟩
  have hb0 : 0 < b r := ENat.toNat_pos
    (ne_of_gt (show (G.induce (S r)).Colorable k from hkr).chromaticNumber_pos)
    (SimpleGraph.chromaticNumber_ne_top_iff_exists.mpr ⟨_,hkr⟩)
  have logmono {a c : ℕ} (ha : 0<a) (hh : a≤c) :
      Real.log (a:ℝ)/n ≤ Real.log (c:ℝ)/n :=
    div_le_div_of_nonneg_right (Real.log_le_log (by exact_mod_cast ha) (by exact_mod_cast hh)) (by positivity)
  have leBox := logmono hb0 hmono
  have leFull := logmono (hb0.trans_le hmono) hfull
  have hu := (fixed_side_bounds hr hn (cube_finite n r)).2
  change Real.log (G.chromaticNumber.toNat:ℝ)/n ≤ Real.log (b r:ℝ)/n + 2*(Real.log ((r:ℝ)+1)/r) at hu
  change dist (Real.log (G.chromaticNumber.toNat:ℝ)/n - Real.log (b (side n):ℝ)/n) 0 < ε
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (sub_nonneg.mpr leFull)]
  linarith

/-- Finite colorability is a separate bounded-domain step, verified by cube_finite. -/
def H1 : Prop := ∀ n r : ℕ, ∃ k,
  ((unitDistanceGraph n).induce {x | ∀ i, 0 ≤ x i ∧ x i < (r:ℝ)}).Colorable k

/-- Only fixed side lengths occur inside the dimension limits. Cofinally many
such side lengths suffice. -/
def H2 : Prop := ∀ R : ℕ, ∃ r ≥ R, ∃ α : ℝ, Tendsto
  (fun n : ℕ => Real.log (((unitDistanceGraph n).induce
    {x | ∀ i, 0 ≤ x i ∧ x i < (r:ℝ)}).chromaticNumber.toNat : ℝ)/(n:ℝ)) atTop (𝓝 α)

theorem main : H1 → H2 → OMA.R_Erdos704_erdos_704_parts_ii_R1.H2 := by
  intro finiteBoxes fixedSides
  let f (n : ℕ) := Real.log ((unitDistanceGraph n).chromaticNumber.toNat : ℝ)/(n:ℝ)
  let g (r n : ℕ) := Real.log (((unitDistanceGraph n).induce
    {x | ∀ i, 0 ≤ x i ∧ x i < (r:ℝ)}).chromaticNumber.toNat : ℝ)/(n:ℝ)
  apply cauchySeq_tendsto_of_complete (u:=f)
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨R,hR⟩ := eventually_atTop.mp (phase_cost_vanishes.eventually_lt_const
    (show (0:ℝ) < ε/6 by linarith))
  obtain ⟨r,hr,α,hα⟩ := fixedSides (max 1 R)
  have hrpos : 0 < r := by omega
  have hcost := hR r (le_trans (le_max_right 1 R) hr)
  have hclose := Metric.tendsto_atTop.mp hα (ε/6) (by linarith)
  obtain ⟨N,hN⟩ := hclose
  refine ⟨max r N, ?_⟩
  intro m hm n hn
  have bind (j : ℕ) (hj : max r N ≤ j) : α-ε/6 < f j ∧ f j < α+ε/2 := by
    have h := hN j (by omega)
    change dist (g r j) α < ε/6 at h
    rw [Real.dist_eq,abs_lt] at h
    have ht := fixed_side_bounds hrpos (show r≤j by omega) (finiteBoxes j r)
    change g r j ≤ f j ∧ f j ≤ g r j + 2*(Real.log ((r:ℝ)+1)/r) at ht
    constructor <;> linarith [ht.1,ht.2,h.1,h.2]
  rw [Real.dist_eq,abs_lt]
  obtain ⟨hm₁,hm₂⟩ := bind m hm
  obtain ⟨hn₁,hn₂⟩ := bind n hn
  constructor <;> linarith

end OMA.R_Erdos704_erdos_704_parts_ii_R1_H2_R2
