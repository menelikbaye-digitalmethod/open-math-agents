import OMAStatements.S_mo_467544

/-!
# Inscribing regular polygons with coprime numbers of sides

Normalize the outer vertices to powers of an n-th root of unity. Coprimality gives
an embedding of the cyclotomic field that fixes this root and inverts the inner
m-th root. Extend it additively to ℂ and symmetrize with complex conjugation so
that real coefficients have real images. A boundary vertex is an affine combination
of outer vertices on one supporting line. Its image therefore stays on this line.

At each inner vertex, divide its displacement by its radius vector. In coordinates
where that radius is 1, the normalized displacement has the form
`-1 + A*z + B*z^2`, with `z` running over all m-th roots of unity. The two adjacent
vertices force the absolute radial component of each displacement to be at most its
absolute tangential component. Thus its square has nonpositive real part. On the
other hand, the square is a polynomial of degree four with constant term one, so
its sum over all m-th roots is m when m > 4.

The original question and the earlier result for sufficiently large coprime sizes
are at https://mathoverflow.net/questions/467544/inscribing-one-regular-polygon-in-another.
-/

open Complex Set Finset
open scoped ComplexConjugate

namespace PolygonReflection

private noncomputable def root (k : ℕ) : ℂ := Complex.exp (2 * Real.pi * I / k)

private lemma root_prim {k : ℕ} (hk : k ≠ 0) : IsPrimitiveRoot (root k) k :=
  Complex.isPrimitiveRoot_exp k hk

private lemma root_trig (k : ℕ) :
    (root k).re = Real.cos (2 * Real.pi / k) ∧ (root k).im = Real.sin (2 * Real.pi / k) := by
  have h : (2 * Real.pi * I / k : ℂ) = ((2 * Real.pi / k : ℝ) : ℂ) * I := by push_cast; ring
  rw [root, h, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  exact ⟨rfl, rfl⟩

private lemma root_conj (k : ℕ) : conj (root k) = (root k)⁻¹ := by
  simp [root, ← Complex.exp_conj, ← Complex.exp_neg, map_ofNat, map_mul, neg_div]

private lemma vertex_pow (k : ℕ) (c w : ℂ) (j : ℕ) :
    OMA.S_mo_467544.vertex k c w j = c + w * root k ^ j := by
  simp only [OMA.S_mo_467544.vertex, root, ← Complex.exp_nat_mul]
  congr 3
  ring

/-- Extend the cyclotomic substitution to an additive operator on the complex plane. -/
private lemma semilinear {u v : ℂ} {k : ℕ} (hk : k ≠ 0)
    (hu : IsPrimitiveRoot u k) (hv : IsPrimitiveRoot v k) :
    ∃ S : ℂ →+ ℂ, S 1 = 1 ∧ ∀ x, S (u * x) = v * S x := by
  classical
  let K := IntermediateField.adjoin ℚ ({u} : Set ℂ)
  let U : K := IntermediateField.AdjoinSimple.gen ℚ u
  let pb := IntermediateField.adjoin.powerBasis (K := ℚ) ((hu.isIntegral (Nat.pos_of_ne_zero hk)).tower_top (A := ℚ))
  have hgen : pb.gen = U := IntermediateField.adjoin.powerBasis_gen _
  have hmin : minpoly ℚ U = minpoly ℚ u := by
    exact (minpoly.algHom_eq K.val K.val.injective U).symm
  have hm : minpoly ℚ u = minpoly ℚ v := by
    let _ : NeZero (k : ℚ) := ⟨by exact_mod_cast hk⟩
    have hi := Polynomial.cyclotomic.irreducible_rat (Nat.pos_of_ne_zero hk)
    exact (hu.minpoly_eq_cyclotomic_of_irreducible hi).symm.trans (hv.minpoly_eq_cyclotomic_of_irreducible hi)
  have hy : Polynomial.aeval v (minpoly ℚ pb.gen) = 0 := by rw [hgen, hmin, hm]; exact minpoly.aeval _ _
  let φ : K →ₐ[ℚ] ℂ := pb.lift v hy
  have hφ : φ U = v := hgen ▸ pb.lift_gen v hy
  let inc := Algebra.linearMap K ℂ
  obtain ⟨p, hp⟩ := inc.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr (algebraMap K ℂ).injective)
  have hp1 : p 1 = 1 := by simpa [inc] using LinearMap.congr_fun hp (1 : K)
  refine ⟨φ.toAddMonoidHom.comp p.toAddMonoidHom, ?_, ?_⟩
  · change φ (p 1) = 1
    rw [hp1, map_one]
  · intro x
    change φ (p (U • x)) = v * φ (p x)
    rw [p.map_smul, smul_eq_mul, map_mul, hφ]

private lemma semipow {S : ℂ →+ ℂ} {a b : ℂ} (h : ∀ x, S (a * x) = b * S x)
    (i : ℕ) (x : ℂ) : S (a ^ i * x) = b ^ i * S x := by
  induction i with
  | zero => simp
  | succ i ih => simp only [pow_succ', mul_assoc, h, ih]

private lemma power_pick {a b : ℂ} {m n t : ℕ} (ha : IsPrimitiveRoot a m)
    (hb : IsPrimitiveRoot b n) (ht : n * t % m = 1) : (a * b) ^ (n*t) = a := by
  rw [mul_pow, pow_mul b, hb.pow_eq_one, one_pow, mul_one, ← pow_mod_orderOf, ← ha.eq_orderOf, ht, pow_one]

private lemma joined {a b : ℂ} {m n : ℕ} (ha : IsPrimitiveRoot a m)
    (hb : IsPrimitiveRoot b n) (hc : m.Coprime n) : IsPrimitiveRoot (a*b) (m*n) := by
  apply IsPrimitiveRoot.iff_orderOf.mpr
  rw [(Commute.all a b).orderOf_mul_eq_mul_orderOf_of_coprime, ← ha.eq_orderOf, ← hb.eq_orderOf]
  simpa only [← ha.eq_orderOf, ← hb.eq_orderOf] using hc

private lemma reflection {m n : ℕ} (hm : 1 < m) (hn : 1 < n) (hc : m.Coprime n) :
    ∃ T : ℂ →+ ℂ, T 1 = 1 ∧ (∀ r : ℝ, ((T r).re : ℂ) = T r) ∧
      (∀ z, T (root m * z) = conj (root m) * T z) ∧
      (∀ z, T (root n * z) = root n * T z) := by
  classical
  let a := root m
  let b := root n
  have ha : IsPrimitiveRoot a m := root_prim (by omega)
  have hb : IsPrimitiveRoot b n := root_prim (by omega)
  have hac : IsPrimitiveRoot (conj a) m := by rw [show conj a = a⁻¹ from root_conj _]; exact ha.inv
  obtain ⟨S, hS, h⟩ := semilinear (mul_ne_zero (by omega) (by omega)) (joined ha hb hc) (joined hac hb hc)
  obtain ⟨t, -, ht⟩ := Nat.exists_mul_mod_eq_one_of_coprime hc.symm hm
  obtain ⟨s, -, hs⟩ := Nat.exists_mul_mod_eq_one_of_coprime hc hn
  have sa (x : ℂ) : S (a*x) = conj a * S x := by
    simpa only [power_pick ha hb ht, power_pick hac hb ht] using semipow h (n*t) x
  have sb (x : ℂ) : S (b*x) = b * S x := by
    simpa only [mul_comm a b, mul_comm (conj a) b, power_pick hb ha hs, power_pick hb hac hs] using semipow h (m*s) x
  have sinv {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) (hf : ∀ z, S (u*z) = v*S z) (z : ℂ) :
      S (u⁻¹*z) = v⁻¹ * S z := by
    have hz := hf (u⁻¹*z)
    rw [← mul_assoc, mul_inv_cancel₀ hu, one_mul] at hz
    rw [hz, ← mul_assoc, inv_mul_cancel₀ hv, one_mul]
  have an : a ≠ 0 := Complex.exp_ne_zero _
  have bn : b ≠ 0 := Complex.exp_ne_zero _
  let T : ℂ →+ ℂ := {
    toFun := fun z => (S z + conj (S (conj z))) / 2
    map_zero' := by simp
    map_add' := by intro x y; simp only [map_add]; ring }
  refine ⟨T, ?_, ?_, ?_, ?_⟩
  · change (S 1 + conj (S (conj 1))) / 2 = 1
    simp [hS]
  · intro r
    apply Complex.conj_eq_iff_re.mp
    change conj ((S r + conj (S (conj (r : ℂ)))) / 2) = _
    simp [T, add_comm, map_ofNat]
  · intro z
    change (S (a*z) + conj (S (conj (a*z)))) / 2 = conj a * ((S z + conj (S (conj z)))/2)
    rw [sa, map_mul, show conj a = a⁻¹ from root_conj _, sinv an (by simpa using an) sa, map_mul]
    simp [root_conj, a]
    ring
  · intro z
    change (S (b*z) + conj (S (conj (b*z)))) / 2 = b * ((S z + conj (S (conj z)))/2)
    rw [sb, map_mul, show conj b = b⁻¹ from root_conj _, sinv bn bn sb, map_mul, map_inv₀, show conj b = b⁻¹ from root_conj _, inv_inv]
    ring

private lemma support {P : Set ℂ} (hP : Convex ℝ P) {p : ℂ} (hp : p ∈ P)
    (hb : p ∈ frontier P) : ∃ f : ℂ →ₗ[ℝ] ℝ, f ≠ 0 ∧ ∀ z ∈ P, f z ≤ f p := by
  by_cases hi : (interior P).Nonempty
  · obtain ⟨f, hf, h⟩ := geometric_hahn_banach_of_nonempty_interior_point hP hb.2 hi
    exact ⟨f.toLinearMap, fun h0 => hf (by ext z; exact LinearMap.congr_fun h0 z), h⟩
  · let A := affineSpan ℝ P
    have hpA : p ∈ A := subset_affineSpan ℝ P hp
    have hdir : A.direction < ⊤ := lt_top_iff_ne_top.mpr fun h => hi <|
      hP.interior_nonempty_iff_affineSpan_eq_top.mpr <|
        (AffineSubspace.direction_eq_top_iff_of_nonempty ⟨p,hpA⟩).mp h
    obtain ⟨f, hf, hk⟩ := A.direction.exists_le_ker_of_lt_top hdir
    refine ⟨f,hf,fun z hz => ?_⟩
    have h : f (z - p) = 0 := hk (AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ P hz) hpA)
    simpa [map_sub] using le_of_eq (sub_eq_zero.mp (by simpa only [map_sub] using h) : f z = f p)

private lemma affsum {ι : Type*} (s : Finset ι) (t : ι → ℝ) (v : ι → ℂ)
    (c w : ℂ) (ht : ∑ i ∈ s, t i = 1) :
    ∑ i ∈ s, t i • (c + w * v i) = c + w * ∑ i ∈ s, (t i : ℂ) * v i := by
  have ht' : ∑ i ∈ s, (t i : ℂ) = 1 := by exact_mod_cast ht
  simp only [Complex.real_smul, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ht', one_mul]
  rw [Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

/-- A boundary point is supported on outer vertices in a single exposed face. The
reflected coefficients still sum to one on that face. -/
private lemma same_face {n : ℕ} (T : ℂ →+ ℂ) (h1 : T 1 = 1)
    (hr : ∀ r : ℝ, ((T r).re : ℂ) = T r)
    (hout : ∀ z, T (root n * z) = root n * T z)
    {c w y : ℂ} (hw : w ≠ 0) (f : ℂ →ₗ[ℝ] ℝ)
    (hp : c + w*y ∈ OMA.S_mo_467544.polygon n c w)
    (hf : ∀ z ∈ OMA.S_mo_467544.polygon n c w, f z ≤ f (c+w*y)) :
    f (c+w*T y) = f (c+w*y) := by
  classical
  let v (i : Fin n) := root n ^ (i : ℕ)
  change c+w*y ∈ convexHull ℝ (Set.range fun i : Fin n => OMA.S_mo_467544.vertex n c w i) at hp
  rw [convexHull_range_eq_exists_affineCombination] at hp
  obtain ⟨s,t,ht,hS,hp⟩ := hp
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hS] at hp
  simp only [vertex_pow] at hp
  change (∑ i ∈ s, t i • (c + w * v i)) = c+w*y at hp
  have hy : (∑ i ∈ s, (t i : ℂ) * v i) = y := by
    rw [affsum _ _ _ _ _ hS] at hp
    exact mul_left_cancel₀ hw (add_left_cancel hp)
  let t' (i : Fin n) := (T (t i : ℂ)).re
  have hsC : ∑ i ∈ s, (t i : ℂ) = 1 := by exact_mod_cast hS
  have hnC : ∑ i ∈ s, (t' i : ℂ) = 1 := by
    simp only [t', hr, ← map_sum, hsC, h1]
  have hn : ∑ i ∈ s, t' i = 1 := by exact_mod_cast hnC
  have hty : (∑ i ∈ s, (t' i : ℂ) * v i) = T y := by
    rw [← hy, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    simpa only [mul_comm (t i : ℂ), v, t', hr, mul_comm (T (t i : ℂ))] using (semipow hout (i : ℕ) (t i : ℂ)).symm
  have hfp := congrArg f hp
  simp only [map_sum, map_smul, smul_eq_mul] at hfp
  have hi (i : Fin n) : f (c+w*v i) ≤ f (c+w*y) := hf _ (subset_convexHull ℝ _ ⟨i,vertex_pow n c w i⟩)
  have hzero : (∑ i ∈ s, t i * (f (c+w*y)-f (c+w*v i))) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hS, hfp, one_mul, sub_self]
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i h => mul_nonneg (ht i h) (sub_nonneg.mpr (hi i)))).mp hzero
  rw [← hty, ← affsum s t' v c w hn, map_sum]
  calc
    _ = ∑ i ∈ s, t' i * f (c+w*y) := by
      apply Finset.sum_congr rfl
      intro i h
      rcases mul_eq_zero.mp (hz i h) with hi | hi
      · simp [t', hi]
      · rw [map_smul, smul_eq_mul, sub_eq_zero.mp hi]
    _ = _ := by rw [← Finset.sum_mul, hn, one_mul]

private lemma coords (f : ℂ →ₗ[ℝ] ℝ) (z : ℂ) :
    f z = z.re * f 1 + z.im * f I := by
  have hz : z.re • (1 : ℂ) + z.im • I = z := by simp [Complex.real_smul]
  calc
    f z = f (z.re • (1 : ℂ) + z.im • I) := congrArg f hz.symm
    _ = _ := by simp only [map_add, map_smul, smul_eq_mul]

private lemma tangent {a d : ℂ} (ha : 0 < 1-a.re) (has : 1-a.re ≤ a.im)
    (f : ℂ →ₗ[ℝ] ℝ) (hf : f ≠ 0) (hd : f d = 0)
    (hp : f (a-1) ≤ 0) (hm : f (conj a-1) ≤ 0) : (d^2).re ≤ 0 := by
  rw [coords f (a-1)] at hp
  rw [coords f (conj a-1)] at hm
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero,
    Complex.conj_re, Complex.conj_im] at hp hm
  have haim : 0 < a.im := lt_of_lt_of_le ha has
  have hnon : 0 ≤ f 1 := by
    by_contra! hneg
    nlinarith [mul_neg_of_pos_of_neg ha hneg]
  have hbound : |f I| ≤ f 1 := by
    apply abs_le.mpr
    have H := mul_le_mul_of_nonneg_right has hnon
    constructor
    · apply le_of_mul_le_mul_left (a := a.im) _ haim
      linarith
    · apply le_of_mul_le_mul_left (a := a.im) _ haim
      linarith
  have hpos : 0 < f 1 := by
    by_contra! h
    have h1 : f 1 = 0 := le_antisymm h hnon
    have hI : f I = 0 := abs_nonpos_iff.mp (h1 ▸ hbound)
    apply hf
    apply LinearMap.ext
    intro z
    rw [coords f z, h1, hI]
    simp
  rw [coords f d] at hd
  have he : |d.re| * f 1 = |d.im| * |f I| := by
    have ee : d.re * f 1 = -(d.im * f I) := by linarith
    simpa [abs_mul, abs_of_pos hpos] using congrArg abs ee
  have hab : |d.re| ≤ |d.im| := by
    apply le_of_mul_le_mul_right (a := f 1) _ hpos
    exact he.le.trans (mul_le_mul_of_nonneg_left hbound (abs_nonneg _))
  simpa only [pow_two, Complex.mul_re, sub_nonpos] using (show d.re*d.re ≤ d.im*d.im by nlinarith [sq_le_sq.mpr hab])

private lemma root_angle {m : ℕ} (hm : 4 < m) :
    0 < 1-(root m).re ∧ 1-(root m).re ≤ (root m).im := by
  let x := 2 * Real.pi / (m : ℝ)
  have hm' : (4 : ℝ) < m := by exact_mod_cast hm
  have hp : 0 < (m : ℝ) := by linarith
  have hx : 0 < x := by dsimp [x]; positivity
  have hq : x < Real.pi/2 := by
    dsimp [x]; apply (div_lt_iff₀ hp).mpr
    nlinarith [mul_pos (sub_pos.mpr hm') Real.pi_pos]
  have hcos := Real.cos_pos_of_mem_Ioo (x := x) ⟨by linarith [Real.pi_pos], hq⟩
  have hsin := Real.sin_pos_of_pos_of_lt_pi hx (by linarith [Real.pi_pos])
  have hsq := Real.sin_sq_add_cos_sq x
  rw [(root_trig _).1, (root_trig _).2]
  change 0 < 1-Real.cos x ∧ 1-Real.cos x ≤ Real.sin x
  constructor
  · nlinarith [Real.cos_le_one x, sq_pos_of_pos hsin, sq_nonneg (Real.cos x-1)]
  · by_contra! h
    nlinarith [mul_pos hcos hsin, mul_pos (show 0 < 1-Real.cos x-Real.sin x by linarith)
      (show 0 < 1+Real.cos x+Real.sin x by linarith)]

private lemma no_reflected_motion {m : ℕ} (hm : 4 < m) {u : ℂ} (hu : IsPrimitiveRoot u m)
    (A B : ℂ) (h : ∀ j < m, ((-1 + A*u^j + B*(u^j)^2)^2).re ≤ 0) : False := by
  have vanish (k : ℕ) (hk : k ≠ 0) (hlt : k < m) : ∑ j ∈ range m, (u^j)^k = 0 := by
    have hp : (u^k)^m = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul, hu.pow_eq_one, one_pow]
    have he := geom_sum_mul (u^k) m
    rw [hp, sub_self] at he
    have hne := sub_ne_zero.mpr (hu.pow_ne_one_of_pos_of_lt hk hlt)
    have hg := (mul_eq_zero.mp he).resolve_right hne
    simpa only [← pow_mul, Nat.mul_comm k] using hg
  have v1 : ∑ j ∈ range m, u^j = 0 := by simpa using vanish 1 (by decide) (by omega)
  have expansion (z : ℂ) : (-1+A*z+B*z^2)^2 =
      1+(-2*A)*z+(A^2-2*B)*z^2+(2*A*B)*z^3+B^2*z^4 := by ring
  have total : (∑ j ∈ range m, (-1+A*u^j+B*(u^j)^2)^2) = (m : ℂ) := by
    simp only [expansion, Finset.sum_add_distrib, ← Finset.mul_sum, v1, vanish 2 (by decide) (by omega),
      vanish 3 (by decide) (by omega), vanish 4 (by decide) hm, mul_zero, add_zero]
    simp
  have he := congrArg Complex.re total
  rw [Complex.re_sum] at he
  have hle := Finset.sum_nonpos (s := range m) fun j hj => h j (mem_range.mp hj)
  simp only [Complex.natCast_re] at he
  linarith [show (0:ℝ) < m by exact_mod_cast (show 0 < m by omega)]

open OMA.S_mo_467544 in
private lemma impossible {m n : ℕ} (hm : 4 < m) (hn : 3 ≤ n) (hc : m.Coprime n)
    {c w c' w' : ℂ} (hw : w ≠ 0) (hw' : w' ≠ 0)
    (hsub : polygon m c' w' ⊆ polygon n c w)
    (hboundary : ∀ j : Fin m, vertex m c' w' j ∈ frontier (polygon n c w)) : False := by
  obtain ⟨T, hT1, hreal, hin, hout⟩ := reflection (by omega : 1 < m) (by omega : 1 < n) hc
  let a := root m
  let u := conj a
  let D := (c' - c)/w
  let E := w'/w
  let A := (T D - D)/E
  let B := T E/E
  have ha : IsPrimitiveRoot a m := root_prim (by omega)
  have hu : IsPrimitiveRoot u m := ha.map_of_injective (f := starRingEnd ℂ) (starRingEnd ℂ).injective
  have he : E ≠ 0 := div_ne_zero hw' hw
  have ha0 : a ≠ 0 := Complex.exp_ne_zero _
  have hunit : a * u = 1 := by rw [show u = a⁻¹ from root_conj _, mul_inv_cancel₀ ha0]
  have hcenter : c+w*D = c' := by dsimp [D]; field_simp; ring
  have hscale : w*E = w' := by dsimp [E]; field_simp
  have hA : E*A = T D-D := by dsimp [A]; field_simp
  have hB : E*B = T E := by dsimp [B]; field_simp
  have hp (j : ℕ) : c+w*(D+E*a^j) = vertex m c' w' j := by
    rw [vertex_pow, ← hcenter, ← hscale]; dsimp [a]; ring
  have hmem (j : ℕ) : c+w*(D+E*a^j) ∈ polygon n c w := by
    apply hsub
    let i : Fin m := ⟨j%m, Nat.mod_lt _ (by omega)⟩
    apply subset_convexHull ℝ _
    refine ⟨i, ?_⟩
    change vertex m c' w' (i : ℕ) = _
    rw [← hp (i : ℕ)]
    have hpmod : a ^ (i : ℕ) = a ^ j := by
      change a ^ (j%m) = a^j
      rw [ha.eq_orderOf, pow_mod_orderOf]
    rw [hpmod]
  have has := root_angle hm
  apply no_reflected_motion hm hu A B
  intro j hj
  let z := a^j
  let v := u^j
  let d := -1+A*v+B*v^2
  let p := c+w*(D+E*z)
  let W := w*E*z
  have hz : z*v=1 := by simp [z,v,← mul_pow,hunit]
  have hz0 : z ≠ 0 := pow_ne_zero _ ha0
  have hW : W ≠ 0 := mul_ne_zero (mul_ne_zero hw he) hz0
  have hbd : p ∈ frontier (polygon n c w) := by
    change c+w*(D+E*a^j) ∈ _
    rw [hp]
    exact hboundary ⟨j,hj⟩
  obtain ⟨f,hf,hmax⟩ := support (convex_convexHull ℝ _) (hmem j) hbd
  let g : ℂ →ₗ[ℝ] ℝ := f.comp (Algebra.lmul ℝ ℂ W)
  have hg (x : ℂ) : g x = f (W*x) := rfl
  have hgn : g ≠ 0 := by
    intro h0
    apply hf
    ext x
    have H := LinearMap.congr_fun h0 (x/W)
    rw [hg] at H
    have hcancel : W*(x/W)=x := by field_simp
    simpa only [hcancel, LinearMap.zero_apply] using H
  have shift (x : ℂ) : f (p+W*x) = f p + g x := by rw [map_add, hg]
  have hty : T (D+E*z) = T D + T E * v := by
    rw [map_add, mul_comm E z, semipow hin j, mul_comm (T E)]
  have move : p+W*d = c+w*T (D+E*z) := by
    calc
      p+W*d = c+w*(D + (E*A)*(z*v) + (E*B)*((z*v)*v)) := by dsimp [p,W,d]; ring
      _ = c+w*T (D+E*z) := by rw [hz, hA, hB, hty]; ring
  have hgd : g d = 0 := by
    have H := same_face T hT1 hreal hout hw f (hmem j) hmax
    rw [← move, shift] at H
    change f p+g d=f p at H
    linarith
  have dir (r : ℕ) : g (a^r-1) ≤ 0 := by
    have H := hmax _ (hmem (j+r))
    have eqp : c+w*(D+E*a^(j+r)) = p+W*(a^r-1) := by dsimp [p,W,z]; rw [pow_add]; ring
    rw [eqp, shift] at H
    change f p + g (a^r-1) ≤ f p at H
    linarith
  have hlast : a^(m-1) = u := by
    apply mul_left_cancel₀ ha0
    rw [hunit, ← pow_succ', show m-1+1=m by omega, ha.pow_eq_one]
  exact tangent has.1 has.2 g hgn hgd (by simpa using dir 1) (by simpa only [hlast] using dir (m-1))

end PolygonReflection

/-- Coprimality permits reflection of just the inner root of unity. The tangent constraints
at a contact force the real part of each squared normalized displacement to be nonpositive,
whereas its discrete average on five or more equally spaced points equals one. -/
theorem OMA.solution : type_of% @OMA.S_mo_467544.main := by
  intro m n hm hn hc
  rintro ⟨c,w,c',w',hw,hw',hsub,hbd⟩
  exact PolygonReflection.impossible hm hn hc hw hw' hsub hbd
