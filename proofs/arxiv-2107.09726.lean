import OMAStatements.S_arxiv_2107_09726

namespace OMA.TreeHeightProof

open OMA.S_arxiv_2107_09726 MvPolynomial
variable {n : ℕ}
private abbrev P (n : ℕ) := TreePoly n
private noncomputable abbrev D (i : Degree n) (p : P n) := pderiv i p

/-- Coefficientwise nonnegativity. -/
private def Good (p : P n) : Prop := ∀ m, 0 ≤ coeff m p
private theorem gz : Good (0 : P n) := by simp [Good]
private theorem gc (k : ℕ) : Good (k : P n) := by
  intro m
  rw [← map_natCast (MvPolynomial.C : ℤ →+* P n), coeff_C]
  split <;> positivity
private theorem go : Good (1 : P n) := by simpa using (gc (n := n) 1)
private theorem gx (i : Degree n) : Good (X i : P n) := by
  intro m
  rw [coeff_X]
  split <;> decide
private theorem ga {p q : P n} (hp : Good p) (hq : Good q) : Good (p+q) := by
  intro m
  simpa only [coeff_add] using add_nonneg (hp m) (hq m)
private theorem gm {p q : P n} (hp : Good p) (hq : Good q) : Good (p*q) := by
  classical
  intro m
  rw [coeff_mul]
  exact Finset.sum_nonneg fun t _ => mul_nonneg (hp _) (hq _)
private theorem gs {ι : Type*} (s : Finset ι) (f : ι → P n)
    (hf : ∀ i ∈ s, Good (f i)) : Good (∑ i ∈ s, f i) := by
  intro m
  rw [coeff_sum]
  exact Finset.sum_nonneg fun i hi => hf i hi m
private theorem gp {p : P n} (hp : Good p) (k : ℕ) : Good (p^k) := by
  induction k with
  | zero => simpa using (go (n := n))
  | succ k ih => simpa [pow_succ] using gm ih hp
private theorem gd {p : P n} (hp : Good p) (i : Degree n) : Good (D i p) := by
  intro m
  rw [D, coeff_pderiv]
  exact mul_nonneg (hp _) (by positivity)
private theorem gdiffpow {x y : P n} (hx : Good x) (hy : Good y) (hxy : Good (x-y))
    (k : ℕ) : Good (x^k-y^k) := by
  induction k with
  | zero => simpa using (gz (n := n))
  | succ k ih =>
    convert ga (gm (gp hx k) hxy) (gm ih hy) using 1 <;> ring
private theorem treeGood (h : ℕ) : Good (trees n h) := by
  induction h with
  | zero => exact gz
  | succ h ih => exact gs _ _ fun i _ => gm (gx i) (gp ih _)
private theorem treeGrow (h : ℕ) : Good (trees n (h+1) - trees n h) := by
  induction h with
  | zero => simpa only [trees, sub_zero] using treeGood (n := n) 1
  | succ h ih =>
    change Good ((∑ j : Degree n, X j * trees n (h+1)^j.val) -
      ∑ j : Degree n, X j * trees n h^j.val)
    rw [← Finset.sum_sub_distrib]
    apply gs
    intro j _
    rw [← mul_sub]
    exact gm (gx _) (gdiffpow (treeGood _) (treeGood _) ih _)

private noncomputable def slope (x : P n) : P n :=
  ∑ j : Degree n, X j * ((j.val : P n) * x^(j.val-1))
private noncomputable def curvature (x : P n) : P n :=
  ∑ j : Degree n, X j * ((j.val : P n) * ((j.val-1 : ℕ) : P n) * x^((j.val-1)-1))
private theorem slopeGood {x : P n} (hx : Good x) : Good (slope x) :=
  gs _ _ fun j _ => gm (gx _) (gm (gc _) (gp hx _))
private theorem curvatureGood {x : P n} (hx : Good x) : Good (curvature x) :=
  gs _ _ fun j _ => gm (gx _) (gm (gm (gc _) (gc _)) (gp hx _))

private theorem dsum (i : Degree n) (f : Degree n → P n) :
    D i (∑ j, X j * f j) = f i + ∑ j, X j * D i (f j) := by
  classical
  simp [D, map_sum, pderiv_mul, pderiv_X, Finset.sum_add_distrib, Pi.single_apply, ite_mul, mul_ite, add_comm]
private theorem dtrees (i : Degree n) (h : ℕ) :
    D i (trees n (h+1)) = trees n h ^ i.val + slope (trees n h) * D i (trees n h) := by
  rw [trees, dsum]
  simp only [D, pderiv_pow, slope, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring
private theorem dslope (i : Degree n) (x : P n) :
    D i (slope x) = (i.val : P n) * x^(i.val-1) + curvature x * D i x := by
  rw [slope, dsum]
  simp only [D, pderiv_mul, pderiv_pow, Derivation.map_natCast, zero_mul, zero_add,
    curvature, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring
private theorem ddtrees (i j : Degree n) (h : ℕ) :
    let x := trees n h
    D j (D i (trees n (h+1))) =
      (i.val : P n)*x^(i.val-1)*D j x + (j.val : P n)*x^(j.val-1)*D i x +
      curvature x * (D i x * D j x) + slope x * D j (D i x) := by
  dsimp only
  rw [dtrees]
  simp only [D, map_add, pderiv_pow, pderiv_mul]
  rw [show pderiv j (slope (trees n h)) = _ from dslope j _]
  ring

private theorem gtrans {x y z : P n} (h₁ : Good (x-y)) (h₂ : Good (y-z)) :
    Good (x-z) := by
  convert ga h₁ h₂ using 1 <;> ring

/-- Each singly marked tree has one distinguished vertex at some remaining height. -/
private theorem singleBound (i : Degree n) (h : ℕ) (y : P n)
    (hy : Good y) (hyx : Good (y-trees n h)) :
    Good (y^i.val * D 0 (trees n h) - D i (trees n h)) := by
  induction h with
  | zero => simpa [trees, D] using (gz (n := n))
  | succ h ih =>
    have hyz := gtrans hyx (treeGrow h)
    have remainder := ih hyz
    have lead := gdiffpow hy (treeGood _) hyz i.val
    simp only [dtrees, Fin.val_zero, pow_zero]
    convert ga lead (gm (slopeGood (treeGood h)) remainder) using 1 <;> ring

private theorem crossBound (a b c : Degree n) (hc : c.val = a.val+b.val)
    (h : ℕ) (y : P n) (hy : Good y) (hyx : Good (y-trees n h)) :
    let x := trees n h
    Good (D c x + y^(a.val+b.val)*D 0 x - y^b.val*D a x - y^a.val*D b x) := by
  dsimp only
  induction h with
  | zero => simpa [trees, D] using (gz (n := n))
  | succ h ih =>
    have hyz := gtrans hyx (treeGrow h)
    have lead := gm (gdiffpow hy (treeGood _) hyz a.val) (gdiffpow hy (treeGood _) hyz b.val)
    have remainder := gm (slopeGood (treeGood h)) (ih hyz)
    simp only [dtrees, Fin.val_zero, pow_zero, hc, pow_add] at *
    convert ga lead remainder using 1 <;> ring

private theorem covariance (a b c : Degree n) (hc : c.val = a.val+b.val) (h : ℕ) :
    let x := trees n h
    Good (D 0 x * D c x - D a x * D b x) := by
  dsimp only
  induction h with
  | zero => simpa [trees, D] using (gz (n := n))
  | succ h ih =>
    let x := trees n h
    have hs : Good (slope x) := slopeGood (treeGood h)
    have hcross := crossBound a b c hc h x (treeGood _) (by simpa [x] using (gz (n := n)))
    dsimp only at hcross
    have bound := ga (gm hs hcross) (gm (gm hs hs) ih)
    dsimp only [x] at *
    simp only [dtrees, Fin.val_zero, pow_zero, hc, pow_add] at *
    convert bound using 1 <;> ring

private theorem doubleBound (a b c : Degree n)
    (ha : 0 < a.val) (hb : 0 < b.val) (hc : c.val = a.val+b.val) (h : ℕ) :
    let x := trees n h
    Good (D 0 (D c x) - D b (D a x)) := by
  dsimp only
  induction h with
  | zero => simpa [trees, D] using (gz (n := n))
  | succ h ih =>
    let x := trees n h
    have hx : Good x := treeGood h
    have heq : Good (x-x) := by simpa using (gz (n := n))
    have ancA := gm (gm (gc a.val) (gp hx (a.val-1))) (singleBound b h x hx heq)
    have ancB := gm (gm (gc b.val) (gp hx (b.val-1))) (singleBound a h x hx heq)
    have separate := gm (curvatureGood hx) (covariance a b c hc h)
    have remainder := gm (slopeGood hx) ih
    try dsimp only at separate
    have powA : x^(a.val-1) * x^b.val = x^(c.val-1) := by rw [← pow_add]; congr 1 <;> omega
    have powB : x^(b.val-1) * x^a.val = x^(c.val-1) := by rw [← pow_add]; congr 1 <;> omega
    change Good (D 0 (D c (trees n (h+1))) - D b (D a (trees n (h+1))))
    rw [ddtrees, ddtrees]
    try dsimp only
    simp only [Fin.val_zero, Nat.cast_zero, zero_mul, add_zero]
    convert ga (ga ancA ancB) (ga separate remainder) using 1
    rw [show (c.val : P n) = (a.val : P n) + (b.val : P n) by exact_mod_cast hc]
    linear_combination -((a.val : P n) * D 0 x) * powA - ((b.val : P n) * D 0 x) * powB

private theorem commute (i j : Degree n) (p : P n) : D j (D i p) = D i (D j p) := by
  classical
  by_cases hij : i = j
  · subst j; rfl
  ext m
  simp [D, coeff_pderiv, Finsupp.single_apply, hij, Ne.symm hij, add_right_comm,
    mul_right_comm]

private theorem markPerm {d e : List (Degree n)} (hp : d.Perm e) (p : P n) :
    mark d p = mark e p := by
  apply hp.foldl_eq'
  intro i _ j _ q
  exact commute i j q

private theorem markBound (rest : List (Degree n)) (p q : P n) (hp : Good (p-q)) :
    Good (mark rest p - mark rest q) := by
  induction rest generalizing p q with
  | nil => exact hp
  | cons i rest ih =>
    apply ih
    simpa [D] using gd hp i

private theorem coverCDF {d e : List (Degree n)} (s : Split d e) (t : ℝ) :
    heightCDF e t ≤ heightCDF d t := by
  obtain ⟨a,b,c,rest,ha,hb,hc,hd,he⟩ := s
  unfold heightCDF
  split
  · exact le_rfl
  · apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast (show coeff 0 (mark e (trees n (⌊t⌋₊+1))) ≤ coeff 0 (mark d (trees n (⌊t⌋₊+1))) from by
      rw [markPerm he, markPerm hd]
      have hh := markBound rest _ _ (doubleBound a b c ha hb hc (⌊t⌋₊+1))
      simpa only [coeff_sub, sub_nonneg, mark, List.foldl_cons, D] using hh 0)

end OMA.TreeHeightProof

theorem OMA.solution : type_of% @OMA.S_arxiv_2107_09726.main := by
  intro n d e hn hd he hds hes h t
  clear hn hd he hds hes
  induction h with
  | refl => exact le_rfl
  | tail _ hs ih =>
    rcases hs with hp | hs
    · simpa only [S_arxiv_2107_09726.heightCDF, OMA.TreeHeightProof.markPerm hp] using ih
    · exact (OMA.TreeHeightProof.coverCDF hs t).trans ih
