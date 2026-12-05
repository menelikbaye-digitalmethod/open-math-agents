import OMAStatements.S_oeis_a374883

namespace OMA.S_oeis_a374883
open scoped BigOperators

private def coordinates (x y z : ℝ) (j : Fin 3) : ℝ :=
  match j.val with
  | 0 => x
  | 1 => y
  | _ => z

private noncomputable def circuit (width height : ℝ) (i : Fin 6) : Point :=
  match i.val with
  | 0 | 3 => coordinates (1/2) height (1/2)
  | 1 => coordinates ((1-width)/2) 0 ((1+width)/2)
  | 2 => coordinates ((1+width)/2) 0 ((1-width)/2)
  | 4 => coordinates ((1+width)/2) 0 ((1+width)/2)
  | _ => coordinates ((1-width)/2) 0 ((1-width)/2)

private theorem cases_coordinate (j : Fin 3) : j = 0 ∨ j = 1 ∨ j = 2 := by revert j; decide
private theorem cases_link (i : Fin 6) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by revert i; decide
private theorem next0 : next 0 = 1 := by decide
private theorem next1 : next 1 = 2 := by decide
private theorem next2 : next 2 = 3 := by decide
private theorem next3 : next 3 = 4 := by decide
private theorem next4 : next 4 = 5 := by decide
private theorem next5 : next 5 = 0 := by decide

private theorem circuit_covers (r h : ℝ) (hr : 1 < r) (hh : 0 < h)
    (equation : h * (r-1) = r) : CoversCube (circuit r h) := by
  have hr0 : 0 < r := by linarith
  have hInvPos : 0 < 1 / r := one_div_pos.mpr hr0
  have hInvLt : 1 / r < 1 := (div_lt_iff₀ hr0).mpr (by simpa using hr)
  have hMul : r⁻¹ * r = 1 := inv_mul_cancel₀ hr0.ne'
  have hHeight : (1-r⁻¹) * h = 1 := by
    calc
      (1-r⁻¹) * h = (h * (r-1)) / r := by field_simp
      _ = 1 := by rw [equation, div_self hr0.ne']
  refine ⟨?_, ?_⟩
  · intro i he
    rcases cases_link i with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      first
      | have eq := congrFun he (1 : Fin 3)
        norm_num [circuit, coordinates, next0, next1, next2, next3, next4, next5] at eq
        linarith
      | have eq := congrFun he (0 : Fin 3)
        norm_num [circuit, coordinates, next0, next1, next2, next3, next4, next5] at eq
        linarith
  · intro v
    cases a : v 0 <;> cases b : v 1 <;> cases c : v 2
    · refine ⟨4, (1+1/r)/2, by linarith, by linarith, ?_⟩
      intro j
      rcases cases_coordinate j with rfl | rfl | rfl <;> norm_num [circuit, coordinates, next0, next1, next2, next3, next4, next5, a, b, c] <;> nlinarith [hMul]
    · refine ⟨1, (1-1/r)/2, by linarith, by linarith, ?_⟩
      intro j
      rcases cases_coordinate j with rfl | rfl | rfl <;> norm_num [circuit, coordinates, next0, next1, next2, next3, next4, next5, a, b, c] <;> nlinarith [hMul]
    · refine ⟨5, 1-1/r, by linarith, by linarith, ?_⟩
      intro j
      rcases cases_coordinate j with rfl | rfl | rfl <;> norm_num [circuit, coordinates, next0, next1, next2, next3, next4, next5, a, b, c] <;> nlinarith [hMul,hHeight]
    · refine ⟨0, 1/r, by linarith, by linarith, ?_⟩
      intro j
      rcases cases_coordinate j with rfl | rfl | rfl <;> norm_num [circuit, coordinates, next0, next1, next2, next3, next4, next5, a, b, c] <;> nlinarith [hMul,hHeight]
    · refine ⟨1, (1+1/r)/2, by linarith, by linarith, ?_⟩
      intro j
      rcases cases_coordinate j with rfl | rfl | rfl <;> norm_num [circuit, coordinates, next0, next1, next2, next3, next4, next5, a, b, c] <;> nlinarith [hMul]
    · refine ⟨4, (1-1/r)/2, by linarith, by linarith, ?_⟩
      intro j
      rcases cases_coordinate j with rfl | rfl | rfl <;> norm_num [circuit, coordinates, next0, next1, next2, next3, next4, next5, a, b, c] <;> nlinarith [hMul]
    · refine ⟨2, 1-1/r, by linarith, by linarith, ?_⟩
      intro j
      rcases cases_coordinate j with rfl | rfl | rfl <;> norm_num [circuit, coordinates, next0, next1, next2, next3, next4, next5, a, b, c] <;> nlinarith [hMul,hHeight]
    · refine ⟨3, 1/r, by linarith, by linarith, ?_⟩
      intro j
      rcases cases_coordinate j with rfl | rfl | rfl <;> norm_num [circuit, coordinates, next0, next1, next2, next3, next4, next5, a, b, c] <;> nlinarith [hMul,hHeight]

set_option maxHeartbeats 800000 in
private theorem circuit_length (r h : ℝ) :
    length (circuit r h) = 4 * Real.sqrt (h^2+r^2/2) + 2 * Real.sqrt (2*r^2) := by
  have side (i : Fin 6) :
      (∑ j : Fin 3, (circuit r h (next i) j - circuit r h i j)^2) =
        if i.val = 1 ∨ i.val = 4 then 2*r^2 else h^2+r^2/2 := by
    rcases cases_link i with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [circuit, coordinates, next, Fin.sum_univ_succ] <;> ring
  simp only [length, side, Fin.sum_univ_succ, Fin.val_succ, Fin.val_zero]
  norm_num only [Nat.add_zero, Nat.reduceAdd, Nat.reduceEqDiff, true_or, false_or, or_false, if_true, if_false]
  ring

private noncomputable def phi : ℝ := (1 + Real.sqrt 5) / 2

/-- The published six-link circuit admits a strict improvement in Euclidean length. -/
theorem shorter_than_published :
    CoversCube (circuit phi (1+phi)) ∧
      CoversCube (circuit 2 2) ∧ length (circuit 2 2) < length (circuit phi (1+phi)) := by
  have h₀ : (11 : ℝ)/5 < Real.sqrt 5 :=
    (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hg : (8 : ℝ)/5 < phi := by unfold phi; linarith
  have hg2 : phi^2 = phi + 1 := by
    unfold phi
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]
  refine ⟨circuit_covers _ _ (by linarith) (by linarith) (by nlinarith),
    circuit_covers 2 2 (by norm_num) (by norm_num) (by norm_num), ?_⟩
  have hsl : (14 : ℝ)/5 < Real.sqrt ((1+phi)^2 + phi^2/2) := by
    apply (Real.lt_sqrt (by norm_num)).mpr
    nlinarith [sq_nonneg (phi - 8/5)]
  have hd : (9 : ℝ)/4 < Real.sqrt (2*phi^2) := by
    apply (Real.lt_sqrt (by norm_num)).mpr
    nlinarith [sq_nonneg (phi - 8/5)]
  have h6 : Real.sqrt 6 < (49 : ℝ)/20 :=
    (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  have h8 : Real.sqrt 8 < (283 : ℝ)/100 :=
    (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  rw [circuit_length, circuit_length]
  norm_num only [show (2 : ℝ)^2 + 2^2/2 = 6 by norm_num, show 2*(2 : ℝ)^2 = 8 by norm_num]
  linarith


private def bit (x : Bool) : ℝ := if x then 1 else 0

/-- Extending an edge past a cube corner stays in the exterior orthant
associated with that corner. -/
private theorem intersecting_rays_same_corner
    {p q r s : Fin 3 → Bool} {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (he : ∀ j, bit (q j) + u*(bit (q j) - bit (p j)) =
      bit (r j) + v*(bit (r j) - bit (s j))) : q = r := by
  funext j
  have eq := he j
  cases hp : p j <;> cases hq : q j <;> cases hr : r j <;> cases hs : s j <;>
    simp [bit, hp, hq, hr, hs] at eq ⊢ <;> linarith

private theorem differing_coordinate {x y : Fin 3 → Bool} (h : x ≠ y) :
    ∃ j, x j ≠ y j := by
  by_contra hnone
  push Not at hnone
  exact h (funext hnone)

set_option maxHeartbeats 1600000 in
/-- A middle link meeting a fresh corner between two double links forces
the two remote corners of the double links to coincide. -/
private theorem middle_link_forces_repeat
    {p q a r s : Fin 3 → Bool} (har : a ≠ r) (haq : a ≠ q)
    (hpr : p ≠ r) (hsq : s ≠ q)
    {l u v : ℝ} (hl : 0 < l) (hl' : l < 1) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (he : ∀ j, bit (a j) = (1-l)*bit (q j) + l*bit (r j) +
      u*(bit (q j) - bit (p j)) + v*(bit (r j) - bit (s j))) : p = s := by
  have up : 0 < u := by
    obtain ⟨j, h⟩ := differing_coordinate har
    have eq := he j
    cases hp : p j <;> cases hq : q j <;> cases ha : a j <;> cases hr : r j <;>
      cases hs : s j <;> simp [bit, hp,hq,ha,hr,hs] at h eq <;> linarith
  have vp : 0 < v := by
    obtain ⟨j, h⟩ := differing_coordinate haq
    have eq := he j
    cases hp : p j <;> cases hq : q j <;> cases ha : a j <;> cases hr : r j <;>
      cases hs : s j <;> simp [bit, hp,hq,ha,hr,hs] at h eq <;> linarith
  have ul : u = l := by
    obtain ⟨j, h⟩ := differing_coordinate hsq
    have eq := he j
    cases hp : p j <;> cases hq : q j <;> cases ha : a j <;> cases hr : r j <;>
      cases hs : s j <;> simp [bit, hp,hq,ha,hr,hs] at h eq <;> linarith
  have vl : v = 1-l := by
    obtain ⟨j, h⟩ := differing_coordinate hpr
    have eq := he j
    cases hp : p j <;> cases hq : q j <;> cases ha : a j <;> cases hr : r j <;>
      cases hs : s j <;> simp [bit, hp,hq,ha,hr,hs] at h eq <;> linarith
  funext j
  have eq := he j
  rw [ul,vl] at eq
  cases hp : p j <;> cases hq : q j <;> cases ha : a j <;> cases hr : r j <;>
    cases hs : s j <;> simp [bit, hp,hq,ha,hr,hs] at eq ⊢ <;> linarith


private noncomputable def flankLength (a b c u t : ℝ) : ℝ :=
  t * Real.sqrt c + (1+u) * Real.sqrt (a + 2*b*t + c*t^2)

/-- A bridge with a product of at least one on a flank costs more than
three and a half on that flank, including the extension of the double link. -/
private theorem flank_long_of_product_ge_one
    {a b c u t : ℝ} (ha : 1 ≤ a) (hb : 0 ≤ b) (hc : 1 ≤ c)
    (hu : 0 ≤ u) (ht : 0 ≤ t) (hprod : 1 ≤ u*t) :
    (7 : ℝ)/2 ≤ flankLength a b c u t := by
  have hnorm : (7 : ℝ)/10*(1+t) ≤ Real.sqrt (a+2*b*t+c*t^2) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith [sq_nonneg (t-1), mul_nonneg hb ht, mul_nonneg (sub_nonneg.mpr hc) (sq_nonneg t)]
  have hs : 1 ≤ Real.sqrt c := Real.le_sqrt_of_sq_le (by nlinarith)
  have hamgm : (21 : ℝ)/10 ≤ (7/10)*u+(17/10)*t := by
    by_contra! h
    have hm := mul_nonneg
        (show 0 ≤ (7/10)*u+(17/10)*t+(21/10) by positivity)
        (sub_nonneg.mpr h.le)
    nlinarith [sq_nonneg ((7/10)*u-(17/10)*t)]
  unfold flankLength
  nlinarith [mul_le_mul_of_nonneg_left hs ht,
    mul_le_mul_of_nonneg_left hnorm (show 0 ≤ 1+u by positivity)]

/-- With a positive dot product between the two cube directions, a flank
with product at least one half already has the same lower bound. -/
private theorem flank_long_of_positive_dot
    {a b c u t : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 2 ≤ c)
    (hu : 0 ≤ u) (ht : 0 ≤ t) (hprod : (1 : ℝ)/2 ≤ u*t) :
    (7 : ℝ)/2 ≤ flankLength a b c u t := by
  have hnorm : 1+t ≤ Real.sqrt (a+2*b*t+c*t^2) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith [mul_nonneg (sub_nonneg.mpr hb) ht,
      mul_nonneg (show 0 ≤ c-1 by linarith) (sq_nonneg t)]
  have hs : (7 : ℝ)/5 ≤ Real.sqrt c := Real.le_sqrt_of_sq_le (by nlinarith)
  have hamgm : (2 : ℝ) ≤ u+(12/5)*t := by
    by_contra! h
    have hm := mul_nonneg
      (show 0 ≤ u+(12/5)*t+2 by positivity)
      (sub_nonneg.mpr h.le)
    nlinarith [sq_nonneg (u-(12/5)*t)]
  unfold flankLength
  nlinarith [mul_le_mul_of_nonneg_left hs ht,
    mul_le_mul_of_nonneg_left hnorm (show 0 ≤ 1+u by positivity)]

private noncomputable def diagonalBridge (u : ℝ) : ℝ :=
  Real.sqrt 2 * u⁻¹ + 2*(1+u)*Real.sqrt (1+u⁻¹^2/2)

private theorem diagonalBridge_lower {u : ℝ} (hu : 0 < u) :
    (627 : ℝ)/100 ≤ diagonalBridge u := by
  let t := u⁻¹
  have ht : 0 < t := inv_pos.mpr hu
  have hut : u*t = 1 := mul_inv_cancel₀ hu.ne'
  have hs : (707 : ℝ)/500 ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  have hn : (17 : ℝ)/20+(93/250)*t ≤ Real.sqrt (1+t^2/2) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith [sq_nonneg ((17/20)*t-2*(93/250)), sq_nonneg t]
  have ham : (1913 : ℝ)/500 ≤ (17/10)*u+(1079/500)*t := by
    by_contra! h
    have hm := mul_nonneg
      (show 0 ≤ (17/10)*u+(1079/500)*t+(1913/500) by positivity)
      (sub_nonneg.mpr h.le)
    nlinarith [sq_nonneg ((17/10)*u-(1079/500)*t)]
  change (627 : ℝ)/100 ≤ Real.sqrt 2*t + 2*(1+u)*Real.sqrt (1+t^2/2)
  nlinarith [mul_le_mul_of_nonneg_right hs ht.le,
    mul_le_mul_of_nonneg_left hn (show 0 ≤ 2*(1+u) by positivity)]

private theorem diagonalBridge_high {u : ℝ} (hu : (4 : ℝ)/3 ≤ u) :
    (63 : ℝ)/10 ≤ diagonalBridge u := by
  have hp : 0 < u := by linarith
  let t := u⁻¹
  have ht : 0 < t := inv_pos.mpr hp
  have hut : u*t = 1 := mul_inv_cancel₀ hp.ne'
  have hs : (7 : ℝ)/5 ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  have hn : (9 : ℝ)/10+(3/10)*t ≤ Real.sqrt (1+t^2/2) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith [sq_nonneg ((9/10)*t-2*(3/10)), sq_nonneg t]
  have ht₁ : t ≤ (3 : ℝ)/4 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) ht.le]
  have hsum : (39 : ℝ)/10 ≤ (9/5)*u+2*t := by
    have hm := mul_nonneg (sub_nonneg.mpr hu)
      (show 0 ≤ (9 : ℝ)/5-(3/2)*t by linarith)
    nlinarith
  change (63 : ℝ)/10 ≤ Real.sqrt 2*t + 2*(1+u)*Real.sqrt (1+t^2/2)
  nlinarith [mul_le_mul_of_nonneg_right hs ht.le,
    mul_le_mul_of_nonneg_left hn (show 0 ≤ 2*(1+u) by positivity)]

private theorem diagonalBridge_comparison :
    diagonalBridge (9/8) < (157 : ℝ)/25 := by
  have hs : Real.sqrt 2 < (14143 : ℝ)/10000 :=
    (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  have ht : Real.sqrt (113/81) < (11812 : ℝ)/10000 :=
    (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  unfold diagonalBridge
  norm_num at *
  linarith


private abbrev Corner := Fin 3 → Bool

private def atMark (x y : Point) (a : Corner) (t : ℝ) : Prop :=
  ∀ j, bit (a j) = (1-t)*x j+t*y j

private theorem equal_marks {x y : Point} {a b : Corner} {t : ℝ}
    (ha : atMark x y a t) (hb : atMark x y b t) : a = b := by
  funext i
  have e := (ha i).trans (hb i).symm
  cases ha' : a i <;> cases hb' : b i <;>
    simp [bit,ha',hb'] at e ⊢

private theorem no_strict_between {a b c : Corner} (hab : a ≠ b) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1)
    (hc : ∀ j, bit (c j) = (1-t)*bit (a j)+t*bit (b j)) : False := by
  obtain ⟨j, h⟩ := differing_coordinate hab
  have eq := hc j
  cases ha' : a j <;> cases hb' : b j <;> cases hc' : c j <;>
    simp [bit,ha',hb',hc'] at h eq <;> linarith

private theorem no_three_ordered {x y : Point} {a b c : Corner} (hac : a ≠ c)
    {s t u : ℝ} (ha : atMark x y a s) (hb : atMark x y b t)
    (hc : atMark x y c u) (hst : s < t) (htu : t < u) : False := by
  have hsu : s < u := hst.trans htu
  let weight := (t-s)/(u-s)
  have hw0 : 0 < weight := div_pos (sub_pos.mpr hst) (sub_pos.mpr hsu)
  have hw1 : weight < 1 := (div_lt_iff₀ (sub_pos.mpr hsu)).mpr (by linarith)
  apply no_strict_between hac hw0 hw1 (c := b)
  intro j
  rw [ha j,hb j,hc j]
  dsimp [weight]
  field_simp [sub_ne_zero.mpr hsu.ne'] <;> ring

private theorem no_three_on_link {x y : Point} {a b c : Corner} (hab : a ≠ b)
    (hbc : b ≠ c) (hac : a ≠ c) {s t u : ℝ} (ha : atMark x y a s)
    (hb : atMark x y b t) (hc : atMark x y c u) : False := by
  have hst : s ≠ t := fun e => hab (equal_marks (e ▸ ha) hb)
  have htu : t ≠ u := fun e => hbc (equal_marks (e ▸ hb) hc)
  have hsu : s ≠ u := fun e => hac (equal_marks (e ▸ ha) hc)
  rcases lt_or_gt_of_ne hst with st | ts
  · rcases lt_or_gt_of_ne htu with tu | ut
    · exact no_three_ordered hac ha hb hc st tu
    · rcases lt_or_gt_of_ne hsu with su | us
      · exact no_three_ordered hab ha hc hb su ut
      · exact no_three_ordered hbc.symm hc ha hb us st
  · rcases lt_or_gt_of_ne hsu with su | us
    · exact no_three_ordered hbc hb ha hc ts su
    · rcases lt_or_gt_of_ne htu with tu | ut
      · exact no_three_ordered hab.symm hb hc ha tu us
      · exact no_three_ordered hac.symm hc hb ha ut ts

private theorem endpoint_after {x y : Point} {a b : Corner} {s t : ℝ}
    (ha : atMark x y a s) (hb : atMark x y b t) (hst : s < t) (ht : t ≤ 1) :
    ∃ u : ℝ, 0 ≤ u ∧
      ∀ i, y i = bit (b i)+u*(bit (b i)-bit (a i)) := by
  refine ⟨(1-t)/(t-s), div_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hst.le), ?_⟩
  have hne : t-s ≠ 0 := sub_ne_zero.mpr hst.ne'
  intro i
  rw [ha i,hb i]
  field_simp
  ring

private theorem endpoint_before {x y : Point} {a b : Corner} {s t : ℝ}
    (ha : atMark x y a s) (hb : atMark x y b t) (hst : s < t) (hs : 0 ≤ s) :
    ∃ u : ℝ, 0 ≤ u ∧
      ∀ i, x i = bit (a i)+u*(bit (a i)-bit (b i)) := by
  refine ⟨s/(t-s), div_nonneg hs (sub_nonneg.mpr hst.le), ?_⟩
  have hne : t-s ≠ 0 := sub_ne_zero.mpr hst.ne'
  intro i
  rw [ha i,hb i]
  field_simp
  ring

private theorem two_double_links {x y z : Point} {a b c d : Corner}
    {s t u v : ℝ} (ha : atMark x y a s) (hb : atMark x y b t)
    (hc : atMark y z c u) (hd : atMark y z d v)
    (hst : s < t) (ht : t ≤ 1) (huv : u < v) (hu : 0 ≤ u) : b = c := by
  obtain ⟨ξ,hξ,hxy⟩ := endpoint_after ha hb hst ht
  obtain ⟨η,hη,hyz⟩ := endpoint_before hc hd huv hu
  exact intersecting_rays_same_corner hξ hη (fun i => (hxy i).symm.trans (hyz i))

private theorem three_links_repeat {w x y z : Point} {a b c d e : Corner}
    {s t u v k : ℝ} (ha : atMark w x a s) (hb : atMark w x b t)
    (hc : atMark x y c u) (hd : atMark y z d v) (he : atMark y z e k)
    (hst : s < t) (ht : t ≤ 1) (hvk : v < k) (hv : 0 ≤ v)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    c = b ∨ c = d ∨ a = d ∨ e = b ∨ a = e := by
  obtain ⟨ξ,hξ,hx⟩ := endpoint_after ha hb hst ht
  obtain ⟨η,hη,hy⟩ := endpoint_before hd he hvk hv
  by_cases hcb : c = b
  · exact Or.inl hcb
  by_cases hcd : c = d
  · exact Or.inr (Or.inl hcd)
  by_cases had : a = d
  · exact Or.inr (Or.inr (Or.inl had))
  by_cases heb : e = b
  · exact Or.inr (Or.inr (Or.inr (Or.inl heb)))
  have u0 : 0 < u := by
    by_contra! h
    have e0 : u = 0 := le_antisymm h hu0
    apply hcb
    apply intersecting_rays_same_corner (p := c) (s := a) (u := 0) (v := ξ)
      (by norm_num) hξ
    intro i
    have eq := hc i
    simpa [e0, hx i] using eq
  have u1 : u < 1 := by
    by_contra! h
    have e1 : u = 1 := le_antisymm hu1 h
    apply hcd
    apply intersecting_rays_same_corner (p := c) (s := e) (u := 0) (v := η)
      (by norm_num) hη
    intro i
    have eq := hc i
    simpa [e1, hy i] using eq
  refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
  apply middle_link_forces_repeat hcd hcb had heb u0 u1
    (mul_nonneg (sub_nonneg.mpr hu1) hξ) (mul_nonneg hu0 hη)
  intro i
  rw [hc i,hx i,hy i]
  ring

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000 in
private theorem opposite_doubles : ∀ count : Fin 6 → Fin 3,
    (∑ i, (count i).val) = 8 →
    (∀ i, count i = 2 → count (next i) ≠ 2) →
    (∀ i, count i = 2 → count (next (next i)) = 2 → count (next i) = 0) →
    ∃ i, ∀ j : Fin 6, count (i+j) = if j.val%3 = 0 then 2 else 1 := by
  decide +kernel


private theorem next_ne_self (i : Fin 6) : i ≠ next i := by revert i; decide
private theorem next_twice_ne_self (i : Fin 6) : i ≠ next (next i) := by revert i; decide

private theorem covering_order_pattern (p : Circuit) (h : CoversCube p) :
    ∃ (index : Corner → Fin 6) (param : Corner → ℝ),
      (∀ v, 0 ≤ param v ∧ param v ≤ 1 ∧ atMark (p (index v)) (p (next (index v))) v (param v)) ∧
      ∃ start : Fin 6, ∀ j : Fin 6,
        Fintype.card {v : Corner // index v = start+j} = if j.val%3 = 0 then 2 else 1 := by
  classical
  choose index param hzero hone hmark using h.2
  let Fiber := fun i : Fin 6 => {v : Corner // index v = i}
  have assigned (i : Fin 6) (a : Fiber i) : atMark (p i) (p (next i)) a.val (param a.val) := by
    intro j
    simpa only [a.property, bit] using (hmark a.val j).symm
  have diff {i j : Fin 6} (hij : i ≠ j) (a : Fiber i) (b : Fiber j) : a.val ≠ b.val := by
    intro e
    exact hij (a.property.symm.trans ((congrArg index e).trans b.property))
  have atMostTwo (i : Fin 6) : Fintype.card (Fiber i) ≤ 2 := by
    by_contra! hlarge
    let embed : Fin 3 ↪ Fiber i :=
      (Fin.castLEEmb (by omega)).trans (Fintype.equivFin (Fiber i)).symm.toEmbedding
    have different (a b : Fin 3) (hne : a ≠ b) : (embed a).val ≠ (embed b).val :=
      fun e => hne (embed.injective (Subtype.ext e))
    exact no_three_on_link (different 0 1 (by decide)) (different 1 2 (by decide))
      (different 0 2 (by decide)) (assigned i (embed 0)) (assigned i (embed 1)) (assigned i (embed 2))
  let count (i : Fin 6) : Fin 3 := ⟨Fintype.card (Fiber i), by have := atMostTwo i; omega⟩
  have paired (i : Fin 6) (hi : count i = 2) :
      ∃ a b : Fiber i, param a.val < param b.val := by
    have card : 2 ≤ Fintype.card (Fiber i) := by
      have eq := congrArg Fin.val hi
      exact eq.ge
    let embed : Fin 2 ↪ Fiber i := (Fin.castLEEmb card).trans (Fintype.equivFin (Fiber i)).symm.toEmbedding
    let a := embed 0
    let b := embed 1
    have neq : param a.val ≠ param b.val := by
      intro e
      have ea := assigned i a
      rw [e] at ea
      exact (by decide : (0 : Fin 2) ≠ 1) (embed.injective (Subtype.ext (equal_marks ea (assigned i b))))
    exact (lt_or_gt_of_ne neq).elim (fun e => ⟨a,b,e⟩) (fun e => ⟨b,a,e⟩)
  have total : (∑ i, (count i).val) = 8 := by
    change (∑ i, Fintype.card (Fiber i)) = 8
    have eq := Fintype.card_congr (Equiv.sigmaFiberEquiv index)
    rw [Fintype.card_sigma] at eq
    exact eq.trans (by norm_num [Fintype.card_fun])
  have adjacent (i : Fin 6) (h₁ : count i = 2) (h₂ : count (next i) = 2) : False := by
    obtain ⟨a,b,hab⟩ := paired i h₁
    obtain ⟨c,d,hcd⟩ := paired (next i) h₂
    exact diff (next_ne_self i) b c (two_double_links (assigned i a) (assigned i b)
      (assigned (next i) c) (assigned (next i) d) hab (hone b.val) hcd (hzero c.val))
  have distanceTwo (i : Fin 6) (h₁ : count i = 2) (h₂ : count (next (next i)) = 2) :
      count (next i) = 0 := by
    by_contra! nonzero
    have hp : 0 < Fintype.card (Fiber (next i)) := by
      apply Nat.pos_of_ne_zero
      intro eq
      exact nonzero (Fin.ext eq)
    let c := Classical.choice (Fintype.card_pos_iff.mp hp)
    obtain ⟨a,b,hab⟩ := paired i h₁
    obtain ⟨d,e,hde⟩ := paired (next (next i)) h₂
    rcases three_links_repeat (assigned i a) (assigned i b) (assigned _ c)
      (assigned _ d) (assigned _ e) hab (hone b.val) hde (hzero d.val)
      (hzero c.val) (hone c.val) with hc | hc | hc | hc | hc
    · exact diff (next_ne_self i) b c hc.symm
    · exact diff (next_ne_self (next i)) c d hc
    · exact diff (next_twice_ne_self i) a d hc
    · exact diff (next_twice_ne_self i) b e hc.symm
    · exact diff (next_twice_ne_self i) a e hc
  obtain ⟨start, hs⟩ := opposite_doubles count total adjacent distanceTwo
  refine ⟨index, param, fun v => ⟨hzero v, hone v, fun j => (hmark v j).symm⟩, start, ?_⟩
  intro j
  exact (congrArg Fin.val (hs j)).trans (by split <;> rfl)


/-- Two opposite face diagonals with a bridge at each end. The parameters
are the heights of the bridge bends above the opposite unit-cube face. -/
private def OppositeDiagonalBounds (p : Circuit) : Prop :=
  ∃ u v : ℝ, 0 < u ∧ 0 < v ∧
    length p = 2 * Real.sqrt 2 + diagonalBridge u + diagonalBridge v ∧
    (1 + max u v)^3 / (max u v)^2 ≤ boxVolume p

private theorem comparison_candidate :
    CoversCube (circuit (17/9) (17/8)) ∧
      length (circuit (17/9) (17/8)) =
        2*Real.sqrt 2 + 2*diagonalBridge (9/8) := by
  refine ⟨circuit_covers _ _ (by norm_num) (by norm_num) (by norm_num), ?_⟩
  have h1 : Real.sqrt ((17/8)^2 + (17/9)^2/2) = (17/8)*Real.sqrt (113/81) := by
    rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 17/8 by norm_num), ← Real.sqrt_mul (by positivity)]
    congr 1
    norm_num
  have h2 : Real.sqrt (2*(17/9)^2) = Real.sqrt 2*(17/9) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  rw [circuit_length,h1,h2]
  unfold diagonalBridge
  norm_num only [inv_div, show 1 + (8/9 : ℝ)^2/2 = 113/81 by norm_num]
  ring

private theorem comparison_is_short :
    length (circuit (17/9) (17/8)) < (31 : ℝ)/2 := by
  have h2 : Real.sqrt 2 < (71 : ℝ)/50 :=
    (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  rw [comparison_candidate.2]
  linarith [diagonalBridge_comparison]

private theorem volume_lower_for_shortest_diagonal
    {p : Circuit} (best : IsShortest p) (shape : OppositeDiagonalBounds p) :
    (343 : ℝ)/48 ≤ boxVolume p := by
  obtain ⟨u,v,hu,hv,lengthEq,vol⟩ := shape
  have hbest := best.2 _ comparison_candidate.1
  rw [lengthEq, comparison_candidate.2] at hbest
  have hu' : u < (4 : ℝ)/3 := by
    by_contra! h
    linarith [diagonalBridge_high h, diagonalBridge_lower hv, diagonalBridge_comparison]
  have hv' : v < (4 : ℝ)/3 := by
    by_contra! h
    linarith [diagonalBridge_high h, diagonalBridge_lower hu, diagonalBridge_comparison]
  let w := max u v
  have hw0 : 0 < w := hu.trans_le (le_max_left _ _)
  have hw1 : w ≤ (4 : ℝ)/3 := max_le hu'.le hv'.le
  refine le_trans ?_ vol
  change (343 : ℝ)/48 ≤ (1+w)^3/w^2
  apply (le_div_iff₀ (sq_pos_of_pos hw0)).mpr
  have eq : 48*(1+w)^3-343*w^2 = (4-3*w)*(-16*w^2+45*w+12) := by ring
  have hf : 0 ≤ -16*w^2+45*w+12 := by
    nlinarith [mul_nonneg hw0.le (sub_nonneg.mpr hw1)]
  nlinarith [mul_nonneg (show 0 ≤ 4-3*w by linarith) hf]

private theorem phi_volume_lt_lower_bound :
    (7 + 3 * Real.sqrt 5)/2 < (343 : ℝ)/48 := by
  have h5 : Real.sqrt 5 < (9 : ℝ)/4 :=
    (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  linarith

/-- The remaining geometric classification suffices to refute the claimed
least volume. The classification only needs to cover circuits below 15.5. -/
theorem refute_of_short_classification
    (classify : ∀ p : Circuit, CoversCube p → length p < (31 : ℝ)/2 →
      OppositeDiagonalBounds p) :
    ¬ IsLeast {v : ℝ | ∃ p : Circuit, IsShortest p ∧ boxVolume p = v}
      ((7 + 3 * Real.sqrt 5) / 2) := by
  rintro ⟨⟨p, hp, he⟩, -⟩
  have short := (hp.2 _ comparison_candidate.1).trans_lt comparison_is_short
  have vol := volume_lower_for_shortest_diagonal hp (classify p hp.1 short)
  rw [he] at vol
  exact (not_lt_of_ge vol) phi_volume_lt_lower_bound


private def cornerPoint (a : Corner) : Point := fun j => bit (a j)

private def rayEndpoint (x : Point) (p q : Corner) (s : ℝ) : Prop :=
  ∀ j, x j = bit (q j) + s*(bit (q j)-bit (p j))

/-- Moving a middle bend past a marked corner gives a linear relation in
the two new nonnegative variables u and u*s. -/
private theorem bend_beyond_mark {x m : Point} {p q a : Corner} {s τ : ℝ}
    (hα : a ≠ q) (hs : 0 ≤ s) (hτ : 0 ≤ τ) (hτ' : τ ≤ 1)
    (ray : rayEndpoint x p q s) (mark : atMark x m a τ) :
    ∃ u : ℝ, 0 ≤ u ∧ ∀ j,
      m j = bit (a j)+u*(bit (a j)-bit (q j))+(u*s)*(bit (p j)-bit (q j)) := by
  have τpos : 0 < τ := by
    by_contra! e
    have zero : τ = 0 := le_antisymm e hτ
    apply hα
    apply intersecting_rays_same_corner (p := a) (s := p) (u := 0) (v := s)
      (by norm_num) hs
    intro j
    have eq := mark j
    simpa [zero, ray j] using eq
  have hn : τ ≠ 0 := τpos.ne'
  refine ⟨(1-τ)/τ, div_nonneg (sub_nonneg.mpr hτ') τpos.le, ?_⟩
  intro j
  have eq := mark j
  rw [ray j] at eq
  field_simp [hn]
  linear_combination -eq

private theorem reverse_mark {x m : Point} {a : Corner} {τ : ℝ}
    (h : atMark x m a τ) : atMark m x a (1-τ) := by
  intro j
  rw [h j]
  ring

private noncomputable def linkLength (x y : Point) : ℝ :=
  Real.sqrt (∑ j : Fin 3, (y j - x j)^2)

private noncomputable def cornerNormSq (a b : Corner) : ℝ :=
  ∑ j : Fin 3, (bit (b j) - bit (a j))^2

private noncomputable def cornerDot (q a p : Corner) : ℝ :=
  ∑ j : Fin 3, (bit (a j) - bit (q j))*(bit (p j) - bit (q j))

private theorem length_scale {x y a b : Point} {c : ℝ} (hc : 0 ≤ c)
    (e : ∀ j, y j-x j = c*(b j-a j)) :
    linkLength x y = c*linkLength a b := by
  unfold linkLength
  simp only [e, mul_pow, ← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

private theorem double_length_split {x y : Point} {p q : Corner} {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hx : rayEndpoint x q p s) (hy : rayEndpoint y p q t) :
    linkLength x y = (1+s+t)*Real.sqrt (cornerNormSq p q) := by
  apply length_scale (by positivity) (a := cornerPoint p) (b := cornerPoint q)
  intro j
  rw [hx j, hy j]
  simp only [cornerPoint]
  ring

private theorem side_length_split {x m : Point} {p q a : Corner} {u s : ℝ}
    (hu : 0 ≤ u) (ray : rayEndpoint x p q s)
    (bend : ∀ j, m j = bit (a j)+u*(bit (a j)-bit (q j))+(u*s)*(bit (p j)-bit (q j))) :
    s*Real.sqrt (cornerNormSq q p) + linkLength x m =
      flankLength (cornerNormSq q a) (cornerDot q a p) (cornerNormSq q p) u s := by
  have elength : linkLength x m = (1+u)*linkLength x (cornerPoint a) := by
    apply length_scale (by positivity)
    intro j
    rw [bend j, ray j]
    simp only [cornerPoint]
    ring
  rw [elength]
  unfold flankLength linkLength cornerNormSq cornerDot
  congr 1
  congr 1
  congr 1
  rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [ray j]
  simp only [cornerPoint]
  ring


private structure LinearRow where
  coeff : Fin 4 → ℤ
  const : ℤ

private def LinearRow.value (r : LinearRow) (x : Fin 4 → ℝ) : ℝ :=
  (∑ i, (r.coeff i : ℝ) * x i) + (r.const : ℝ)

private def LinearRow.zero : LinearRow := ⟨fun _ => 0, 0⟩

private def LinearRow.smul (z : ℤ) (r : LinearRow) : LinearRow :=
  ⟨fun i => z*r.coeff i, z*r.const⟩

private def LinearRow.add (r s : LinearRow) : LinearRow :=
  ⟨fun i => r.coeff i+s.coeff i, r.const+s.const⟩

private theorem LinearRow.value_zero (x : Fin 4 → ℝ) : LinearRow.zero.value x = 0 := by
  simp [LinearRow.value, LinearRow.zero]

private theorem LinearRow.value_smul (z : ℤ) (r : LinearRow) (x : Fin 4 → ℝ) :
    (r.smul z).value x = (z:ℝ)*r.value x := by
  simp [LinearRow.value, LinearRow.smul, Finset.mul_sum, mul_add, mul_assoc]

private theorem LinearRow.value_add (r s : LinearRow) (x : Fin 4 → ℝ) :
    (r.add s).value x = r.value x + s.value x := by
  simp [LinearRow.value, LinearRow.add, Finset.sum_add_distrib, add_mul]
  ring

private def rowCombination : List ℤ → List LinearRow → LinearRow
  | z::zs, r::rs => (r.smul z).add (rowCombination zs rs)
  | _, _ => LinearRow.zero

private theorem rowCombination_vanishes (z : List ℤ) (rows : List LinearRow) (x : Fin 4 → ℝ)
    (he : ∀ r ∈ rows, r.value x = 0) : (rowCombination z rows).value x = 0 := by
  induction z generalizing rows with
  | nil => exact LinearRow.value_zero x
  | cons w ws ih =>
    cases rows with
    | nil => exact LinearRow.value_zero x
    | cons r rs =>
      rw [rowCombination, LinearRow.value_add, LinearRow.value_smul,
        he r (by simp), ih rs (fun s hs => he s (by simp [hs]))]
      ring

private theorem positive_row_impossible {r : LinearRow} {x : Fin 4 → ℝ}
    (val : r.value x = 0) (hn : ∀ i, 0 ≤ x i)
    (hc : ∀ i, 0 ≤ r.coeff i) (ct : 0 < r.const) : False := by
  have pos : 0 ≤ ∑ i, (r.coeff i : ℝ)*x i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (by exact_mod_cast hc i) (hn i)
  have hp : (0 : ℝ) < r.const := by exact_mod_cast ct
  unfold LinearRow.value at val
  linarith

private theorem other_terms_nonpos {r : LinearRow} {x : Fin 4 → ℝ} {i : Fin 4}
    (val : r.value x = 0) (hn : ∀ j, 0 ≤ x j)
    (hc : ∀ j, j ≠ i → r.coeff j ≤ 0) :
    0 ≤ (r.coeff i : ℝ)*x i + (r.const : ℝ) := by
  have nonpos : (∑ j ∈ Finset.univ.erase i, (r.coeff j : ℝ)*x j) ≤ 0 :=
    Finset.sum_nonpos fun j hj =>
      mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hc j (Finset.ne_of_mem_erase hj)) (hn j)
  have he := Finset.sum_erase_add (Finset.univ : Finset (Fin 4))
    (fun j => (r.coeff j : ℝ)*x j) (Finset.mem_univ i)
  unfold LinearRow.value at val
  linarith

private theorem row_forces_zero {r : LinearRow} {x : Fin 4 → ℝ} {i : Fin 4}
    (val : r.value x = 0) (hn : ∀ j, 0 ≤ x j)
    (hc : ∀ j, j ≠ i → r.coeff j ≤ 0) (hneg : r.coeff i < 0) (ct : r.const ≤ 0) :
    x i = 0 := by
  have hp := other_terms_nonpos val hn hc
  have ha : (r.coeff i : ℝ) < 0 := by exact_mod_cast hneg
  have hb : (r.const : ℝ) ≤ 0 := by exact_mod_cast ct
  by_contra h
  have hx : 0 < x i := lt_of_le_of_ne (hn i) (Ne.symm h)
  linarith [mul_neg_of_neg_of_pos ha hx]

private theorem row_forces_lower {r : LinearRow} {x : Fin 4 → ℝ} {i : Fin 4} {lower : ℝ}
    (val : r.value x = 0) (hn : ∀ j, 0 ≤ x j)
    (hc : ∀ j, j ≠ i → r.coeff j ≤ 0) (hpos : 0 < r.coeff i)
    (ct : (r.const : ℝ) ≤ -lower*(r.coeff i : ℝ)) : lower ≤ x i := by
  have hp := other_terms_nonpos val hn hc
  have ha : (0 : ℝ) < r.coeff i := by exact_mod_cast hpos
  by_contra! e
  nlinarith [mul_pos ha (sub_pos.mpr e)]

private def variableRow (i : Fin 4) : LinearRow :=
  ⟨fun j => if j=i then 1 else 0, 0⟩

private theorem variableRow_value (i : Fin 4) (x : Fin 4 → ℝ) :
    (variableRow i).value x = x i := by
  classical
  simp [variableRow, LinearRow.value, apply_ite, ite_mul]

/-- A row forcing alpha (or gamma) to vanish permits adding beta=0
(or delta=0). Their geometric relation is beta=alpha*s (delta=gamma*t). -/
private theorem product_zero_adds_row {rows : List LinearRow} {x : Fin 4 → ℝ}
    {m n : Fin 4} {s : ℝ}
    (relation : x n = x m*s)
    (he : ∀ r ∈ rows, r.value x = 0) (hz : x m = 0) :
    ∀ r ∈ rows ++ [variableRow n], r.value x = 0 := by
  intro r hr
  simp only [List.mem_append, List.mem_singleton] at hr
  rcases hr with h | rfl
  · exact he r h
  · simp [variableRow_value, relation, hz]


private def impossibleRow (r : LinearRow) : Bool :=
  decide ((∀ i, 0 ≤ r.coeff i) ∧ 0 < r.const)

private def forceZero (r : LinearRow) (i : Fin 4) : Bool :=
  decide ((∀ j, j ≠ i → r.coeff j ≤ 0) ∧ r.coeff i < 0 ∧ r.const ≤ 0)

private def forceLower (r : LinearRow) (i : Fin 4) (twiceLower : ℤ) : Bool :=
  decide ((∀ j, j ≠ i → r.coeff j ≤ 0) ∧ 0 < r.coeff i ∧
    2*r.const ≤ -twiceLower*r.coeff i)

private def alphaSlot (second : Bool) : Fin 4 := if second then 2 else 0
private def betaSlot (second : Bool) : Fin 4 := if second then 3 else 1

private def checkAbsence (rows : List LinearRow) :
    List (Bool × List ℤ) → List ℤ → Bool
  | [], last => impossibleRow (rowCombination last rows)
  | (second, multiplier)::tail, last =>
    forceZero (rowCombination multiplier rows) (alphaSlot second) &&
      checkAbsence (rows ++ [variableRow (betaSlot second)]) tail last

private theorem checkAbsence_sound (rows : List LinearRow) (plan : List (Bool × List ℤ))
    (last : List ℤ) (x : Fin 4 → ℝ) (s : Bool → ℝ)
    (valid : checkAbsence rows plan last = true)
    (nonneg : ∀ i, 0 ≤ x i) (values : ∀ r ∈ rows, r.value x = 0)
    (product : ∀ b, x (betaSlot b) = x (alphaSlot b)*s b) : False := by
  induction plan generalizing rows with
  | nil =>
    change impossibleRow (rowCombination last rows) = true at valid
    obtain ⟨coeffs,offset⟩ := of_decide_eq_true valid
    exact positive_row_impossible (rowCombination_vanishes last rows x values)
      nonneg coeffs offset
  | cons step rest ih =>
    rcases step with ⟨second,multiplier⟩
    simp only [checkAbsence, Bool.and_eq_true] at valid
    obtain ⟨coeffs,sign,offset⟩ := of_decide_eq_true valid.1
    have zero := row_forces_zero (rowCombination_vanishes multiplier rows x values)
      nonneg coeffs sign offset
    exact ih _ valid.2 (product_zero_adds_row (product second) values zero)

private theorem forceLower_sound {r : LinearRow} {i : Fin 4} {bound : ℤ}
    {x : Fin 4 → ℝ} (hc : forceLower r i bound = true)
    (he : r.value x = 0) (hn : ∀ j, 0 ≤ x j) : (bound : ℝ)/2 ≤ x i := by
  obtain ⟨coeffs,sign,offset⟩ := of_decide_eq_true hc
  apply row_forces_lower he hn coeffs sign
  have h : (2 : ℝ)*(r.const : ℝ) ≤ -(bound : ℝ)*(r.coeff i : ℝ) := by exact_mod_cast offset
  linarith

private def binaryCorner (p : Fin 8) (j : Fin 3) : ℤ :=
  if p.val.testBit j.val then 1 else 0

private structure OrderedBridge where
  farLeft : Fin 8
  nearLeft : Fin 8
  markLeft : Fin 8
  markRight : Fin 8
  nearRight : Fin 8
  farRight : Fin 8

private def OrderedBridge.rows (b : OrderedBridge) : List LinearRow :=
  (List.finRange 3).map fun j =>
    let p := binaryCorner b.farLeft j
    let q := binaryCorner b.nearLeft j
    let a := binaryCorner b.markLeft j
    let c := binaryCorner b.markRight j
    let r := binaryCorner b.nearRight j
    let s := binaryCorner b.farRight j
    ⟨fun i => match i.val with | 0 => a-q | 1 => p-q | 2 => r-c | _ => r-s, a-c⟩

private def normSqInt (a b : Fin 8) : ℤ :=
  ((List.finRange 3).map fun j => (binaryCorner b j-binaryCorner a j)^2).sum

private def dotInt (q a p : Fin 8) : ℤ :=
  ((List.finRange 3).map fun j =>
    (binaryCorner a j-binaryCorner q j)*(binaryCorner p j-binaryCorner q j)).sum

private def OrderedBridge.flankIsLong (b : OrderedBridge) (second half : Bool)
    (multipliers : List ℤ) : Bool :=
  let q := if second then b.nearRight else b.nearLeft
  let a := if second then b.markRight else b.markLeft
  let p := if second then b.farRight else b.farLeft
  let a2 := normSqInt q a
  let p2 := normSqInt q p
  let prod := dotInt q a p
  let weight := if half then 1 else 2
  let geometry := if half then decide (1 ≤ a2 ∧ 1 ≤ prod ∧ 2 ≤ p2)
    else decide (1 ≤ a2 ∧ 0 ≤ prod ∧ 1 ≤ p2)
  geometry && forceLower (rowCombination multipliers b.rows) (betaSlot second) weight

private def rowAlphaEquality (r : LinearRow) : Bool :=
  decide (r.coeff 0 ≠ 0 ∧ r.coeff 1 = 0 ∧ r.coeff 2 = -r.coeff 0 ∧
    r.coeff 3 = 0 ∧ r.const = 0)

private def rowHalf (r : LinearRow) (i : Fin 4) : Bool :=
  decide (r.coeff i ≠ 0 ∧ (∀ j, j ≠ i → r.coeff j = 0) ∧
    r.coeff i = -2*r.const)

private def OrderedBridge.diagonalValid (b : OrderedBridge) (u v w : List ℤ) : Bool :=
  let left := rowCombination u b.rows
  let right := rowCombination v b.rows
  let endRight := rowCombination w b.rows
  rowAlphaEquality left && rowHalf right 1 && rowHalf endRight 3


private def packedCertificates : Array ℕ :=
  #[5248, 5248, 5248, 5248, 5248, 5248, 150791258449424, 150791258449424, 9344, 9344, 9344, 9344,
    9856, 9856, 9344, 9344, 9344, 9344, 14464, 14464, 13952, 13952, 151341014296080, 151341014296080,
    5248, 5248, 5248, 5248, 9920, 9920, 155265521755664, 155265521755664, 9920, 9920, 9920, 9920,
    14528, 14528, 9920, 9920, 9920, 9920, 14528, 14528, 9920, 9920, 9920, 9920,
    5248, 5248, 9344, 9344, 9344, 9344, 5248, 5248, 9920, 9920, 9920, 9920,
    9344, 9344, 9920, 9920, 9920, 9920, 14528, 14528, 9920, 9920, 9920, 9920,
    5248, 5248, 9344, 9344, 9344, 9344, 5248, 5248, 9920, 9920, 9920, 9920,
    9344, 9344, 9920, 9920, 9920, 9920, 155265656006160, 155265656006160, 9920, 9920, 9920, 9920,
    5248, 5248, 9344, 9344, 9344, 9344, 5248, 5248, 9920, 9920, 9920, 9920,
    9344, 9344, 9920, 9920, 9920, 9920, 9344, 9344, 9920, 9920, 9920, 9920,
    160223006631440, 160223006631440, 155823869343312, 155823869343312, 160221915854416, 160221915854416, 577840648, 577840648, 150876067018320, 150876067018320, 155274113529424, 155274113529424,
    594650632, 594650632, 596747784, 596747784, 160223006664208, 160223006664208, 577873416, 577873416, 577873416, 577873416, 577873416, 577873416,
    9920, 9920, 9920, 9920, 9920, 9920, 577840648, 577840648, 9920, 9920, 9920, 9920,
    14528, 14528, 9920, 9920, 9920, 9920, 14528, 14528, 9920, 9920, 9920, 9920,
    9920, 9920, 9920, 9920, 9920, 9920, 155267824428560, 155267824428560, 9920, 9920, 9920, 9920,
    14528, 14528, 9920, 9920, 9920, 9920, 14528, 14528, 9920, 9920, 9920, 9920,
    9920, 9920, 9920, 9920, 9920, 9920, 9409, 18561, 9920, 9920, 9920, 9920,
    9409, 923816401061506, 9920, 9920, 9920, 9920, 577873416, 577873416, 9920, 9920, 9920, 9920,
    9920, 9920, 9920, 9920, 9920, 9920, 577615944, 577615944, 9920, 9920, 9920, 9920,
    9409, 923816401061506, 9920, 9920, 9920, 9920, 155267824461328, 155267824461328, 9920, 9920, 9920, 9920,
    155746558092816, 155746558092816, 13504, 13504, 13504, 13504, 8832, 8832, 8832, 8832, 13504, 13504,
    13504, 13504, 18112, 18112, 13504, 13504, 13504, 13504, 18112, 18112, 13504, 13504,
    8832, 8832, 13504, 13504, 13504, 13504, 8832, 8832, 9344, 9344, 9344, 9344,
    13504, 13504, 9344, 9344, 13504, 13504, 13504, 13504, 18112, 18112, 13504, 13504,
    8832, 8832, 8832, 8832, 8832, 8832, 150791375889936, 150791375889936, 9344, 9344, 9344, 9344,
    13440, 13440, 9344, 9344, 9344, 9344, 18048, 18048, 13952, 13952, 150860095370768, 150860095370768,
    13504, 13504, 8832, 8832, 13504, 13504, 13504, 13504, 9344, 9344, 13504, 13504,
    8832, 8832, 9344, 9344, 9344, 9344, 13504, 13504, 13504, 13504, 155746574874128, 155746574874128,
    13504, 13504, 8832, 8832, 13504, 13504, 13504, 13504, 9344, 9344, 13504, 13504,
    8832, 8832, 9344, 9344, 9344, 9344, 13504, 13504, 13504, 13504, 9344, 9344,
    592520712, 592520712, 13504, 13504, 13504, 13504, 13504, 13504, 13504, 13504, 13504, 13504,
    13504, 13504, 18112, 18112, 13504, 13504, 13504, 13504, 18112, 18112, 13504, 13504,
    155748860765712, 155748860765712, 13504, 13504, 13504, 13504, 13504, 13504, 13504, 13504, 13504, 13504,
    13504, 13504, 18112, 18112, 13504, 13504, 13504, 13504, 18112, 18112, 13504, 13504,
    160223124071952, 160223124071952, 155823869371984, 155823869371984, 160221915883088, 160221915883088, 592520712, 592520712, 151357103384144, 151357103384144, 155755149895248, 155755149895248,
    594621960, 594621960, 611399176, 611399176, 160223124076048, 160223124076048, 592524808, 592524808, 592524808, 592524808, 592524808, 592524808,
    13504, 13504, 9409, 18561, 13504, 13504, 13504, 13504, 9409, 677465652213890, 13504, 13504,
    13504, 13504, 13504, 13504, 13504, 13504, 13504, 13504, 13504, 13504, 592524808, 592524808,
    13504, 13504, 592296008, 592296008, 13504, 13504, 13504, 13504, 9409, 677465652213890, 13504, 13504,
    13504, 13504, 13504, 13504, 13504, 13504, 13504, 13504, 13504, 13504, 155748860769808, 155748860769808,
    18624, 18624, 18624, 18624, 156296448157200, 156296448157200, 18624, 18624, 18624, 18624, 18112, 18112,
    18624, 18624, 18624, 18624, 18112, 18112, 17024, 17024, 18112, 18112, 18112, 18112,
    18624, 18624, 18624, 18624, 17024, 17024, 18624, 18624, 18624, 18624, 18112, 18112,
    18624, 18624, 18624, 18624, 13952, 13952, 17024, 17024, 18112, 18112, 18112, 18112,
    18624, 18624, 18624, 18624, 14528, 14528, 18624, 18624, 18624, 18624, 14528, 14528,
    18624, 18624, 18624, 18624, 155334258013712, 155334258013712, 14528, 14528, 14528, 14528, 6272, 6272,
    18624, 18624, 18624, 18624, 14528, 14528, 18624, 18624, 18624, 18624, 13952, 13952,
    18624, 18624, 18624, 18624, 6272, 6272, 14528, 14528, 14528, 14528, 6272, 6272,
    17024, 17024, 18560, 18560, 18048, 18048, 151341265954320, 151341265954320, 14464, 14464, 13952, 13952,
    18560, 18560, 14464, 14464, 6272, 6272, 18048, 18048, 13952, 13952, 150859994707472, 150859994707472,
    18624, 18624, 18624, 18624, 609330696, 609330696, 18624, 18624, 18624, 18624, 18112, 18112,
    18624, 18624, 18624, 18624, 18112, 18112, 17600, 17600, 18112, 18112, 18112, 18112,
    18624, 18624, 18624, 18624, 156298616612368, 156298616612368, 18624, 18624, 18624, 18624, 18112, 18112,
    18624, 18624, 18624, 18624, 18112, 18112, 17600, 17600, 18112, 18112, 18112, 18112,
    18624, 18624, 18624, 18624, 14528, 14528, 18624, 18624, 18624, 18624, 14528, 14528,
    18624, 18624, 18624, 18624, 579941896, 579941896, 14528, 14528, 14528, 14528, 10432, 10432,
    18624, 18624, 18624, 18624, 14528, 14528, 18624, 18624, 18624, 18624, 14528, 14528,
    18624, 18624, 18624, 18624, 155336543909392, 155336543909392, 14528, 14528, 14528, 14528, 10432, 10432,
    160223258322448, 160223258322448, 594650632, 594650632, 596747784, 596747784, 609330696, 609330696, 611427848, 611427848, 613525000, 613525000,
    594621960, 594621960, 611399176, 611399176, 160223023412752, 160223023412752, 596719112, 596719112, 613496328, 613496328, 579941896, 579941896,
    9408, 9408, 9472, 9472, 9472, 9472, 5376, 5376, 5376, 5376, 5376, 5376,
    592524872, 592524872, 160223006672912, 160223006672912, 13504, 13504, 9472, 9472, 575747656, 575747656, 9472, 9472,
    5376, 5376, 9472, 9472, 9472, 9472, 5376, 5376, 9920, 9920, 9920, 9920,
    13569, 18561, 9920, 9920, 9920, 9920, 9472, 9472, 9920, 9920, 9920, 9920,
    5376, 5376, 5376, 5376, 5376, 5376, 9408, 9408, 9920, 9920, 9920, 9920,
    155267824470032, 155267824470032, 9920, 9920, 9920, 9920, 9473, 928215521314434, 9920, 9920, 9920, 9920,
    9472, 9472, 5376, 5376, 9472, 9472, 9472, 9472, 9920, 9920, 9920, 9920,
    5376, 5376, 9920, 9920, 9920, 9920, 9472, 9472, 9920, 9920, 9920, 9920,
    9472, 9472, 5376, 5376, 9472, 9472, 9472, 9472, 9920, 9920, 9920, 9920,
    5376, 5376, 9920, 9920, 9920, 9920, 13504, 13504, 9920, 9920, 9920, 9920,
    10368, 10368, 9856, 9856, 10368, 10368, 596194888, 596194888, 160283136215056, 160283136215056, 13952, 13952,
    6272, 6272, 6272, 6272, 6272, 6272, 10368, 10368, 10368, 10368, 579417672, 579417672,
    10368, 10368, 6272, 6272, 10368, 10368, 14465, 17665, 9920, 9920, 9920, 9920,
    6272, 6272, 9920, 9920, 9920, 9920, 10368, 10368, 9920, 9920, 9920, 9920,
    10368, 10368, 6272, 6272, 10368, 10368, 10368, 10368, 9920, 9920, 9920, 9920,
    6272, 6272, 9920, 9920, 9920, 9920, 10368, 10368, 9920, 9920, 9920, 9920,
    6272, 6272, 6272, 6272, 6272, 6272, 9856, 9856, 9920, 9920, 9920, 9920,
    155267839150096, 155267839150096, 9920, 9920, 9920, 9920, 10369, 959016879277250, 9920, 9920, 9920, 9920,
    10368, 10368, 10368, 10368, 6272, 6272, 10368, 10368, 9920, 9920, 9920, 9920,
    13952, 13952, 9920, 9920, 9920, 9920, 6272, 6272, 9920, 9920, 9920, 9920,
    22656, 22656, 14464, 14464, 18560, 18560, 22656, 22656, 18112, 18112, 18112, 18112,
    14464, 14464, 18112, 18112, 18112, 18112, 18560, 18560, 10304, 10304, 18112, 18112,
    13568, 13568, 21760, 21760, 17664, 17664, 13568, 13568, 18112, 18112, 18112, 18112,
    21760, 21760, 18112, 18112, 18112, 18112, 17664, 17664, 18112, 18112, 8960, 8960,
    5248, 5248, 9856, 9856, 10304, 10304, 22656, 22656, 14464, 14464, 18560, 18560,
    9856, 9856, 14464, 14464, 5248, 5248, 10304, 10304, 18560, 18560, 150858887411216, 150858887411216,
    21760, 21760, 13568, 13568, 17664, 17664, 5248, 5248, 9408, 9408, 8960, 8960,
    13568, 13568, 9408, 9408, 5248, 5248, 17664, 17664, 8960, 8960, 150798772549136, 150798772549136,
    17536, 17536, 10304, 10304, 17600, 17600, 17536, 17536, 18048, 18048, 8960, 8960,
    13952, 13952, 18048, 18048, 5248, 5248, 17600, 17600, 13504, 13504, 5248, 5248,
    18560, 18560, 165240738531344, 165240738531344, 18560, 18560, 18560, 18560, 18112, 18112, 17664, 17664,
    21760, 21760, 18112, 18112, 18112, 18112, 18560, 18560, 17664, 17664, 18112, 18112,
    17664, 17664, 21760, 21760, 17664, 17664, 17664, 17664, 9472, 9472, 9472, 9472,
    21760, 21760, 18112, 18112, 13504, 13504, 17664, 17664, 9472, 9472, 9472, 9472,
    17664, 17664, 17664, 17664, 17664, 17664, 21633, 1205788656313482, 9472, 9472, 9472, 9472,
    611399176, 611399176, 594621960, 594621960, 160221916116496, 160221916116496, 17664, 17664, 9472, 9472, 9472, 9472,
    21760, 21760, 17664, 17664, 17664, 17664, 160225441466384, 160225441466384, 9472, 9472, 9472, 9472,
    17664, 17664, 9472, 9472, 9472, 9472, 17664, 17664, 9472, 9472, 9472, 9472,
    17664, 17664, 17664, 17664, 17664, 17664, 9344, 9344, 9472, 9472, 9472, 9472,
    17664, 17664, 9472, 9472, 9472, 9472, 17600, 17600, 13504, 13504, 150801058444816, 150801058444816,
    18560, 18560, 22656, 22656, 18560, 18560, 18560, 18560, 10368, 10368, 10368, 10368,
    22656, 22656, 18112, 18112, 13952, 13952, 18560, 18560, 10368, 10368, 10368, 10368,
    17664, 17664, 165240753211408, 165240753211408, 17664, 17664, 17664, 17664, 18112, 18112, 18560, 18560,
    22656, 22656, 18112, 18112, 18112, 18112, 17664, 17664, 18560, 18560, 18112, 18112,
    21633, 1205773620257930, 10368, 10368, 10368, 10368, 18560, 18560, 18560, 18560, 18560, 18560,
    596456968, 596456968, 613234184, 613234184, 160282060338704, 160282060338704, 10368, 10368, 18560, 18560, 10368, 10368,
    160285571008528, 160285571008528, 10368, 10368, 10368, 10368, 22656, 22656, 18560, 18560, 18560, 18560,
    10368, 10368, 18560, 18560, 10368, 10368, 10368, 10368, 18560, 18560, 10368, 10368,
    9344, 9344, 10368, 10368, 10368, 10368, 18560, 18560, 18560, 18560, 18560, 18560,
    10368, 10368, 18560, 18560, 10368, 10368, 13952, 13952, 18048, 18048, 150861202667024, 150861202667024,
    18560, 18560, 22656, 22656, 14464, 14464, 18560, 18560, 14464, 14464, 18112, 18112,
    22656, 22656, 18112, 18112, 18112, 18112, 14464, 14464, 18112, 18112, 18112, 18112,
    17664, 17664, 13568, 13568, 21760, 21760, 17664, 17664, 18112, 18112, 13568, 13568,
    13568, 13568, 18112, 18112, 18112, 18112, 21760, 21760, 18112, 18112, 18112, 18112,
    747717640, 747717640, 155884030379088, 155884030379088, 611402760, 611402760, 747710472, 747710472, 613230600, 613230600, 155823871469648, 155823871469648,
    596456968, 596456968, 613234184, 613234184, 730936840, 730936840, 611399176, 611399176, 594621960, 594621960, 730936840, 730936840,
    17537, 59226597656176859, 10369, 677465648280770, 6273, 21761, 22656, 22656, 18560, 18560, 14464, 14464,
    14464, 14464, 18560, 18560, 160284346234384, 160284346234384, 14464, 14464, 14464, 14464, 14464, 14464,
    21760, 21760, 17664, 17664, 13568, 13568, 17537, 59234294266931419, 9473, 646679326373506, 5377, 22657,
    17664, 17664, 13568, 13568, 160224231372304, 160224231372304, 13568, 13568, 13568, 13568, 13568, 13568,
    13568, 13568, 9536, 9536, 17152, 17152, 13568, 13568, 17600, 17600, 9536, 9536,
    9536, 9536, 17600, 17600, 9984, 9984, 17152, 17152, 9985, 681872288396930, 160224099289104, 160224099289104,
    9408, 9408, 17472, 17472, 13504, 13504, 13568, 13568, 17600, 17600, 13568, 13568,
    9536, 9536, 17600, 17600, 17600, 17600, 17152, 17152, 160705253095440, 160705253095440, 17536, 17536,
    10432, 10432, 9984, 9984, 9536, 9536, 10432, 10432, 9536, 9536, 13568, 13568,
    9984, 9984, 9536, 9536, 6400, 6400, 928283166783106, 13569, 160224334198800, 160224334198800, 6400, 6400,
    10432, 10432, 9984, 9984, 9984, 9984, 10432, 10432, 9536, 9536, 10432, 10432,
    9408, 9408, 10304, 10304, 9920, 9920, 159743180392464, 159743180392464, 10368, 10368, 6400, 6400,
    13504, 13504, 9536, 9536, 9984, 9984, 17152, 17152, 13568, 13568, 9536, 9536,
    9536, 9536, 13568, 13568, 9920, 9920, 9984, 9984, 9536, 9536, 6400, 6400,
    14464, 14464, 18496, 18496, 10880, 10880, 14464, 14464, 10880, 10880, 18048, 18048,
    18496, 18496, 10433, 681864768533698, 160284228831248, 160284228831248, 10880, 10880, 18048, 18048, 10432, 10432,
    9856, 9856, 13952, 13952, 17024, 17024, 14464, 14464, 14464, 14464, 18048, 18048,
    18496, 18496, 160825526863376, 160825526863376, 17536, 17536, 10880, 10880, 18048, 18048, 18048, 18048,
    9984, 9984, 10880, 10880, 10432, 10432, 9984, 9984, 14464, 14464, 10880, 10880,
    959077006718146, 14465, 160284493104656, 160284493104656, 6400, 6400, 10432, 10432, 10880, 10880, 6400, 6400,
    13952, 13952, 10880, 10880, 10432, 10432, 18496, 18496, 14464, 14464, 10880, 10880,
    10880, 10880, 14464, 14464, 9920, 9920, 10432, 10432, 10880, 10880, 6400, 6400,
    9984, 9984, 10432, 10432, 10432, 10432, 9984, 9984, 10880, 10880, 9984, 9984,
    9856, 9856, 8960, 8960, 9920, 9920, 159743195072528, 159743195072528, 9472, 9472, 6400, 6400,
    14464, 14464, 6400, 6400, 14464, 14464, 849983560, 849983560, 10880, 10880, 160284346300432, 160284346300432,
    17473, 924367346250890, 10433, 681864768533698, 6401, 21633, 14464, 14464, 10432, 10432, 10432, 10432,
    13568, 13568, 13568, 13568, 6400, 6400, 844482120, 844482120, 160224231441936, 160224231441936, 9536, 9536,
    13568, 13568, 9984, 9984, 9984, 9984, 17025, 924382382306442, 9985, 681872288396930, 6401, 21633,
    6400, 6400, 10880, 10880, 10432, 10432, 6400, 6400, 9984, 9984, 9536, 9536,
    579716168, 579716168, 9984, 9984, 6400, 6400, 10432, 10432, 577873992, 577873992, 6400, 6400,
    6400, 6400, 10880, 10880, 10432, 10432, 6400, 6400, 9984, 9984, 14464, 14464,
    10880, 10880, 160284346304016, 160284346304016, 9920, 9920, 10432, 10432, 14464, 14464, 6400, 6400,
    6400, 6400, 10432, 10432, 13568, 13568, 6400, 6400, 9536, 9536, 9984, 9984,
    160224231438352, 160224231438352, 9536, 9536, 9920, 9920, 13568, 13568, 9984, 9984, 6400, 6400,
    21632, 21632, 18048, 18048, 14464, 14464, 17601, 928215488014018, 18496, 18496, 160765500078096, 160765500078096,
    18048, 18048, 18496, 18496, 21632, 21632, 14464, 14464, 17600, 17600, 21632, 21632,
    21632, 21632, 13568, 13568, 17600, 17600, 959016847812290, 18049, 160765529441808, 160765529441808, 17152, 17152,
    13568, 13568, 18048, 18048, 21632, 21632, 17600, 17600, 17152, 17152, 21632, 21632,
    21632, 21632, 13952, 13952, 17600, 17600, 21632, 21632, 18048, 18048, 13504, 13504,
    18496, 18496, 18048, 18048, 21632, 21632, 17600, 17600, 17152, 17152, 21632, 21632,
    13440, 13440, 13952, 13952, 6272, 6272, 18048, 18048, 18048, 18048, 14464, 14464,
    18496, 18496, 160825644303888, 160825644303888, 10368, 10368, 21632, 21632, 14464, 14464, 14464, 14464,
    17600, 17600, 17600, 17600, 13568, 13568, 13440, 13440, 13504, 13504, 5376, 5376,
    160705385216016, 160705385216016, 17152, 17152, 9472, 9472, 13568, 13568, 21632, 21632, 13568, 13568,
    21632, 21632, 894023752, 894023752, 160765382608912, 160765382608912, 17601, 928215488014018, 10305, 678016597403274, 10881, 17153,
    18048, 18048, 17152, 17152, 18048, 18048, 17600, 17600, 17600, 17600, 18048, 18048,
    21632, 21632, 17152, 17152, 17600, 17600, 609104968, 609104968, 13568, 13568, 17152, 17152,
    17152, 17152, 13568, 13568, 9536, 9536, 17600, 17600, 17152, 17152, 592525384, 592525384,
    21632, 21632, 17152, 17152, 17600, 17600, 21632, 21632, 160765382641168, 160765382641168, 13504, 13504,
    17152, 17152, 13568, 13568, 18048, 18048, 17600, 17600, 17152, 17152, 18048, 18048,
    9984, 9984, 9984, 9984, 17152, 17152, 844510792, 844510792, 160224348882448, 160224348882448, 9536, 9536,
    9984, 9984, 13568, 13568, 13568, 13568, 6273, 678151921903242, 13569, 928283166783106, 17153, 10881,
    17600, 17600, 9984, 9984, 17152, 17152, 160224348850192, 160224348850192, 13504, 13504, 9536, 9536,
    9984, 9984, 17152, 17152, 13568, 13568, 17152, 17152, 9536, 9536, 13568, 13568,
    21632, 21632, 18496, 18496, 18048, 18048, 610936392, 610936392, 14464, 14464, 18496, 18496,
    18496, 18496, 14464, 14464, 10880, 10880, 18048, 18048, 18496, 18496, 596198984, 596198984,
    21632, 21632, 894027336, 894027336, 160765397288976, 160765397288976, 18049, 959016847812290, 8961, 647237789852874, 9537, 18497,
    17600, 17600, 18496, 18496, 17600, 17600, 18048, 18048, 18048, 18048, 17600, 17600,
    21632, 21632, 160765397317648, 160765397317648, 13952, 13952, 21632, 21632, 18496, 18496, 18048, 18048,
    14464, 14464, 18496, 18496, 17600, 17600, 18496, 18496, 18048, 18048, 17600, 17600,
    850015816, 850015816, 160284478421008, 160284478421008, 10880, 10880, 10432, 10432, 10432, 10432, 18496, 18496,
    14464, 14464, 10432, 10432, 14464, 14464, 14465, 959077006718146, 5377, 647358078297290, 9537, 18497,
    160284478392336, 160284478392336, 13952, 13952, 10880, 10880, 18048, 18048, 10432, 10432, 18496, 18496,
    18496, 18496, 10432, 10432, 14464, 14464, 10880, 10880, 18496, 18496, 14464, 14464]

private def radixDigit (z k : ℕ) : ℕ := z / 8^k % 8

private def weightsAt (z start width : ℕ) : List ℤ :=
  (List.range width).map fun k => (radixDigit z (start+k) : ℤ)-3

private def decodePlan (z : ℕ) : ℕ → ℕ → ℕ → List (Bool × List ℤ) × ℕ × ℕ
  | 0, start, width => ([], start, width)
  | count+1, start, width =>
    let tail := decodePlan z count (start+width+1) (width+1)
    ((radixDigit z start = 1, weightsAt z (start+1) width)::tail.1, tail.2)

private def decodeAbsence (z : ℕ) (b : OrderedBridge) : Bool :=
  let result := decodePlan z (radixDigit z 1) 2 3
  checkAbsence b.rows result.1 (weightsAt z result.2.1 result.2.2)

private def decodeLong (z start : ℕ) (b : OrderedBridge) : Bool :=
  b.flankIsLong false (radixDigit z start = 1) (weightsAt z (start+1) 3) &&
    b.flankIsLong true (radixDigit z (start+4) = 1) (weightsAt z (start+5) 3)

private def decodeDiagonal (z start : ℕ) (b : OrderedBridge) : Bool :=
  b.diagonalValid (weightsAt z start 3) (weightsAt z (start+3) 3)
    (weightsAt z (start+6) 3)

private def permRank : List (Fin 8) → List (Fin 8) → ℕ
  | [], _ => 0
  | a::tail, remaining =>
    remaining.idxOf a * tail.length.factorial + permRank tail (remaining.erase a)

private def pool (q : Fin 8) : List (Fin 8) :=
  ((List.finRange 8).erase 0).erase q

private def normalizedHeads : List (Fin 8) := [1,3,7]

private def lookupPacked (q : Fin 8) (tail : List (Fin 8)) : ℕ :=
  packedCertificates[(normalizedHeads.idxOf q)*720 + permRank tail (pool q)]!

private def validatePacked (q : Fin 8) (tail : List (Fin 8)) : Bool :=
  match tail with
  | [a,b,r,s,c,d] =>
    let z := lookupPacked q tail
    let first : OrderedBridge := ⟨0,q,a,b,r,s⟩
    let second : OrderedBridge := ⟨r,s,c,d,0,q⟩
    match radixDigit z 0 with
    | 0 => decodeAbsence z first
    | 1 => decodeAbsence z second
    | 2 => decodeLong z 1 first && decodeLong z 9 second
    | 3 => decide (q = 3 ∧ (tail = [7,5,1,2,6,4] ∨ tail = [7,6,2,1,5,4])) &&
      decodeDiagonal z 1 first && decodeDiagonal z 10 second
    | _ => false
  | _ => false

private def enumOrders : ℕ → List (Fin 8) → List (List (Fin 8))
  | 0, _ => [[]]
  | n+1, remaining => remaining.flatMap fun a =>
    (enumOrders n (remaining.erase a)).map (fun w => a::w)

private theorem perm_mem_enum (tail remaining : List (Fin 8)) (h : tail.Perm remaining) :
    tail ∈ enumOrders tail.length remaining := by
  induction tail generalizing remaining with
  | nil => simp [enumOrders]
  | cons a tail ih =>
    have ha : a ∈ remaining := h.mem_iff.mp (by simp)
    have he : tail.Perm (remaining.erase a) := by simpa using h.erase a
    exact List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr ⟨tail, ih _ he, rfl⟩⟩

private def prefixCheck (q a b : Fin 8) : Bool :=
  (enumOrders 4 (((pool q).erase a).erase b)).all (fun tail => validatePacked q (a::b::tail))

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
private theorem all_prefix_checks (q a b : Fin 8)
    (hq : q ∈ normalizedHeads) (ha : a ∈ pool q) (hb : b ∈ (pool q).erase a) :
    prefixCheck q a b = true := by
  fin_cases q <;> fin_cases a <;> fin_cases b <;>
    first
    | exact (of_decide_eq_false rfl hq).elim
    | exact (of_decide_eq_false rfl ha).elim
    | exact (of_decide_eq_false rfl hb).elim
    | decide +kernel

private theorem packed_of_perm (q : Fin 8) (a b r s c d : Fin 8)
    (hq : q ∈ normalizedHeads) (hp : [a,b,r,s,c,d].Perm (pool q)) :
    validatePacked q [a,b,r,s,c,d] = true := by
  have ha : a ∈ pool q := hp.mem_iff.mp (by simp)
  have hap : [b,r,s,c,d].Perm ((pool q).erase a) := by
    simpa using hp.erase a
  have hb : b ∈ (pool q).erase a := hap.mem_iff.mp (by simp)
  have hbp : [r,s,c,d].Perm (((pool q).erase a).erase b) := by
    simpa using hap.erase b
  have hc := all_prefix_checks q a b hq ha hb
  exact List.all_eq_true.mp hc _ (perm_mem_enum _ _ hbp)


private theorem rowAlphaEquality_sound {r : LinearRow} {x : Fin 4 → ℝ}
    (check : rowAlphaEquality r = true) (eq : r.value x = 0) : x 0 = x 2 := by
  obtain ⟨nonzero, h1,h2,h3,hc⟩ := of_decide_eq_true check
  have hn : (r.coeff 0 : ℝ) ≠ 0 := by exact_mod_cast nonzero
  simp only [LinearRow.value, Fin.sum_univ_succ, Fin.sum_univ_zero] at eq
  change (r.coeff 0 : ℝ)*x 0 + ((r.coeff 1 : ℝ)*x 1 +
    ((r.coeff 2 : ℝ)*x 2 + ((r.coeff 3 : ℝ)*x 3 + 0))) + (r.const : ℝ) = 0 at eq
  simp [h1,h2,h3,hc] at eq
  have hp : (r.coeff 0 : ℝ) * (x 0-x 2) = 0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left hn)

private theorem rowHalf_sound {r : LinearRow} {i : Fin 4} {x : Fin 4 → ℝ}
    (check : rowHalf r i = true) (eq : r.value x = 0) : x i = 1/2 := by
  obtain ⟨nonzero, others, coeff⟩ := of_decide_eq_true check
  have hn : (r.coeff i : ℝ) ≠ 0 := by exact_mod_cast nonzero
  have h0 : (∑ j ∈ Finset.univ.erase i, (r.coeff j : ℝ)*x j) = 0 :=
    Finset.sum_eq_zero fun j hj => by simp [others j (Finset.ne_of_mem_erase hj)]
  have he := Finset.sum_erase_add (Finset.univ : Finset (Fin 4))
    (fun j => (r.coeff j : ℝ)*x j) (Finset.mem_univ i)
  have hs : (r.coeff i : ℝ) = -2*(r.const : ℝ) := by exact_mod_cast coeff
  unfold LinearRow.value at eq
  have hp : (r.coeff i : ℝ) * (x i-1/2) = 0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left hn)

private theorem OrderedBridge.diagonalValid_sound {b : OrderedBridge} {u v w : List ℤ}
    {x : Fin 4 → ℝ} (hc : b.diagonalValid u v w = true)
    (values : ∀ r ∈ b.rows, r.value x = 0) : x 0 = x 2 ∧ x 1 = 1/2 ∧ x 3 = 1/2 := by
  simp only [OrderedBridge.diagonalValid, Bool.and_eq_true] at hc
  exact ⟨rowAlphaEquality_sound hc.1.1 (rowCombination_vanishes u _ x values),
    rowHalf_sound hc.1.2 (rowCombination_vanishes v _ x values),
    rowHalf_sound hc.2 (rowCombination_vanishes w _ x values)⟩

private theorem OrderedBridge.flankIsLong_sound {b : OrderedBridge} {second half : Bool}
    {multipliers : List ℤ} {x : Fin 4 → ℝ} {s : ℝ}
    (hc : b.flankIsLong second half multipliers = true)
    (values : ∀ r ∈ b.rows, r.value x = 0)
    (nonneg : ∀ i, 0 ≤ x i) (hs : 0 ≤ s) (product : x (betaSlot second) = x (alphaSlot second)*s) :
    (7 : ℝ)/2 ≤ flankLength
      (normSqInt (if second then b.nearRight else b.nearLeft)
        (if second then b.markRight else b.markLeft))
      (dotInt (if second then b.nearRight else b.nearLeft)
        (if second then b.markRight else b.markLeft) (if second then b.farRight else b.farLeft))
      (normSqInt (if second then b.nearRight else b.nearLeft)
        (if second then b.farRight else b.farLeft))
      (x (alphaSlot second)) s := by
  cases half
  · simp only [OrderedBridge.flankIsLong, if_false, Bool.and_eq_true] at hc
    obtain ⟨h1,h2,h3⟩ := of_decide_eq_true hc.1
    have hbd := forceLower_sound hc.2 (rowCombination_vanishes multipliers _ x values) nonneg
    rw [product] at hbd
    exact flank_long_of_product_ge_one (by exact_mod_cast h1) (by exact_mod_cast h2)
      (by exact_mod_cast h3) (nonneg _) hs (by norm_num at hbd; exact hbd)
  · simp only [OrderedBridge.flankIsLong, if_true, Bool.and_eq_true] at hc
    obtain ⟨h1,h2,h3⟩ := of_decide_eq_true hc.1
    have hbd := forceLower_sound hc.2 (rowCombination_vanishes multipliers _ x values) nonneg
    rw [product] at hbd
    exact flank_long_of_positive_dot (by exact_mod_cast h1) (by exact_mod_cast h2)
      (by exact_mod_cast h3) (nonneg _) hs (by norm_num at hbd; exact hbd)


private theorem next_add (k i : Fin 6) : next (k+i) = k+next i := by
  revert k i
  decide +kernel

private def cycleShift (k : Fin 6) (p : Circuit) : Circuit := fun i => p (k+i)

private theorem cycleShift_length (k : Fin 6) (p : Circuit) :
    length (cycleShift k p) = length p := by
  unfold length
  simp only [cycleShift, ← next_add]
  exact Equiv.sum_comp (Equiv.addLeft k) (fun i : Fin 6 =>
    Real.sqrt (∑ j : Fin 3, (p (next i) j - p i j)^2))

private theorem cycleShift_volume (k : Fin 6) (p : Circuit) :
    boxVolume (cycleShift k p) = boxVolume p := by
  unfold boxVolume
  apply Finset.prod_congr rfl
  intro j _
  dsimp only [cycleShift]
  have eq : Set.range (fun i : Fin 6 => p (k+i) j) = Set.range (fun i : Fin 6 => p i j) := by
    apply Set.Subset.antisymm
    · rintro _ ⟨i,rfl⟩
      exact ⟨k+i,rfl⟩
    · rintro _ ⟨i,rfl⟩
      exact ⟨i-k, by change p (k+(i-k)) j = p i j; rw [add_comm, sub_add_cancel]⟩
  rw [eq]

private noncomputable def transformedPoint (σ : Fin 3 ≃ Fin 3) (mask : Corner) (x : Point) :
    Point := fun j => if mask j then 1-x (σ j) else x (σ j)

private def transformedCorner (σ : Fin 3 ≃ Fin 3) (mask v : Corner) : Corner :=
  fun j => if mask j then !(v (σ j)) else v (σ j)

private theorem transformedCorner_injective (σ : Fin 3 ≃ Fin 3) (mask : Corner) :
    Function.Injective (transformedCorner σ mask) := by
  intro a b e
  funext j
  obtain ⟨i,rfl⟩ := σ.surjective j
  have eq := congrFun e i
  cases c : mask i <;> simpa [transformedCorner,c] using eq

private theorem transformedMark {x y : Point} {v : Corner} {t : ℝ}
    (σ : Fin 3 ≃ Fin 3) (mask : Corner) (h : atMark x y v t) :
    atMark (transformedPoint σ mask x) (transformedPoint σ mask y) (transformedCorner σ mask v) t := by
  intro j
  have eq := h (σ j)
  cases a : mask j <;> cases b : v (σ j) <;>
    simp [bit,transformedCorner,transformedPoint,a,b] at eq ⊢ <;> linarith

private theorem transformedPoint_length (σ : Fin 3 ≃ Fin 3) (mask : Corner) (p : Circuit) :
    length (fun i => transformedPoint σ mask (p i)) = length p := by
  unfold length
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  calc
    _ = ∑ j, (p (next i) (σ j) - p i (σ j))^2 := by
      apply Finset.sum_congr rfl
      intro j _
      cases a : mask j <;> simp [transformedPoint,a] <;> ring
    _ = _ := σ.sum_comp (fun j : Fin 3 => (p (next i) j - p i j)^2)

private noncomputable def width (v : Fin 6 → ℝ) :=
  sSup (Set.range v) - sInf (Set.range v)

private theorem reflected_width (v : Fin 6 → ℝ) :
    width (fun i => 1-v i) = width v := by
  let A := Set.range v
  let B := Set.range (fun i => 1-v i)
  have finiteA : A.Finite := Set.finite_range _
  have finiteB : B.Finite := Set.finite_range _
  have nonemptyA : A.Nonempty := Set.range_nonempty _
  have nonemptyB : B.Nonempty := Set.range_nonempty _
  obtain ⟨least,hLeast⟩ := nonemptyA.csInf_mem finiteA
  obtain ⟨greatest,hGreatest⟩ := nonemptyA.csSup_mem finiteA
  have supB : sSup B = 1-sInf A := by
    apply le_antisymm
    · apply csSup_le nonemptyB
      rintro _ ⟨i,rfl⟩
      have hi := csInf_le finiteA.bddBelow (show v i ∈ A from ⟨i,rfl⟩)
      linarith
    · exact le_csSup finiteB.bddAbove (show 1-sInf A ∈ B from ⟨least, congrArg (fun x : ℝ => 1-x) hLeast⟩)
  have infB : sInf B = 1-sSup A := by
    apply le_antisymm
    · exact csInf_le finiteB.bddBelow (show 1-sSup A ∈ B from ⟨greatest, congrArg (fun x : ℝ => 1-x) hGreatest⟩)
    · apply le_csInf nonemptyB
      rintro _ ⟨i,rfl⟩
      have hi := le_csSup finiteA.bddAbove (show v i ∈ A from ⟨i,rfl⟩)
      linarith
  change sSup B - sInf B = sSup A - sInf A
  rw [supB,infB]
  ring

private theorem transformedPoint_volume (σ : Fin 3 ≃ Fin 3) (mask : Corner) (p : Circuit) :
    boxVolume (fun i => transformedPoint σ mask (p i)) = boxVolume p := by
  change (∏ j, width (fun i => transformedPoint σ mask (p i) j)) = ∏ j, width (fun i => p i j)
  calc
    _ = ∏ j, width (fun i => p i (σ j)) := by
      apply Finset.prod_congr rfl
      intro j _
      cases a : mask j
      · simp [transformedPoint,a]
      · simpa [transformedPoint,a] using reflected_width (fun i => p i (σ j))
    _ = _ := σ.prod_comp (fun j : Fin 3 => width (fun i => p i j))

private def bits (k : Fin 8) : Corner := fun j => k.val.testBit j.val

private theorem bits_injective : Function.Injective bits := by decide +kernel

private noncomputable def indexBits : Fin 8 ≃ Corner :=
  Equiv.ofBijective bits
    ((Fintype.bijective_iff_injective_and_card bits).mpr ⟨bits_injective, by norm_num [Fintype.card_fun]⟩)

private theorem head_normalization (q : Fin 8) (hne : q ≠ 0) :
    ∃ (σ : Fin 3 ≃ Fin 3) (c : Fin 8), c ∈ normalizedHeads ∧
       (∀ j, bits q (σ j) = bits c j) := by
  fin_cases q
  · exact (hne rfl).elim
  · exact ⟨Equiv.refl _,1,by decide,by decide +kernel⟩
  · exact ⟨Equiv.swap 0 1,1,by decide,by decide +kernel⟩
  · exact ⟨Equiv.refl _,3,by decide,by decide +kernel⟩
  · exact ⟨Equiv.swap 0 2,1,by decide,by decide +kernel⟩
  · exact ⟨Equiv.swap 1 2,3,by decide,by decide +kernel⟩
  · exact ⟨Equiv.swap 0 2,3,by decide,by decide +kernel⟩
  · exact ⟨Equiv.refl _,7,by decide,by decide +kernel⟩


private noncomputable def diagonalModel (u v : ℝ) (i : Fin 6) : Point :=
  match i.val with
  | 0 => coordinates (-(v⁻¹/2)) (-(v⁻¹/2)) 0
  | 1 => coordinates (1+u⁻¹/2) (1+u⁻¹/2) 0
  | 2 => coordinates (1/2) (1/2) (1+u)
  | 3 => coordinates (1+u⁻¹/2) (-(u⁻¹/2)) 0
  | 4 => coordinates (-(v⁻¹/2)) (1+v⁻¹/2) 0
  | _ => coordinates (1/2) (1/2) (1+v)

private theorem width_ge_difference (coords : Fin 6 → ℝ) (i j : Fin 6) :
    coords i - coords j ≤ width coords := by
  have finite : (Set.range coords).Finite := Set.finite_range _
  have hi : coords i ≤ sSup (Set.range coords) := le_csSup finite.bddAbove ⟨i,rfl⟩
  have hj : sInf (Set.range coords) ≤ coords j := csInf_le finite.bddBelow ⟨j,rfl⟩
  unfold width
  linarith

private theorem diagonalModel_volume (u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
    (1+max u v)^3/(max u v)^2 ≤ boxVolume (diagonalModel u v) := by
  let w := max u v
  have hw : 0 < w := hu.trans_le (le_max_left _ _)
  have hwu : w⁻¹ ≤ u⁻¹ := inv_anti₀ hu (le_max_left _ _)
  have hwv : w⁻¹ ≤ v⁻¹ := inv_anti₀ hv (le_max_right _ _)
  let f : Fin 3 → ℝ := fun j => if j.val = 2 then 1+w else 1+w⁻¹
  have each (j : Fin 3) : f j ≤ width (fun i => diagonalModel u v i j) := by
    rcases cases_coordinate j with rfl | rfl | rfl
    · have hg := width_ge_difference (fun i => diagonalModel u v i 0) 1 0
      dsimp [f]
      change (1+u⁻¹/2) - (-(v⁻¹/2)) ≤ _ at hg
      linarith
    · have hg := width_ge_difference (fun i => diagonalModel u v i 1) 1 0
      dsimp [f]
      change (1+u⁻¹/2) - (-(v⁻¹/2)) ≤ _ at hg
      linarith
    · have h₁ := width_ge_difference (fun i => diagonalModel u v i 2) 2 0
      have h₂ := width_ge_difference (fun i => diagonalModel u v i 2) 5 0
      change (1+u) - 0 ≤ _ at h₁
      change (1+v) - 0 ≤ _ at h₂
      dsimp [f,w]
      exact (le_total v u).elim (fun h => by rw [max_eq_left h]; linarith)
        (fun h => by rw [max_eq_right h]; linarith)
  change _ ≤ ∏ j, width (fun i => diagonalModel u v i j)
  calc
    (1+max u v)^3/(max u v)^2 = ∏ j : Fin 3, f j := by
      change (1+w)^3/w^2 = _
      norm_num [f, Fin.prod_univ_succ, Fin.val_succ, Fin.val_zero]
      field_simp [hw.ne'] <;> ring
    _ ≤ _ := Finset.prod_le_prod (fun j _ => by dsimp [f]; split <;> positivity)
      (fun j _ => each j)


private def eight {α : Type*} (a b c d e f g h : α) (i : Fin 8) : α :=
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | 5 => f
  | 6 => g
  | _ => h

private def markLink : Fin 8 → Fin 6 := eight 0 0 1 2 3 3 4 5

private structure MarkedCircuit (p : Circuit) where
  corner : Fin 8 → Corner
  injective : Function.Injective corner
  time : Fin 8 → ℝ
  lower : ∀ i, 0 ≤ time i
  upper : ∀ i, time i ≤ 1
  mark : ∀ i, atMark (p (markLink i)) (p (next (markLink i))) (corner i) (time i)
  firstOrdered : time 0 < time 1
  secondOrdered : time 4 < time 5

private theorem link_fibers : ∀ i j : Fin 8, markLink i = markLink j →
    i = j ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨
      (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 4) := by decide +kernel

private theorem get_marked_circuit (p : Circuit) (hp : CoversCube p) :
    ∃ k : Fin 6, Nonempty (MarkedCircuit (cycleShift k p)) := by
  classical
  obtain ⟨index, time, loc, k, card⟩ := covering_order_pattern p hp
  let Fiber (i : Fin 6) := {v : Corner // index v = k+i}
  have atLink (i : Fin 6) (v : Fiber i) :
      atMark (cycleShift k p i) (cycleShift k p (next i)) v.val (time v.val) := by
    have hv := (loc v.val).2.2
    rwa [v.property, next_add] at hv
  have paired (i : Fin 6) (hi : i.val % 3 = 0) :
      ∃ a b : Fiber i, time a.val < time b.val := by
    have nc : Fintype.card (Fiber i) = 2 := by simpa [Fiber,hi] using card i
    let eqv : Fiber i ≃ Fin 2 := (Fintype.equivFin _).trans (finCongr nc)
    let a := eqv.symm 0
    let b := eqv.symm 1
    have dist : time a.val ≠ time b.val := by
      intro he
      have ha := atLink i a
      rw [he] at ha
      exact (by decide : (0 : Fin 2) ≠ 1)
        (eqv.symm.injective (Subtype.ext (equal_marks ha (atLink i b))))
    exact (lt_or_gt_of_ne dist).elim (fun h => ⟨a,b,h⟩) (fun h => ⟨b,a,h⟩)
  have single (i : Fin 6) (hi : i.val % 3 ≠ 0) : Nonempty (Fiber i) := by
    have nc : Fintype.card (Fiber i) = 1 := by simpa [Fiber,hi] using card i
    exact Fintype.card_pos_iff.mp (by omega)
  obtain ⟨a,b,hab⟩ := paired 0 (by decide)
  obtain ⟨e,f,hef⟩ := paired 3 (by decide)
  let c := Classical.choice (single 1 (by decide))
  let d := Classical.choice (single 2 (by decide))
  let g := Classical.choice (single 4 (by decide))
  let h := Classical.choice (single 5 (by decide))
  let corners := eight a.val b.val c.val d.val e.val f.val g.val h.val
  have indices (i : Fin 8) : index (corners i) = k+markLink i := by
    fin_cases i
    · exact a.property
    · exact b.property
    · exact c.property
    · exact d.property
    · exact e.property
    · exact f.property
    · exact g.property
    · exact h.property
  refine ⟨k, ⟨⟨corners, ?_, time ∘ corners, fun i => (loc _).1,
    fun i => (loc _).2.1, ?_, hab, hef⟩⟩⟩
  · intro i j eq
    have hlinks : markLink i = markLink j :=
      add_left_cancel ((indices i).symm.trans ((congrArg index eq).trans (indices j)))
    rcases link_fibers i j hlinks with h | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact h
    · exact (hab.ne (congrArg time eq)).elim
    · exact (hab.ne' (congrArg time eq)).elim
    · exact (hef.ne (congrArg time eq)).elim
    · exact (hef.ne' (congrArg time eq)).elim
  · intro i
    have hi := (loc (corners i)).2.2
    rwa [indices i, next_add] at hi

private def MarkedCircuit.transform {p : Circuit} (m : MarkedCircuit p)
    (σ : Fin 3 ≃ Fin 3) (mask : Corner) :
    MarkedCircuit (fun i => transformedPoint σ mask (p i)) where
  corner := transformedCorner σ mask ∘ m.corner
  injective := (transformedCorner_injective σ mask).comp m.injective
  time := m.time
  lower := m.lower
  upper := m.upper
  mark i := transformedMark σ mask (m.mark i)
  firstOrdered := m.firstOrdered
  secondOrdered := m.secondOrdered

private theorem bits_zero : ∀ j, bits 0 j = false := by decide +kernel

private theorem marked_normalize {p : Circuit} (m : MarkedCircuit p) :
    ∃ σ : Fin 3 ≃ Fin 3, ∃ mask : Corner,
      let n := m.transform σ mask
      indexBits.symm (n.corner 0) = 0 ∧
        indexBits.symm (n.corner 1) ∈ normalizedHeads := by
  let δ : Corner := fun j => if m.corner 0 j then !(m.corner 1 j) else m.corner 1 j
  let q := indexBits.symm δ
  have hq : q ≠ 0 := by
    intro h
    have eq : δ = bits 0 := by
      calc
        δ = indexBits q := (indexBits.apply_symm_apply _).symm
        _ = bits 0 := congrArg indexBits h
    have same : m.corner 0 = m.corner 1 := by
      funext j
      have h := congrFun eq j
      rw [bits_zero] at h
      cases h0 : m.corner 0 j <;> cases h1 : m.corner 1 j <;> simp [δ,h0,h1] at h ⊢
    exact (by decide : (0 : Fin 8) ≠ 1) (m.injective same)
  obtain ⟨σ,c,hc,hbits⟩ := head_normalization q hq
  refine ⟨σ,m.corner 0 ∘ σ, ?_, ?_⟩
  · apply indexBits.injective
    simp only [Equiv.apply_symm_apply]
    funext j
    change (if m.corner 0 (σ j) then !(m.corner 0 (σ j)) else m.corner 0 (σ j)) = bits 0 j
    rw [bits_zero]
    cases m.corner 0 (σ j) <;> rfl
  · have he : indexBits.symm ((m.transform σ (m.corner 0 ∘ σ)).corner 1) = c := by
      apply indexBits.injective
      simp only [Equiv.apply_symm_apply]
      funext j
      change δ (σ j) = bits c j
      have eq : bits q = δ := indexBits.apply_symm_apply δ
      rw [←eq]
      exact hbits j
    rw [he]
    exact hc

private theorem remaining_perm (z : Fin 8 → Fin 8) (hz : Function.Injective z)
    (zero : z 0 = 0) :
    [z 2,z 3,z 4,z 5,z 6,z 7].Perm (pool (z 1)) := by
  have distinct : ([2,3,4,5,6,7] : List (Fin 8)).Nodup := by decide
  have left : [z 2,z 3,z 4,z 5,z 6,z 7].Nodup := List.Nodup.map hz distinct
  have right := ((List.nodup_finRange 8).erase (0 : Fin 8)).erase (z 1)
  apply (List.perm_ext_iff_of_nodup left right).mpr
  intro b
  have pool_iff : b ∈ pool (z 1) ↔ b ≠ 0 ∧ b ≠ z 1 := by
    unfold pool
    rw [List.Nodup.mem_erase_iff ((List.nodup_finRange 8).erase _),
      List.Nodup.mem_erase_iff (List.nodup_finRange 8)]
    simp [and_comm]
  change _ ↔ b ∈ pool (z 1)
  rw [pool_iff]
  obtain ⟨k,rfl⟩ := (Finite.surjective_of_injective hz) b
  have key : z k = 0 ↔ k = 0 := calc
    z k = 0 ↔ z k = z 0 := by rw [zero]
    _ ↔ k = 0 := hz.eq_iff
  simp only [List.mem_cons, List.not_mem_nil, or_false, ne_eq, key, hz.eq_iff]
  fin_cases k <;> decide


private theorem binaryCorner_cast (a : Fin 8) (j : Fin 3) :
    (binaryCorner a j : ℝ) = bit (bits a j) := by
  unfold binaryCorner bit bits
  split <;> norm_num

private theorem normSqInt_cast (a b : Fin 8) :
    (normSqInt a b : ℝ) = cornerNormSq (bits a) (bits b) := by
  unfold normSqInt cornerNormSq
  simp only [Int.cast_list_sum, List.map_map, Function.comp_def,
    Int.cast_pow, Int.cast_sub, binaryCorner_cast]
  rw [← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange]

private theorem dotInt_cast (q a p : Fin 8) :
    (dotInt q a p : ℝ) = cornerDot (bits q) (bits a) (bits p) := by
  unfold dotInt cornerDot
  simp only [Int.cast_list_sum, List.map_map, Function.comp_def,
    Int.cast_mul, Int.cast_sub, binaryCorner_cast]
  rw [← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange]

private theorem linkLength_symm (x y : Point) : linkLength x y = linkLength y x := by
  unfold linkLength
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem length_eq_links (p : Circuit) :
    length p = linkLength (p 0) (p 1) + linkLength (p 1) (p 2) +
      linkLength (p 2) (p 3) + linkLength (p 3) (p 4) +
      linkLength (p 4) (p 5) + linkLength (p 5) (p 0) := by
  change (∑ i, linkLength (p i) (p (next i))) = _
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  change linkLength (p 0) (p (next 0)) + (linkLength (p 1) (p (next 1)) +
      (linkLength (p 2) (p (next 2)) + (linkLength (p 3) (p (next 3)) +
      (linkLength (p 4) (p (next 4)) + (linkLength (p 5) (p (next 5)) + 0))))) = _
  rw [next0,next1,next2,next3,next4,next5]
  ring

private def OrderedBridge.near (b : OrderedBridge) (right : Bool) :=
  if right then b.nearRight else b.nearLeft
private def OrderedBridge.far (b : OrderedBridge) (right : Bool) :=
  if right then b.farRight else b.farLeft
private def OrderedBridge.marked (b : OrderedBridge) (right : Bool) :=
  if right then b.markRight else b.markLeft

private def onSide {α : Type*} (left right : α) (side : Bool) : α :=
  if side then right else left

private structure PositionedBridge (b : OrderedBridge) (left bend right : Point) where
  extension : Bool → ℝ
  rise : Bool → ℝ
  extension_nonneg : ∀ side, 0 ≤ extension side
  rise_nonneg : ∀ side, 0 ≤ rise side
  ray : ∀ side, rayEndpoint (onSide left right side) (bits (b.far side)) (bits (b.near side)) (extension side)
  formula : ∀ side j, bend j = bit (bits (b.marked side) j) +
    rise side * (bit (bits (b.marked side) j)-bit (bits (b.near side) j)) +
    (rise side*extension side)*(bit (bits (b.far side) j)-bit (bits (b.near side) j))

private theorem position_bridge {b : OrderedBridge} {left bend right : Point}
    (s : Bool → ℝ) (hs : ∀ side, 0 ≤ s side)
    (rays : ∀ side, rayEndpoint (onSide left right side) (bits (b.far side)) (bits (b.near side)) (s side))
    (dist : ∀ side, b.marked side ≠ b.near side)
    (t : Bool → ℝ) (t0 : ∀ side, 0 ≤ t side) (t1 : ∀ side, t side ≤ 1)
    (mark : ∀ side, atMark (onSide left right side) bend (bits (b.marked side)) (t side)) :
    Nonempty (PositionedBridge b left bend right) := by
  have neq (side : Bool) : bits (b.marked side) ≠ bits (b.near side) := fun he =>
    dist side (bits_injective he)
  choose u hu eq using fun side =>
    bend_beyond_mark (neq side) (hs side) (t0 side) (t1 side) (rays side) (mark side)
  exact ⟨⟨s,u,hs,hu,rays,eq⟩⟩

private def PositionedBridge.vars {b : OrderedBridge} {l m r : Point}
    (p : PositionedBridge b l m r) (k : Fin 4) :=
  match k.val with
  | 0 => p.rise false
  | 1 => p.rise false*p.extension false
  | 2 => p.rise true
  | _ => p.rise true*p.extension true

private theorem PositionedBridge.vars_nonneg {b : OrderedBridge} {l m r : Point}
    (p : PositionedBridge b l m r) (k : Fin 4) : 0 ≤ p.vars k := by
  fin_cases k <;> first
    | exact p.rise_nonneg _
    | exact mul_nonneg (p.rise_nonneg _) (p.extension_nonneg _)

private theorem PositionedBridge.product {b : OrderedBridge} {l m r : Point}
    (p : PositionedBridge b l m r) (side : Bool) :
    p.vars (betaSlot side) = p.vars (alphaSlot side)*p.extension side := by
  cases side <;> rfl

private theorem PositionedBridge.values {b : OrderedBridge} {l m r : Point}
    (p : PositionedBridge b l m r) (row : LinearRow) (mem : row ∈ b.rows) :
    row.value p.vars = 0 := by
  obtain ⟨j,-,rfl⟩ := List.mem_map.mp mem
  simp only [LinearRow.value, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (↑(binaryCorner b.markLeft j-binaryCorner b.nearLeft j):ℝ)*p.vars 0 +
    ((↑(binaryCorner b.farLeft j-binaryCorner b.nearLeft j):ℝ)*p.vars 1 +
    ((↑(binaryCorner b.nearRight j-binaryCorner b.markRight j):ℝ)*p.vars 2 +
    ((↑(binaryCorner b.nearRight j-binaryCorner b.farRight j):ℝ)*p.vars 3 + 0))) +
    (↑(binaryCorner b.markLeft j-binaryCorner b.markRight j):ℝ) = 0
  simp only [Int.cast_sub, binaryCorner_cast]
  have left := p.formula false j
  have right := p.formula true j
  simp only [OrderedBridge.marked,OrderedBridge.far,OrderedBridge.near, Bool.false_eq_true,
    if_false,ite_true] at left right
  change (bit (bits b.markLeft j) - bit (bits b.nearLeft j)) * p.rise false +
      ((bit (bits b.farLeft j) - bit (bits b.nearLeft j)) * (p.rise false*p.extension false) +
       ((bit (bits b.nearRight j) - bit (bits b.markRight j)) * p.rise true +
        ((bit (bits b.nearRight j) - bit (bits b.farRight j)) * (p.rise true*p.extension true) + 0))) +
      (bit (bits b.markLeft j) - bit (bits b.markRight j)) = 0
  linear_combination right - left

private noncomputable def PositionedBridge.flank {b : OrderedBridge} {l m r : Point}
    (p : PositionedBridge b l m r) (side : Bool) :=
  flankLength (normSqInt (b.near side) (b.marked side))
    (dotInt (b.near side) (b.marked side) (b.far side))
    (normSqInt (b.near side) (b.far side)) (p.rise side) (p.extension side)

private theorem PositionedBridge.flank_eq {b : OrderedBridge} {l m r : Point}
    (p : PositionedBridge b l m r) (side : Bool) :
    p.flank side = p.extension side*Real.sqrt (normSqInt (b.near side) (b.far side)) +
       linkLength (onSide l r side) m := by
  unfold PositionedBridge.flank
  rw [normSqInt_cast,dotInt_cast,normSqInt_cast]
  exact (side_length_split (p.rise_nonneg _) (p.ray side) (p.formula side)).symm

private theorem PositionedBridge.absent {b : OrderedBridge} {l m r : Point}
    (p : PositionedBridge b l m r) {code : ℕ} (h : decodeAbsence code b = true) : False :=
  checkAbsence_sound _ _ _ p.vars p.extension h p.vars_nonneg p.values p.product

private theorem PositionedBridge.long {b : OrderedBridge} {l m r : Point}
    (p : PositionedBridge b l m r) {code start : ℕ} (h : decodeLong code start b = true) :
    (7 : ℝ)/2 ≤ p.flank false ∧ (7 : ℝ)/2 ≤ p.flank true := by
  simp only [decodeLong,Bool.and_eq_true] at h
  exact ⟨OrderedBridge.flankIsLong_sound h.1 p.values p.vars_nonneg (p.extension_nonneg false) (p.product false),
    OrderedBridge.flankIsLong_sound h.2 p.values p.vars_nonneg (p.extension_nonneg true) (p.product true)⟩

private theorem PositionedBridge.diagonal {b : OrderedBridge} {l m r : Point}
    (p : PositionedBridge b l m r) {code start : ℕ} (h : decodeDiagonal code start b = true) :
    p.rise false = p.rise true ∧ p.rise false*p.extension false = 1/2 ∧
    p.rise true*p.extension true = 1/2 :=
  OrderedBridge.diagonalValid_sound h p.values


private def firstBridge (z : Fin 8 → Fin 8) : OrderedBridge :=
  ⟨0,z 1,z 2,z 3,z 4,z 5⟩
private def secondBridge (z : Fin 8 → Fin 8) : OrderedBridge :=
  ⟨z 4,z 5,z 6,z 7,0,z 1⟩

private theorem position_circuit {p : Circuit} (m : MarkedCircuit p)
    (z : Fin 8 → Fin 8) (hz : Function.Injective z) (hzero : z 0 = 0)
    (hm : ∀ i, bits (z i) = m.corner i) :
    Nonempty (PositionedBridge (firstBridge z) (p 1) (p 2) (p 3) ×
      PositionedBridge (secondBridge z) (p 4) (p 5) (p 0)) := by
  have z0 : bits 0 = m.corner 0 := (congrArg bits hzero.symm).trans (hm 0)
  have zneq (i j : Fin 8) (h : i ≠ j) : z i ≠ z j := fun eq => h (hz eq)
  have h00 : atMark (p 0) (p 1) (m.corner 0) (m.time 0) := m.mark 0
  have h01 : atMark (p 0) (p 1) (m.corner 1) (m.time 1) := m.mark 1
  have h1 : atMark (p 1) (p 2) (m.corner 2) (m.time 2) := m.mark 2
  have h2 : atMark (p 2) (p 3) (m.corner 3) (m.time 3) := m.mark 3
  have h4 : atMark (p 4) (p 5) (m.corner 6) (m.time 6) := m.mark 6
  have h5 : atMark (p 5) (p 0) (m.corner 7) (m.time 7) := m.mark 7
  have h30 : atMark (p 3) (p 4) (m.corner 4) (m.time 4) := m.mark 4
  have h31 : atMark (p 3) (p 4) (m.corner 5) (m.time 5) := m.mark 5
  obtain ⟨i,hi,eye⟩ := endpoint_before h00 h01 m.firstOrdered (m.lower 0)
  obtain ⟨j,hj,jay⟩ := endpoint_after h00 h01 m.firstOrdered (m.upper 1)
  obtain ⟨k,hk,kay⟩ := endpoint_before h30 h31 m.secondOrdered (m.lower 4)
  obtain ⟨l,hl,ell⟩ := endpoint_after h30 h31 m.secondOrdered (m.upper 5)
  have first : Nonempty (PositionedBridge (firstBridge z) (p 1) (p 2) (p 3)) := by
    apply position_bridge (onSide j k) (fun side => by cases side; exact hj; exact hk) ?_ ?_
      (onSide (m.time 2) (1-m.time 3)) ?_ ?_ ?_
    · intro side
      cases side
      · simpa [onSide, firstBridge, OrderedBridge.far, OrderedBridge.near, rayEndpoint, z0, hm] using jay
      · simpa [onSide, firstBridge, OrderedBridge.far, OrderedBridge.near, rayEndpoint, hm] using kay
    · intro side
      cases side
      · exact zneq 2 1 (by decide)
      · exact zneq 3 4 (by decide)
    · intro side
      cases side
      · exact m.lower 2
      · exact sub_nonneg.mpr (m.upper 3)
    · intro side
      cases side
      · exact m.upper 2
      · exact sub_le_self _ (m.lower 3)
    · intro side
      cases side
      · simpa [onSide,firstBridge,OrderedBridge.marked,hm] using h1
      · simpa [onSide,firstBridge,OrderedBridge.marked,hm] using reverse_mark h2
  have second : Nonempty (PositionedBridge (secondBridge z) (p 4) (p 5) (p 0)) := by
    apply position_bridge (onSide l i) (fun side => by cases side; exact hl; exact hi) ?_ ?_
      (onSide (m.time 6) (1-m.time 7)) ?_ ?_ ?_
    · intro side
      cases side
      · simpa [onSide, secondBridge, OrderedBridge.far, OrderedBridge.near, rayEndpoint, hm] using ell
      · simpa [onSide, secondBridge, OrderedBridge.far, OrderedBridge.near, rayEndpoint, z0, hm] using eye
    · intro side
      cases side
      · exact zneq 6 5 (by decide)
      · exact fun eq => zneq 7 0 (by decide) (eq.trans hzero.symm)
    · intro side
      cases side
      · exact m.lower 6
      · exact sub_nonneg.mpr (m.upper 7)
    · intro side
      cases side
      · exact m.upper 6
      · exact sub_le_self _ (m.lower 7)
    · intro side
      cases side
      · simpa [onSide,secondBridge,OrderedBridge.marked,hm] using h4
      · simpa [onSide,secondBridge,OrderedBridge.marked,hm] using reverse_mark h5
  exact first.elim (fun u => second.elim (fun v => ⟨u,v⟩))

private theorem normSqInt_symm (a b : Fin 8) : normSqInt a b = normSqInt b a := by
  have eq : (normSqInt a b : ℝ) = (normSqInt b a : ℝ) := by
    rw [normSqInt_cast,normSqInt_cast]
    unfold cornerNormSq
    apply Finset.sum_congr rfl
    intro j _
    ring
  exact_mod_cast eq

private theorem normSqInt_pos (a b : Fin 8) (h : a ≠ b) : 1 ≤ normSqInt a b := by
  revert a b
  decide +kernel

private theorem positioned_length {p : Circuit} {z : Fin 8 → Fin 8}
    (u : PositionedBridge (firstBridge z) (p 1) (p 2) (p 3))
    (v : PositionedBridge (secondBridge z) (p 4) (p 5) (p 0)) :
    length p = Real.sqrt (normSqInt 0 (z 1)) + Real.sqrt (normSqInt (z 4) (z 5)) +
      (u.flank false + u.flank true) + (v.flank false + v.flank true) := by
  have l0 := double_length_split (v.extension_nonneg true) (u.extension_nonneg false)
    (v.ray true) (u.ray false)
  have l3 := double_length_split (u.extension_nonneg true) (v.extension_nonneg false)
    (u.ray true) (v.ray false)
  change linkLength (p 0) (p 1) = (1+v.extension true+u.extension false) *
    Real.sqrt (cornerNormSq (bits 0) (bits (z 1))) at l0
  change linkLength (p 3) (p 4) = (1+u.extension true+v.extension false) *
    Real.sqrt (cornerNormSq (bits (z 4)) (bits (z 5))) at l3
  rw [← normSqInt_cast] at l0 l3
  rw [length_eq_links,l0,l3, linkLength_symm (p 2) (p 3), linkLength_symm (p 5) (p 0),
    u.flank_eq false,u.flank_eq true,v.flank_eq false,v.flank_eq true]
  simp only [firstBridge,secondBridge,OrderedBridge.near,OrderedBridge.far,onSide,
    Bool.false_eq_true,if_false,ite_true, normSqInt_symm (z 1) 0, normSqInt_symm (z 5) (z 4)]
  ring

private theorem checked_shapes (q a b r s c d : Fin 8) (h : validatePacked q [a,b,r,s,c,d] = true) :
    let code := lookupPacked q [a,b,r,s,c,d]
    let first : OrderedBridge := ⟨0,q,a,b,r,s⟩
    let second : OrderedBridge := ⟨r,s,c,d,0,q⟩
    decodeAbsence code first = true ∨ decodeAbsence code second = true ∨
      (decodeLong code 1 first = true ∧ decodeLong code 9 second = true) ∨
      ((q = 3 ∧ ([a,b,r,s,c,d] = [7,5,1,2,6,4] ∨ [a,b,r,s,c,d] = [7,6,2,1,5,4])) ∧
        decodeDiagonal code 1 first = true ∧ decodeDiagonal code 10 second = true) := by
  dsimp only
  simp only [validatePacked] at h
  split at h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · simp only [Bool.and_eq_true] at h
    exact Or.inr (Or.inr (Or.inl h))
  · simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    exact Or.inr (Or.inr (Or.inr ⟨h.1.1,h.1.2,h.2⟩))
  · contradiction


private def diagonalOrder (swap : Bool) : Fin 8 → Fin 8 :=
  if swap then eight 0 3 7 6 2 1 5 4 else eight 0 3 7 5 1 2 6 4

private def IsUnitDiagonalBridge (b : OrderedBridge) : Prop :=
  ∀ side, normSqInt (b.near side) (b.marked side) = 1 ∧
    dotInt (b.near side) (b.marked side) (b.far side) = 0 ∧
    normSqInt (b.near side) (b.far side) = 2

private theorem first_unit (swap : Bool) : IsUnitDiagonalBridge (firstBridge (diagonalOrder swap)) := by
  unfold IsUnitDiagonalBridge
  cases swap <;> decide +kernel

private theorem second_unit (swap : Bool) : IsUnitDiagonalBridge (secondBridge (diagonalOrder swap)) := by
  unfold IsUnitDiagonalBridge
  cases swap <;> decide +kernel

private theorem base_norms (swap : Bool) :
    normSqInt 0 (diagonalOrder swap 1) = 2 ∧
    normSqInt (diagonalOrder swap 4) (diagonalOrder swap 5) = 2 := by
  cases swap <;> decide +kernel

private theorem diagonal_flank_sum {b : OrderedBridge} {l m r : Point}
    (p : PositionedBridge b l m r) (unit : IsUnitDiagonalBridge b) {z start : ℕ}
    (cert : decodeDiagonal z start b = true) :
    let u := p.rise false
    0 < u ∧ p.extension false = u⁻¹/2 ∧ p.extension true = u⁻¹/2 ∧
      p.flank false + p.flank true = diagonalBridge u := by
  obtain ⟨eq, left, right⟩ := p.diagonal cert
  rw [←eq] at right
  dsimp only
  have pos : 0 < p.rise false := by
    have nonneg := p.rise_nonneg false
    by_contra! he
    have hz := le_antisymm he nonneg
    rw [hz,zero_mul] at left
    norm_num at left
  have extension (side : Bool) (h : p.rise false * p.extension side = (1:ℝ)/2) :
      p.extension side = (p.rise false)⁻¹/2 := by
    apply mul_left_cancel₀ pos.ne'
    rw [h, ←mul_div_assoc, mul_inv_cancel₀ pos.ne']
  have leq := extension false left
  have req := extension true right
  refine ⟨pos,leq,req,?_⟩
  unfold PositionedBridge.flank
  rw [(unit false).1,(unit false).2.1,(unit false).2.2,
    (unit true).1,(unit true).2.1,(unit true).2.2, leq, req, ←eq]
  norm_num only [Int.cast_one,Int.cast_zero,Int.reduceNeg,Int.cast_ofNat, mul_zero, zero_mul, add_zero]
  have hs : (1:ℝ)+2*((p.rise false)⁻¹/2)^2 = 1+(p.rise false)⁻¹^2/2 := by ring
  unfold flankLength
  simp only [mul_zero, zero_mul, add_zero]
  rw [hs]
  unfold diagonalBridge
  ring

private theorem diagonal_volume_from_points (p : Circuit) (u v : ℝ) (hu : 0 < u) (hv : 0 < v)
    (p0 : p 0 = diagonalModel u v 0) (p1 : p 1 = diagonalModel u v 1)
    (p2 : p 2 = diagonalModel u v 2) (p5 : p 5 = diagonalModel u v 5) :
    (1+max u v)^3/(max u v)^2 ≤ boxVolume p := by
  let w := max u v
  have hw : 0 < w := hu.trans_le (le_max_left _ _)
  have hwu : w⁻¹ ≤ u⁻¹ := inv_anti₀ hu (le_max_left _ _)
  have hwv : w⁻¹ ≤ v⁻¹ := inv_anti₀ hv (le_max_right _ _)
  let f : Fin 3 → ℝ := fun j => if j.val = 2 then 1+w else 1+w⁻¹
  have each (j : Fin 3) : f j ≤ width (fun i => p i j) := by
    have diff01 : (1+u⁻¹/2) - (-(v⁻¹/2)) ≤ width (fun i => p i j) ∨ j = 2 := by
      have hg : p 1 j - p 0 j ≤ width (fun i => p i j) := width_ge_difference (fun i => p i j) 1 0
      rw [p1,p0] at hg
      rcases cases_coordinate j with rfl | rfl | rfl
      · exact Or.inl hg
      · exact Or.inl hg
      · exact Or.inr rfl
    by_cases h : j = 2
    · subst j
      have h₁ : p 2 2 - p 0 2 ≤ width (fun i => p i 2) := width_ge_difference (fun i => p i 2) 2 0
      have h₂ : p 5 2 - p 0 2 ≤ width (fun i => p i 2) := width_ge_difference (fun i => p i 2) 5 0
      rw [p2,p0] at h₁
      rw [p5,p0] at h₂
      change (1+u)-0 ≤ _ at h₁
      change (1+v)-0 ≤ _ at h₂
      dsimp [f,w]
      exact (le_total v u).elim (fun h => by rw [max_eq_left h]; linarith)
        (fun h => by rw [max_eq_right h]; linarith)
    · have hj : j.val ≠ 2 := fun eq => h (Fin.ext eq)
      simp only [f,hj,if_false]
      linarith [diff01.resolve_right h]
  change _ ≤ ∏ j, width (fun i => p i j)
  calc
    (1+max u v)^3/(max u v)^2 = ∏ j : Fin 3, f j := by
      change (1+w)^3/w^2 = _
      norm_num [f, Fin.prod_univ_succ, Fin.val_succ, Fin.val_zero]
      field_simp [hw.ne'] <;> ring
    _ ≤ _ := Finset.prod_le_prod (fun j _ => by dsimp [f]; split <;> positivity)
      (fun j _ => each j)

private theorem positioned_diagonal {p : Circuit} (swap : Bool)
    (u : PositionedBridge (firstBridge (diagonalOrder swap)) (p 1) (p 2) (p 3))
    (v : PositionedBridge (secondBridge (diagonalOrder swap)) (p 4) (p 5) (p 0))
    {code : ℕ} (h₁ : decodeDiagonal code 1 (firstBridge (diagonalOrder swap)) = true)
    (h₂ : decodeDiagonal code 10 (secondBridge (diagonalOrder swap)) = true) :
    OppositeDiagonalBounds p := by
  obtain ⟨hu,ul,ur,lenU⟩ := diagonal_flank_sum u (first_unit swap) h₁
  obtain ⟨hv,vl,vr,lenV⟩ := diagonal_flank_sum v (second_unit swap) h₂
  refine ⟨u.rise false, v.rise false, hu,hv,?_,?_⟩
  · have lengths := positioned_length u v
    obtain ⟨n0,n3⟩ := base_norms swap
    rw [n0,n3,lenU,lenV] at lengths
    push_cast at lengths
    linarith
  · apply diagonal_volume_from_points _ _ _ hu hv
    · funext j
      have e := v.ray true j
      rw [vr] at e
      cases swap <;> rcases cases_coordinate j with rfl | rfl | rfl <;>
        norm_num [onSide,secondBridge,OrderedBridge.far,OrderedBridge.near,
          diagonalOrder,eight,diagonalModel,coordinates,bits,bit,Nat.testBit,Nat.shiftRight_eq_div_pow] at e ⊢ <;> linarith
    · funext j
      have e := u.ray false j
      rw [ul] at e
      cases swap <;> rcases cases_coordinate j with rfl | rfl | rfl <;>
        norm_num [onSide,firstBridge,OrderedBridge.far,OrderedBridge.near,
          diagonalOrder,eight,diagonalModel,coordinates,bits,bit,Nat.testBit,Nat.shiftRight_eq_div_pow] at e ⊢ <;> linarith
    · funext j
      have e := u.formula false j
      rw [(u.diagonal h₁).2.1] at e
      cases swap <;> rcases cases_coordinate j with rfl | rfl | rfl <;>
        norm_num [firstBridge,OrderedBridge.far,OrderedBridge.near,OrderedBridge.marked,
          diagonalOrder,eight,diagonalModel,coordinates,bits,bit,Nat.testBit,Nat.shiftRight_eq_div_pow] at e ⊢ <;> linarith
    · funext j
      have e := v.formula false j
      rw [(v.diagonal h₂).2.1] at e
      cases swap <;> rcases cases_coordinate j with rfl | rfl | rfl <;>
        norm_num [secondBridge,OrderedBridge.far,OrderedBridge.near,OrderedBridge.marked,
          diagonalOrder,eight,diagonalModel,coordinates,bits,bit,Nat.testBit,Nat.shiftRight_eq_div_pow] at e ⊢ <;> linarith

private theorem matches_diagonal_order (z : Fin 8 → Fin 8) (h₀ : z 0 = 0) (hq : z 1 = 3)
    (h : [z 2,z 3,z 4,z 5,z 6,z 7] = [7,5,1,2,6,4] ∨
       [z 2,z 3,z 4,z 5,z 6,z 7] = [7,6,2,1,5,4]) : ∃ b, z = diagonalOrder b := by
  rcases h with h | h
  · simp only [List.cons.injEq, and_true] at h
    obtain ⟨h₂,h₃,h₄,h₅,h₆,h₇⟩ := h
    refine ⟨false,?_⟩
    funext i
    fin_cases i <;> first | exact h₀ | exact hq | exact h₂ | exact h₃ | exact h₄ | exact h₅ | exact h₆ | exact h₇
  · simp only [List.cons.injEq, and_true] at h
    obtain ⟨h₂,h₃,h₄,h₅,h₆,h₇⟩ := h
    refine ⟨true,?_⟩
    funext i
    fin_cases i <;> first | exact h₀ | exact hq | exact h₂ | exact h₃ | exact h₄ | exact h₅ | exact h₆ | exact h₇


private theorem classify_marked {p : Circuit} (m : MarkedCircuit p)
    (z : Fin 8 → Fin 8) (hz : Function.Injective z) (h₀ : z 0 = 0)
    (hq : z 1 ∈ normalizedHeads) (hm : ∀ i, bits (z i) = m.corner i)
    (short : length p < (31:ℝ)/2) : OppositeDiagonalBounds p := by
  let code := lookupPacked (z 1) [z 2,z 3,z 4,z 5,z 6,z 7]
  have checked := packed_of_perm (z 1) (z 2) (z 3) (z 4) (z 5) (z 6) (z 7) hq (remaining_perm z hz h₀)
  obtain ⟨⟨u,v⟩⟩ := position_circuit m z hz h₀ hm
  have classes := checked_shapes (z 1) (z 2) (z 3) (z 4) (z 5) (z 6) (z 7) checked
  change decodeAbsence code (firstBridge z) = true ∨ decodeAbsence code (secondBridge z) = true ∨
    (decodeLong code 1 (firstBridge z) = true ∧ decodeLong code 9 (secondBridge z) = true) ∨
    ((z 1 = 3 ∧ ([z 2,z 3,z 4,z 5,z 6,z 7] = [7,5,1,2,6,4] ∨
      [z 2,z 3,z 4,z 5,z 6,z 7] = [7,6,2,1,5,4])) ∧
      decodeDiagonal code 1 (firstBridge z) = true ∧ decodeDiagonal code 10 (secondBridge z) = true) at classes
  rcases classes with absent | absent | ⟨long₁,long₂⟩ | ⟨⟨sameHead,order⟩,dia₁,dia₂⟩
  · exact (u.absent absent).elim
  · exact (v.absent absent).elim
  · have len := positioned_length u v
    have different (a b : Fin 8) (h : a ≠ b) : z a ≠ z b := fun he => h (hz he)
    have one : 0 ≠ z 1 := fun h => different 0 1 (by decide) (h₀.trans h)
    have chord₁ : 1 ≤ Real.sqrt (normSqInt 0 (z 1)) := by
      apply Real.le_sqrt_of_sq_le
      norm_num
      exact_mod_cast normSqInt_pos 0 (z 1) one
    have chord₂ : 1 ≤ Real.sqrt (normSqInt (z 4) (z 5)) := by
      apply Real.le_sqrt_of_sq_le
      norm_num
      exact_mod_cast normSqInt_pos (z 4) (z 5) (different 4 5 (by decide))
    have ⟨a,b⟩ := u.long long₁
    have ⟨c,d⟩ := v.long long₂
    exfalso
    linarith
  · obtain ⟨swap,h⟩ := matches_diagonal_order z h₀ sameHead order
    subst z
    exact positioned_diagonal swap u v dia₁ dia₂

private theorem classify_short {p : Circuit} (h : CoversCube p) (len : length p < (31:ℝ)/2) :
    OppositeDiagonalBounds p := by
  obtain ⟨k,⟨m⟩⟩ := get_marked_circuit p h
  obtain ⟨σ,mask,hzero,hq⟩ := marked_normalize m
  let n := m.transform σ mask
  let z : Fin 8 → Fin 8 := indexBits.symm ∘ n.corner
  let p' : Circuit := fun i => transformedPoint σ mask (cycleShift k p i)
  have hl : length p' = length p :=
    (transformedPoint_length σ mask (cycleShift k p)).trans (cycleShift_length k p)
  have hv : boxVolume p' = boxVolume p :=
    (transformedPoint_volume σ mask (cycleShift k p)).trans (cycleShift_volume k p)
  have coded (i : Fin 8) : bits (z i) = n.corner i := indexBits.apply_symm_apply _
  have bound : OppositeDiagonalBounds p' := classify_marked n z (indexBits.symm.injective.comp n.injective)
    hzero hq coded (by rw [hl]; exact len)
  simpa only [OppositeDiagonalBounds,hl,hv] using bound

theorem a374883_disproof :
    ¬ IsLeast {v : ℝ | ∃ p : Circuit, IsShortest p ∧ boxVolume p = v}
      ((7 + 3 * Real.sqrt 5) / 2) :=
  refute_of_short_classification (fun _ => classify_short)


end OMA.S_oeis_a374883

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a374883.main) :=
  OMA.S_oeis_a374883.a374883_disproof
