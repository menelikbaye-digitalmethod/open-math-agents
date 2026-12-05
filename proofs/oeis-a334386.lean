import OMAStatements.S_oeis_a334386

/-! A three-cycle counts the fixed triangles modulo three. The three double
transpositions act freely: an integral equilateral triangle invariant under a
half-turn would give a nonzero integer solution of 2s² = 3(d² + e²).
Thus the number of triangles is a multiple of four and has the stated residue
modulo twelve. -/

namespace A334386OrbitCounting

/-- Count modulo three by the fixed points of a permutation of order dividing three.
Closure and the third-iterate identity are only needed on `s`. -/
theorem card_mod_three {α : Type*} [DecidableEq α] (s : Finset α) (f : α → α)
    (hmem : ∀ x ∈ s, f x ∈ s) (hthree : ∀ x ∈ s, f (f (f x)) = x) :
    s.card ≡ (s.filter fun x => f x = x).card [MOD 3] := by
  classical
  let F : Function.End s := fun x => ⟨f x, hmem x x.property⟩
  have hF : F ^ 3 ^ 1 = 1 := by
    funext x
    exact Subtype.ext (hthree x x.property)
  let e : Function.fixedPoints F ≃ ↥(s.filter fun x => f x = x) :=
    { toFun := fun x => ⟨x.val.val, Finset.mem_filter.mpr ⟨x.val.property, congrArg Subtype.val x.property⟩⟩
      invFun := fun x => ⟨⟨x.val, (Finset.mem_filter.mp x.property).1⟩,
        Subtype.ext (Finset.mem_filter.mp x.property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h := Equiv.Perm.card_fixedPoints_modEq hF
  simpa only [Fintype.card_congr e, Fintype.card_coe] using h

/-- Two commuting involutions generate a free Klein-four action if neither generator
nor their product fixes a point. -/
theorem four_dvd_card_of_involutions {X : Type*} (f g : X → X)
    (hf : ∀ x, f (f x) = x) (hg : ∀ x, g (g x) = x)
    (hcomm : ∀ x, g (f x) = f (g x))
    (hnf : ∀ x, f x ≠ x) (hng : ∀ x, g x ≠ x) (hnfg : ∀ x, f (g x) ≠ x) :
    4 ∣ Nat.card X := by
  let act : ZMod 2 × ZMod 2 → X → X := fun v x =>
    if v.1 = 0 then (if v.2 = 0 then x else g x) else (if v.2 = 0 then f x else f (g x))
  have bits (z : ZMod 2) : z = 0 ∨ z = 1 := by
    fin_cases z
    · exact Or.inl rfl
    · exact Or.inr rfl
  have add_ones : (1 + 1 : ZMod 2) = 0 := by decide
  let : AddAction (ZMod 2 × ZMod 2) X :=
    { vadd := act
      zero_vadd := fun _ => rfl
      add_vadd := by
        rintro ⟨a,b⟩ ⟨c,d⟩ x
        change act ((a,b) + (c,d)) x = act (a,b) (act (c,d) x)
        rcases bits a with rfl | rfl <;> rcases bits b with rfl | rfl <;>
          rcases bits c with rfl | rfl <;> rcases bits d with rfl | rfl <;>
          simp [act, add_ones, hf, hg, hcomm] }
  have hstab (x : X) : AddAction.stabilizer (ZMod 2 × ZMod 2) x = ⊥ := by
    apply (AddSubgroup.eq_bot_iff_forall _).mpr
    rintro ⟨a,b⟩ h
    change act (a,b) x = x at h
    rcases bits a with rfl | rfl <;> rcases bits b with rfl | rfl <;> simp_all [act]
  have h := Nat.card_congr (AddAction.selfEquivOrbitsQuotientProd hstab)
  rw [Nat.card_prod, Nat.card_prod] at h
  simp only [Nat.card_eq_fintype_card, ZMod.card] at h
  exact ⟨_, h.trans (Nat.mul_comm _ _)⟩

end A334386OrbitCounting

namespace TetrahedronCount

private lemma mod_three_sum (x y : ℕ) (h : 3 ∣ x^2 + y^2) : 3 ∣ x ∧ 3 ∣ y := by
  have hm : (x : ZMod 3)^2 + (y : ZMod 3)^2 = 0 := by
    have hz := (ZMod.natCast_eq_zero_iff (x^2+y^2) 3).2 h
    simpa using hz
  have finite_check : ∀ a b : ZMod 3, a^2 + b^2 = 0 → a = 0 ∧ b = 0 := by decide
  obtain ⟨hx, hy⟩ := finite_check _ _ hm
  exact ⟨(ZMod.natCast_eq_zero_iff x 3).1 hx, (ZMod.natCast_eq_zero_iff y 3).1 hy⟩

lemma no_altitude_nat (t x y : ℕ) (h : 2 * t^2 = 3 * (x^2+y^2)) : t = 0 := by
  induction t using Nat.strong_induction_on generalizing x y with
  | h t smaller =>
    by_contra hn
    have hm : (2 : ZMod 3) * (t : ZMod 3)^2 = 0 := by
      have hz := congrArg (fun z : ℕ => (z : ZMod 3)) h
      push_cast at hz
      rw [show (3 : ZMod 3) = 0 by decide, zero_mul] at hz
      exact hz
    have finite_check : ∀ a : ZMod 3, 2*a^2 = 0 → a = 0 := by decide
    obtain ⟨k, rfl⟩ := (ZMod.natCast_eq_zero_iff t 3).1 (finite_check _ hm)
    have hs : x^2+y^2 = 6*k^2 := by nlinarith [h]
    obtain ⟨ha, hb⟩ := mod_three_sum x y (by rw [hs]; exact ⟨2*k^2, by ring⟩)
    obtain ⟨a, rfl⟩ := ha
    obtain ⟨b, rfl⟩ := hb
    have rz := smaller k (by omega) a b (by nlinarith [hs])
    omega

lemma no_altitude_int (t x y : ℤ) (h : 2*t^2 = 3*(x^2+y^2)) : x = 0 ∧ y = 0 := by
  have hn : 2*t.natAbs^2 = 3*(x.natAbs^2+y.natAbs^2) := by
    zify
    simpa [sq_abs] using h
  have htz := no_altitude_nat _ _ _ hn
  have ht : t = 0 := Int.natAbs_eq_zero.mp htz
  subst t
  constructor <;> nlinarith [sq_nonneg x, sq_nonneg y]

end TetrahedronCount

namespace A334386Half
open OMA.S_oeis_a334386

def flip {n : ℕ} (x : Point n) : Point n := ![x 1, x 0, x 3, x 2]

abbrev coord {n : ℕ} (x : Point n) (i : Fin 4) : ℤ := ((x i).val : ℤ)

private lemma dist_sq_cast (a b : ℕ) : ((Nat.dist a b : ℕ) : ℤ)^2 = ((a : ℤ) - b)^2 := by
  rcases le_total a b with h|h
  · rw [Nat.dist_eq_sub_of_le h, Nat.cast_sub h]; ring
  · rw [Nat.dist_eq_sub_of_le_right h, Nat.cast_sub h]

private lemma dist_formula {n : ℕ} (x y : Point n) : (squaredDist x y : ℤ) =
    (coord x 0 - coord y 0)^2 + (coord x 1 - coord y 1)^2 +
    (coord x 2 - coord y 2)^2 + (coord x 3 - coord y 3)^2 := by
  simp [squaredDist, Fin.sum_univ_succ, dist_sq_cast, coord]
  ring

private lemma sum_formula {n : ℕ} {x : Point n} (hg : x ∈ grid n) :
    coord x 0 + coord x 1 + coord x 2 + coord x 3 = ((n-1 : ℕ) : ℤ) := by
  have h := (Finset.mem_filter.1 hg).2
  simp [Fin.sum_univ_succ] at h
  unfold coord
  omega

private lemma coord_eq_of_fixed {n : ℕ} {x : Point n} (h : flip x = x) :
    coord x 1 = coord x 0 ∧ coord x 3 = coord x 2 := by
  exact ⟨congrArg (fun w : Point n => coord w 0) h, congrArg (fun w : Point n => coord w 2) h⟩

lemma flip_pair_forces {n : ℕ} {x y : Point n} (hx : x ∈ grid n) (hy : y ∈ grid n)
    (hfix : flip x = x) (hd : squaredDist x y = squaredDist y (flip y)) : flip y = y := by
  obtain ⟨hx1,hx3⟩ := coord_eq_of_fixed hfix
  have hsum := (sum_formula hx).trans (sum_formula hy).symm
  rw [hx1,hx3] at hsum
  have eqd := congrArg (fun t : ℕ => (t : ℤ)) hd
  rw [dist_formula, dist_formula, hx1, hx3] at eqd
  change _ = (coord y 0 - coord y 1)^2 + (coord y 1 - coord y 0)^2 +
    (coord y 2 - coord y 3)^2 + (coord y 3 - coord y 2)^2 at eqd
  have he : 2*(2*coord x 0-coord y 0-coord y 1)^2 =
      3*((coord y 0-coord y 1)^2+(coord y 2-coord y 3)^2) := by
    linear_combination 2*eqd + (2*coord x 0 - coord y 0 - coord y 1 - 2*coord x 2 + coord y 2 + coord y 3)*hsum
  obtain ⟨h01,h23⟩ := TetrahedronCount.no_altitude_int _ _ _ he
  have hy01 : y 0 = y 1 := Fin.ext (by unfold coord at h01; omega)
  have hy23 : y 2 = y 3 := Fin.ext (by unfold coord at h23; omega)
  funext i
  fin_cases i <;> simp [flip, hy01, hy23]

end A334386Half

namespace A334386FixedLine

open OMA.S_oeis_a334386 Finset

/-- On the fixed axis, the sum of the two free coordinates is constant on each grid. -/
private theorem pair_sum {n : ℕ} {p q : Point n} (hp : p ∈ grid n) (hq : q ∈ grid n)
    (fp : p 0 = p 1 ∧ p 2 = p 3) (fq : q 0 = q 1 ∧ q 2 = q 3) :
    (p 0).val + (p 2).val = (q 0).val + (q 2).val := by
  have hp' := (mem_filter.mp hp).2
  have hq' := (mem_filter.mp hq).2
  simp only [Fin.sum_univ_four, ← fp.1, ← fp.2, ← fq.1, ← fq.2] at hp' hq'
  omega

/-- The squared distance from an endpoint on the face `x 0 = 0` is four times
 the square of the first coordinate. -/
private theorem dist_from_endpoint {n : ℕ} {p q : Point n} (hp : p ∈ grid n) (hq : q ∈ grid n)
    (fp : p 0 = p 1 ∧ p 2 = p 3) (fq : q 0 = q 1 ∧ q 2 = q 3) (h0 : (p 0).val = 0) :
    squaredDist p q = 4 * (q 0).val ^ 2 := by
  have hs := pair_sum hp hq fp fq
  have hd : Nat.dist (p 2).val (q 2).val = (q 0).val := by unfold Nat.dist; omega
  simp only [squaredDist, Fin.sum_univ_four, ← fp.1, ← fp.2, ← fq.1, ← fq.2,
    h0, Nat.dist_zero_left, hd]
  ring

/-- A face-meeting nondegenerate equilateral triangle cannot lie on the fixed axis
of the double transposition `(01)(23)`. -/
theorem no_three_on_axis {n : ℕ} (t : Finset (Point n)) (ht : t ∈ triangles n)
    (hf : ∀ x ∈ t, x 0 = x 1 ∧ x 2 = x 3) : False := by
  obtain ⟨hgrid, hface, heq⟩ := mem_filter.mp ht
  obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hgrid
  obtain ⟨p, hp, h0⟩ := hface 0
  have hc : (t.erase p).card = 2 := by rw [card_erase_of_mem hp, hcard]
  obtain ⟨q, r, hqr, hset⟩ := card_eq_two.mp hc
  have hq : q ∈ t.erase p := hset ▸ by simp
  have hr : r ∈ t.erase p := hset ▸ by simp
  obtain ⟨hqp, hqt⟩ := mem_erase.mp hq
  obtain ⟨hrp, hrt⟩ := mem_erase.mp hr
  have hside := heq p hp q hqt r hrt hqp.symm hqr hrp
  rw [dist_from_endpoint (hsub hp) (hsub hqt) (hf _ hp) (hf _ hqt) h0,
    dist_from_endpoint (hsub hp) (hsub hrt) (hf _ hp) (hf _ hrt) h0] at hside
  have eq0 : q 0 = r 0 := Fin.ext (by nlinarith)
  have hs := pair_sum (hsub hqt) (hsub hrt) (hf _ hqt) (hf _ hrt)
  rw [eq0] at hs
  have eq2 : q 2 = r 2 := Fin.ext (by omega)
  obtain ⟨q01,q23⟩ := hf q hqt
  obtain ⟨r01,r23⟩ := hf r hrt
  apply hqr
  funext i
  fin_cases i <;> simp_all

end A334386FixedLine

/-! Coordinate permutations and the free Klein four action on admissible triangles. -/

namespace A334386Four

open OMA.S_oeis_a334386

abbrev Perm4 := Equiv.Perm (Fin 4)

def move {n : ℕ} (σ : Perm4) (x : Point n) : Point n := fun i => x (σ i)

def onSets {n : ℕ} (σ : Perm4) (t : Finset (Point n)) := t.image (move σ)

lemma move_inj {n : ℕ} (σ : Perm4) : Function.Injective (move (n := n) σ) := by
  intro x y h
  funext i
  simpa [move] using congrFun h (σ.symm i)

lemma grid_move {n : ℕ} (σ : Perm4) {x : Point n} (hx : x ∈ grid n) :
    move σ x ∈ grid n := by
  have hsum := (Finset.mem_filter.mp hx).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Equiv.sum_comp σ (fun i => (x i).val)).trans hsum⟩

lemma dist_move {n : ℕ} (σ : Perm4) (x y : Point n) :
    squaredDist (move σ x) (move σ y) = squaredDist x y :=
  Equiv.sum_comp σ (fun i => (Nat.dist (x i).val (y i).val) ^ 2)

lemma triangles_move {n : ℕ} (σ : Perm4) {t : Finset (Point n)} (ht : t ∈ triangles n) :
    onSets σ t ∈ triangles n := by
  obtain ⟨hcard, hface, heq⟩ := Finset.mem_filter.mp ht
  obtain ⟨hgrid, hcard⟩ := Finset.mem_powersetCard.mp hcard
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact grid_move σ (hgrid hx)
  · exact (Finset.card_image_of_injective _ (move_inj σ)).trans hcard
  · intro i
    obtain ⟨x, hx, hi⟩ := hface (σ i)
    exact ⟨move σ x, Finset.mem_image_of_mem _ hx, hi⟩
  · rintro x hx y hy z hz hxy hyz hzx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hz
    rw [dist_move, dist_move]
    exact heq a ha b hb c hc (fun h => hxy (congrArg _ h))
      (fun h => hyz (congrArg _ h)) (fun h => hzx (congrArg _ h))

lemma onSets_comp {n : ℕ} (σ τ : Perm4) (t : Finset (Point n)) :
    onSets σ (onSets τ t) = onSets (σ.trans τ) t := by
  unfold onSets
  rw [Finset.image_image]
  rfl

lemma onSets_id {n : ℕ} (t : Finset (Point n)) : onSets (Equiv.refl _) t = t := by
  change t.image id = t
  exact Finset.image_id

def first : Perm4 := (Equiv.swap 0 1).trans (Equiv.swap 2 3)
def second : Perm4 := (Equiv.swap 0 2).trans (Equiv.swap 1 3)

lemma first_flip {n : ℕ} (x : Point n) :
    move first x = ![x 1, x 0, x 3, x 2] := by
  funext i
  fin_cases i <;> rfl

lemma first_twice {n : ℕ} (x : Point n) : move first (move first x) = x := by
  funext i
  fin_cases i <;> rfl

lemma dist_symm {n : ℕ} (x y : Point n) : squaredDist x y = squaredDist y x := by
  unfold squaredDist
  exact Finset.sum_congr rfl (fun i _ => by rw [Nat.dist_comm])

lemma first_free {n : ℕ}
    (pair : ∀ {x y : Point n}, x ∈ grid n → y ∈ grid n → move first x = x →
      squaredDist x y = squaredDist y (move first y) → move first y = y)
    (no : ∀ {t : Finset (Point n)}, t ∈ triangles n → (∀ x ∈ t, move first x = x) → False)
    {t : Finset (Point n)} (ht : t ∈ triangles n) : onSets first t ≠ t := by
  intro hstab
  have keep (x) (hx : x ∈ t) : move first x ∈ t :=
    hstab ▸ Finset.mem_image_of_mem (move first) hx
  obtain ⟨hcard, _, heq⟩ := Finset.mem_filter.mp ht
  obtain ⟨hg, hc⟩ := Finset.mem_powersetCard.mp hcard
  have fixed : ∃ x ∈ t, move first x = x := by
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hc
    have ha := keep a (by simp)
    have hb := keep b (by simp)
    have hcc := keep c (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hcc
    have hor : move first a = a ∨ move first b = b ∨ move first c = c := by
      grind [first_twice]
    rcases hor with h | h | h
    · exact ⟨a, by simp, h⟩
    · exact ⟨b, by simp, h⟩
    · exact ⟨c, by simp, h⟩
  obtain ⟨x, hx, hfx⟩ := fixed
  apply no ht
  intro y hy
  by_contra hfy
  have hxy : x ≠ y := fun h => hfy (h ▸ hfx)
  have hxf : x ≠ move first y := by
    intro h
    have he := congrArg (move first) h
    rw [hfx, first_twice] at he
    exact hxy he
  exact hfy <| pair (hg hx) (hg hy) hfx <| (dist_symm x y).trans
    (heq y hy x hx (move first y) (keep y hy) hxy.symm hxf hfy)

def onTriangle {n : ℕ} (σ : Perm4) (t : ↥(triangles n)) : ↥(triangles n) :=
  ⟨onSets σ t.val, triangles_move σ t.property⟩

lemma involutions {n : ℕ}
    (pair : ∀ {x y : Point n}, x ∈ grid n → y ∈ grid n → move first x = x →
      squaredDist x y = squaredDist y (move first y) → move first y = y)
    (no : ∀ {t : Finset (Point n)}, t ∈ triangles n → (∀ x ∈ t, move first x = x) → False) :
    ∃ f g : ↥(triangles n) → ↥(triangles n),
      (∀ t, f (f t) = t) ∧ (∀ t, g (g t) = t) ∧ (∀ t, g (f t) = f (g t)) ∧
      (∀ t, f t ≠ t) ∧ (∀ t, g t ≠ t) ∧ (∀ t, f (g t) ≠ t) := by
  have free (σ τ : Perm4) (hconj : first.trans τ = τ.trans σ) (t : ↥(triangles n)) :
      onSets σ t.val ≠ t.val := by
    intro h
    apply first_free pair no (triangles_move τ t.property)
    rw [onSets_comp, hconj, ← onSets_comp, h]
  refine ⟨onTriangle first, onTriangle second, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    apply Subtype.ext
    change onSets first (onSets first _) = _
    rw [onSets_comp, show first.trans first = Equiv.refl _ by decide, onSets_id]
  · intro t
    apply Subtype.ext
    change onSets second (onSets second _) = _
    rw [onSets_comp, show second.trans second = Equiv.refl _ by decide, onSets_id]
  · intro t
    apply Subtype.ext
    change onSets second (onSets first _) = onSets first (onSets second _)
    rw [onSets_comp, onSets_comp, show second.trans first = first.trans second by decide]
  · intro t h
    exact first_free pair no t.property (congrArg Subtype.val h)
  · intro t h
    exact free second (Equiv.swap 1 2) (by decide) t (congrArg Subtype.val h)
  · intro t h
    have he := congrArg Subtype.val h
    change onSets first (onSets second _) = _ at he
    rw [onSets_comp] at he
    exact free (first.trans second) (Equiv.swap 1 3) (by decide) t he

end A334386Four

namespace A334386Four
open OMA.S_oeis_a334386

lemma four_dvd_triangles (n : ℕ) : 4 ∣ (triangles n).card := by
  have hf (x : Point n) : move first x = A334386Half.flip x := first_flip x
  obtain ⟨f, g, hf', hg, hc, hnf, hng, hnfg⟩ := involutions (n := n)
    (fun hx hy hfix hdist => by
      simp only [hf] at hfix hdist ⊢
      exact A334386Half.flip_pair_forces hx hy hfix hdist)
    (fun {t} ht hfix => A334386FixedLine.no_three_on_axis t ht (fun x hx => by
      have he := (hf x).symm.trans (hfix x hx)
      exact ⟨(congrFun he 0).symm, (congrFun he 2).symm⟩))
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using
    A334386OrbitCounting.four_dvd_card_of_involutions f g hf' hg hc hnf hng hnfg

end A334386Four

namespace A334386Three
open Finset OMA.S_oeis_a334386

def cyclePoint {n : ℕ} (x : Point n) : Point n := ![x 1, x 2, x 0, x 3]

def cycle {n : ℕ} (t : Finset (Point n)) := t.image cyclePoint

def orbit {n : ℕ} (x : Point n) : Finset (Point n) :=
  {x, cyclePoint x, cyclePoint (cyclePoint x)}

theorem cycle_three {n : ℕ} (x : Point n) :
    cyclePoint (cyclePoint (cyclePoint x)) = x := by
  funext i
  fin_cases i <;> rfl

theorem fixed_coords {n : ℕ} {x : Point n} (h : cyclePoint x = x) :
    x 0 = x 1 ∧ x 1 = x 2 := by
  exact ⟨(congrFun h 0).symm, (congrFun h 1).symm⟩

theorem sum_coords {n : ℕ} {x : Point n} (hx : x ∈ grid n) :
    (x 0).val + (x 1).val + (x 2).val + (x 3).val = n-1 := by
  simpa [grid, Fin.sum_univ_four, add_assoc] using (mem_filter.mp hx).2

theorem cycle_grid {n : ℕ} {x : Point n} (hx : x ∈ grid n) : cyclePoint x ∈ grid n := by
  obtain h := sum_coords hx
  apply mem_filter.mpr
  refine ⟨mem_univ _, ?_⟩
  rw [Fin.sum_univ_four]
  change (x 1).val + (x 2).val + (x 0).val + (x 3).val = n-1
  omega

theorem cycle_dist {n : ℕ} (x y : Point n) :
    squaredDist (cyclePoint x) (cyclePoint y) = squaredDist x y := by
  simp only [squaredDist, Fin.sum_univ_four]
  change Nat.dist (x 1).val (y 1).val ^ 2 + _ + _ + _ = _
  dsimp [cyclePoint]
  omega

theorem dist_comm {n : ℕ} (x y : Point n) : squaredDist x y = squaredDist y x := by
  unfold squaredDist
  congr 1
  funext i
  rw [Nat.dist_comm]

theorem orbit_dist {n : ℕ} (x : Point n) :
    squaredDist x (cyclePoint x) = squaredDist x (cyclePoint (cyclePoint x)) ∧
    squaredDist x (cyclePoint x) = squaredDist (cyclePoint x) (cyclePoint (cyclePoint x)) := by
  constructor
  · calc
      _ = squaredDist (cyclePoint (cyclePoint x)) (cyclePoint (cyclePoint (cyclePoint x))) :=
        ((cycle_dist (cyclePoint x) (cyclePoint (cyclePoint x))).trans (cycle_dist x (cyclePoint x))).symm
      _ = _ := by rw [cycle_three, dist_comm]
  · exact (cycle_dist _ _).symm

theorem orbit_fixed {n : ℕ} (x : Point n) : cycle (orbit x) = orbit x := by
  ext y
  simp [cycle, orbit, cycle_three, or_comm, or_left_comm]

theorem orbit_card {n : ℕ} {x : Point n} (h : cyclePoint x ≠ x) : (orbit x).card = 3 := by
  have h2 : cyclePoint (cyclePoint x) ≠ x := by
    intro he
    have := congrArg cyclePoint he
    rw [cycle_three] at this
    exact h this.symm
  have h3 : cyclePoint x ≠ cyclePoint (cyclePoint x) := by
    intro he
    have := congrArg cyclePoint he
    rw [cycle_three] at this
    exact h2 this
  simp [orbit, h.symm, h2.symm, h3]

theorem orbit_in_triangle {n : ℕ} {t : Finset (Point n)} (ht : t ∈ triangles n)
    (hfix : cycle t = t) {x : Point n} (hx : x ∈ t) (hn : cyclePoint x ≠ x) :
    orbit x = t := by
  have closed : ∀ y ∈ t, cyclePoint y ∈ t := fun y hy => hfix ▸ mem_image_of_mem cyclePoint hy
  apply eq_of_subset_of_card_le
  · intro y hy
    simp only [orbit, mem_insert, mem_singleton] at hy
    rcases hy with rfl|rfl|rfl
    · exact hx
    · exact closed _ hx
    · exact closed _ (closed _ hx)
  · rw [orbit_card hn, (mem_powersetCard.mp (mem_filter.mp ht).1).2]


theorem apex_dist {n : ℕ} {p q : Point n} (hp : p ∈ grid n) (hq : q ∈ grid n)
    (fp : cyclePoint p = p) (fq : cyclePoint q = q) (h0 : (p 0).val = 0) :
    squaredDist p q = 12 * ((q 0).val)^2 := by
  obtain ⟨a,b⟩ := fixed_coords fp
  obtain ⟨c,d⟩ := fixed_coords fq
  have hp' := sum_coords hp
  have hq' := sum_coords hq
  have u : (p 3).val - (q 3).val = 3 * (q 0).val := by
    rw [← b, ← a] at hp'
    rw [← d, ← c] at hq'
    omega
  have v : (q 3).val ≤ (p 3).val := by
    rw [← b, ← a] at hp'
    omega
  simp only [squaredDist, Fin.sum_univ_four, ← b, ← a, ← d, ← c, h0, Nat.dist_zero_left,
    Nat.dist_eq_sub_of_le_right v, u]
  ring

theorem triangle_has_moved {n : ℕ} {t : Finset (Point n)} (ht : t ∈ triangles n) :
    ∃ x ∈ t, cyclePoint x ≠ x := by
  by_contra! hall
  obtain ⟨htg,hf,he⟩ := mem_filter.mp ht
  obtain ⟨hg,hcard⟩ := mem_powersetCard.mp htg
  obtain ⟨p, hp, hp0⟩ := hf 0
  have hc : (t.erase p).card = 2 := by rw [card_erase_of_mem hp, hcard]
  obtain ⟨q,r,hqr,hset⟩ := card_eq_two.mp hc
  have hq : q ∈ t.erase p := hset ▸ by simp
  have hr : r ∈ t.erase p := hset ▸ by simp
  obtain ⟨hqp, hqt⟩ := mem_erase.mp hq
  obtain ⟨hrp, hrt⟩ := mem_erase.mp hr
  have heq := he p hp q hqt r hrt hqp.symm hqr hrp
  rw [apex_dist (hg hp) (hg hqt) (hall _ hp) (hall _ hqt) hp0,
      apex_dist (hg hp) (hg hrt) (hall _ hp) (hall _ hrt) hp0] at heq
  have h0 : q 0 = r 0 := Fin.ext (by nlinarith)
  obtain ⟨qa,qb⟩ := fixed_coords (hall _ hqt)
  obtain ⟨ra,rb⟩ := fixed_coords (hall _ hrt)
  have h1 : q 1 = r 1 := qa.symm.trans (h0.trans ra)
  have h2 : q 2 = r 2 := qb.symm.trans (h1.trans rb)
  have hq' := sum_coords (hg hqt)
  have hr' := sum_coords (hg hrt)
  rw [h0,h1,h2] at hq'
  have h3 : q 3 = r 3 := Fin.ext (by omega)
  apply hqr
  funext i
  fin_cases i <;> assumption

/-- Pick the unique rotation with coordinate zero first and a positive third coordinate. -/
theorem choose_rotation {n : ℕ} {x : Point n}
    (hzero : (x 0).val = 0 ∨ (x 1).val = 0 ∨ (x 2).val = 0)
    (hnon : (x 0).val ≠ 0 ∨ (x 1).val ≠ 0 ∨ (x 2).val ≠ 0) :
    ∃ y ∈ orbit x, (y 0).val = 0 ∧ 0 < (y 2).val := by
  by_cases h0 : (x 0).val=0 <;> by_cases h1 : (x 1).val=0 <;> by_cases h2 : (x 2).val=0
  all_goals first
    | exact ⟨x, by simp [orbit], h0, Nat.pos_of_ne_zero h2⟩
    | exact ⟨cyclePoint x, by simp [orbit], h1, Nat.pos_of_ne_zero h0⟩
    | exact ⟨cyclePoint (cyclePoint x), by simp [orbit], h2, Nat.pos_of_ne_zero h1⟩
    | omega

theorem canonical_point {n : ℕ} {t : Finset (Point n)} (ht : t ∈ triangles n)
    (hfix : cycle t = t) : ∃ p ∈ t, (p 0).val=0 ∧ 0 < (p 2).val ∧ (p 3).val=0 := by
  obtain ⟨x,hx,hn⟩ := triangle_has_moved ht
  have he := orbit_in_triangle ht hfix hx hn
  obtain ⟨_,hf,_⟩ := mem_filter.mp ht
  have h0 := hf 0
  have h3 := hf 3
  rw [← he] at h0 h3
  obtain ⟨y,hy,hy0⟩ := h0
  obtain ⟨z,hz,hz3⟩ := h3
  simp only [orbit, mem_insert, mem_singleton] at hy hz
  have hzero : (x 0).val=0 ∨ (x 1).val=0 ∨ (x 2).val=0 := by
    rcases hy with rfl|rfl|rfl
    · exact Or.inl hy0
    · exact Or.inr (Or.inl hy0)
    · exact Or.inr (Or.inr hy0)
  have hthird : (x 3).val=0 := by rcases hz with rfl|rfl|rfl <;> exact hz3
  have hnon : (x 0).val≠0 ∨ (x 1).val≠0 ∨ (x 2).val≠0 := by
    by_contra! allzero
    apply hn
    funext i
    fin_cases i <;> apply Fin.ext <;> dsimp [cyclePoint] <;> omega
  obtain ⟨p,hp,pa,pb⟩ := choose_rotation hzero hnon
  refine ⟨p, he ▸ hp, pa, pb, ?_⟩
  simp only [orbit, mem_insert, mem_singleton] at hp
  rcases hp with rfl|rfl|rfl <;> exact hthird


def vertex (n : ℕ) (i : Fin (n-1)) : Point n :=
  ![⟨0,by have := i.isLt; omega⟩, ⟨i.val,by have := i.isLt; omega⟩,
    ⟨n-1-i.val,by have := i.isLt; omega⟩, ⟨0,by have := i.isLt; omega⟩]

theorem vertex_grid (n : ℕ) (i : Fin (n-1)) : vertex n i ∈ grid n := by
  apply mem_filter.mpr
  refine ⟨mem_univ _, ?_⟩
  rw [Fin.sum_univ_four]
  change 0+i.val+(n-1-i.val)+0=n-1
  omega

theorem vertex_moved (n : ℕ) (i : Fin (n-1)) : cyclePoint (vertex n i) ≠ vertex n i := by
  intro h
  have ⟨a,b⟩ := fixed_coords h
  have ha := congrArg Fin.val a
  have hb := congrArg Fin.val b
  change 0=i.val at ha
  change i.val=n-1-i.val at hb
  omega

theorem vertex_orbit_mem (n : ℕ) (i : Fin (n-1)) : orbit (vertex n i) ∈ triangles n := by
  let x := vertex n i
  have hx := vertex_grid n i
  have hc := orbit_card (vertex_moved n i)
  apply mem_filter.mpr
  refine ⟨mem_powersetCard.mpr ⟨?_,hc⟩, ?_, ?_⟩
  · intro z hz
    simp only [orbit, mem_insert, mem_singleton] at hz
    rcases hz with rfl|rfl|rfl
    · exact hx
    · exact cycle_grid hx
    · exact cycle_grid (cycle_grid hx)
  · intro j
    fin_cases j
    · exact ⟨x, by simp [orbit,x], rfl⟩
    · exact ⟨cyclePoint (cyclePoint x), by simp [orbit,x], rfl⟩
    · exact ⟨cyclePoint x, by simp [orbit,x], rfl⟩
    · exact ⟨x, by simp [orbit,x], rfl⟩
  · change ∀ a ∈ orbit x, ∀ b ∈ orbit x, ∀ c ∈ orbit x, a ≠ b → b ≠ c → c ≠ a →
      squaredDist a b = squaredDist a c
    intro a ha b hb c hc hab hbc hca
    simp only [orbit,mem_insert,mem_singleton] at ha hb hc
    obtain ⟨h1,h2⟩ := orbit_dist x
    have h3 := dist_comm x (cyclePoint x)
    have h4 := dist_comm x (cyclePoint (cyclePoint x))
    have h5 := dist_comm (cyclePoint x) (cyclePoint (cyclePoint x))
    grind

theorem vertex_orbit_inj {n : ℕ} {i j : Fin (n-1)}
    (h : orbit (vertex n i) = orbit (vertex n j)) : i=j := by
  have hx : vertex n i ∈ orbit (vertex n j) := h ▸ by simp [orbit]
  simp only [orbit,mem_insert,mem_singleton] at hx
  rcases hx with ha|hb|hc
  · exact Fin.ext (congrArg (@Fin.val n) (congrFun ha 1))
  · have := congrArg Fin.val (congrFun hb 2)
    change n-1-i.val=0 at this
    omega
  · have := congrArg Fin.val (congrFun hc 0)
    change 0=n-1-j.val at this
    omega

theorem fixed_card (n : ℕ) : ((triangles n).filter fun t => cycle t=t).card = n-1 := by
  classical
  rw [← Fintype.card_fin (n-1), ← card_univ]
  symm
  apply card_bij (fun (i : Fin (n-1)) _ => orbit (vertex n i))
  · intro i _
    exact mem_filter.mpr ⟨vertex_orbit_mem n i, orbit_fixed _⟩
  · intro i hi j hj h
    exact vertex_orbit_inj h
  · intro t ht
    obtain ⟨ht,hfix⟩ := mem_filter.mp ht
    obtain ⟨p,hp,pa,pb,pc⟩ := canonical_point ht hfix
    have hp' := sum_coords ((mem_powersetCard.mp (mem_filter.mp ht).1).1 hp)
    let i : Fin (n-1) := ⟨(p 1).val, by omega⟩
    have he : vertex n i = p := by
      funext j
      apply Fin.ext
      fin_cases j
      · exact pa.symm
      · rfl
      · change n-1-(p 1).val = (p 2).val
        omega
      · exact pc.symm
    exact ⟨i, mem_univ _, he ▸ orbit_in_triangle ht hfix hp (he ▸ vertex_moved n i)⟩


theorem cyclePoint_injective (n : ℕ) : Function.Injective (@cyclePoint n) := by
  intro x y h
  simpa only [cycle_three] using congrArg (fun z => cyclePoint (cyclePoint z)) h

theorem cycle_cube {n : ℕ} (t : Finset (Point n)) : cycle (cycle (cycle t)) = t := by
  simp [cycle, image_image, Function.comp_def, cycle_three]

theorem cycle_mem_triangle {n : ℕ} {t : Finset (Point n)} (ht : t ∈ triangles n) :
    cycle t ∈ triangles n := by
  obtain ⟨hgt,hf,he⟩ := mem_filter.mp ht
  obtain ⟨hg,hc⟩ := mem_powersetCard.mp hgt
  apply mem_filter.mpr
  refine ⟨mem_powersetCard.mpr ⟨?_,?z⟩, ?_, ?_⟩
  case z => rwa [cycle,card_image_of_injective _ (cyclePoint_injective n)]
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact cycle_grid (hg hx)
  · intro j
    let i : Fin 4 := ![1,2,0,3] j
    obtain ⟨x,hx,hij⟩ := hf i
    refine ⟨cyclePoint x,mem_image_of_mem _ hx, ?_⟩
    fin_cases j <;> exact hij
  · intro a ha b hb c hc hab hbc hca
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hc
    rw [cycle_dist,cycle_dist]
    exact he x hx y hy z hz (fun h => hab (congrArg cyclePoint h))
      (fun h => hbc (congrArg cyclePoint h)) (fun h => hca (congrArg cyclePoint h))

end A334386Three

namespace A334386Three

open OMA.S_oeis_a334386

theorem card_mod_three (n : ℕ) : (triangles n).card ≡ n-1 [MOD 3] := by
  have h := A334386OrbitCounting.card_mod_three (triangles n) cycle
    (fun _ ht => cycle_mem_triangle ht) (fun t _ => cycle_cube t)
  rwa [fixed_card] at h

theorem result_of_four (n : ℕ) (hfour : 4 ∣ (triangles n).card) :
    (triangles n).card ≡ 4 * (n-1) [MOD 12] := by
  have hthree := card_mod_three n
  unfold Nat.ModEq at hthree ⊢
  omega

end A334386Three

theorem OMA.solution : type_of% @OMA.S_oeis_a334386.main := by
  intro n _
  exact A334386Three.result_of_four n (A334386Four.four_dvd_triangles n)
