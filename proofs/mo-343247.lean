import OMAStatements.S_mo_343247
import Mathlib

/-!
# Disproof of Conjecture 1 of MathOverflow 343247: the defect of a Bruhat interval in type B_3

Counterexample: the Coxeter group of type B_3 (Mathlib's `CoxeterMatrix.B 3`), realised as signed
permutations written as windows `(g(1), g(2), g(3))`:
`x = (-2, 1, 3)` (length 2), `y = (-2, -1, 3)` (length 3), `w = (1, -3, -2)` (length 7), `x ≤ y ≤ w`.
`N(x,w)` has 5 elements and `ℓ(w) - ℓ(x) = 5`, so `df(x,w) = 0`; `N(y,w)` has 5 elements and
`ℓ(w) - ℓ(y) = 4`, so `df(y,w) = 1`.

Structure of the proof.
* Part 1 (window model). The simple reflections act on windows from the right (`act`); this gives an action `ra`
  of the Coxeter group on windows. Theorem `key` shows, by strong induction on the length, that the word length
  of `g` is the statistic `inv` (inversions + negative sum pairs + negative entries) of the window `ra e g` and
  that descents of the window are descents of `g`. Consequences: `length_eq` (exact lengths) and `ra_inj` (the
  action on the window of the identity is faithful). Facts about the 48 windows are checked by the kernel.
* Part 2 (any Coxeter system). `le_len`: `u ≤ v` in Bruhat order implies `u = v` or `ℓ(u) < ℓ(v)`.
* Part 3 (certificates). Every element is the product of one of 48 words (`cover`); the reflections are the
  products of 9 palindromic words (`refl_pal`, `refl_cover`). `chain_to` proves a Bruhat relation from a chain of
  reflections that each increase the length. `N_card` computes `|N(u,v)|` from a list of members with chains
  up to `v`, provided every other reflection `t` is excluded by lengths alone (`ℓ(t u) < ℓ(u)`, or
  `ℓ(t u) ≥ ℓ(v)` and `t u ≠ v`).
-/

namespace OMA.P_mo_343247

open OMA.S_mo_343247

/-! ## Part 1: the window model of the Coxeter group of type B_3 -/

/-- Windows `(g(1), g(2), g(3))` of signed permutations. -/
abbrev Win := ℤ × ℤ × ℤ

/-- Right multiplication by the simple reflection `s_i` on windows (`s_2` is the sign change). -/
def act : Win → Fin 3 → Win
  | (a, b, c), 0 => (a, c, b)
  | (a, b, c), 1 => (b, a, c)
  | (a, b, c), 2 => (-a, b, c)

/-- The length statistic of type B: inversions + negative sum pairs + negative entries. -/
def inv : Win → ℕ
  | (a, b, c) => (if b < a then 1 else 0) + (if c < a then 1 else 0) + (if c < b then 1 else 0) +
      (if a + b < 0 then 1 else 0) + (if a + c < 0 then 1 else 0) + (if b + c < 0 then 1 else 0) +
      (if a < 0 then 1 else 0) + (if b < 0 then 1 else 0) + (if c < 0 then 1 else 0)

/-- `s_i` is a right descent of the window. -/
def des : Win → Fin 3 → Bool
  | (_, b, c), 0 => decide (c < b)
  | (a, b, _), 1 => decide (b < a)
  | (a, _, _), 2 => decide (a < 0)

/-- The window of the identity. -/
abbrev e : Win := (1, 2, 3)

/-- The window of the product of a word. -/
def win (ω : List (Fin 3)) : Win := ω.foldl act e

/-- One word for each of the 48 elements. -/
def words : List (List (Fin 3)) := [
  [], [2], [0], [1], [1,2], [0,2],
  [2,1], [1,0], [0,1], [0,1,2], [2,1,2], [1,0,2],
  [1,2,1], [2,1,0], [0,2,1], [0,1,0], [0,2,1,2], [0,1,0,2],
  [2,1,0,2], [1,2,1,2], [0,1,2,1], [1,2,1,0], [1,0,2,1], [0,2,1,0],
  [1,0,2,1,2], [0,2,1,0,2], [0,1,2,1,2], [1,2,1,0,2], [0,1,2,1,0], [0,1,0,2,1],
  [2,1,0,2,1], [1,0,2,1,0], [2,1,0,2,1,2], [1,0,2,1,0,2], [0,1,0,2,1,2], [0,1,2,1,0,2],
  [0,2,1,0,2,1], [0,1,0,2,1,0], [1,2,1,0,2,1], [1,2,1,0,2,1,2], [0,2,1,0,2,1,2], [0,1,0,2,1,0,2],
  [1,0,2,1,0,2,1], [0,1,2,1,0,2,1], [0,1,2,1,0,2,1,2], [1,0,2,1,0,2,1,2], [0,1,0,2,1,0,2,1],
  [0,1,0,2,1,0,2,1,2]]

/-- The 48 windows. -/
def all : List Win := words.map win

/-- The entries of the Coxeter matrix of type B_3 (diagram `0 - 1 = 2`, the label of `1, 2` is 4). -/
def mfun (i j : Fin 3) : ℕ :=
  if i = j then 1 else if i.val + j.val = 3 then 4 else if i.val + j.val = 1 then 3 else 2

theorem e_mem : e ∈ all := by decide +kernel

theorem valid_act : ∀ x ∈ all, ∀ i : Fin 3, act x i ∈ all := by decide +kernel

/-- Multiplying by a non-descent increases the statistic by one and creates a descent. -/
theorem inv_act_asc : ∀ x ∈ all, ∀ i : Fin 3, des x i = false →
    inv (act x i) = inv x + 1 ∧ des (act x i) i = true := by decide +kernel

theorem des_braid : ∀ x ∈ all, ∀ i j : Fin 3, des x i = true → des x j = true → i ≠ j →
    des (act x j) i = true ∧ (mfun i j ≠ 2 → des (act (act x j) i) j = true) ∧
      (mfun i j = 4 → des (act (act (act x j) i) j) i = true) := by decide +kernel

theorem des_e : ∀ i : Fin 3, des e i = false := by decide

theorem act_act (x : Win) (i : Fin 3) : act (act x i) i = x := by
  obtain ⟨a, b, c⟩ := x
  fin_cases i <;> simp [act]

theorem act_rel2 (x : Win) (i j : Fin 3) (h : mfun i j = 2) :
    act (act (act (act x j) i) j) i = x := by
  obtain ⟨a, b, c⟩ := x
  fin_cases i <;> fin_cases j <;> first | exact absurd h (by decide) | simp [act]

theorem act_rel3 (x : Win) (i j : Fin 3) (h : mfun i j = 3) :
    act (act (act (act (act (act x j) i) j) i) j) i = x := by
  obtain ⟨a, b, c⟩ := x
  fin_cases i <;> fin_cases j <;> first | exact absurd h (by decide) | simp [act]

theorem act_rel4 (x : Win) (i j : Fin 3) (h : mfun i j = 4) :
    act (act (act (act (act (act (act (act x j) i) j) i) j) i) j) i = x := by
  obtain ⟨a, b, c⟩ := x
  fin_cases i <;> fin_cases j <;> first | exact absurd h (by decide) | simp [act]

/-- The Coxeter matrix of type B_3 from Mathlib. -/
abbrev cm : CoxeterMatrix (Fin 3) := CoxeterMatrix.B 3

theorem cm_eq (i j : Fin 3) : cm i j = mfun i j := by
  fin_cases i <;> fin_cases j <;> rfl

theorem end_mul_apply (f g : Function.End Win) (x : Win) : (f * g) x = f (g x) := rfl

theorem end_one_apply (x : Win) : (1 : Function.End Win) x = x := rfl

/-- Right multiplication by `s_i` as an endomorphism of the set of windows. -/
def actE (i : Fin 3) : Function.End Win := fun x => act x i

theorem act_liftable : @CoxeterMatrix.IsLiftable _ (Function.End Win) _ cm actE := by
  intro i j
  show (actE i * actE j) ^ (cm i j) = 1
  rw [cm_eq]
  rcases (by decide : ∀ i j : Fin 3,
    (i = j ∧ mfun i j = 1) ∨ mfun i j = 2 ∨ mfun i j = 3 ∨ mfun i j = 4) i j
    with ⟨rfl, h⟩ | h | h | h
  · rw [h]; funext x
    simp only [pow_succ, pow_zero, end_mul_apply, end_one_apply, actE]
    exact act_act x i
  · rw [h]; funext x
    simp only [pow_succ, pow_zero, one_mul, end_mul_apply, end_one_apply, actE]
    exact act_rel2 x i j h
  · rw [h]; funext x
    simp only [pow_succ, pow_zero, one_mul, end_mul_apply, end_one_apply, actE]
    exact act_rel3 x i j h
  · rw [h]; funext x
    simp only [pow_succ, pow_zero, one_mul, end_mul_apply, end_one_apply, actE]
    exact act_rel4 x i j h

/-- The Coxeter system of type B_3 (the group presented by the Coxeter matrix). -/
abbrev cs : CoxeterSystem cm cm.Group := cm.toCoxeterSystem

/-- The homomorphism from the group to the endomorphisms of the set of windows. -/
noncomputable def phi : cm.Group →* Function.End Win := cs.lift ⟨actE, act_liftable⟩

/-- The right action of the group on windows. -/
noncomputable def ra (x : Win) (g : cm.Group) : Win := phi g⁻¹ x

theorem ra_one (x : Win) : ra x 1 = x := by simp [ra, end_one_apply]

theorem ra_mul (x : Win) (g h : cm.Group) : ra x (g * h) = ra (ra x g) h := by
  simp [ra, mul_inv_rev, map_mul, end_mul_apply]

theorem ra_simple (x : Win) (i : Fin 3) : ra x (cs.simple i) = act x i := by
  simp only [ra, cs.inv_simple]
  rw [phi, cs.lift_apply_simple]
  rfl

theorem ra_mul_simple (x : Win) (g : cm.Group) (i : Fin 3) :
    ra x (g * cs.simple i) = act (ra x g) i := by
  rw [ra_mul, ra_simple]

theorem valid_ra (g : cm.Group) : ra e g ∈ all :=
  cs.simple_induction_right (p := fun g => ra e g ∈ all) g (by rw [ra_one]; exact e_mem)
    (fun w i h => by rw [ra_mul_simple]; exact valid_act _ h i)

/-- The braid relation `(s_j s_i)^m = 1` in the form `s_j s_i s_j ⋯ s_j = s_i` (`2m - 1` factors). -/
theorem braid (i j : Fin 3) :
    (mfun i j = 2 → cs.simple j * cs.simple i * cs.simple j = cs.simple i) ∧
    (mfun i j = 3 → cs.simple j * cs.simple i * cs.simple j * cs.simple i * cs.simple j
      = cs.simple i) ∧
    (mfun i j = 4 → cs.simple j * cs.simple i * cs.simple j * cs.simple i * cs.simple j *
      cs.simple i * cs.simple j = cs.simple i) := by
  have h := cs.simple_mul_simple_pow j i
  rw [cm.symmetric j i, cm_eq] at h
  refine ⟨fun hm => ?_, fun hm => ?_, fun hm => ?_⟩
  · rw [hm, pow_two] at h
    have h' := eq_inv_of_mul_eq_one_left (a := cs.simple j * cs.simple i * cs.simple j)
      (b := cs.simple i) (by simpa only [mul_assoc] using h)
    rwa [cs.inv_simple] at h'
  · rw [hm, pow_succ, pow_two] at h
    have h' := eq_inv_of_mul_eq_one_left
      (a := cs.simple j * cs.simple i * cs.simple j * cs.simple i * cs.simple j)
      (b := cs.simple i) (by simpa only [mul_assoc] using h)
    rwa [cs.inv_simple] at h'
  · rw [hm, pow_succ, pow_succ, pow_two] at h
    have h' := eq_inv_of_mul_eq_one_left
      (a := cs.simple j * cs.simple i * cs.simple j * cs.simple i * cs.simple j *
        cs.simple i * cs.simple j)
      (b := cs.simple i) (by simpa only [mul_assoc] using h)
    rwa [cs.inv_simple] at h'

/-- Length equals the statistic `inv` of the window, and window descents are descents. -/
theorem key (m : ℕ) : ∀ g : cm.Group, cs.length g = m →
    inv (ra e g) = m ∧ ∀ i, des (ra e g) i = true → cs.length (g * cs.simple i) < m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro g hg
    have dec : g ≠ 1 → ∃ j, cs.length (g * cs.simple j) = m - 1 ∧ 0 < m ∧
        inv (ra e g) = m ∧ des (ra e g) j = true := by
      intro hne
      obtain ⟨j, hj⟩ := cs.exists_rightDescent_of_ne_one hne
      have hj' : cs.length (g * cs.simple j) < cs.length g := hj
      have hl : cs.length (g * cs.simple j) = m - 1 := by
        rcases cs.length_mul_simple g j with h | h <;> omega
      have hpos : 0 < m := by omega
      obtain ⟨hinv, hdes⟩ := ih (m - 1) (by omega) (g * cs.simple j) hl
      have hnd : des (ra e (g * cs.simple j)) j = false := by
        by_contra hd
        have := hdes j (by simpa using hd)
        rw [cs.simple_mul_simple_cancel_right] at this
        omega
      have hx : act (ra e (g * cs.simple j)) j = ra e g := by
        rw [← ra_mul_simple, cs.simple_mul_simple_cancel_right]
      have h1 := inv_act_asc _ (valid_ra _) j hnd
      rw [hx] at h1
      exact ⟨j, hl, hpos, by omega, h1.2⟩
    have h1 : inv (ra e g) = m := by
      by_cases hne : g = 1
      · subst hne
        rw [cs.length_eq_zero_iff.mpr rfl] at hg
        subst hg
        rw [ra_one]
        decide
      · obtain ⟨j, -, -, h, -⟩ := dec hne
        exact h
    refine ⟨h1, fun i hi => ?_⟩
    have hne : g ≠ 1 := by
      rintro rfl
      rw [ra_one, des_e] at hi
      exact absurd hi (by decide)
    obtain ⟨j, hl, hpos, -, hdj⟩ := dec hne
    obtain ⟨-, hdes'⟩ := ih (m - 1) (by omega) (g * cs.simple j) hl
    by_cases hij : i = j
    · subst hij; omega
    obtain ⟨hb1, hb2, hb3⟩ := des_braid (ra e g) (valid_ra g) i j hi hdj hij
    rw [← ra_mul_simple] at hb1
    have hk := hdes' i hb1
    obtain ⟨br2, br3, br4⟩ := braid i j
    rcases (by decide : ∀ i j : Fin 3, i ≠ j → mfun i j = 2 ∨ mfun i j = 3 ∨ mfun i j = 4)
      i j hij with h2 | h3 | h4
    · have hg' : g * cs.simple i = g * cs.simple j * cs.simple i * cs.simple j := by
        conv_lhs => rw [← br2 h2]
        simp only [mul_assoc]
      rw [hg']
      have := cs.length_mul_simple (g * cs.simple j * cs.simple i) j
      omega
    · have hlk : cs.length (g * cs.simple j * cs.simple i) = m - 2 := by
        have := cs.length_mul_simple (g * cs.simple j) i
        omega
      obtain ⟨-, hdesk⟩ := ih (m - 2) (by omega) _ hlk
      have hdk : des (ra e (g * cs.simple j * cs.simple i)) j = true := by
        rw [ra_mul_simple, ra_mul_simple]
        exact hb2 (by omega)
      have hkj := hdesk j hdk
      have hg' : g * cs.simple i
          = g * cs.simple j * cs.simple i * cs.simple j * cs.simple i * cs.simple j := by
        conv_lhs => rw [← br3 h3]
        simp only [mul_assoc]
      rw [hg']
      have a1 := cs.length_mul_simple (g * cs.simple j * cs.simple i * cs.simple j) i
      have a2 := cs.length_mul_simple
        (g * cs.simple j * cs.simple i * cs.simple j * cs.simple i) j
      omega
    · have hlk : cs.length (g * cs.simple j * cs.simple i) = m - 2 := by
        have := cs.length_mul_simple (g * cs.simple j) i
        omega
      obtain ⟨-, hdesk⟩ := ih (m - 2) (by omega) _ hlk
      have hdk : des (ra e (g * cs.simple j * cs.simple i)) j = true := by
        rw [ra_mul_simple, ra_mul_simple]
        exact hb2 (by omega)
      have hkj := hdesk j hdk
      have hlk3 : cs.length (g * cs.simple j * cs.simple i * cs.simple j) = m - 3 := by
        have := cs.length_mul_simple (g * cs.simple j * cs.simple i) j
        omega
      obtain ⟨-, hdesk3⟩ := ih (m - 3) (by omega) _ hlk3
      have hdk3 : des (ra e (g * cs.simple j * cs.simple i * cs.simple j)) i = true := by
        rw [ra_mul_simple, ra_mul_simple, ra_mul_simple]
        exact hb3 h4
      have hki := hdesk3 i hdk3
      have hg' : g * cs.simple i = g * cs.simple j * cs.simple i * cs.simple j * cs.simple i *
          cs.simple j * cs.simple i * cs.simple j := by
        conv_lhs => rw [← br4 h4]
        simp only [mul_assoc]
      rw [hg']
      have a1 := cs.length_mul_simple
        (g * cs.simple j * cs.simple i * cs.simple j * cs.simple i) j
      have a2 := cs.length_mul_simple
        (g * cs.simple j * cs.simple i * cs.simple j * cs.simple i * cs.simple j) i
      have a3 := cs.length_mul_simple
        (g * cs.simple j * cs.simple i * cs.simple j * cs.simple i * cs.simple j * cs.simple i) j
      omega

theorem length_eq (g : cm.Group) : cs.length g = inv (ra e g) := ((key _ g rfl).1).symm

theorem ra_inj {g h : cm.Group} (hgh : ra e g = ra e h) : g = h := by
  have h1 : ra e (g * h⁻¹) = e := by rw [ra_mul, hgh, ← ra_mul, mul_inv_cancel, ra_one]
  have h2 : cs.length (g * h⁻¹) = 0 := by rw [length_eq, h1]; decide
  exact mul_inv_eq_one.mp (cs.length_eq_zero_iff.mp h2)

theorem ra_word (x : Win) (ω : List (Fin 3)) : ra x (cs.wordProd ω) = ω.foldl act x := by
  induction ω generalizing x with
  | nil => simp [ra_one]
  | cons i ω ih => rw [cs.wordProd_cons, ra_mul, ra_simple, ih, List.foldl_cons]

theorem ra_pi (ω : List (Fin 3)) : ra e (cs.wordProd ω) = win ω := ra_word e ω

theorem len_pi (ω : List (Fin 3)) : cs.length (cs.wordProd ω) = inv (win ω) := by
  rw [length_eq, ra_pi]

theorem pi_inj {ω ω' : List (Fin 3)} (h : win ω = win ω') : cs.wordProd ω = cs.wordProd ω' :=
  ra_inj (by rw [ra_pi, ra_pi, h])

/-! ## Part 2: Bruhat order and length in any Coxeter system -/

theorem le_len {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) {u v : W}
    (h : le cs u v) : u = v ∨ cs.length u < cs.length v := by
  unfold le at h
  induction h with
  | refl => exact Or.inl rfl
  | tail _ hstep ih =>
    obtain ⟨t, -, -, hlt⟩ := hstep
    rcases ih with rfl | h
    · exact Or.inr hlt
    · exact Or.inr (h.trans hlt)

/-! ## Part 3: elements, reflections and Bruhat chains in type B_3 -/

/-- Every element is the product of one of the 48 words. -/
theorem cover (g : cm.Group) : ∃ R ∈ words, g = cs.wordProd R := by
  obtain ⟨R, hR, hw⟩ := List.mem_map.mp (valid_ra g)
  exact ⟨R, hR, ra_inj (by rw [ra_pi]; exact hw.symm)⟩

/-- The palindromic word `R s_i R⁻¹` of a reflection. -/
def palW (p : List (Fin 3) × Fin 3) : List (Fin 3) := p.1 ++ p.2 :: p.1.reverse

/-- The 9 reflections. -/
def pal : List (List (Fin 3) × Fin 3) := [
  ([], 2), ([], 0), ([], 1), ([2], 1), ([1], 2), ([0], 1), ([0,2], 1), ([0,1], 2), ([1,0,2], 1)]

theorem pi_palW (p : List (Fin 3) × Fin 3) :
    cs.wordProd (palW p) = cs.wordProd p.1 * cs.simple p.2 * (cs.wordProd p.1)⁻¹ := by
  rw [palW, cs.wordProd_append, cs.wordProd_cons, cs.wordProd_reverse, mul_assoc]

theorem refl_pal (p : List (Fin 3) × Fin 3) : cs.IsReflection (cs.wordProd (palW p)) :=
  ⟨cs.wordProd p.1, p.2, pi_palW p⟩

theorem refl_table : ∀ R ∈ words, ∀ i : Fin 3, ∃ p ∈ pal, win (palW p) = win (palW (R, i)) := by
  decide +kernel

theorem refl_cover {t : cm.Group} (ht : cs.IsReflection t) :
    ∃ p ∈ pal, t = cs.wordProd (palW p) := by
  obtain ⟨g, i, rfl⟩ := ht
  obtain ⟨R, hR, rfl⟩ := cover g
  obtain ⟨p, hp, hw⟩ := refl_table R hR i
  exact ⟨p, hp, by rw [← pi_palW (R, i)]; exact pi_inj hw.symm⟩

/-- Each reflection of the chain `c`, applied on the left in turn starting from the word `U`, increases the
length. -/
def chainOK : List (Fin 3) → List (List (Fin 3) × Fin 3) → Bool
  | _, [] => true
  | U, p :: c => decide (inv (win U) < inv (win (palW p ++ U))) && chainOK (palW p ++ U) c

/-- The word at the end of the chain. -/
def chainEnd : List (Fin 3) → List (List (Fin 3) × Fin 3) → List (Fin 3)
  | U, [] => U
  | U, p :: c => chainEnd (palW p ++ U) c

theorem step_le (p : List (Fin 3) × Fin 3) (U : List (Fin 3))
    (h : inv (win U) < inv (win (palW p ++ U))) :
    le cs (cs.wordProd U) (cs.wordProd (palW p ++ U)) :=
  Relation.ReflTransGen.single ⟨cs.wordProd (palW p), refl_pal p, cs.wordProd_append _ _,
    by rw [len_pi, len_pi]; exact h⟩

theorem chain_le : ∀ (c : List (List (Fin 3) × Fin 3)) (U : List (Fin 3)), chainOK U c = true →
    le cs (cs.wordProd U) (cs.wordProd (chainEnd U c))
  | [], _, _ => Relation.ReflTransGen.refl
  | p :: c, U, h => by
    simp only [chainOK, Bool.and_eq_true, decide_eq_true_eq] at h
    exact Relation.ReflTransGen.trans (step_le p U h.1) (chain_le c _ h.2)

theorem chain_to (U V : List (Fin 3)) (c : List (List (Fin 3) × Fin 3)) (h : chainOK U c = true)
    (hV : win (chainEnd U c) = win V) : le cs (cs.wordProd U) (cs.wordProd V) := by
  rw [← pi_inj hV]
  exact chain_le c U h

/-- A list of reflections `t` with a chain from `t u` up to `v`. -/
abbrev Cert := List ((List (Fin 3) × Fin 3) × List (List (Fin 3) × Fin 3))

/-- Every listed reflection `t` satisfies `ℓ(u) < ℓ(t u)` and its chain leads from `t u` to `v`. -/
def memOK (U V : List (Fin 3)) (C : Cert) : Bool :=
  C.all fun q => decide (inv (win U) < inv (win (palW q.1 ++ U))) &&
    (chainOK (palW q.1 ++ U) q.2 && decide (win (chainEnd (palW q.1 ++ U) q.2) = win V))

/-- Every reflection `t` with `ℓ(u) < ℓ(t u)` and (`t u = v` or `ℓ(t u) < ℓ(v)`) is listed. -/
def exclOK (U V : List (Fin 3)) (C : Cert) : Bool :=
  pal.all fun p => !(decide (inv (win U) < inv (win (palW p ++ U))) &&
    (decide (win (palW p ++ U) = win V) || decide (inv (win (palW p ++ U)) < inv (win V)))) ||
    C.any fun q => decide (q.1 = p)

theorem N_eq (U V : List (Fin 3)) (C : Cert) (h1 : memOK U V C = true) (h2 : exclOK U V C = true) :
    N cs (cs.wordProd U) (cs.wordProd V) = {t | ∃ q ∈ C, t = cs.wordProd (palW q.1)} := by
  ext t
  constructor
  · rintro ⟨ht, hle1, hne, hle2⟩
    obtain ⟨p, hp, rfl⟩ := refl_cover ht
    rw [← cs.wordProd_append] at hle1 hne hle2
    have l1 : inv (win U) < inv (win (palW p ++ U)) := by
      rcases le_len cs hle1 with h | h
      · exact absurd h hne
      · rwa [len_pi, len_pi] at h
    have l2 : win (palW p ++ U) = win V ∨ inv (win (palW p ++ U)) < inv (win V) := by
      rcases le_len cs hle2 with h | h
      · left; rw [← ra_pi, h, ra_pi]
      · right; rwa [len_pi, len_pi] at h
    simp only [exclOK, List.all_eq_true] at h2
    have h3 := h2 p hp
    rw [Bool.or_eq_true] at h3
    rcases h3 with h3 | h3
    · exfalso
      simp only [Bool.not_eq_true', Bool.and_eq_false_iff, Bool.or_eq_false_iff,
        decide_eq_false_iff_not] at h3
      rcases h3 with h3 | ⟨h3, h4⟩
      · exact h3 l1
      · rcases l2 with l2 | l2
        · exact h3 l2
        · exact h4 l2
    · obtain ⟨q, hq, hqp⟩ := List.any_eq_true.mp h3
      exact ⟨q, hq, by rw [of_decide_eq_true hqp]⟩
  · rintro ⟨q, hq, rfl⟩
    simp only [memOK, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h1
    obtain ⟨m1, m2, m3⟩ := h1 q hq
    refine ⟨refl_pal q.1, ?_, ?_, ?_⟩
    · rw [← cs.wordProd_append]
      exact step_le q.1 U m1
    · rw [← cs.wordProd_append]
      intro h
      have h' := congrArg cs.length h
      rw [len_pi, len_pi] at h'
      omega
    · rw [← cs.wordProd_append]
      exact chain_to _ V q.2 m2 m3

theorem N_card (U V : List (Fin 3)) (C : Cert) (h1 : memOK U V C = true)
    (h2 : exclOK U V C = true) (h3 : (C.map fun q => win (palW q.1)).Nodup) :
    (N cs (cs.wordProd U) (cs.wordProd V)).ncard = C.length := by
  classical
  have hs : {t | ∃ q ∈ C, t = cs.wordProd (palW q.1)}
      = ↑((C.map fun q => cs.wordProd (palW q.1)).toFinset) := by
    ext t
    simp [eq_comm]
  have hf : (ra e ∘ fun q : (List (Fin 3) × Fin 3) × List (List (Fin 3) × Fin 3) =>
      cs.wordProd (palW q.1)) = fun q => win (palW q.1) := funext fun q => ra_pi _
  rw [N_eq U V C h1 h2, hs, Set.ncard_coe_finset, List.toFinset_card_of_nodup, List.length_map]
  apply List.Nodup.of_map (ra e)
  rw [List.map_map, hf]
  exact h3

/-! The data: words of `x`, `y`, `w`, two chains, and the members of `N(x,w)` and `N(y,w)`. -/

/-- `x`, with window `(-2, 1, 3)`. -/
def X : List (Fin 3) := [1,2]

/-- `y`, with window `(-2, -1, 3)`. -/
def Y : List (Fin 3) := [2,1,2]

/-- `w`, with window `(1, -3, -2)`. -/
def Wd : List (Fin 3) := [1,0,2,1,0,2,1]

def cXY : List (List (Fin 3) × Fin 3) := [([], 2)]

def cYW : List (List (Fin 3) × Fin 3) := [([], 0), ([], 1), ([], 0), ([2], 1)]

def NX : Cert := [
  (([], 2), [([], 0), ([], 1), ([], 0), ([2], 1)]),
  (([], 0), [([], 2), ([], 1), ([], 0), ([2], 1)]),
  (([2], 1), [([], 2), ([], 0), ([], 1), ([2], 1)]),
  (([0], 1), [([], 2), ([], 0), ([], 1), ([0,2], 1)]),
  (([1,0,2], 1), [([], 2), ([0], 1)])]

def NY : Cert := [
  (([], 0), [([], 1), ([], 0), ([2], 1)]),
  (([], 1), [([], 0), ([], 1), ([2], 1)]),
  (([0], 1), [([2], 1)]),
  (([0,2], 1), [([], 0), ([], 1), ([0,2], 1)]),
  (([1,0,2], 1), [([0], 1)])]

theorem data_ok : inv (win X) = 2 ∧ inv (win Y) = 3 ∧ inv (win Wd) = 7 ∧
    chainOK X cXY = true ∧ win (chainEnd X cXY) = win Y ∧
    chainOK Y cYW = true ∧ win (chainEnd Y cYW) = win Wd ∧
    memOK X Wd NX = true ∧ exclOK X Wd NX = true ∧ (NX.map fun q => win (palW q.1)).Nodup ∧
    memOK Y Wd NY = true ∧ exclOK Y Wd NY = true ∧ (NY.map fun q => win (palW q.1)).Nodup := by
  decide +kernel

end OMA.P_mo_343247

open OMA.S_mo_343247 OMA.P_mo_343247 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_343247.main) := by
  intro hmain
  obtain ⟨lx, ly, lw, cxy1, cxy2, cyw1, cyw2, mx, ex, dx, my, ey, dy⟩ := data_ok
  have hxy : le cs (cs.wordProd X) (cs.wordProd Y) := chain_to X Y cXY cxy1 cxy2
  have hyw : le cs (cs.wordProd Y) (cs.wordProd Wd) := chain_to Y Wd cYW cyw1 cyw2
  have hx : df cs (cs.wordProd X) (cs.wordProd Wd) = 0 := by
    rw [df, N_card X Wd NX mx ex dx, len_pi, len_pi, lx, lw]
    decide
  have hy : df cs (cs.wordProd Y) (cs.wordProd Wd) = 1 := by
    rw [df, N_card Y Wd NY my ey dy, len_pi, len_pi, ly, lw]
    decide
  have h := (hmain (Fin 3) cm cm.Group cs (cs.wordProd X) (cs.wordProd Wd)
    (Relation.ReflTransGen.trans hxy hyw)).mp hx (cs.wordProd Y) hxy hyw
  rw [hy] at h
  exact absurd h (by decide)
