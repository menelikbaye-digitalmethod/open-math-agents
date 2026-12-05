import OMAStatements.S_mo_337484
import Mathlib

namespace OMA.P_mo_337484

open OMA.S_mo_337484
open Classical

/-! ### Part 1: the action of the simple reflections on `W × ZMod 2` -/

lemma zmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := by decide

lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  revert x; decide

lemma dihedral_aux {G : Type*} [Group G] (a b t : G) (ha : a * a = 1) (hb : b * b = 1) (n : ℕ) :
    (a * (b * t * b) * a = b * (a * b) ^ n) ↔ t = b * (a * b) ^ (n + 2) := by
  have ha' : ∀ x : G, a * (a * x) = x := fun x => by rw [← mul_assoc, ha, one_mul]
  have hb' : ∀ x : G, b * (b * x) = x := fun x => by rw [← mul_assoc, hb, one_mul]
  have hp : (a * b) ^ (n + 2) = a * (b * ((a * b) ^ n * (a * b))) := by
    rw [pow_succ (a * b) (n + 1), pow_succ' (a * b) n]
    simp only [mul_assoc]
  constructor
  · intro h
    have h2 : t = b * (a * (a * (b * t * b) * a) * a) * b := by
      simp [mul_assoc, ha', hb', ha, hb]
    rw [h2, h, hp]
    simp [mul_assoc]
  · intro h
    rw [h, hp]
    simp [mul_assoc, ha', hb', ha, hb]

lemma dihedral_aux1 {G : Type*} [Group G] (a b t : G) (ha : a * a = 1) (hb : b * b = 1) :
    (b * t * b = a) ↔ t = b * (a * b) ^ (0 + 1) := by
  have ha' : ∀ x : G, a * (a * x) = x := fun x => by rw [← mul_assoc, ha, one_mul]
  have hb' : ∀ x : G, b * (b * x) = x := fun x => by rw [← mul_assoc, hb, one_mul]
  constructor
  · intro h
    have h2 : t = b * (b * t * b) * b := by
      simp [mul_assoc, hb', hb]
    rw [h2, h]
    simp [mul_assoc]
  · intro h
    rw [h]
    simp [mul_assoc, hb', hb]

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- The action of the simple reflection `s i` on `W × ZMod 2`. -/
noncomputable def sig (i : B) (p : W × ZMod 2) : W × ZMod 2 :=
  (cs.simple i * p.1 * cs.simple i, p.2 + if p.1 = cs.simple i then 1 else 0)

lemma sig_invol (i : B) : Function.Involutive (sig cs i) := by
  rintro ⟨t, e⟩
  have h1 : cs.simple i * (cs.simple i * t * cs.simple i) * cs.simple i = t := by
    simp [mul_assoc]
  have h2 : (cs.simple i * t * cs.simple i = cs.simple i) ↔ t = cs.simple i := by
    constructor
    · intro h
      rw [← h1, h]
      simp
    · intro h
      rw [h]
      simp
  simp only [sig, h1, h2]
  by_cases h : t = cs.simple i
  · simp only [if_pos h, add_assoc, zmod2_one_add_one, add_zero]
  · simp only [if_neg h, add_zero]

/-- The same as a permutation. -/
noncomputable def sigPerm (i : B) : Equiv.Perm (W × ZMod 2) :=
  Function.Involutive.toPerm (sig cs i) (sig_invol cs i)

lemma sigPerm_apply (i : B) (p : W × ZMod 2) : sigPerm cs i p = sig cs i p := rfl

lemma sigPerm_pow (i j : B) (k : ℕ) : ∀ (t : W) (e : ZMod 2),
    ((sigPerm cs i * sigPerm cs j) ^ k) (t, e) =
      ((cs.simple i * cs.simple j) ^ k * t * (cs.simple j * cs.simple i) ^ k,
        e + ∑ n ∈ Finset.range (2 * k),
          if t = cs.simple j * (cs.simple i * cs.simple j) ^ n then 1 else 0) := by
  induction k with
  | zero => intro t e; simp
  | succ k ih =>
    intro t e
    have h0 : (sigPerm cs i * sigPerm cs j) (t, e) =
        (cs.simple i * (cs.simple j * t * cs.simple j) * cs.simple i,
          e + (if t = cs.simple j then 1 else 0) +
            if cs.simple j * t * cs.simple j = cs.simple i then 1 else 0) := rfl
    rw [pow_succ, Equiv.Perm.mul_apply, h0, ih]
    have ha := cs.simple_mul_simple_self i
    have hb := cs.simple_mul_simple_self j
    have e1 : (cs.simple i * cs.simple j) ^ k *
        (cs.simple i * (cs.simple j * t * cs.simple j) * cs.simple i) *
        (cs.simple j * cs.simple i) ^ k =
        (cs.simple i * cs.simple j) ^ (k + 1) * t * (cs.simple j * cs.simple i) ^ (k + 1) := by
      rw [pow_succ (cs.simple i * cs.simple j) k, pow_succ' (cs.simple j * cs.simple i) k]
      simp only [mul_assoc]
    have e2 : 2 * (k + 1) = 2 * k + 1 + 1 := by ring
    rw [e1, e2, Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [dihedral_aux _ _ t ha hb, dihedral_aux1 _ _ t ha hb, pow_zero, mul_one]
    congr 1
    ring

lemma sigPerm_liftable : M.IsLiftable (sigPerm cs) := by
  intro i j
  refine Equiv.ext ?_
  rintro ⟨t, e⟩
  rw [sigPerm_pow]
  have h1 : (cs.simple i * cs.simple j) ^ M i j = 1 := cs.simple_mul_simple_pow i j
  have h2 : (cs.simple j * cs.simple i) ^ M i j = 1 := by
    rw [M.symmetric i j]; exact cs.simple_mul_simple_pow j i
  rw [h1, h2, two_mul, Finset.sum_range_add]
  simp only [pow_add, h1, one_mul, mul_one, CharTwo.add_self_eq_zero, add_zero]
  rfl

/-- The representation of `W` on `W × ZMod 2`. -/
noncomputable def Phi : W →* Equiv.Perm (W × ZMod 2) :=
  cs.lift ⟨sigPerm cs, sigPerm_liftable cs⟩

lemma Phi_simple (i : B) (p : W × ZMod 2) : Phi cs (cs.simple i) p = sig cs i p := by
  unfold Phi
  rw [cs.lift_apply_simple]
  rfl

/-- The second coordinate of the representation: `eta w t = 1` says that `t` is a right inversion
of `w` (for reflections `t`). -/
noncomputable def eta (w t : W) : ZMod 2 := (Phi cs w (t, 0)).2

lemma Phi_apply (w t : W) (e : ZMod 2) : Phi cs w (t, e) = (w * t * w⁻¹, e + eta cs w t) := by
  refine cs.simple_induction_left
    (p := fun w => ∀ t e, Phi cs w (t, e) = (w * t * w⁻¹, e + eta cs w t)) w ?_ ?_ t e
  · intro t e
    simp [eta]
  · intro w i ih t e
    have key : ∀ e, Phi cs (cs.simple i * w) (t, e) =
        (cs.simple i * (w * t * w⁻¹) * cs.simple i,
          e + eta cs w t + if w * t * w⁻¹ = cs.simple i then 1 else 0) := by
      intro e
      rw [map_mul, Equiv.Perm.mul_apply, ih, Phi_simple]
      rfl
    have h0 : eta cs (cs.simple i * w) t =
        eta cs w t + if w * t * w⁻¹ = cs.simple i then 1 else 0 := by
      show (Phi cs (cs.simple i * w) (t, 0)).2 = _
      rw [key 0]
      simp
    rw [key e, h0]
    simp [mul_assoc, add_assoc]

lemma eta_mul (x y t : W) : eta cs (x * y) t = eta cs y t + eta cs x (y * t * y⁻¹) := by
  have h := Phi_apply cs (x * y) t 0
  rw [map_mul, Equiv.Perm.mul_apply, Phi_apply cs y, Phi_apply cs x] at h
  have h' := congrArg Prod.snd h
  simp only [zero_add] at h'
  exact h'.symm

lemma eta_one (t : W) : eta cs 1 t = 0 := by simp [eta]

lemma eta_simple (i : B) (t : W) : eta cs (cs.simple i) t = if t = cs.simple i then 1 else 0 := by
  unfold eta
  rw [Phi_simple]
  simp [sig]

/-! ### Part 2: inversions -/

lemma length_lt_of_eta_word (ω : List B) (t : W) (h : eta cs (cs.wordProd ω) t = 1) :
    cs.length (cs.wordProd ω * t) < ω.length := by
  induction ω with
  | nil => simp [eta_one] at h
  | cons i ω ih =>
    rw [cs.wordProd_cons, eta_mul, eta_simple] at h
    by_cases hc : cs.wordProd ω * t * (cs.wordProd ω)⁻¹ = cs.simple i
    · have h6 : t = (cs.wordProd ω)⁻¹ * cs.simple i * cs.wordProd ω := by
        rw [← hc]; group
      have h3 : cs.simple i * cs.wordProd ω * t = cs.wordProd ω := by
        rw [h6]; simp [mul_assoc]
      rw [cs.wordProd_cons, h3]
      have := cs.length_wordProd_le ω
      simp only [List.length_cons]
      omega
    · rw [if_neg hc, add_zero] at h
      have h4 := ih h
      rw [cs.wordProd_cons, mul_assoc]
      have h5 := cs.length_mul_le (cs.simple i) (cs.wordProd ω * t)
      rw [cs.length_simple] at h5
      simp only [List.length_cons]
      omega

lemma length_lt_of_eta (w t : W) (h : eta cs w t = 1) : cs.length (w * t) < cs.length w := by
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced w
  have := length_lt_of_eta_word cs ω t h
  rw [hω.eq]
  exact this

lemma eta_refl {t : W} (ht : cs.IsReflection t) : eta cs t t = 1 := by
  obtain ⟨u, i, rfl⟩ := ht
  have h1 : eta cs (u * u⁻¹) (u * cs.simple i * u⁻¹) = 0 := by rw [mul_inv_cancel, eta_one]
  have e1 : u⁻¹ * (u * cs.simple i * u⁻¹) * u⁻¹⁻¹ = cs.simple i := by group
  have e2 : cs.simple i * cs.simple i * (cs.simple i)⁻¹ = cs.simple i := by simp
  rw [eta_mul, e1] at h1
  rw [eta_mul cs (u * cs.simple i) u⁻¹, e1, eta_mul cs u (cs.simple i), e2, eta_simple, if_pos rfl]
  linear_combination h1

lemma lt_iff_eta {t : W} (ht : cs.IsReflection t) (w : W) :
    cs.length (w * t) < cs.length w ↔ eta cs w t = 1 := by
  constructor
  · intro h
    rcases zmod2_cases (eta cs w t) with h0 | h0
    · have e3 : t * t * t⁻¹ = t := by group
      have h1 : eta cs (w * t) t = 1 := by
        rw [eta_mul, eta_refl cs ht, e3, h0, add_zero]
      have h2 := length_lt_of_eta cs (w * t) t h1
      rw [mul_assoc, ht.mul_self, mul_one] at h2
      omega
    · exact h0
  · exact length_lt_of_eta cs w t

lemma left_lt_iff_eta {t : W} (ht : cs.IsReflection t) (w : W) :
    cs.length (t * w) < cs.length w ↔ eta cs w⁻¹ t = 1 := by
  rw [← lt_iff_eta cs ht]
  have e : cs.length (w⁻¹ * t) = cs.length (t * w) := by
    rw [← cs.length_inv (t * w), mul_inv_rev, ht.inv]
  rw [e, cs.length_inv]

lemma conj_simple_refl {t : W} (ht : cs.IsReflection t) (i : B) :
    cs.IsReflection (cs.simple i * t * cs.simple i) := by
  have := ht.conj (cs.simple i)
  rwa [cs.inv_simple] at this

/-- The key lemma: a Bruhat step `a → t * a` with `t ≠ s` is carried by `s` to a Bruhat step
`s * a → s * (t * a)`. -/
lemma key_step {t a : W} (ht : cs.IsReflection t) (h : cs.length a < cs.length (t * a)) (i : B)
    (hne : t ≠ cs.simple i) :
    cs.length (cs.simple i * a) < cs.length (cs.simple i * (t * a)) := by
  have ht' := conj_simple_refl cs ht i
  have htt : t * (t * a) = a := by rw [← mul_assoc, ht.mul_self, one_mul]
  have e : cs.simple i * a = (cs.simple i * t * cs.simple i) * (cs.simple i * (t * a)) := by
    simp [mul_assoc, htt]
  have e2 : cs.simple i * (cs.simple i * t * cs.simple i) * cs.simple i = t := by
    simp [mul_assoc]
  have h1 : eta cs (t * a)⁻¹ t = 1 := by
    rw [← left_lt_iff_eta cs ht, ← mul_assoc, ht.mul_self, one_mul]
    exact h
  have h2 : ¬ (cs.simple i * t * cs.simple i = cs.simple i) := by
    intro hc
    apply hne
    rw [← e2, hc]
    simp
  rw [e, left_lt_iff_eta cs ht', mul_inv_rev, cs.inv_simple, eta_mul, eta_simple, cs.inv_simple,
    e2, h1, if_neg h2, zero_add]

/-! ### Part 3: the Bruhat order -/

lemma le_of_left {t a : W} (ht : cs.IsReflection t) (h : cs.length a < cs.length (t * a)) :
    BruhatLE cs a (t * a) := by
  refine Relation.ReflTransGen.single ⟨a⁻¹ * t * a, ?_, by group, h⟩
  have := ht.conj a⁻¹
  simpa using this

lemma le_refl (a : W) : BruhatLE cs a a := Relation.ReflTransGen.refl

lemma le_trans {a b c : W} (h1 : BruhatLE cs a b) (h2 : BruhatLE cs b c) : BruhatLE cs a c :=
  Relation.ReflTransGen.trans h1 h2

lemma le_cases {a b : W} (h : BruhatLE cs a b) : a = b ∨ cs.length a < cs.length b := by
  unfold BruhatLE at h
  induction h with
  | refl => left; rfl
  | tail hab hbc ih =>
    obtain ⟨t, -, -, hl⟩ := hbc
    right
    rcases ih with rfl | ih
    · exact hl
    · omega

lemma lt_simple_iff (w : W) (i : B) :
    BruhatLT cs w (cs.simple i * w) ↔ cs.length w < cs.length (cs.simple i * w) := by
  constructor
  · rintro ⟨h, hne⟩
    rcases le_cases cs h with h | h
    · exact absurd h hne
    · exact h
  · intro h
    refine ⟨le_of_left cs (cs.isReflection_simple i) h, fun hc => ?_⟩
    rw [← hc] at h
    exact lt_irrefl _ h

lemma step_simple {c b : W}
    (hstep : ∃ t : W, cs.IsReflection t ∧ b = c * t ∧ cs.length c < cs.length b) (i : B) :
    b = cs.simple i * c ∨ BruhatLE cs (cs.simple i * c) (cs.simple i * b) := by
  obtain ⟨t, ht, rfl, hl⟩ := hstep
  have ht' : cs.IsReflection (c * t * c⁻¹) := ht.conj c
  have e : c * t = (c * t * c⁻¹) * c := by group
  by_cases hs : c * t * c⁻¹ = cs.simple i
  · left
    rw [e, hs]
  · right
    rw [e] at hl ⊢
    have h2 := key_step cs ht' hl i hs
    have ht'' := conj_simple_refl cs ht' i
    have e3 : cs.simple i * ((c * t * c⁻¹) * c) =
        (cs.simple i * (c * t * c⁻¹) * cs.simple i) * (cs.simple i * c) := by
      simp [mul_assoc]
    rw [e3] at h2 ⊢
    exact le_of_left cs ht'' h2

lemma claimA {a b : W} (h : BruhatLE cs a b) (i : B) :
    BruhatLE cs (cs.simple i * a) b ∨ BruhatLE cs (cs.simple i * a) (cs.simple i * b) := by
  unfold BruhatLE at h
  induction h with
  | refl => right; exact le_refl cs _
  | tail hac hcb ih =>
    rcases ih with ih | ih
    · left
      exact Relation.ReflTransGen.tail ih hcb
    · rcases step_simple cs hcb i with h | h
      · left
        rw [h]
        exact ih
      · right
        exact le_trans cs ih h

lemma claimB {a b : W} (h : BruhatLE cs a b) (i : B) :
    BruhatLE cs a (cs.simple i * b) ∨ BruhatLE cs (cs.simple i * a) (cs.simple i * b) := by
  unfold BruhatLE at h
  induction h with
  | refl => right; exact le_refl cs _
  | tail hac hcb ih =>
    rcases step_simple cs hcb i with h | h
    · left
      rw [h, cs.simple_mul_simple_cancel_left]
      exact hac
    · rcases ih with ih | ih
      · left
        exact le_trans cs ih h
      · right
        exact le_trans cs ih h

lemma simple_mul_le {w : W} (i : B) (hd : cs.length (cs.simple i * w) < cs.length w) :
    BruhatLE cs (cs.simple i * w) w := by
  have h2 : BruhatLE cs (cs.simple i * w) (cs.simple i * (cs.simple i * w)) :=
    le_of_left cs (cs.isReflection_simple i) (by rwa [cs.simple_mul_simple_cancel_left])
  rwa [cs.simple_mul_simple_cancel_left] at h2

/-- Lifting, first half. -/
lemma lift1 {u w : W} (h : BruhatLE cs u w) (i : B)
    (hu : cs.length u < cs.length (cs.simple i * u)) :
    BruhatLE cs u (cs.simple i * w) := by
  rcases claimB cs h i with h1 | h1
  · exact h1
  · exact le_trans cs (le_of_left cs (cs.isReflection_simple i) hu) h1

/-- Lifting, second half. -/
lemma lift2 {u w : W} (h : BruhatLE cs u w) (i : B)
    (hd : cs.length (cs.simple i * w) < cs.length w) :
    BruhatLE cs (cs.simple i * u) w := by
  rcases claimA cs h i with h1 | h1
  · exact h1
  · exact le_trans cs h1 (simple_mul_le cs i hd)

lemma one_le : ∀ (n : ℕ) (w : W), cs.length w = n → BruhatLE cs 1 w := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro w hw
    by_cases h1 : w = 1
    · subst h1
      exact le_refl cs _
    · obtain ⟨i, hi⟩ := cs.exists_leftDescent_of_ne_one h1
      have hi' : cs.length (cs.simple i * w) < cs.length w := hi
      have h2 := ih _ (hw ▸ hi') (cs.simple i * w) rfl
      exact le_trans cs h2 (simple_mul_le cs i hi')

lemma le_top (w0 : W) (hmax : ∀ w, cs.length w ≤ cs.length w0) :
    ∀ (n : ℕ) (x : W), cs.length x = n → BruhatLE cs x w0 := by
  have hdesc : ∀ i, cs.length (cs.simple i * w0) < cs.length w0 := by
    intro i
    have h3 := hmax (cs.simple i * w0)
    rcases cs.length_simple_mul w0 i with h | h <;> omega
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hx
    by_cases h1 : x = 1
    · subst h1
      exact one_le cs _ w0 rfl
    · obtain ⟨i, hi⟩ := cs.exists_leftDescent_of_ne_one h1
      have hi' : cs.length (cs.simple i * x) < cs.length x := hi
      have h2 := ih _ (hx ▸ hi') (cs.simple i * x) rfl
      have h3 := lift2 cs h2 i (hdesc i)
      rwa [cs.simple_mul_simple_cancel_left] at h3

lemma exists_proj (I : Set B) : ∀ (n : ℕ) (w : W), cs.length w = n →
    ∃ p : W, (∀ i ∈ I, cs.length p < cs.length (cs.simple i * p)) ∧
      ∀ x : W, (∀ i ∈ I, cs.length x < cs.length (cs.simple i * x)) →
        BruhatLE cs x w → BruhatLE cs x p := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro w hw
    by_cases hall : ∀ i ∈ I, cs.length w < cs.length (cs.simple i * w)
    · exact ⟨w, hall, fun x _ hx => hx⟩
    · push Not at hall
      obtain ⟨i, hiI, hi⟩ := hall
      have hi' : cs.length (cs.simple i * w) < cs.length w := by
        rcases cs.length_simple_mul w i with h | h <;> omega
      obtain ⟨p, hp, hp2⟩ := ih _ (hw ▸ hi') (cs.simple i * w) rfl
      exact ⟨p, hp, fun x hx hxw => hp2 x hx (lift1 cs hxw i (hx i hiI))⟩

end OMA.P_mo_337484

theorem OMA.solution : type_of% @OMA.S_mo_337484.main := by
  intro B W _ _ M cs I
  obtain ⟨w0, hmax⟩ := Finite.exists_max (fun w : W => cs.length w)
  obtain ⟨p, hp, hp2⟩ := OMA.P_mo_337484.exists_proj cs I _ w0 rfl
  refine ⟨p, fun i hi => (OMA.P_mo_337484.lt_simple_iff cs p i).2 (hp i hi), fun x hx => ?_⟩
  exact hp2 x (fun i hi => (OMA.P_mo_337484.lt_simple_iff cs x i).1 (hx i hi))
    (OMA.P_mo_337484.le_top cs w0 hmax _ x rfl)
