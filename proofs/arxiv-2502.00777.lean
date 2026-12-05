import OMAStatements.S_arxiv_2502_00777

namespace VorE

open CoxeterSystem List

variable {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)


lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

noncomputable def eta (i : B) : Equiv.Perm (W × ZMod 2) := by
  classical
  exact
  { toFun := fun p => (cs.simple i * p.1 * cs.simple i, p.2 + if p.1 = cs.simple i then 1 else 0)
    invFun := fun p => (cs.simple i * p.1 * cs.simple i, p.2 + if p.1 = cs.simple i then 1 else 0)
    left_inv := by
      intro p
      have h1 : cs.simple i * (cs.simple i * p.1 * cs.simple i) * cs.simple i = p.1 := by
        simp [mul_assoc, cs.simple_mul_simple_cancel_left]
      have h2 : (cs.simple i * p.1 * cs.simple i = cs.simple i) ↔ p.1 = cs.simple i := by
        constructor
        · intro h
          have := congrArg (fun x => cs.simple i * x * cs.simple i) h
          simpa [mul_assoc, cs.simple_mul_simple_cancel_left] using this
        · rintro h; rw [h]; simp [mul_assoc]
      ext
      · exact h1
      · simp only [h2, add_assoc, zmod2_add_self, add_zero]
    right_inv := by
      intro p
      have h1 : cs.simple i * (cs.simple i * p.1 * cs.simple i) * cs.simple i = p.1 := by
        simp [mul_assoc, cs.simple_mul_simple_cancel_left]
      have h2 : (cs.simple i * p.1 * cs.simple i = cs.simple i) ↔ p.1 = cs.simple i := by
        constructor
        · intro h
          have := congrArg (fun x => cs.simple i * x * cs.simple i) h
          simpa [mul_assoc, cs.simple_mul_simple_cancel_left] using this
        · rintro h; rw [h]; simp [mul_assoc]
      ext
      · exact h1
      · simp only [h2, add_assoc, zmod2_add_self, add_zero] }

lemma eta_apply (i : B) (p : W × ZMod 2) [DecidableEq W] :
    eta cs i p = (cs.simple i * p.1 * cs.simple i, p.2 + if p.1 = cs.simple i then 1 else 0) := by
  unfold eta; simp only [Equiv.coe_fn_mk]; congr

/-- The word formula. -/
lemma eta_word [DecidableEq W] (ω : List B) (p : W × ZMod 2) :
    (ω.map (eta cs)).prod p = (cs.wordProd ω * p.1 * (cs.wordProd ω)⁻¹, p.2 + ((cs.rightInvSeq ω).count p.1 : ZMod 2)) := by
  induction ω generalizing p with
  | nil => simp
  | cons i ω ih =>
    rw [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, ih, eta_apply]
    simp only [wordProd_cons, rightInvSeq, List.count_cons, mul_inv_rev, inv_simple]
    have hc : (cs.wordProd ω * p.1 * (cs.wordProd ω)⁻¹ = cs.simple i) ↔ ((cs.wordProd ω)⁻¹ * cs.simple i * cs.wordProd ω = p.1) := by
      constructor
      · intro h; rw [← h]; group
      · intro h; rw [← h]; group
    ext
    · simp [mul_assoc]
    · simp only [hc, beq_iff_eq]
      split_ifs <;> push_cast <;> ring

/-- When a word has product one, its two inversion sequences agree. -/
lemma ris_eq_lis_of_prod_one (ω : List B) (h : cs.wordProd ω = 1) : cs.rightInvSeq ω = cs.leftInvSeq ω := by
  apply List.ext_getElem (by simp)
  intro k h1 h2
  have hk : k < ω.length := by simpa using h1
  rw [getElem_rightInvSeq cs ω k hk, getElem_leftInvSeq cs ω k hk]
  have hsplit : cs.wordProd (ω.take (k+1)) * cs.wordProd (ω.drop (k+1)) = 1 := by
    rw [← wordProd_append, List.take_append_drop, h]
  have hd : cs.wordProd (ω.drop (k+1)) = (cs.wordProd (ω.take (k+1)))⁻¹ := eq_inv_of_mul_eq_one_right hsplit
  have ht : cs.wordProd (ω.take (k+1)) = cs.wordProd (ω.take k) * cs.simple ω[k] := by
    rw [← List.take_concat_get' ω k hk, wordProd_append]
    simp
  simp only [List.getElem?_eq_getElem hk, Option.map_some, Option.getD_some, hd, ht]
  simp [mul_assoc]

lemma alt_two_mul_succ (i j : B) (m : ℕ) :
    alternatingWord i j (2 * (m + 1)) = i :: j :: alternatingWord i j (2 * m) := by
  rw [show 2 * (m + 1) = (2 * m + 1) + 1 by ring, alternatingWord_succ', alternatingWord_succ']
  have h1 : ¬ Even (2 * m + 1) := by simp [parity_simps]
  have h2 : Even (2 * m) := even_two_mul m
  simp [h1, h2]

lemma prod_map_alt {G : Type*} [Monoid G] (f : B → G) (i j : B) (m : ℕ) :
    ((alternatingWord i j (2 * m)).map f).prod = (f i * f j) ^ m := by
  induction m with
  | zero => simp [alternatingWord]
  | succ m ih => rw [alt_two_mul_succ, List.map_cons, List.map_cons, List.prod_cons,
      List.prod_cons, ih, pow_succ', mul_assoc]

lemma wordProd_alt_odd (i j : B) (k : ℕ) :
    cs.wordProd (alternatingWord j i (2 * k + 1)) = cs.simple i * (cs.simple j * cs.simple i) ^ k := by
  rw [prod_alternatingWord_eq_mul_pow]
  have h1 : ¬ Even (2 * k + 1) := by simp [parity_simps]
  have h2 : (2 * k + 1) / 2 = k := by omega
  simp [h1, h2]

lemma count_lis_alt_even [DecidableEq W] (i j : B) (t : W) :
    ((cs.leftInvSeq (alternatingWord i j (2 * M i j))).count t : ZMod 2) = 0 := by
  set m := M i j with hm
  set L := cs.leftInvSeq (alternatingWord i j (2 * m)) with hL
  have hlen : L.length = 2 * m := by simp [hL]
  have hper : L.drop m = L.take m := by
    apply List.ext_getElem (by simp [hlen]; omega)
    intro k h1 h2
    have hk : k < m := by simp [hlen] at h2; omega
    rw [List.getElem_drop, List.getElem_take]
    simp only [hL]
    rw [getElem_leftInvSeq_alternatingWord cs i j m (m + k) (by omega),
      getElem_leftInvSeq_alternatingWord cs i j m k (by omega)]
    rw [show 2 * (m + k) + 1 = 2 * (k + m) + 1 by ring, wordProd_alt_odd, wordProd_alt_odd,
      pow_add]
    have : (cs.simple j * cs.simple i) ^ m = 1 := by
      rw [hm, M.symmetric i j]; exact cs.simple_mul_simple_pow j i
    rw [this, mul_one]
  have : L = L.take m ++ L.take m := by
    conv_lhs => rw [← List.take_append_drop m L]
    rw [hper]
  rw [this, List.count_append]
  push_cast
  exact zmod2_add_self _

/-- Liftability: the braid relations hold for eta. -/
theorem eta_liftable : M.IsLiftable (eta cs) := by
  classical
  intro i j
  ext p
  · rw [← prod_map_alt, eta_word]
    have : cs.wordProd (alternatingWord i j (2 * M i j)) = 1 := by
      rw [prod_alternatingWord_eq_mul_pow]
      simp [cs.simple_mul_simple_pow]
    simp [this]
  · rw [← prod_map_alt, eta_word]
    have : cs.wordProd (alternatingWord i j (2 * M i j)) = 1 := by
      rw [prod_alternatingWord_eq_mul_pow]
      simp [cs.simple_mul_simple_pow]
    rw [ris_eq_lis_of_prod_one cs _ this]
    simp [count_lis_alt_even cs i j]


/-- The reflection representation as a homomorphism. -/
noncomputable def etaHom : W →* Equiv.Perm (W × ZMod 2) := cs.lift ⟨eta cs, eta_liftable cs⟩

lemma etaHom_wordProd (ω : List B) : etaHom cs (cs.wordProd ω) = (ω.map (eta cs)).prod := by
  induction ω with
  | nil => simp
  | cons i ω ih =>
    rw [wordProd_cons, map_mul, ih, List.map_cons, List.prod_cons]
    simp [etaHom, cs.lift_apply_simple]

/-- The inversion indicator N(w,t). -/
noncomputable def N (w t : W) : ZMod 2 := (etaHom cs w (t, 0)).2

lemma etaHom_apply (w : W) (p : W × ZMod 2) :
    etaHom cs w p = (w * p.1 * w⁻¹, p.2 + N cs w p.1) := by
  classical
  obtain ⟨ω, rfl⟩ := cs.wordProd_surjective w
  simp [N, etaHom_wordProd, eta_word]

lemma N_eq_count [DecidableEq W] (ω : List B) (t : W) :
    N cs (cs.wordProd ω) t = ((cs.rightInvSeq ω).count t : ZMod 2) := by
  simp [N, etaHom_wordProd, eta_word]

lemma N_mul (x y t : W) : N cs (x * y) t = N cs y t + N cs x (y * t * y⁻¹) := by
  have h := congrArg Prod.snd (congrArg (fun f => f (t, (0 : ZMod 2))) (map_mul (etaHom cs) x y))
  simp only [Equiv.Perm.mul_apply, etaHom_apply] at h
  simpa [zero_add] using h

lemma N_one (t : W) : N cs 1 t = 0 := by
  have := N_mul cs 1 1 t
  simp at this
  simpa using this

lemma N_simple_self (i : B) : N cs (cs.simple i) (cs.simple i) = 1 := by
  classical
  have := N_eq_count cs [i] (cs.simple i)
  simpa using this

lemma N_refl_self {t : W} (ht : cs.IsReflection t) : N cs t t = 1 := by
  obtain ⟨u, i, rfl⟩ := ht
  set r := u * cs.simple i * u⁻¹ with hr
  have hA : N cs r r = N cs u⁻¹ r + N cs (u * cs.simple i) (u⁻¹ * r * u⁻¹⁻¹) := by
    have := N_mul cs (u * cs.simple i) u⁻¹ r
    rwa [hr, show u * cs.simple i * u⁻¹ = u * cs.simple i * u⁻¹ from rfl] at this ⊢
  have e1 : u⁻¹ * r * u⁻¹⁻¹ = cs.simple i := by rw [hr]; group
  have hB : N cs (u * cs.simple i) (cs.simple i) = N cs (cs.simple i) (cs.simple i) + N cs u (cs.simple i * cs.simple i * (cs.simple i)⁻¹) :=
    N_mul cs u (cs.simple i) (cs.simple i)
  have e2 : cs.simple i * cs.simple i * (cs.simple i)⁻¹ = cs.simple i := by simp
  have hC : N cs (u⁻¹ * u) (cs.simple i) = N cs u (cs.simple i) + N cs u⁻¹ (u * cs.simple i * u⁻¹) :=
    N_mul cs u⁻¹ u (cs.simple i)
  rw [inv_mul_cancel, N_one] at hC
  rw [e1] at hA
  rw [e2, N_simple_self] at hB
  rw [hA, hB]
  have hC' : N cs u⁻¹ r = N cs u (cs.simple i) := by
    have := congrArg (· + N cs u (cs.simple i)) hC
    simp only [zero_add] at this
    rw [this, add_comm, ← add_assoc, zmod2_add_self, zero_add]
  rw [hC']
  rw [add_comm (1 : ZMod 2), ← add_assoc, zmod2_add_self, zero_add]

/-- Strong exchange (right inversions): every right inversion of `cs.wordProd ω`, `ω` reduced,
occurs in the right inversion sequence of `ω`. -/
theorem mem_ris_of_isRightInversion [DecidableEq W] {ω : List B} (hω : cs.IsReduced ω) {t : W}
    (ht : cs.IsRightInversion (cs.wordProd ω) t) : t ∈ cs.rightInvSeq ω := by
  by_contra hnot
  have h0 : N cs (cs.wordProd ω) t = 0 := by
    rw [N_eq_count]; simp [List.count_eq_zero.mpr hnot]
  obtain ⟨ω', hω', he⟩ := cs.exists_isReduced (cs.wordProd ω * t)
  have h1 : N cs (cs.wordProd ω * t) t = 1 := by
    rw [N_mul, N_refl_self cs ht.1]
    have : t * t * t⁻¹ = t := by rw [ht.1.inv, ht.1.mul_self, one_mul]
    rw [this, h0, add_zero]
  rw [he, N_eq_count] at h1
  have hmem : t ∈ cs.rightInvSeq ω' := by
    by_contra hn
    rw [List.count_eq_zero.mpr hn] at h1
    simp at h1
  have hinv := cs.isRightInversion_of_mem_rightInvSeq hω' hmem
  rw [← he] at hinv
  have h2 := hinv.2
  have h3 := ht.2
  rw [mul_assoc, ht.1.mul_self, mul_one] at h2
  omega


/-! ## Shared definitions (fixed interface for all seats) -/

/-- One Bruhat step: `w = u * t`, `t` a reflection, length goes up. -/
def BStep (u w : W) : Prop := ∃ t, cs.IsReflection t ∧ w = u * t ∧ cs.length u < cs.length w

/-- Bruhat order, as the reflexive-transitive closure of `BStep` (Björner–Brenti Def. 2.1.1). -/
def Bruhat (u w : W) : Prop := Relation.ReflTransGen (BStep cs) u w

/-- Right weak order: `w = u v` with lengths adding (same as the contest's `IsPrefix`). -/
def LeR (u w : W) : Prop := cs.length w = cs.length u + cs.length (u⁻¹ * w)

/-- Left weak order: `u` is a suffix of `w`. -/
def LeL (u w : W) : Prop := cs.length w = cs.length (w * u⁻¹) + cs.length u

/-- Downward Demazure operator on the right: min(g, g s). -/
noncomputable def dn (i : B) (g : W) : W := if cs.length (g * cs.simple i) < cs.length g then g * cs.simple i else g

/-- Upward operator on the right: max(g, g s). -/
noncomputable def up (i : B) (g : W) : W := if cs.length (g * cs.simple i) < cs.length g then g else g * cs.simple i

/-! ## O1: Bruhat basics -/
theorem bruhat_refl (u : W) : Bruhat cs u u := Relation.ReflTransGen.refl
theorem bruhat_trans {u v w : W} (h1 : Bruhat cs u v) (h2 : Bruhat cs v w) : Bruhat cs u w :=
  Relation.ReflTransGen.trans h1 h2
theorem bruhat_length_le {u w : W} (h : Bruhat cs u w) : cs.length u ≤ cs.length w := by
  induction h with
  | refl => exact le_rfl
  | tail _ hs ih => obtain ⟨t, _, rfl, hl⟩ := hs; omega
theorem bruhat_antisymm {u w : W} (h : Bruhat cs u w) (h' : cs.length w ≤ cs.length u) : u = w := by
  rcases Relation.ReflTransGen.cases_tail h with h | ⟨c, hc, t, _, rfl, hl⟩
  · exact h.symm
  · have := bruhat_length_le cs hc; omega
theorem bruhat_inv {u w : W} (h : Bruhat cs u w) : Bruhat cs u⁻¹ w⁻¹ := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail v w' _ hs ih =>
    obtain ⟨t, ht, rfl, hl⟩ := hs
    refine Relation.ReflTransGen.tail ih ⟨v * t * v⁻¹, ht.conj v, ?_, ?_⟩
    · rw [mul_inv_rev, ht.inv]; group
    · rw [cs.length_inv, cs.length_inv]; exact hl
theorem leL_iff_leR_inv {u w : W} : LeL cs u w ↔ LeR cs u⁻¹ w⁻¹ := by
  unfold LeL LeR
  have : cs.length (u⁻¹⁻¹ * w⁻¹) = cs.length (w * u⁻¹) := by
    rw [inv_inv, ← cs.length_inv (w * u⁻¹), mul_inv_rev, inv_inv]
  rw [this, cs.length_inv, cs.length_inv]
  constructor <;> intro h <;> omega
theorem bruhat_of_leR {u w : W} (h : LeR cs u w) : Bruhat cs u w := by
  suffices H : ∀ n, ∀ w, cs.length (u⁻¹ * w) = n → LeR cs u w → Bruhat cs u w from H _ w rfl h
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro w hn hw
    by_cases h1 : u⁻¹ * w = 1
    · have : w = u := by
        have := congrArg (u * ·) h1
        simpa using this
      rw [this]; exact Relation.ReflTransGen.refl
    · obtain ⟨i, hi⟩ := cs.exists_rightDescent_of_ne_one h1
      have hi' := (cs.isRightDescent_iff).1 hi
      have hlen1 := cs.length_mul_le u (u⁻¹ * w * cs.simple i)
      have hlen2 := cs.length_le_length_mul_add_right w (cs.simple i)
      rw [cs.length_simple] at hlen2
      have e : u * (u⁻¹ * w * cs.simple i) = w * cs.simple i := by group
      rw [e] at hlen1
      unfold LeR at hw
      have hw' : LeR cs u (w * cs.simple i) := by
        unfold LeR
        have : u⁻¹ * (w * cs.simple i) = u⁻¹ * w * cs.simple i := by group
        rw [this]
        omega
      have step : BStep cs (w * cs.simple i) w :=
        ⟨cs.simple i, cs.isReflection_simple i, by simp [mul_assoc], by omega⟩
      have : u⁻¹ * (w * cs.simple i) = u⁻¹ * w * cs.simple i := by group
      exact Relation.ReflTransGen.tail
        (ih (cs.length (u⁻¹ * w * cs.simple i)) (by omega) (w * cs.simple i) (by rw [this]) hw') step
theorem bruhat_of_leL {u w : W} (h : LeL cs u w) : Bruhat cs u w := by
  have := bruhat_inv cs (bruhat_of_leR cs ((leL_iff_leR_inv cs).1 h))
  simpa using this

/-! ## O2: the Z-property (lifting), via the one-step lemma and strong exchange -/
/-- Deletion from a right inversion: if `t ∈ cs.rightInvSeq ω` then `cs.wordProd ω * t` is the product of `ω` with one
letter erased. -/
lemma exists_erase_of_mem_ris {ω : List B} {t : W} (h : t ∈ cs.rightInvSeq ω) :
    ∃ j < ω.length, cs.wordProd ω * t = cs.wordProd (ω.eraseIdx j) := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp h
  refine ⟨j, by simpa using hj, ?_⟩
  rw [← List.getD_eq_getElem _ 1 hj, wordProd_mul_getD_rightInvSeq]

lemma length_eraseIdx_prod_lt {ω : List B} {j : ℕ} (hj : j < ω.length) :
    cs.length (cs.wordProd (ω.eraseIdx j)) + 1 ≤ ω.length := by
  have := cs.length_wordProd_le (ω.eraseIdx j)
  rw [List.length_eraseIdx_of_lt hj] at this
  omega

/-- The impossible configuration of the one-step Z-lemma. -/
lemma no_bad_step (i : B) {u t : W} (ht : cs.IsReflection t) (hts : t ≠ cs.simple i)
    (hlen : cs.length (u * t) = cs.length u + 1)
    (hu : cs.length u < cs.length (u * cs.simple i)) (hw : cs.length (u * t * cs.simple i) < cs.length (u * t)) :
    False := by
  classical
  obtain ⟨ω₀, hω₀, he⟩ := cs.exists_isReduced (u * t * cs.simple i)
  have hprod : cs.wordProd (ω₀.concat i) = u * t := by
    rw [wordProd_concat, ← he, simple_mul_simple_cancel_right]
  have hinv : cs.IsRightInversion (cs.wordProd (ω₀.concat i)) t := by
    refine ⟨ht, ?_⟩
    rw [hprod, mul_assoc, ht.mul_self, mul_one]; omega
  have h3 := cs.length_mul_simple (u * t) i
  have hred : cs.IsReduced (ω₀.concat i) := by
    unfold CoxeterSystem.IsReduced
    rw [hprod, List.length_concat]
    have := hω₀.eq
    rw [← he] at this
    omega
  have hmem := mem_ris_of_isRightInversion cs hred hinv
  rw [rightInvSeq_concat, List.concat_eq_append, List.mem_append, List.mem_singleton] at hmem
  rcases hmem with hmem | hmem
  · obtain ⟨r, hr, hrt⟩ := List.mem_map.mp hmem
    have hr' : r = cs.simple i * t * cs.simple i := by
      rw [← hrt]; simp [MulAut.conj_apply, mul_assoc]
    obtain ⟨j, hj, hjeq⟩ := exists_erase_of_mem_ris cs hr
    have e : cs.wordProd ω₀ * r = u * cs.simple i := by
      rw [hr', ← he]
      simp only [mul_assoc, simple_mul_simple_cancel_left]
      rw [← mul_assoc t t, ht.mul_self, one_mul]
    rw [e] at hjeq
    have h1 := length_eraseIdx_prod_lt cs hj
    rw [← hjeq] at h1
    have h2 := hω₀.eq
    rw [← he] at h2
    omega
  · exact hts hmem

lemma odd_step {u t : W} (ht : cs.IsReflection t) (hl : cs.length u < cs.length (u * t)) :
    cs.length (u * t) = cs.length u + 1 ∨ cs.length u + 3 ≤ cs.length (u * t) := by
  have h1 := cs.length_mul_mod_two u t
  obtain ⟨k, hk⟩ := ht.odd_length
  omega

lemma bstep_conj_simple (i : B) {u t : W} (ht : cs.IsReflection t)
    (hl : cs.length (u * cs.simple i) < cs.length (u * t * cs.simple i)) :
    BStep cs (u * cs.simple i) (u * t * cs.simple i) :=
  ⟨cs.simple i * t * cs.simple i, by simpa [inv_simple] using ht.conj (cs.simple i), by simp [mul_assoc], hl⟩

lemma bstep_simple_up (i : B) {g : W} (h : cs.length g < cs.length (g * cs.simple i)) :
    Bruhat cs g (g * cs.simple i) :=
  Relation.ReflTransGen.single ⟨cs.simple i, cs.isReflection_simple i, rfl, h⟩

lemma bstep_simple_down (i : B) {g : W} (h : cs.length (g * cs.simple i) < cs.length g) :
    Bruhat cs (g * cs.simple i) g :=
  Relation.ReflTransGen.single ⟨cs.simple i, cs.isReflection_simple i, by simp [mul_assoc], h⟩

/-- The one-step Z-lemma (Deodhar), for both operators. -/
lemma z_step (i : B) {u t : W} (ht : cs.IsReflection t) (hl : cs.length u < cs.length (u * t)) :
    Bruhat cs (dn cs i u) (dn cs i (u * t)) ∧ Bruhat cs (up cs i u) (up cs i (u * t)) := by
  have hstep : Bruhat cs u (u * t) := Relation.ReflTransGen.single ⟨t, ht, rfl, hl⟩
  have hu := cs.length_mul_simple u i
  have hw := cs.length_mul_simple (u * t) i
  have hodd := odd_step cs ht hl
  by_cases hts : t = cs.simple i
  · subst hts
    have hus : u * cs.simple i * cs.simple i = u := simple_mul_simple_cancel_right cs i
    unfold dn up
    rw [hus]
    have : ¬ cs.length (u * cs.simple i) < cs.length u := by omega
    simp only [this, if_false]
    split_ifs with h1 <;> first | omega | exact ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
  · unfold dn up
    by_cases du : cs.length (u * cs.simple i) < cs.length u <;>
      by_cases dw : cs.length (u * t * cs.simple i) < cs.length (u * t) <;>
      simp only [du, dw, if_true, if_false]
    · -- both descents
      exact ⟨Relation.ReflTransGen.single (bstep_conj_simple cs i (u := u) ht (by omega)), hstep⟩
    · exact ⟨bruhat_trans cs (bstep_simple_down cs i du) hstep,
        bruhat_trans cs hstep (bstep_simple_up cs i (by omega))⟩
    · rcases hodd with h | h
      · exact (no_bad_step cs i ht hts h (by omega) dw).elim
      · have hb := Relation.ReflTransGen.single (bstep_conj_simple cs i (u := u) ht (by omega))
        exact ⟨bruhat_trans cs (bstep_simple_up cs i (by omega)) hb,
          bruhat_trans cs hb (bstep_simple_down cs i dw)⟩
    · exact ⟨hstep, Relation.ReflTransGen.single (bstep_conj_simple cs i (u := u) ht (by omega))⟩

theorem dn_mono (i : B) {u w : W} (h : Bruhat cs u w) : Bruhat cs (dn cs i u) (dn cs i w) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih =>
    obtain ⟨t, ht, rfl, hl⟩ := hs
    exact bruhat_trans cs ih (z_step cs i ht hl).1
theorem up_mono (i : B) {u w : W} (h : Bruhat cs u w) : Bruhat cs (up cs i u) (up cs i w) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih =>
    obtain ⟨t, ht, rfl, hl⟩ := hs
    exact bruhat_trans cs ih (z_step cs i ht hl).2

/-! ## O3: the subword property -/
theorem exists_reduced_sublist (ω : List B) :
    ∃ σ, σ.Sublist ω ∧ cs.IsReduced σ ∧ cs.wordProd σ = cs.wordProd ω := by
  classical
  induction ω using List.reverseRecOn with
  | nil => exact ⟨[], List.Sublist.slnil, by simp [CoxeterSystem.IsReduced], rfl⟩
  | append_singleton ω₀ i ih =>
    obtain ⟨σ₀, hs, hr, hp⟩ := ih
    have hl := cs.length_mul_simple (cs.wordProd σ₀) i
    by_cases hd : cs.length (cs.wordProd σ₀ * cs.simple i) < cs.length (cs.wordProd σ₀)
    · have hinv : cs.IsRightInversion (cs.wordProd σ₀) (cs.simple i) := ⟨cs.isReflection_simple i, hd⟩
      have hmem := mem_ris_of_isRightInversion cs hr hinv
      obtain ⟨j, hj, hje⟩ := exists_erase_of_mem_ris cs hmem
      refine ⟨σ₀.eraseIdx j, (List.eraseIdx_sublist σ₀ j).trans
        (hs.trans (List.sublist_append_left ω₀ [i])), ?_, ?_⟩
      · unfold CoxeterSystem.IsReduced
        rw [← hje, List.length_eraseIdx_of_lt hj, ← hr.eq]
        omega
      · rw [← hje, hp, wordProd_append, wordProd_singleton]
    · refine ⟨σ₀ ++ [i], hs.append (List.Sublist.refl [i]), ?_, ?_⟩
      · unfold CoxeterSystem.IsReduced
        rw [wordProd_append, wordProd_singleton, List.length_append, ← hr.eq]
        simp only [List.length_singleton]
        omega
      · rw [wordProd_append, wordProd_append, hp]

lemma le_up_self (i : B) (g : W) : Bruhat cs (g * cs.simple i) (up cs i g) := by
  unfold up
  split_ifs with h
  · exact bstep_simple_down cs i h
  · exact Relation.ReflTransGen.refl

theorem bruhat_of_sublist {ω σ : List B} (hω : cs.IsReduced ω) (h : σ.Sublist ω) :
    Bruhat cs (cs.wordProd σ) (cs.wordProd ω) := by
  induction ω using List.reverseRecOn generalizing σ with
  | nil =>
    rw [List.sublist_nil.mp h]; exact Relation.ReflTransGen.refl
  | append_singleton ω₀ i ih =>
    have hω₀ : cs.IsReduced ω₀ := by simpa using hω.take ω₀.length
    have hlen : cs.length (cs.wordProd ω₀) < cs.length (cs.wordProd ω₀ * cs.simple i) := by
      have h1 := hω.eq
      have h2 := hω₀.eq
      rw [wordProd_append, wordProd_singleton, List.length_append] at h1
      simp only [List.length_singleton] at h1
      omega
    have hup : up cs i (cs.wordProd ω₀) = cs.wordProd ω₀ * cs.simple i := by
      unfold up; rw [if_neg (by omega)]
    rw [wordProd_append, wordProd_singleton]
    obtain ⟨l₁, l₂, rfl, h1, h2⟩ := List.sublist_append_iff.mp h
    rcases List.sublist_singleton.mp h2 with rfl | rfl
    · rw [List.append_nil]
      exact bruhat_trans cs (ih hω₀ h1) (bstep_simple_up cs i hlen)
    · rw [wordProd_append, wordProd_singleton]
      have := up_mono cs i (ih hω₀ h1)
      rw [hup] at this
      exact bruhat_trans cs (le_up_self cs i _) this

theorem sublist_of_bruhat {ω : List B} (hω : cs.IsReduced ω) {u : W} (h : Bruhat cs u (cs.wordProd ω)) :
    ∃ σ, σ.Sublist ω ∧ cs.IsReduced σ ∧ cs.wordProd σ = u := by
  classical
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨ω, List.Sublist.refl ω, hω, rfl⟩
  | @head a c hs _ ih =>
    obtain ⟨σ', hs', hr', hp'⟩ := ih
    obtain ⟨t, ht, he, hl⟩ := hs
    have ha : a = c * t := by rw [he, mul_assoc, ht.mul_self, mul_one]
    have hinv : cs.IsRightInversion (cs.wordProd σ') t := by
      refine ⟨ht, ?_⟩
      rw [hp', ← ha]; exact hl
    obtain ⟨j, hj, hje⟩ := exists_erase_of_mem_ris cs (mem_ris_of_isRightInversion cs hr' hinv)
    obtain ⟨σ, hs1, hr1, hp1⟩ := exists_reduced_sublist cs (σ'.eraseIdx j)
    refine ⟨σ, hs1.trans ((List.eraseIdx_sublist σ' j).trans hs'), hr1, ?_⟩
    rw [hp1, ← hje, hp', ← ha]

/-! ## O4: Gaetz–Gao Lemma 3.1 (left-weak ∩ Bruhat ideal has a unique Bruhat max) -/
lemma bruhat_one {u : W} (h : Bruhat cs u 1) : u = 1 :=
  bruhat_antisymm cs h (by simp)

lemma dn_eq_of_desc (i : B) {g : W} (h : cs.length (g * cs.simple i) < cs.length g) :
    dn cs i g = g * cs.simple i := by
  unfold dn; rw [if_pos h]

lemma dn_eq_of_asc (i : B) {g : W} (h : ¬ cs.length (g * cs.simple i) < cs.length g) : dn cs i g = g := by
  unfold dn; rw [if_neg h]

lemma dn_le_self (i : B) (g : W) : Bruhat cs (dn cs i g) g := by
  unfold dn; split_ifs with h
  · exact bstep_simple_down cs i h
  · exact Relation.ReflTransGen.refl

/-- Left lifting in the form used by the complementation claim. -/
lemma left_cancel_bruhat (i : B) {a b : W} (h : Bruhat cs (cs.simple i * a) (cs.simple i * b))
    (ha : cs.length a < cs.length (cs.simple i * a)) (hb : cs.length b < cs.length (cs.simple i * b)) :
    Bruhat cs a b := by
  have h1 := dn_mono cs i (bruhat_inv cs h)
  have ea : (cs.simple i * a)⁻¹ = a⁻¹ * cs.simple i := by rw [mul_inv_rev, inv_simple]
  have eb : (cs.simple i * b)⁻¹ = b⁻¹ * cs.simple i := by rw [mul_inv_rev, inv_simple]
  rw [ea, eb] at h1
  have la : cs.length (a⁻¹ * cs.simple i * cs.simple i) < cs.length (a⁻¹ * cs.simple i) := by
    rw [simple_mul_simple_cancel_right, cs.length_inv, ← ea, cs.length_inv]; exact ha
  have lb : cs.length (b⁻¹ * cs.simple i * cs.simple i) < cs.length (b⁻¹ * cs.simple i) := by
    rw [simple_mul_simple_cancel_right, cs.length_inv, ← eb, cs.length_inv]; exact hb
  rw [dn_eq_of_desc cs i la, dn_eq_of_desc cs i lb, simple_mul_simple_cancel_right,
    simple_mul_simple_cancel_right] at h1
  simpa using bruhat_inv cs h1

/-- Initial segment of an initial segment. -/
lemma leR_of_desc {v w : W} (i : B) (hv : LeR cs v w) (hd : cs.length (v * cs.simple i) < cs.length v) :
    LeR cs (v * cs.simple i) w ∧ cs.length (v⁻¹ * w) + 1 = cs.length (cs.simple i * (v⁻¹ * w)) := by
  unfold LeR at *
  have h1 := cs.length_mul_simple v i
  have h2 := cs.length_simple_mul (v⁻¹ * w) i
  have e : (v * cs.simple i)⁻¹ * w = cs.simple i * (v⁻¹ * w) := by rw [mul_inv_rev, inv_simple, mul_assoc]
  have e2 : (v * cs.simple i) * ((v * cs.simple i)⁻¹ * w) = w := by group
  have h4 := cs.length_mul_le (v * cs.simple i) ((v * cs.simple i)⁻¹ * w)
  rw [e2] at h4
  rw [e] at h4 ⊢
  constructor <;> omega

/-- Gaetz–Gao, proof of Lemma 3.1, the complementation claim. -/
lemma complement {w : W} : ∀ n, ∀ u v : W, cs.length v = n → LeR cs u w → LeR cs v w →
    Bruhat cs u v → Bruhat cs (v⁻¹ * w) (u⁻¹ * w) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro u v hn hu hv huv
    by_cases hv1 : v = 1
    · subst hv1
      rw [bruhat_one cs huv]; exact Relation.ReflTransGen.refl
    obtain ⟨i, hi⟩ := cs.exists_rightDescent_of_ne_one hv1
    have hvd : cs.length (v * cs.simple i) < cs.length v := by
      have := (cs.isRightDescent_iff).1 hi; omega
    obtain ⟨hvs, ha⟩ := leR_of_desc cs i hv hvd
    have ev : (v * cs.simple i)⁻¹ * w = cs.simple i * (v⁻¹ * w) := by rw [mul_inv_rev, inv_simple, mul_assoc]
    by_cases hud : cs.length (u * cs.simple i) < cs.length u
    · obtain ⟨hus, hb⟩ := leR_of_desc cs i hu hud
      have eu : (u * cs.simple i)⁻¹ * w = cs.simple i * (u⁻¹ * w) := by rw [mul_inv_rev, inv_simple, mul_assoc]
      have h1 := dn_mono cs i huv
      rw [dn_eq_of_desc cs i hud, dn_eq_of_desc cs i hvd] at h1
      have h2 := ih _ (by omega) (u * cs.simple i) (v * cs.simple i) rfl hus hvs h1
      rw [ev, eu] at h2
      exact left_cancel_bruhat cs i h2 (by omega) (by omega)
    · have h1 := dn_mono cs i huv
      rw [dn_eq_of_asc cs i hud, dn_eq_of_desc cs i hvd] at h1
      have h2 := ih _ (by omega) u (v * cs.simple i) rfl hu hvs h1
      rw [ev] at h2
      have h3 : Bruhat cs (v⁻¹ * w) (cs.simple i * (v⁻¹ * w)) :=
        Relation.ReflTransGen.single ⟨(v⁻¹ * w)⁻¹ * cs.simple i * (v⁻¹ * w),
          by simpa using (cs.isReflection_simple i).conj (v⁻¹ * w)⁻¹, by group, by omega⟩
      exact bruhat_trans cs h3 h2

/-- The downward Demazure word action: `Dw [i₁,…,iₘ] g = δ_{i₁}(⋯ δ_{iₘ}(g))`. -/
noncomputable def Dw : List B → W → W
  | [], g => g
  | i :: ω, g => dn cs i (Dw ω g)

lemma Dw_track (ω : List B) (x : W) : ∃ σ, σ.Sublist ω ∧ cs.wordProd σ = (Dw cs ω x)⁻¹ * x ∧
    cs.length x = cs.length (Dw cs ω x) + σ.length := by
  induction ω with
  | nil => exact ⟨[], List.Sublist.slnil, by simp [Dw], by simp [Dw]⟩
  | cons i ω ih =>
    obtain ⟨σ, hs, hp, hl⟩ := ih
    by_cases hd : cs.length (Dw cs ω x * cs.simple i) < cs.length (Dw cs ω x)
    · refine ⟨i :: σ, hs.cons₂ i, ?_, ?_⟩
      · simp only [Dw, dn_eq_of_desc cs i hd, wordProd_cons, hp, mul_inv_rev, inv_simple,
          mul_assoc]
      · simp only [Dw, dn_eq_of_desc cs i hd, List.length_cons]
        have := cs.length_mul_simple (Dw cs ω x) i
        omega
    · refine ⟨σ, hs.cons i, ?_, ?_⟩
      · simp only [Dw, dn_eq_of_asc cs i hd, hp]
      · simp only [Dw, dn_eq_of_asc cs i hd, hl]

lemma Dw_sublist {τ ω : List B} (h : τ.Sublist ω) (g : W) :
    Bruhat cs (Dw cs ω g) (Dw cs τ g) := by
  induction h generalizing g with
  | slnil => exact Relation.ReflTransGen.refl
  | cons i _ ih => exact bruhat_trans cs (dn_le_self cs i _) (ih g)
  | cons_cons i _ ih => exact dn_mono cs i (ih g)

lemma Dw_reduced (x : W) : ∀ τ : List B, cs.IsReduced τ → LeL cs (cs.wordProd τ) x →
    Dw cs τ x = x * (cs.wordProd τ)⁻¹ := by
  intro τ
  induction τ with
  | nil => intro _ _; simp [Dw]
  | cons i τ ih =>
    intro hr hL
    have hr' : cs.IsReduced τ := by simpa using hr.drop 1
    have hlen : cs.length (cs.wordProd (i :: τ)) = cs.length (cs.wordProd τ) + 1 := by
      rw [hr.eq, hr'.eq]; simp
    have eg : x * (cs.wordProd τ)⁻¹ = x * (cs.wordProd (i :: τ))⁻¹ * cs.simple i := by
      rw [wordProd_cons, mul_inv_rev, inv_simple, mul_assoc, mul_assoc, simple_mul_simple_self,
        mul_one]
    have hL' : LeL cs (cs.wordProd τ) x := by
      unfold LeL at *
      have h1 := cs.length_mul_le (x * (cs.wordProd (i :: τ))⁻¹) (cs.simple i)
      rw [← eg, cs.length_simple] at h1
      have h2 := cs.length_le_length_mul_add_right x (cs.wordProd τ)⁻¹
      rw [cs.length_inv] at h2
      omega
    simp only [Dw]
    rw [ih hr' hL', eg]
    have hlt : cs.length (x * (cs.wordProd (i :: τ))⁻¹ * cs.simple i * cs.simple i) <
        cs.length (x * (cs.wordProd (i :: τ))⁻¹ * cs.simple i) := by
      rw [simple_mul_simple_cancel_right, ← eg]
      unfold LeL at hL hL'
      omega
    rw [dn_eq_of_desc cs i hlt, simple_mul_simple_cancel_right]

theorem lb_exists (x y : W) : ∃ z, LeL cs z x ∧ Bruhat cs z y ∧
    ∀ w, LeL cs w x → Bruhat cs w y → Bruhat cs w z := by
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced y
  obtain ⟨σ, hs, hp, hl⟩ := Dw_track cs ω x
  set u := Dw cs ω x with hu
  have hσle := cs.length_wordProd_le σ
  have htri := cs.length_mul_le u (u⁻¹ * x)
  rw [mul_inv_cancel_left] at htri
  have hz : cs.length (u⁻¹ * x) = σ.length := by
    have h0 := hσle
    rw [hp] at h0
    omega
  have huR : LeR cs u x := by unfold LeR; omega
  refine ⟨u⁻¹ * x, ?_, ?_, ?_⟩
  · unfold LeL
    rw [mul_inv_rev, inv_inv, mul_inv_cancel_left]
    omega
  · rw [← hp]; exact bruhat_of_sublist cs hω hs
  · intro w hwL hwy
    obtain ⟨τ, hτ, hτr, hτp⟩ := sublist_of_bruhat cs hω hwy
    have h1 := Dw_sublist cs hτ x
    rw [Dw_reduced cs x τ hτr (by rw [hτp]; exact hwL), hτp, ← hu] at h1
    have hxw : LeR cs (x * w⁻¹) x := by
      unfold LeR LeL at *
      rw [mul_inv_rev, inv_inv, inv_mul_cancel_right]
      omega
    have := complement cs _ u (x * w⁻¹) rfl huR hxw h1
    simpa [mul_inv_rev, mul_assoc] using this

/-! ## O5: dual, Theorem 1.1, corollary, assembly -/
theorem br_exists (x y : W) : ∃ z, Bruhat cs z x ∧ LeR cs z y ∧
    ∀ w, Bruhat cs w x → LeR cs w y → Bruhat cs w z := by
  obtain ⟨z, h1, h2, h3⟩ := lb_exists cs y⁻¹ x⁻¹
  refine ⟨z⁻¹, by simpa using bruhat_inv cs h2, ?_, ?_⟩
  · have := (leL_iff_leR_inv cs).1 h1; simpa using this
  · intro w hw1 hw2
    have a1 : LeL cs w⁻¹ y⁻¹ := by rw [leL_iff_leR_inv]; simpa using hw2
    have := bruhat_inv cs (h3 w⁻¹ a1 (bruhat_inv cs hw1))
    simpa using this

theorem lr_exists [Finite W] (x y : W) : ∃ z, LeL cs z x ∧ LeR cs z y ∧
    ∀ w, LeL cs w x → LeR cs w y → Bruhat cs w z := by
  classical
  let S : Set W := {z | Bruhat cs z x ∧ ∀ w, LeL cs w x → LeR cs w y → Bruhat cs w z}
  have hne : S.Nonempty := ⟨x, bruhat_refl cs x, fun w hw _ => bruhat_of_leL cs hw⟩
  obtain ⟨z, hz, hmin⟩ := Set.Finite.exists_minimalFor cs.length S (Set.toFinite _) hne
  have hmin' : ∀ z', z' ∈ S → cs.length z ≤ cs.length z' := by
    intro z' hz'
    by_contra h
    push Not at h
    have := hmin hz' h.le
    omega
  obtain ⟨z1, hz1x, hz1R, hz1max⟩ := br_exists cs z y
  have hz1S : z1 ∈ S := ⟨bruhat_trans cs hz1x hz.1, fun w h1 h2 => hz1max w (hz.2 w h1 h2) h2⟩
  have e1 : z1 = z := bruhat_antisymm cs hz1x (hmin' z1 hz1S)
  obtain ⟨z2, hz2L, hz2z, hz2max⟩ := lb_exists cs x z
  have hz2S : z2 ∈ S := ⟨bruhat_of_leL cs hz2L, fun w h1 h2 => hz2max w h1 (hz.2 w h1 h2)⟩
  have e2 : z2 = z := bruhat_antisymm cs hz2z (hmin' z2 hz2S)
  exact ⟨z, e2 ▸ hz2L, e1 ▸ hz1R, hz.2⟩

end VorE

namespace VorEFinal

def InI {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (u w : W) : Prop :=
  OMA.S_arxiv_2502_00777.IsPrefix cs u w ∧ OMA.S_arxiv_2502_00777.IsPrefix cs u⁻¹ w

theorem reduction {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    [Finite W] (w : W)
    (huniq : ∀ a b, InI cs a w → InI cs b w → (∀ c, InI cs c w → cs.length c ≤ cs.length a) →
      (∀ c, InI cs c w → cs.length c ≤ cs.length b) → a = b) :
    ∃! u : W, OMA.S_arxiv_2502_00777.IsMaxInvPrefix cs u w := by
  classical
  have hne : {u : W | InI cs u w}.Nonempty := ⟨1, by simp [InI, OMA.S_arxiv_2502_00777.IsPrefix]⟩
  obtain ⟨m, hm, hmax⟩ := Set.Finite.exists_maximalFor cs.length _ (Set.toFinite _) hne
  have hmax' : ∀ c, InI cs c w → cs.length c ≤ cs.length m := by
    intro c hc
    by_contra h
    push Not at h
    have := hmax hc h.le
    omega
  have hminv : InI cs m⁻¹ w := ⟨hm.2, by simpa using hm.1⟩
  have hinvmax : ∀ c, InI cs c w → cs.length c ≤ cs.length m⁻¹ := by
    simpa [cs.length_inv] using hmax'
  have hmm : m⁻¹ = m := huniq _ _ hminv hm hinvmax hmax'
  have hinvol : m * m = 1 := by
    calc m * m = m⁻¹ * m := by rw [hmm]
      _ = 1 := inv_mul_cancel m
  have invI : ∀ u', u' * u' = 1 → OMA.S_arxiv_2502_00777.IsPrefix cs u' w → InI cs u' w := by
    intro u' h1 h2
    have : u'⁻¹ = u' := inv_eq_of_mul_eq_one_right h1
    exact ⟨h2, by rw [this]; exact h2⟩
  refine ⟨m, ⟨hm.1, hinvol, fun u' h1 h2 => hmax' u' (invI u' h2 h1)⟩, ?_⟩
  rintro u ⟨hu1, hu2, hu3⟩
  have huI := invI u hu2 hu1
  have hle : cs.length m ≤ cs.length u := hu3 m hm.1 hinvol
  exact huniq _ _ huI hm (fun c hc => (hmax' c hc).trans hle) hmax'

end VorEFinal

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_00777.main := by
  intro B W _ M cs hfin w _
  have := hfin
  apply VorEFinal.reduction cs w
  -- I(w) = LR(w⁻¹, w): u ≤_R w and u⁻¹ ≤_R w, i.e. u ≤_L w⁻¹.
  obtain ⟨z, hzL, hzR, hzmax⟩ := VorE.lr_exists cs w⁻¹ w
  have toLR : ∀ c, VorEFinal.InI cs c w → VorE.LeL cs c w⁻¹ ∧ VorE.LeR cs c w := by
    intro c ⟨h1, h2⟩
    refine ⟨?_, h1⟩
    rw [VorE.leL_iff_leR_inv, inv_inv]
    exact h2
  have key : ∀ a, VorEFinal.InI cs a w → (∀ c, VorEFinal.InI cs c w → cs.length c ≤ cs.length a) → a = z := by
    intro a ha hmax
    have hzI : VorEFinal.InI cs z w := by
      refine ⟨hzR, ?_⟩
      have := (VorE.leL_iff_leR_inv cs).1 hzL
      rw [inv_inv] at this
      exact this
    have haz := hzmax a (toLR a ha).1 (toLR a ha).2
    exact VorE.bruhat_antisymm cs haz (hmax z hzI)
  intro a b ha hb hamax hbmax
  rw [key a ha hamax, key b hb hbmax]
