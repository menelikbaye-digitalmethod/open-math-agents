import OMAStatements.S_oeis_a341941

/-! Relabeling identities from Sarvesh Kapre's draft in pull request #46384. -/

namespace A341941Proof
open OMA.S_oeis_a341941

open scoped Classical Sym2

variable {E : Type*} [Fintype E]

theorem graph_dot_comm (h x : GraphVector E) : dot h x = dot x h := by
  simp only [dot, mul_comm]

variable {α : Type*}

@[simp] theorem graph_edgePerm_one (e : Edge α) : edgePerm (1 : Equiv.Perm α) e = e := by
  apply Subtype.ext
  change Sym2.map id e.1 = e.1
  simp

theorem graph_edgePerm_mul (p q : Equiv.Perm α) (e : Edge α) :
    edgePerm (p * q) e = edgePerm p (edgePerm q e) := by
  apply Subtype.ext
  change Sym2.map (p ∘ q) e.1 = Sym2.map p (Sym2.map q e.1)
  rw [Sym2.map_map]

@[simp] theorem graph_relabel_one (x : GraphVector (Edge α)) :
    relabel (1 : Equiv.Perm α) x = x := by
  funext e
  change x (edgePerm 1 e) = x e
  rw [graph_edgePerm_one]

theorem graph_relabel_mul (p q : Equiv.Perm α) (x : GraphVector (Edge α)) :
    relabel (p * q) x = relabel p (relabel q x) := by
  funext e
  change x (edgePerm (q.symm * p.symm) e) = x (edgePerm q.symm (edgePerm p.symm e))
  rw [graph_edgePerm_mul]

theorem graph_relabel_cut (p : Equiv.Perm α) (t : Labels α) :
    relabel p (cut t) = cut ((relabelVertices p (Multiplicative.ofAdd t)).toAdd) := by
  funext e
  obtain ⟨e, he⟩ := e
  induction e using Sym2.inductionOn with
  | _ a b => rfl

variable [Fintype α] [DecidableEq α]

theorem graph_dot_relabel (p : Equiv.Perm α) (h x : Graph α) :
    dot h (relabel p x) = dot (relabel p.symm h) x := by
  unfold dot
  apply Fintype.sum_equiv (edgePerm p.symm)
  intro e
  change h e * x (edgePerm p.symm e) =
    h (edgePerm p (edgePerm p.symm e)) * x (edgePerm p.symm e)
  rw [← graph_edgePerm_mul]
  rw [show p * p.symm = 1 from mul_inv_cancel p, graph_edgePerm_one]

end A341941Proof

namespace A341941Proof

open OMA.S_oeis_a341941

def phase (z : ZMod 2) : ℚ := if z = 0 then 1 else -1

theorem phase_zero : phase 0 = 1 := by simp [phase]

theorem phase_one : phase 1 = -1 := by simp [phase]

theorem phase_add (a b : ZMod 2) : phase (a + b) = phase a * phase b := by
  have hab : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases hab a with rfl | rfl <;> rcases hab b with rfl | rfl <;>
    simp [phase, CharTwo.add_self_eq_zero]

variable {E : Type*}

theorem binary_add_cancel (x c : GraphVector E) : x + c + c = x := by
  funext e
  exact CharTwo.add_cancel_right (x e) (c e)

variable [Fintype E]

theorem character_add_right (w x c : GraphVector E) :
    phase (dot w (x + c)) = phase (dot w x) * phase (dot w c) := by
  simp [dot, mul_add, Finset.sum_add_distrib, phase_add]

theorem character_add_left (v w x : GraphVector E) :
    phase (dot (v + w) x) = phase (dot v x) * phase (dot w x) := by
  rw [graph_dot_comm, character_add_right, graph_dot_comm x v, graph_dot_comm x w]

variable [DecidableEq E]

theorem character_orthogonal (w : GraphVector E) :
    ∑ x : GraphVector E, phase (dot w x) =
      if w = 0 then (Fintype.card (GraphVector E) : ℚ) else 0 := by
  classical
  by_cases h : w = 0
  · simp [h, dot, phase]
  rw [if_neg h]
  have he : ∃ e, w e ≠ 0 := by
    by_contra! hn
    exact h (funext hn)
  obtain ⟨e, he⟩ := he
  let c : GraphVector E := Pi.single e 1
  have hc : dot w c = w e := dotProduct_single_one w e
  have hs : phase (dot w c) = -1 := by simp [hc, phase, he]
  have hr := Equiv.sum_comp (Equiv.addRight c) (fun x => phase (dot w x))
  change (∑ x, phase (dot w (x + c))) = ∑ x, phase (dot w x) at hr
  simp_rw [character_add_right, hs, mul_neg, mul_one, Finset.sum_neg_distrib] at hr
  linarith

theorem character_pair (v w : GraphVector E) :
    ∑ x : GraphVector E, phase (dot v x) * phase (dot w x) =
      if v = w then (Fintype.card (GraphVector E) : ℚ) else 0 := by
  simp_rw [← character_add_left, character_orthogonal]
  have he : v + w = 0 ↔ v = w := by
    constructor
    · intro h
      funext e
      exact CharTwo.add_eq_zero.mp (congrFun h e)
    · rintro rfl
      funext e
      exact CharTwo.add_self_eq_zero _
  simp [he]

def walsh (f : GraphVector E → ℚ) (w : GraphVector E) : ℚ :=
  ∑ x, phase (dot w x) * f x

def walshLinear : (GraphVector E → ℚ) →ₗ[ℚ] (GraphVector E → ℚ) where
  toFun := walsh
  map_add' f g := by
    ext w
    simp [walsh, mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    ext w
    simp only [walsh, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    ring

theorem walshLinear_apply (f : GraphVector E → ℚ) : walshLinear f = walsh f := rfl

theorem walsh_twice (f : GraphVector E → ℚ) (w : GraphVector E) :
    walsh (walsh f) w = (Fintype.card (GraphVector E) : ℚ) * f w := by
  classical
  unfold walsh
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul]
  have h (x : GraphVector E) :
      ∑ y : GraphVector E, phase (dot w y) * phase (dot y x) =
        if w = x then (Fintype.card (GraphVector E) : ℚ) else 0 := by
    conv_lhs => arg 2; intro y; rw [graph_dot_comm y x]
    exact character_pair _ _
  simp_rw [h, ite_mul, zero_mul]
  simp

theorem walsh_translate (f : GraphVector E → ℚ) (w c : GraphVector E) :
    walsh (fun x => f (x + c)) w = phase (dot w c) * walsh f w := by
  classical
  unfold walsh
  rw [← Equiv.sum_comp (Equiv.addRight c) (fun x => phase (dot w x) * f (x + c))]
  change (∑ x, phase (dot w (x + c)) * f (x + c + c)) = _
  simp_rw [binary_add_cancel, character_add_right]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  ring

theorem walsh_shift_support (f : GraphVector E → ℚ) (w c : GraphVector E)
    (h : ∀ x, f x ≠ 0 → dot x c = 0) :
    walsh f (w + c) = walsh f w := by
  unfold walsh
  apply Finset.sum_congr rfl
  intro x hx
  by_cases hz : f x = 0
  · simp [hz]
  · rw [character_add_left, graph_dot_comm c x, h x hz, phase_zero, mul_one]

theorem walsh_relabel {α : Type*} [Fintype α] [DecidableEq α]
    (f : Graph α → ℚ) (p : Equiv.Perm α) (w : Graph α) :
    walsh (fun x => f (relabel p x)) w = walsh f (relabel p w) := by
  classical
  unfold walsh
  rw [← Equiv.sum_comp (relabel p).toEquiv (fun x => phase (dot (relabel p w) x) * f x)]
  apply Finset.sum_congr rfl
  intro x hx
  change _ = phase (dot (relabel p w) (relabel p x)) * f (relabel p x)
  rw [graph_dot_relabel, ← graph_relabel_mul, show p.symm * p = 1 from inv_mul_cancel p, graph_relabel_one]

end A341941Proof

namespace A341941Proof
open OMA.S_oeis_a341941
open scoped Classical

lemma orbit_out_value {G X R : Type*} [Group G] [MulAction G X] (f : X → R)
    (h : ∀ (g : G) (x : X), f (g • x) = f x) (x : X) : f (orbitClass (G := G) x).out = f x := by
  have he : orbitClass (G := G) (orbitClass (G := G) x).out = orbitClass (G := G) x :=
    Quotient.out_eq _
  obtain ⟨g, hg⟩ := Quotient.exact he
  rw [← hg, h]

variable {α : Type*} [Fintype α] [DecidableEq α]

def pullQ (f : SwitchingClasses α → ℚ) (x : Graph α) : ℚ :=
  f (orbitClass (G := SwitchGroup α) x)

lemma pullQ_smul (f : SwitchingClasses α → ℚ) (g : SwitchGroup α) (x : Graph α) :
    pullQ f (g • x) = pullQ f x :=
  congrArg f (Quotient.sound ⟨g,rfl⟩)

lemma pullQ_relabel (f : SwitchingClasses α → ℚ) (p : Equiv.Perm α) (x : Graph α) :
    pullQ f (relabel p x) = pullQ f x := by
  have h := pullQ_smul f (⟨1,p⟩ : SwitchGroup α) x
  change pullQ f (relabel p x + cut 0) = _ at h
  simpa only [map_zero, add_zero] using h

lemma pullQ_cut (f : SwitchingClasses α → ℚ) (t : Labels α) (x : Graph α) :
    pullQ f (x + cut t) = pullQ f x := by
  have h := pullQ_smul f (⟨Multiplicative.ofAdd t,1⟩ : SwitchGroup α) x
  change pullQ f (relabel 1 x + cut t) = _ at h
  simpa only [graph_relabel_one] using h

noncomputable def extendP (f : EvenClasses α → ℚ) (x : Graph α) : ℚ :=
  if h : ∀ t, dot x (cut t) = 0 then f (orbitClass (G := Equiv.Perm α) (⟨x,h⟩ : EvenGraph α)) else 0

lemma extendP_even (f : EvenClasses α → ℚ) (x : Graph α) (h : ∀ t, dot x (cut t) = 0) :
    extendP f x = f (orbitClass (G := Equiv.Perm α) (⟨x,h⟩ : EvenGraph α)) := by simp [extendP,h]

lemma extendP_odd (f : EvenClasses α → ℚ) (x : Graph α) (h : ¬∀ t, dot x (cut t) = 0) :
    extendP f x = 0 := by simp [extendP,h]

lemma extendP_relabel (f : EvenClasses α → ℚ) (p : Equiv.Perm α) (x : Graph α) :
    extendP f (relabel p x) = extendP f x := by
  by_cases h : ∀ t, dot x (cut t) = 0
  · let y : EvenGraph α := ⟨x,h⟩
    have hp : ∀ t, dot (relabel p x) (cut t) = 0 := (p • y).property
    rw [extendP_even _ _ hp, extendP_even _ _ h]
    exact congrArg f (Quotient.sound ⟨p, rfl⟩)
  · apply (extendP_odd _ _ ?_).trans (extendP_odd _ _ h).symm
    intro hp
    let z : EvenGraph α := ⟨relabel p x, hp⟩
    apply h
    have hh := (p.symm • z).property
    change ∀ t, dot (relabel p.symm (relabel p x)) (cut t) = 0 at hh
    rwa [← graph_relabel_mul, show p.symm * p = 1 from inv_mul_cancel p, graph_relabel_one] at hh

end A341941Proof

namespace A341941Proof

open OMA.S_oeis_a341941
open scoped Classical

variable {α : Type*}

lemma complement_smul (g : SwitchGroup α) (x : Graph α) :
    complement (g • x) = g • complement x := by
  change (relabel g.right x + cut g.left.toAdd) + allEdges =
    relabel g.right (x + allEdges) + cut g.left.toAdd
  rw [map_add]
  have hr : relabel g.right (allEdges : Graph α) = allEdges := rfl
  rw [hr]
  abel

lemma complement_involution (x : Graph α) : complement (complement x) = x := by
  funext e
  change (x e + 1) + 1 = x e
  rw [add_assoc, show (1 : ZMod 2) + 1 = 0 by decide, add_zero]

variable [Fintype α] [DecidableEq α]

def switchComplementMap : SwitchingClasses α → SwitchingClasses α :=
  Quotient.map complement (by
    intro x y h
    obtain ⟨g, rfl⟩ := h
    exact ⟨g, (complement_smul g y).symm⟩)

def switchComplement : SwitchingClasses α ≃ SwitchingClasses α :=
  Function.Involutive.toPerm switchComplementMap (by
    intro q
    induction q using Quotient.inductionOn with
    | _ x =>
      change orbitClass (G := SwitchGroup α) (complement (complement x)) = _
      rw [complement_involution])

lemma switchComplement_mk (x : Graph α) :
    switchComplement (orbitClass (G := SwitchGroup α) x) =
      orbitClass (G := SwitchGroup α) (complement x) := rfl

lemma switchComplement_fixed (q : SwitchingClasses α) :
    switchComplement q = q ↔ SelfComplementary q := by
  unfold SelfComplementary
  rw [← switchComplement_mk, show orbitClass (G := SwitchGroup α) q.out = q from q.out_eq]

lemma card_fixed_switchComplement :
    Fintype.card {q : SwitchingClasses α // switchComplement q = q} =
    numberSelfComplementary α :=
  Fintype.card_congr (Equiv.subtypeEquivRight switchComplement_fixed)

lemma phase_dot_allEdges_aux (sign : ZMod 2 → ℚ)
    (hz : sign 0 = 1) (ho : sign 1 = -1)
    (ha : ∀ a b, sign (a + b) = sign a * sign b) (x : Graph α) :
    sign (dot x allEdges) = (-1 : ℚ) ^ edgeCount x := by
  classical
  have hcast : ∀ k : ℕ, sign (k : ZMod 2) = (-1 : ℚ) ^ k := by
    intro k
    induction k with
    | zero => simpa using hz
    | succ k ih => rw [Nat.cast_succ, ha, ih, ho, pow_succ]
  rw [← hcast]
  congr 1
  unfold dot edgeCount
  rw [Finset.natCast_card_filter]
  apply Finset.sum_congr rfl
  intro e he
  change x e * 1 = if x e ≠ 0 then 1 else 0
  have hh : x e = 0 ∨ x e = 1 := by
    generalize x e = z
    fin_cases z <;> first | exact Or.inl rfl | exact Or.inr rfl
  rcases hh with h | h <;> simp [h]

lemma edgeCount_le_choose (n : ℕ) (x : Graph (Fin n)) : edgeCount x ≤ n.choose 2 := by
  calc
    edgeCount x ≤ Fintype.card (Edge (Fin n)) := Finset.card_le_univ _
    _ = n.choose 2 := by rw [Sym2.card_subtype_not_diag, Fintype.card_fin]

lemma sum_signs_eq_row (n : ℕ) :
    (∑ q : EvenClasses (Fin n), (-1 : ℚ) ^ edgeCount q.out.1) =
      ∑ k ∈ Finset.range (n.choose 2 + 1), (-1 : ℚ)^k * (rowEntry n k : ℚ) := by
  classical
  simp_rw [rowEntry, Fintype.card_subtype, Finset.natCast_card_filter, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q hq
  have hm : edgeCount q.out.1 ∈ Finset.range (n.choose 2 + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (edgeCount_le_choose n q.out.1))
  simp [mul_ite, hm]

end A341941Proof

namespace A341941Proof

lemma card_fixed_eq_sum_signs
    {Q P : Type*} [Fintype Q] [Fintype P] [DecidableEq Q]
    (e : (Q → ℚ) ≃ₗ[ℚ] (P → ℚ)) (c : Q ≃ Q) (s : P → ℚ)
    (h : ∀ (f : Q → ℚ) (p : P), e (fun q => f (c q)) p = s p * e f p) :
    (Fintype.card {q : Q // c q = q} : ℚ) = ∑ p, s p := by
  classical
  let C : (Q → ℚ) →ₗ[ℚ] (Q → ℚ) :=
    { toFun := fun f q => f (c q)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let D : (P → ℚ) →ₗ[ℚ] (P → ℚ) :=
    { toFun := fun f p => s p * f p
      map_add' := fun _ _ => funext fun _ => mul_add _ _ _
      map_smul' := fun _ _ => funext fun _ => mul_left_comm _ _ _ }
  have hc : e.conj C = D := by
    apply LinearMap.ext
    intro f
    funext p
    change e (fun q => e.symm f (c q)) p = s p * f p
    simpa using h (e.symm f) p
  have ht := LinearMap.trace_conj' C e
  rw [hc, LinearMap.trace_eq_matrix_trace ℚ (Pi.basisFun ℚ P),
    LinearMap.trace_eq_matrix_trace ℚ (Pi.basisFun ℚ Q)] at ht
  simp [Matrix.trace, Pi.single_apply, C, D] at ht
  simpa [Fintype.card_subtype, Finset.sum_boole, eq_comm] using ht.symm

end A341941Proof

namespace A341941Proof

open OMA.S_oeis_a341941
open scoped Classical

variable {α : Type*} [Fintype α] [DecidableEq α]

-- Restrict the transform of a switching-invariant function to even graphs.
noncomputable def classWalsh :
    (SwitchingClasses α → ℚ) →ₗ[ℚ] (EvenClasses α → ℚ) where
  toFun f q := walsh (pullQ f) q.out.1
  map_add' f g := by
    funext q
    exact congrFun (walshLinear.map_add (pullQ f) (pullQ g)) q.out.1
  map_smul' a f := by
    funext q
    exact congrFun (walshLinear.map_smul a (pullQ f)) q.out.1

lemma extend_classWalsh (f : SwitchingClasses α → ℚ) :
    extendP (classWalsh f) = walsh (pullQ f) := by
  funext x
  by_cases h : ∀ t, dot x (cut t) = 0
  · let y : EvenGraph α := ⟨x, h⟩
    rw [extendP_even _ x h]
    change walsh (pullQ f) (orbitClass (G := Equiv.Perm α) y).out.1 = _
    apply orbit_out_value (G := Equiv.Perm α) (fun z : EvenGraph α => walsh (pullQ f) z.1)
    intro p z
    change walsh (pullQ f) (relabel p z.1) = _
    rw [← walsh_relabel]
    simp only [pullQ_relabel]
  · rw [extendP_odd _ x h]
    -- A cut with odd intersection flips the coefficient while fixing the input.
    obtain ⟨t, ht⟩ := Classical.not_forall.mp h
    have eqn := walsh_translate (pullQ f) x (cut t)
    simp only [pullQ_cut, phase, if_neg ht] at eqn
    linarith

noncomputable def reverseClassWalsh (g : EvenClasses α → ℚ) (q : SwitchingClasses α) : ℚ :=
  walsh (extendP g) q.out

lemma pull_reverseClassWalsh (g : EvenClasses α → ℚ) :
    pullQ (reverseClassWalsh g) = walsh (extendP g) := by
  funext x
  change walsh (extendP g) (orbitClass (G := SwitchGroup α) x).out = _
  apply orbit_out_value (G := SwitchGroup α) (walsh (extendP g))
  intro s y
  change walsh (extendP g) (relabel s.right y + cut s.left.toAdd) = walsh (extendP g) y
  rw [walsh_shift_support, ← walsh_relabel]
  · simp only [extendP_relabel]
  · intro z hz
    by_contra h
    exact hz (extendP_odd _ z (fun he => h (he _)))

lemma classWalsh_injective : Function.Injective (classWalsh (α := α)) := by
  intro f g h
  have he := congrArg extendP h
  rw [extend_classWalsh, extend_classWalsh] at he
  funext q
  have hd := congrArg (fun k => walsh k q.out) he
  simp only [walsh_twice] at hd
  have hn : (Fintype.card (Graph α) : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hh := mul_left_cancel₀ hn hd
  simpa only [pullQ, Quotient.out_eq] using hh

lemma classWalsh_surjective : Function.Surjective (classWalsh (α := α)) := by
  intro g
  let d : ℚ := Fintype.card (Graph α)
  have hd : d ≠ 0 := by
    dsimp [d]
    exact_mod_cast Fintype.card_ne_zero
  refine ⟨d⁻¹ • reverseClassWalsh g, ?_⟩
  rw [map_smul]
  funext p
  change d⁻¹ * walsh (pullQ (reverseClassWalsh g)) p.out.1 = _
  rw [pull_reverseClassWalsh, walsh_twice, extendP_even _ _ p.out.2]
  change d⁻¹ * (d * g (orbitClass (G := Equiv.Perm α) p.out)) = g p
  rw [show orbitClass (G := Equiv.Perm α) p.out = p from p.out_eq, ← mul_assoc,
    inv_mul_cancel₀ hd, one_mul]

noncomputable def classWalshEquiv :
    (SwitchingClasses α → ℚ) ≃ₗ[ℚ] (EvenClasses α → ℚ) :=
  LinearEquiv.ofBijective classWalsh ⟨classWalsh_injective, classWalsh_surjective⟩

end A341941Proof

open OMA.S_oeis_a341941
open A341941Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a341941.main := by
  classical
  intro n
  have h := card_fixed_eq_sum_signs (classWalshEquiv (α := Fin n)) switchComplement
    (fun p => (-1 : ℚ) ^ edgeCount p.out.1) (by
      intro f p
      change walsh (pullQ (fun q => f (switchComplement q))) p.out.1 =
        (-1 : ℚ) ^ edgeCount p.out.1 * walsh (pullQ f) p.out.1
      change walsh (fun x => pullQ f (x + allEdges)) p.out.1 = _
      rw [walsh_translate, phase_dot_allEdges_aux phase phase_zero phase_one phase_add])
  rw [card_fixed_switchComplement, sum_signs_eq_row] at h
  exact_mod_cast h.symm
