import OMAStatements.S_mo_340069
import Mathlib

universe u₁ v₁ w₁

namespace W100

section
variable {G : Type*} [Group G] {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
  [Module ℂ W] {ρ : Representation ℂ G V} {ρ' : Representation ℂ G W}

def subIso (e : ρ.Equiv ρ') : Subrepresentation ρ ≃o Subrepresentation ρ' where
  toFun X := ⟨X.toSubmodule.comap e.symm.toLinearMap, fun g v hv => by
    have := X.apply_mem_toSubmodule g hv
    show e.symm (ρ' g v) ∈ X.toSubmodule
    have hi : e.symm (ρ' g v) = ρ g (e.symm v) :=
      Representation.IntertwiningMap.isIntertwining _ _ e.symm.toIntertwiningMap g v
    rw [hi]; exact this⟩
  invFun Y := ⟨Y.toSubmodule.comap e.toLinearMap, fun g v hv => by
    have := Y.apply_mem_toSubmodule g hv
    show e (ρ g v) ∈ Y.toSubmodule
    have hi : e (ρ g v) = ρ' g (e v) :=
      Representation.IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap g v
    rw [hi]; exact this⟩
  left_inv X := by
    ext v
    show e.symm (e v) ∈ X ↔ v ∈ X
    rw [Representation.Equiv.symm_apply_apply]
  right_inv Y := by
    ext v
    show e (e.symm v) ∈ Y ↔ v ∈ Y
    rw [Representation.Equiv.apply_symm_apply]
  map_rel_iff' := by
    intro X X'
    constructor
    · intro h v hv
      have := h (show e.symm (e v) ∈ X.toSubmodule by
        rw [Representation.Equiv.symm_apply_apply]; exact hv)
      have h2 : e.symm (e v) ∈ X'.toSubmodule := this
      rwa [Representation.Equiv.symm_apply_apply] at h2
    · intro h v hv
      exact h hv

lemma irred_of_equiv (e : ρ.Equiv ρ') (h : ρ'.IsIrreducible) : ρ.IsIrreducible :=
  (OrderIso.isSimpleOrder_iff (subIso e)).mpr h

end

open OMA.S_mo_340069 SemidirectProduct

section
variable {A : Type u₁} {S : Type v₁} [CommGroup A] [Group S] (φ : S →* MulAut A) (χ : A →* ℂ)
  {V : Type w₁} [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (stab φ χ) V)

abbrev CI := Representation.coind (bigStab φ χ).subtype (chiTensor φ χ σ)
abbrev CV := Representation.coindV (bigStab φ χ).subtype (chiTensor φ χ σ)

lemma mem_bigStab (x : A ⋊[φ] S) : x ∈ bigStab φ χ ↔ x.right ∈ stab φ χ := Iff.rfl

lemma inl_mem (c : A) : (inl c : A ⋊[φ] S) ∈ bigStab φ χ := by
  rw [mem_bigStab]; simpa using (stab φ χ).one_mem

lemma chiTensor_apply (h : bigStab φ χ) (v : V) :
    chiTensor φ χ σ h v = χ h.1.left • σ ⟨h.1.right, h.2⟩ v := rfl

lemma coind_apply' (g x : A ⋊[φ] S) (f : CV φ χ σ) : ((CI φ χ σ g) f).1 x = f.1 (x * g) := rfl

lemma fmul (f : CV φ χ σ) (h : bigStab φ χ) (x : A ⋊[φ] S) :
    f.1 (h.1 * x) = chiTensor φ χ σ h (f.1 x) := f.2 h x

lemma act_inl (f : CV φ χ σ) (a : A) (x : A ⋊[φ] S) :
    ((CI φ χ σ (inl a)) f).1 x = χ (φ x.right a) • f.1 x := by
  rw [coind_apply']
  have : x * inl a = (⟨inl (φ x.right a), inl_mem φ χ _⟩ : bigStab φ χ).1 * x := by
    ext <;> simp [mul_comm]
  rw [this, fmul, chiTensor_apply]
  have h1 : ∀ p, (σ ⟨(1 : S), p⟩) = 1 := fun p => map_one σ
  simp [h1]

lemma kill (X : Subrepresentation (CI φ χ σ)) [Fintype S] (f : CV φ χ σ) (hf : f ∈ X)
    (h1 : f.1 1 ≠ 0) : ∃ F : CV φ χ σ, F ∈ X ∧ F.1 1 ≠ 0 ∧
      ∀ x : A ⋊[φ] S, x.right ∉ stab φ χ → F.1 x = 0 := by
  classical
  have key : ∀ T : Finset S, (∀ t ∈ T, t ∉ stab φ χ) → ∃ F : CV φ χ σ, F ∈ X ∧ F.1 1 ≠ 0 ∧
      ∀ x : A ⋊[φ] S, x.right ∈ T → F.1 x = 0 := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact fun _ => ⟨f, hf, h1, fun x hx => by simp at hx⟩
    | insert t T htT ih =>
      intro hT
      obtain ⟨F, hFX, hF1, hF0⟩ := ih (fun t' ht' => hT t' (Finset.mem_insert_of_mem ht'))
      have ht : t ∉ stab φ χ := hT t (Finset.mem_insert_self t T)
      have : ∃ a : A, χ (φ t a) ≠ χ a := by
        by_contra hc
        exact ht (fun a => not_not.mp (fun h => hc ⟨a, h⟩))
      obtain ⟨a, ha⟩ := this
      refine ⟨CI φ χ σ (inl a) F - χ (φ t a) • F, ?_, ?_, ?_⟩
      · exact X.toSubmodule.sub_mem (X.apply_mem_toSubmodule _ hFX)
          (X.toSubmodule.smul_mem _ hFX)
      · have e : (CI φ χ σ (inl a) F - χ (φ t a) • F).1 1 =
            (χ a - χ (φ t a)) • F.1 1 := by
          rw [Submodule.coe_sub, Pi.sub_apply, act_inl, Submodule.coe_smul, Pi.smul_apply,
            sub_smul]
          simp
        rw [e]
        exact smul_ne_zero (sub_ne_zero.mpr (Ne.symm ha)) hF1
      · intro x hx
        rw [Submodule.coe_sub, Pi.sub_apply, act_inl, Submodule.coe_smul, Pi.smul_apply,
          ← sub_smul]
        rcases Finset.mem_insert.mp hx with h | h
        · rw [h, sub_self, zero_smul]
        · rw [hF0 x h, smul_zero]
  obtain ⟨F, a, b, c⟩ := key (Finset.univ.filter (fun t => t ∉ stab φ χ)) (by simp)
  exact ⟨F, a, b, fun x hx => c x (by simpa using hx)⟩

/-- values at 1 of elements of X supported on bigStab -/
def Vsub (X : Subrepresentation (CI φ χ σ)) : Subrepresentation σ where
  toSubmodule :=
    { carrier := {v | ∃ F : CV φ χ σ, F ∈ X ∧
        (∀ x : A ⋊[φ] S, x.right ∉ stab φ χ → F.1 x = 0) ∧ F.1 1 = v}
      add_mem' := by
        rintro _ _ ⟨F, hF, hF0, rfl⟩ ⟨G, hG, hG0, rfl⟩
        refine ⟨F + G, X.toSubmodule.add_mem hF hG, fun x hx => ?_, rfl⟩
        simp [hF0 x hx, hG0 x hx]
      zero_mem' := ⟨0, X.toSubmodule.zero_mem, fun x _ => rfl, rfl⟩
      smul_mem' := by
        rintro c _ ⟨F, hF, hF0, rfl⟩
        refine ⟨c • F, X.toSubmodule.smul_mem c hF, fun x hx => ?_, rfl⟩
        simp [hF0 x hx] }
  apply_mem_toSubmodule := by
    rintro s _ ⟨F, hF, hF0, rfl⟩
    refine ⟨CI φ χ σ (inr s.1) F, X.apply_mem_toSubmodule _ hF, fun x hx => ?_, ?_⟩
    · rw [coind_apply']
      apply hF0
      intro h
      apply hx
      have := (stab φ χ).mul_mem h ((stab φ χ).inv_mem s.2)
      simpa using this
    · rw [coind_apply', one_mul]
      have e : (inr s.1 : A ⋊[φ] S) = (⟨inr s.1, by simpa [mem_bigStab] using s.2⟩ :
          bigStab φ χ).1 * 1 := by simp
      rw [e, fmul, chiTensor_apply]
      simp

lemma support_one (X : Subrepresentation (CI φ χ σ)) [Fintype S] (hσ : σ.IsIrreducible)
    (hX : X ≠ ⊥) : Vsub φ χ σ X = ⊤ := by
  have hne : ∃ f : CV φ χ σ, f ∈ X ∧ f ≠ 0 := by
    by_contra hc
    apply hX
    ext f
    constructor
    · intro hf
      by_contra h0
      exact hc ⟨f, hf, h0⟩
    · intro hf
      have : f = 0 := hf
      rw [this]; exact X.toSubmodule.zero_mem
  obtain ⟨f, hfX, hf0⟩ := hne
  have : ∃ x, f.1 x ≠ 0 := by
    by_contra hc
    apply hf0
    ext x
    by_contra h
    exact hc ⟨x, h⟩
  obtain ⟨x, hx⟩ := this
  obtain ⟨F, hFX, hF1, hF0⟩ := kill φ χ σ X (CI φ χ σ x f) (X.apply_mem_toSubmodule _ hfX)
    (by rw [coind_apply', one_mul]; exact hx)
  rcases hσ.eq_bot_or_eq_top (Vsub φ χ σ X) with h | h
  · exfalso
    have : F.1 1 ∈ Vsub φ χ σ X := ⟨F, hFX, hF0, rfl⟩
    rw [h] at this
    exact hF1 this
  · exact h

lemma eq_top_of_ne_bot (X : Subrepresentation (CI φ χ σ)) [Fintype S] (hσ : σ.IsIrreducible)
    (hX : X ≠ ⊥) : X = ⊤ := by
  classical
  have hV := support_one φ χ σ X hσ hX
  have hF : ∀ f : CV φ χ σ, ∀ t : S, ∃ F : CV φ χ σ, F ∈ X ∧
      (∀ x : A ⋊[φ] S, x.right ∉ stab φ χ → F.1 x = 0) ∧ F.1 1 = f.1 (inr t) := by
    intro f t
    have : f.1 (inr t) ∈ Vsub φ χ σ X := by rw [hV]; trivial
    exact this
  ext f
  refine ⟨fun _ => trivial, fun _ => ?_⟩
  choose F hFX hF0 hF1 using hF f
  have hsum : ∀ x : A ⋊[φ] S, (∑ t : S, CI φ χ σ (inr t)⁻¹ (F t)).1 x =
      (Fintype.card (stab φ χ) : ℂ) • f.1 x := by
    intro x
    rw [Submodule.coe_sum, Finset.sum_apply]
    have hterm : ∀ t : S, (CI φ χ σ (inr t)⁻¹ (F t)).1 x =
        if x.right * t⁻¹ ∈ stab φ χ then f.1 x else 0 := by
      intro t
      rw [coind_apply']
      split_ifs with h
      · have hm : x * (inr t)⁻¹ ∈ bigStab φ χ := by
          rw [mem_bigStab]; simpa using h
        have e1 : x * (inr t)⁻¹ = (⟨x * (inr t)⁻¹, hm⟩ : bigStab φ χ).1 * 1 := by simp
        have e2 : x = (⟨x * (inr t)⁻¹, hm⟩ : bigStab φ χ).1 * inr t := by simp
        rw [e1, fmul, hF1 t]
        conv_rhs => rw [e2]
        rw [fmul]
      · apply hF0
        simpa using h
    rw [Finset.sum_congr rfl (fun t _ => hterm t), Finset.sum_ite, Finset.sum_const_zero,
      add_zero, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ]
    congr 2
    rw [← Fintype.card_subtype]
    exact Fintype.card_congr (Equiv.subtypeEquiv ((Equiv.inv S).trans (Equiv.mulLeft x.right))
      (fun t => by simp))
  have hc : (Fintype.card (stab φ χ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have : f = (Fintype.card (stab φ χ) : ℂ)⁻¹ • ∑ t : S, CI φ χ σ (inr t)⁻¹ (F t) := by
    ext x
    rw [Submodule.coe_smul, Pi.smul_apply, hsum, smul_smul, inv_mul_cancel₀ hc, one_smul]
  rw [this]
  exact X.toSubmodule.smul_mem _ (X.toSubmodule.sum_mem fun t _ =>
    X.apply_mem_toSubmodule _ (hFX t))

open Classical in
/-- the element supported on bigStab with value v at 1 -/
noncomputable def elt (v : V) : CV φ χ σ :=
  ⟨fun x => if hx : x.right ∈ stab φ χ then chiTensor φ χ σ ⟨x, hx⟩ v else 0, by
    intro h x
    by_cases hx : x.right ∈ stab φ χ
    · have hx' : (h.1 * x).right ∈ stab φ χ := by
        rw [mul_right]; exact (stab φ χ).mul_mem h.2 hx
      show (if hx : (h.1 * x).right ∈ stab φ χ then chiTensor φ χ σ ⟨h.1 * x, hx⟩ v else 0) =
        chiTensor φ χ σ h (if hx : x.right ∈ stab φ χ then chiTensor φ χ σ ⟨x, hx⟩ v else 0)
      rw [dif_pos hx, dif_pos hx', ← Module.End.mul_apply, ← map_mul]
      rfl
    · have hx' : (h.1 * x).right ∉ stab φ χ := by
        rw [mul_right]; intro hh; apply hx
        have := (stab φ χ).mul_mem ((stab φ χ).inv_mem h.2) hh
        simpa using this
      show (if hx : (h.1 * x).right ∈ stab φ χ then chiTensor φ χ σ ⟨h.1 * x, hx⟩ v else 0) =
        chiTensor φ χ σ h (if hx : x.right ∈ stab φ χ then chiTensor φ χ σ ⟨x, hx⟩ v else 0)
      rw [dif_neg hx, dif_neg hx', map_zero]⟩

open Classical in
lemma elt_one (v : V) : (elt φ χ σ v).1 1 = v := by
  show (if hx : (1 : A ⋊[φ] S).right ∈ stab φ χ then chiTensor φ χ σ ⟨1, hx⟩ v else 0) = v
  rw [dif_pos (by simpa using (stab φ χ).one_mem)]
  have : (⟨1, by simpa [mem_bigStab] using (stab φ χ).one_mem⟩ : bigStab φ χ) = 1 := rfl
  rw [this, map_one]; rfl

theorem coind_irred [Finite S] (hσ : σ.IsIrreducible) : (CI φ χ σ).IsIrreducible := by
  have := Fintype.ofFinite S
  obtain ⟨v, hv⟩ : ∃ v : V, v ≠ 0 := by
    by_contra hc
    apply hσ.bot_ne_top
    ext v
    constructor
    · intro _; trivial
    · intro _
      have : v = 0 := by by_contra h; exact hc ⟨v, h⟩
      rw [this]; exact Submodule.zero_mem _
  have hnt : Nontrivial (Subrepresentation (CI φ χ σ)) := by
    refine ⟨⊥, ⊤, fun h => ?_⟩
    have hm : elt φ χ σ v ∈ (⊤ : Subrepresentation (CI φ χ σ)) := trivial
    rw [← h] at hm
    have h0 : elt φ χ σ v = 0 := hm
    apply hv
    rw [← elt_one φ χ σ v, h0]; rfl
  refine ⟨fun X => ?_⟩
  · by_cases hX : X = ⊥
    · exact Or.inl hX
    · exact Or.inr (eq_top_of_ne_bot φ χ σ X hσ hX)

lemma fi [Finite S] : (bigStab φ χ).FiniteIndex := by
  have : Finite (SemidirectProduct.rightHom : A ⋊[φ] S →* S).range := Subtype.finite
  refine Subgroup.finiteIndex_of_le (H := (SemidirectProduct.rightHom : A ⋊[φ] S →* S).ker) ?_
  intro x hx
  rw [MonoidHom.mem_ker] at hx
  show SemidirectProduct.rightHom x ∈ stab φ χ
  rw [hx]; exact (stab φ χ).one_mem

theorem bullet1 [Finite S] (hσ : σ.IsIrreducible) :
    (Representation.ind (bigStab φ χ).subtype (chiTensor φ χ σ)).IsIrreducible := by
  classical
  have := fi φ χ (S := S)
  exact irred_of_equiv (Representation.equivOfIso (Rep.indCoindIso (Rep.of (chiTensor φ χ σ))))
    (coind_irred φ χ σ hσ)

end
end W100

namespace W100
open OMA.S_mo_340069 SemidirectProduct

lemma exists_min {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (P : Submodule ℂ W → Prop) (h : ∃ U, P U) :
    ∃ U, P U ∧ ∀ U', P U' → U' ≤ U → U' = U := by
  obtain ⟨U, hU, hmin⟩ := (wellFounded_lt (α := Submodule ℂ W)).has_min {U | P U} h
  exact ⟨U, hU, fun U' hU' hle => by
    by_contra hne
    exact hmin U' hU' (lt_of_le_of_ne hle hne)⟩

section
variable {A : Type u₁} {S : Type v₁} [CommGroup A] [Group S] (φ : S →* MulAut A)
  {W : Type w₁} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  (ρ : Representation ℂ (A ⋊[φ] S) W)

lemma common_eig (hW : Nontrivial W) : ∃ (χ : A →* ℂ) (u : W), u ≠ 0 ∧
    ∀ a, ρ (inl a) u = χ a • u := by
  obtain ⟨U, ⟨hU0, hUi⟩, hmin⟩ := exists_min (fun U : Submodule ℂ W => U ≠ ⊥ ∧
    ∀ a : A, ∀ w ∈ U, ρ (inl a) w ∈ U) ⟨⊤, by simp, fun _ _ _ => trivial⟩
  have hμ : ∀ a : A, ∃ μ : ℂ, ∀ w ∈ U, ρ (inl a) w = μ • w := by
    intro a
    have : Nontrivial U := Submodule.nontrivial_iff_ne_bot.mpr hU0
    let f : Module.End ℂ U := (ρ (inl a)).restrict (fun w hw => hUi a w hw)
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue f
    obtain ⟨x, hx⟩ := hμ.exists_hasEigenvector
    have hfx : f x = μ • x := Module.End.mem_eigenspace_iff.mp hx.1
    have memE : ∀ w, w ∈ LinearMap.ker (ρ (inl a) - μ • 1) ↔ ρ (inl a) w = μ • w := by
      intro w
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
        sub_eq_zero]
    let E : Submodule ℂ W := U ⊓ LinearMap.ker (ρ (inl a) - μ • 1)
    have hE : E = U := by
      apply hmin E
      · refine ⟨fun hb => ?_, fun b w hw => ⟨hUi b w hw.1, ?_⟩⟩
        · have hxE : (x : W) ∈ E := ⟨x.2, (memE _).mpr (congrArg Subtype.val hfx)⟩
          rw [hb] at hxE
          exact hx.2 (Subtype.ext ((Submodule.mem_bot ℂ).mp hxE))
        · have hw2 := (memE w).mp hw.2
          refine (memE _).mpr ?_
          rw [← Module.End.mul_apply, ← map_mul, show (inl a * inl b : A ⋊[φ] S) =
            inl b * inl a by rw [← map_mul, ← map_mul, mul_comm], map_mul,
            Module.End.mul_apply, hw2, map_smul]
      · exact inf_le_left
    refine ⟨μ, fun w hw => ?_⟩
    rw [← hE] at hw
    exact (memE w).mp hw.2
  choose μ hμ using hμ
  obtain ⟨u, huU, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU0
  have inj := smul_left_injective ℂ hu0
  refine ⟨{ toFun := μ, map_one' := ?_, map_mul' := ?_ }, u, hu0, fun a => hμ a u huU⟩
  · apply inj
    show μ 1 • u = (1 : ℂ) • u
    rw [← hμ 1 u huU, one_smul, map_one, map_one, Module.End.one_apply]
  · intro a b
    apply inj
    show μ (a * b) • u = (μ a * μ b) • u
    rw [← hμ _ u huU, map_mul, map_mul, Module.End.mul_apply, hμ b u huU, map_smul,
      hμ a u huU, smul_smul, mul_comm]

variable (χ : A →* ℂ)

def Wchi : Submodule ℂ W where
  carrier := {w | ∀ a, ρ (inl a) w = χ a • w}
  add_mem' := by
    intro x y hx hy a
    simp only [Set.mem_setOf_eq] at hx hy ⊢
    rw [map_add, hx, hy, smul_add]
  zero_mem' := by intro a; simp
  smul_mem' := by
    intro c x hx a
    simp only [Set.mem_setOf_eq] at hx ⊢
    rw [map_smul, hx, smul_comm]

lemma inl_inr_comm (a : A) (s : S) :
    (inl a : A ⋊[φ] S) * inr s = inr s * inl (φ s⁻¹ a) := by
  ext
  · simp only [mul_left, left_inl, right_inl, map_one, MulAut.one_apply, left_inr]
    rw [← MulAut.mul_apply, ← map_mul]; simp
  · simp

lemma Wchi_inr (s : S) (hs : s ∈ stab φ χ) (w : W) (hw : w ∈ Wchi φ ρ χ) :
    ρ (inr s) w ∈ Wchi φ ρ χ := by
  intro a
  rw [← Module.End.mul_apply, ← map_mul, inl_inr_comm, map_mul, Module.End.mul_apply, hw,
    map_smul, ((stab φ χ).inv_mem hs) a]

def sig (V0 : Submodule ℂ W) (hinv : ∀ s ∈ stab φ χ, ∀ w ∈ V0, ρ (inr s) w ∈ V0) :
    Representation ℂ (stab φ χ) V0 where
  toFun s := (ρ (inr s.1)).restrict (fun w hw => hinv s.1 s.2 w hw)
  map_one' := by ext; simp
  map_mul' := by intro s t; ext; simp

lemma iota_eq (V0 : Submodule ℂ W) (hinv : ∀ s ∈ stab φ χ, ∀ w ∈ V0, ρ (inr s) w ∈ V0)
    (hle : V0 ≤ Wchi φ ρ χ) (h : bigStab φ χ) (v : V0) :
    ρ h.1 v.1 = (chiTensor φ χ (sig φ ρ χ V0 hinv) h v).1 := by
  conv_lhs => rw [← inl_left_mul_inr_right h.1]
  rw [map_mul, Module.End.mul_apply]
  have e : ρ (inr h.1.right) v.1 = (sig φ ρ χ V0 hinv ⟨h.1.right, h.2⟩ v).1 := rfl
  rw [e, hle (sig φ ρ χ V0 hinv ⟨h.1.right, h.2⟩ v).2 h.1.left, chiTensor_apply]
  rfl

noncomputable def Phi [Fintype S] (V0 : Submodule ℂ W)
    (hinv : ∀ s ∈ stab φ χ, ∀ w ∈ V0, ρ (inr s) w ∈ V0) (hle : V0 ≤ Wchi φ ρ χ) :
    (CI φ χ (sig φ ρ χ V0 hinv)).IntertwiningMap ρ where
  toFun f := ∑ t : S, ρ (inr t)⁻¹ (f.1 (inr t)).1
  map_add' f g := by
    simp only [Submodule.coe_add, Pi.add_apply, Submodule.coe_add, map_add,
      Finset.sum_add_distrib]
  map_smul' c f := by
    simp only [Submodule.coe_smul, Pi.smul_apply, Submodule.coe_smul, map_smul,
      Finset.smul_sum, RingHom.id_apply]
  isIntertwining' g := by
    ext f
    show ∑ t : S, ρ (inr t)⁻¹ (f.1 (inr t * g)).1 = ρ g (∑ t : S, ρ (inr t)⁻¹ (f.1 (inr t)).1)
    rw [map_sum]
    have hterm : ∀ t : S, ρ (inr t)⁻¹ (f.1 (inr t * g)).1 =
        ρ g (ρ (inr (t * g.right))⁻¹ (f.1 (inr (t * g.right))).1) := by
      intro t
      have hmem : inr t * g * (inr (t * g.right))⁻¹ ∈ bigStab φ χ := by
        rw [mem_bigStab]; simp [mul_right]
      have e : inr t * g = (⟨_, hmem⟩ : bigStab φ χ).1 * inr (t * g.right) := by
        show inr t * g = inr t * g * (inr (t * g.right))⁻¹ * inr (t * g.right)
        group
      rw [e, fmul, ← iota_eq φ ρ χ V0 hinv hle, ← Module.End.mul_apply, ← map_mul,
        ← Module.End.mul_apply, ← map_mul]
      congr 2
      show (inr t)⁻¹ * (inr t * g * (inr (t * g.right))⁻¹) = g * (inr (t * g.right))⁻¹
      group
    rw [Finset.sum_congr rfl (fun t _ => hterm t)]
    exact Equiv.sum_comp (Equiv.mulRight g.right)
      (fun r => ρ g (ρ (inr r)⁻¹ (f.1 (inr r)).1))

omit [FiniteDimensional ℂ W] in
lemma sig_irred (V0 : Submodule ℂ W) (hinv : ∀ s ∈ stab φ χ, ∀ w ∈ V0, ρ (inr s) w ∈ V0)
    (hle : V0 ≤ Wchi φ ρ χ) (h0 : V0 ≠ ⊥)
    (hmin : ∀ U' : Submodule ℂ W, (U' ≠ ⊥ ∧ U' ≤ Wchi φ ρ χ ∧
      ∀ s ∈ stab φ χ, ∀ w ∈ U', ρ (inr s) w ∈ U') → U' ≤ V0 → U' = V0) :
    (sig φ ρ χ V0 hinv).IsIrreducible := by
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  have hnt : Nontrivial (Subrepresentation (sig φ ρ χ V0 hinv)) := by
    refine ⟨⊥, ⊤, fun h => ?_⟩
    have hm : (⟨v, hv⟩ : V0) ∈ (⊤ : Subrepresentation (sig φ ρ χ V0 hinv)) := trivial
    rw [← h] at hm
    have h0' : (⟨v, hv⟩ : V0) = 0 := hm
    exact hv0 (congrArg Subtype.val h0')
  refine ⟨fun Y => ?_⟩
  by_cases hY : Y = ⊥
  · exact Or.inl hY
  right
  obtain ⟨y, hyY, hy0⟩ : ∃ y : V0, y ∈ Y ∧ y ≠ 0 := by
    by_contra hc
    apply hY
    ext y
    constructor
    · intro hy
      by_contra h0
      exact hc ⟨y, hy, h0⟩
    · intro hy
      have : y = 0 := hy
      rw [this]; exact Y.toSubmodule.zero_mem
  have hU := hmin (Y.toSubmodule.map V0.subtype) ⟨fun hb => ?_, fun w hw => ?_, fun s hs w hw => ?_⟩
    (Submodule.map_subtype_le _ _)
  · ext z
    refine ⟨fun _ => trivial, fun _ => ?_⟩
    have hz : z.1 ∈ Y.toSubmodule.map V0.subtype := by rw [hU]; exact z.2
    obtain ⟨y', hy', hyz⟩ := hz
    have : y' = z := Subtype.ext hyz
    rw [← this]; exact hy'
  · have : y.1 ∈ Y.toSubmodule.map V0.subtype := ⟨y, hyY, rfl⟩
    rw [hb] at this
    exact hy0 (Subtype.ext ((Submodule.mem_bot ℂ).mp this))
  · obtain ⟨y', _, rfl⟩ := hw
    exact hle y'.2
  · obtain ⟨y', hy', rfl⟩ := hw
    exact ⟨sig φ ρ χ V0 hinv ⟨s, hs⟩ y', Y.apply_mem_toSubmodule _ hy', rfl⟩

open Classical in
lemma elt_apply {V : Type w₁} [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (stab φ χ) V)
    (v : V) (x : A ⋊[φ] S) : (elt φ χ σ v).1 x =
      if hx : x.right ∈ stab φ χ then chiTensor φ χ σ ⟨x, hx⟩ v else 0 := rfl

open Classical in
lemma Phi_elt [Fintype S] (V0 : Submodule ℂ W)
    (hinv : ∀ s ∈ stab φ χ, ∀ w ∈ V0, ρ (inr s) w ∈ V0) (hle : V0 ≤ Wchi φ ρ χ) (v : V0) :
    Phi φ ρ χ V0 hinv hle (elt φ χ (sig φ ρ χ V0 hinv) v) =
      (Finset.univ.filter (fun t : S => t ∈ stab φ χ)).card • v.1 := by
  classical
  show ∑ t : S, ρ (inr t)⁻¹ ((elt φ χ (sig φ ρ χ V0 hinv) v).1 (inr t)).1 = _
  have hterm : ∀ t : S, ρ (inr t)⁻¹ ((elt φ χ (sig φ ρ χ V0 hinv) v).1 (inr t)).1 =
      if t ∈ stab φ χ then v.1 else 0 := by
    intro t
    rw [elt_apply]
    by_cases ht : t ∈ stab φ χ
    · have ht' : (inr t : A ⋊[φ] S).right ∈ stab φ χ := by simpa using ht
      rw [dif_pos ht', if_pos ht, ← iota_eq φ ρ χ V0 hinv hle, ← Module.End.mul_apply,
        ← map_mul]
      simp
    · have ht' : (inr t : A ⋊[φ] S).right ∉ stab φ χ := by simpa using ht
      rw [dif_neg ht', if_neg ht]
      simp
  rw [Finset.sum_congr rfl (fun t _ => hterm t), Finset.sum_ite, Finset.sum_const_zero,
    add_zero, Finset.sum_const]

theorem bullet2 [Finite S] (hρ : ρ.IsIrreducible) :
    ∃ (χ : A →* ℂ) (V : Type w₁) (_ : AddCommGroup V) (_ : Module ℂ V)
      (σ : Representation ℂ (stab φ χ) V), σ.IsIrreducible ∧
      Nonempty (ρ.Equiv (Representation.ind (bigStab φ χ).subtype (chiTensor φ χ σ))) := by
  classical
  have := Fintype.ofFinite S
  have hW : Nontrivial W := by
    by_contra hc
    rw [not_nontrivial_iff_subsingleton] at hc
    apply hρ.bot_ne_top
    ext w
    constructor
    · intro _; trivial
    · intro _
      have : w = 0 := Subsingleton.elim _ _
      rw [this]; exact Submodule.zero_mem _
  obtain ⟨χ, u, hu0, hu⟩ := common_eig φ ρ hW
  obtain ⟨V0, ⟨h0, hle, hinv⟩, hmin⟩ := exists_min (fun U : Submodule ℂ W => U ≠ ⊥ ∧
    U ≤ Wchi φ ρ χ ∧ ∀ s ∈ stab φ χ, ∀ w ∈ U, ρ (inr s) w ∈ U)
    ⟨Wchi φ ρ χ, fun hb => by
      have : u ∈ Wchi φ ρ χ := hu
      rw [hb] at this
      exact hu0 ((Submodule.mem_bot ℂ).mp this), le_rfl, Wchi_inr φ ρ χ⟩
  have hσ := sig_irred φ ρ χ V0 hinv hle h0 hmin
  refine ⟨χ, V0, inferInstance, inferInstance, sig φ ρ χ V0 hinv, hσ, ?_⟩
  have := fi φ χ (S := S)
  have := coind_irred φ χ (sig φ ρ χ V0 hinv) hσ
  have := hρ
  rcases Representation.IsIrreducible.bijective_or_eq_zero (Phi φ ρ χ V0 hinv hle) with hb | hz
  · exact ⟨((Representation.equivOfIso
      (Rep.indCoindIso (Rep.of (chiTensor φ χ (sig φ ρ χ V0 hinv))))).trans
      (Representation.IntertwiningMap.ofBijective _ hb)).symm⟩
  · exfalso
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
    have h1 := Phi_elt φ ρ χ V0 hinv hle ⟨v, hv⟩
    rw [hz] at h1
    have hc : (Finset.univ.filter (fun t : S => t ∈ stab φ χ)).card ≠ 0 :=
      Finset.card_ne_zero.mpr ⟨1, by simp [(stab φ χ).one_mem]⟩
    have h2 : (0 : W) = ((Finset.univ.filter (fun t : S => t ∈ stab φ χ)).card : ℂ) • v := by
      rw [Nat.cast_smul_eq_nsmul]; exact h1
    exact smul_ne_zero (Nat.cast_ne_zero.mpr hc) hv0 h2.symm

end
end W100

theorem OMA.solution : type_of% @OMA.S_mo_340069.main := by
  intro A S _ _ _ φ
  exact ⟨fun χ V _ _ σ hσ => W100.bullet1 φ χ σ hσ, fun W _ _ _ ρ hρ => W100.bullet2 φ ρ hρ⟩

