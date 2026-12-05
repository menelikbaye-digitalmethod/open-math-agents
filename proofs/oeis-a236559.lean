import OMAStatements.S_oeis_a236559

/-! Tensoring by the sign character permutes the irreducible rows. An odd representative negates their sum. -/

namespace OMA.A236559
open OMA.S_oeis_a236559
open CategoryTheory

theorem irredFinite (n : ℕ) : (irreducibles n).Finite := by
  classical
  let P (x : irreducibles n) : (S n → ℂ) →ₗ[ℂ] ℂ :=
    (Nat.card (S n) : ℂ)⁻¹ • ∑ a : S n, x.val a⁻¹ • LinearMap.proj a
  have pair (x y : irreducibles n) :
      P y x.val = if x = y then 1 else 0 := by
    obtain ⟨V, hV, hχ⟩ := x.property
    obtain ⟨W, hW, hψ⟩ := y.property
    let : Simple V := hV
    let : Simple W := hW
    let : Invertible (Nat.card (S n) : ℂ) := invertibleOfNonzero (by exact_mod_cast Nat.card_pos.ne')
    have e : P y x.val = (Nat.card (S n) : ℂ)⁻¹ * ∑ a : S n, V.character a * W.character a⁻¹ := by
      simp [P, LinearMap.sum_apply, ← hχ, ← hψ, mul_comm]
    rw [e, FDRep.char_orthonormal]
    by_cases h : x = y
    · subst y
      have e' := FDRep.char_orthonormal V V
      rw [hχ] at e'
      simpa [hχ, hψ, Nonempty.intro (Iso.refl V)] using
        (show (if Nonempty (V ≅ W) then (1:ℂ) else 0) = 1 from by
          rw [← FDRep.char_orthonormal, hχ, hψ]
          simpa [Nonempty.intro (Iso.refl V)] using e')
    · have notIso : ¬ Nonempty (V ≅ W) := fun ⟨i⟩ => h (Subtype.ext (hχ.symm.trans ((FDRep.char_iso i).trans hψ)))
      simp [h, notIso]
  have lin : LinearIndependent ℂ (fun x : irreducibles n => x.val) := by
    rw [linearIndependent_iff']
    intro t b h x hx
    have hb := congrArg (P x) h
    simpa [map_sum, map_smul, pair, mul_ite, hx] using hb
  exact lin.finite

end OMA.A236559

open CategoryTheory

namespace OMA.A236559

variable {G : Type} [Group G]

noncomputable def twist (s : G →* ℂ) (V : FDRep ℂ G) : FDRep ℂ G where
  V := V.V
  ρ := {
    toFun := fun g => s g • Action.ρ V g
    map_one' := by simp
    map_mul' := fun g h => by simp [End.mul_def, smul_smul, mul_comm] }

noncomputable def twistFunctor (s : G →* ℂ) : FDRep ℂ G ⥤ FDRep ℂ G where
  obj := twist s
  map {V W} f := ⟨f.hom, fun g => by
    change (s g • Action.ρ V g) ≫ f.hom = f.hom ≫ (s g • Action.ρ W g)
    rw [Linear.smul_comp, Linear.comp_smul, f.comm]⟩

noncomputable def twice (s : G →* ℂ) (hs : ∀ g, s g * s g = 1) (V : FDRep ℂ G) :
    V ≅ twist s (twist s V) :=
  Action.mkIso (Iso.refl V.V) (fun g => by
    change Action.ρ V g ≫ 𝟙 _ = 𝟙 _ ≫ (s g • s g • Action.ρ V g)
    simp [smul_smul, hs])

noncomputable def twistEquiv (s : G →* ℂ) (hs : ∀ g, s g * s g = 1) : FDRep ℂ G ≌ FDRep ℂ G where
  functor := twistFunctor s
  inverse := twistFunctor s
  unitIso := NatIso.ofComponents (twice s hs) (fun f => by ext; rfl)
  counitIso := (NatIso.ofComponents (twice s hs) (fun f => by ext; rfl)).symm
  functor_unitIso_comp V := by ext; rfl

theorem char_twist (s : G →* ℂ) (V : FDRep ℂ G) (g : G) :
    (twist s V).character g = s g * V.character g := by
  change LinearMap.trace ℂ V (s g • V.ρ g) = _
  simp [FDRep.character]

theorem simple_twist (s : G →* ℂ) (hs : ∀ g, s g * s g = 1) (V : FDRep ℂ G) [Simple V] :
    Simple (twist s V) := simple_obj (twistEquiv s hs).functor V

noncomputable def signChar (n : ℕ) : Equiv.Perm (Fin n) →* ℂ :=
  ((Int.castRingHom ℂ).toMonoidHom.comp (Units.coeHom ℤ)).comp Equiv.Perm.sign

theorem signChar_sq (n : ℕ) (g : Equiv.Perm (Fin n)) : signChar n g * signChar n g = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign g) with h | h <;> simp [signChar, h]

theorem signChar_eq_neg_one {n : ℕ} {g : Equiv.Perm (Fin n)} (hg : Equiv.Perm.sign g = -1) :
    signChar n g = -1 := by simp [signChar, hg]

theorem signChar_conj {n : ℕ} {g h : Equiv.Perm (Fin n)} (hgh : IsConj g h) :
    signChar n g = signChar n h := by
  rcases isConj_iff.mp hgh with ⟨c, rfl⟩
  rw [map_mul, map_mul, mul_comm (signChar n c), mul_assoc, ← map_mul]
  simp

end OMA.A236559
namespace OMA.A236559
open OMA.S_oeis_a236559

/- Counting all odd parts includes the fixed points contributed by the partition. -/
private theorem odd_count_mod (parts : Multiset ℕ) :
    (parts.filter Odd).card % 2 = parts.sum % 2 := by
  induction parts using Multiset.induction_on with
  | empty => simp
  | cons x xs ih =>
    by_cases o : Odd x
    · simp [o, Nat.add_mod, ih, Nat.odd_iff.mp o, add_comm]
    · have e : x%2=0 := by simpa [Nat.odd_iff] using o
      simp [o, Nat.add_mod, ih, e]

theorem parity {n : ℕ} (g : S n) :
    (Even (oddParts g) ↔ Even n) ∧ (Odd (oddParts g) ↔ Odd n) := by
  have h := odd_count_mod g.partition.parts
  have hs : g.partition.parts.sum=n := g.partition.parts_sum.trans (Fintype.card_fin n)
  rw [hs] at h
  change oddParts g % 2 = n % 2 at h
  simp only [Nat.even_iff,Nat.odd_iff,h,iff_self,and_self]

private theorem cycle_sign_product (parts : Multiset ℕ) :
    (parts.map (fun x => -(-1 : ℤˣ)^x)).prod = (-1 : ℤˣ)^(parts.filter Even).card := by
  induction parts using Multiset.induction_on with
  | empty => simp
  | cons x xs ih =>
    by_cases e : Even x
    · simp [e, e.neg_one_pow, ih, pow_succ,mul_comm]
    · have o := Nat.not_even_iff_odd.mp e
      simp [e,o.neg_one_pow,ih]

theorem sign_of_odd_evenParts {n : ℕ} (g : S n) (h : Odd (evenParts g)) :
    Equiv.Perm.sign g = -1 := by
  have nonev : (Multiset.replicate (Fintype.card (Fin n)-g.support.card) 1).filter Even = 0 := by
    apply Multiset.filter_eq_nil.2
    intro x hx
    rw [Multiset.eq_of_mem_replicate hx]
    decide
  simp only [evenParts,Equiv.Perm.parts_partition,Multiset.filter_add,nonev,add_zero] at h
  rw [Equiv.Perm.sign_of_cycleType',cycle_sign_product,h.neg_one_pow]

end OMA.A236559
namespace OMA.A236559

open CategoryTheory OMA.S_oeis_a236559

private theorem twist_closed {n : ℕ} {rows : Finset (S n → ℂ)}
    (hrows : (rows : Set (S n → ℂ)) = irreducibles n) {f : S n → ℂ} (hf : f ∈ rows) :
    (fun g => signChar n g * f g) ∈ rows := by
  rw [← Finset.mem_coe, hrows] at hf ⊢
  obtain ⟨V, hV, rfl⟩ := hf
  let : Simple V := hV
  exact ⟨twist (signChar n) V, simple_twist _ (signChar_sq n) V, funext (char_twist _ V)⟩

noncomputable def twistRows {n : ℕ} {rows : Finset (S n → ℂ)}
    (hrows : (rows : Set (S n → ℂ)) = irreducibles n) : rows ≃ rows where
  toFun f := ⟨fun g => signChar n g * f.val g, twist_closed hrows f.property⟩
  invFun f := ⟨fun g => signChar n g * f.val g, twist_closed hrows f.property⟩
  left_inv f := Subtype.ext (funext fun g => by simp [← mul_assoc, signChar_sq])
  right_inv f := Subtype.ext (funext fun g => by simp [← mul_assoc, signChar_sq])

theorem twistRows_apply {n : ℕ} {rows : Finset (S n → ℂ)}
    (hrows : (rows : Set (S n → ℂ)) = irreducibles n) (f : rows) (g : S n) :
    (twistRows hrows f).val g = signChar n g * f.val g := rfl

end OMA.A236559
namespace OMA.A236559

open OMA.S_oeis_a236559

theorem vanish {n : ℕ} {rows : Finset (S n → ℂ)}
    (hr : (rows : Set (S n → ℂ)) = irreducibles n) (g : S n)
    (h : Odd (evenParts g)) (d : ConjClasses (S n)) :
    A rows (ConjClasses.mk g) d = 0 := by
  classical
  let c := Classical.choose (ConjClasses.mk g).exists_rep
  let t := Classical.choose d.exists_rep
  have hc : signChar n c = -1 :=
    (signChar_conj (ConjClasses.mk_eq_mk_iff_isConj.mp
      (Classical.choose_spec (ConjClasses.mk g).exists_rep))).trans
      (signChar_eq_neg_one (sign_of_odd_evenParts g h))
  let f (χ : rows) : ℂ := χ.val c * χ.val t ^ 2
  have hf (χ : rows) : f (twistRows hr χ) = -f χ := by
    unfold f
    rw [twistRows_apply, twistRows_apply, hc, mul_pow, pow_two (signChar n t),
      signChar_sq, one_mul]
    ring
  have hs := (twistRows hr).sum_comp f
  simp_rw [hf] at hs
  rw [Finset.sum_neg_distrib] at hs
  have hz : ∑ χ : rows, f χ = 0 := by linear_combination -hs / 2
  unfold A
  rw [Matrix.mul_apply]
  change _ * (∑ χ : rows, f χ) = 0
  rw [hz, mul_zero]

end OMA.A236559

theorem OMA.solution : type_of% @OMA.S_oeis_a236559.main := by
  classical
  intro n
  let hfin := OMA.A236559.irredFinite n
  have hr := hfin.coe_toFinset
  refine ⟨hfin.toFinset, hr, fun g => ⟨(OMA.A236559.parity g).1, (OMA.A236559.parity g).2, ?_⟩⟩
  intro h d
  exact OMA.A236559.vanish hr g h d
