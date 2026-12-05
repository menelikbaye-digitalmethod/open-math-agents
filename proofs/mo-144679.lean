import OMAStatements.S_mo_144679

/-! A universal category would need one object for each distinct pattern of prime orders.
Use the Mathlib instances for the morphisms in a single-object category. -/

open CategoryTheory

namespace OMA.P_mo_144679

open OMA.S_mo_144679

universe u v u' v'

/-- The `n`-th prime (0-based). -/
noncomputable abbrev q (n : ℕ) : ℕ := Nat.nth Nat.Prime n

theorem q_prime (n : ℕ) : (q n).Prime := Nat.prime_nth_prime n

theorem q_inj : Function.Injective q := Nat.nth_injective Nat.infinite_setOfPred_prime

instance q_neZero (n : ℕ) : NeZero (q n) := ⟨(q_prime n).ne_zero⟩

/-- The direct sum over `S` of the cyclic groups of prime order `q i`. -/
abbrev G (S : Set ℕ) : Type := DFinsupp (fun i : S => ZMod (q i))

/-- The same group written multiplicatively, so that it is a monoid. -/
abbrev M (S : Set ℕ) : Type := Multiplicative (G S)

theorem mem_iff (S : Set ℕ) (k : ℕ) : k ∈ S ↔ ∃ g : G S, addOrderOf g = q k := by
  constructor
  · intro hk
    refine ⟨DFinsupp.single (⟨k, hk⟩ : S) 1, ?_⟩
    simpa [ZMod.addOrderOf_one] using
      addOrderOf_injective (DFinsupp.singleAddHom (fun i : S => ZMod (q i)) ⟨k, hk⟩)
        (fun _ _ h => DFinsupp.single_injective (β := fun i : S => ZMod (q i)) (i := ⟨k, hk⟩) h)
        (1 : ZMod (q k))
  · rintro ⟨g, hg⟩
    have hq := q_prime k
    have hne : g ≠ 0 := by
      rintro rfl
      rw [addOrderOf_zero] at hg
      exact hq.one_lt.ne hg
    obtain ⟨i, hi⟩ : ∃ i, g i ≠ 0 := by
      by_contra hcon
      exact hne (DFinsupp.ext fun i => by_contra fun h => hcon ⟨i, h⟩)
    have hz : q k • g = 0 := by
      rw [← hg]
      exact addOrderOf_nsmul_eq_zero g
    have hzi : q k • g i = 0 := by
      have := congrArg (fun f : G S => f i) hz
      simpa using this
    have : Fact (q i).Prime := ⟨q_prime i⟩
    have h3 : ((q k : ℕ) : ZMod (q i)) = 0 := by
      rw [nsmul_eq_mul] at hzi
      exact (mul_eq_zero.mp hzi).resolve_right hi
    have h4 : q i ∣ q k := (ZMod.natCast_eq_zero_iff _ _).mp h3
    have h5 : q i = q k := (Nat.prime_dvd_prime_iff_eq (q_prime i) hq).mp h4
    have h6 : (i : ℕ) = k := q_inj h5
    rw [← h6]
    exact i.2

theorem key_aux (S T : Set ℕ) (φ : M S ≃* M T) (k : ℕ) (hk : k ∈ S) : k ∈ T := by
  obtain ⟨g, hg⟩ := (mem_iff S k).mp hk
  refine (mem_iff T k).mpr ⟨Multiplicative.toAdd (φ (Multiplicative.ofAdd g)), ?_⟩
  rw [← orderOf_ofAdd_eq_addOrderOf, ofAdd_toAdd, MulEquiv.orderOf_eq,
    orderOf_ofAdd_eq_addOrderOf, hg]

theorem key (S T : Set ℕ) (φ : M S ≃* M T) : S = T :=
  Set.ext fun k => ⟨key_aux S T φ k, key_aux T S φ.symm k⟩

instance (S : Set ℕ) : Countable (M S) := inferInstanceAs (Countable (G S))

theorem countable_single (N : Type) [Monoid N] [Countable N] :
    CountableMorphisms (SingleObj N) := by
  exact inferInstanceAs (Countable (Σ (_ : SingleObj N) (_ : SingleObj N), N))

theorem exists_obj {C : Type u} [Category.{v} C]
    (huniv : ∀ (D : Type u') (_ : Category.{v'} D), EssentiallyCountable D →
      ∃ P : ObjectProperty C, Nonempty (D ≌ P.FullSubcategory))
    (N : Type) [Monoid N] [Countable N] : ∃ x : C, Nonempty (N ≃* End x) := by
  let E0 : SingleObj N ≌ ULiftHom.{v'} (ULift.{u'} (SingleObj N)) :=
    ULiftHomULiftCategory.equiv _
  obtain ⟨P, ⟨e⟩⟩ := huniv (ULiftHom.{v'} (ULift.{u'} (SingleObj N))) inferInstance
    ⟨SingleObj N, inferInstance, countable_single N, ⟨E0.symm⟩⟩
  let F : SingleObj N ⥤ C := E0.functor ⋙ e.functor ⋙ P.ι
  have hF : F.FullyFaithful :=
    E0.fullyFaithfulFunctor.comp (e.fullyFaithfulFunctor.comp P.fullyFaithfulι)
  exact ⟨F.obj (SingleObj.star N), ⟨(SingleObj.toEnd N).trans (hF.mulEquivEnd _)⟩⟩

theorem exists_cls {C : Type u} [Category.{v} C] (hC : EssentiallyCountable C) :
    ∃ κ : C → ℕ, ∀ X Y : C, κ X = κ Y → Nonempty (X ≅ Y) := by
  obtain ⟨D, _, hD, ⟨E⟩⟩ := hC
  have hD' : Countable D := by
    unfold CountableMorphisms at hD
    exact Function.Injective.countable
      (f := fun X : D => (⟨X, X, 𝟙 X⟩ : Σ (X : D) (Y : D), (X ⟶ Y)))
      (fun X Y h => congrArg Sigma.fst h)
  obtain ⟨ι, hι⟩ := Countable.exists_injective_nat D
  refine ⟨fun X => ι (E.functor.obj X), fun X Y h => ?_⟩
  exact ⟨E.fullyFaithfulFunctor.preimageIso (eqToIso (hι h))⟩

end OMA.P_mo_144679

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_144679.main) := by
  rintro ⟨C, _, hC, huniv, -⟩
  obtain ⟨κ, hκ⟩ := OMA.P_mo_144679.exists_cls hC
  choose x hx using fun S : Set ℕ => OMA.P_mo_144679.exists_obj huniv (OMA.P_mo_144679.M S)
  refine Function.cantor_injective (fun S => κ (x S)) ?_
  intro S T h
  obtain ⟨α⟩ := hκ _ _ h
  obtain ⟨eS⟩ := hx S
  obtain ⟨eT⟩ := hx T
  exact OMA.P_mo_144679.key S T (eS.trans (α.conj.trans eT.symm))
