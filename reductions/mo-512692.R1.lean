import OMAStatements.S_mo_512692

namespace OMA.R_mo_512692_R1

open OMA.S_mo_512692

universe u

theorem pointCount_eq_characterSum {K L : Type*} [Field K] [Field L] [Fintype L]
    (ι : K →+* L) (hL : ringChar L ≠ 2) (f : BinaryForm K 6) :
    (pointCount ι ⟨0, f⟩ : ℤ) = Fintype.card L + 1 + characterSum ι f := by
  classical
  have hc (a : L) : quadraticCharacter L a = quadraticChar L a := by
    rw [quadraticChar_apply]
    have hs : (∃ x : L, x ^ 2 = a) ↔ IsSquare a := by
      simp only [IsSquare, ← pow_two, eq_comm]
    simp only [quadraticCharacter, quadraticCharFun, hs]
  have hf (x z : L) :
      (Nat.card {y : L // equation ι (⟨0, f⟩ : Model K) x z y = 0} : ℤ) =
        quadraticCharacter L (evalForm ι f x z) + 1 := by
    have hz : evalForm ι (0 : BinaryForm K 3) x z = 0 := by simp [evalForm]
    simp only [equation, hz, zero_mul, add_zero, sub_eq_zero, hc]
    simpa [Set.toFinset_ofPred, Nat.card_eq_fintype_card, Fintype.card_subtype] using
      (quadraticChar_card_sqrts hL (evalForm ι f x z))
  simp only [pointCount, Nat.cast_add, Nat.cast_sum, hf, characterSum, Finset.sum_add_distrib]
  simp
  ring

theorem classCount_le_coefficients {K L : Type*} [Field K] [Fintype K] [Field L] [Fintype L]
    (ι : K →+* L) (a₁ a₂ : ℤ) : classCount ι a₁ a₂ ≤ Fintype.card K ^ 11 := by
  classical
  let e : Model K ≃ (BinaryForm K 3 × BinaryForm K 6) :=
    ⟨fun M => (M.h, M.f), fun s => ⟨s.1, s.2⟩, fun M => rfl, fun s => rfl⟩
  let : Finite (Model K) := Finite.of_equiv _ e.symm
  let : Finite (WeilModels ι a₁ a₂) := by unfold WeilModels; infer_instance
  calc
    _ ≤ Nat.card (WeilModels ι a₁ a₂) :=
      Nat.card_le_card_of_surjective _ (Quot.mk_surjective)
    _ ≤ Nat.card (Model K) := Nat.card_le_card_of_injective _ Subtype.val_injective
    _ = _ := by
      rw [Nat.card_congr e, Nat.card_prod, Nat.card_fun, Nat.card_fun]
      simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
      ring

/-- Completing the square supplies a smooth normalized representative. -/
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ M : Model (ZMod p), IsSmooth M →
    ∃ f : BinaryForm (ZMod p) 6,
      IsSmooth (⟨0, f⟩ : Model (ZMod p)) ∧ Isomorphic M ⟨0, f⟩

/-- Coordinate isomorphisms preserve the rational points over every finite extension. -/
def H2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] {L : Type} [Field L] [Fintype L]
    (ι : ZMod p →+* L) (M N : Model (ZMod p)), Isomorphic M N →
      pointCount (RingHom.id (ZMod p)) M = pointCount (RingHom.id (ZMod p)) N ∧
      pointCount ι M = pointCount ι N

/-- Local orbit estimate. The six geometric branch points bound the projective
stabilizer by 120; each scalar matrix has at most two admissible lifts. -/
def H3 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] {L : Type} [Field L] [Fintype L]
    (ι : ZMod p →+* L), Fintype.card L = p ^ 2 → p ≠ 2 →
    ∀ (a₁ a₂ : ℤ),
    let C := Quot fun M N : WeilModels ι a₁ a₂ => Isomorphic M.val N.val
    let reps := fun (c : C) => {f : BinaryForm (ZMod p) 6 // ∃ h :
      IsSmooth (⟨0, f⟩ : Model (ZMod p)) ∧ HasWeilCoefficients ι a₁ a₂ ⟨0, f⟩,
      Quot.mk _ (⟨⟨0, f⟩, h⟩ : WeilModels ι a₁ a₂) = c}
    ∀ c : C,
      (p ^ 2 - 1) * (p ^ 2 - p) ≤ 240 * Nat.card (reps c)

theorem sum_bound {K L : Type*} [Field K] [Fintype K] [Field L] [Fintype L]
    (ι : K →+* L) (a₁ a₂ : ℤ) (n : ℕ)
    :
    let C := Quot fun M N : WeilModels ι a₁ a₂ => Isomorphic M.val N.val
    let reps := fun (c : C) => {f : BinaryForm K 6 // ∃ h :
      IsSmooth (⟨0, f⟩ : Model K) ∧ HasWeilCoefficients ι a₁ a₂ ⟨0, f⟩,
      Quot.mk _ (⟨⟨0, f⟩, h⟩ : WeilModels ι a₁ a₂) = c}
    (∀ c : C, n ≤ 240 * Nat.card (reps c)) →
    classCount ι a₁ a₂ * n ≤ 240 * Fintype.card K ^ 7 := by
  classical
  let C := Quot fun M N : WeilModels ι a₁ a₂ => Isomorphic M.val N.val
  let reps := fun (c : C) => {f : BinaryForm K 6 // ∃ h :
    IsSmooth (⟨0, f⟩ : Model K) ∧ HasWeilCoefficients ι a₁ a₂ ⟨0, f⟩,
    Quot.mk _ (⟨⟨0, f⟩, h⟩ : WeilModels ι a₁ a₂) = c}
  change (∀ c : C, n ≤ 240 * Nat.card (reps c)) → _
  intro h
  let e : Model K ≃ (BinaryForm K 3 × BinaryForm K 6) :=
    ⟨fun M => (M.h, M.f), fun s => ⟨s.1, s.2⟩, fun M => rfl, fun s => rfl⟩
  let : Finite (Model K) := Finite.of_equiv _ e.symm
  let : Finite (WeilModels ι a₁ a₂) := by unfold WeilModels; infer_instance
  let : Fintype (C) := Fintype.ofFinite _
  let : ∀ c : C, Finite (reps c) := by
    intro c; dsimp only [reps]; infer_instance
  let forget : (Σ c : C, reps c) → BinaryForm K 6 :=
    fun s => s.2.val
  have inj : Function.Injective forget := by
    rintro ⟨c, ⟨f, hf⟩⟩ ⟨d, ⟨g, hg⟩⟩ he
    change f = g at he
    subst g
    obtain ⟨h₁, rfl⟩ := hf
    obtain ⟨h₂, rfl⟩ := hg
    rfl
  calc
    _ = ∑ _c : C, n := by simp [classCount, Nat.card_eq_fintype_card, C]
    _ ≤ ∑ c : C, 240 * Nat.card (reps c) :=
      Finset.sum_le_sum fun c _ => h c
    _ = 240 * Nat.card (Σ c : C, reps c) := by
      rw [Nat.card_sigma, Finset.mul_sum]
    _ ≤ 240 * Nat.card (BinaryForm K 6) :=
      Nat.mul_le_mul_left _ (Nat.card_le_card_of_injective forget inj)
    _ = _ := by simp [BinaryForm, Nat.card_eq_fintype_card]

private theorem small : H1 → H2 → H3 → type_of% @OMA.S_mo_512692.main.{0} := by
  intro normalize isoCount orbit p hp L _ _ ι hcard
  classical
  let : CharP L p := charP_of_injective_ringHom ι.injective p
  constructor
  · intro hodd t M smooth
    have hbase : ringChar (ZMod p) ≠ 2 := by rwa [ringChar.eq (ZMod p) p]
    have hext : ringChar L ≠ 2 := by rwa [ringChar.eq L p]
    have criterion (f : BinaryForm (ZMod p) 6) (hi : Isomorphic M ⟨0, f⟩) :
        HasWeilCoefficients ι 0 (2 * (p : ℤ) - t ^ 2) M ↔
          characterSum (RingHom.id (ZMod p)) f = 0 ∧ characterSum ι f = 4 * (p : ℤ) - 2 * t ^ 2 := by
      dsimp only [HasWeilCoefficients]
      rw [(isoCount p ι M _ hi).1, (isoCount p ι M _ hi).2,
        pointCount_eq_characterSum _ hbase, pointCount_eq_characterSum _ hext, hcard, ZMod.card]
      push_cast
      constructor <;> rintro ⟨h, j⟩ <;> constructor <;> linarith
    constructor
    · intro hw
      obtain ⟨f, hs, hi⟩ := normalize p hodd M smooth
      exact ⟨f, hs, hi, (criterion f hi).mp hw⟩
    · rintro ⟨f, _, hi, h, h'⟩
      exact (criterion f hi).mpr ⟨h, h'⟩
  · intro a₁ a₂ _
    exact ⟨by simpa using classCount_le_coefficients ι a₁ a₂,
      fun ho => by simpa using sum_bound ι a₁ a₂ _ (orbit p ι hcard ho a₁ a₂)⟩

private theorem pointCount_equiv {K L L' : Type*} [Field K] [Field L] [Fintype L]
    [Field L'] [Fintype L'] (ι : K →+* L) (e : L ≃+* L') (M : Model K) :
    pointCount (e.toRingHom.comp ι) M = pointCount ι M := by
  classical
  have heval {d : ℕ} (f : BinaryForm K d) (x z : L) :
      evalForm (e.toRingHom.comp ι) f (e x) (e z) = e (evalForm ι f x z) := by
    simp [evalForm]
  have hEq (x z y : L) : equation (e.toRingHom.comp ι) M (e x) (e z) (e y) =
      e (equation ι M x z y) := by
    unfold equation
    rw [heval, heval, map_sub, map_add, map_mul, map_pow]
  have hf (x z : L) :
      Nat.card {y : L' // equation (e.toRingHom.comp ι) M (e x) (e z) y = 0} =
      Nat.card {y : L // equation ι M x z y = 0} := by
    symm
    apply Nat.card_congr
    apply e.toEquiv.subtypeEquiv
    intro y
    change equation ι M x z y = 0 ↔ equation (e.toRingHom.comp ι) M (e x) (e z) (e y) = 0
    rw [hEq]
    simp
  unfold pointCount
  congr 1
  · symm
    apply Fintype.sum_equiv e.toEquiv
    intro x
    simpa using (hf x 1).symm
  · simpa using hf 1 0

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_512692.main := by
  intro normalize isoCount orbit p hp L _ _ ι hcard
  classical
  let E := Shrink.{0} L
  let h : L ≃+* E := (Shrink.ringEquiv.{0} L).symm
  let : Fintype E := Fintype.ofEquiv L h.toEquiv
  let ρ := h.toRingHom.comp ι
  have he : Fintype.card E = p ^ 2 := (Fintype.card_congr h.toEquiv.symm).trans hcard
  have counts (M : Model (ZMod p)) : pointCount ρ M = pointCount ι M :=
    pointCount_equiv ι h M
  have coeff (a b : ℤ) (M : Model (ZMod p)) :
      HasWeilCoefficients ρ a b M = HasWeilCoefficients ι a b M := by
    simp only [HasWeilCoefficients, counts]
  have cc (a b : ℤ) : classCount ρ a b = classCount ι a b := by
    let total (P : Model (ZMod p) → Prop) :=
      Nat.card (Quot fun M N : {M : Model (ZMod p) // IsSmooth M ∧ P M} => Isomorphic M.val N.val)
    exact congrArg total (funext (coeff a b))
  obtain ⟨hclass, hbound⟩ := small normalize isoCount orbit ρ he
  constructor
  · intro ho t M hs
    have hcL : CharP L p := charP_of_injective_ringHom ι.injective p
    have hcE : CharP E p := charP_of_injective_ringHom ρ.injective p
    have sums (f : BinaryForm (ZMod p) 6) : characterSum ρ f = characterSum ι f := by
      have h₁ := pointCount_eq_characterSum ρ (show ringChar E ≠ 2 by rwa [ringChar.eq E p]) f
      have h₂ := pointCount_eq_characterSum ι (show ringChar L ≠ 2 by rwa [ringChar.eq L p]) f
      rw [counts, he] at h₁
      rw [hcard] at h₂
      linarith
    simpa only [coeff, sums] using hclass ho t M hs
  · intro a b inhabit
    have inhabitedSmall : Nonempty (WeilModels ρ a b) := by
      obtain ⟨M, hs, hc⟩ := inhabit
      exact ⟨M, hs, (coeff a b M).symm ▸ hc⟩
    simpa only [cc] using hbound a b inhabitedSmall

end OMA.R_mo_512692_R1
