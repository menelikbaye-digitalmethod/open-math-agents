import OMAStatements.S_oeis_a331548

namespace OeisA331548Proof

open OMA.S_oeis_a331548
open Polynomial

/-- The Chinese remainder isomorphism at one finite level. -/
private def crtAt (r : ℕ) : ZMod (15 ^ r) ≃+* ZMod (3 ^ r) × ZMod (5 ^ r) :=
  (ZMod.ringEquivCongr (mul_pow 3 5 r)).trans
    (ZMod.chineseRemainder ((show Nat.Coprime 3 5 by decide).pow_left r |>.pow_right r))

/-- CRT commutes with reductions since the two maps agree on integer casts. -/
private theorem crt_reduction {r s : ℕ} (h : r ≤ s) (x : ZMod (15 ^ s)) :
    crtAt r (reduction 15 h x) =
      (reduction 3 h (crtAt s x).1, reduction 5 h (crtAt s x).2) := by
  let f := (crtAt r).toRingHom.comp (reduction 15 h)
  let g := ((reduction 3 h).comp (RingHom.fst _ _)).prod
    ((reduction 5 h).comp (RingHom.snd _ _))
  exact DFunLike.congr_fun (RingHom.ext_zmod f (g.comp (crtAt s).toRingHom)) x

private theorem lowerPowers :
    (3 : ZMod 5) ^ 2 ≠ 3 ∧ (3 : ZMod 5) ^ 3 ≠ 3 ∧ (3 : ZMod 5) ^ 4 ≠ 3 := by
  decide

private theorem modFive_not_negative : (3 : ZMod 5) ≠ -3 := by decide

private theorem threeResidues_injective :
    Function.Injective (fun i : Fin 3 => (![0, 1, -1] : Fin 3 → ZMod 3) i) := by
  decide

section

variable [Fact (Nat.Prime 3)]

private noncomputable def choiceAtThree (i : Fin 3) : ℤ_[3] := ![0, 1, -1] i

private theorem choice_pow (i : Fin 3) : choiceAtThree i ^ 5 = choiceAtThree i := by
  fin_cases i <;> simp [choiceAtThree, (by decide : Odd 5)]

private theorem choice_residue_injective :
    Function.Injective (fun i => PadicInt.toZModPow (p := 3) 1 (choiceAtThree i)) := by
  have reduce (i : Fin 3) :
      PadicInt.toZModPow (p := 3) 1 (choiceAtThree i) =
        (![0, 1, -1] : Fin 3 → ZMod 3) i := by
    fin_cases i <;> simp [choiceAtThree]
  intro i j h
  apply threeResidues_injective
  simpa only [reduce] using h

end

variable [Fact (Nat.Prime 5)]

/-- Lift the simple root 3 of X² + 1 modulo 5. -/
private theorem squareRoot : ∃ b : ℤ_[5],
    b ^ 2 = -1 ∧ PadicInt.toZModPow (p := 5) 1 b = 3 := by
  let f : Polynomial ℤ_[5] := X ^ 2 + 1
  have eval_f (x : ℤ_[5]) : f.aeval x = x ^ 2 + 1 := by simp [f]
  have eval_derivative (x : ℤ_[5]) : f.derivative.aeval x = 2 * x := by
    simp [f, one_add_one_eq_two]
  have h10 : ‖(10 : ℤ_[5])‖ < 1 :=
    (PadicInt.norm_natCast_lt_one_iff (p := 5) (n := 10)).2 (by decide)
  have h6 : ‖(6 : ℤ_[5])‖ = 1 :=
    (PadicInt.norm_natCast_eq_one_iff (p := 5) (n := 6)).2 (by decide)
  have hderiv : ‖f.derivative.aeval (3 : ℤ_[5])‖ = 1 := by
    rw [eval_derivative, show (2 : ℤ_[5]) * 3 = 6 by ring, h6]
  have hnorm : ‖f.aeval (3 : ℤ_[5])‖ < ‖f.derivative.aeval (3 : ℤ_[5])‖ ^ 2 := by
    rw [eval_f, show (3 : ℤ_[5]) ^ 2 + 1 = 10 by ring, hderiv, one_pow]
    exact h10
  obtain ⟨b, hb, hclose, _, _⟩ := hensels_lemma hnorm
  rw [eval_f] at hb
  rw [hderiv] at hclose
  obtain ⟨c, hc⟩ := (PadicInt.norm_lt_one_iff_dvd _).1 hclose
  let red := PadicInt.toZModPow (p := 5) 1
  have h5 : red ((5 : ℕ) : ℤ_[5]) = 0 := by
    rw [map_natCast]
    exact ZMod.natCast_self 5
  have hz : red (b - 3) = 0 := by rw [hc, map_mul, h5, zero_mul]
  rw [map_sub, sub_eq_zero, map_ofNat] at hz
  exact ⟨b, eq_neg_of_add_eq_zero_left hb, hz⟩

variable [Fact (Nat.Prime 3)]

private noncomputable def pairAt (r : ℕ) : ℤ_[3] × ℤ_[5] →+* ZMod (15 ^ r) :=
  (crtAt r).symm.toRingHom.comp
    (((PadicInt.toZModPow r).comp (RingHom.fst _ _)).prod
      ((PadicInt.toZModPow r).comp (RingHom.snd _ _)))

private theorem crt_pairAt (r : ℕ) (a : ℤ_[3]) (b : ℤ_[5]) :
    crtAt r (pairAt r (a, b)) = (PadicInt.toZModPow r a, PadicInt.toZModPow r b) := by
  exact (crtAt r).apply_symm_apply _

/-- Combine 3-adic and 5-adic integers at all compatible CRT levels. -/
private noncomputable def combine : ℤ_[3] × ℤ_[5] →+* adicIntegers 15 where
  toFun x := ⟨fun r => pairAt r x, by
    rcases x with ⟨a, b⟩
    intro r s h
    change reduction 15 h (pairAt s (a, b)) = pairAt r (a, b)
    apply (crtAt r).injective
    rw [crt_reduction, crt_pairAt, crt_pairAt]
    exact Prod.ext
      (DFunLike.congr_fun (PadicInt.zmod_cast_comp_toZModPow r s h) a)
      (DFunLike.congr_fun (PadicInt.zmod_cast_comp_toZModPow r s h) b)⟩
  map_zero' := Subtype.ext (funext fun r => (pairAt r).map_zero)
  map_one' := Subtype.ext (funext fun r => (pairAt r).map_one)
  map_add' := fun x y => Subtype.ext (funext fun r => (pairAt r).map_add x y)
  map_mul' := fun x y => Subtype.ext (funext fun r => (pairAt r).map_mul x y)

private def residue (p r : ℕ) : adicIntegers p →+* ZMod (p ^ r) :=
  (Pi.evalRingHom _ r).comp (adicIntegers p).subtype

private def modThree : adicIntegers 15 →+* ZMod (3 ^ 1) :=
  (RingHom.fst _ _).comp ((crtAt 1).toRingHom.comp (residue 15 1))

private def modFive : adicIntegers 15 →+* ZMod (5 ^ 1) :=
  (RingHom.snd _ _).comp ((crtAt 1).toRingHom.comp (residue 15 1))

private theorem modThree_combine (a : ℤ_[3]) (b : ℤ_[5]) :
    modThree (combine (a, b)) = PadicInt.toZModPow 1 a :=
  congrArg Prod.fst (crt_pairAt 1 a b)

private theorem modFive_combine (a : ℤ_[3]) (b : ℤ_[5]) :
    modFive (combine (a, b)) = PadicInt.toZModPow 1 b :=
  congrArg Prod.snd (crt_pairAt 1 a b)

private theorem qualifies_combine (a : ℤ_[3]) (ha : a ^ 5 = a) (b : ℤ_[5])
    (hb : b ^ 2 = -1) (hres : PadicInt.toZModPow (p := 5) 1 b = 3) :
    Qualifies (combine (a, b)) := by
  have hb5 : b ^ 5 = b := by
    calc
      b ^ 5 = (b ^ 2) ^ 2 * b := by ring
      _ = b := by rw [hb]; ring
  have hres' : modFive (combine (a, b)) = 3 := (modFive_combine a b).trans hres
  have fifth : combine (a, b) ^ 5 = combine (a, b) := by
    rw [← map_pow]
    exact congrArg (fun x => combine x) (Prod.ext ha hb5)
  have reflect (j : ℕ) (h : combine (a, b) ^ j = combine (a, b)) : (3 : ZMod 5) ^ j = 3 := by
    have heq := congrArg (fun x => modFive x) h
    rwa [map_pow, hres'] at heq
  exact ⟨fifth, lowerPowers.1 ∘ reflect 2, lowerPowers.2.1 ∘ reflect 3,
    lowerPowers.2.2 ∘ reflect 4⟩

private theorem three_classes (b : ℤ_[5]) (hb : b ^ 2 = -1)
    (hres : PadicInt.toZModPow (p := 5) 1 b = 3) :
    3 ≤ ENat.card (Quotient (signSetoid 15)) := by
  let witness (i : Fin 3) : {x : adicIntegers 15 // Qualifies x} :=
    ⟨combine (choiceAtThree i, b), qualifies_combine _ (choice_pow i) b hb hres⟩
  let f (i : Fin 3) : Quotient (signSetoid 15) := Quotient.mk _ (witness i)
  have hf : Function.Injective f := by
    intro i j h
    have hsign := Quotient.exact h
    change combine (choiceAtThree i, b) = combine (choiceAtThree j, b) ∨
      combine (choiceAtThree i, b) = -combine (choiceAtThree j, b) at hsign
    rcases hsign with heq | hneg
    · apply choice_residue_injective
      have heq3 := congrArg (fun x => modThree x) heq
      simpa only [modThree_combine] using heq3
    · have hneg5 := congrArg (fun x => modFive x) hneg
      rw [map_neg, modFive_combine, modFive_combine, hres] at hneg5
      exact False.elim (modFive_not_negative hneg5)
  simpa using ENat.card_le_card_of_injective hf

end OeisA331548Proof

open OMA.S_oeis_a331548 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a331548.main) := by
  intro conjecture
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨b, hb, hres⟩ := OeisA331548Proof.squareRoot
  have h := OeisA331548Proof.three_classes b hb hres
  have count : primeCount 15 = 1 := by
    rw [primeCount, show (15 : ℕ) = 3 * 5 by decide,
      Nat.primeFactors_mul (by decide) (by decide),
      (by decide : Nat.Prime 3).primeFactors, (by decide : Nat.Prime 5).primeFactors]
    decide
  rw [(conjecture 15 (by decide)).2, count] at h
  exact (by decide : ¬ ((3 : ℕ∞) ≤ 1)) h
