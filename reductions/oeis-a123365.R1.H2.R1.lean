import OMAReductions.R_oeis_a123365_R1

namespace OMA.R_oeis_a123365_R1_H2_R1

open OMA.S_oeis_a123365 OMA.R_oeis_a123365_R1

def H1 : Prop := ∀ p b : ℕ, p.Prime → p % 3 = 1 → 1 < b → Odd b →
  (∀ q : ℕ, q.Prime → q ∣ b → q % 3 = 2 ∧ q ^ 2 ∣ b ∧ p < 2 * q) →
  b.primeFactors.card = 2 → (p + 2) * cubes b ≠ p * b + 2

def H2 : Prop := ∀ p b : ℕ, p.Prime → p % 3 = 1 → 1 < b → Odd b →
  (∀ q : ℕ, q.Prime → q ∣ b → q % 3 = 2 ∧ q ^ 2 ∣ b ∧ p < 2 * q) →
  3 ≤ b.primeFactors.card → (p + 2) * cubes b ≠ p * b + 2

theorem oddCubes (b : ℕ) (odd : Odd b) : Odd (cubes b) := by
  classical
  obtain ⟨half, form⟩ := odd
  let : NeZero b := ⟨by omega⟩
  let carrier := Set.range (fun x : ZMod b => x ^ 3)
  let : Fintype carrier := Fintype.ofFinite _
  let flip : Function.End carrier := fun elt => ⟨-elt.val, by
    obtain ⟨root, hroot⟩ := elt.property
    exact ⟨-root, by rw [← hroot]; ring⟩⟩
  have invol : flip ^ (2 : ℕ) ^ (1 : ℕ) = 1 := by
    funext elt
    apply Subtype.ext
    change -(-elt.val) = elt.val
    exact neg_neg _
  let origin : carrier := ⟨0, 0, by simp⟩
  have fixed : Nat.card (Function.fixedPoints flip) = 1 := by
    apply Nat.card_eq_one_iff_exists.mpr
    refine ⟨⟨origin, ?_⟩, ?_⟩
    · apply Subtype.ext
      exact neg_zero
    · rintro ⟨elt, heq⟩
      apply Subtype.ext
      apply Subtype.ext
      change elt.val = 0
      have same : -elt.val = elt.val := congrArg Subtype.val heq
      by_contra nonzero
      let : NeZero elt.val := ⟨nonzero⟩
      have vals := ZMod.val_neg_of_ne_zero elt.val
      rw [same] at vals
      have small := ZMod.val_lt elt.val
      omega
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  have congr := Equiv.Perm.card_fixedPoints_modEq (p := 2) (n := 1) (f := flip) invol
  have congr' : Nat.card carrier ≡ Nat.card (Function.fixedPoints flip) [MOD 2] := by
    simpa only [Nat.card_eq_fintype_card] using congr
  rw [fixed] at congr'
  exact Nat.odd_iff.mpr congr'

theorem powerBounds (q e : ℕ) (prime : q.Prime) (residue : q % 3 = 2) (positive : 1 ≤ e) :
    q ^ (e - 1) * (q - 1) + 1 ≤ cubes (q ^ e) ∧
    (2 ≤ e → cubes (q ^ e) ≤ q ^ (e - 1) * (q - 1) + q ^ (e - 2)) := by
  classical
  let : NeZero (q ^ e) := ⟨pow_ne_zero _ prime.ne_zero⟩
  let : Fact (1 < q ^ e) := ⟨one_lt_pow' prime.one_lt (by omega)⟩
  have cardUnits : Nat.card (ZMod (q ^ e))ˣ = q ^ (e - 1) * (q - 1) := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime_pow prime positive]
  have copQ : q.Coprime 3 := (Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)).symm
  have copPred : (q - 1).Coprime 3 := (Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)).symm
  have cop : (Nat.card (ZMod (q ^ e))ˣ).Coprime 3 := by
    rw [cardUnits]
    exact (copQ.pow_left _).mul_left copPred
  have cover : Set.range (fun u : (ZMod (q ^ e))ˣ => u ^ 3) = Set.univ :=
    Set.range_eq_univ.mpr (powCoprime cop).surjective
  let nonunits := {y : ZMod (q ^ e) | ∃ x : ZMod (q ^ e), ¬ IsUnit x ∧ x ^ 3 = y}
  have inhabited : Nonempty nonunits := ⟨⟨0, 0, not_isUnit_zero, by simp⟩⟩
  have lower : 0 < Nat.card nonunits := Nat.card_pos_iff.mpr ⟨inhabited, inferInstance⟩
  have sum : cubes (q ^ e) = q ^ (e - 1) * (q - 1) + Nat.card nonunits := by
    rw [L4_cubes_decomp, cover, Nat.card_univ, cardUnits]
  rw [sum]
  exact ⟨by omega, fun he => Nat.add_le_add_left (L7_nonunitCubes_pow q e prime he) _⟩

private theorem primeCount (q : ℕ) (prime : q.Prime) (residue : q % 3 = 2) : cubes q = q := by
  have low := (powerBounds q 1 prime residue (by decide)).1
  simp only [pow_one, Nat.sub_self, pow_zero, one_mul] at low
  have high := L2_cubes_le q prime.pos
  omega

private theorem deficit (p b : ℕ) (pos : 0 < b) (eqn : (p + 2) * cubes b = p * b + 2) :
    (p + 2) * (b - cubes b) + 2 = 2 * b := by
  have bound := L2_cubes_le b pos
  zify [bound] at eqn ⊢
  nlinarith only [eqn]

private theorem density (p q d m : ℕ) (prime : q.Prime) (residue : q % 3 = 2) (pos : 0 < m)
    (cop : (q ^ (d + 2)).Coprime m)
    (eqn : (p + 2) * cubes (q ^ (d + 2) * m) = p * (q ^ (d + 2) * m) + 2) :
    (p + 2) * (q - 1) < 2 * q ^ 2 := by
  by_contra! hlarge
  have coef : (p + 2) * (q * (q - 1) + 1) ≤ p * q ^ 2 := by
    zify [prime.pos] at hlarge ⊢
    nlinarith only [hlarge]
  have bound := (powerBounds q (d + 2) prime residue (by omega)).2 (by omega)
  rw [show d + 2 - 1 = d + 1 by omega, show d + 2 - 2 = d by omega, pow_succ] at bound
  have whole : cubes (q ^ (d + 2) * m) ≤ (q ^ d * q * (q - 1) + q ^ d) * m := by
    rw [L3_cubes_mul _ _ cop]
    exact Nat.mul_le_mul bound (L2_cubes_le m pos)
  have impossible : (p + 2) * cubes (q ^ (d + 2) * m) ≤ p * (q ^ (d + 2) * m) := calc
    _ ≤ (p + 2) * ((q ^ d * q * (q - 1) + q ^ d) * m) := Nat.mul_le_mul_left _ whole
    _ = ((p + 2) * (q * (q - 1) + 1)) * (q ^ d * m) := by ring
    _ ≤ (p * q ^ 2) * (q ^ d * m) := Nat.mul_le_mul_right _ coef
    _ = p * (q ^ (d + 2) * m) := by rw [pow_add]; ring
  omega

private theorem firstPowerImpossible (p q m : ℕ) (hp : p.Prime) (hp3 : p % 3 = 1)
    (hq : q.Prime) (hq3 : q % 3 = 2) (cop : q.Coprime m) (missing : ¬ q ∣ m) :
    (p + 2) * cubes (q * m) ≠ p * (q * m) + 2 := by
  intro eqn
  rw [L3_cubes_mul _ _ cop, primeCount _ hq hq3] at eqn
  have divLeft : q ∣ (p + 2) * (q * cubes m) := dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have divRight : q ∣ p * (q * m) := dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  rw [eqn] at divLeft
  have two : q ∣ 2 := (Nat.dvd_add_right divRight).mp divLeft
  have eqTwo : q = 2 := ((Nat.dvd_prime Nat.prime_two).mp two).resolve_left hq.ne_one
  subst q
  have seven := prime_ge_seven _ hp hp3
  obtain ⟨pk, hpform⟩ := hp.odd_of_ne_two (by omega)
  have odd : Odd m := Nat.odd_iff.mpr (by omega)
  obtain ⟨ck, hcform⟩ := oddCubes m odd
  obtain ⟨mk, hmform⟩ := odd
  rw [hpform, hcform, hmform] at eqn
  ring_nf at eqn
  omega

theorem restrictions (p b : ℕ) (hp : p.Prime) (hp3 : p % 3 = 1) (hb : 1 < b)
    (labels : ∀ q, q.Prime → q ∣ b → q % 3 = 2) (eqn : (p + 2) * cubes b = p * b + 2)
    (q : ℕ) (prime : q.Prime) (divisor : q ∣ b) : q ^ 2 ∣ b ∧ p < 2 * q := by
  obtain ⟨e, m, positive, missing, form, cop⟩ := split_pow q b prime (by omega) divisor
  have residue := labels q prime divisor
  rw [form] at eqn ⊢
  by_cases first : e = 1
  · subst e
    simp only [pow_one] at eqn cop
    exact (firstPowerImpossible _ _ _ hp hp3 prime residue cop missing eqn).elim
  obtain ⟨d, rfl⟩ : ∃ d, e = d + 2 := ⟨e - 2, by omega⟩
  have mpos : 0 < m := by
    by_contra! hz
    simp [show m = 0 by omega] at form
    omega
  have bound := density _ _ _ _ prime residue mpos cop eqn
  have seven := prime_ge_seven _ hp hp3
  have three : 3 ≤ q := by
    have lower := prime.two_le
    by_contra! ht
    have small : q = 2 := by omega
    rw [small] at bound
    omega
  refine ⟨⟨q ^ d * m, by rw [pow_add]; ring⟩, ?_⟩
  by_contra! high
  obtain ⟨pk, hpform⟩ := hp.odd_of_ne_two (by omega)
  have grow : 2 * q + 3 ≤ p + 2 := by omega
  have step := Nat.mul_le_mul_right (q - 1) grow
  have edge : 2 * q ^ 2 ≤ (2 * q + 3) * (q - 1) := by
    zify [prime.pos] at three ⊢
    nlinarith only [three]
  omega

theorem notPrimePower (p b : ℕ) (hp : p.Prime) (hp3 : p % 3 = 1) (hb : 1 < b)
    (labels : ∀ q, q.Prime → q ∣ b → q % 3 = 2) (eqn : (p + 2) * cubes b = p * b + 2) :
    ¬ IsPrimePow b := by
  intro power
  obtain ⟨q, e, prime, positive, rfl⟩ := (isPrimePow_nat_iff b).mp power
  have divisor : q ∣ q ^ e := dvd_pow_self _ (by omega)
  have residue := labels q prime divisor
  have cap := (restrictions p _ hp hp3 hb labels eqn q prime divisor).2
  have low := (powerBounds _ _ prime residue positive).1
  let missing := q ^ e - cubes (q ^ e)
  have base : q ^ e = q ^ (e - 1) * q := by
    calc q ^ e = q ^ ((e - 1) + 1) := congrArg (q ^ ·) (by omega)
         _ = _ := pow_succ _ _
  have fill : q ^ (e - 1) * (q - 1) + q ^ (e - 1) = q ^ e := by
    rw [base, ← Nat.mul_succ, show (q - 1).succ = q by have := prime.pos; omega]
  have upper : missing + 1 ≤ q ^ (e - 1) := by
    have whole := L2_cubes_le (q ^ e) (by omega)
    dsimp only [missing]
    omega
  have mult : q * missing + q ≤ q ^ e := by
    have bound := Nat.mul_le_mul_left q upper
    rwa [Nat.mul_add, Nat.mul_one, mul_comm q (q ^ (e - 1)), ← base] at bound
  have bal : (p + 2) * missing + 2 = 2 * q ^ e := deficit _ _ (by omega) eqn
  have floor : 2 * q < p + 2 := by
    by_contra! zero
    have step := Nat.mul_le_mul_right missing zero
    have two := prime.two_le
    nlinarith only [mult, bal, step, two]
  omega

theorem main : H1 → H2 → OMA.R_oeis_a123365_R1.H2 := by
  intro two many p b hp hp3 hb labels eqn
  have factor := restrictions p b hp hp3 hb labels eqn
  have odd : Odd b := by
    have seven := prime_ge_seven _ hp hp3
    by_contra hn
    have div : 2 ∣ b := by rw [Nat.odd_iff] at hn; omega
    have limit := (factor 2 Nat.prime_two div).2
    omega
  have remn : ∀ q : ℕ, q.Prime → q ∣ b → q % 3 = 2 ∧ q ^ 2 ∣ b ∧ p < 2 * q :=
    fun q hq hd => ⟨labels q hq hd, factor q hq hd⟩
  have nontriv := (Nat.not_isPrimePow_iff_nontrivial_of_two_le (by omega : 2 ≤ b)).mp
    (notPrimePower p b hp hp3 hb labels eqn)
  have count := Finset.one_lt_card_iff_nontrivial.mpr nontriv
  by_cases small : b.primeFactors.card = 2
  · exact two p b hp hp3 hb odd remn small eqn
  · exact many p b hp hp3 hb odd remn (by omega) eqn

end OMA.R_oeis_a123365_R1_H2_R1
