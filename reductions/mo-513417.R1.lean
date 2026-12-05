import OMAStatements.S_mo_513417
import Mathlib

/-!
The four components of a Promislow group-ring element give a Laurent determinant.
Integer displacement coordinates in an affine action encode half translations.

The normal-form argument and the affine generators are adapted from the upstream proof
`proofs/Kaplansky.promislow_group_is_torsionfree.lean`.
-/

namespace OMA.R_mo_513417_R1

open OMA.S_mo_513417
open PresentedGroup
open scoped BigOperators

/-- Move a power past a generator or its inverse when conjugation inverts the base. -/
private theorem commute_zpow {g h : Promislow} (hh : g * h * g⁻¹ = h⁻¹)
    (s : ℤˣ) (k : ℤ) : h ^ k * g ^ (s : ℤ) = g ^ (s : ℤ) * h ^ (-k) := by
  set x := g ^ (s : ℤ)
  have hx : x * h * x⁻¹ = h⁻¹ := by
    rcases Int.units_eq_one_or s with rfl | rfl
    · simpa [x] using hh
    · calc x * h * x⁻¹ = g⁻¹ * (g * h * g⁻¹)⁻¹ * g := by rw [hh, inv_inv]; simp [x]
        _ = h⁻¹ := by group
  rw [show h ^ k = (x * h * x⁻¹) ^ (-k) by rw [hx]; simp, conj_zpow, inv_mul_cancel_right]

/-- Every word in the presentation is a product of the three indicated powers. -/
private theorem normal_form (g : Promislow) :
    let a : Promislow := of (0 : Fin 2)
    let b : Promislow := of (1 : Fin 2)
    let z := a * b * a * b
    ∃ i j k : ℤ, g = a ^ i * b ^ j * z ^ k := by
  dsimp only
  let a : Promislow := of (0 : Fin 2)
  let b : Promislow := of (1 : Fin 2)
  let z := a * b * a * b
  have par (n : ℤ) : ∃ q : ℤ, n = 2 * q ∨ n = 2 * q + 1 := ⟨n / 2, by omega⟩
  have h1 : b⁻¹ * (a * a) * b = (a * a)⁻¹ ∧ a⁻¹ * (b * b) * a = (b * b)⁻¹ := by
    constructor <;> apply eq_inv_of_mul_eq_one_left <;>
      [have h := one_of_mem (rels := rels) (.inl rfl);
       have h := one_of_mem (rels := rels) (.inr rfl)] <;>
      simpa [a, b, of, pow_two, mul_assoc] using h
  have az : a * z * a⁻¹ = z⁻¹ :=
    calc a * z * a⁻¹ = b * (b⁻¹ * (a * a) * b) * a * b * a⁻¹ := by dsimp [z]; group
      _ = b⁻¹ * (a⁻¹ * (b * b) * a)⁻¹ * a⁻¹ * b * a⁻¹ := by rw [h1.1, h1.2, inv_inv]; group
      _ = z⁻¹ := by dsimp [z]; group
  have bz : b * z * b⁻¹ = z⁻¹ :=
    calc b * z * b⁻¹ = a⁻¹ * (a * z * a⁻¹)⁻¹ * a := by rw [az, inv_inv]; dsimp [z]; group
      _ = z⁻¹ := by group
  have hba (s : ℤˣ) : b * a ^ (s : ℤ) = a ^ ((-s : ℤˣ) : ℤ) * (b⁻¹ * z⁻¹) := by
    rw [show b⁻¹ * z⁻¹ = z * b⁻¹ by simpa using (commute_zpow bz (-1) 1).symm]
    rcases Int.units_eq_one_or s with rfl | rfl <;> simp [z]
    · group
    · rw [show b * a⁻¹ = b * (b⁻¹ * (a * a) * b) * a by rw [h1.1]; group]; group
  have hb2 (s : ℤˣ) (q : ℤ) : b ^ (2 * q) * a ^ (s : ℤ) = a ^ (s : ℤ) * b ^ (2 * -q) := by
    rw [zpow_mul, zpow_mul, zpow_two]
    have hc : a⁻¹ * (b * b) * (a⁻¹)⁻¹ = (b * b)⁻¹ := by simpa using h1.2
    simpa [inv_zpow, zpow_neg] using commute_zpow hc (-s) q
  obtain ⟨⟨L⟩⟩ := g
  change ∃ i j k : ℤ, mk rels (FreeGroup.mk L) = a ^ i * b ^ j * z ^ k
  induction L using List.reverseRecOn with
  | nil => exact ⟨0, 0, 0, by change mk rels 1 = 1; simp⟩
  | append_singleton tl hd ih =>
    obtain ⟨i, j, k, h⟩ := ih
    rw [← FreeGroup.mul_mk, map_mul, h]
    rcases hd with ⟨r, t⟩
    set s : ℤˣ := if t then 1 else -1
    rw [show mk rels (FreeGroup.mk [(r, t)]) = of r ^ (s : ℤ) by
      cases t <;> simp [s, of, FreeGroup.of, ← map_inv, FreeGroup.inv_mk, FreeGroup.invRev]]
    rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
    · change ∃ i' j' k' : ℤ, (a ^ i * b ^ j * z ^ k) * a ^ (s : ℤ) =
        a ^ i' * b ^ j' * z ^ k'
      rw [mul_assoc, commute_zpow az s, ← mul_assoc, mul_assoc (a ^ i)]
      obtain ⟨q, rfl | rfl⟩ := par j
      · exact ⟨i + s, 2 * -q, -k, by rw [hb2 s, zpow_add]; group⟩
      · exact ⟨i + (-s : ℤˣ), 2 * -q + -1, -1 + -k, by
          rw [zpow_add_one, mul_assoc (b ^ (2 * q)), hba s, ← mul_assoc (b ^ (2 * q)), hb2 (-s),
            zpow_add, zpow_add, zpow_add, zpow_neg_one]
          group⟩
    · change ∃ i' j' k' : ℤ, (a ^ i * b ^ j * z ^ k) * b ^ (s : ℤ) =
        a ^ i' * b ^ j' * z ^ k'
      exact ⟨i, j + s, -k, by
        rw [mul_assoc, commute_zpow bz s, ← mul_assoc, mul_assoc (a ^ i), ← zpow_add]⟩

/-- The diagonal sign actions compose according to the four coset labels. -/
private theorem sign_comp (i j : Fin 4) (x : Fin 3 → ℤ) :
    let D := fun (i : Fin 4) (x : Fin 3 → ℤ) (k : Fin 3) ↦
      if i = 0 ∨ i.val = k.val + 1 then x k else -x k
    D i (D j x) = D (i ^^^ j) x := by
  dsimp only
  funext k
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp (disch := decide)

set_option maxHeartbeats 800000 in
/-- The affine coordinates are faithful and have the indicated displacement parities. -/
private theorem affine_coordinates :
    let D := fun (i : Fin 4) (x : Fin 3 → ℤ) (k : Fin 3) ↦
      if i = 0 ∨ i.val = k.val + 1 then x k else -x k
    let B : Fin 4 → Fin 3 → ℤ := ![![0, 0, 0], ![1, 0, 0], ![0, 1, 1], ![1, 1, 1]]
    ∃ e : Promislow ↪ Fin 4 × (Fin 3 → ℤ),
      e 1 = (0, 0) ∧
      (∀ g h, e (g * h) = ((e g).1 ^^^ (e h).1, (e g).2 + D (e g).1 (e h).2)) ∧
      ∀ g k, (e g).2 k % 2 = B (e g).1 k := by
  dsimp only
  let V := ℤ × ℤ × ℤ
  let a : Promislow := of (0 : Fin 2)
  let b : Promislow := of (1 : Fin 2)
  let z := a * b * a * b
  let A : Equiv.Perm V :=
    ⟨fun p ↦ (p.1 + 1, -p.2.1, -p.2.2), fun p ↦ (p.1 - 1, -p.2.1, -p.2.2),
      fun _ ↦ by simp, fun _ ↦ by simp⟩
  let B : Equiv.Perm V :=
    ⟨fun p ↦ (-p.1, p.2.1 + 1, 1 - p.2.2), fun p ↦ (-p.1, p.2.1 - 1, 1 - p.2.2),
      fun _ ↦ by simp, fun _ ↦ by simp⟩
  let φ : Promislow →* Equiv.Perm V := toGroup (rels := rels) (f := ![A, B]) (by
    rintro _ (rfl | rfl) <;> ext ⟨u, v, t⟩ <;> simp [A, B, pow_two, Equiv.Perm.inv_def])
  have φa : φ a = A := toGroup.of _
  have φb : φ b = B := toGroup.of _
  let tr : V → Equiv.Perm V := fun d ↦ (AddAction.toPermHom V V).toMultiplicativeLeft (.ofAdd d)
  have hT (d p : V) : tr d p = (d.1 + p.1, d.2.1 + p.2.1, d.2.2 + p.2.2) := rfl
  have htr (d : V) (k : ℤ) : tr d ^ k = tr (k • d) := by
    change ((AddAction.toPermHom V V).toMultiplicativeLeft (.ofAdd d)) ^ k = _
    rw [← map_zpow, ← ofAdd_zsmul]
  obtain ⟨hx, hy, hz⟩ : φ (a * a) = tr (2, 0, 0) ∧
      φ (b * b) = tr (0, 2, 0) ∧ φ z = tr (0, 0, -2) := by
    refine ⟨?_, ?_, ?_⟩ <;> ext ⟨u, v, w⟩ <;> simp [z, φa, φb, A, B, hT] <;> omega
  have a_apply (x : V) : φ (of (0 : Fin 2)) x = (x.1 + 1, -x.2.1, -x.2.2) := by
    change φ a x = _
    rw [φa]
    rfl
  have b_apply (x : V) : φ (of (1 : Fin 2)) x = (-x.1, x.2.1 + 1, 1 - x.2.2) := by
    change φ b x = _
    rw [φb]
    rfl
  have a_even (p : ℤ) (x : V) :
      φ ((of (0 : Fin 2) : Promislow) ^ (2 * p)) x = (2 * p + x.1, x.2.1, x.2.2) := by
    have h : p • ((2, 0, 0) : V) = (2 * p, 0, 0) := by
      change (p * 2, p * 0, p * 0) = _
      simp [mul_comm]
    change φ (a ^ (2 * p)) x = _
    rw [zpow_mul, zpow_two, map_zpow, hx, htr, h, hT]
    simp
  have b_even (q : ℤ) (x : V) :
      φ ((of (1 : Fin 2) : Promislow) ^ (2 * q)) x = (x.1, 2 * q + x.2.1, x.2.2) := by
    have h : q • ((0, 2, 0) : V) = (0, 2 * q, 0) := by
      change (q * 0, q * 2, q * 0) = _
      simp [mul_comm]
    change φ (b ^ (2 * q)) x = _
    rw [zpow_mul, zpow_two, map_zpow, hy, htr, h, hT]
    simp
  have z_apply (k : ℤ) (x : V) :
      φ (((of (0 : Fin 2) : Promislow) * of (1 : Fin 2) * of (0 : Fin 2) *
        of (1 : Fin 2)) ^ k) x = (x.1, x.2.1, -2 * k + x.2.2) := by
    have h : k • ((0, 0, -2) : V) = (0, 0, -2 * k) := by
      change (k * 0, k * 0, k * (-2)) = _
      simp [mul_comm]
    change φ (z ^ k) x = _
    rw [map_zpow, hz, htr, h, hT]
    simp
  have par (n : ℤ) : ∃ q : ℤ, n = 2 * q ∨ n = 2 * q + 1 := ⟨n / 2, by omega⟩
  let J := fun (p : V) ↦ ![p.1, p.2.1, p.2.2]
  let D := fun (i : Fin 4) (x : Fin 3 → ℤ) (k : Fin 3) ↦
    if i = 0 ∨ i.val = k.val + 1 then x k else -x k
  let parity : Fin 4 → Fin 3 → ℤ := ![![0, 0, 0], ![1, 0, 0], ![0, 1, 1], ![1, 1, 1]]
  let shift := fun g : Promislow ↦ J (φ g 0)
  have forms (g : Promislow) : ∃ i : Fin 4,
      (∀ p, J (φ g p) = shift g + D i (J p)) ∧
      ∀ k, shift g k % 2 = parity i k := by
    obtain ⟨i, j, k, rfl⟩ := normal_form g
    obtain ⟨p, rfl | rfl⟩ := par i <;> obtain ⟨q, rfl | rfl⟩ := par j
    · refine ⟨0, ?_, ?_⟩
      all_goals first
        | (rintro ⟨u, v, w⟩; funext c; fin_cases c)
        | (intro c; fin_cases c)
      all_goals
        simp only [shift, map_mul, Equiv.Perm.mul_apply, a_even, b_even, z_apply]
        simp (disch := decide) [J, D, parity]
    · refine ⟨2, ?_, ?_⟩
      all_goals first
        | (rintro ⟨u, v, w⟩; funext c; fin_cases c)
        | (intro c; fin_cases c)
      all_goals
        simp only [shift, zpow_add_one, map_mul, Equiv.Perm.mul_apply, a_even, b_even, z_apply,
          b_apply]
        simp (disch := decide) [J, D, parity] <;> omega
    · refine ⟨1, ?_, ?_⟩
      all_goals first
        | (rintro ⟨u, v, w⟩; funext c; fin_cases c)
        | (intro c; fin_cases c)
      all_goals
        simp only [shift, zpow_add_one, map_mul, Equiv.Perm.mul_apply, a_even, b_even, z_apply,
          a_apply]
        simp (disch := decide) [J, D, parity] <;> omega
    · refine ⟨3, ?_, ?_⟩
      all_goals first
        | (rintro ⟨u, v, w⟩; funext c; fin_cases c)
        | (intro c; fin_cases c)
      all_goals
        simp only [shift, zpow_add_one, map_mul, Equiv.Perm.mul_apply, a_even, b_even, z_apply,
          a_apply, b_apply]
        simp (disch := decide) [J, D, parity] <;> omega
  choose label haction hpar using forms
  have hlabel : Function.Injective parity := by
    intro i j h
    have h₀ := congrFun h (0 : Fin 3)
    have h₁ := congrFun h (1 : Fin 3)
    fin_cases i <;> fin_cases j <;> simp [parity] at h₀ h₁ ⊢
  have hshift_one : shift 1 = 0 := by
    funext c
    fin_cases c <;> simp [shift, J]
  have hlabel_one : label 1 = 0 := by
    apply hlabel
    funext c
    rw [← hpar, hshift_one]
    fin_cases c <;> rfl
  have hzero (g : Promislow) (hg : shift g = 0) : g = 1 := by
    obtain ⟨i, j, k, rfl⟩ := normal_form g
    obtain ⟨p, rfl | rfl⟩ := par i <;> obtain ⟨q, rfl | rfl⟩ := par j
    all_goals
      have h₀ := congrFun hg (0 : Fin 3)
      have h₁ := congrFun hg (1 : Fin 3)
      have h₂ := congrFun hg (2 : Fin 3)
      simp only [shift, zpow_add_one, map_mul, Equiv.Perm.mul_apply, a_even, b_even, z_apply,
        a_apply, b_apply] at h₀ h₁ h₂
      simp [J] at h₀ h₁ h₂
    · have hp : p = 0 := by omega
      have hq : q = 0 := by omega
      have hk : k = 0 := by omega
      simp [hp, hq, hk]
    all_goals omega
  have hJ : Function.Injective J := by
    intro x y h
    have h₀ := congrFun h (0 : Fin 3)
    have h₁ := congrFun h (1 : Fin 3)
    have h₂ := congrFun h (2 : Fin 3)
    exact Prod.ext h₀ (Prod.ext h₁ h₂)
  have hinj : Function.Injective shift := by
    intro g h hgh
    have hpt : φ g 0 = φ h 0 := hJ hgh
    have hker : shift (g⁻¹ * h) = 0 := by
      change J (φ (g⁻¹ * h) 0) = 0
      rw [map_mul, Equiv.Perm.mul_apply, ← hpt, map_inv]
      change J ((φ g).symm (φ g 0)) = 0
      rw [Equiv.symm_apply_apply]
      funext c
      fin_cases c <;> rfl
    exact inv_mul_eq_one.mp (hzero _ hker)
  refine ⟨⟨fun g ↦ (label g, shift g), fun g h e ↦ hinj (congrArg Prod.snd e)⟩,
    Prod.ext hlabel_one hshift_one, ?_, hpar⟩
  intro g h
  have hsum : shift (g * h) = shift g + D (label g) (shift h) := by
    change J (φ (g * h) 0) = _
    rw [map_mul, Equiv.Perm.mul_apply, haction]
  refine Prod.ext ?_ hsum
  apply hlabel
  funext c
  change parity (label (g * h)) c = parity (label g ^^^ label h) c
  rw [← hpar, hsum]
  change ((shift g c) + D (label g) (shift h) c) % 2 =
    parity (label g ^^^ label h) c
  have hg := hpar g c
  have hh := hpar h c
  revert hg hh
  generalize label g = i
  generalize label h = j
  fin_cases i <;> fin_cases j <;> fin_cases c <;>
    simp (disch := decide) [D, parity] <;> omega

/-- Linear extension of the affine monomial matrices, with exact support count. -/
private theorem sparse_matrix_of_unit (u : (MonoidAlgebra (ZMod 2) Promislow)ˣ) :
    let R := AddMonoidAlgebra (ZMod 2) (Fin 3 → ℤ)
    let D := fun (i : Fin 4) (x : Fin 3 → ℤ) (k : Fin 3) ↦
      if i = 0 ∨ i.val = k.val + 1 then x k else -x k
    let B : Fin 4 → Fin 3 → ℤ := ![![0, 0, 0], ![1, 0, 0], ![0, 1, 1], ![1, 1, 1]]
    ∃ f : Fin 4 → R,
      (∀ i x, x ∈ (f i).coeff.support → ∀ k, x k % 2 = B i k) ∧
      (∑ i, (f i).coeff.support.card) = (u : MonoidAlgebra (ZMod 2) Promislow).coeff.support.card ∧
      IsUnit (Matrix.of (fun i j ↦ AddMonoidAlgebra.mapDomain (D i) (f (i ^^^ j)))).det := by
  dsimp only
  classical
  let R := AddMonoidAlgebra (ZMod 2) (Fin 3 → ℤ)
  let D := fun (i : Fin 4) (x : Fin 3 → ℤ) (k : Fin 3) ↦
    if i = 0 ∨ i.val = k.val + 1 then x k else -x k
  obtain ⟨e, he₁, heMul, hePar⟩ := affine_coordinates
  have xor_zero_left : ∀ j : Fin 4, 0 ^^^ j = j := by decide
  have xor_assoc : ∀ i j k : Fin 4, (i ^^^ j) ^^^ k = i ^^^ (j ^^^ k) := by decide
  have xor_comm : ∀ i j : Fin 4, i ^^^ j = j ^^^ i := by decide
  have xor_cancel : ∀ i j : Fin 4, (i ^^^ j) ^^^ j = i := by decide
  have hD_add (i : Fin 4) (x y : Fin 3 → ℤ) : D i (x + y) = D i x + D i y := by
    funext k
    by_cases h : i = 0 ∨ i.val = k.val + 1 <;> simp [D, h, add_comm]
  let ρ : Promislow →* Matrix (Fin 4) (Fin 4) R :=
    { toFun := fun g ↦ Matrix.of fun i j ↦
        if i = (e g).1 ^^^ j then AddMonoidAlgebra.single (D i (e g).2) 1 else 0
      map_one' := by
        apply Matrix.ext
        intro i j
        change (if i = (e 1).1 ^^^ j then AddMonoidAlgebra.single (D i (e 1).2) 1 else 0) = _
        rw [he₁, Matrix.one_apply]
        have hD₀ : D i 0 = 0 := by
          funext k
          simp [D]
        simp only [xor_zero_left, hD₀]
        split_ifs <;> rfl
      map_mul' := by
        intro g h
        apply Matrix.ext
        intro i j
        simp only [Matrix.mul_apply, Matrix.of_apply, heMul, xor_assoc]
        let c := (e h).1 ^^^ j
        change (if i = (e g).1 ^^^ c then
          AddMonoidAlgebra.single (D i ((e g).2 + D (e g).1 (e h).2)) 1 else 0) =
          ∑ l : Fin 4,
            (if i = (e g).1 ^^^ l then AddMonoidAlgebra.single (D i (e g).2) 1 else 0) *
            (if l = c then AddMonoidAlgebra.single (D l (e h).2) 1 else 0)
        rw [Finset.sum_eq_single c, if_pos rfl]
        · by_cases hi : i = (e g).1 ^^^ c
          · have hc : i ^^^ (e g).1 = c := by rw [hi, xor_comm (e g).1 c, xor_cancel]
            have hD : D i (D (e g).1 (e h).2) = D c (e h).2 := by
              simpa only [hc] using (sign_comp i (e g).1 (e h).2)
            simp only [if_pos hi, hD_add, hD, AddMonoidAlgebra.single_mul_single, mul_one]
          · simp only [if_neg hi, zero_mul]
        · intro l _ hl
          simp only [if_neg hl, mul_zero]
        · simp }
  let Φ : MonoidAlgebra (ZMod 2) Promislow →ₐ[ZMod 2] Matrix (Fin 4) (Fin 4) R :=
    MonoidAlgebra.lift _ _ _ ρ
  let coord := fun x : MonoidAlgebra (ZMod 2) Promislow ↦ Finsupp.mapDomain e x.coeff
  let f := fun (x : MonoidAlgebra (ZMod 2) Promislow) (i : Fin 4) ↦
    AddMonoidAlgebra.ofCoeff ((coord x).curry i)
  have fadd (x y : MonoidAlgebra (ZMod 2) Promislow) (i : Fin 4) :
      f (x + y) i = f x i + f y i := by
    ext v
    simp [f, coord, Finsupp.mapDomain_add]
  have fsingle (g : Promislow) (r : ZMod 2) (i : Fin 4) :
      f (MonoidAlgebra.single g r) i =
        if i = (e g).1 then AddMonoidAlgebra.single (e g).2 r else 0 := by
    apply AddMonoidAlgebra.coeff_injective
    by_cases hi : i = (e g).1 <;>
      simp [f, coord, MonoidAlgebra.coeff_single, hi, AddMonoidAlgebra.coeff_single]
  have hΦ (x : MonoidAlgebra (ZMod 2) Promislow) (i j : Fin 4) :
      Φ x i j = AddMonoidAlgebra.mapDomain (D i) (f x (i ^^^ j)) := by
    induction x using MonoidAlgebra.induction_linear with
    | zero =>
      have h0 : (0 : (Fin 4 × (Fin 3 → ℤ)) →₀ ZMod 2).curry = 0 := by
        ext i v
        simp
      simp [f, coord, h0]
    | add x y hx hy =>
      simp only [map_add, Matrix.add_apply, hx, hy, fadd, AddMonoidAlgebra.mapDomain_add]
    | single g r =>
      have hrow : i ^^^ j = (e g).1 ↔ i = (e g).1 ^^^ j := by
        constructor <;> intro h
        · rw [← h, xor_cancel]
        · rw [h, xor_cancel]
      rw [fsingle, if_congr hrow rfl rfl]
      by_cases hi : i = (e g).1 ^^^ j
      · simp [Φ, ρ, hi, MonoidAlgebra.lift_single, Matrix.smul_apply,
          AddMonoidAlgebra.mapDomain_single]
        rw [AddMonoidAlgebra.smul_single', mul_one]
      · simp [Φ, ρ, hi, MonoidAlgebra.lift_single, Matrix.smul_apply]
  refine ⟨f u, ?_, ?_, ?_⟩
  · intro i x hx k
    have hm : (i, x) ∈ (coord u).support := by
      simpa only [Finsupp.mem_support_iff, f, AddMonoidAlgebra.coeff_ofCoeff, Finsupp.curry_apply]
        using hx
    rw [show (coord u).support = (u : MonoidAlgebra (ZMod 2) Promislow).coeff.support.map e
      from Finsupp.support_mapDomain_embedding e _] at hm
    obtain ⟨g, _, hg⟩ := Finset.mem_map.mp hm
    simpa [hg] using hePar g k
  · let c := coord u
    change (∑ i : Fin 4, (c.curry i).support.card) = _
    have hsum : (∑ i : Fin 4, (c.curry i).support.card) =
        c.curry.sum (fun _ z ↦ z.support.card) := by
      symm
      exact Finsupp.sum_fintype _ _ (by simp)
    rw [hsum]
    have hslice := Finsupp.sum_curry_index c (fun _ _ _ ↦ (1 : ℕ))
    have hc : c.support.card = (u : MonoidAlgebra (ZMod 2) Promislow).coeff.support.card := by
      simp [c, coord]
    simpa [Finsupp.sum, hc] using hslice
  · have hmat : Matrix.of (fun i j ↦ AddMonoidAlgebra.mapDomain (D i) (f u (i ^^^ j))) = Φ u := by
      exact Matrix.ext fun i j ↦ (hΦ u i j).symm
    rw [hmat]
    exact (Matrix.isUnit_iff_isUnit_det _).mp (u.isUnit.map Φ)

/-- For an injective additive order coordinate, the two greatest exponents multiply
without cancellation. A negated coordinate gives the corresponding least exponents. -/
private theorem extremal_exponent {L : Type} [AddCommGroup L] [LinearOrder L]
    [IsOrderedAddMonoid L] [AddLeftStrictMono L] [AddRightStrictMono L]
    (D : (Fin 3 → ℤ) →+ L) (hD : Function.Injective D)
    {f g : AddMonoidAlgebra (ZMod 2) (Fin 3 → ℤ)} {a b : Fin 3 → ℤ}
    (ha : a ∈ f.coeff.support) (hb : b ∈ g.coeff.support)
    (hmaxf : ∀ x ∈ f.coeff.support, D x ≤ D a)
    (hmaxg : ∀ y ∈ g.coeff.support, D y ≤ D b) :
    a + b ∈ (f * g).coeff.support := by
  classical
  rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_mul]
  simp only [Finsupp.sum]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b, if_pos rfl]
    · exact mul_ne_zero (Finsupp.mem_support_iff.mp ha) (Finsupp.mem_support_iff.mp hb)
    · intro y _ hne
      exact if_neg fun h ↦ hne (add_left_cancel h)
    · exact fun h ↦ (h hb).elim
  · intro x hx hne
    refine Finset.sum_eq_zero fun y hy ↦ if_neg ?_
    intro h
    have hlt : D x < D a := (hmaxf x hx).lt_of_ne (fun h ↦ hne (hD h))
    have hh : D x + D y < D a + D b := add_lt_add_of_lt_of_le hlt (hmaxg y hy)
    exact hh.ne (by simpa only [map_add] using congrArg D h)
  · exact fun h ↦ (h ha).elim

/-- A unit of the Laurent ring has one term, by comparing its two lexicographic extremes. -/
private theorem laurent_unit_card (f : AddMonoidAlgebra (ZMod 2) (Fin 3 → ℤ)) :
    IsUnit f ↔ f.coeff.support.card = 1 := by
  classical
  constructor
  · intro h
    obtain ⟨g, hfg, _⟩ := isUnit_iff_exists.mp h
    have hneF : f.coeff.support.Nonempty := by
      rw [Finsupp.support_nonempty_iff]
      intro hzero
      have hf : f = 0 := AddMonoidAlgebra.coeff_injective hzero
      simp [hf] at hfg
    have hneG : g.coeff.support.Nonempty := by
      rw [Finsupp.support_nonempty_iff]
      intro hzero
      have hg : g = 0 := AddMonoidAlgebra.coeff_injective hzero
      simp [hg] at hfg
    let D : (Fin 3 → ℤ) →+ Lex (Fin 3 → ℤ) :=
      { toFun := toLex
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl }
    have hD : Function.Injective D := fun _ _ e ↦ toLex.injective e
    obtain ⟨a, ha, hmaxF⟩ := Finset.exists_max_image f.coeff.support D hneF
    obtain ⟨b, hb, hmaxG⟩ := Finset.exists_max_image g.coeff.support D hneG
    obtain ⟨c, hc, hminF⟩ := Finset.exists_min_image f.coeff.support D hneF
    obtain ⟨d, hd, hminG⟩ := Finset.exists_min_image g.coeff.support D hneG
    have hhigh := extremal_exponent D hD ha hb hmaxF hmaxG
    have hlow := extremal_exponent (-D) (fun _ _ h ↦ hD (neg_injective h)) hc hd
      (fun x hx ↦ neg_le_neg (hminF x hx)) (fun y hy ↦ neg_le_neg (hminG y hy))
    rw [hfg, AddMonoidAlgebra.support_coeff_one] at hhigh hlow
    have hab : a + b = 0 := by simpa using hhigh
    have hcd : c + d = 0 := by simpa using hlow
    have heq : D a = D c := by
      refine le_antisymm (le_of_not_gt fun hlt ↦ ?_) (hminF a ha)
      have h := add_lt_add_of_lt_of_le hlt (hminG b hb)
      rw [← map_add, ← map_add, hab, hcd] at h
      exact (lt_irrefl _) h
    have hsingleton : f.coeff.support = {a} := by
      apply Finset.Subset.antisymm
      · intro x hx
        have hxd : D x = D a := le_antisymm (hmaxF x hx) (heq.symm ▸ hminF x hx)
        simpa using hD hxd
      · simp [ha]
    simp [hsingleton]
  · intro h
    obtain ⟨x, r, hr, hfr⟩ := Finsupp.card_support_eq_one'.mp h
    have hf : f = AddMonoidAlgebra.single x r :=
      AddMonoidAlgebra.coeff_injective (by simpa only [AddMonoidAlgebra.coeff_single] using hfr)
    rw [hf]
    apply isUnit_iff_exists.mpr
    refine ⟨AddMonoidAlgebra.single (-x) r⁻¹, ?_, ?_⟩ <;>
      simp [AddMonoidAlgebra.one_def, hr]

/-- Exclude unit determinants for total support sizes from two through ten. -/
def H1 : Prop :=
  let R := AddMonoidAlgebra (ZMod 2) (Fin 3 → ℤ)
  let D := fun (i : Fin 4) (x : Fin 3 → ℤ) (k : Fin 3) ↦
    if i = 0 ∨ i.val = k.val + 1 then x k else -x k
  let B : Fin 4 → Fin 3 → ℤ := ![![0, 0, 0], ![1, 0, 0], ![0, 1, 1], ![1, 1, 1]]
  ∀ f : Fin 4 → R,
    (∀ i x, x ∈ (f i).coeff.support → ∀ k, x k % 2 = B i k) →
    let n := ∑ i, (f i).coeff.support.card
    2 ≤ n → n ≤ 10 →
    let M := Matrix.of (fun i j ↦ AddMonoidAlgebra.mapDomain (D i) (f (i ^^^ j)))
    M.det.coeff.support.card ≠ 1

/-- Exclude unit determinants for total support sizes from eleven through twenty. -/
def H2 : Prop :=
  let R := AddMonoidAlgebra (ZMod 2) (Fin 3 → ℤ)
  let D := fun (i : Fin 4) (x : Fin 3 → ℤ) (k : Fin 3) ↦
    if i = 0 ∨ i.val = k.val + 1 then x k else -x k
  let B : Fin 4 → Fin 3 → ℤ := ![![0, 0, 0], ![1, 0, 0], ![0, 1, 1], ![1, 1, 1]]
  ∀ f : Fin 4 → R,
    (∀ i x, x ∈ (f i).coeff.support → ∀ k, x k % 2 = B i k) →
    let n := ∑ i, (f i).coeff.support.card
    11 ≤ n → n ≤ 20 →
    let M := Matrix.of (fun i j ↦ AddMonoidAlgebra.mapDomain (D i) (f (i ^^^ j)))
    M.det.coeff.support.card ≠ 1

theorem main : H1 → H2 → type_of% @OMA.S_mo_513417.main := by
  intro h₁ h₂ u hu
  obtain ⟨f, hpar, hcard, hdet⟩ := sparse_matrix_of_unit u
  have hpos : 0 < (u : MonoidAlgebra (ZMod 2) Promislow).coeff.support.card := by
    apply Finset.card_pos.mpr
    rw [Finsupp.support_nonempty_iff]
    exact fun h ↦ u.ne_zero (MonoidAlgebra.coeff_injective h)
  let n := ∑ i, (f i).coeff.support.card
  change n = _ at hcard
  by_contra! h
  by_cases hn : n ≤ 10
  · exact h₁ f hpar (by omega) hn ((laurent_unit_card _).mp hdet)
  · exact h₂ f hpar (by omega) (by omega) ((laurent_unit_card _).mp hdet)

end OMA.R_mo_513417_R1
