import FormalConjectures.Wikipedia.Kaplansky

/-!
# Torsion-freeness of the Promislow group

Every element of the Promislow group has the form `a ^ i * b ^ j * z ^ k` (`z = a * b * a * b`),
proved by closing this normal form under right multiplication by `a ^ (±1)` and `b ^ (±1)`. Under
the Hantzsche–Wendt affine action on `ℤ × ℤ × ℤ`, the square of every element acts as a pure
translation, which vanishes only when `i = j = k = 0`.
-/

namespace OMA

open PresentedGroup

abbrev R : Set (FreeGroup (Fin 2)) :=
  let a := FreeGroup.of (0 : Fin 2)
  let b := FreeGroup.of (1 : Fin 2)
  {b⁻¹ * a * a * b * a * a, a⁻¹ * b * b * a * b * b}

abbrev P := PresentedGroup R
abbrev V := ℤ × ℤ × ℤ
abbrev a : P := of (0 : Fin 2)
abbrev b : P := of (1 : Fin 2)
def z : P := a * b * a * b

theorem par (n : ℤ) : ∃ q : ℤ, n = 2 * q ∨ n = 2 * q + 1 := ⟨n / 2, by omega⟩

theorem cz {g h : P} (hh : g * h * g⁻¹ = h⁻¹) (s : ℤˣ) (k : ℤ) :
    h ^ k * g ^ (s : ℤ) = g ^ (s : ℤ) * h ^ (-k) := by
  set x := g ^ (s : ℤ)
  have hx : x * h * x⁻¹ = h⁻¹ := by
    rcases Int.units_eq_one_or s with rfl | rfl
    · simpa [x] using hh
    · calc x * h * x⁻¹ = g⁻¹ * (g * h * g⁻¹)⁻¹ * g := by rw [hh, inv_inv]; simp [x]
        _ = h⁻¹ := by group
  rw [show h ^ k = (x * h * x⁻¹) ^ (-k) by rw [hx]; simp, conj_zpow, inv_mul_cancel_right]

theorem all_nf (g : P) : ∃ i j k : ℤ, g = a ^ i * b ^ j * z ^ k := by
  have h1 : b⁻¹ * (a * a) * b = (a * a)⁻¹ ∧ a⁻¹ * (b * b) * a = (b * b)⁻¹ := by
    constructor <;> apply eq_inv_of_mul_eq_one_left <;>
      [have h := one_of_mem (rels := R) (.inl rfl);
       have h := one_of_mem (rels := R) (.inr rfl)] <;>
      simpa [of, mul_assoc] using h
  have az : a * z * a⁻¹ = z⁻¹ :=
    calc a * z * a⁻¹ = b * (b⁻¹ * (a * a) * b) * a * b * a⁻¹ := by unfold z; group
      _ = b⁻¹ * (a⁻¹ * (b * b) * a)⁻¹ * a⁻¹ * b * a⁻¹ := by rw [h1.1, h1.2, inv_inv]; group
      _ = z⁻¹ := by unfold z; group
  have bz : b * z * b⁻¹ = z⁻¹ :=
    calc b * z * b⁻¹ = a⁻¹ * (a * z * a⁻¹)⁻¹ * a := by rw [az, inv_inv]; unfold z; group
      _ = z⁻¹ := by group
  have hba (s : ℤˣ) : b * a ^ (s : ℤ) = a ^ ((-s : ℤˣ) : ℤ) * (b⁻¹ * z⁻¹) := by
    rw [show b⁻¹ * z⁻¹ = z * b⁻¹ by simpa using (cz bz (-1) 1).symm]
    rcases Int.units_eq_one_or s with rfl | rfl <;> simp [z]
    · group
    · rw [show b * a⁻¹ = b * (b⁻¹ * (a * a) * b) * a by rw [h1.1]; group]; group
  have hb2 (s : ℤˣ) (q : ℤ) : b ^ (2 * q) * a ^ (s : ℤ) = a ^ (s : ℤ) * b ^ (2 * -q) := by
    rw [zpow_mul, zpow_mul, zpow_two]
    simpa [inv_zpow, zpow_neg] using cz (by simpa using h1.2 : a⁻¹ * (b * b) * (a⁻¹)⁻¹ = _) (-s) q
  obtain ⟨⟨L⟩⟩ := g
  change ∃ i j k : ℤ, mk R (FreeGroup.mk L) = a ^ i * b ^ j * z ^ k
  induction L using List.reverseRecOn with
  | nil => exact ⟨0, 0, 0, by change mk R 1 = 1; simp⟩
  | append_singleton tl hd ih =>
    obtain ⟨i, j, k, h⟩ := ih
    rw [← FreeGroup.mul_mk, map_mul, h]
    rcases hd with ⟨r, t⟩
    set s : ℤˣ := if t then 1 else -1
    rw [show mk R (FreeGroup.mk [(r, t)]) = of r ^ (s : ℤ) by
      cases t <;> simp [s, of, FreeGroup.of, ← map_inv, FreeGroup.inv_mk, FreeGroup.invRev]]
    rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
    · rw [mul_assoc, cz az s, ← mul_assoc, mul_assoc (a ^ i)]
      obtain ⟨q, rfl | rfl⟩ := par j
      · exact ⟨i + s, 2 * -q, -k, by rw [hb2 s, zpow_add]; group⟩
      · exact ⟨i + (-s : ℤˣ), 2 * -q + -1, -1 + -k, by
          rw [zpow_add_one, mul_assoc (b ^ (2 * q)), hba s, ← mul_assoc (b ^ (2 * q)), hb2 (-s),
            zpow_add, zpow_add, zpow_add, zpow_neg_one]; group⟩
    · exact ⟨i, j + s, -k, by rw [mul_assoc, cz bz s, ← mul_assoc, mul_assoc (a ^ i), ← zpow_add]⟩

def A : Equiv.Perm V :=
  ⟨fun p => (p.1 + 1, -p.2.1, -p.2.2), fun p => (p.1 - 1, -p.2.1, -p.2.2),
    fun _ => by simp, fun _ => by simp⟩

def B : Equiv.Perm V :=
  ⟨fun p => (-p.1, p.2.1 + 1, 1 - p.2.2), fun p => (-p.1, p.2.1 - 1, 1 - p.2.2),
    fun _ => by simp, fun _ => by simp⟩

def φ : P →* Equiv.Perm V :=
  toGroup (rels := R) (f := ![A, B]) (by
    rintro _ (rfl | rfl) <;> ext ⟨u, v, t⟩ <;> simp [A, B, Equiv.Perm.inv_def])

def tr (d : V) : Equiv.Perm V := (AddAction.toPermHom V V).toMultiplicativeLeft (.ofAdd d)

end OMA

open OMA PresentedGroup in
theorem OMA.solution : type_of% @Kaplansky.promislow_group_is_torsionfree := by
  have φa : φ a = A := toGroup.of _
  have φb : φ b = B := toGroup.of _
  have hT (d p : V) : tr d p = d + p := rfl
  have htr (d : V) (k : ℤ) : tr d ^ k = tr (k • d) := by rw [tr, ← map_zpow, ← ofAdd_zsmul]; rfl
  obtain ⟨hx, hy, hz⟩ : φ (a * a) = tr (2, 0, 0) ∧ φ (b * b) = tr (0, 2, 0) ∧ φ z = tr (0, 0, -2) := by
    refine ⟨?_, ?_, ?_⟩ <;> ext ⟨u, v, w⟩ <;> simp [z, φa, φb, A, B, hT] <;> omega
  intro g hne hg
  obtain ⟨n, hn, hp0⟩ := hg.exists_pow_eq_one
  suffices ∃ d : V, φ g ^ 2 = tr d ∧ (d = 0 → g = 1) by
    obtain ⟨d, hd, hi⟩ := this
    have : tr ((n : ℤ) • d) = 1 := by
      rw [← htr, zpow_natCast, ← hd, pow_right_comm, ← map_pow, hp0, map_one, one_pow]
    have h0 : (n : ℤ) • d = 0 := by
      simpa only [hT, add_zero, Equiv.Perm.one_apply] using congrArg (· (0 : V)) this
    exact hne (hi ((smul_eq_zero.mp h0).resolve_left (by omega)))
  obtain ⟨i, j, k, rfl⟩ := all_nf g
  obtain ⟨p, rfl | rfl⟩ := par i <;> obtain ⟨q, rfl | rfl⟩ := par j <;>
    [refine ⟨(4 * p, 4 * q, -4 * k), ?_, ?_⟩;
     refine ⟨(0, 4 * q + 2, 0), ?_, ?_⟩;
     refine ⟨(4 * p + 2, 0, 0), ?_, ?_⟩;
     refine ⟨(0, 0, -4 * k - 2), ?_, ?_⟩]
  all_goals first
    | (ext ⟨u, v, w⟩ <;> simp [sq, zpow_add_one, zpow_mul, hx, hy, hz, htr, φa, φb, A, B, hT] <;> omega)
    | (intro h; simp at h; first | omega | simp [h])
