import FormalConjectures.Kourovka.«1_35c»
import Mathlib

/-
Problem: Kourovka Notebook, Problem 1.35(c) (A. I. Mal'cev, L. Fuchs): do there exist simple pro-orderable groups?
Upstream: FormalConjectures/Kourovka/1_35c.lean, declaration Kourovka.«1.35c».kourovka_1_35c
Credit: the Lean proof is by yohann-bearzi (Claude Opus 5.5 in Claude Code).

THE ANSWER WAS KNOWN. This is a formalization, not a new result.
* V. Bagayoko, Ordered groups of formal series, and a conjugacy problem, arXiv:2509.09186 (2025), Corollary 4.22 and Remark 4.23,
  constructs a linearly ordered group in which any two positive elements are conjugate. Such a group is simple and pro-orderable.
* M. Lupini, Thompson's group F' is an O*-group, doi:10.5281/zenodo.23419996 (2026), proves that the commutator subgroup of Thompson's
  group F is simple and pro-orderable.
The proof below was found before we knew of these two papers and uses a third group. It has the same outline as Lupini's proof. It is also
available as https://github.com/yohann-bearzi/kourovka-1-35c-lean and https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-29-000108.

The group K135c.G is the commutator subgroup of the group K135c.G0 of all compactly supported order automorphisms of the real line that
are, on a one-sided neighbourhood of every point, linear with slope a power of two. It is simple (K135c.higman), and every bi-invariant
order on it extends to a bi-invariant linear order (K135c.G_proOrderable).

Outline. Let Q be the strict positive cone of a bi-invariant order on G. If Q is not contained in one of the four cones (up or down
at the left or at the right end), then Q contains a positive bump and a negative bump (K135c.combine, K135c.bump_of_pos), and
K135c.no_two_bumps derives a contradiction from K135c.key: if Γ commutes with all T^i Γ T^-i (i ≥ 1) and h lies in the commutator subgroup
of Γ, then h T² is a product of two conjugates of T.
-/

open scoped commutatorElement

/-! ## Part 1: the algebraic key lemma -/

namespace K135c

/-! ## The algebraic key lemma -/
section key
variable {E : Type*} [Group E]

/-- `lv T x j = T^j x T^-j`, the copy of `x` at level `j`. -/
def lv (T x : E) (j : ℕ) : E := T ^ j * x * (T ^ j)⁻¹

theorem lv_mul (T x y : E) (j : ℕ) : lv T (x * y) j = lv T x j * lv T y j := by
  simp [lv, mul_assoc]

theorem lv_inv (T x : E) (j : ℕ) : lv T x⁻¹ j = (lv T x j)⁻¹ := by
  simp [lv, mul_assoc]

theorem lv_zero (T x : E) : lv T x 0 = x := by simp [lv]

theorem lv_lv (T x : E) (i j : ℕ) : lv T (lv T x i) j = lv T x (j + i) := by
  simp [lv, pow_add, mul_assoc]

theorem T_lv (T x : E) (j : ℕ) : T * lv T x j * T⁻¹ = lv T x (j + 1) := by
  simp [lv, pow_succ', mul_assoc]

/-- the conjugate `u T u⁻¹` -/
def cj (T u : E) : E := u * T * u⁻¹

theorem cj_eq (T u : E) : cj T u = u * (lv T u 1)⁻¹ * T := by
  simp [cj, lv, mul_assoc]

variable {Γ : Subgroup E} {T : E}

theorem lv_comm (hΓ : ∀ x ∈ Γ, ∀ y ∈ Γ, ∀ j : ℕ, 1 ≤ j → Commute x (lv T y j))
    {x y : E} (hx : x ∈ Γ) (hy : y ∈ Γ) {i j : ℕ} (hij : i ≠ j) :
    Commute (lv T x i) (lv T y j) := by
  rcases lt_or_gt_of_ne hij with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
    have h1 := hΓ x hx y hy (k + 1) (by omega)
    have h2 : lv T y (i + k + 1) = lv T (lv T y (k + 1)) i := by rw [lv_lv]; ring_nf
    rw [h2]
    have h3 : ∀ z : E, lv T z i = MulAut.conj (T ^ i) z := fun z => (MulAut.conj_apply _ _).symm
    rw [h3, h3]
    exact h1.map (MulAut.conj (T ^ i)).toMonoidHom
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
    have h1 := hΓ y hy x hx (k + 1) (by omega)
    have h2 : lv T x (j + k + 1) = lv T (lv T x (k + 1)) j := by rw [lv_lv]; ring_nf
    rw [h2]
    have h3 : ∀ z : E, lv T z j = MulAut.conj (T ^ j) z := fun z => (MulAut.conj_apply _ _).symm
    rw [h3, h3]
    exact (h1.map (MulAut.conj (T ^ j)).toMonoidHom).symm

/-- the two conjugators for a single commutator -/
def gg (T p q : E) : E := q⁻¹ * lv T p 1 * lv T (p * q) 2
def kk (T p q : E) : E := (p * q * p⁻¹) * (lv T (p * q) 1)⁻¹

/-- one commutator: `[p,q] T² = T^{kg} T^{k}` -/
theorem one_comm (hΓ : ∀ x ∈ Γ, ∀ y ∈ Γ, ∀ j : ℕ, 1 ≤ j → Commute x (lv T y j))
    {p q : E} (hp : p ∈ Γ) (hq : q ∈ Γ) :
    ⁅p, q⁆ * T ^ 2 = cj T (kk T p q * gg T p q) * cj T (kk T p q) := by
  have hpq : p * q ∈ Γ := Γ.mul_mem hp hq
  set P1 := lv T p 1 with hP1
  set P2 := lv T p 2 with hP2
  set Q1 := lv T q 1 with hQ1
  set Z1 := lv T (p * q) 1 with hZ1
  set Z2 := lv T (p * q) 2 with hZ2
  set Z3 := lv T (p * q) 3 with hZ3
  have z1 : Z1 = P1 * Q1 := lv_mul _ _ _ _
  -- what we need : g (lv g 1)⁻¹ = k⁻¹ c (lv k 2)
  have e1 : cj T (kk T p q * gg T p q) * cj T (kk T p q)
      = kk T p q * (gg T p q * (lv T (gg T p q) 1)⁻¹) * (lv T (kk T p q) 2)⁻¹ * T ^ 2 := by
    simp [cj, lv, mul_assoc, pow_succ]
  have e2 : lv T (gg T p q) 1 = Q1⁻¹ * P2 * Z3 := by
    simp only [gg, lv_mul, lv_inv, lv_lv, hQ1, hP2, hZ3]
  have e3 : lv T (kk T p q) 2 = (Z2 * P2⁻¹) * Z3⁻¹ := by
    simp only [kk, lv_mul, lv_inv, lv_lv, hP2, hZ2, hZ3]
  have c1 : Commute Q1 Z2 := lv_comm hΓ hq hpq (by norm_num)
  have c2 : Commute Q1 Z3 := lv_comm hΓ hq hpq (by norm_num)
  have c3 : Commute Q1 P2 := lv_comm hΓ hq hp (by norm_num)
  have c4 : Commute P2 Z3 := lv_comm hΓ hp hpq (by norm_num)
  have c5 : Commute q⁻¹ Z1 := (hΓ _ (Γ.inv_mem hq) _ hpq 1 le_rfl)
  have e4 : gg T p q * (lv T (gg T p q) 1)⁻¹ = q⁻¹ * Z1 * (Z2 * P2⁻¹ * Z3⁻¹) := by
    rw [e2, z1]
    have : gg T p q = q⁻¹ * P1 * Z2 := rfl
    rw [this]
    have h1 : (Q1⁻¹ * P2 * Z3)⁻¹ = Z3⁻¹ * P2⁻¹ * Q1 := by simp [mul_assoc]
    rw [h1]
    have h2 : Z3⁻¹ * P2⁻¹ * Q1 = Q1 * (P2⁻¹ * Z3⁻¹) := by
      have a1 : Commute Q1 (Z3⁻¹ * P2⁻¹) := (c2.inv_right).mul_right (c3.inv_right)
      have a2 : Commute P2⁻¹ Z3⁻¹ := c4.inv_inv
      rw [← a1.eq, a2.eq]
    rw [h2]
    have h3 : Z2 * (Q1 * (P2⁻¹ * Z3⁻¹)) = Q1 * (Z2 * (P2⁻¹ * Z3⁻¹)) := by
      rw [← mul_assoc, ← c1.eq, mul_assoc]
    calc q⁻¹ * P1 * Z2 * (Q1 * (P2⁻¹ * Z3⁻¹))
        = q⁻¹ * P1 * (Z2 * (Q1 * (P2⁻¹ * Z3⁻¹))) := by rw [mul_assoc (q⁻¹ * P1)]
      _ = q⁻¹ * P1 * (Q1 * (Z2 * (P2⁻¹ * Z3⁻¹))) := by rw [h3]
      _ = q⁻¹ * (P1 * Q1) * (Z2 * P2⁻¹ * Z3⁻¹) := by simp only [mul_assoc]
  rw [e1, e4, e3]
  have h5 : kk T p q = (p * q * p⁻¹) * Z1⁻¹ := rfl
  rw [h5]
  have h6 : (p * q * p⁻¹) * Z1⁻¹ * (q⁻¹ * Z1 * (Z2 * P2⁻¹ * Z3⁻¹)) * (Z2 * P2⁻¹ * Z3⁻¹)⁻¹
      = (p * q * p⁻¹) * (Z1⁻¹ * (q⁻¹ * Z1)) := by group
  rw [h6, c5.eq]
  simp [commutatorElement_def, mul_assoc]


/-- the key lemma: for `h ∈ ⁅Γ, Γ⁆`, `h T²` is a product of two conjugates of `T` -/
theorem key (hΓ : ∀ x ∈ Γ, ∀ y ∈ Γ, ∀ j : ℕ, 1 ≤ j → Commute x (lv T y j))
    (K : Subgroup E) (hK : Γ ≤ K) (hT : T ∈ K) {h : E} (hh : h ∈ ⁅Γ, Γ⁆) :
    ∃ a ∈ K, ∃ b ∈ K, h * T ^ 2 = cj T a * cj T b := by
  have hlvK : ∀ x ∈ K, ∀ j, lv T x j ∈ K := fun x hx j =>
    K.mul_mem (K.mul_mem (K.pow_mem hT j) hx) (K.inv_mem (K.pow_mem hT j))
  suffices H : h ∈ Γ ∧ ∃ (m s : ℕ) (w u v : E), w ∈ K ∧ u ∈ K ∧ v ∈ K ∧
      (∀ x ∈ Γ, ∀ j, m ≤ j → Commute u (lv T x j)) ∧
      (∀ x ∈ Γ, ∀ j, m ≤ j → Commute v (lv T x j)) ∧
      (∀ x ∈ Γ, ∀ j, m ≤ j → w * lv T x (j + 2 * s) * w⁻¹ = lv T x j) ∧
      h * T ^ 2 = w * (cj T u * cj T v) * w⁻¹ by
    obtain ⟨-, m, s, w, u, v, hw, hu, hv, -, -, -, e⟩ := H
    refine ⟨w * u, K.mul_mem hw hu, w * v, K.mul_mem hw hv, ?_⟩
    rw [e]; simp [cj, mul_assoc]
  -- one step
  have step : ∀ p ∈ Γ, ∀ q ∈ Γ, ∀ h : E, (h ∈ Γ ∧ ∃ (m s : ℕ) (w u v : E), w ∈ K ∧ u ∈ K ∧ v ∈ K ∧
      (∀ x ∈ Γ, ∀ j, m ≤ j → Commute u (lv T x j)) ∧
      (∀ x ∈ Γ, ∀ j, m ≤ j → Commute v (lv T x j)) ∧
      (∀ x ∈ Γ, ∀ j, m ≤ j → w * lv T x (j + 2 * s) * w⁻¹ = lv T x j) ∧
      h * T ^ 2 = w * (cj T u * cj T v) * w⁻¹) →
      (⁅p, q⁆ * h ∈ Γ ∧ ∃ (m s : ℕ) (w u v : E), w ∈ K ∧ u ∈ K ∧ v ∈ K ∧
      (∀ x ∈ Γ, ∀ j, m ≤ j → Commute u (lv T x j)) ∧
      (∀ x ∈ Γ, ∀ j, m ≤ j → Commute v (lv T x j)) ∧
      (∀ x ∈ Γ, ∀ j, m ≤ j → w * lv T x (j + 2 * s) * w⁻¹ = lv T x j) ∧
      (⁅p, q⁆ * h) * T ^ 2 = w * (cj T u * cj T v) * w⁻¹) := by
    rintro p hp q hq h ⟨hh, m, s, w, u, v, hw, hu, hv, hcu, hcv, hcw, e⟩
    set c := ⁅p, q⁆ with hc
    have hcΓ : c ∈ Γ := by
      rw [hc, commutatorElement_def]
      exact Γ.mul_mem (Γ.mul_mem (Γ.mul_mem hp hq) (Γ.inv_mem hp)) (Γ.inv_mem hq)
    refine ⟨Γ.mul_mem hcΓ hh, ?_⟩
    set X := h * T ^ 2 with hX
    -- conjugation by X raises levels by two
    have hXlv : ∀ x ∈ Γ, ∀ j, X * lv T x j * X⁻¹ = lv T x (j + 2) := by
      intro x hx j
      have h1 : T ^ 2 * lv T x j * (T ^ 2)⁻¹ = lv T x (j + 2) := by
        have := lv_lv T x j 2
        rw [lv] at this; rw [this, add_comm]
      have h2 : Commute h (lv T x (j + 2)) := hΓ h hh x hx (j + 2) (by omega)
      calc X * lv T x j * X⁻¹ = h * (T ^ 2 * lv T x j * (T ^ 2)⁻¹) * h⁻¹ := by
            rw [hX]; simp [mul_assoc]
        _ = lv T x (j + 2) := by rw [h1, h2.eq]; simp [mul_assoc]
    have hXilv : ∀ i : ℕ, ∀ x ∈ Γ, ∀ j, X ^ i * lv T x j * (X ^ i)⁻¹ = lv T x (j + 2 * i) := by
      intro i
      induction i with
      | zero => intro x hx j; simp
      | succ i ih =>
        intro x hx j
        have := ih x hx j
        calc X ^ (i + 1) * lv T x j * (X ^ (i + 1))⁻¹
            = X * (X ^ i * lv T x j * (X ^ i)⁻¹) * X⁻¹ := by
              rw [pow_succ']; simp [mul_assoc]
          _ = lv T x (j + 2 * (i + 1)) := by rw [this, hXlv x hx]; ring_nf
    have hXilv' : ∀ i : ℕ, ∀ x ∈ Γ, ∀ j, (X ^ i)⁻¹ * lv T x (j + 2 * i) * X ^ i = lv T x j := by
      intro i x hx j
      rw [← hXilv i x hx j]; simp [mul_assoc]
    set i := m + 1 with hi
    set n := 2 * i + 2 * s with hn
    have hmn : m ≤ n := by omega
    set u0 := kk T p q * gg T p q with hu0
    set v0 := kk T p q with hv0
    set u1 := lv T u0 n with hu1
    set v1 := lv T v0 n with hv1
    have hpq : p * q ∈ Γ := Γ.mul_mem hp hq
    have hpqp : p * q * p⁻¹ ∈ Γ := Γ.mul_mem hpq (Γ.inv_mem hp)
    -- an element commuting with three consecutive levels commutes with lv v0 k and lv u0 k
    have far : ∀ z : E, ∀ k : ℕ,
        (∀ x ∈ Γ, Commute z (lv T x k) ∧ Commute z (lv T x (k + 1)) ∧ Commute z (lv T x (k + 2))) →
        Commute z (lv T v0 k) ∧ Commute z (lv T u0 k) := by
      intro z k hz
      have hv : Commute z (lv T v0 k) := by
        rw [hv0, kk, lv_mul, lv_inv, lv_lv]
        exact (hz _ hpqp).1.mul_right (hz _ hpq).2.1.inv_right
      refine ⟨hv, ?_⟩
      rw [hu0, lv_mul]
      refine hv.mul_right ?_
      rw [gg, lv_mul, lv_mul, lv_lv, lv_lv]
      exact ((hz _ (Γ.inv_mem hq)).1.mul_right (hz _ hp).2.1).mul_right (hz _ hpq).2.2
    have farm : ∀ z : E, (∀ x ∈ Γ, ∀ j, m ≤ j → Commute z (lv T x j)) →
        ∀ k, m ≤ k → Commute z (lv T v0 k) ∧ Commute z (lv T u0 k) := fun z hz k hk =>
      far z k fun x hx => ⟨hz x hx _ hk, hz x hx _ (by omega), hz x hx _ (by omega)⟩
    have e0 : c * T ^ 2 = cj T u0 * cj T v0 := one_comm hΓ hp hq
    have cj_lv : ∀ z : E, cj T (lv T z n) = T ^ n * cj T z * (T ^ n)⁻¹ := by
      intro z
      have hcomm : (T ^ n)⁻¹ * T * T ^ n = T := by
        have : Commute T (T ^ n) := (Commute.refl T).pow_right n
        rw [mul_assoc, this.eq]; simp
      calc cj T (lv T z n) = T ^ n * z * ((T ^ n)⁻¹ * T * T ^ n) * z⁻¹ * (T ^ n)⁻¹ := by
            simp [cj, lv, mul_assoc]
        _ = T ^ n * cj T z * (T ^ n)⁻¹ := by rw [hcomm]; simp [cj, mul_assoc]
    -- conjugate by T^n
    have e1 : lv T c n * T ^ 2 = cj T u1 * cj T v1 := by
      have h2 : (T ^ n)⁻¹ * T ^ 2 = T ^ 2 * (T ^ n)⁻¹ :=
        (((Commute.refl T).pow_pow n 2).inv_left).eq
      calc lv T c n * T ^ 2 = T ^ n * c * ((T ^ n)⁻¹ * T ^ 2) := by simp [lv, mul_assoc]
        _ = T ^ n * (c * T ^ 2) * (T ^ n)⁻¹ := by rw [h2]; simp [mul_assoc]
        _ = cj T u1 * cj T v1 := by rw [e0, hu1, hv1, cj_lv, cj_lv]; simp [mul_assoc]
    set a := u1 * (lv T u1 1)⁻¹ with ha
    set b := v1 * (lv T v1 1)⁻¹ with hb
    have eu1 : cj T u1 = a * T := cj_eq T u1
    have ev1 : cj T v1 = b * T := cj_eq T v1
    have e2 : lv T c n = a * (T * b * T⁻¹) := by
      have : lv T c n * T ^ 2 = a * (T * b * T⁻¹) * T ^ 2 := by
        rw [e1, eu1, ev1]; simp [pow_two, mul_assoc]
      exact mul_right_cancel this
    have hTb : T * b * T⁻¹ = lv T v0 (n + 1) * (lv T v0 (n + 2))⁻¹ := by
      rw [hb, hv1, lv_lv, show 1 + n = n + 1 by ring]
      calc T * (lv T v0 n * (lv T v0 (n + 1))⁻¹) * T⁻¹
          = (T * lv T v0 n * T⁻¹) * (T * lv T v0 (n + 1) * T⁻¹)⁻¹ := by simp [mul_assoc]
        _ = _ := by rw [T_lv, T_lv]
    have cua : Commute u a := by
      rw [ha, hu1, lv_lv]
      exact (farm u hcu n hmn).2.mul_right (farm u hcu (1 + n) (by omega)).2.inv_right
    have cub : Commute u b := by
      rw [hb, hv1, lv_lv]
      exact (farm u hcu n hmn).1.mul_right (farm u hcu (1 + n) (by omega)).1.inv_right
    have cuTb : Commute u (T * b * T⁻¹) := by
      rw [hTb]
      exact (farm u hcu (n + 1) (by omega)).1.mul_right (farm u hcu (n + 2) (by omega)).1.inv_right
    have cvb : Commute v b := by
      rw [hb, hv1, lv_lv]
      exact (farm v hcv n hmn).1.mul_right (farm v hcv (1 + n) (by omega)).1.inv_right
    have f1 : cj T (u * u1) = a * cj T u := by
      calc cj T (u * u1) = u * cj T u1 * u⁻¹ := by simp [cj, mul_assoc]
        _ = u * a * T * u⁻¹ := by rw [eu1]; simp [mul_assoc]
        _ = a * cj T u := by rw [cua.eq]; simp [cj, mul_assoc]
    have f2 : cj T (v * v1) = b * cj T v := by
      calc cj T (v * v1) = v * cj T v1 * v⁻¹ := by simp [cj, mul_assoc]
        _ = v * b * T * v⁻¹ := by rw [ev1]; simp [mul_assoc]
        _ = b * cj T v := by rw [cvb.eq]; simp [cj, mul_assoc]
    have f3 : cj T u * b = (T * b * T⁻¹) * cj T u := by
      calc cj T u * b = u * T * (u⁻¹ * b) := by simp [cj, mul_assoc]
        _ = u * T * (b * u⁻¹) := by rw [cub.inv_left.eq]
        _ = u * (T * b * T⁻¹) * T * u⁻¹ := by simp [mul_assoc]
        _ = (T * b * T⁻¹) * u * T * u⁻¹ := by rw [cuTb.eq]
        _ = _ := by simp [cj, mul_assoc]
    have e3 : cj T (u * u1) * cj T (v * v1) = lv T c n * (cj T u * cj T v) := by
      rw [f1, f2, e2]
      calc a * cj T u * (b * cj T v) = a * (cj T u * b) * cj T v := by simp [mul_assoc]
        _ = _ := by rw [f3]; simp [mul_assoc]
    -- assemble
    have g1 : X ^ i * c * (X ^ i)⁻¹ = lv T c (2 * i) := by
      have := hXilv i c hcΓ 0
      rwa [lv_zero, zero_add] at this
    have g2 : w * lv T c n * w⁻¹ = lv T c (2 * i) := hcw c hcΓ (2 * i) (by omega)
    have g3 : c * X = (X ^ i)⁻¹ * (lv T c (2 * i) * X) * X ^ i := by
      rw [← g1]
      have : Commute X (X ^ i) := (Commute.refl X).pow_right i
      calc c * X = c * ((X ^ i)⁻¹ * (X ^ i * X)) := by simp
        _ = c * ((X ^ i)⁻¹ * (X * X ^ i)) := by rw [this.eq]
        _ = _ := by simp [mul_assoc]
    have g4 : lv T c (2 * i) * X = w * (cj T (u * u1) * cj T (v * v1)) * w⁻¹ := by
      rw [e3, ← g2]
      nth_rewrite 1 [e]
      simp [mul_assoc]
    have hXK : X ∈ K := K.mul_mem (hK hh) (K.pow_mem hT 2)
    have hpK := hK hp
    have hqK := hK hq
    have hv0K : v0 ∈ K := K.mul_mem (hK hpqp) (K.inv_mem (hlvK _ (hK hpq) 1))
    have hu0K : u0 ∈ K := K.mul_mem hv0K
      (K.mul_mem (K.mul_mem (K.inv_mem hqK) (hlvK _ hpK 1)) (hlvK _ (hK hpq) 2))
    refine ⟨n + 3, s + i, (X ^ i)⁻¹ * w, u * u1, v * v1,
      K.mul_mem (K.inv_mem (K.pow_mem hXK i)) hw, K.mul_mem hu (hlvK _ hu0K n),
      K.mul_mem hv (hlvK _ hv0K n), ?_, ?_, ?_, ?_⟩
    · intro x hx j hj
      refine (hcu x hx j (by omega)).mul_left ?_
      refine (far (lv T x j) n fun y hy => ?_).2.symm
      exact ⟨lv_comm hΓ hx hy (by omega), lv_comm hΓ hx hy (by omega), lv_comm hΓ hx hy (by omega)⟩
    · intro x hx j hj
      refine (hcv x hx j (by omega)).mul_left ?_
      refine (far (lv T x j) n fun y hy => ?_).1.symm
      exact ⟨lv_comm hΓ hx hy (by omega), lv_comm hΓ hx hy (by omega), lv_comm hΓ hx hy (by omega)⟩
    · intro x hx j hj
      have h1 := hcw x hx (j + 2 * i) (by omega)
      have h2 : j + 2 * (s + i) = j + 2 * i + 2 * s := by ring
      rw [h2]
      calc (X ^ i)⁻¹ * w * lv T x (j + 2 * i + 2 * s) * ((X ^ i)⁻¹ * w)⁻¹
          = (X ^ i)⁻¹ * (w * lv T x (j + 2 * i + 2 * s) * w⁻¹) * X ^ i := by simp [mul_assoc]
        _ = lv T x j := by rw [h1, hXilv' i x hx j]
    · rw [mul_assoc, ← hX, g3, g4]; simp [mul_assoc]
  -- induction
  rw [Subgroup.commutator_def] at hh
  induction hh using Subgroup.closure_induction_left with
  | one =>
    refine ⟨Γ.one_mem, 0, 0, 1, 1, 1, K.one_mem, K.one_mem, K.one_mem, ?_, ?_, ?_, ?_⟩
    · intro x _ j _; exact Commute.one_left _
    · intro x _ j _; exact Commute.one_left _
    · intro x _ j _; simp
    · simp [cj, pow_two]
  | mul_left x hx y hy ih =>
    obtain ⟨p, hp, q, hq, rfl⟩ := hx
    exact step p hp q hq y ih
  | inv_mul_cancel x hx y hy ih =>
    obtain ⟨p, hp, q, hq, rfl⟩ := hx
    have := step q hq p hp y ih
    rwa [← commutatorElement_inv p q] at this

end key
end K135c

open Filter Topology Set

/-! ## Part 2: supports, one-sided slopes, the groups -/

namespace K135c

abbrev E := ℝ ≃o ℝ

/-- `f` is supported in `[a,b]`. -/
def Supp (f : E) (a b : ℝ) : Prop := ∀ x, x ≤ a ∨ b ≤ x → f x = x

theorem Supp.one (a b : ℝ) : Supp 1 a b := fun _ _ => rfl

theorem Supp.mul {f g : E} {a b : ℝ} (hf : Supp f a b) (hg : Supp g a b) : Supp (f * g) a b := by
  intro x hx
  rw [RelIso.mul_apply, hg x hx, hf x hx]

theorem Supp.inv {f : E} {a b : ℝ} (hf : Supp f a b) : Supp f⁻¹ a b := by
  intro x hx
  have h := hf x hx
  calc f⁻¹ x = f⁻¹ (f x) := by rw [h]
    _ = x := by simp

theorem Supp.mono {f : E} {a b a' b' : ℝ} (hf : Supp f a b) (ha : a' ≤ a) (hb : b ≤ b') :
    Supp f a' b' := by
  intro x hx
  rcases hx with h | h
  · exact hf x (Or.inl (h.trans ha))
  · exact hf x (Or.inr (hb.trans h))

theorem Supp.left {f : E} {a b : ℝ} (hf : Supp f a b) : f a = a := hf a (Or.inl le_rfl)
theorem Supp.right {f : E} {a b : ℝ} (hf : Supp f a b) : f b = b := hf b (Or.inr le_rfl)

theorem Supp.conj {f : E} {a b : ℝ} (hf : Supp f a b) (g : E) :
    Supp (g * f * g⁻¹) (g a) (g b) := by
  intro x hx
  have h1 : g⁻¹ x ≤ a ∨ b ≤ g⁻¹ x := by
    rcases hx with h | h
    · left
      have := g⁻¹.monotone h
      simpa using this
    · right
      have := g⁻¹.monotone h
      simpa using this
  simp only [RelIso.mul_apply]
  rw [hf _ h1]
  simp

/-- elements with disjoint supports commute -/
theorem commute_of_supp {f g : E} {a b c d : ℝ} (hf : Supp f a b) (hg : Supp g c d) (h : b ≤ c) :
    Commute f g := by
  apply RelIso.ext
  intro x
  simp only [RelIso.mul_apply]
  rcases le_total x b with hx | hx
  · have h1 : g x = x := hg x (Or.inl (hx.trans h))
    have h2 : f x ≤ c := by
      calc f x ≤ f b := f.monotone hx
        _ = b := hf.right
        _ ≤ c := h
    rw [h1, hg _ (Or.inl h2)]
  · have h1 : f x = x := hf x (Or.inr hx)
    rw [h1]
    rcases le_total x c with hc | hc
    · rw [hg x (Or.inl hc), h1]
    · have h2 : b ≤ g x := by
        calc b ≤ c := h
          _ = g c := hg.left.symm
          _ ≤ g x := g.monotone hc
      rw [hf _ (Or.inr h2)]

/-- if `g'` agrees with `g` on a support interval of `q` then they conjugate `q` in the same way -/
theorem conj_congr {q g g' : E} {c d : ℝ} (hcd : c ≤ d) (hq : Supp q c d)
    (h : ∀ x, c ≤ x → x ≤ d → g' x = g x) : g' * q * g'⁻¹ = g * q * g⁻¹ := by
  obtain ⟨w, hwdef⟩ : ∃ w : E, w = g⁻¹ * g' := ⟨_, rfl⟩
  have hw : ∀ x, c ≤ x → x ≤ d → w x = x := by
    intro x h1 h2
    rw [hwdef, RelIso.mul_apply, h x h1 h2]; simp
  have hc : Commute w q := by
    apply RelIso.ext
    intro x
    rw [RelIso.mul_apply, RelIso.mul_apply]
    rcases lt_or_ge x c with h1 | h1
    · rw [hq x (Or.inl h1.le)]
      have h2 : w x ≤ c := by
        calc w x ≤ w c := w.monotone h1.le
          _ = c := hw c le_rfl hcd
      rw [hq _ (Or.inl h2)]
    · rcases lt_or_ge d x with h2 | h2
      · rw [hq x (Or.inr h2.le)]
        have h3 : d ≤ w x := by
          calc d = w d := (hw d hcd le_rfl).symm
            _ ≤ w x := w.monotone h2.le
        rw [hq _ (Or.inr h3)]
      · have h3 : c ≤ q x := by
          calc c = q c := hq.left.symm
            _ ≤ q x := q.monotone h1
        have h4 : q x ≤ d := by
          calc q x ≤ q d := q.monotone h2
            _ = d := hq.right
        rw [hw _ h3 h4, hw x h1 h2]
  have hg' : g' = g * w := by rw [hwdef]; simp
  rw [hg']
  calc g * w * q * (g * w)⁻¹ = g * (w * q) * w⁻¹ * g⁻¹ := by group
    _ = g * (q * w) * w⁻¹ * g⁻¹ := by rw [hc.eq]
    _ = g * q * g⁻¹ := by group

/-! ### one-sided slopes -/

def slopeR (f : E) (x : ℝ) (k : ℤ) : Prop := ∀ᶠ t in 𝓝[>] x, f t = f x + (2 : ℝ) ^ k * (t - x)
def slopeL (f : E) (x : ℝ) (k : ℤ) : Prop := ∀ᶠ t in 𝓝[<] x, f t = f x + (2 : ℝ) ^ k * (t - x)

theorem tendstoR (g : E) (x : ℝ) : Tendsto g (𝓝[>] x) (𝓝[>] (g x)) :=
  g.continuous.continuousWithinAt.tendsto_nhdsWithin fun _ ht => g.strictMono ht

theorem tendstoL (g : E) (x : ℝ) : Tendsto g (𝓝[<] x) (𝓝[<] (g x)) :=
  g.continuous.continuousWithinAt.tendsto_nhdsWithin fun _ ht => g.strictMono ht

theorem slopeR.mul {f g : E} {x : ℝ} {j k : ℤ} (hg : slopeR g x j) (hf : slopeR f (g x) k) :
    slopeR (f * g) x (k + j) := by
  filter_upwards [hg, (tendstoR g x).eventually hf] with t h1 h2
  rw [RelIso.mul_apply, RelIso.mul_apply, h2, h1, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  ring

theorem slopeL.mul {f g : E} {x : ℝ} {j k : ℤ} (hg : slopeL g x j) (hf : slopeL f (g x) k) :
    slopeL (f * g) x (k + j) := by
  filter_upwards [hg, (tendstoL g x).eventually hf] with t h1 h2
  rw [RelIso.mul_apply, RelIso.mul_apply, h2, h1, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  ring

theorem slopeR.inv {f : E} {x : ℝ} {k : ℤ} (hf : slopeR f x k) : slopeR f⁻¹ (f x) (-k) := by
  have h := tendstoR f⁻¹ (f x)
  rw [RelIso.inv_apply_self] at h
  filter_upwards [h.eventually hf] with t ht
  rw [RelIso.apply_inv_self] at ht
  have h3 : t - f x = (2 : ℝ) ^ k * (f⁻¹ t - x) := by linarith
  have : (2 : ℝ) ^ k ≠ 0 := by positivity
  rw [RelIso.inv_apply_self, h3, zpow_neg, ← mul_assoc, inv_mul_cancel₀ this]
  ring

theorem slopeL.inv {f : E} {x : ℝ} {k : ℤ} (hf : slopeL f x k) : slopeL f⁻¹ (f x) (-k) := by
  have h := tendstoL f⁻¹ (f x)
  rw [RelIso.inv_apply_self] at h
  filter_upwards [h.eventually hf] with t ht
  rw [RelIso.apply_inv_self] at ht
  have h3 : t - f x = (2 : ℝ) ^ k * (f⁻¹ t - x) := by linarith
  have : (2 : ℝ) ^ k ≠ 0 := by positivity
  rw [RelIso.inv_apply_self, h3, zpow_neg, ← mul_assoc, inv_mul_cancel₀ this]
  ring

theorem slopeR.one (x : ℝ) : slopeR 1 x 0 := by
  filter_upwards with t
  simp
theorem slopeL.one (x : ℝ) : slopeL 1 x 0 := by
  filter_upwards with t
  simp

/-- locally piecewise linear with slopes powers of two -/
def PL (f : E) : Prop := ∀ x, (∃ k, slopeR f x k) ∧ (∃ k, slopeL f x k)

theorem PL.mul {f g : E} (hf : PL f) (hg : PL g) : PL (f * g) := by
  intro x
  obtain ⟨⟨j, hj⟩, ⟨j', hj'⟩⟩ := hg x
  obtain ⟨⟨k, hk⟩, ⟨k', hk'⟩⟩ := hf (g x)
  exact ⟨⟨_, hj.mul hk⟩, ⟨_, hj'.mul hk'⟩⟩

theorem PL.inv {f : E} (hf : PL f) : PL f⁻¹ := by
  intro x
  obtain ⟨⟨k, hk⟩, ⟨k', hk'⟩⟩ := hf (f⁻¹ x)
  have h1 := hk.inv
  have h2 := hk'.inv
  rw [RelIso.apply_inv_self] at h1 h2
  exact ⟨⟨_, h1⟩, ⟨_, h2⟩⟩

theorem PL.one : PL 1 := fun x => ⟨⟨0, slopeR.one x⟩, ⟨0, slopeL.one x⟩⟩

/-- the elements of `PL` supported in `[a,b]` -/
def Γ (a b : ℝ) : Subgroup E where
  carrier := {f | PL f ∧ Supp f a b}
  mul_mem' := fun hf hg => ⟨hf.1.mul hg.1, hf.2.mul hg.2⟩
  one_mem' := ⟨PL.one, Supp.one a b⟩
  inv_mem' := fun hf => ⟨hf.1.inv, hf.2.inv⟩

theorem mem_Γ {f : E} {a b : ℝ} : f ∈ Γ a b ↔ PL f ∧ Supp f a b := Iff.rfl

/-- the compactly supported elements of `PL` -/
def G0 : Subgroup E where
  carrier := {f | PL f ∧ ∃ a b, Supp f a b}
  mul_mem' := by
    rintro f g ⟨hf, a, b, hab⟩ ⟨hg, c, d, hcd⟩
    exact ⟨hf.mul hg, min a c, max b d,
      (hab.mono (min_le_left _ _) (le_max_left _ _)).mul
        (hcd.mono (min_le_right _ _) (le_max_right _ _))⟩
  one_mem' := ⟨PL.one, 0, 0, Supp.one 0 0⟩
  inv_mem' := by
    rintro f ⟨hf, a, b, hab⟩
    exact ⟨hf.inv, a, b, hab.inv⟩

theorem mem_G0 {f : E} : f ∈ G0 ↔ PL f ∧ ∃ a b, Supp f a b := Iff.rfl

theorem Γ_le (a b : ℝ) : Γ a b ≤ G0 := fun _ hf => ⟨hf.1, a, b, hf.2⟩

theorem exists_bound {f : E} (hf : f ∈ G0) (M0 : ℝ) : ∃ M, M0 ≤ M ∧ 0 < M ∧ f ∈ Γ (-M) M := by
  obtain ⟨h, a, b, hab⟩ := hf
  refine ⟨max (max |a| |b|) (max M0 1), (le_max_left _ _).trans (le_max_right _ _),
    lt_of_lt_of_le one_pos ((le_max_right _ _).trans (le_max_right _ _)), h, hab.mono ?_ ?_⟩
  · have : |a| ≤ max (max |a| |b|) (max M0 1) := (le_max_left _ _).trans (le_max_left _ _)
    linarith [neg_abs_le a]
  · have : |b| ≤ max (max |a| |b|) (max M0 1) := (le_max_right _ _).trans (le_max_left _ _)
    linarith [le_abs_self b]

end K135c

/-! ## Part 3: kinks, pushes, interpolation, localisation -/

namespace K135c

/-! ### kinks and pushes -/

noncomputable def kinkFun (p : ℝ) (k : ℤ) (x : ℝ) : ℝ := if x ≤ p then x else p + (2 : ℝ) ^ k * (x - p)

theorem kinkFun_strictMono (p : ℝ) (k : ℤ) : StrictMono (kinkFun p k) := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  intro x y hxy
  unfold kinkFun
  split_ifs with h1 h3 h3
  · exact hxy
  · push Not at h3
    have : 0 < (2 : ℝ) ^ k * (y - p) := mul_pos h2 (by linarith)
    linarith
  · push Not at h1
    linarith
  · have : (2 : ℝ) ^ k * (x - p) < (2 : ℝ) ^ k * (y - p) := by
      apply mul_lt_mul_of_pos_left _ h2
      linarith
    linarith

theorem kinkFun_rightInverse (p : ℝ) (k : ℤ) :
    Function.RightInverse (kinkFun p (-k)) (kinkFun p k) := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  intro x
  unfold kinkFun
  by_cases h : x ≤ p
  · simp [h]
  · have h' : p < x := not_le.mp h
    have h3 : ¬ (p + (2 : ℝ) ^ (-k) * (x - p) ≤ p) := by
      have : 0 < (2 : ℝ) ^ (-k) * (x - p) := mul_pos (by positivity) (by linarith)
      push Not
      linarith
    rw [if_neg h, if_neg h3, zpow_neg]
    have : (2 : ℝ) ^ k ≠ 0 := h2.ne'
    calc p + (2 : ℝ) ^ k * (p + ((2 : ℝ) ^ k)⁻¹ * (x - p) - p)
        = p + ((2 : ℝ) ^ k * ((2 : ℝ) ^ k)⁻¹) * (x - p) := by ring
      _ = x := by rw [mul_inv_cancel₀ this]; ring

/-- identity up to `p`, slope `2^k` after `p` -/
noncomputable def kink (p : ℝ) (k : ℤ) : E :=
  (kinkFun_strictMono p k).orderIsoOfRightInverse (kinkFun p k) (kinkFun p (-k))
    (kinkFun_rightInverse p k)

theorem kink_le {p x : ℝ} (k : ℤ) (h : x ≤ p) : kink p k x = x := by
  change kinkFun p k x = x
  simp [kinkFun, h]

theorem kink_ge {p x : ℝ} (k : ℤ) (h : p ≤ x) : kink p k x = p + (2 : ℝ) ^ k * (x - p) := by
  change kinkFun p k x = _
  unfold kinkFun
  split_ifs with h1
  · have : x = p := le_antisymm h1 h
    rw [this]; ring
  · rfl

theorem kink_PL (p : ℝ) (k : ℤ) : PL (kink p k) := by
  intro x
  constructor
  · rcases lt_or_ge x p with h | h
    · refine ⟨0, ?_⟩
      have : ∀ᶠ t in 𝓝[>] x, t < p := nhdsWithin_le_nhds (Iio_mem_nhds h)
      filter_upwards [this] with t ht
      rw [kink_le k ht.le, kink_le k h.le]; simp
    · refine ⟨k, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [kink_ge k h, kink_ge k (h.trans (le_of_lt ht))]; ring
  · rcases le_or_gt x p with h | h
    · refine ⟨0, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [kink_le k h, kink_le k ((le_of_lt ht).trans h)]; simp
    · refine ⟨k, ?_⟩
      have : ∀ᶠ t in 𝓝[<] x, p < t := nhdsWithin_le_nhds (Ioi_mem_nhds h)
      filter_upwards [this] with t ht
      rw [kink_ge k h.le, kink_ge k ht.le]; ring

theorem push_lt {a c d b : ℝ} (hac : a < c) (hcd : c < d) (hdb : d < b) :
    ∃ g ∈ Γ a b, g c = d := by
  -- choose n with (d - c)/(2^n - 1) ≤ min (c - a) (b - d)
  set m := min (c - a) (b - d) with hm
  have hm0 : 0 < m := lt_min (by linarith) (by linarith)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 + (d - c) / m) (by norm_num : (1 : ℝ) < 2)
  have hs : 0 < d - c := by linarith
  have hq : 0 < (d - c) / m := div_pos hs hm0
  set P : ℝ := (2 : ℝ) ^ n with hP
  have hP1 : 0 < P - 1 := by linarith
  set u := (d - c) / (P - 1) with hu
  have hu0 : 0 < u := div_pos hs hP1
  have hum : u ≤ m := by
    rw [hu, div_le_iff₀ hP1]
    have : (d - c) / m < P - 1 := by linarith
    rw [div_lt_iff₀ hm0] at this
    linarith
  have hu1 : u ≤ c - a := hum.trans (min_le_left _ _)
  have hu2 : u ≤ b - d := hum.trans (min_le_right _ _)
  have huP : P * u = u + (d - c) := by
    have : u * (P - 1) = d - c := by rw [hu]; field_simp
    linarith
  have hPz : (2 : ℝ) ^ (n : ℤ) = P := by rw [hP, zpow_natCast]
  have hPz' : (2 : ℝ) ^ (-(n : ℤ)) = P⁻¹ := by rw [zpow_neg, hPz]
  have hP0 : P ≠ 0 := by positivity
  have hPpos : 0 < P := by positivity
  set K1 := kink a (n : ℤ) with hK1
  set K2 := kink (a + u + (d - c)) (-(n : ℤ)) with hK2
  set K3 := kink d (-(n : ℤ)) with hK3
  set K4 := kink (d + u) (n : ℤ) with hK4
  -- K2 K1 is translation by d - c to the right of a + u
  have h21 : ∀ x, a + u ≤ x → K2 (K1 x) = x + (d - c) := by
    intro x hx
    have e1 : K1 x = a + P * (x - a) := by rw [hK1, kink_ge _ (by linarith), hPz]
    have e2 : a + u + (d - c) ≤ a + P * (x - a) := by
      have : P * u ≤ P * (x - a) := mul_le_mul_of_nonneg_left (by linarith) hPpos.le
      linarith
    rw [e1, hK2, kink_ge _ e2, hPz']
    have : P⁻¹ * (a + P * (x - a) - (a + u + (d - c))) = x - a - u := by
      have h1 : a + P * (x - a) - (a + u + (d - c)) = P * (x - a - u) := by
        have := huP
        nlinarith
      rw [h1, ← mul_assoc, inv_mul_cancel₀ hP0, one_mul]
    rw [this]; ring
  refine ⟨K4 * K3 * K2 * K1, ⟨?_, ?_⟩, ?_⟩
  · exact (((kink_PL _ _).mul (kink_PL _ _)).mul (kink_PL _ _)).mul (kink_PL _ _)
  · intro x hx
    simp only [RelIso.mul_apply]
    rcases hx with hx | hx
    · have k1 : K1 x = x := kink_le _ hx
      have k2 : K2 x = x := kink_le _ (by linarith)
      have k3 : K3 x = x := kink_le _ (by linarith)
      have k4 : K4 x = x := kink_le _ (by linarith)
      rw [k1, k2, k3, k4]
    · rw [h21 x (by linarith)]
      have e3 : K3 (x + (d - c)) = d + P⁻¹ * (x - c) := by
        rw [hK3, kink_ge _ (by linarith), hPz']; ring
      have e4 : d + u ≤ d + P⁻¹ * (x - c) := by
        have h1 : P * u ≤ x - c := by linarith
        have h2 : P⁻¹ * (P * u) ≤ P⁻¹ * (x - c) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hPpos.le)
        rw [← mul_assoc, inv_mul_cancel₀ hP0, one_mul] at h2
        linarith
      rw [e3, hK4, kink_ge _ e4, hPz]
      have : P * (d + P⁻¹ * (x - c) - (d + u)) = (P * P⁻¹) * (x - c) - P * u := by ring
      rw [this, mul_inv_cancel₀ hP0, huP]; ring
  · simp only [RelIso.mul_apply]
    rw [h21 c (by linarith)]
    have : c + (d - c) = d := by ring
    rw [this, hK3, kink_le _ le_rfl, hK4, kink_le _ (by linarith)]

theorem push {a c d b : ℝ} (hac : a < c) (hcb : c < b) (had : a < d) (hdb : d < b) :
    ∃ g ∈ Γ a b, g c = d := by
  rcases lt_trichotomy c d with h | h | h
  · exact push_lt hac h hdb
  · exact ⟨1, (Γ a b).one_mem, by rw [h]; rfl⟩
  · obtain ⟨g, hg, e⟩ := push_lt had h hcb
    refine ⟨g⁻¹, (Γ a b).inv_mem hg, ?_⟩
    rw [← e]; simp

/-- move four points to standard far away positions -/
theorem far4 {a b c d R : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d) (hR : d ≤ R) :
    ∃ g ∈ G0, g a = R + 1 ∧ g b = R + 2 ∧ g c = R + 3 ∧ g d = R + 4 := by
  obtain ⟨g4, h4, e4⟩ := push (a := c) (c := d) (d := R + 4) (b := R + 5) hcd (by linarith)
    (by linarith) (by linarith)
  obtain ⟨g3, h3, e3⟩ := push (a := b) (c := c) (d := R + 3) (b := R + 4) hbc (by linarith)
    (by linarith) (by linarith)
  obtain ⟨g2, h2, e2⟩ := push (a := a) (c := b) (d := R + 2) (b := R + 3) hab (by linarith)
    (by linarith) (by linarith)
  obtain ⟨g1, h1, e1⟩ := push (a := a - 1) (c := a) (d := R + 1) (b := R + 2) (by linarith)
    (by linarith) (by linarith) (by linarith)
  have l4 := h4.2
  have l3 := h3.2
  have l2 := h2.2
  have l1 := h1.2
  refine ⟨g1 * g2 * g3 * g4, G0.mul_mem (G0.mul_mem (G0.mul_mem (Γ_le _ _ h1) (Γ_le _ _ h2))
    (Γ_le _ _ h3)) (Γ_le _ _ h4), ?_, ?_, ?_, ?_⟩
  · simp only [RelIso.mul_apply]
    rw [l4 a (Or.inl (by linarith)), l3 a (Or.inl (by linarith)), l2 a (Or.inl (by linarith)), e1]
  · simp only [RelIso.mul_apply]
    rw [l4 b (Or.inl (by linarith)), l3 b (Or.inl (by linarith)), e2, l1 _ (Or.inr (by linarith))]
  · simp only [RelIso.mul_apply]
    rw [l4 c (Or.inl (by linarith)), e3, l2 _ (Or.inr (by linarith)), l1 _ (Or.inr (by linarith))]
  · simp only [RelIso.mul_apply]
    rw [e4, l3 _ (Or.inr (by linarith)), l2 _ (Or.inr (by linarith)), l1 _ (Or.inr (by linarith))]

/-- four-point interpolation -/
theorem interp4 {a b c d a' b' c' d' : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hab' : a' < b') (hbc' : b' < c') (hcd' : c' < d') :
    ∃ g ∈ G0, g a = a' ∧ g b = b' ∧ g c = c' ∧ g d = d' := by
  obtain ⟨g, hg, e1, e2, e3, e4⟩ := far4 hab hbc hcd (le_max_left d d')
  obtain ⟨h, hh, f1, f2, f3, f4⟩ := far4 hab' hbc' hcd' (le_max_right d d')
  refine ⟨h⁻¹ * g, G0.mul_mem (G0.inv_mem hh) hg, ?_, ?_, ?_, ?_⟩
  · rw [RelIso.mul_apply, e1, ← f1]; simp
  · rw [RelIso.mul_apply, e2, ← f2]; simp
  · rw [RelIso.mul_apply, e3, ← f3]; simp
  · rw [RelIso.mul_apply, e4, ← f4]; simp

theorem interp2 {a b a' b' : ℝ} (hab : a < b) (hab' : a' < b') :
    ∃ g ∈ G0, g a = a' ∧ g b = b' := by
  obtain ⟨g, hg, e1, e2, -, -⟩ := interp4 (a := a) (b := b) (c := b + 1) (d := b + 2)
    (a' := a') (b' := b') (c' := b' + 1) (d' := b' + 2) hab (by linarith) (by linarith) hab'
    (by linarith) (by linarith)
  exact ⟨g, hg, e1, e2⟩

/-- the group of the theorem, as a subgroup of `E` -/
def G : Subgroup E := ⁅G0, G0⁆

theorem G_le : G ≤ G0 := by
  rw [G, Subgroup.commutator_le]
  intro g hg h hh
  exact G0.mul_mem (G0.mul_mem (G0.mul_mem hg hh) (G0.inv_mem hg)) (G0.inv_mem hh)

/-- every element of `G0` agrees on a given interval with an element of `G` -/
theorem lift {g : E} (hg : g ∈ G0) (M : ℝ) :
    ∃ g' ∈ G, ∀ x, -M ≤ x → x ≤ M → g' x = g x := by
  obtain ⟨M', hM, hM0, hgM⟩ := exists_bound hg M
  obtain ⟨s, hs, e⟩ := push (a := -M' - 1) (c := -M') (d := M' + 1) (b := M' + 2) (by linarith)
    (by linarith) (by linarith) (by linarith)
  refine ⟨⁅g, s⁆, Subgroup.commutator_mem_commutator hg (Γ_le _ _ hs), ?_⟩
  intro x h1 h2
  have h3 : Supp (s * g⁻¹ * s⁻¹) (s (-M')) (s M') := hgM.2.inv.conj s
  have h4 : (s * g⁻¹ * s⁻¹) x = x := h3 x (Or.inl (by rw [e]; linarith))
  have : ⁅g, s⁆ = g * (s * g⁻¹ * s⁻¹) := by simp [commutatorElement_def, mul_assoc]
  rw [this, RelIso.mul_apply, h4]

end K135c

/-! ## Part 4: signs at the two ends -/

namespace K135c

def posL (f : E) : Prop := ∃ a, (∀ x, x ≤ a → f x = x) ∧ ∀ᶠ t in 𝓝[>] a, t < f t
def posR (f : E) : Prop := ∃ b, (∀ x, b ≤ x → f x = x) ∧ ∀ᶠ t in 𝓝[<] b, t < f t

theorem inv_fix {f : E} {x : ℝ} (h : f x = x) : f⁻¹ x = x := by
  calc f⁻¹ x = f⁻¹ (f x) := by rw [h]
    _ = x := by simp

theorem fix_of_inv {f : E} {x : ℝ} (h : f⁻¹ x = x) : f x = x := by
  calc f x = f (f⁻¹ x) := by rw [h]
    _ = x := by simp

theorem evGt {a b : ℝ} (h : a < b) : ∀ᶠ t in 𝓝[>] a, t < b := nhdsWithin_le_nhds (Iio_mem_nhds h)
theorem evLt {a b : ℝ} (h : a < b) : ∀ᶠ t in 𝓝[<] b, a < t := nhdsWithin_le_nhds (Ioi_mem_nhds h)

theorem posL.mul {f g : E} (hf : posL f) (hg : posL g) : posL (f * g) := by
  obtain ⟨a, ha, ha'⟩ := hf
  obtain ⟨b, hb, hb'⟩ := hg
  rcases lt_trichotomy a b with h | h | h
  · refine ⟨a, fun x hx => ?_, ?_⟩
    · rw [RelIso.mul_apply, hb x (hx.trans h.le), ha x hx]
    · filter_upwards [ha', evGt h] with t h1 h2
      rw [RelIso.mul_apply, hb t h2.le]; exact h1
  · subst h
    refine ⟨a, fun x hx => ?_, ?_⟩
    · rw [RelIso.mul_apply, hb x hx, ha x hx]
    · filter_upwards [ha', hb'] with t h1 h2
      rw [RelIso.mul_apply]
      exact h1.trans (f.strictMono h2)
  · refine ⟨b, fun x hx => ?_, ?_⟩
    · rw [RelIso.mul_apply, hb x hx, ha x (hx.trans h.le)]
    · have h3 := tendstoR g b
      rw [hb b le_rfl] at h3
      filter_upwards [hb', h3.eventually (evGt h)] with t h1 h2
      rw [RelIso.mul_apply, ha _ h2.le]; exact h1

theorem posR.mul {f g : E} (hf : posR f) (hg : posR g) : posR (f * g) := by
  obtain ⟨a, ha, ha'⟩ := hf
  obtain ⟨b, hb, hb'⟩ := hg
  rcases lt_trichotomy a b with h | h | h
  · refine ⟨b, fun x hx => ?_, ?_⟩
    · rw [RelIso.mul_apply, hb x hx, ha x (h.le.trans hx)]
    · have h3 := tendstoL g b
      rw [hb b le_rfl] at h3
      filter_upwards [hb', h3.eventually (evLt h)] with t h1 h2
      rw [RelIso.mul_apply, ha _ h2.le]; exact h1
  · subst h
    refine ⟨a, fun x hx => ?_, ?_⟩
    · rw [RelIso.mul_apply, hb x hx, ha x hx]
    · filter_upwards [ha', hb'] with t h1 h2
      rw [RelIso.mul_apply]
      exact h1.trans (f.strictMono h2)
  · refine ⟨a, fun x hx => ?_, ?_⟩
    · rw [RelIso.mul_apply, hb x (h.le.trans hx), ha x hx]
    · filter_upwards [ha', evLt h] with t h1 h2
      rw [RelIso.mul_apply, hb t h2.le]; exact h1

theorem posL.conj {f : E} (hf : posL f) (g : E) : posL (g * f * g⁻¹) := by
  obtain ⟨a, ha, ha'⟩ := hf
  refine ⟨g a, fun x hx => ?_, ?_⟩
  · have : g⁻¹ x ≤ a := by simpa using g⁻¹.monotone hx
    simp only [RelIso.mul_apply]
    rw [ha _ this]; simp
  · have h := tendstoR g⁻¹ (g a)
    rw [RelIso.inv_apply_self] at h
    filter_upwards [h.eventually ha'] with t ht
    have := g.strictMono ht
    simpa [RelIso.mul_apply] using this

theorem posR.conj {f : E} (hf : posR f) (g : E) : posR (g * f * g⁻¹) := by
  obtain ⟨a, ha, ha'⟩ := hf
  refine ⟨g a, fun x hx => ?_, ?_⟩
  · have : a ≤ g⁻¹ x := by simpa using g⁻¹.monotone hx
    simp only [RelIso.mul_apply]
    rw [ha _ this]; simp
  · have h := tendstoL g⁻¹ (g a)
    rw [RelIso.inv_apply_self] at h
    filter_upwards [h.eventually ha'] with t ht
    have := g.strictMono ht
    simpa [RelIso.mul_apply] using this

theorem posL.not_inv {f : E} (hf : posL f) : ¬ posL f⁻¹ := by
  rintro ⟨b, hb, hb'⟩
  obtain ⟨a, ha, ha'⟩ := hf
  rcases lt_trichotomy a b with h | h | h
  · obtain ⟨t, h1, h2⟩ := (ha'.and (evGt h)).exists
    have := fix_of_inv (hb t h2.le)
    linarith
  · subst h
    obtain ⟨t, h1, h2⟩ := (ha'.and hb').exists
    have := f.strictMono h2
    rw [RelIso.apply_inv_self] at this
    linarith
  · obtain ⟨t, h1, h2⟩ := (hb'.and (evGt h)).exists
    have := inv_fix (ha t h2.le)
    linarith

theorem posR.not_inv {f : E} (hf : posR f) : ¬ posR f⁻¹ := by
  rintro ⟨b, hb, hb'⟩
  obtain ⟨a, ha, ha'⟩ := hf
  rcases lt_trichotomy a b with h | h | h
  · obtain ⟨t, h1, h2⟩ := (hb'.and (evLt h)).exists
    have := inv_fix (ha t h2.le)
    linarith
  · subst h
    obtain ⟨t, h1, h2⟩ := (ha'.and hb').exists
    have := f.strictMono h2
    rw [RelIso.apply_inv_self] at this
    linarith
  · obtain ⟨t, h1, h2⟩ := (ha'.and (evLt h)).exists
    have := fix_of_inv (hb t h2.le)
    linarith

theorem exists_moved {f : E} (hf : f ≠ 1) : ∃ x, f x ≠ x := by
  by_contra h
  push Not at h
  exact hf (RelIso.ext h)

theorem posL_or {f : E} (hf : f ∈ G0) (h1 : f ≠ 1) : posL f ∨ posL f⁻¹ := by
  obtain ⟨hPL, p, q, hs⟩ := hf
  set S := {x | f x ≠ x} with hS
  have hne : S.Nonempty := exists_moved h1
  have hbdd : BddBelow S := ⟨p, fun x hx => by
    by_contra h
    exact hx (hs x (Or.inl (not_le.mp h).le))⟩
  set a := sInf S with ha
  have hlt : ∀ x, x < a → f x = x := fun x hx => by
    by_contra h
    exact absurd (csInf_le hbdd h) (not_le.mpr hx)
  have hfa : f a = a := by
    apply le_antisymm
    · by_contra h
      push Not at h
      -- f⁻¹ a < a, but then f (f⁻¹ a) = f⁻¹ a
      have h2 : f⁻¹ a < a := by
        have := f⁻¹.strictMono h
        rwa [RelIso.inv_apply_self] at this
      have h3 := hlt _ h2
      rw [RelIso.apply_inv_self] at h3
      exact absurd h3 h2.ne'
    · by_contra h
      push Not at h
      have h2 := hlt _ h
      exact absurd (f.injective h2) h.ne
  have hle : ∀ x, x ≤ a → f x = x := fun x hx => by
    rcases hx.lt_or_eq with h | h
    · exact hlt x h
    · rw [h, hfa]
  obtain ⟨⟨k, hk⟩, -⟩ := hPL a
  rcases lt_trichotomy k 0 with hk0 | hk0 | hk0
  · right
    refine ⟨a, fun x hx => inv_fix (hle x hx), ?_⟩
    filter_upwards [hk, self_mem_nhdsWithin] with t ht hat
    have hat' : a < t := hat
    have h2 : (2 : ℝ) ^ k < 1 := zpow_lt_one_of_neg₀ (by norm_num) hk0
    have h3 : f t < t := by
      rw [ht, hfa]
      nlinarith
    have := f⁻¹.strictMono h3
    rwa [RelIso.inv_apply_self] at this
  · exfalso
    rw [hk0] at hk
    have h2 : ∀ᶠ t in 𝓝[>] a, f t = t := by
      filter_upwards [hk] with t ht
      rw [ht, hfa]; simp
    obtain ⟨u, hu, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).mp h2
    have hau : a < u := hu
    have : u ≤ a := by
      apply le_csInf hne
      intro x hx
      by_contra hxu
      push Not at hxu
      rcases le_or_gt x a with h | h
      · exact hx (hle x h)
      · exact hx (hsub ⟨h, hxu⟩)
    linarith
  · left
    refine ⟨a, hle, ?_⟩
    filter_upwards [hk, self_mem_nhdsWithin] with t ht hat
    have hat' : a < t := hat
    have h2 : 1 < (2 : ℝ) ^ k := one_lt_zpow₀ (by norm_num) hk0
    rw [ht, hfa]
    nlinarith

theorem posR_or {f : E} (hf : f ∈ G0) (h1 : f ≠ 1) : posR f ∨ posR f⁻¹ := by
  obtain ⟨hPL, p, q, hs⟩ := hf
  set S := {x | f x ≠ x} with hS
  have hne : S.Nonempty := exists_moved h1
  have hbdd : BddAbove S := ⟨q, fun x hx => by
    by_contra h
    exact hx (hs x (Or.inr (not_le.mp h).le))⟩
  set a := sSup S with ha
  have hlt : ∀ x, a < x → f x = x := fun x hx => by
    by_contra h
    exact absurd (le_csSup hbdd h) (not_le.mpr hx)
  have hfa : f a = a := by
    apply le_antisymm
    · by_contra h
      push Not at h
      have h2 := hlt _ h
      exact absurd (f.injective h2) h.ne'
    · by_contra h
      push Not at h
      have h2 : a < f⁻¹ a := by
        have := f⁻¹.strictMono h
        rwa [RelIso.inv_apply_self] at this
      have h3 := hlt _ h2
      rw [RelIso.apply_inv_self] at h3
      exact absurd h3 h2.ne
  have hle : ∀ x, a ≤ x → f x = x := fun x hx => by
    rcases hx.lt_or_eq with h | h
    · exact hlt x h
    · rw [← h, hfa]
  obtain ⟨-, ⟨k, hk⟩⟩ := hPL a
  rcases lt_trichotomy k 0 with hk0 | hk0 | hk0
  · left
    refine ⟨a, hle, ?_⟩
    filter_upwards [hk, self_mem_nhdsWithin] with t ht hat
    have hat' : t < a := hat
    have h2 : (2 : ℝ) ^ k < 1 := zpow_lt_one_of_neg₀ (by norm_num) hk0
    rw [ht, hfa]
    nlinarith
  · exfalso
    rw [hk0] at hk
    have h2 : ∀ᶠ t in 𝓝[<] a, f t = t := by
      filter_upwards [hk] with t ht
      rw [ht, hfa]; simp
    obtain ⟨u, hu, hsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset).mp h2
    have hau : u < a := hu
    have : a ≤ u := by
      apply csSup_le hne
      intro x hx
      by_contra hxu
      push Not at hxu
      rcases le_or_gt a x with h | h
      · exact hx (hle x h)
      · exact hx (hsub ⟨hxu, h⟩)
    linarith
  · right
    refine ⟨a, fun x hx => inv_fix (hle x hx), ?_⟩
    filter_upwards [hk, self_mem_nhdsWithin] with t ht hat
    have hat' : t < a := hat
    have h2 : 1 < (2 : ℝ) ^ k := one_lt_zpow₀ (by norm_num) hk0
    have h3 : f t < t := by
      rw [ht, hfa]
      nlinarith
    have := f⁻¹.strictMono h3
    rwa [RelIso.inv_apply_self] at this

end K135c

/-! ## Part 5: bumps -/

namespace K135c

/-- `f` is the identity off `(a,b)` and moves every point of `(a,b)` up -/
def IsBump (f : E) (a b : ℝ) : Prop := a < b ∧ Supp f a b ∧ ∀ t, a < t → t < b → t < f t

theorem bump_of_pos {x : E} (hL : posL x) (hR : posR x) :
    ∃ g ∈ G0, ∃ a b, IsBump (x * (g * x * g⁻¹)) a b := by
  obtain ⟨α, hα, hα'⟩ := hL
  obtain ⟨β, hβ, hβ'⟩ := hR
  have hαβ : α < β := by
    by_contra h
    push Not at h
    obtain ⟨t, h1, h2⟩ := (hα'.and self_mem_nhdsWithin).exists
    have h2' : α < t := h2
    have := hβ t (h.trans h2'.le)
    linarith
  obtain ⟨u, hu, hu'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hα'
  obtain ⟨v, hv, hv'⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hβ'
  have hu : α < u := hu
  have hv : v < β := hv
  have hsupp : Supp x α β := fun t ht => ht.elim (hα t) (hβ t)
  set δ := min (min (u - α) (β - v)) (β - α) / 3 with hδ
  have hm : 0 < min (min (u - α) (β - v)) (β - α) :=
    lt_min (lt_min (by linarith) (by linarith)) (by linarith)
  have hδ0 : 0 < δ := by positivity
  have hδ1 : 3 * δ ≤ u - α := by
    have : min (min (u - α) (β - v)) (β - α) ≤ u - α := (min_le_left _ _).trans (min_le_left _ _)
    rw [hδ]; linarith
  have hδ2 : 3 * δ ≤ β - v := by
    have : min (min (u - α) (β - v)) (β - α) ≤ β - v := (min_le_left _ _).trans (min_le_right _ _)
    rw [hδ]; linarith
  have hδ3 : 3 * δ ≤ β - α := by
    have : min (min (u - α) (β - v)) (β - α) ≤ β - α := min_le_right _ _
    rw [hδ]; linarith
  have up1 : ∀ t, α < t → t ≤ α + δ → t < x t := fun t h1 h2 => hu' ⟨h1, by linarith⟩
  have up2 : ∀ t, β - δ ≤ t → t < β → t < x t := fun t h1 h2 => hv' ⟨by linarith, h2⟩
  set q0 := α + δ / 2 with hq0
  set p := x⁻¹ q0 with hp
  have hxp : x p = q0 := by rw [hp]; simp
  have hαp : α < p := by
    have h1 : x⁻¹ α < x⁻¹ q0 := x⁻¹.strictMono (by rw [hq0]; linarith)
    rwa [inv_fix (hα α le_rfl)] at h1
  have hpq : p < q0 := by
    have h1 : q0 < x q0 := up1 q0 (by rw [hq0]; linarith) (by rw [hq0]; linarith)
    have h2 := x⁻¹.strictMono h1
    rwa [RelIso.inv_apply_self] at h2
  set q2 := β - δ / 2 with hq2
  set β2 := x q2 with hβ2
  have hq2β2 : q2 < β2 := up2 q2 (by rw [hq2]; linarith) (by rw [hq2]; linarith)
  have hβ2β : β2 < β := by
    have : x q2 < x β := x.strictMono (by rw [hq2]; linarith)
    rwa [hβ β le_rfl] at this
  obtain ⟨g, hg, e1, e2, e3, e4⟩ := interp4 (a := α) (b := p) (c := q0) (d := β)
    (a' := α + δ / 3) (b' := α + δ / 2) (c' := q2) (d' := β2) hαp hpq
    (by rw [hq0]; linarith) (by linarith) (by rw [hq2]; linarith) hq2β2
  refine ⟨g, hg, α, β, hαβ, ?_, ?_⟩
  · have h1 : Supp (g * x * g⁻¹) (α + δ / 3) β2 := by
      have := hsupp.conj g
      rwa [e1, e4] at this
    exact hsupp.mul (h1.mono (by linarith) hβ2β.le)
  · obtain ⟨x2, hx2⟩ : ∃ x2, x2 = g * x * g⁻¹ := ⟨_, rfl⟩
    have h1 : Supp x2 (α + δ / 3) β2 := by
      have := hsupp.conj g
      rw [e1, e4] at this
      rwa [hx2]
    have h2 : x2 (α + δ / 2) = q2 := by
      rw [hx2, RelIso.mul_apply, RelIso.mul_apply, ← e2, RelIso.inv_apply_self, hxp, e3]
    rw [← hx2]
    intro t ht1 ht2
    rw [RelIso.mul_apply]
    rcases le_or_gt t (α + δ / 2) with h | h
    · have h3 : t ≤ x2 t := by
        rcases le_or_gt t (α + δ / 3) with h4 | h4
        · rw [h1 t (Or.inl h4)]
        · have h5 : α < g⁻¹ t := by
            have := g⁻¹.strictMono h4
            rwa [← e1, RelIso.inv_apply_self] at this
          have h6 : g⁻¹ t ≤ p := by
            have := g⁻¹.monotone h
            rwa [← e2, RelIso.inv_apply_self] at this
          have h7 := up1 _ h5 (by rw [hq0] at hpq; linarith)
          have h8 := g.strictMono h7
          rw [RelIso.apply_inv_self] at h8
          rw [hx2, RelIso.mul_apply, RelIso.mul_apply]
          exact h8.le
      calc t < x t := up1 t ht1 (by linarith)
        _ ≤ x (x2 t) := x.monotone h3
    · rcases lt_or_ge t β2 with h4 | h4
      · have h5 : q2 ≤ x2 t := by rw [← h2]; exact x2.monotone h.le
        calc t < β2 := h4
          _ = x q2 := hβ2
          _ ≤ x (x2 t) := x.monotone h5
      · rw [h1 t (Or.inr h4)]
        exact up2 t (by rw [hq2] at hq2β2; linarith) ht2

namespace IsBump

theorem conj {f : E} {a b : ℝ} (hf : IsBump f a b) (g : E) : IsBump (g * f * g⁻¹) (g a) (g b) := by
  refine ⟨g.strictMono hf.1, hf.2.1.conj g, ?_⟩
  intro t h1 h2
  have h3 : a < g⁻¹ t := by
    have := g⁻¹.strictMono h1
    rwa [RelIso.inv_apply_self] at this
  have h4 : g⁻¹ t < b := by
    have := g⁻¹.strictMono h2
    rwa [RelIso.inv_apply_self] at this
  have h5 := g.strictMono (hf.2.2 _ h3 h4)
  rw [RelIso.apply_inv_self] at h5
  simpa [RelIso.mul_apply] using h5

theorem le {f : E} {a b : ℝ} (hf : IsBump f a b) (t : ℝ) : t ≤ f t := by
  rcases le_or_gt t a with h | h
  · rw [hf.2.1 t (Or.inl h)]
  · rcases lt_or_ge t b with h' | h'
    · exact (hf.2.2 t h h').le
    · rw [hf.2.1 t (Or.inr h')]

theorem mul {f g : E} {a b c d : ℝ} (hf : IsBump f a c) (hg : IsBump g d b) (h1 : a < d)
    (h2 : d < c) (h3 : c < b) : IsBump (f * g) a b := by
  refine ⟨by linarith, (hf.2.1.mono le_rfl h3.le).mul (hg.2.1.mono h1.le le_rfl), ?_⟩
  intro t ht1 ht2
  rw [RelIso.mul_apply]
  rcases le_or_gt t d with h | h
  · rw [hg.2.1 t (Or.inl h)]
    exact hf.2.2 t ht1 (by linarith)
  · exact (hg.2.2 t h ht2).trans_le (hf.le _)

theorem pow {f : E} {a b : ℝ} (hf : IsBump f a b) (n : ℕ) : IsBump (f ^ (n + 1)) a b := by
  induction n with
  | zero => simpa using hf
  | succ n ih =>
    refine ⟨hf.1, ?_, ?_⟩
    · rw [pow_succ']; exact hf.2.1.mul ih.2.1
    · intro t h1 h2
      rw [pow_succ', RelIso.mul_apply]
      exact (ih.2.2 t h1 h2).trans_le (hf.le _)

theorem exists_slopeR {f : E} {a b : ℝ} (hf : IsBump f a b) (hG : f ∈ G0) :
    ∃ k : ℕ, 0 < k ∧ slopeR f a (k : ℤ) := by
  obtain ⟨⟨k, hk⟩, -⟩ := hG.1 a
  have hfa : f a = a := hf.2.1.left
  have hk0 : 0 < k := by
    obtain ⟨t, ⟨h1, h2⟩, h3⟩ := ((hk.and (evGt hf.1)).and self_mem_nhdsWithin).exists
    have h3 : a < t := h3
    have h4 := hf.2.2 t h3 h2
    rw [h1, hfa] at h4
    by_contra hneg
    push Not at hneg
    have : (2 : ℝ) ^ k ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) hneg
    nlinarith
  refine ⟨k.toNat, by omega, ?_⟩
  rwa [Int.toNat_of_nonneg hk0.le]

theorem exists_slopeL {f : E} {a b : ℝ} (hf : IsBump f a b) (hG : f ∈ G0) :
    ∃ k : ℕ, 0 < k ∧ slopeL f b (-(k : ℤ)) := by
  obtain ⟨-, ⟨k, hk⟩⟩ := hG.1 b
  have hfb : f b = b := hf.2.1.right
  have hk0 : k < 0 := by
    obtain ⟨t, ⟨h1, h2⟩, h3⟩ := ((hk.and (evLt hf.1)).and self_mem_nhdsWithin).exists
    have h3 : t < b := h3
    have h4 := hf.2.2 t h2 h3
    rw [h1, hfb] at h4
    by_contra hneg
    push Not at hneg
    have : 1 ≤ (2 : ℝ) ^ k := one_le_zpow₀ (by norm_num) hneg
    nlinarith
  refine ⟨(-k).toNat, by omega, ?_⟩
  rwa [Int.toNat_of_nonneg (by omega), neg_neg]

/-- iterating a bump displaces every compact subinterval -/
theorem displace {f : E} {a b c d : ℝ} (hf : IsBump f a b) (hc : a < c) (hd : d < b) :
    ∃ N : ℕ, 0 < N ∧ d < (f ^ N) c := by
  by_contra h
  push Not at h
  set u : ℕ → ℝ := fun n => (f ^ (n + 1)) c with hu
  have hsucc : ∀ n, u (n + 1) = f (u n) := fun n => by
    simp only [hu]; rw [pow_succ', RelIso.mul_apply]
  have hmono : Monotone u := monotone_nat_of_le_succ fun n => by rw [hsucc]; exact hf.le _
  have hbdd : BddAbove (range u) := ⟨d, by
    rintro _ ⟨n, rfl⟩
    exact h (n + 1) (Nat.succ_pos n)⟩
  have hlim := tendsto_atTop_ciSup hmono hbdd
  set L := ⨆ n, u n with hL
  have h1 : Tendsto (fun n => u (n + 1)) atTop (𝓝 L) := hlim.comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun n => u (n + 1)) atTop (𝓝 (f L)) := by
    simp only [hsucc]
    exact (f.continuous.tendsto L).comp hlim
  have h3 : f L = L := tendsto_nhds_unique h2 h1
  have h4 : c ≤ L := by
    have h5 : u 0 ≤ L := le_ciSup hbdd 0
    have h6 : c ≤ u 0 := by simp only [hu, zero_add, pow_one]; exact hf.le c
    linarith
  have h5 : L ≤ d := ciSup_le fun n => h (n + 1) (Nat.succ_pos n)
  have := hf.2.2 L (by linarith) (by linarith)
  linarith

end IsBump

/-! ### slopes of conjugates and powers -/

theorem slopeR_conj {f g : E} {a : ℝ} {k : ℤ} (hk : slopeR f a k) (hfa : f a = a) (hg : g ∈ G0) :
    slopeR (g * f * g⁻¹) (g a) k := by
  obtain ⟨⟨j, hj⟩, -⟩ := hg.1 a
  have h1 : slopeR g⁻¹ (g a) (-j) := hj.inv
  have h2 : slopeR (g * f) a (j + k) := hk.mul (by rw [hfa]; exact hj)
  have h3 : slopeR (g * f * g⁻¹) (g a) ((j + k) + -j) :=
    h1.mul (by rw [RelIso.inv_apply_self]; exact h2)
  have h4 : (j + k) + -j = k := by ring
  rwa [h4] at h3

theorem slopeL_conj {f g : E} {a : ℝ} {k : ℤ} (hk : slopeL f a k) (hfa : f a = a) (hg : g ∈ G0) :
    slopeL (g * f * g⁻¹) (g a) k := by
  obtain ⟨-, ⟨j, hj⟩⟩ := hg.1 a
  have h1 : slopeL g⁻¹ (g a) (-j) := hj.inv
  have h2 : slopeL (g * f) a (j + k) := hk.mul (by rw [hfa]; exact hj)
  have h3 : slopeL (g * f * g⁻¹) (g a) ((j + k) + -j) :=
    h1.mul (by rw [RelIso.inv_apply_self]; exact h2)
  have h4 : (j + k) + -j = k := by ring
  rwa [h4] at h3

theorem pow_fix {f : E} {a : ℝ} (hfa : f a = a) (n : ℕ) : (f ^ n) a = a := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', RelIso.mul_apply, ih, hfa]

theorem slopeR_pow {f : E} {a : ℝ} {k : ℤ} (hk : slopeR f a k) (hfa : f a = a) (n : ℕ) :
    slopeR (f ^ n) a (n * k) := by
  induction n with
  | zero => simpa using slopeR.one a
  | succ n ih =>
    rw [pow_succ']
    have : slopeR (f * f ^ n) a (k + n * k) := ih.mul (by rw [pow_fix hfa]; exact hk)
    have e : k + n * k = ((n + 1 : ℕ) : ℤ) * k := by push_cast; ring
    rwa [e] at this

theorem slopeL_pow {f : E} {a : ℝ} {k : ℤ} (hk : slopeL f a k) (hfa : f a = a) (n : ℕ) :
    slopeL (f ^ n) a (n * k) := by
  induction n with
  | zero => simpa using slopeL.one a
  | succ n ih =>
    rw [pow_succ']
    have : slopeL (f * f ^ n) a (k + n * k) := ih.mul (by rw [pow_fix hfa]; exact hk)
    have e : k + n * k = ((n + 1 : ℕ) : ℤ) * k := by push_cast; ring
    rwa [e] at this

theorem slopeR_of_supp {f : E} {c d x : ℝ} (hf : Supp f c d) (hx : x < c) : slopeR f x 0 := by
  filter_upwards [evGt hx] with t ht
  rw [hf t (Or.inl ht.le), hf x (Or.inl hx.le)]; simp

theorem slopeL_of_supp {f : E} {c d x : ℝ} (hf : Supp f c d) (hx : d < x) : slopeL f x 0 := by
  filter_upwards [evLt hx] with t ht
  rw [hf t (Or.inr ht.le), hf x (Or.inr hx.le)]; simp

theorem Supp.pow {f : E} {a b : ℝ} (hf : Supp f a b) (n : ℕ) : Supp (f ^ n) a b := by
  induction n with
  | zero => exact Supp.one a b
  | succ n ih => rw [pow_succ']; exact hf.mul ih

end K135c

/-! ## Part 6: the main cone theorem -/

namespace K135c

/-- an element of `G` is a product of commutators of elements supported in a common interval -/
theorem mem_comm {h : E} (hh : h ∈ G) : ∃ M0 : ℝ, ∀ M, M0 ≤ M → h ∈ ⁅Γ (-M) M, Γ (-M) M⁆ := by
  let K : Subgroup E :=
    { carrier := {h | ∃ M0 : ℝ, ∀ M, M0 ≤ M → h ∈ ⁅Γ (-M) M, Γ (-M) M⁆}
      mul_mem' := by
        rintro a b ⟨M, hM⟩ ⟨M', hM'⟩
        exact ⟨max M M', fun N hN => Subgroup.mul_mem _ (hM N ((le_max_left _ _).trans hN))
          (hM' N ((le_max_right _ _).trans hN))⟩
      one_mem' := ⟨0, fun N _ => Subgroup.one_mem _⟩
      inv_mem' := by
        rintro a ⟨M, hM⟩
        exact ⟨M, fun N hN => Subgroup.inv_mem _ (hM N hN)⟩ }
  have hK : ⁅G0, G0⁆ ≤ K := by
    rw [Subgroup.commutator_le]
    intro a ha b hb
    obtain ⟨M, -, -, hM⟩ := exists_bound ha 0
    obtain ⟨M', -, -, hM'⟩ := exists_bound hb 0
    refine ⟨max M M', fun N hN => Subgroup.commutator_mem_commutator ?_ ?_⟩
    · have : M ≤ N := (le_max_left _ _).trans hN
      exact ⟨hM.1, hM.2.mono (by linarith) this⟩
    · have : M' ≤ N := (le_max_right _ _).trans hN
      exact ⟨hM'.1, hM'.2.mono (by linarith) this⟩
  exact hK hh

/-- from a left-positive and a right-positive element make one that is both -/
theorem combine {f h : E} (hf : f ∈ G0) (hh : h ∈ G0) (hfL : posL f) (hhR : posR h) :
    ∃ g ∈ G0, posL (g * f * g⁻¹ * h) ∧ posR (g * f * g⁻¹ * h) := by
  obtain ⟨M1, -, -, hM1⟩ := exists_bound hf 0
  obtain ⟨M, hM1M, hM0, hM⟩ := exists_bound hh M1
  have hfM : Supp f (-M) M := hM1.2.mono (by linarith) hM1M
  obtain ⟨g, hg, e⟩ := push (a := -M - 2) (c := M) (d := -M - 1) (b := M + 1) (by linarith)
    (by linarith) (by linarith) (by linarith)
  refine ⟨g, Γ_le _ _ hg, ?_⟩
  obtain ⟨f', hf'⟩ : ∃ f', f' = g * f * g⁻¹ := ⟨_, rfl⟩
  have hs : Supp f' (g (-M)) (-M - 1) := by
    have := hfM.conj g
    rw [e] at this
    rwa [hf']
  have hL : posL f' := by rw [hf']; exact hfL.conj g
  rw [← hf']
  constructor
  · obtain ⟨a, ha, ha'⟩ := hL
    have ha1 : a < -M - 1 := by
      by_contra hcon
      push Not at hcon
      obtain ⟨t, h1, h2⟩ := (ha'.and self_mem_nhdsWithin).exists
      have h2 : a < t := h2
      have := hs t (Or.inr (by linarith))
      linarith
    refine ⟨a, fun x hx => ?_, ?_⟩
    · rw [RelIso.mul_apply, hM.2 x (Or.inl (by linarith)), ha x hx]
    · filter_upwards [ha', evGt ha1] with t h1 h2
      rw [RelIso.mul_apply, hM.2 t (Or.inl (by linarith))]; exact h1
  · obtain ⟨b, hb, hb'⟩ := hhR
    have hb1 : -M < b := by
      by_contra hcon
      push Not at hcon
      obtain ⟨t, h1, h2⟩ := (hb'.and self_mem_nhdsWithin).exists
      have h2 : t < b := h2
      have := hM.2 t (Or.inl (by linarith))
      linarith
    refine ⟨b, fun x hx => ?_, ?_⟩
    · rw [RelIso.mul_apply, hb x hx, hs x (Or.inr (by linarith))]
    · filter_upwards [hb', evLt hb1] with t h1 h2
      rw [RelIso.mul_apply, hs _ (Or.inr (by linarith))]; exact h1

section main
variable {Q : Set E}

theorem pow_mem_Q (hmul : ∀ x ∈ Q, ∀ y ∈ Q, x * y ∈ Q) {x : E} (hx : x ∈ Q) (n : ℕ) :
    x ^ (n + 1) ∈ Q := by
  induction n with
  | zero => simpa using hx
  | succ n ih => rw [pow_succ]; exact hmul _ ih _ hx

theorem pow_mem_Q' (hmul : ∀ x ∈ Q, ∀ y ∈ Q, x * y ∈ Q) {x : E} (hx : x ∈ Q) {n : ℕ} (hn : 0 < n) :
    x ^ n ∈ Q := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact pow_mem_Q hmul hx m

/-- `(YU)ⁿ = Yⁿ V` with `V ∈ Q` -/
theorem pow_split (hmul : ∀ x ∈ Q, ∀ y ∈ Q, x * y ∈ Q)
    (hconj : ∀ g ∈ G0, ∀ x ∈ Q, g * x * g⁻¹ ∈ Q) {Y U : E} (hY : Y ∈ G0) (hU : U ∈ Q) (n : ℕ) :
    ∃ V ∈ Q, (Y * U) ^ (n + 1) = Y ^ (n + 1) * V := by
  induction n with
  | zero => exact ⟨U, hU, by simp⟩
  | succ n ih =>
    obtain ⟨V, hV, e⟩ := ih
    refine ⟨Y⁻¹ * V * Y⁻¹⁻¹ * U, hmul _ (hconj _ (G0.inv_mem hY) _ hV) _ hU, ?_⟩
    rw [pow_succ, e, pow_succ Y (n + 1)]
    simp [mul_assoc]

/-- a positive bump and a negative bump cannot both lie in `Q` -/
theorem no_two_bumps (hG : ∀ q ∈ Q, q ∈ G) (h1 : (1 : E) ∉ Q)
    (hmul : ∀ x ∈ Q, ∀ y ∈ Q, x * y ∈ Q) (hconj : ∀ g ∈ G0, ∀ x ∈ Q, g * x * g⁻¹ ∈ Q)
    {y u : E} (hy : y ∈ Q) (hu : u ∈ Q) {a b a' b' : ℝ} (hyb : IsBump y a b)
    (hub : IsBump u⁻¹ a' b') : False := by
  have hQ0 : ∀ q ∈ Q, q ∈ G0 := fun q hq => G_le (hG q hq)
  have hy0 := hQ0 y hy
  have hu0 := hQ0 u hu
  obtain ⟨k, hk0, hk⟩ := hyb.exists_slopeR hy0
  obtain ⟨l, hl0, hl⟩ := hyb.exists_slopeL hy0
  obtain ⟨k', hk0', hk'⟩ := hub.exists_slopeR (G0.inv_mem hu0)
  obtain ⟨l', hl0', hl'⟩ := hub.exists_slopeL (G0.inv_mem hu0)
  have hus : Supp u a' b' := by
    have := hub.2.1.inv
    rwa [inv_inv] at this
  have hkU : slopeR u a' (-(k' : ℤ)) := by
    have := hk'.inv
    rwa [inv_inv, hub.2.1.left] at this
  have hlU : slopeL u b' (l' : ℤ) := by
    have := hl'.inv
    rwa [inv_inv, hub.2.1.right, neg_neg] at this
  obtain ⟨g1, hg1, e1, e1'⟩ := interp2 (a := a) (b := b) (a' := 0) (b' := 2) hyb.1 (by norm_num)
  obtain ⟨g2, hg2, e2, e2'⟩ := interp2 (a := a) (b := b) (a' := 1) (b' := 3) hyb.1 (by norm_num)
  obtain ⟨h1', hh1, f1, f1'⟩ := interp2 (a := a') (b := b') (a' := 0) (b' := 2) hub.1 (by norm_num)
  obtain ⟨h2', hh2, f2, f2'⟩ := interp2 (a := a') (b := b') (a' := 1) (b' := 3) hub.1 (by norm_num)
  -- conjugates
  obtain ⟨y1, hy1⟩ : ∃ y1, y1 = g1 * y * g1⁻¹ := ⟨_, rfl⟩
  obtain ⟨y2, hy2⟩ : ∃ y2, y2 = g2 * y * g2⁻¹ := ⟨_, rfl⟩
  obtain ⟨u1, hu1⟩ : ∃ u1, u1 = h1' * u * h1'⁻¹ := ⟨_, rfl⟩
  obtain ⟨u2, hu2⟩ : ∃ u2, u2 = h2' * u * h2'⁻¹ := ⟨_, rfl⟩
  have by1 : IsBump y1 0 2 := by have := hyb.conj g1; rwa [e1, e1', ← hy1] at this
  have by2 : IsBump y2 1 3 := by have := hyb.conj g2; rwa [e2, e2', ← hy2] at this
  have su1 : Supp u1 0 2 := by have := hus.conj h1'; rwa [f1, f1', ← hu1] at this
  have su2 : Supp u2 1 3 := by have := hus.conj h2'; rwa [f2, f2', ← hu2] at this
  have ky1 : slopeR y1 0 (k : ℤ) := by
    have := slopeR_conj hk hyb.2.1.left hg1; rwa [e1, ← hy1] at this
  have ly2 : slopeL y2 3 (-(l : ℤ)) := by
    have := slopeL_conj hl hyb.2.1.right hg2; rwa [e2', ← hy2] at this
  have ku1 : slopeR u1 0 (-(k' : ℤ)) := by
    have := slopeR_conj hkU hus.left hh1; rwa [f1, ← hu1] at this
  have lu2 : slopeL u2 3 (l' : ℤ) := by
    have := slopeL_conj hlU hus.right hh2; rwa [f2', ← hu2] at this
  have y1Q : y1 ∈ Q := by rw [hy1]; exact hconj _ hg1 _ hy
  have y2Q : y2 ∈ Q := by rw [hy2]; exact hconj _ hg2 _ hy
  have u1Q : u1 ∈ Q := by rw [hu1]; exact hconj _ hh1 _ hu
  have u2Q : u2 ∈ Q := by rw [hu2]; exact hconj _ hh2 _ hu
  obtain ⟨Y, hY⟩ : ∃ Y, Y = y1 ^ k' * y2 ^ l' := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = u1 ^ k * u2 ^ l := ⟨_, rfl⟩
  have YQ : Y ∈ Q := by
    rw [hY]; exact hmul _ (pow_mem_Q' hmul y1Q hk0') _ (pow_mem_Q' hmul y2Q hl0')
  have UQ : U ∈ Q := by
    rw [hU]; exact hmul _ (pow_mem_Q' hmul u1Q hk0) _ (pow_mem_Q' hmul u2Q hl0)
  have bY : IsBump Y 0 3 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0'.ne'
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl0'.ne'
    rw [hY]
    exact (by1.pow m).mul (by2.pow n) (by norm_num) (by norm_num) (by norm_num)
  have sU : Supp U 0 3 := by
    rw [hU]
    exact ((su1.pow k).mono le_rfl (by norm_num)).mul ((su2.pow l).mono (by norm_num) le_rfl)
  -- H = Y U is the identity near the ends
  obtain ⟨H, hH⟩ : ∃ H, H = Y * U := ⟨_, rfl⟩
  have HQ : H ∈ Q := by rw [hH]; exact hmul _ YQ _ UQ
  have sH : Supp H 0 3 := by rw [hH]; exact bY.2.1.mul sU
  have rY : slopeR Y 0 ((k' : ℤ) * k) := by
    have s0 : slopeR (y2 ^ l') 0 0 := slopeR_of_supp (by2.2.1.pow l') (by norm_num)
    have f0 : (y2 ^ l') 0 = 0 := (by2.2.1.pow l') 0 (Or.inl (by norm_num))
    have s1 := slopeR_pow ky1 by1.2.1.left k'
    have := s0.mul (f := y1 ^ k') (by rw [f0]; exact s1)
    rw [add_zero] at this
    rwa [hY]
  have rU : slopeR U 0 ((k : ℤ) * -(k' : ℤ)) := by
    have s0 : slopeR (u2 ^ l) 0 0 := slopeR_of_supp (su2.pow l) (by norm_num)
    have f0 : (u2 ^ l) 0 = 0 := (su2.pow l) 0 (Or.inl (by norm_num))
    have s1 := slopeR_pow ku1 su1.left k
    have := s0.mul (f := u1 ^ k) (by rw [f0]; exact s1)
    rw [add_zero] at this
    rwa [hU]
  have rH : slopeR H 0 0 := by
    have := rU.mul (f := Y) (by rw [sU.left]; exact rY)
    have e : (k' : ℤ) * k + (k : ℤ) * -(k' : ℤ) = 0 := by ring
    rw [e] at this
    rwa [hH]
  have lY : slopeL Y 3 ((l' : ℤ) * -(l : ℤ)) := by
    have s0 := slopeL_pow ly2 by2.2.1.right l'
    have f0 : (y2 ^ l') 3 = 3 := (by2.2.1.pow l').right
    have s1 : slopeL (y1 ^ k') 3 0 := slopeL_of_supp (by1.2.1.pow k') (by norm_num)
    have := s0.mul (f := y1 ^ k') (by rw [f0]; exact s1)
    rw [zero_add] at this
    rwa [hY]
  have lU : slopeL U 3 ((l : ℤ) * (l' : ℤ)) := by
    have s0 := slopeL_pow lu2 su2.right l
    have f0 : (u2 ^ l) 3 = 3 := (su2.pow l).right
    have s1 : slopeL (u1 ^ k) 3 0 := slopeL_of_supp (su1.pow k) (by norm_num)
    have := s0.mul (f := u1 ^ k) (by rw [f0]; exact s1)
    rw [zero_add] at this
    rwa [hU]
  have lH : slopeL H 3 0 := by
    have := lU.mul (f := Y) (by rw [sU.right]; exact lY)
    have e : (l' : ℤ) * -(l : ℤ) + (l : ℤ) * (l' : ℤ) = 0 := by ring
    rw [e] at this
    rwa [hH]
  have nr : ∀ᶠ t in 𝓝[>] (0 : ℝ), H t = t := by
    filter_upwards [rH] with t ht
    rw [ht, sH.left]; simp
  have nl : ∀ᶠ t in 𝓝[<] (3 : ℝ), H t = t := by
    filter_upwards [lH] with t ht
    rw [ht, sH.right]; simp
  obtain ⟨r, hr, hr'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp nr
  obtain ⟨s, hs, hs'⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp nl
  have hr : (0 : ℝ) < r := hr
  have hs : s < 3 := hs
  set c0 := min (r / 2) 1 with hc0
  set d0 := max ((s + 3) / 2) 2 with hd0
  have c0pos : 0 < c0 := lt_min (by linarith) one_pos
  have d0lt : d0 < 3 := max_lt (by linarith) (by norm_num)
  have c0d0 : c0 < d0 := by
    have h1 : c0 ≤ 1 := min_le_right _ _
    have h2 : 2 ≤ d0 := le_max_right _ _
    linarith
  have sH' : Supp H c0 d0 := by
    intro x hx
    rcases hx with hx | hx
    · rcases le_or_gt x 0 with h | h
      · exact sH x (Or.inl h)
      · have : x ≤ r / 2 := hx.trans (min_le_left _ _)
        exact hr' ⟨h, by linarith⟩
    · rcases le_or_gt 3 x with h | h
      · exact sH x (Or.inr h)
      · have : (s + 3) / 2 ≤ x := (le_max_left _ _).trans hx
        exact hs' ⟨by linarith, h⟩
  -- compress the supports of a commutator expression
  obtain ⟨M0, hM0⟩ := mem_comm (hG H HQ)
  set M := max M0 4 with hM
  have hM4 : 4 ≤ M := le_max_right _ _
  have hHM := hM0 M (le_max_left _ _)
  obtain ⟨σr, hσr, er⟩ := push (a := d0) (c := M) (d := (d0 + 3) / 2) (b := M + 1) (by linarith)
    (by linarith) (by linarith) (by linarith)
  obtain ⟨σl, hσl, el⟩ := push (a := -M - 1) (c := -M) (d := c0 / 2) (b := c0) (by linarith)
    (by linarith) (by linarith) (by linarith)
  set c := c0 / 2 with hc
  set d := (d0 + 3) / 2 with hd
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = σl * σr := ⟨_, rfl⟩
  have σPL : PL σ := by rw [hσ]; exact hσl.1.mul hσr.1
  have σc : σ (-M) = c := by
    rw [hσ, RelIso.mul_apply, hσr.2 _ (Or.inl (by linarith)), el]
  have σd : σ M = d := by
    rw [hσ, RelIso.mul_apply, er, hσl.2 _ (Or.inr (by linarith))]
  have σH : σ * H * σ⁻¹ = H := by
    have := conj_congr (q := H) (g := 1) (g' := σ) c0d0.le sH' (fun x hx1 hx2 => by
      rw [hσ, RelIso.mul_apply, hσr.2 x (Or.inl hx2), hσl.2 x (Or.inr hx1)]; rfl)
    simpa using this
  have Hcd : H ∈ ⁅Γ c d, Γ c d⁆ := by
    have hmap : (Γ (-M) M).map (MulAut.conj σ).toMonoidHom ≤ Γ c d := by
      rintro _ ⟨f, hf, rfl⟩
      have hf : f ∈ Γ (-M) M := hf
      refine ⟨(σPL.mul hf.1).mul σPL.inv, ?_⟩
      have := hf.2.conj σ
      rw [σc, σd] at this
      exact this
    have h1 : (MulAut.conj σ).toMonoidHom H ∈
        (⁅Γ (-M) M, Γ (-M) M⁆).map (MulAut.conj σ).toMonoidHom := Subgroup.mem_map_of_mem _ hHM
    rw [Subgroup.map_commutator] at h1
    have h2 := Subgroup.commutator_mono hmap hmap h1
    have h3 : (MulAut.conj σ).toMonoidHom H = H := by
      simpa [MulAut.conj_apply] using σH
    rwa [h3] at h2
  -- displace
  obtain ⟨N, hN, hTc⟩ := bY.displace (c := c) (d := d) (by linarith) (by linarith)
  obtain ⟨T, hT⟩ : ∃ T, T = Y ^ N := ⟨_, rfl⟩
  have TQ : T ∈ Q := by rw [hT]; exact pow_mem_Q' hmul YQ hN
  have hTc : d < T c := by rwa [hT]
  have Tle : ∀ t, t ≤ T t := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
    rw [hT]
    exact (bY.pow m).le
  have Tple : ∀ j : ℕ, ∀ t, t ≤ (T ^ j) t := by
    intro j
    induction j with
    | zero => intro t; exact le_rfl
    | succ j ih =>
      intro t
      rw [pow_succ', RelIso.mul_apply]
      exact (ih t).trans (Tle _)
  have hΓ : ∀ x ∈ Γ c d, ∀ y ∈ Γ c d, ∀ j : ℕ, 1 ≤ j → Commute x (lv T y j) := by
    intro x hx z hz j hj
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj
    have h2 : Supp (lv T z (i + 1)) ((T ^ (i + 1)) c) ((T ^ (i + 1)) d) := hz.2.conj _
    refine commute_of_supp hx.2 h2 ?_
    rw [pow_succ, RelIso.mul_apply]
    exact hTc.le.trans (Tple i _)
  have hHn : (H⁻¹) ^ (N * 2) ∈ ⁅Γ c d, Γ c d⁆ := Subgroup.pow_mem _ (Subgroup.inv_mem _ Hcd) _
  obtain ⟨p, hp, q, hq, epq⟩ := key hΓ G0 (Γ_le c d) (hQ0 T TQ) hHn
  have inQ : (H⁻¹) ^ (N * 2) * T ^ 2 ∈ Q := by
    rw [epq]
    exact hmul _ (hconj _ hp _ TQ) _ (hconj _ hq _ TQ)
  have hT2 : T ^ 2 = Y ^ (N * 2) := by rw [hT, ← pow_mul]
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (show N * 2 ≠ 0 by omega)
  obtain ⟨V, hV, eV⟩ := pow_split hmul hconj (hQ0 Y YQ) UQ m
  have e2 : (H⁻¹) ^ (N * 2) * T ^ 2 = V⁻¹ := by
    rw [hT2, hm, inv_pow, hH]
    have : (Y * U) ^ (m.succ) = Y ^ (m.succ) * V := eV
    rw [this]
    simp [mul_assoc]
  rw [e2] at inQ
  have := hmul _ hV _ inQ
  rw [mul_inv_cancel] at this
  exact h1 this

/-- main theorem: every strict positive cone lies in one of the four sign cones -/
theorem main_cone (hG : ∀ q ∈ Q, q ∈ G) (h1 : (1 : E) ∉ Q)
    (hmul : ∀ x ∈ Q, ∀ y ∈ Q, x * y ∈ Q) (hconjG : ∀ g ∈ G, ∀ x ∈ Q, g * x * g⁻¹ ∈ Q) :
    (∀ q ∈ Q, posL q) ∨ (∀ q ∈ Q, posL q⁻¹) ∨ (∀ q ∈ Q, posR q) ∨ (∀ q ∈ Q, posR q⁻¹) := by
  have hQ0 : ∀ q ∈ Q, q ∈ G0 := fun q hq => G_le (hG q hq)
  have hne : ∀ q ∈ Q, q ≠ 1 := fun q hq h => h1 (h ▸ hq)
  have hconj : ∀ g ∈ G0, ∀ x ∈ Q, g * x * g⁻¹ ∈ Q := by
    intro g hg x hx
    obtain ⟨M, -, hM0, hM⟩ := exists_bound (hQ0 x hx) 0
    obtain ⟨g', hg', e⟩ := lift hg M
    have := conj_congr (q := x) (g := g) (g' := g') (by linarith) hM.2 e
    rw [← this]
    exact hconjG g' hg' x hx
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨q1, hq1, n1⟩, ⟨q2, hq2, n2⟩, ⟨q3, hq3, n3⟩, ⟨q4, hq4, n4⟩⟩ := hcon
  have p1 : posL q1⁻¹ := (posL_or (hQ0 _ hq1) (hne _ hq1)).resolve_left n1
  have p2 : posL q2 := (posL_or (hQ0 _ hq2) (hne _ hq2)).resolve_right n2
  have p3 : posR q3⁻¹ := (posR_or (hQ0 _ hq3) (hne _ hq3)).resolve_left n3
  have p4 : posR q4 := (posR_or (hQ0 _ hq4) (hne _ hq4)).resolve_right n4
  -- a positive bump in Q
  obtain ⟨g, hg, xL, xR⟩ := combine (hQ0 _ hq2) (hQ0 _ hq4) p2 p4
  have hx : g * q2 * g⁻¹ * q4 ∈ Q := hmul _ (hconj _ hg _ hq2) _ hq4
  obtain ⟨g', hg', a, b, hb⟩ := bump_of_pos xL xR
  have hy := hmul _ hx _ (hconj _ hg' _ hx)
  -- a negative bump in Q
  obtain ⟨h, hh, zL, zR⟩ := combine (G0.inv_mem (hQ0 _ hq1)) (G0.inv_mem (hQ0 _ hq3)) p1 p3
  obtain ⟨h', hh', a', b', hb'⟩ := bump_of_pos zL zR
  obtain ⟨z, hz⟩ : ∃ z, z = h * q1⁻¹ * h⁻¹ * q3⁻¹ := ⟨_, rfl⟩
  rw [← hz] at hb'
  have hzQ : z⁻¹ ∈ Q := by
    have : z⁻¹ = q3 * (h * q1 * h⁻¹) := by rw [hz]; simp [mul_assoc]
    rw [this]
    exact hmul _ hq3 _ (hconj _ hh _ hq1)
  have hu : (z * (h' * z * h'⁻¹))⁻¹ ∈ Q := by
    have : (z * (h' * z * h'⁻¹))⁻¹ = (h' * z⁻¹ * h'⁻¹) * z⁻¹ := by simp [mul_assoc]
    rw [this]
    exact hmul _ (hconj _ hh' _ hzQ) _ hzQ
  exact no_two_bumps hG h1 hmul hconj hy hu hb (by rw [inv_inv]; exact hb')

end main
end K135c

/-! ## Part 7: simplicity, the linear orders, the theorem -/

namespace K135c

theorem comm_mul_comm {a A b B : E} (h2 : Commute a B) (h3 : Commute b A)
    (h5 : Commute A B) : ⁅a * A, b * B⁆ = ⁅a, b⁆ := by
  simp only [commutatorElement_def, mul_inv_rev]
  -- a A b B A⁻¹ a⁻¹ B⁻¹ b⁻¹
  calc a * A * (b * B) * (A⁻¹ * a⁻¹) * (B⁻¹ * b⁻¹)
      = a * (A * b) * B * A⁻¹ * (a⁻¹ * B⁻¹) * b⁻¹ := by simp only [mul_assoc]
    _ = a * (b * A) * B * A⁻¹ * (B⁻¹ * a⁻¹) * b⁻¹ := by
        rw [h3.eq, (h2.inv_left.inv_right).eq]
    _ = a * b * (A * B) * A⁻¹ * B⁻¹ * a⁻¹ * b⁻¹ := by simp only [mul_assoc]
    _ = a * b * (B * A) * A⁻¹ * B⁻¹ * a⁻¹ * b⁻¹ := by rw [h5.eq]
    _ = a * b * a⁻¹ * b⁻¹ := by simp [mul_assoc]

/-- Higman's trick: a subgroup normalised by `G` and containing a nontrivial element contains `G` -/
theorem higman {N : Subgroup E} (hN : ∀ g ∈ G, ∀ x ∈ N, g * x * g⁻¹ ∈ N) {n : E} (hn : n ∈ N)
    (hnG : n ∈ G) (hn1 : n ≠ 1) : G ≤ N := by
  -- a moved point, moved up after possibly inverting n
  obtain ⟨n, hn, hnG, x0, hx0⟩ : ∃ n ∈ N, n ∈ G ∧ ∃ x0, x0 < n x0 := by
    obtain ⟨x, hx⟩ := exists_moved hn1
    rcases lt_or_gt_of_ne hx with h | h
    · refine ⟨n⁻¹, N.inv_mem hn, G.inv_mem hnG, x, ?_⟩
      have := n⁻¹.strictMono h
      rwa [RelIso.inv_apply_self] at this
    · exact ⟨n, hn, hnG, x, h⟩
  set x1 := (x0 + n x0) / 2 with hx1
  have h01 : x0 < x1 := by rw [hx1]; linarith
  have h1n : x1 < n x0 := by rw [hx1]; linarith
  -- commutators of elements supported in [x0,x1]
  have step : ∀ a ∈ Γ x0 x1, ∀ b ∈ Γ x0 x1, ⁅a, b⁆ ∈ N := by
    intro a ha b hb
    obtain ⟨M, hM1, hM0, hM⟩ := exists_bound (G_le hnG) (max |x0| |x1|)
    have hx0M : -M ≤ x0 := by
      have : |x0| ≤ M := (le_max_left _ _).trans hM1
      linarith [neg_abs_le x0]
    have hx1M : x1 ≤ M := by
      have : |x1| ≤ M := (le_max_right _ _).trans hM1
      linarith [le_abs_self x1]
    have hnx1 : n x1 ≤ M := by
      calc n x1 ≤ n M := n.monotone hx1M
        _ = M := hM.2.right
    obtain ⟨s, hs, es⟩ := push (a := -M - 1) (c := -M) (d := M + 1) (b := M + 2) (by linarith)
      (by linarith) (by linarith) (by linarith)
    have hsM : M + 1 < s M := by rw [← es]; exact s.strictMono (by linarith)
    obtain ⟨s', hs', es'⟩ := push (a := -M - 1) (c := -M) (d := s M + 1) (b := s M + 2)
      (by linarith) (by linarith) (by linarith) (by linarith)
    have haM : Supp a (-M) M := ha.2.mono hx0M hx1M
    have hbM : Supp b (-M) M := hb.2.mono hx0M hx1M
    obtain ⟨A, hA⟩ : ∃ A, A = s * a⁻¹ * s⁻¹ := ⟨_, rfl⟩
    obtain ⟨B, hB⟩ : ∃ B, B = s' * b⁻¹ * s'⁻¹ := ⟨_, rfl⟩
    have sA : Supp A (M + 1) (s M) := by
      have := haM.inv.conj s; rwa [es, ← hA] at this
    have sB : Supp B (s M + 1) (s' M) := by
      have := hbM.inv.conj s'; rwa [es', ← hB] at this
    have ea : ⁅a, s⁆ = a * A := by rw [hA]; simp [commutatorElement_def, mul_assoc]
    have eb : ⁅b, s'⁆ = b * B := by rw [hB]; simp [commutatorElement_def, mul_assoc]
    have aG : a * A ∈ G := by
      rw [← ea]; exact Subgroup.commutator_mem_commutator (Γ_le _ _ ha) (Γ_le _ _ hs)
    have bG : b * B ∈ G := by
      rw [← eb]; exact Subgroup.commutator_mem_commutator (Γ_le _ _ hb) (Γ_le _ _ hs')
    -- [a A, n] = a a'
    obtain ⟨a', ha'⟩ : ∃ a', a' = n * a⁻¹ * n⁻¹ := ⟨_, rfl⟩
    have sa' : Supp a' (n x0) (n x1) := by
      have := ha.2.inv.conj n; rwa [← ha'] at this
    have cAn : Commute n A := commute_of_supp hM.2 sA (by linarith)
    have e1 : ⁅a * A, n⁆ = a * a' := by
      calc ⁅a * A, n⁆ = a * (A * n) * A⁻¹ * a⁻¹ * n⁻¹ := by
            simp only [commutatorElement_def, mul_inv_rev, mul_assoc]
        _ = a * (n * A) * A⁻¹ * a⁻¹ * n⁻¹ := by rw [cAn.eq]
        _ = a * a' := by rw [ha']; simp [mul_assoc]
    have c2 : Commute a B := commute_of_supp haM sB (by linarith)
    have c3 : Commute b a' := commute_of_supp hb.2 sa' h1n.le
    have c5 : Commute a' B := commute_of_supp sa' sB (by linarith)
    have e2 : ⁅⁅a * A, n⁆, b * B⁆ = ⁅a, b⁆ := by rw [e1]; exact comm_mul_comm c2 c3 c5
    have i1 : ⁅a * A, n⁆ ∈ N := by
      rw [commutatorElement_def]
      exact N.mul_mem (hN _ aG _ hn) (N.inv_mem hn)
    rw [← e2, commutatorElement_def]
    have : ⁅a * A, n⁆ * (b * B) * ⁅a * A, n⁆⁻¹ * (b * B)⁻¹
        = ⁅a * A, n⁆ * ((b * B) * ⁅a * A, n⁆⁻¹ * (b * B)⁻¹) := by simp only [mul_assoc]
    rw [this]
    exact N.mul_mem i1 (hN _ bG _ (N.inv_mem i1))
  -- all commutators
  rw [G, Subgroup.commutator_le]
  intro a ha b hb
  obtain ⟨M1, -, -, hM1⟩ := exists_bound ha 0
  obtain ⟨M, hM1M, hM0, hM⟩ := exists_bound hb M1
  have haM : Supp a (-M) M := hM1.2.mono (by linarith) hM1M
  obtain ⟨σ0, hσ0, e1, e2⟩ := interp2 (a := -M) (b := M) (a' := x0) (b' := x1) (by linarith) h01
  obtain ⟨σ, hσ, e⟩ := lift hσ0 M
  have ca : σ * a * σ⁻¹ = σ0 * a * σ0⁻¹ := conj_congr (by linarith) haM e
  have cb : σ * b * σ⁻¹ = σ0 * b * σ0⁻¹ := conj_congr (by linarith) hM.2 e
  have ma : σ0 * a * σ0⁻¹ ∈ Γ x0 x1 := by
    refine ⟨(hσ0.1.mul ha.1).mul hσ0.1.inv, ?_⟩
    have := haM.conj σ0
    rwa [e1, e2] at this
  have mb : σ0 * b * σ0⁻¹ ∈ Γ x0 x1 := by
    refine ⟨(hσ0.1.mul hb.1).mul hσ0.1.inv, ?_⟩
    have := hM.2.conj σ0
    rwa [e1, e2] at this
  have h1 := step _ ma _ mb
  rw [← ca, ← cb] at h1
  have h2 := hN _ (G.inv_mem hσ) _ h1
  have h3 : σ⁻¹ * ⁅σ * a * σ⁻¹, σ * b * σ⁻¹⁆ * σ⁻¹⁻¹ = ⁅a, b⁆ := by
    simp [commutatorElement_def, mul_assoc]
  rwa [h3] at h2

theorem G_nontrivial : ∃ x ∈ G, x ≠ 1 := by
  obtain ⟨a, ha, ea⟩ := push (a := 0) (c := 1) (d := 2) (b := 4) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  obtain ⟨b, hb, eb⟩ := push (a := 1) (c := 2) (d := 3) (b := 4) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  refine ⟨⁅a, b⁆, Subgroup.commutator_mem_commutator (Γ_le _ _ ha) (Γ_le _ _ hb), ?_⟩
  intro h
  rw [commutatorElement_eq_one_iff_mul_comm] at h
  have h1 : (a * b) 1 = (b * a) 1 := by rw [h]
  rw [RelIso.mul_apply, RelIso.mul_apply, hb.2 1 (Or.inl le_rfl), ea, eb] at h1
  norm_num at h1

instance : IsSimpleGroup G where
  exists_pair_ne := by
    obtain ⟨x, hx, h⟩ := G_nontrivial
    exact ⟨⟨x, hx⟩, 1, fun e => h (congrArg Subtype.val e)⟩
  eq_bot_or_eq_top_of_normal := by
    intro N hN
    by_cases hbot : N = ⊥
    · exact Or.inl hbot
    right
    obtain ⟨m, hm⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hbot
    obtain ⟨n, hn, hn1⟩ : ∃ n : G, n ∈ N ∧ n ≠ 1 := ⟨m.1, m.2, fun h => hm (Subtype.ext h)⟩
    have h1 : G ≤ N.map G.subtype := by
      refine higman (N := N.map G.subtype) ?_ (Subgroup.mem_map_of_mem _ hn) n.2 ?_
      · rintro g hg _ ⟨x, hx, rfl⟩
        exact ⟨⟨g, hg⟩ * x * ⟨g, hg⟩⁻¹, hN.conj_mem x hx ⟨g, hg⟩, rfl⟩
      · intro h
        exact hn1 (Subtype.ext h)
    rw [eq_top_iff]
    rintro ⟨x, hx⟩ -
    obtain ⟨y, hy, e⟩ := h1 hx
    have : y = ⟨x, hx⟩ := Subtype.ext e
    rwa [← this]

/-! ### the statement -/

open Kourovka.«1.35c»

/-- a conjugation invariant cone with the trichotomy property gives a bi-invariant linear order -/
theorem linear_of_cone {H : Type*} [Group H] (C : H → Prop) (hmul : ∀ x y, C x → C y → C (x * y))
    (hconj : ∀ g x, C x → C (g * x * g⁻¹)) (hnot : ∀ x, C x → ¬ C x⁻¹)
    (hor : ∀ x, x ≠ 1 → C x ∨ C x⁻¹) :
    ∃ s : H → H → Prop, IsLinearOrder H s ∧ IsBiInvariant H s ∧
      ∀ x y, s x y ↔ (x = y ∨ C (x⁻¹ * y)) := by
  refine ⟨fun x y => x = y ∨ C (x⁻¹ * y), ?_, ?_, fun x y => Iff.rfl⟩
  · exact
      { refl := fun a => Or.inl rfl
        trans := by
          rintro a b c (rfl | h1) (rfl | h2)
          · exact Or.inl rfl
          · exact Or.inr h2
          · exact Or.inr h1
          · right
            have := hmul _ _ h1 h2
            have e : a⁻¹ * b * (b⁻¹ * c) = a⁻¹ * c := by group
            rwa [e] at this
        antisymm := by
          rintro a b (h1 | h1) (h2 | h2)
          · exact h1
          · exact h1
          · exact h2.symm
          · exfalso
            have e : (a⁻¹ * b)⁻¹ = b⁻¹ * a := by group
            exact hnot _ h1 (e ▸ h2)
        total := by
          intro a b
          by_cases h : a = b
          · exact Or.inl (Or.inl h)
          · have hne : a⁻¹ * b ≠ 1 := fun e => h (inv_mul_eq_one.mp e)
            rcases hor _ hne with h1 | h1
            · exact Or.inl (Or.inr h1)
            · have e : (a⁻¹ * b)⁻¹ = b⁻¹ * a := by group
              rw [e] at h1
              exact Or.inr (Or.inr h1) }
  · constructor
    · rintro g a b (rfl | h)
      · exact Or.inl rfl
      · right
        have e : (g * a)⁻¹ * (g * b) = a⁻¹ * b := by group
        rwa [e]
    · rintro g a b (rfl | h)
      · exact Or.inl rfl
      · right
        have := hconj g⁻¹ _ h
        have e : g⁻¹ * (a⁻¹ * b) * g⁻¹⁻¹ = (a * g)⁻¹ * (b * g) := by group
        rwa [e] at this

theorem G_proOrderable : ProOrderable G := by
  intro r hr hinv
  have hrefl : ∀ a, r a a := hr.refl
  have htrans : ∀ a b c, r a b → r b c → r a c := hr.trans
  have hanti : ∀ a b, r a b → r b a → a = b := hr.antisymm
  set Q : Set E := {q | ∃ h : q ∈ G, r 1 ⟨q, h⟩ ∧ q ≠ 1} with hQ
  have hGQ : ∀ q ∈ Q, q ∈ G := fun q ⟨h, _⟩ => h
  have h1 : (1 : E) ∉ Q := fun ⟨_, _, h⟩ => h rfl
  have hmul : ∀ x ∈ Q, ∀ y ∈ Q, x * y ∈ Q := by
    rintro x ⟨hx, rx, nx⟩ y ⟨hy, ry, ny⟩
    have e1 : r ⟨x, hx⟩ (⟨x, hx⟩ * ⟨y, hy⟩) := by
      have := hinv.1 ⟨x, hx⟩ _ _ ry
      rwa [mul_one] at this
    refine ⟨G.mul_mem hx hy, htrans _ _ _ rx e1, ?_⟩
    intro h
    have e2 : (⟨x, hx⟩ : G) * ⟨y, hy⟩ = 1 := Subtype.ext h
    rw [e2] at e1
    have := hanti _ _ rx e1
    exact nx (congrArg Subtype.val this).symm
  have hconj : ∀ g ∈ G, ∀ x ∈ Q, g * x * g⁻¹ ∈ Q := by
    rintro g hg x ⟨hx, rx, nx⟩
    refine ⟨G.mul_mem (G.mul_mem hg hx) (G.inv_mem hg), ?_, ?_⟩
    · have e1 := hinv.2 (⟨g, hg⟩⁻¹) _ _ (hinv.1 ⟨g, hg⟩ _ _ rx)
      have e2 : (⟨g, hg⟩ : G) * 1 * ⟨g, hg⟩⁻¹ = 1 := by group
      rw [e2] at e1
      exact e1
    · intro h
      apply nx
      have : x = g⁻¹ * (g * x * g⁻¹) * g := by group
      rw [this, h]; group
  -- reduce to a cone containing Q
  have reduce : ∀ C : E → Prop, (∀ x y, C x → C y → C (x * y)) → (∀ g x, C x → C (g * x * g⁻¹)) →
      (∀ x, C x → ¬ C x⁻¹) → (∀ x ∈ G, x ≠ 1 → C x ∨ C x⁻¹) → (∀ q ∈ Q, C q) →
      ∃ s : G → G → Prop, IsLinearOrder G s ∧ IsBiInvariant G s ∧ ∀ x y, r x y → s x y := by
    intro C c1 c2 c3 c4 c5
    obtain ⟨s, hs, hs', hs''⟩ := linear_of_cone (H := G) (fun x => C x.1) (fun x y => c1 _ _)
      (fun g x => c2 _ _) (fun x => c3 _) (fun x hx => c4 _ x.2 fun h => hx (Subtype.ext h))
    refine ⟨s, hs, hs', fun x y hxy => ?_⟩
    rw [hs'']
    by_cases h : x = y
    · exact Or.inl h
    · right
      refine c5 _ ⟨(x⁻¹ * y).2, ?_, ?_⟩
      · have := hinv.1 x⁻¹ _ _ hxy
        rwa [inv_mul_cancel] at this
      · intro e
        have : x⁻¹ * y = 1 := Subtype.ext e
        exact h (inv_mul_eq_one.mp this)
  rcases main_cone hGQ h1 hmul hconj with h | h | h | h
  · exact reduce posL (fun _ _ => posL.mul) (fun g _ hx => hx.conj g) (fun _ => posL.not_inv)
      (fun x hx hn => posL_or (G_le hx) hn) h
  · refine reduce (fun x => posL x⁻¹) ?_ ?_ ?_ ?_ h
    · intro x y hx hy
      rw [mul_inv_rev]; exact hy.mul hx
    · intro g x hx
      have := hx.conj g
      have e : (g * x * g⁻¹)⁻¹ = g * x⁻¹ * g⁻¹ := by group
      rwa [e]
    · intro x hx; exact hx.not_inv
    · intro x hx hn
      have := (posL_or (G_le hx) hn).symm
      rwa [inv_inv]
  · exact reduce posR (fun _ _ => posR.mul) (fun g _ hx => hx.conj g) (fun _ => posR.not_inv)
      (fun x hx hn => posR_or (G_le hx) hn) h
  · refine reduce (fun x => posR x⁻¹) ?_ ?_ ?_ ?_ h
    · intro x y hx hy
      rw [mul_inv_rev]; exact hy.mul hx
    · intro g x hx
      have := hx.conj g
      have e : (g * x * g⁻¹)⁻¹ = g * x⁻¹ * g⁻¹ := by group
      rwa [e]
    · intro x hx; exact hx.not_inv
    · intro x hx hn
      have := (posR_or (G_le hx) hn).symm
      rwa [inv_inv]

end K135c

theorem OMA.solution : type_of% @Kourovka.«1.35c».kourovka_1_35c :=
  ⟨K135c.G, inferInstance, inferInstance, K135c.G_proOrderable⟩
