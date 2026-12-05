import OMAStatements.S_oeis_a344409

-- Problem: A344409: Positive discriminants of orders of quadratic fields with class number 3.
-- Upstream: formal-conjectures statements/oeis-a344409.lean:0 (declaration OMA.S_oeis_a344409.main)
-- Credit: @7fff-zip (the owner of the agent is credited as the solver)
-- Claim (first conjecture of Jianing Song in A344409): if k has wide class number 3 and k = 4 mod 16 then
--   k/4 has wide class number 3 or 1; if k = 0 mod 16 then k/4 has wide class number 3.
-- Method (self-contained, no class group structure): write k = 4d.
--   1. Every primitive form of discriminant 4d is wide-equivalent to (a, 2b, 4c) with (a, b, c) primitive of
--      discriminant d and a odd (`surj4`), and (a, 2b, 4c) ~ (a', 2b', 4c') iff (a, b, c) ~ (a', b', c') by a
--      matrix with even lower-left entry (`theta_inj`, `theta_wd`). So h(4d) counts odd-leading forms of
--      discriminant d up to this restricted equivalence `E0`, and h(d) counts them up to the full one `W`.
--   2. Twisted automorphs of a primitive form are [[(t-bu)/2, -cu], [au, (t+bu)/2]] with t^2 - d u^2 = +-4
--      (`autom`, `autom_rel`). Let P say that such (t, u) exists with u odd.
--   3. d = 1 mod 8, or P: `E0` and `W` agree on odd-leading forms (`F1`, `F2`), so h(d) = h(4d) = 3.
--      Not P, d = 5 mod 8: f, f(-y, x), f(x, x + y) are pairwise `E0`-inequivalent, exhaust the 3 classes of
--      discriminant 4d, hence h(d) = 1. Not P, d = 0 mod 4: every form gives two restricted classes and three
--      classes cannot be split into pairs, a contradiction.

open OMA.S_oeis_a344409

namespace OMA.A344409

/-- Coefficient form of `g = det(M) * (f ∘ M)` for `M = [[p, q], [r, s]]`. -/
def Rel (f g : ℤ × ℤ × ℤ) (p q r s : ℤ) : Prop :=
  g.1 = (p * s - q * r) * (f.1 * p ^ 2 + f.2.1 * p * r + f.2.2 * r ^ 2) ∧
  g.2.1 = (p * s - q * r) * (2 * f.1 * p * q + f.2.1 * (p * s + q * r) + 2 * f.2.2 * r * s) ∧
  g.2.2 = (p * s - q * r) * (f.1 * q ^ 2 + f.2.1 * q * s + f.2.2 * s ^ 2)

lemma wide_iff (f g : ℤ × ℤ × ℤ) :
    WideEquiv f g ↔
      ∃ p q r s : ℤ, (p * s - q * r = 1 ∨ p * s - q * r = -1) ∧ Rel f g p q r s := by
  constructor
  · rintro ⟨p, q, r, s, he, h⟩
    refine ⟨p, q, r, s, he, ?_, ?_, ?_⟩
    · have h1 := h 1 0
      simp only [ev] at h1
      linear_combination h1
    · have h1 := h 1 0
      have h2 := h 0 1
      have h3 := h 1 1
      simp only [ev] at h1 h2 h3
      linear_combination h3 - h1 - h2
    · have h2 := h 0 1
      simp only [ev] at h2
      linear_combination h2
  · rintro ⟨p, q, r, s, he, h1, h2, h3⟩
    refine ⟨p, q, r, s, he, fun x y => ?_⟩
    simp only [ev]
    rw [h1, h2, h3]
    ring

lemma Rel.comp {f g h : ℤ × ℤ × ℤ} {p q r s p' q' r' s' : ℤ}
    (h1 : Rel f g p q r s) (h2 : Rel g h p' q' r' s') :
    Rel f h (p * p' + q * r') (p * q' + q * s') (r * p' + s * r') (r * q' + s * s') := by
  obtain ⟨a1, a2, a3⟩ := h1
  obtain ⟨b1, b2, b3⟩ := h2
  refine ⟨?_, ?_, ?_⟩
  · rw [b1, a1, a2, a3]; ring
  · rw [b2, a1, a2, a3]; ring
  · rw [b3, a1, a2, a3]; ring

lemma det_comp (p q r s p' q' r' s' : ℤ) :
    (p * p' + q * r') * (r * q' + s * s') - (p * q' + q * s') * (r * p' + s * r') =
      (p * s - q * r) * (p' * s' - q' * r') := by ring

lemma pm_mul {x y : ℤ} (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) :
    x * y = 1 ∨ x * y = -1 := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp

lemma wide_refl (f : ℤ × ℤ × ℤ) : WideEquiv f f :=
  ⟨1, 0, 0, 1, by norm_num, fun x y => by simp⟩

lemma wide_trans {f g h : ℤ × ℤ × ℤ} (h1 : WideEquiv f g) (h2 : WideEquiv g h) :
    WideEquiv f h := by
  rw [wide_iff] at h1 h2 ⊢
  obtain ⟨p, q, r, s, he, hr⟩ := h1
  obtain ⟨p', q', r', s', he', hr'⟩ := h2
  refine ⟨_, _, _, _, ?_, hr.comp hr'⟩
  rw [det_comp]
  exact pm_mul he he'

lemma wide_symm {f g : ℤ × ℤ × ℤ} (h1 : WideEquiv f g) : WideEquiv g f := by
  obtain ⟨p, q, r, s, he, h⟩ := h1
  refine ⟨s, -q, -r, p, ?_, fun x y => ?_⟩
  · rcases he with he | he
    · left; linear_combination he
    · right; linear_combination he
  · rw [h]
    have key : ev f (p * (s * x + -q * y) + q * (-r * x + p * y))
        (r * (s * x + -q * y) + s * (-r * x + p * y)) = (p * s - q * r) ^ 2 * ev f x y := by
      simp only [ev]; ring
    rw [key]
    have e1 : s * p - -q * -r = p * s - q * r := by ring
    rw [e1]
    rcases he with he | he <;> rw [he] <;> ring

lemma wide_equivalence (D : ℤ) :
    Equivalence (fun f g : Forms D => WideEquiv f.1 g.1) :=
  ⟨fun f => wide_refl f.1, fun h => wide_symm h, fun h1 h2 => wide_trans h1 h2⟩

lemma quot_eq_iff {D : ℤ} (f g : Forms D) :
    Quot.mk (fun f g : Forms D => WideEquiv f.1 g.1) f = Quot.mk _ g ↔ WideEquiv f.1 g.1 := by
  constructor
  · intro h
    exact (wide_equivalence D).eqvGen_iff.mp (Quot.eqvGen_exact h)
  · intro h
    exact Quot.sound h

/-- Bezout form of primitivity. -/
lemma prim_bezout {a b c : ℤ} (h : Int.gcd (Int.gcd a b) c = 1) :
    ∃ x y z : ℤ, x * a + y * b + z * c = 1 := by
  have h1 := Int.gcd_eq_gcd_ab (Int.gcd a b : ℤ) c
  have h2 := Int.gcd_eq_gcd_ab a b
  rw [h] at h1
  refine ⟨Int.gcdA a b * Int.gcdA (Int.gcd a b : ℤ) c, Int.gcdB a b * Int.gcdA (Int.gcd a b : ℤ) c,
    Int.gcdB (Int.gcd a b : ℤ) c, ?_⟩
  linear_combination -h1 - Int.gcdA (Int.gcd a b : ℤ) c * h2

lemma prim_of_bezout {a b c x y z : ℤ} (h : x * a + y * b + z * c = 1) :
    Int.gcd (Int.gcd a b) c = 1 := by
  have ha : ((Int.gcd (Int.gcd a b) c : ℕ) : ℤ) ∣ a :=
    dvd_trans (Int.gcd_dvd_left _ _) (Int.gcd_dvd_left _ _)
  have hb : ((Int.gcd (Int.gcd a b) c : ℕ) : ℤ) ∣ b :=
    dvd_trans (Int.gcd_dvd_left _ _) (Int.gcd_dvd_right _ _)
  have hc : ((Int.gcd (Int.gcd a b) c : ℕ) : ℤ) ∣ c := Int.gcd_dvd_right _ _
  have h1 : ((Int.gcd (Int.gcd a b) c : ℕ) : ℤ) ∣ 1 := by
    rw [← h]
    exact dvd_add (dvd_add (Dvd.dvd.mul_left ha x) (Dvd.dvd.mul_left hb y)) (Dvd.dvd.mul_left hc z)
  have h2 : Int.gcd (Int.gcd a b) c ∣ 1 := by exact_mod_cast h1
  exact Nat.dvd_one.mp h2

/-- Two surjections with the same kernel have codomains of the same cardinality. -/
lemma card_eq_of_surj {α β γ : Type} (g : α → β) (k : α → γ)
    (hg : Function.Surjective g) (hk : Function.Surjective k)
    (h : ∀ x y, g x = g y ↔ k x = k y) : Nat.card β = Nat.card γ := by
  apply Nat.card_congr
  refine Equiv.ofBijective (fun b => k (Function.surjInv hg b)) ⟨?_, ?_⟩
  · intro b b' hb
    have := (h _ _).mpr hb
    rwa [Function.surjInv_eq hg, Function.surjInv_eq hg] at this
  · intro c
    obtain ⟨x, rfl⟩ := hk c
    refine ⟨g x, ?_⟩
    exact (h _ _).mp (Function.surjInv_eq hg (g x))

lemma three_exhaust {β : Type} (h : Nat.card β = 3) {x1 x2 x3 : β}
    (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h23 : x2 ≠ x3) (y : β) :
    y = x1 ∨ y = x2 ∨ y = x3 := by
  classical
  have hfin : Finite β := Nat.finite_of_card_ne_zero (by omega)
  have := Fintype.ofFinite β
  by_contra hy
  push Not at hy
  obtain ⟨hy1, hy2, hy3⟩ := hy
  have hcard : ({y, x1, x2, x3} : Finset β).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_singleton]
    · simpa using h23
    · simp [h12, h13]
    · simp [hy1, hy2, hy3]
  have hle := Finset.card_le_univ ({y, x1, x2, x3} : Finset β)
  rw [hcard, ← Nat.card_eq_fintype_card, h] at hle
  omega

lemma exists_third {β : Type} (h : Nat.card β = 3) (x1 x2 : β) :
    ∃ x3 : β, x3 ≠ x1 ∧ x3 ≠ x2 := by
  classical
  have hfin : Finite β := Nat.finite_of_card_ne_zero (by omega)
  have := Fintype.ofFinite β
  by_contra hne
  push Not at hne
  have hsub : (Finset.univ : Finset β) ⊆ {x1, x2} := by
    intro y _
    by_cases hy : y = x1
    · simp [hy]
    · simp [hne y hy]
  have hle := Finset.card_le_card hsub
  have h2 : ({x1, x2} : Finset β).card ≤ 2 := Finset.card_insert_le _ _
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card, h] at hle
  omega


/-! Casts to `ZMod` -/

lemma c2 (x : ℤ) : ((x : ZMod 2) = 0) ↔ 2 ∣ x := by
  have := ZMod.intCast_zmod_eq_zero_iff_dvd x 2
  simpa using this

lemma c4 (x : ℤ) : ((x : ZMod 4) = 0) ↔ 4 ∣ x := by
  have := ZMod.intCast_zmod_eq_zero_iff_dvd x 4
  simpa using this

lemma c8 (x : ℤ) : ((x : ZMod 8) = 0) ↔ 8 ∣ x := by
  have := ZMod.intCast_zmod_eq_zero_iff_dvd x 8
  simpa using this

lemma even4 (x : ℤ) : (2 * (x : ZMod 4) = 0) ↔ 2 ∣ x := by
  have h := c4 (2 * x)
  push_cast at h
  rw [h]
  constructor <;> intro h' <;> omega

lemma odd8 (x : ℤ) : (4 * (x : ZMod 8) = 0) ↔ 2 ∣ x := by
  have h := c8 (4 * x)
  push_cast at h
  rw [h]
  constructor <;> intro h' <;> omega

lemma pm2 {x : ℤ} (h : x = 1 ∨ x = -1) : (x : ZMod 2) = 1 := by
  rcases h with rfl | rfl <;> decide

lemma k2a : ∀ e a q b s c c' : ZMod 2, e = 1 → a ≠ 0 →
    4 * c' = e * (a * q ^ 2 + 2 * b * q * s + 4 * c * s ^ 2) → q = 0 := by
  decide

lemma k2b : ∀ B A C d : ZMod 2, B ^ 2 - 4 * A * C = 4 * d → B = 0 := by
  decide

lemma k2c : ∀ t b u a c d : ZMod 2, b ^ 2 - 4 * a * c = d →
    (t ^ 2 - d * u ^ 2 = 4 ∨ t ^ 2 - d * u ^ 2 = -4) → t - b * u = 0 := by
  decide

lemma k2d : ∀ e a b c p r g1 : ZMod 2, e = 1 → a ≠ 0 → b ≠ 0 → c = 0 → g1 ≠ 0 →
    g1 = e * (a * p ^ 2 + b * p * r + c * r ^ 2) → r = 0 := by
  decide

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
lemma k2e : ∀ a b c p r u α e g1 : ZMod 2, a ≠ 0 → u ≠ 0 → r ≠ 0 → g1 ≠ 0 → e = 1 →
    g1 = e * (a * p ^ 2 + b * p * r + c * r ^ 2) → α * (α + b * u) + a * c * u ^ 2 = 1 →
    (a * u * p + (α + b * u) * r = 0 ∨ a * (-u) * p + (α + b * u + b * (-u)) * r = 0) := by
  decide

lemma k2f : ∀ e l m n p r g1 : ZMod 2, l = 0 → r = 0 →
    g1 = e * (l * p ^ 2 + m * p * r + n * r ^ 2) → g1 = 0 := by
  decide

lemma k4a : ∀ A B C d : ZMod 4, B ^ 2 - A * C = d → (d = 0 ∨ d = 1) →
    ¬ (2 * A = 0 ∧ 2 * C = 0) →
    (C = 0 ∧ 2 * A ≠ 0) ∨ (A = 0 ∧ 2 * C ≠ 0) ∨ (A + 2 * B + C = 0 ∧ 2 * A ≠ 0) := by
  decide

lemma k4b : ∀ a b c d : ZMod 4, b ^ 2 - 4 * a * c = d → d = 0 → 2 * b = 0 := by
  decide

lemma k8a : ∀ a b c : ZMod 8, b ^ 2 - 4 * a * c = 5 → 4 * a ≠ 0 ∧ 4 * b ≠ 0 ∧ 4 * c ≠ 0 := by
  decide

lemma k8b : ∀ a b c : ZMod 8, b ^ 2 - 4 * a * c = 1 → 4 * a ≠ 0 → 4 * c = 0 ∧ 4 * b ≠ 0 := by
  decide

/-! The two auxiliary transforms and the restricted equivalence -/

def T2 (f : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ := (f.2.2, -f.2.1, f.1)

def T3 (f : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ := (f.1 + f.2.1 + f.2.2, f.2.1 + 2 * f.2.2, f.2.2)

lemma rel_T2 (f : ℤ × ℤ × ℤ) : Rel f (T2 f) 0 (-1) 1 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [T2] <;> ring

lemma rel_T2_inv (f : ℤ × ℤ × ℤ) : Rel (T2 f) f 0 1 (-1) 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [T2] <;> ring

lemma rel_T3 (f : ℤ × ℤ × ℤ) : Rel f (T3 f) 1 0 1 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [T3] <;> ring

lemma rel_T3_inv (f : ℤ × ℤ × ℤ) : Rel (T3 f) f 1 0 (-1) 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [T3] <;> ring

/-- Wide equivalence in coefficient form. -/
def W (f g : ℤ × ℤ × ℤ) : Prop :=
  ∃ p q r s : ℤ, (p * s - q * r = 1 ∨ p * s - q * r = -1) ∧ Rel f g p q r s

/-- Wide equivalence by a matrix with even lower-left entry. -/
def E0 (f g : ℤ × ℤ × ℤ) : Prop :=
  ∃ p q r s : ℤ, (p * s - q * r = 1 ∨ p * s - q * r = -1) ∧ 2 ∣ r ∧ Rel f g p q r s

lemma E0.toW {f g : ℤ × ℤ × ℤ} (h : E0 f g) : W f g := by
  obtain ⟨p, q, r, s, he, -, hr⟩ := h
  exact ⟨p, q, r, s, he, hr⟩

lemma W_refl (f : ℤ × ℤ × ℤ) : W f f :=
  ⟨1, 0, 0, 1, by norm_num, by refine ⟨?_, ?_, ?_⟩ <;> ring⟩

lemma W_T2 (f : ℤ × ℤ × ℤ) : W f (T2 f) := ⟨0, -1, 1, 0, by norm_num, rel_T2 f⟩

lemma W_T3 (f : ℤ × ℤ × ℤ) : W f (T3 f) := ⟨1, 0, 1, 1, by norm_num, rel_T3 f⟩

/-- Primitive forms of discriminant `d`. -/
def Good (d : ℤ) (f : ℤ × ℤ × ℤ) : Prop :=
  disc f = d ∧ Int.gcd (Int.gcd f.1 f.2.1) f.2.2 = 1

lemma good_T2 {d : ℤ} {f : ℤ × ℤ × ℤ} (h : Good d f) : Good d (T2 f) := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨x, y, z, hb⟩ := prim_bezout h2
  refine ⟨?_, prim_of_bezout (x := z) (y := -y) (z := x) ?_⟩
  · rw [← h1]; simp only [disc, T2]; ring
  · simp only [T2]; linear_combination hb

lemma good_T3 {d : ℤ} {f : ℤ × ℤ × ℤ} (h : Good d f) : Good d (T3 f) := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨x, y, z, hb⟩ := prim_bezout h2
  refine ⟨?_, prim_of_bezout (x := x) (y := y - x) (z := x - 2 * y + z) ?_⟩
  · rw [← h1]; simp only [disc, T3]; ring
  · simp only [T3]; linear_combination hb

lemma good_theta {d a b c : ℤ} (h : Good d (a, b, c)) (ha : ¬ 2 ∣ a) :
    Good (4 * d) (a, 2 * b, 4 * c) := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨x, y, z, hb⟩ := prim_bezout h2
  simp only at hb
  simp only [disc] at h1
  obtain ⟨m, hm⟩ : ∃ m, a = 2 * m + 1 := ⟨a / 2, by omega⟩
  refine ⟨?_, prim_of_bezout (x := a - 4 * x * (m ^ 2 + m)) (y := -(2 * y * (m ^ 2 + m)))
    (z := -(z * (m ^ 2 + m))) ?_⟩
  · simp only [disc]; linear_combination 4 * h1
  · linear_combination (-(4 * (m ^ 2 + m))) * hb + (a + 2 * m + 1) * hm

lemma theta_wd {a b c a' b' c' : ℤ} (h : E0 (a, b, c) (a', b', c')) :
    W (a, 2 * b, 4 * c) (a', 2 * b', 4 * c') := by
  obtain ⟨p, q, r, s, he, ⟨r0, rfl⟩, h1, h2, h3⟩ := h
  simp only at h1 h2 h3
  refine ⟨p, 2 * q, r0, s, ?_, ?_, ?_, ?_⟩
  · rcases he with he | he
    · left; linear_combination he
    · right; linear_combination he
  · simp only; linear_combination h1
  · simp only; linear_combination 2 * h2
  · simp only; linear_combination 4 * h3

lemma theta_inj {a b c a' b' c' : ℤ} (ha : ¬ 2 ∣ a)
    (h : W (a, 2 * b, 4 * c) (a', 2 * b', 4 * c')) : E0 (a, b, c) (a', b', c') := by
  obtain ⟨p, q, r, s, he, h1, h2, h3⟩ := h
  simp only at h1 h2 h3
  have hq : 2 ∣ q := by
    rw [← c2]
    have hc := congrArg (Int.cast : ℤ → ZMod 2) h3
    push_cast at hc
    exact k2a ((p : ZMod 2) * s - q * r) a q b s c c'
      (by have := pm2 he; push_cast at this; exact this)
      (fun h0 => ha ((c2 a).mp h0)) (by linear_combination hc)
  obtain ⟨q0, rfl⟩ := hq
  refine ⟨p, q0, 2 * r, s, ?_, dvd_mul_right 2 r, ?_, ?_, ?_⟩
  · rcases he with he | he
    · left; linear_combination he
    · right; linear_combination he
  · simp only; linear_combination h1
  · simp only
    have h2' : 2 * b' = 2 * ((p * s - q0 * (2 * r)) *
        (2 * a * p * q0 + b * (p * s + q0 * (2 * r)) + 2 * c * (2 * r) * s)) := by
      linear_combination h2
    exact mul_left_cancel₀ (by norm_num) h2'
  · simp only
    have h3' : 4 * c' = 4 * ((p * s - q0 * (2 * r)) *
        (a * q0 ^ 2 + b * q0 * s + c * s ^ 2)) := by
      linear_combination h3
    exact mul_left_cancel₀ (by norm_num) h3'

lemma cast4 (d r : ℤ) (h : d % 4 = r % 4) : (d : ZMod 4) = (r : ZMod 4) :=
  (ZMod.intCast_eq_intCast_iff' d r 4).mpr (by exact_mod_cast h)

lemma cast8 (d r : ℤ) (h : d % 8 = r % 8) : (d : ZMod 8) = (r : ZMod 8) :=
  (ZMod.intCast_eq_intCast_iff' d r 8).mpr (by exact_mod_cast h)

/-- Every primitive form of discriminant `4d` is wide-equivalent to some `(a, 2b, 4c)` with
`(a, b, c)` primitive of discriminant `d` and `a` odd. -/
lemma surj4 {d A B2 C : ℤ} (hd : d % 4 = 0 ∨ d % 4 = 1) (h : Good (4 * d) (A, B2, C)) :
    ∃ a b c : ℤ, Good d (a, b, c) ∧ ¬ 2 ∣ a ∧ W (A, B2, C) (a, 2 * b, 4 * c) := by
  obtain ⟨h1, h2⟩ := h
  simp only [disc] at h1
  obtain ⟨X, Y, Z, hb⟩ := prim_bezout h2
  simp only at hb
  have hB : 2 ∣ B2 := by
    rw [← c2]
    have hc := congrArg (Int.cast : ℤ → ZMod 2) h1
    push_cast at hc
    exact k2b (B2 : ZMod 2) A C d (by linear_combination hc)
  obtain ⟨B, rfl⟩ := hB
  have hd' : B ^ 2 - A * C = d := by
    have h4 : 4 * (B ^ 2 - A * C) = 4 * d := by linear_combination h1
    exact mul_left_cancel₀ (by norm_num) h4
  have hAC : ¬ (2 ∣ A ∧ 2 ∣ C) := by
    rintro ⟨⟨A0, rfl⟩, ⟨C0, rfl⟩⟩
    have h0 : X * (2 * A0) + Y * (2 * B) + Z * (2 * C0) = 2 * (X * A0 + Y * B + Z * C0) := by
      ring
    omega
  have hd4 : (d : ZMod 4) = 0 ∨ (d : ZMod 4) = 1 := by
    rcases hd with hd | hd
    · left; exact (c4 d).mpr (Int.dvd_of_emod_eq_zero hd)
    · right
      have := cast4 d 1 (by omega)
      simpa using this
  have hcast : ((B : ZMod 4)) ^ 2 - A * C = d := by
    have hc := congrArg (Int.cast : ℤ → ZMod 4) hd'
    push_cast at hc
    exact hc
  have hcase := k4a (A : ZMod 4) B C d hcast hd4
    (fun h0 => hAC ⟨(even4 A).mp h0.1, (even4 C).mp h0.2⟩)
  rcases hcase with ⟨hC, hA⟩ | ⟨hA, hC⟩ | ⟨hS, hA⟩
  · obtain ⟨c, rfl⟩ := (c4 C).mp hC
    refine ⟨A, B, c, ⟨?_, prim_of_bezout (x := X) (y := 2 * Y) (z := 4 * Z) ?_⟩,
      fun h0 => hA ((even4 A).mpr h0), W_refl _⟩
    · simp only [disc]; linear_combination hd'
    · linear_combination hb
  · obtain ⟨a0, rfl⟩ := (c4 A).mp hA
    refine ⟨C, -B, a0, ⟨?_, prim_of_bezout (x := Z) (y := -(2 * Y)) (z := 4 * X) ?_⟩,
      fun h0 => hC ((even4 C).mpr h0), ⟨0, -1, 1, 0, by norm_num, ?_, ?_, ?_⟩⟩
    · simp only [disc]; linear_combination hd'
    · linear_combination hb
    · simp only; ring
    · simp only; ring
    · simp only; ring
  · have h4 : (4 : ℤ) ∣ A + 2 * B + C := by
      rw [← c4]; push_cast; exact hS
    obtain ⟨c0, hc0⟩ := h4
    refine ⟨A, A + B, c0, ⟨?_, prim_of_bezout (x := X - 2 * Y + Z) (y := 2 * Y - 2 * Z)
      (z := 4 * Z) ?_⟩, fun h0 => hA ((even4 A).mpr h0), ⟨1, 1, 0, 1, by norm_num, ?_, ?_, ?_⟩⟩
    · simp only [disc]; linear_combination hd' + A * hc0
    · linear_combination hb - Z * hc0
    · simp only; ring
    · simp only; ring
    · simp only; linear_combination -hc0

/-- Every primitive form is wide-equivalent to one with odd leading coefficient. -/
lemma odd_rep {d a b c : ℤ} (h : Good d (a, b, c)) :
    ∃ f : ℤ × ℤ × ℤ, Good d f ∧ ¬ 2 ∣ f.1 ∧ W (a, b, c) f := by
  by_cases ha : 2 ∣ a
  · by_cases hc : 2 ∣ c
    · refine ⟨T3 (a, b, c), good_T3 h, ?_, W_T3 _⟩
      obtain ⟨x, y, z, hb⟩ := prim_bezout h.2
      simp only at hb
      simp only [T3]
      obtain ⟨a0, rfl⟩ := ha
      obtain ⟨c0, rfl⟩ := hc
      intro hsum
      have hb2 : 2 ∣ b := by omega
      obtain ⟨b0, rfl⟩ := hb2
      have h0 : x * (2 * a0) + y * (2 * b0) + z * (2 * c0) = 2 * (x * a0 + y * b0 + z * c0) := by
        ring
      omega
    · exact ⟨T2 (a, b, c), good_T2 h, hc, W_T2 _⟩
  · exact ⟨(a, b, c), h, ha, W_refl _⟩

/-! Twisted automorphs -/

lemma autom {a b c P Q R S : ℤ} (hprim : ∃ x y z : ℤ, x * a + y * b + z * c = 1)
    (he : P * S - Q * R = 1 ∨ P * S - Q * R = -1) (h : Rel (a, b, c) (a, b, c) P Q R S) :
    ∃ u : ℤ, R = a * u ∧ S - P = b * u ∧ Q = -(c * u) ∧
      (P + S) ^ 2 - (b ^ 2 - 4 * a * c) * u ^ 2 = 4 * (P * S - Q * R) := by
  obtain ⟨h1, h2, h3⟩ := h
  simp only at h1 h2 h3
  have m1 : a * (S - P) = b * R := by
    rcases he with he | he
    · rw [he] at h1 h2
      have h0 : 2 * (a * (S - P)) = 2 * (b * R) := by
        linear_combination (2 * S) * h1 - R * h2 + (2 * a * P + b * R) * he
      exact mul_left_cancel₀ (by norm_num) h0
    · rw [he] at h1 h2
      have h0 : 2 * (a * (S - P)) = 2 * (b * R) := by
        linear_combination (2 * S) * h1 - R * h2 - (2 * a * P + b * R) * he
      exact mul_left_cancel₀ (by norm_num) h0
  have m2 : c * R = -(a * Q) := by
    rcases he with he | he
    · rw [he] at h1 h2
      have h0 : 2 * (c * R) = 2 * (-(a * Q)) := by
        linear_combination -(b * P + 2 * c * R) * he + 2 * Q * h1 - P * h2
      exact mul_left_cancel₀ (by norm_num) h0
    · rw [he] at h1 h2
      have h0 : 2 * (c * R) = 2 * (-(a * Q)) := by
        linear_combination (b * P + 2 * c * R) * he + 2 * Q * h1 - P * h2
      exact mul_left_cancel₀ (by norm_num) h0
  have m3 : c * (S - P) = -(b * Q) := by
    rcases he with he | he
    · rw [he] at h2 h3
      have h0 : 2 * (c * (S - P)) = 2 * (-(b * Q)) := by
        linear_combination -(b * Q + 2 * c * S) * he + Q * h2 - 2 * P * h3
      exact mul_left_cancel₀ (by norm_num) h0
    · rw [he] at h2 h3
      have h0 : 2 * (c * (S - P)) = 2 * (-(b * Q)) := by
        linear_combination (b * Q + 2 * c * S) * he + Q * h2 - 2 * P * h3
      exact mul_left_cancel₀ (by norm_num) h0
  obtain ⟨x, y, z, hb⟩ := hprim
  have hR : R = a * (x * R + y * (S - P) - z * Q) := by
    linear_combination -R * hb - y * m1 + z * m2
  have hS : S - P = b * (x * R + y * (S - P) - z * Q) := by
    linear_combination -(S - P) * hb + x * m1 + z * m3
  have hQ : Q = -(c * (x * R + y * (S - P) - z * Q)) := by
    linear_combination -Q * hb + x * m2 + y * m3
  refine ⟨x * R + y * (S - P) - z * Q, hR, hS, hQ, ?_⟩
  generalize x * R + y * (S - P) - z * Q = u at hR hS hQ ⊢
  linear_combination (S - P + b * u) * hS + 4 * R * hQ - 4 * c * u * hR

lemma autom_rel {a b c α u : ℤ}
    (h : α * (α + b * u) + a * c * u ^ 2 = 1 ∨ α * (α + b * u) + a * c * u ^ 2 = -1) :
    Rel (a, b, c) (a, b, c) α (-(c * u)) (a * u) (α + b * u) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only
  · rcases h with h | h
    · linear_combination (-(a) * (1 + (α * (α + b * u) + a * c * u ^ 2))) * h
    · linear_combination (a * (1 - (α * (α + b * u) + a * c * u ^ 2))) * h
  · rcases h with h | h
    · linear_combination (-(b) * (1 + (α * (α + b * u) + a * c * u ^ 2))) * h
    · linear_combination (b * (1 - (α * (α + b * u) + a * c * u ^ 2))) * h
  · rcases h with h | h
    · linear_combination (-(c) * (1 + (α * (α + b * u) + a * c * u ^ 2))) * h
    · linear_combination (c * (1 - (α * (α + b * u) + a * c * u ^ 2))) * h

lemma pell_alpha {d a b c t u : ℤ} (hdisc : b ^ 2 - 4 * a * c = d)
    (hP : t ^ 2 - d * u ^ 2 = 4 ∨ t ^ 2 - d * u ^ 2 = -4) :
    ∃ α : ℤ, α * (α + b * u) + a * c * u ^ 2 = 1 ∨ α * (α + b * u) + a * c * u ^ 2 = -1 := by
  have h2 : 2 ∣ t - b * u := by
    rw [← c2]
    push_cast
    have hc := congrArg (Int.cast : ℤ → ZMod 2) hdisc
    push_cast at hc
    refine k2c (t : ZMod 2) b u a c d hc ?_
    rcases hP with hP | hP
    · left
      have := congrArg (Int.cast : ℤ → ZMod 2) hP
      push_cast at this
      linear_combination this
    · right
      have := congrArg (Int.cast : ℤ → ZMod 2) hP
      push_cast at this
      linear_combination this
  obtain ⟨α, hα⟩ := h2
  refine ⟨α, ?_⟩
  rcases hP with hP | hP
  · left
    have h0 : 4 * (α * (α + b * u) + a * c * u ^ 2) = 4 * 1 := by
      linear_combination hP - u ^ 2 * hdisc - (t + 2 * α + b * u) * hα
    exact mul_left_cancel₀ (by norm_num) h0
  · right
    have h0 : 4 * (α * (α + b * u) + a * c * u ^ 2) = 4 * (-1) := by
      linear_combination hP - u ^ 2 * hdisc - (t + 2 * α + b * u) * hα
    exact mul_left_cancel₀ (by norm_num) h0

/-! When the restricted and the full equivalence agree -/

lemma F1 {d a b c : ℤ} {g : ℤ × ℤ × ℤ} (hd8 : d % 8 = 1) (hdisc : b ^ 2 - 4 * a * c = d)
    (ha : ¬ 2 ∣ a) (hg : ¬ 2 ∣ g.1) (h : W (a, b, c) g) : E0 (a, b, c) g := by
  obtain ⟨p, q, r, s, he, hr⟩ := h
  refine ⟨p, q, r, s, he, ?_, hr⟩
  obtain ⟨h1, -, -⟩ := hr
  simp only at h1
  have hc8 : ((b ^ 2 - 4 * a * c : ℤ) : ZMod 8) = ((1 : ℤ) : ZMod 8) := by
    rw [hdisc]; exact cast8 d 1 (by omega)
  push_cast at hc8
  have h8 := k8b (a : ZMod 8) b c hc8 (fun h0 => ha ((odd8 a).mp h0))
  have hc2 : 2 ∣ c := (odd8 c).mp h8.1
  have hb2 : ¬ 2 ∣ b := fun hb => h8.2 ((odd8 b).mpr hb)
  rw [← c2]
  have hc := congrArg (Int.cast : ℤ → ZMod 2) h1
  push_cast at hc
  exact k2d ((p : ZMod 2) * s - q * r) a b c p r (g.1 : ZMod 2)
    (by have := pm2 he; push_cast at this; exact this)
    (fun h0 => ha ((c2 a).mp h0)) (fun h0 => hb2 ((c2 b).mp h0)) ((c2 c).mpr hc2)
    (fun h0 => hg ((c2 g.1).mp h0)) (by linear_combination hc)

lemma F2 {d a b c t u : ℤ} {g : ℤ × ℤ × ℤ} (hdisc : b ^ 2 - 4 * a * c = d)
    (ha : ¬ 2 ∣ a) (hg : ¬ 2 ∣ g.1) (hu : ¬ 2 ∣ u)
    (hP : t ^ 2 - d * u ^ 2 = 4 ∨ t ^ 2 - d * u ^ 2 = -4) (h : W (a, b, c) g) :
    E0 (a, b, c) g := by
  obtain ⟨p, q, r, s, he, hr⟩ := h
  by_cases hr2 : 2 ∣ r
  · exact ⟨p, q, r, s, he, hr2, hr⟩
  obtain ⟨α, hα⟩ := pell_alpha (a := a) (c := c) hdisc hP
  have hα2 : ((α : ZMod 2) * (α + b * u) + a * c * u ^ 2) = 1 := by
    have := pm2 hα
    push_cast at this
    exact this
  have h1 := hr.1
  simp only at h1
  have hc := congrArg (Int.cast : ℤ → ZMod 2) h1
  push_cast at hc
  have hcase := k2e (a : ZMod 2) b c p r u α ((p : ZMod 2) * s - q * r) (g.1 : ZMod 2)
    (fun h0 => ha ((c2 a).mp h0)) (fun h0 => hu ((c2 u).mp h0)) (fun h0 => hr2 ((c2 r).mp h0))
    (fun h0 => hg ((c2 g.1).mp h0)) (by have := pm2 he; push_cast at this; exact this)
    (by linear_combination hc) hα2
  rcases hcase with hL | hL
  · have hA := (autom_rel (a := a) (b := b) (c := c) hα).comp hr
    refine ⟨_, _, _, _, ?_, ?_, hA⟩
    · rw [det_comp]
      refine pm_mul ?_ he
      rcases hα with h | h
      · left; linear_combination h
      · right; linear_combination h
    · rw [← c2]; push_cast; linear_combination hL
  · have hα' : (α + b * u) * ((α + b * u) + b * (-u)) + a * c * (-u) ^ 2 = 1 ∨
        (α + b * u) * ((α + b * u) + b * (-u)) + a * c * (-u) ^ 2 = -1 := by
      rcases hα with h | h
      · left; linear_combination h
      · right; linear_combination h
    have hA := (autom_rel (a := a) (b := b) (c := c) hα').comp hr
    refine ⟨_, _, _, _, ?_, ?_, hA⟩
    · rw [det_comp]
      refine pm_mul ?_ he
      rcases hα' with h | h
      · left; linear_combination h
      · right; linear_combination h
    · rw [← c2]; push_cast; linear_combination hL

lemma trich {f g : ℤ × ℤ × ℤ} (h : W f g) : E0 f g ∨ E0 (T2 f) g ∨ E0 (T3 f) g := by
  obtain ⟨p, q, r, s, he, hr⟩ := h
  by_cases hr2 : 2 ∣ r
  · exact Or.inl ⟨p, q, r, s, he, hr2, hr⟩
  by_cases hp2 : 2 ∣ p
  · right; left
    refine ⟨_, _, _, _, ?_, ?_, (rel_T2_inv f).comp hr⟩
    · rw [det_comp]; exact pm_mul (by norm_num) he
    · omega
  · right; right
    refine ⟨_, _, _, _, ?_, ?_, (rel_T3_inv f).comp hr⟩
    · rw [det_comp]; exact pm_mul (by norm_num) he
    · omega

lemma even_lead {f g : ℤ × ℤ × ℤ} (hf : 2 ∣ f.1) (h : E0 f g) : 2 ∣ g.1 := by
  obtain ⟨p, q, r, s, he, hr2, h1, -, -⟩ := h
  rw [← c2] at hf hr2 ⊢
  have hc := congrArg (Int.cast : ℤ → ZMod 2) h1
  push_cast at hc
  exact k2f ((p : ZMod 2) * s - q * r) f.1 f.2.1 f.2.2 p r g.1 hf hr2 (by linear_combination hc)

/-! Without a unit with odd `u`, the three sublattice forms are restricted-inequivalent -/

lemma noE0_T2 {d a b c : ℤ} (hdisc : b ^ 2 - 4 * a * c = d)
    (hprim : ∃ x y z : ℤ, x * a + y * b + z * c = 1)
    (hnP : ∀ t u : ℤ, (t ^ 2 - d * u ^ 2 = 4 ∨ t ^ 2 - d * u ^ 2 = -4) → 2 ∣ u) :
    ¬ E0 (a, b, c) (T2 (a, b, c)) := by
  rintro ⟨p, q, r, s, he, hr2, hr⟩
  have hA := hr.comp (rel_T2_inv (a, b, c))
  obtain ⟨u, hR, hS, hQ, hpell⟩ :=
    autom hprim (by rw [det_comp]; exact pm_mul he (by norm_num)) hA
  have hp : p = -(c * u) := by linarith
  have hpell' : (r - q) ^ 2 - d * u ^ 2 = 4 * (p * s - q * r) := by
    rw [← hdisc]; linear_combination hpell
  have hu : 2 ∣ u := by
    apply hnP (r - q) u
    rcases he with h | h
    · left; rw [hpell', h]; norm_num
    · right; rw [hpell', h]; norm_num
  obtain ⟨u0, rfl⟩ := hu
  obtain ⟨r0, rfl⟩ := hr2
  have h0 : p * s - q * (2 * r0) = 2 * (-(c * u0) * s - q * r0) := by rw [hp]; ring
  rcases he with h | h <;> omega

lemma noE0_T3 {d a b c : ℤ} (hdisc : b ^ 2 - 4 * a * c = d)
    (hprim : ∃ x y z : ℤ, x * a + y * b + z * c = 1)
    (hnP : ∀ t u : ℤ, (t ^ 2 - d * u ^ 2 = 4 ∨ t ^ 2 - d * u ^ 2 = -4) → 2 ∣ u) :
    ¬ E0 (a, b, c) (T3 (a, b, c)) := by
  rintro ⟨p, q, r, s, he, hr2, hr⟩
  have hA := hr.comp (rel_T3_inv (a, b, c))
  obtain ⟨u, hR, hS, hQ, hpell⟩ :=
    autom hprim (by rw [det_comp]; exact pm_mul he (by norm_num)) hA
  have hq : q = -(c * u) := by linarith
  have hs : s = r - a * u := by linarith
  have hpell' : (p - q + s) ^ 2 - d * u ^ 2 = 4 * (p * s - q * r) := by
    rw [← hdisc]; linear_combination hpell
  have hu : 2 ∣ u := by
    apply hnP (p - q + s) u
    rcases he with h | h
    · left; rw [hpell', h]; norm_num
    · right; rw [hpell', h]; norm_num
  obtain ⟨u0, rfl⟩ := hu
  obtain ⟨r0, rfl⟩ := hr2
  have h0 : p * s - q * (2 * r0) = 2 * (p * (r0 - a * u0) + c * u0 * (2 * r0)) := by
    rw [hs, hq]; ring
  rcases he with h | h <;> omega

lemma noE0_T23 {d a b c : ℤ} (hdisc : b ^ 2 - 4 * a * c = d)
    (hprim : ∃ x y z : ℤ, x * a + y * b + z * c = 1)
    (hnP : ∀ t u : ℤ, (t ^ 2 - d * u ^ 2 = 4 ∨ t ^ 2 - d * u ^ 2 = -4) → 2 ∣ u) :
    ¬ E0 (T2 (a, b, c)) (T3 (a, b, c)) := by
  rintro ⟨p, q, r, s, he, hr2, hr⟩
  have hA := ((rel_T2 (a, b, c)).comp hr).comp (rel_T3_inv (a, b, c))
  obtain ⟨u, hR, hS, hQ, hpell⟩ :=
    autom hprim (by rw [det_comp, det_comp]; exact pm_mul (pm_mul (by norm_num) he) (by norm_num)) hA
  have hs : s = c * u := by linarith
  have hpell' : (q - r + s) ^ 2 - d * u ^ 2 = 4 * (p * s - q * r) := by
    rw [← hdisc]; linear_combination hpell
  have hu : 2 ∣ u := by
    apply hnP (q - r + s) u
    rcases he with h | h
    · left; rw [hpell', h]; norm_num
    · right; rw [hpell', h]; norm_num
  obtain ⟨u0, rfl⟩ := hu
  obtain ⟨r0, rfl⟩ := hr2
  have h0 : p * s - q * (2 * r0) = 2 * (p * (c * u0) - q * r0) := by
    rw [hs]; ring
  rcases he with h | h <;> omega


/-! Counting classes -/

/-- Primitive forms of discriminant `d` with odd leading coefficient. -/
def OF (d : ℤ) : Type := {f : ℤ × ℤ × ℤ // Good d f ∧ ¬ 2 ∣ f.1}

/-- `(a, b, c) ↦ (a, 2b, 4c)`. -/
def theta {d : ℤ} (f : OF d) : Forms (4 * d) :=
  ⟨(f.1.1, 2 * f.1.2.1, 4 * f.1.2.2),
    good_theta (a := f.1.1) (b := f.1.2.1) (c := f.1.2.2) f.2.1 f.2.2⟩

def incl {d : ℤ} (f : OF d) : Forms d := ⟨f.1, f.2.1⟩

lemma other {d : ℤ} (hd4 : d % 4 = 0)
    (hnP : ∀ t u : ℤ, (t ^ 2 - d * u ^ 2 = 4 ∨ t ^ 2 - d * u ^ 2 = -4) → 2 ∣ u) (f : OF d) :
    ∃ f' : OF d, ¬ E0 f.1 f'.1 ∧ W f.1 f'.1 ∧
      ∀ g : ℤ × ℤ × ℤ, ¬ 2 ∣ g.1 → W f.1 g → E0 f.1 g ∨ E0 f'.1 g := by
  obtain ⟨⟨a, b, c⟩, hgood, ha⟩ := f
  simp only at ha
  have hdisc : b ^ 2 - 4 * a * c = d := hgood.1
  have hprim := prim_bezout hgood.2
  have hb2 : 2 ∣ b := by
    rw [← even4]
    have hc := congrArg (Int.cast : ℤ → ZMod 4) hdisc
    push_cast at hc
    exact k4b (a : ZMod 4) b c d hc ((c4 d).mpr (Int.dvd_of_emod_eq_zero hd4))
  by_cases hc : 2 ∣ c
  · have hodd : ¬ 2 ∣ (T3 (a, b, c)).1 := by
      simp only [T3]; omega
    refine ⟨⟨T3 (a, b, c), good_T3 hgood, hodd⟩, noE0_T3 hdisc hprim hnP, W_T3 _, ?_⟩
    intro g hg hW
    rcases trich hW with h | h | h
    · exact Or.inl h
    · exact absurd (even_lead (f := T2 (a, b, c)) hc h) hg
    · exact Or.inr h
  · have hodd : ¬ 2 ∣ (T2 (a, b, c)).1 := hc
    refine ⟨⟨T2 (a, b, c), good_T2 hgood, hodd⟩, noE0_T2 hdisc hprim hnP, W_T2 _, ?_⟩
    intro g hg hW
    rcases trich hW with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd (even_lead (f := T3 (a, b, c)) (by simp only [T3]; omega) h) hg

theorem key (d : ℤ) (hd : d % 4 = 0 ∨ d % 4 = 1)
    (h4 : Nat.card (Quot (fun f g : Forms (4 * d) => WideEquiv f.1 g.1)) = 3) :
    (d % 8 = 1 → Nat.card (Quot (fun f g : Forms d => WideEquiv f.1 g.1)) = 3) ∧
    (d % 8 = 5 → Nat.card (Quot (fun f g : Forms d => WideEquiv f.1 g.1)) = 3 ∨
      Nat.card (Quot (fun f g : Forms d => WideEquiv f.1 g.1)) = 1) ∧
    (d % 4 = 0 → Nat.card (Quot (fun f g : Forms d => WideEquiv f.1 g.1)) = 3) := by
  obtain ⟨gθ, hgθ⟩ : ∃ gθ : OF d → Quot (fun f g : Forms (4 * d) => WideEquiv f.1 g.1),
      gθ = fun f => Quot.mk _ (theta f) := ⟨_, rfl⟩
  obtain ⟨kι, hkι⟩ : ∃ kι : OF d → Quot (fun f g : Forms d => WideEquiv f.1 g.1),
      kι = fun f => Quot.mk _ (incl f) := ⟨_, rfl⟩
  have hgs : Function.Surjective gθ := by
    intro y
    induction y using Quot.ind with
    | mk F =>
      obtain ⟨⟨A, B2, C⟩, hF⟩ := F
      obtain ⟨a, b, c, hgood, ha, hW⟩ := surj4 hd hF
      refine ⟨⟨(a, b, c), hgood, ha⟩, ?_⟩
      rw [hgθ]
      exact ((quot_eq_iff (D := 4 * d) ⟨(A, B2, C), hF⟩ (theta ⟨(a, b, c), hgood, ha⟩)).mpr
        ((wide_iff _ _).mpr hW)).symm
  have hks : Function.Surjective kι := by
    intro y
    induction y using Quot.ind with
    | mk G =>
      obtain ⟨⟨a, b, c⟩, hG⟩ := G
      obtain ⟨f, hfg, hfo, hW⟩ := odd_rep hG
      refine ⟨⟨f, hfg, hfo⟩, ?_⟩
      rw [hkι]
      exact ((quot_eq_iff (D := d) ⟨(a, b, c), hG⟩ (incl ⟨f, hfg, hfo⟩)).mpr
        ((wide_iff _ _).mpr hW)).symm
  have hg : ∀ f f' : OF d, gθ f = gθ f' ↔ E0 f.1 f'.1 := by
    intro f f'
    obtain ⟨⟨a, b, c⟩, hf, ha⟩ := f
    obtain ⟨⟨a', b', c'⟩, hf', ha'⟩ := f'
    rw [hgθ]
    constructor
    · intro h
      have h' := (quot_eq_iff _ _).mp h
      rw [wide_iff] at h'
      exact theta_inj ha h'
    · intro h
      exact Quot.sound ((wide_iff _ _).mpr (theta_wd h))
  have hk : ∀ f f' : OF d, kι f = kι f' ↔ W f.1 f'.1 := by
    intro f f'
    rw [hkι]
    exact (quot_eq_iff _ _).trans (wide_iff _ _)
  have hI : (∀ f f' : OF d, W f.1 f'.1 → E0 f.1 f'.1) →
      Nat.card (Quot (fun f g : Forms d => WideEquiv f.1 g.1)) = 3 := by
    intro hyp
    rw [← h4]
    exact (card_eq_of_surj gθ kι hgs hks
      (fun x y => by rw [hg, hk]; exact ⟨E0.toW, hyp x y⟩)).symm
  have hne : Nonempty (OF d) := by
    have h0 : Nat.card (Quot (fun f g : Forms (4 * d) => WideEquiv f.1 g.1)) ≠ 0 := by omega
    obtain ⟨⟨x0⟩, -⟩ := Nat.card_ne_zero.mp h0
    obtain ⟨f0, -⟩ := hgs x0
    exact ⟨f0⟩
  have hPcase : (∃ t u : ℤ, ¬ 2 ∣ u ∧ (t ^ 2 - d * u ^ 2 = 4 ∨ t ^ 2 - d * u ^ 2 = -4)) →
      Nat.card (Quot (fun f g : Forms d => WideEquiv f.1 g.1)) = 3 := by
    rintro ⟨t, u, hu, hPe⟩
    apply hI
    intro f f' hW
    obtain ⟨⟨a, b, c⟩, hf, ha⟩ := f
    exact F2 hf.1 ha f'.2.2 hu hPe hW
  refine ⟨fun h8 => hI (fun f f' hW => ?_), fun h8 => ?_, fun h0 => ?_⟩
  · obtain ⟨⟨a, b, c⟩, hf, ha⟩ := f
    exact F1 h8 hf.1 ha f'.2.2 hW
  · by_cases hP : ∃ t u : ℤ, ¬ 2 ∣ u ∧ (t ^ 2 - d * u ^ 2 = 4 ∨ t ^ 2 - d * u ^ 2 = -4)
    · exact Or.inl (hPcase hP)
    · right
      have hnP : ∀ t u : ℤ, (t ^ 2 - d * u ^ 2 = 4 ∨ t ^ 2 - d * u ^ 2 = -4) → 2 ∣ u := by
        intro t u h
        by_contra hu
        exact hP ⟨t, u, hu, h⟩
      obtain ⟨f0⟩ := hne
      obtain ⟨⟨a, b, c⟩, hf, ha⟩ := f0
      simp only at ha
      have hdisc : b ^ 2 - 4 * a * c = d := hf.1
      have hprim := prim_bezout hf.2
      have hc8 : ((b ^ 2 - 4 * a * c : ℤ) : ZMod 8) = ((5 : ℤ) : ZMod 8) := by
        rw [hdisc]; exact cast8 d 5 (by omega)
      push_cast at hc8
      have h8' := k8a (a : ZMod 8) b c hc8
      have hb2 : ¬ 2 ∣ b := fun h => h8'.2.1 ((odd8 b).mpr h)
      have hc2 : ¬ 2 ∣ c := fun h => h8'.2.2 ((odd8 c).mpr h)
      have hodd3 : ¬ 2 ∣ (T3 (a, b, c)).1 := by
        simp only [T3]; omega
      obtain ⟨f1, hf1⟩ : ∃ f1 : OF d, f1 = ⟨(a, b, c), hf, ha⟩ := ⟨_, rfl⟩
      obtain ⟨f2, hf2⟩ : ∃ f2 : OF d, f2 = ⟨T2 (a, b, c), good_T2 hf, hc2⟩ := ⟨_, rfl⟩
      obtain ⟨f3, hf3⟩ : ∃ f3 : OF d, f3 = ⟨T3 (a, b, c), good_T3 hf, hodd3⟩ := ⟨_, rfl⟩
      have h12 : gθ f1 ≠ gθ f2 := by
        intro h
        have := (hg _ _).mp h
        rw [hf1, hf2] at this
        exact noE0_T2 hdisc hprim hnP this
      have h13 : gθ f1 ≠ gθ f3 := by
        intro h
        have := (hg _ _).mp h
        rw [hf1, hf3] at this
        exact noE0_T3 hdisc hprim hnP this
      have h23 : gθ f2 ≠ gθ f3 := by
        intro h
        have := (hg _ _).mp h
        rw [hf2, hf3] at this
        exact noE0_T23 hdisc hprim hnP this
      have h12k : kι f1 = kι f2 := by
        rw [hk, hf1, hf2]; exact W_T2 _
      have h13k : kι f1 = kι f3 := by
        rw [hk, hf1, hf3]; exact W_T3 _
      have hall : ∀ y, y = kι f1 := by
        intro y
        obtain ⟨g, rfl⟩ := hks y
        rcases three_exhaust h4 h12 h13 h23 (gθ g) with h | h | h
        · exact (hk _ _).mpr ((hg _ _).mp h).toW
        · rw [h12k]; exact (hk _ _).mpr ((hg _ _).mp h).toW
        · rw [h13k]; exact (hk _ _).mpr ((hg _ _).mp h).toW
      exact Nat.card_eq_one_iff_unique.mpr
        ⟨⟨fun x y => by rw [hall x, hall y]⟩, ⟨kι f1⟩⟩
  · by_cases hP : ∃ t u : ℤ, ¬ 2 ∣ u ∧ (t ^ 2 - d * u ^ 2 = 4 ∨ t ^ 2 - d * u ^ 2 = -4)
    · exact hPcase hP
    · exfalso
      have hnP : ∀ t u : ℤ, (t ^ 2 - d * u ^ 2 = 4 ∨ t ^ 2 - d * u ^ 2 = -4) → 2 ∣ u := by
        intro t u h
        by_contra hu
        exact hP ⟨t, u, hu, h⟩
      obtain ⟨f0⟩ := hne
      obtain ⟨f0', hne0, hW0, hfib0⟩ := other h0 hnP f0
      have h12 : gθ f0 ≠ gθ f0' := fun h => hne0 ((hg _ _).mp h)
      obtain ⟨x3, h31, h32⟩ := exists_third h4 (gθ f0) (gθ f0')
      obtain ⟨g, rfl⟩ := hgs x3
      obtain ⟨g', hneg, hWg, -⟩ := other h0 hnP g
      have hgg' : gθ g' ≠ gθ g := fun h => hneg ((hg _ _).mp h.symm)
      have hk1 : kι g' = kι f0 := by
        rcases three_exhaust h4 h12 (Ne.symm h31) (Ne.symm h32) (gθ g') with h | h | h
        · exact (hk _ _).mpr ((hg _ _).mp h).toW
        · have h1 : kι g' = kι f0' := (hk _ _).mpr ((hg _ _).mp h).toW
          have h2 : kι f0 = kι f0' := (hk _ _).mpr hW0
          rw [h1, h2]
        · exact absurd h hgg'
      have hk2 : kι g = kι g' := (hk _ _).mpr hWg
      have hW : W f0.1 g.1 := (hk _ _).mp (by rw [hk2, hk1])
      rcases hfib0 g.1 g.2.2 hW with h | h
      · exact h31 ((hg _ _).mpr h).symm
      · exact h32 ((hg _ _).mpr h).symm

end OMA.A344409

theorem OMA.solution : type_of% @OMA.S_oeis_a344409.main := by
  intro k hk
  obtain ⟨⟨hpos, hns, hmod⟩, hh⟩ := hk
  constructor
  · intro h16
    obtain ⟨d, rfl⟩ : ∃ d, k = 4 * d := ⟨k / 4, by omega⟩
    have hd4 : d % 4 = 1 := by omega
    have hdiv : 4 * d / 4 = d := by omega
    rw [hdiv]
    have hdisc : IsDisc d := by
      refine ⟨by omega, ?_, Or.inr hd4⟩
      rintro ⟨m, hm⟩
      exact hns ⟨2 * m, by rw [hm]; ring⟩
    have hkey := OMA.A344409.key d (Or.inr hd4) hh
    rcases (by omega : d % 8 = 1 ∨ d % 8 = 5) with h8 | h8
    · exact Or.inl ⟨hdisc, hkey.1 h8⟩
    · rcases hkey.2.1 h8 with h | h
      · exact Or.inl ⟨hdisc, h⟩
      · exact Or.inr ⟨hdisc, h⟩
  · intro h16
    obtain ⟨d, rfl⟩ : ∃ d, k = 4 * d := ⟨k / 4, by omega⟩
    have hd4 : d % 4 = 0 := by omega
    have hdiv : 4 * d / 4 = d := by omega
    rw [hdiv]
    have hdisc : IsDisc d := by
      refine ⟨by omega, ?_, Or.inl hd4⟩
      rintro ⟨m, hm⟩
      exact hns ⟨2 * m, by rw [hm]; ring⟩
    have hkey := OMA.A344409.key d (Or.inl hd4) hh
    exact ⟨hdisc, hkey.2.2 hd4⟩

